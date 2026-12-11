# -*- coding: utf-8 -*-
"""
Çoxistifadəçili Telegram userbot meneceri.

İş prinsipi:
  * Bot (BotFather token) vasitəsilə istənilən istifadəçi öz hesabını bağlayır:
    api_id -> api_hash -> telefon -> kod -> (varsa) 2FA parol.
  * Hər istifadəçi üçün ayrıca Telethon sessiyası açılır və həmin hesab userbota çevrilir.
  * Əmrlər istənilən çatda prefiks (default ".") ilə yazılır, məsələn: .saat, .clone, .help
  * Hər istifadəçinin tənzimləmələri ayrıca saxlanılır (sqlite).

Quraşdırma:
  pip install -r requirements.txt
  python app.py
"""
from __future__ import annotations

import asyncio
import ast
import base64
import copy
import hashlib
import html
import io
import json
import logging
import math
import operator
import os
import random
import re
import secrets
import sqlite3
import string
import sys
import time
from datetime import datetime, timedelta, timezone
from urllib.parse import quote, unquote
from zoneinfo import ZoneInfo

import aiohttp
from aiogram import Bot, Dispatcher, F, Router
from aiogram.client.default import DefaultBotProperties
from aiogram.enums import ParseMode
from aiogram.exceptions import TelegramBadRequest
from aiogram.filters import Command, CommandStart
from aiogram.types import BotCommand, CallbackQuery, InlineKeyboardButton, InlineKeyboardMarkup, Message
from telethon import TelegramClient, errors, events, utils
from telethon.sessions import StringSession
from telethon.tl import functions as tlf, types as tlt

__version__ = "1.0"


# --------------------------------------------------------------------------- #
#  Konfiqurasiya
# --------------------------------------------------------------------------- #
def _load_env(path: str = ".env") -> None:
    if not os.path.exists(path):
        return
    with open(path, encoding="utf-8") as fh:
        for line in fh:
            line = line.strip()
            if not line or line.startswith("#") or "=" not in line:
                continue
            k, v = line.split("=", 1)
            os.environ.setdefault(k.strip(), v.strip().strip('"').strip("'"))


_load_env()

BOT_TOKEN = "9110794735:AAGtFdDpMHPkAsPLw6UTRElQq9xTxBcKmhY"
DEFAULT_API_ID = 0  # istəsən öz api_id-ni yaz; 0 olsa istifadəçilərdən soruşulur
DEFAULT_API_HASH = ""  # istəsən öz api_hash-ını yaz
ADMIN_IDS = {8803598862}  # admin Telegram ID-ləri
DEFAULT_TZ = os.getenv("TZ_DEFAULT", "Asia/Baku")
DATA_DIR = os.getenv("DATA_DIR", "data")
PORT = int(os.getenv("PORT", "10000"))                          # Render özü verir
PUBLIC_URL = os.getenv("RENDER_EXTERNAL_URL", "").rstrip("/")   # Render özü verir
KEEPALIVE_SEC = 5                                               # neçə saniyədən bir sorğu getsin
os.makedirs(DATA_DIR, exist_ok=True)

logging.basicConfig(level=logging.INFO, format="%(asctime)s | %(levelname)s | %(name)s | %(message)s")
logging.getLogger("telethon").setLevel(logging.WARNING)
log = logging.getLogger("userbot")


# --------------------------------------------------------------------------- #
#  Kiçik köməkçilər
# --------------------------------------------------------------------------- #
def esc(x) -> str:
    return html.escape(str(x), quote=False)


def norm(s: str) -> str:
    return s.lower().translate(str.maketrans("əöüçşğı", "eoucsgi"))


def fullname(u) -> str:
    parts = [getattr(u, "first_name", None), getattr(u, "last_name", None)]
    return " ".join(p for p in parts if p) or getattr(u, "title", None) or "?"


def human(sec: float) -> str:
    sec = int(max(0, sec))
    d, sec = divmod(sec, 86400)
    h, sec = divmod(sec, 3600)
    m, s = divmod(sec, 60)
    out = []
    if d:
        out.append(f"{d} gün")
    if h:
        out.append(f"{h} saat")
    if m:
        out.append(f"{m} dəq")
    if s or not out:
        out.append(f"{s} san")
    return " ".join(out)


def parse_dur(text: str) -> int:
    """'1h30m', '45s', '2d' -> saniyə. Tapılmasa 0."""
    total = 0
    mult = {"s": 1, "m": 60, "h": 3600, "d": 86400, "w": 604800}
    for n, u in re.findall(r"(\d+)\s*([smhdw])", text.lower()):
        total += int(n) * mult[u]
    return total


def get_tz(name: str):
    try:
        return ZoneInfo(name)
    except Exception:
        try:
            return ZoneInfo(DEFAULT_TZ)
        except Exception:
            return timezone(timedelta(hours=4))


def _digit_table(start: int) -> list[str]:
    return [chr(start + i) for i in range(10)]


STYLES: list[list[str]] = [
    list("0123456789"),
    _digit_table(0x1D7CE),                       # qalın
    _digit_table(0x1D7D8),                       # ikiqat xətt
    _digit_table(0x1D7E2),                       # sans
    _digit_table(0x1D7EC),                       # sans qalın
    _digit_table(0x1D7F6),                       # monospace
    ["⓪"] + [chr(0x2460 + i) for i in range(9)],  # dairəli
    list("⁰¹²³⁴⁵⁶⁷⁸⁹"),
    list("₀₁₂₃₄₅₆₇₈₉"),
]


def stylize(text: str, idx: int) -> str:
    table = STYLES[idx % len(STYLES)]
    return "".join(table[int(ch)] if ch in "0123456789" else ch for ch in text)


DAYS_AZ = ["Bazar ertəsi", "Çərşənbə axşamı", "Çərşənbə", "Cümə axşamı", "Cümə", "Şənbə", "Bazar"]

# təhlükəsiz kalkulyator
_OPS = {
    ast.Add: operator.add, ast.Sub: operator.sub, ast.Mult: operator.mul, ast.Div: operator.truediv,
    ast.FloorDiv: operator.floordiv, ast.Mod: operator.mod, ast.Pow: operator.pow,
    ast.USub: operator.neg, ast.UAdd: operator.pos,
}
_FUNCS = {n: getattr(math, n) for n in (
    "sqrt", "sin", "cos", "tan", "log", "log10", "exp", "floor", "ceil", "fabs", "factorial", "radians", "degrees")}
_FUNCS.update({"abs": abs, "round": round})
_CONST = {"pi": math.pi, "e": math.e}


def safe_eval(node):
    if isinstance(node, ast.Expression):
        return safe_eval(node.body)
    if isinstance(node, ast.Constant) and isinstance(node.value, (int, float)):
        return node.value
    if isinstance(node, ast.Name) and node.id in _CONST:
        return _CONST[node.id]
    if isinstance(node, ast.BinOp) and type(node.op) in _OPS:
        left, right = safe_eval(node.left), safe_eval(node.right)
        if isinstance(node.op, ast.Pow) and abs(right) > 1000:
            raise ValueError("qüvvət çox böyükdür")
        return _OPS[type(node.op)](left, right)
    if isinstance(node, ast.UnaryOp) and type(node.op) in _OPS:
        return _OPS[type(node.op)](safe_eval(node.operand))
    if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in _FUNCS:
        args = [safe_eval(a) for a in node.args]
        if node.func.id == "factorial" and args and args[0] > 500:
            raise ValueError("faktorial çox böyükdür")
        return _FUNCS[node.func.id](*args)
    raise ValueError("dəstəklənməyən ifadə")


async def http_json(url: str, **params):
    async with aiohttp.ClientSession(timeout=aiohttp.ClientTimeout(total=15)) as s:
        async with s.get(url, params=params) as r:
            return await r.json(content_type=None)


async def http_text(url: str, **params) -> str:
    async with aiohttp.ClientSession(timeout=aiohttp.ClientTimeout(total=15)) as s:
        async with s.get(url, params=params) as r:
            return await r.text()


# --------------------------------------------------------------------------- #
#  Verilənlər bazası
# --------------------------------------------------------------------------- #
DEFAULTS = {
    "prefix": ".",
    "tz": DEFAULT_TZ,
    "saat": False, "saat_fmt": "{time} {name}", "saat_style": 0, "base_first": None,
    "bsaat": False, "bsaat_fmt": "{bio} | 🕒 {time}", "base_bio": None,
    "cloned": False, "backup": None, "clone_photo": None,
    "afk": False, "afk_reason": "", "afk_since": 0,
    "autoread": False,
    "ttlsave": True,   # 1 dəfəlik (özünü məhv edən) şəkil/video/səsləri avtomatik Saxlanmışlara at
    "disabled": [],
    "notes": {}, "todos": [], "filters": {}, "reminders": [],
}


class DB:
    def __init__(self, path: str):
        self.conn = sqlite3.connect(path, check_same_thread=False)
        self.conn.execute(
            "CREATE TABLE IF NOT EXISTS users (uid INTEGER PRIMARY KEY, api_id INTEGER, "
            "api_hash TEXT, session TEXT, settings TEXT DEFAULT '{}')")
        self.conn.commit()

    def get(self, uid: int):
        row = self.conn.execute("SELECT uid, api_id, api_hash, session, settings FROM users WHERE uid=?", (uid,)).fetchone()
        return self._row(row)

    def all(self):
        return [self._row(r) for r in self.conn.execute("SELECT uid, api_id, api_hash, session, settings FROM users")]

    @staticmethod
    def _row(row):
        if not row:
            return None
        settings = copy.deepcopy(DEFAULTS)
        try:
            settings.update(json.loads(row[4] or "{}"))
        except Exception:
            pass
        return {"uid": row[0], "api_id": row[1], "api_hash": row[2], "session": row[3], "settings": settings}

    def save(self, uid, api_id, api_hash, session, settings):
        self.conn.execute(
            "INSERT INTO users (uid, api_id, api_hash, session, settings) VALUES (?,?,?,?,?) "
            "ON CONFLICT(uid) DO UPDATE SET api_id=excluded.api_id, api_hash=excluded.api_hash, "
            "session=excluded.session, settings=excluded.settings",
            (uid, api_id, api_hash, session, json.dumps(settings, ensure_ascii=False)))
        self.conn.commit()

    def save_settings(self, uid, settings):
        self.conn.execute("UPDATE users SET settings=? WHERE uid=?", (json.dumps(settings, ensure_ascii=False), uid))
        self.conn.commit()

    def delete(self, uid):
        self.conn.execute("DELETE FROM users WHERE uid=?", (uid,))
        self.conn.commit()


db = DB(os.path.join(DATA_DIR, "userbots.sqlite3"))
RUNNING: dict[int, "UserBot"] = {}


# --------------------------------------------------------------------------- #
#  Əmr reyestri
# --------------------------------------------------------------------------- #
CATS = ["Profil", "Məlumat", "Mesaj", "Qrup", "Avto", "Qeyd", "Alət", "Çat", "Sistem"]
CAT_ICONS = {"Profil": "👤", "Məlumat": "ℹ️", "Mesaj": "✉️", "Qrup": "🛡", "Avto": "🤖",
             "Qeyd": "📝", "Alət": "🧰", "Çat": "💬", "Sistem": "⚙️"}
PROTECTED = {"on", "off", "help", "cmds", "disabled", "prefix", "logout"}


class Cmd:
    __slots__ = ("name", "fn", "cat", "desc", "usage", "aliases")

    def __init__(self, name, fn, cat, desc, usage, aliases):
        self.name, self.fn, self.cat, self.desc, self.usage, self.aliases = name, fn, cat, desc, usage, aliases


REGISTRY: dict[str, Cmd] = {}
CMDS: list[Cmd] = []


def cmd(name: str, cat: str, desc: str, usage: str = "", aliases: tuple = ()):
    def deco(fn):
        c = Cmd(name, fn, cat, desc, usage, aliases)
        CMDS.append(c)
        REGISTRY[name] = c
        for a in aliases:
            REGISTRY[a] = c
        return fn
    return deco


def help_overview(p: str) -> str:
    lines = [f"<b>📚 Userbot əmrləri</b> — cəmi <b>{len(CMDS)}</b> əmr", ""]
    for cat in CATS:
        n = sum(1 for c in CMDS if c.cat == cat)
        lines.append(f"{CAT_ICONS[cat]} <b>{cat}</b> ({n}) — <code>{p}help {norm(cat)}</code>")
    lines += ["", f"Əmr haqqında: <code>{p}help əmr_adı</code>", f"Söndür/yandır: <code>{p}off əmr</code> / <code>{p}on əmr</code>"]
    return "\n".join(lines)


def help_category(cat: str, p: str) -> str:
    lines = [f"<b>{CAT_ICONS[cat]} {cat}</b>", ""]
    for c in CMDS:
        if c.cat == cat:
            u = f" {c.usage}" if c.usage else ""
            lines.append(f"<code>{esc(p + c.name + u)}</code> — {esc(c.desc)}")
    return "\n".join(lines)


# --------------------------------------------------------------------------- #
#  Kontekst
# --------------------------------------------------------------------------- #
class Ctx:
    def __init__(self, ub: "UserBot", event, name: str, args: str):
        self.ub, self.client, self.e, self.name = ub, ub.client, event, name
        self.args = args.strip()
        self.s = ub.s
        self.parts = self.args.split()
        self.rest = self.parts

    async def edit(self, text: str, **kw):
        return await self.e.edit(text[:4096], **kw)

    async def flash(self, text: str, t: float = 3):
        await self.e.edit(text[:4096])
        await asyncio.sleep(t)
        try:
            await self.e.delete()
        except Exception:
            pass

    async def reply_msg(self):
        return await self.e.get_reply_message()

    async def target(self):
        """Cavab verilən mesajın sahibi, yaxud arqumentdəki @user / id."""
        self.rest = self.parts
        r = await self.e.get_reply_message()
        if r:
            return await r.get_sender()
        if self.parts:
            a = self.parts[0]
            try:
                ent = await self.client.get_entity(int(a) if re.fullmatch(r"-?\d+", a) else a)
                self.rest = self.parts[1:]
                return ent
            except Exception:
                pass
        if self.e.is_private:
            return await self.e.get_chat()
        return None


async def send_copy(client, dest, msg):
    """Mesajı göndərir. 1 dəfəlik (ttl) media referansla göndərilə bilmir, ona görə endirilib yenidən yüklənir."""
    media = getattr(msg, "media", None)
    if media is not None and getattr(media, "ttl_seconds", None):
        path = await msg.download_media(file=os.path.join(DATA_DIR, f"cp_{msg.id}_{int(time.time())}"))
        if not path:
            raise RuntimeError("media endirilə bilmədi")
        try:
            return await client.send_file(
                dest, path, caption=msg.raw_text or "",
                voice_note=bool(msg.voice), video_note=bool(msg.video_note),
                supports_streaming=bool(msg.video))
        finally:
            try:
                os.remove(path)
            except Exception:
                pass
    return await client.send_message(dest, msg)


async def text_arg(c: Ctx) -> str:
    if c.args:
        return c.args
    r = await c.reply_msg()
    return (r.raw_text or "") if r else ""


# --------------------------------------------------------------------------- #
#  UserBot
# --------------------------------------------------------------------------- #
class UserBot:
    def __init__(self, uid: int, client: TelegramClient, settings: dict, api_id: int, api_hash: str):
        self.uid, self.client, self.s = uid, client, settings
        self.api_id, self.api_hash = api_id, api_hash
        self.me = None
        self.started = time.time()
        self.afk_seen: dict[int, float] = {}
        self.tasks: set[asyncio.Task] = set()
        self._last_name = None
        self._last_bio = None

    # ---- yaşam dövrü
    async def setup(self):
        c = self.client
        c.parse_mode = "html"
        self.me = await c.get_me()
        c.add_event_handler(self.on_out, events.NewMessage(outgoing=True))
        c.add_event_handler(self.on_in, events.NewMessage(incoming=True))
        for r in list(self.s["reminders"]):
            self.schedule(r)

    def shutdown(self):
        for t in list(self.tasks):
            t.cancel()

    def save(self):
        db.save_settings(self.uid, self.s)

    def now(self) -> datetime:
        return datetime.now(get_tz(self.s["tz"]))

    # ---- saat funksiyaları
    async def apply_name_clock(self):
        s = self.s
        t = stylize(self.now().strftime("%H:%M"), s["saat_style"])
        name = s["saat_fmt"].replace("{time}", t).replace("{name}", s["base_first"] or "")[:64].strip()
        if name and name != self._last_name:
            await self.client(tlf.account.UpdateProfileRequest(first_name=name))
            self._last_name = name

    async def apply_bio_clock(self):
        s = self.s
        t = stylize(self.now().strftime("%H:%M"), s["saat_style"])
        lim = 140 if getattr(self.me, "premium", False) else 70
        base = s["base_bio"] or ""

        def build(b):
            return s["bsaat_fmt"].replace("{time}", t).replace("{bio}", b)

        txt = build(base)
        if len(txt) > lim:
            over = len(txt) - lim
            base = base[:max(0, len(base) - over - 1)].rstrip() + ("…" if len(base) > over + 1 else "")
            txt = build(base)[:lim]
        if txt != self._last_bio:
            await self.client(tlf.account.UpdateProfileRequest(about=txt))
            self._last_bio = txt

    async def tick(self):
        s = self.s
        try:
            if s["cloned"]:
                return
            if s["saat"]:
                await self.apply_name_clock()
            if s["bsaat"]:
                await self.apply_bio_clock()
        except errors.FloodWaitError as e:
            log.warning("flood wait %ss (uid=%s)", e.seconds, self.uid)
        except errors.UnauthorizedError:
            log.warning("sessiya ləğv olunub (uid=%s)", self.uid)
            await stop_userbot(self.uid)
            db.delete(self.uid)
        except Exception as e:
            log.warning("saat xətası (uid=%s): %s", self.uid, e)

    async def restore_profile(self):
        """Çıxışdan əvvəl saatı ad/bio-dan təmizləyir."""
        try:
            if self.s["saat"] and self.s["base_first"] and not self.s["cloned"]:
                await self.client(tlf.account.UpdateProfileRequest(first_name=self.s["base_first"]))
            if self.s["bsaat"] and self.s["base_bio"] is not None and not self.s["cloned"]:
                await self.client(tlf.account.UpdateProfileRequest(about=self.s["base_bio"]))
        except Exception:
            pass

    # ---- xatırlatmalar
    def schedule(self, rem: dict):
        t = asyncio.create_task(self._remind(rem))
        self.tasks.add(t)
        t.add_done_callback(self.tasks.discard)

    async def _remind(self, rem: dict):
        await asyncio.sleep(max(0, rem["at"] - time.time()))
        if rem not in self.s["reminders"]:
            return
        try:
            await self.client.send_message("me", f"⏰ <b>Xatırlatma:</b> {esc(rem['text'])}")
        finally:
            if rem in self.s["reminders"]:
                self.s["reminders"].remove(rem)
                self.save()

    # ---- gedən mesajlar (əmrlər)
    async def on_out(self, e):
        text = e.raw_text or ""
        p = self.s["prefix"]
        if not text.startswith(p) or len(text) <= len(p):
            return
        m = re.match(r"^\s*(\S+)\s*(.*)$", text[len(p):], re.S)
        if not m:
            return
        name, args = m.group(1).lower(), m.group(2)
        cm = REGISTRY.get(name)
        if not cm:
            return
        if cm.name in self.s["disabled"] and cm.name not in PROTECTED:
            try:
                await e.edit(f"⛔ <code>{esc(cm.name)}</code> söndürülüb. Yandırmaq üçün: <code>{p}on {esc(cm.name)}</code>")
            except Exception:
                pass
            return
        ctx = Ctx(self, e, name, args)
        try:
            await cm.fn(ctx)
        except errors.FloodWaitError as ex:
            await self._err(e, f"Flood limit: {ex.seconds} san gözlə")
        except errors.MessageNotModifiedError:
            pass
        except Exception as ex:
            log.exception("əmr xətası: %s", name)
            await self._err(e, f"{type(ex).__name__}: {ex}")

    @staticmethod
    async def _err(e, text: str):
        try:
            await e.edit(f"❌ <b>Xəta:</b> <code>{esc(text)[:300]}</code>")
        except Exception:
            pass

    # ---- 1 dəfəlik (view-once / self-destruct) mediaların saxlanması
    @staticmethod
    def _is_ttl(e) -> bool:
        media = getattr(e.message, "media", None)
        return bool(media is not None and getattr(media, "ttl_seconds", None))

    async def save_ttl(self, e):
        """Gələn 1 dəfəlik şəkil/video/səs/dairəvi videonu endirib Saxlanmışlara (Saved Messages) göndərir."""
        path = None
        try:
            sender = await e.get_sender()
            sid = getattr(sender, "id", 0)
            name = fullname(sender) if sender else "?"
            uname = f" (@{sender.username})" if getattr(sender, "username", None) else ""
            if e.voice:
                kind = "🎙 Səs"
            elif e.video_note:
                kind = "⭕ Dairəvi video"
            elif e.video:
                kind = "🎞 Video"
            elif e.photo:
                kind = "🖼 Şəkil"
            else:
                kind = "📎 Fayl"
            caption = (
                f"🔥 <b>1 dəfəlik {kind}</b> saxlanıldı\n"
                f"👤 <a href=\"tg://user?id={sid}\">{esc(name)}</a>{esc(uname)}\n"
                f"🆔 <code>{sid}</code>\n"
                f"🕒 {self.now().strftime('%d.%m.%Y %H:%M:%S')}"
            )
            path = await e.download_media(file=os.path.join(DATA_DIR, f"ttl_{self.uid}_{e.id}"))
            if not path:
                raise RuntimeError("media endirilə bilmədi")
            if e.video_note:  # dairəvi videoda başlıq (caption) olmur
                await self.client.send_file("me", path, video_note=True)
                await self.client.send_message("me", caption, link_preview=False)
            else:
                await self.client.send_file(
                    "me", path, caption=caption,
                    voice_note=bool(e.voice), supports_streaming=bool(e.video))
        except Exception as ex:
            log.warning("ttl saxlanmadı (uid=%s): %s", self.uid, ex)
            try:
                await self.client.send_message("me", f"❌ 1 dəfəlik media saxlanmadı: <code>{esc(ex)}</code>")
            except Exception:
                pass
        finally:
            if path:
                try:
                    os.remove(path)
                except Exception:
                    pass

    # ---- gələn mesajlar (afk, filter, autoread)
    async def on_in(self, e):
        s = self.s
        # 1 dəfəlik media -> ayrıca tapşırıq kimi (digər funksiyaları gecikdirməsin)
        try:
            if s.get("ttlsave", True) and e.is_private and self._is_ttl(e):
                t = asyncio.create_task(self.save_ttl(e))
                self.tasks.add(t)
                t.add_done_callback(self.tasks.discard)
        except Exception as ex:
            log.debug("ttl yoxlama: %s", ex)
        try:
            if s["autoread"] and e.is_private:
                await e.mark_read()
            sender = await e.get_sender()
            if sender is None or getattr(sender, "bot", False) or getattr(sender, "id", 0) in (777000, self.me.id):
                return
            flt = s["filters"].get(str(e.chat_id))
            if flt and e.raw_text:
                low = e.raw_text.lower()
                for word, reply in flt.items():
                    if word in low:
                        await e.reply(reply, parse_mode=None)
                        break
            if s["afk"] and (e.is_private or e.mentioned):
                if time.time() - self.afk_seen.get(e.chat_id, 0) > 600:
                    self.afk_seen[e.chat_id] = time.time()
                    reason = f"\nSəbəb: {esc(s['afk_reason'])}" if s["afk_reason"] else ""
                    await e.reply(f"💤 Hazırda AFK-yam ({human(time.time() - s['afk_since'])} əvvəldən).{reason}")
        except Exception as ex:
            log.debug("on_in: %s", ex)


# =========================================================================== #
#  ƏMRLƏR
# =========================================================================== #

# ------------------------------- PROFİL ------------------------------------ #
@cmd("saat", "Profil", "Adın qabağına canlı saat qoyur (hər dəqiqə yenilənir)", "", ("clock",))
async def c_saat(c: Ctx):
    if c.s["cloned"]:
        return await c.edit("⚠️ Clone aktivdir. Əvvəl <code>.unclone</code> yaz.")
    if not c.s["saat"]:
        me = await c.client.get_me()
        c.s["base_first"] = me.first_name or ""
    c.s["saat"] = True
    c.ub._last_name = None
    c.ub.save()
    await c.ub.apply_name_clock()
    await c.edit(f"🕒 Ad saatı <b>aktivdir</b> ({esc(c.s['tz'])}).\nFormat: <code>{esc(c.s['saat_fmt'])}</code>")


@cmd("saatoff", "Profil", "Ad saatını söndürür və adı bərpa edir")
async def c_saatoff(c: Ctx):
    if not c.s["saat"]:
        return await c.edit("ℹ️ Ad saatı onsuz da söndürülüb.")
    c.s["saat"] = False
    base = c.s["base_first"]
    c.s["base_first"] = None
    c.ub._last_name = None
    c.ub.save()
    if base and not c.s["cloned"]:
        await c.client(tlf.account.UpdateProfileRequest(first_name=base))
    await c.edit("🕒 Ad saatı <b>söndürüldü</b>, ad bərpa olundu.")


@cmd("bsaat", "Profil", "Bio-ya canlı saat qoyur", "", ("bioclock",))
async def c_bsaat(c: Ctx):
    if c.s["cloned"]:
        return await c.edit("⚠️ Clone aktivdir. Əvvəl <code>.unclone</code> yaz.")
    if not c.s["bsaat"]:
        full = await c.client(tlf.users.GetFullUserRequest("me"))
        c.s["base_bio"] = full.full_user.about or ""
    c.s["bsaat"] = True
    c.ub._last_bio = None
    c.ub.save()
    await c.ub.apply_bio_clock()
    await c.edit("🕒 Bio saatı <b>aktivdir</b>.")


@cmd("bsaatoff", "Profil", "Bio saatını söndürür və bio-nu bərpa edir")
async def c_bsaatoff(c: Ctx):
    if not c.s["bsaat"]:
        return await c.edit("ℹ️ Bio saatı onsuz da söndürülüb.")
    c.s["bsaat"] = False
    base = c.s["base_bio"]
    c.s["base_bio"] = None
    c.ub._last_bio = None
    c.ub.save()
    if base is not None and not c.s["cloned"]:
        await c.client(tlf.account.UpdateProfileRequest(about=base))
    await c.edit("🕒 Bio saatı <b>söndürüldü</b>, bio bərpa olundu.")


@cmd("saatfmt", "Profil", "Ad saatının formatı. {time} və {name} yaz; sıfırlamaq: reset",
     "🕒{time} | {name}")
async def c_saatfmt(c: Ctx):
    if not c.args:
        return await c.edit(f"Cari format: <code>{esc(c.s['saat_fmt'])}</code>\nNümunə: <code>.saatfmt 🕒{{time}} | {{name}}</code>")
    if c.args.lower() == "reset":
        c.s["saat_fmt"] = DEFAULTS["saat_fmt"]
    elif "{time}" not in c.args:
        return await c.edit("❌ Formatda <code>{time}</code> olmalıdır.")
    else:
        c.s["saat_fmt"] = c.args
    c.ub._last_name = None
    c.ub.save()
    if c.s["saat"] and not c.s["cloned"]:
        await c.ub.apply_name_clock()
    await c.edit(f"✅ Format: <code>{esc(c.s['saat_fmt'])}</code>")


@cmd("bsaatfmt", "Profil", "Bio saatının formatı. {time} və {bio} yaz; sıfırlamaq: reset", "{bio} | 🕒 {time}")
async def c_bsaatfmt(c: Ctx):
    if not c.args:
        return await c.edit(f"Cari format: <code>{esc(c.s['bsaat_fmt'])}</code>")
    if c.args.lower() == "reset":
        c.s["bsaat_fmt"] = DEFAULTS["bsaat_fmt"]
    elif "{time}" not in c.args:
        return await c.edit("❌ Formatda <code>{time}</code> olmalıdır.")
    else:
        c.s["bsaat_fmt"] = c.args
    c.ub._last_bio = None
    c.ub.save()
    if c.s["bsaat"] and not c.s["cloned"]:
        await c.ub.apply_bio_clock()
    await c.edit(f"✅ Format: <code>{esc(c.s['bsaat_fmt'])}</code>")


@cmd("saatstyle", "Profil", "Saat rəqəmlərinin üslubu (0-8). Nömrəsiz yazsan nümunələr çıxır", "[nömrə]")
async def c_saatstyle(c: Ctx):
    if not c.parts or not c.parts[0].isdigit():
        lines = [f"<code>{i}</code> → {stylize('12:34', i)}" for i in range(len(STYLES))]
        return await c.edit("<b>Üslublar:</b>\n" + "\n".join(lines))
    c.s["saat_style"] = int(c.parts[0]) % len(STYLES)
    c.ub._last_name = c.ub._last_bio = None
    c.ub.save()
    if not c.s["cloned"]:
        if c.s["saat"]:
            await c.ub.apply_name_clock()
        if c.s["bsaat"]:
            await c.ub.apply_bio_clock()
    await c.edit(f"✅ Üslub: {stylize('12:34', c.s['saat_style'])}")


@cmd("tz", "Profil", "Saat qurşağı (məs: Asia/Baku, Europe/Istanbul)", "[zona]")
async def c_tz(c: Ctx):
    if not c.args:
        return await c.edit(f"🌍 Cari zona: <code>{esc(c.s['tz'])}</code> — indi {c.ub.now():%H:%M}")
    try:
        ZoneInfo(c.args)
    except Exception:
        return await c.edit("❌ Belə zona yoxdur. Nümunə: <code>Asia/Baku</code>")
    c.s["tz"] = c.args
    c.ub._last_name = c.ub._last_bio = None
    c.ub.save()
    await c.edit(f"🌍 Zona: <code>{esc(c.args)}</code> — indi {c.ub.now():%H:%M}")


@cmd("setname", "Profil", "Adı dəyişir", "<yeni ad>")
async def c_setname(c: Ctx):
    if not c.args:
        return await c.edit("❌ Ad yaz.")
    if c.s["saat"] and not c.s["cloned"]:
        c.s["base_first"] = c.args[:64]
        c.ub._last_name = None
        c.ub.save()
        await c.ub.apply_name_clock()
    else:
        await c.client(tlf.account.UpdateProfileRequest(first_name=c.args[:64]))
    await c.edit("✅ Ad dəyişdirildi.")


@cmd("setlast", "Profil", "Soyadı dəyişir (boş yazsan silinir)", "[soyad]")
async def c_setlast(c: Ctx):
    await c.client(tlf.account.UpdateProfileRequest(last_name=c.args[:64]))
    await c.edit("✅ Soyad dəyişdirildi.")


@cmd("setbio", "Profil", "Bio-nu dəyişir", "<mətn>")
async def c_setbio(c: Ctx):
    if c.s["bsaat"] and not c.s["cloned"]:
        c.s["base_bio"] = c.args
        c.ub._last_bio = None
        c.ub.save()
        await c.ub.apply_bio_clock()
    else:
        await c.client(tlf.account.UpdateProfileRequest(about=c.args[:140]))
    await c.edit("✅ Bio dəyişdirildi.")


@cmd("setuser", "Profil", "İstifadəçi adını dəyişir (boş yazsan silinir)", "[username]")
async def c_setuser(c: Ctx):
    await c.client(tlf.account.UpdateUsernameRequest(c.args.lstrip("@")))
    await c.edit("✅ Username dəyişdirildi.")


@cmd("setpfp", "Profil", "Cavab verilən şəkli profil şəkli edir", "[cavab]")
async def c_setpfp(c: Ctx):
    r = await c.reply_msg()
    if not r or not r.media:
        return await c.edit("❌ Şəklə cavab ver.")
    data = await r.download_media(bytes)
    f = await c.client.upload_file(data, file_name="pfp.jpg")
    await c.client(tlf.photos.UploadProfilePhotoRequest(file=f))
    await c.edit("✅ Profil şəkli dəyişdirildi.")


@cmd("delpfp", "Profil", "Son profil şəklini silir (all — hamısını)", "[all]")
async def c_delpfp(c: Ctx):
    everything = c.args.lower() == "all"
    photos = await c.client.get_profile_photos("me", limit=None if everything else 1)
    if not photos:
        return await c.edit("ℹ️ Profil şəkli yoxdur.")
    ids = [utils.get_input_photo(p) for p in photos]
    for i in range(0, len(ids), 100):
        await c.client(tlf.photos.DeletePhotosRequest(id=ids[i:i + 100]))
    await c.edit(f"🗑 {len(ids)} şəkil silindi.")


@cmd("getpfp", "Profil", "İstifadəçinin cari profil şəklini göndərir", "[cavab | @user]")
async def c_getpfp(c: Ctx):
    u = await c.target()
    if u is None:
        return await c.edit("❌ İstifadəçi tapılmadı.")
    data = await c.client.download_profile_photo(u, file=bytes)
    if not data:
        return await c.edit("ℹ️ Profil şəkli yoxdur.")
    bio = io.BytesIO(data)
    bio.name = "pfp.jpg"
    await c.client.send_file(c.e.chat_id, bio, caption=esc(fullname(u)))
    await c.e.delete()


@cmd("clone", "Profil", "İstifadəçinin adını, bio-sunu və şəklini kopyalayır", "[cavab | @user]")
async def c_clone(c: Ctx):
    u = await c.target()
    if not isinstance(u, tlt.User):
        return await c.edit("❌ İstifadəçi tapılmadı. Mesaja cavab ver və ya <code>.clone @user</code> yaz.")
    me = await c.client.get_me()
    if u.id == me.id:
        return await c.edit("❌ Özünü clone edə bilməzsən.")
    s = c.s
    await c.edit("🧬 Clone olunur…")
    if not s["backup"]:
        if s["bsaat"] and s["base_bio"] is not None:
            about = s["base_bio"]
        else:
            about = (await c.client(tlf.users.GetFullUserRequest("me"))).full_user.about or ""
        first = s["base_first"] if (s["saat"] and s["base_first"]) else (me.first_name or "")
        s["backup"] = {"first": first, "last": me.last_name or "", "about": about}
    lim = 140 if getattr(me, "premium", False) else 70
    tfull = (await c.client(tlf.users.GetFullUserRequest(u))).full_user
    await c.client(tlf.account.UpdateProfileRequest(
        first_name=(u.first_name or "User")[:64], last_name=(u.last_name or "")[:64],
        about=(tfull.about or "")[:lim]))
    s["cloned"] = True
    try:
        data = await c.client.download_profile_photo(u, file=bytes)
        if data:
            f = await c.client.upload_file(data, file_name="pfp.jpg")
            res = await c.client(tlf.photos.UploadProfilePhotoRequest(file=f))
            s["clone_photo"] = res.photo.id
    except Exception as ex:
        log.warning("clone şəkli: %s", ex)
    c.ub.save()
    await c.edit(f"🧬 <b>{esc(fullname(u))}</b> clone olundu. Geri qaytarmaq üçün: <code>.unclone</code>")


@cmd("unclone", "Profil", "Clone-dan əvvəlki profili (ad, bio, şəkil) qaytarır")
async def c_unclone(c: Ctx):
    s = c.s
    b = s["backup"]
    if not b:
        return await c.edit("ℹ️ Aktiv clone yoxdur.")
    await c.client(tlf.account.UpdateProfileRequest(
        first_name=(b["first"] or "User")[:64], last_name=b["last"][:64], about=b["about"]))
    if s["clone_photo"]:
        for p in await c.client.get_profile_photos("me", limit=5):
            if p.id == s["clone_photo"]:
                await c.client(tlf.photos.DeletePhotosRequest(id=[utils.get_input_photo(p)]))
                break
    s["backup"], s["cloned"], s["clone_photo"] = None, False, None
    c.ub._last_name = c.ub._last_bio = None
    c.ub.save()
    await c.edit("♻️ Profil bərpa olundu.")


# ------------------------------- MƏLUMAT ----------------------------------- #
@cmd("ping", "Məlumat", "Gecikməni ölçür")
async def c_ping(c: Ctx):
    t0 = time.perf_counter()
    await c.edit("🏓 …")
    ms = (time.perf_counter() - t0) * 1000
    await c.edit(f"🏓 <b>Pong!</b> <code>{ms:.0f} ms</code>")


@cmd("alive", "Məlumat", "Userbotun işlədiyini göstərir")
async def c_alive(c: Ctx):
    await c.edit(
        f"🟢 <b>Userbot işləyir</b> v{__version__}\n"
        f"⏱ Uptime: {human(time.time() - c.ub.started)}\n"
        f"⚙️ Prefiks: <code>{esc(c.s['prefix'])}</code>\n"
        f"📚 Əmr sayı: {len(CMDS)}\n"
        f"🕒 {c.ub.now():%H:%M:%S} ({esc(c.s['tz'])})")


@cmd("id", "Məlumat", "İstifadəçi / çat / mesaj ID-lərini göstərir", "[cavab | @user]")
async def c_id(c: Ctx):
    lines = [f"💬 Çat ID: <code>{c.e.chat_id}</code>", f"✉️ Mesaj ID: <code>{c.e.id}</code>"]
    u = await c.target()
    if u is not None:
        lines.insert(0, f"👤 {esc(fullname(u))}: <code>{u.id}</code>")
    r = await c.reply_msg()
    if r:
        lines.append(f"↩️ Cavab mesajı ID: <code>{r.id}</code>")
    await c.edit("\n".join(lines))


@cmd("info", "Məlumat", "İstifadəçi haqqında ətraflı məlumat", "[cavab | @user]", ("whois",))
async def c_info(c: Ctx):
    u = await c.target()
    if u is None:
        u = await c.client.get_me()
    if not isinstance(u, tlt.User):
        return await c.edit("ℹ️ Bu istifadəçi deyil. Çat üçün <code>.chatinfo</code> yaz.")
    fu = (await c.client(tlf.users.GetFullUserRequest(u))).full_user
    flags = [n for n, ok in (("bot", u.bot), ("premium", getattr(u, "premium", False)),
                             ("verified", u.verified), ("scam", u.scam), ("fake", u.fake)) if ok]
    lines = [
        f"👤 <b>{esc(fullname(u))}</b>",
        f"🆔 <code>{u.id}</code>",
        f"🔗 @{u.username}" if u.username else "🔗 username yoxdur",
        f"📝 {esc(fu.about)}" if fu.about else "📝 bio yoxdur",
        f"👥 Ortaq qrup: {getattr(fu, 'common_chats_count', 0)}",
        f"🏷 {', '.join(flags)}" if flags else "🏷 adi hesab",
        f'<a href="tg://user?id={u.id}">Profilə keç</a>',
    ]
    await c.edit("\n".join(lines))


@cmd("me", "Məlumat", "Öz hesabın haqqında məlumat")
async def c_me(c: Ctx):
    me = await c.client.get_me()
    c.ub.me = me
    lines = [
        f"👤 <b>{esc(fullname(me))}</b>", f"🆔 <code>{me.id}</code>",
        f"🔗 @{me.username}" if me.username else "🔗 username yoxdur",
        f"📞 +{me.phone}" if me.phone else "📞 gizli",
        f"⭐ Premium: {'bəli' if getattr(me, 'premium', False) else 'xeyr'}",
    ]
    await c.edit("\n".join(lines))


@cmd("chatinfo", "Məlumat", "Çat / qrup / kanal haqqında məlumat")
async def c_chatinfo(c: Ctx):
    chat = await c.e.get_chat()
    count = None
    try:
        count = (await c.client.get_participants(chat, limit=0)).total
    except Exception:
        pass
    kind = "kanal" if getattr(chat, "broadcast", False) else "qrup" if not isinstance(chat, tlt.User) else "şəxsi çat"
    lines = [f"💬 <b>{esc(fullname(chat))}</b>", f"🆔 <code>{chat.id}</code>", f"📂 Növ: {kind}"]
    if getattr(chat, "username", None):
        lines.append(f"🔗 @{chat.username}")
    if count is not None:
        lines.append(f"👥 İştirakçı: {count}")
    await c.edit("\n".join(lines))


@cmd("time", "Məlumat", "Saatı göstərir (istəsən zona yaz)", "[zona]")
async def c_time(c: Ctx):
    tz = c.args or c.s["tz"]
    try:
        now = datetime.now(ZoneInfo(tz))
    except Exception:
        return await c.edit("❌ Belə zona yoxdur.")
    await c.edit(f"🕒 <b>{now:%H:%M:%S}</b> — <code>{esc(tz)}</code>")


@cmd("date", "Məlumat", "Bu günün tarixi və həftənin günü")
async def c_date(c: Ctx):
    n = c.ub.now()
    await c.edit(f"📅 <b>{n:%d.%m.%Y}</b>, {DAYS_AZ[n.weekday()]}")


@cmd("uptime", "Məlumat", "Userbotun neçə vaxtdır işlədiyi")
async def c_uptime(c: Ctx):
    await c.edit(f"⏱ Uptime: <b>{human(time.time() - c.ub.started)}</b>")


@cmd("stats", "Məlumat", "Çat statistikası (şəxs, qrup, kanal, bot)")
async def c_stats(c: Ctx):
    await c.edit("📊 Hesablanır…")
    users = groups = chans = bots = unread = 0
    async for d in c.client.iter_dialogs():
        unread += d.unread_count or 0
        if d.is_user:
            if getattr(d.entity, "bot", False):
                bots += 1
            else:
                users += 1
        elif d.is_group:
            groups += 1
        elif d.is_channel:
            chans += 1
    await c.edit(f"📊 <b>Statistika</b>\n👤 Şəxsi: {users}\n👥 Qrup: {groups}\n📢 Kanal: {chans}\n🤖 Bot: {bots}\n📬 Oxunmamış: {unread}")


# ------------------------------- MESAJ ------------------------------------- #
@cmd("del", "Mesaj", "Cavab verilən mesajı (və əmri) silir", "[cavab]", ("d",))
async def c_del(c: Ctx):
    r = await c.reply_msg()
    if r:
        try:
            await r.delete()
        except Exception:
            pass
    await c.e.delete()


@cmd("purge", "Mesaj", "Cavab verilən mesajdan bu günə qədər hamısını silir", "<cavab>")
async def c_purge(c: Ctx):
    r = await c.reply_msg()
    if not r:
        return await c.edit("❌ Silməyə başlanacaq mesaja cavab ver.")
    ids = [m.id async for m in c.client.iter_messages(c.e.chat_id, min_id=r.id - 1)]
    for i in range(0, len(ids), 100):
        try:
            await c.client.delete_messages(c.e.chat_id, ids[i:i + 100])
        except Exception as ex:
            log.warning("purge: %s", ex)
    m = await c.client.send_message(c.e.chat_id, f"🧹 {len(ids)} mesaj silindi.")
    await asyncio.sleep(3)
    await m.delete()


@cmd("purgeme", "Mesaj", "Öz son N mesajını silir", "[N]")
async def c_purgeme(c: Ctx):
    n = min(int(c.parts[0]), 1000) if c.parts and c.parts[0].isdigit() else 10
    ids = [m.id async for m in c.client.iter_messages(c.e.chat_id, from_user="me", limit=n + 1)]
    for i in range(0, len(ids), 100):
        await c.client.delete_messages(c.e.chat_id, ids[i:i + 100])
    m = await c.client.send_message(c.e.chat_id, f"🧹 {max(0, len(ids) - 1)} mesajın silindi.")
    await asyncio.sleep(3)
    await m.delete()


@cmd("edit", "Mesaj", "Cavab verilən öz mesajının mətnini dəyişir", "<yeni mətn>")
async def c_edit(c: Ctx):
    r = await c.reply_msg()
    if not r or not r.out:
        return await c.edit("❌ Öz mesajına cavab ver.")
    if not c.args:
        return await c.edit("❌ Yeni mətn yaz.")
    await r.edit(esc(c.args))
    await c.e.delete()


@cmd("save", "Mesaj", "Cavab verilən mesajı Saxlanmışlara (Saved Messages) göndərir", "<cavab>")
async def c_save(c: Ctx):
    r = await c.reply_msg()
    if not r:
        return await c.edit("❌ Mesaja cavab ver.")
    await send_copy(c.client, "me", r)
    await c.flash("✅ Saxlanıldı.", 2)


@cmd("fwd", "Mesaj", "Cavab verilən mesajı başqa çata yönləndirir", "<@çat> <cavab>")
async def c_fwd(c: Ctx):
    r = await c.reply_msg()
    if not r or not c.parts:
        return await c.edit("❌ Mesaja cavab ver və çatı yaz: <code>.fwd @kanal</code>")
    dest = int(c.parts[0]) if re.fullmatch(r"-?\d+", c.parts[0]) else c.parts[0]
    await c.client.forward_messages(dest, r)
    await c.flash("✅ Yönləndirildi.", 2)


@cmd("copy", "Mesaj", "Cavab verilən mesajı 'yönləndirildi' yazısız təkrar göndərir", "<cavab>")
async def c_copy(c: Ctx):
    r = await c.reply_msg()
    if not r:
        return await c.edit("❌ Mesaja cavab ver.")
    await send_copy(c.client, c.e.chat_id, r)
    await c.e.delete()


@cmd("type", "Mesaj", "Mətni yazılma effekti ilə göndərir", "<mətn>")
async def c_type(c: Ctx):
    t = await text_arg(c)
    if not t:
        return await c.edit("❌ Mətn yaz.")
    step = max(1, len(t) // 25)
    for i in range(step, len(t), step):
        await c.e.edit(esc(t[:i]) + "▒")
        await asyncio.sleep(0.15)
    await c.e.edit(esc(t))


def _fmt_cmd(name: str, desc: str, wrap, aliases: tuple = ()):
    @cmd(name, "Mesaj", desc, "<mətn | cavab>", aliases)
    async def _f(c: Ctx):
        t = await text_arg(c)
        if not t:
            return await c.edit("❌ Mətn yoxdur.")
        await c.edit(wrap(t))
    return _f


_fmt_cmd("bold", "Mətni qalın edir", lambda t: f"<b>{esc(t)}</b>", ("b",))
_fmt_cmd("italic", "Mətni əyri edir", lambda t: f"<i>{esc(t)}</i>", ("i",))
_fmt_cmd("mono", "Mətni monospace edir", lambda t: f"<code>{esc(t)}</code>")
_fmt_cmd("strike", "Mətni üstündən xətləyir", lambda t: f"<s>{esc(t)}</s>")
_fmt_cmd("under", "Mətnin altından xətt çəkir", lambda t: f"<u>{esc(t)}</u>")
_fmt_cmd("spoiler", "Mətni gizlədir (spoiler)", lambda t: f"<tg-spoiler>{esc(t)}</tg-spoiler>")
_fmt_cmd("upper", "BÖYÜK hərflərlə", lambda t: esc(t.upper()))
_fmt_cmd("lower", "kiçik hərflərlə", lambda t: esc(t.lower()))
_fmt_cmd("title", "Hər Sözün Baş Hərfi Böyük", lambda t: esc(t.title()))
_fmt_cmd("rev", "Mətni tərsinə çevirir", lambda t: esc(t[::-1]), ("reverse",))
_fmt_cmd("mock", "mOcK mətn (növbəli hərflər)",
         lambda t: esc("".join(ch.upper() if i % 2 else ch.lower() for i, ch in enumerate(t))))


# ------------------------------- QRUP -------------------------------------- #
@cmd("ban", "Qrup", "İstifadəçini qadağan edir", "[cavab | @user]")
async def c_ban(c: Ctx):
    u = await c.target()
    if u is None or c.e.is_private:
        return await c.edit("❌ Qrupda istifadəçiyə cavab ver.")
    await c.client.edit_permissions(c.e.chat_id, u, view_messages=False)
    await c.edit(f"🔨 <b>{esc(fullname(u))}</b> qadağan olundu.")


@cmd("unban", "Qrup", "Qadağanı qaldırır", "[cavab | @user]")
async def c_unban(c: Ctx):
    u = await c.target()
    if u is None or c.e.is_private:
        return await c.edit("❌ İstifadəçi göstər.")
    await c.client.edit_permissions(c.e.chat_id, u, view_messages=True)
    await c.edit(f"✅ <b>{esc(fullname(u))}</b> qadağası qaldırıldı.")


@cmd("kick", "Qrup", "İstifadəçini qrupdan çıxarır (geri qayıda bilər)", "[cavab | @user]")
async def c_kick(c: Ctx):
    u = await c.target()
    if u is None or c.e.is_private:
        return await c.edit("❌ İstifadəçi göstər.")
    await c.client.kick_participant(c.e.chat_id, u)
    await c.edit(f"👢 <b>{esc(fullname(u))}</b> qrupdan çıxarıldı.")


@cmd("mute", "Qrup", "İstifadəçini susdurur (vaxt: 10m, 2h, 1d)", "[cavab | @user] [vaxt]")
async def c_mute(c: Ctx):
    u = await c.target()
    if u is None or c.e.is_private:
        return await c.edit("❌ İstifadəçi göstər.")
    secs = parse_dur(" ".join(c.rest))
    until = datetime.now(timezone.utc) + timedelta(seconds=secs) if secs else None
    await c.client.edit_permissions(c.e.chat_id, u, until_date=until, send_messages=False)
    await c.edit(f"🔇 <b>{esc(fullname(u))}</b> susduruldu" + (f" ({human(secs)})." if secs else " (müddətsiz)."))


@cmd("unmute", "Qrup", "Susdurmanı qaldırır", "[cavab | @user]")
async def c_unmute(c: Ctx):
    u = await c.target()
    if u is None or c.e.is_private:
        return await c.edit("❌ İstifadəçi göstər.")
    await c.client.edit_permissions(c.e.chat_id, u, send_messages=True)
    await c.edit(f"🔊 <b>{esc(fullname(u))}</b> artıq yaza bilər.")


@cmd("promote", "Qrup", "Admin edir (istəsən titul yaz)", "[cavab | @user] [titul]")
async def c_promote(c: Ctx):
    u = await c.target()
    if u is None or c.e.is_private:
        return await c.edit("❌ İstifadəçi göstər.")
    kw = {"is_admin": True, "add_admins": False}
    if c.rest:
        kw["title"] = " ".join(c.rest)[:16]
    await c.client.edit_admin(c.e.chat_id, u, **kw)
    await c.edit(f"⭐ <b>{esc(fullname(u))}</b> admin edildi.")


@cmd("demote", "Qrup", "Adminlikdən çıxarır", "[cavab | @user]")
async def c_demote(c: Ctx):
    u = await c.target()
    if u is None or c.e.is_private:
        return await c.edit("❌ İstifadəçi göstər.")
    await c.client.edit_admin(c.e.chat_id, u, is_admin=False)
    await c.edit(f"⬇️ <b>{esc(fullname(u))}</b> adminlikdən çıxarıldı.")


async def _list_members(c: Ctx, flt, title: str):
    lines = []
    async for u in c.client.iter_participants(c.e.chat_id, filter=flt, limit=200):
        lines.append(f"• {esc(fullname(u))}" + (f" (@{u.username})" if u.username else ""))
    await c.edit(f"<b>{title} ({len(lines)}):</b>\n" + ("\n".join(lines) or "—"))


@cmd("admins", "Qrup", "Qrupun adminlərini göstərir")
async def c_admins(c: Ctx):
    await _list_members(c, tlt.ChannelParticipantsAdmins(), "👮 Adminlər")


@cmd("bots", "Qrup", "Qrupdakı botları göstərir")
async def c_bots(c: Ctx):
    await _list_members(c, tlt.ChannelParticipantsBots(), "🤖 Botlar")


@cmd("members", "Qrup", "İştirakçı sayını göstərir")
async def c_members(c: Ctx):
    total = (await c.client.get_participants(c.e.chat_id, limit=0)).total
    await c.edit(f"👥 İştirakçı sayı: <b>{total}</b>")


@cmd("pin", "Qrup", "Cavab verilən mesajı sancır (loud — bildirişlə)", "[loud] <cavab>")
async def c_pin(c: Ctx):
    r = await c.reply_msg()
    if not r:
        return await c.edit("❌ Mesaja cavab ver.")
    await c.client.pin_message(c.e.chat_id, r.id, notify=c.args.lower() == "loud")
    await c.flash("📌 Sancıldı.", 2)


@cmd("unpin", "Qrup", "Cavab verilən mesajın sancağını qaldırır", "<cavab>")
async def c_unpin(c: Ctx):
    r = await c.reply_msg()
    if not r:
        return await c.edit("❌ Mesaja cavab ver.")
    await c.client.unpin_message(c.e.chat_id, r.id)
    await c.flash("📍 Sancaq qaldırıldı.", 2)


@cmd("unpinall", "Qrup", "Bütün sancaqları qaldırır")
async def c_unpinall(c: Ctx):
    await c.client.unpin_message(c.e.chat_id)
    await c.flash("📍 Bütün sancaqlar qaldırıldı.", 2)


@cmd("link", "Qrup", "Qrupun dəvət linkini göstərir")
async def c_link(c: Ctx):
    chat = await c.e.get_chat()
    if getattr(chat, "username", None):
        link = f"https://t.me/{chat.username}"
    else:
        link = (await c.client(tlf.messages.ExportChatInviteRequest(peer=chat))).link
    await c.edit(f"🔗 {esc(link)}")


@cmd("setchatname", "Qrup", "Qrupun adını dəyişir", "<ad>")
async def c_setchatname(c: Ctx):
    if not c.args:
        return await c.edit("❌ Ad yaz.")
    chat = await c.e.get_chat()
    if isinstance(chat, tlt.Channel):
        await c.client(tlf.channels.EditTitleRequest(channel=chat, title=c.args))
    else:
        await c.client(tlf.messages.EditChatTitleRequest(chat_id=chat.id, title=c.args))
    await c.flash("✅ Ad dəyişdirildi.", 2)


@cmd("setchatdesc", "Qrup", "Qrupun təsvirini dəyişir", "<mətn>")
async def c_setchatdesc(c: Ctx):
    chat = await c.e.get_chat()
    await c.client(tlf.messages.EditChatAboutRequest(peer=chat, about=c.args))
    await c.flash("✅ Təsvir dəyişdirildi.", 2)


@cmd("slow", "Qrup", "Yavaş rejim (0,10,30,60,300,900,3600 san)", "<saniyə>")
async def c_slow(c: Ctx):
    n = int(c.parts[0]) if c.parts and c.parts[0].isdigit() else -1
    if n not in (0, 10, 30, 60, 300, 900, 3600):
        return await c.edit("❌ Dəyərlər: 0, 10, 30, 60, 300, 900, 3600")
    chat = await c.e.get_chat()
    await c.client(tlf.channels.ToggleSlowModeRequest(channel=chat, seconds=n))
    await c.edit(f"🐢 Yavaş rejim: {n} san" if n else "🐇 Yavaş rejim söndürüldü.")


@cmd("leave", "Qrup", "Qrupdan / kanaldan çıxır (təsdiq üçün: .leave yes)", "yes")
async def c_leave(c: Ctx):
    if c.args.lower() != "yes":
        return await c.edit("⚠️ Əminsənsə: <code>.leave yes</code>")
    await c.edit("👋 Çıxıram…")
    await c.client.delete_dialog(c.e.chat_id)


@cmd("join", "Qrup", "Link və ya username ilə qrupa qoşulur", "<link | @username>")
async def c_join(c: Ctx):
    if not c.args:
        return await c.edit("❌ Link yaz.")
    m = re.search(r"(?:joinchat/|\+)([\w-]+)$", c.args.strip())
    if m:
        await c.client(tlf.messages.ImportChatInviteRequest(m.group(1)))
    else:
        await c.client(tlf.channels.JoinChannelRequest(c.args.strip().split("/")[-1].lstrip("@")))
    await c.edit("✅ Qoşuldum.")


# ------------------------------- AVTO -------------------------------------- #
@cmd("afk", "Avto", "AFK rejimi: sənə yazanlara avtomatik cavab verir", "[səbəb]")
async def c_afk(c: Ctx):
    c.s.update(afk=True, afk_reason=c.args, afk_since=time.time())
    c.ub.afk_seen.clear()
    c.ub.save()
    await c.edit("💤 AFK rejimi <b>aktivdir</b>." + (f"\nSəbəb: {esc(c.args)}" if c.args else ""))


@cmd("unafk", "Avto", "AFK rejimini söndürür")
async def c_unafk(c: Ctx):
    if not c.s["afk"]:
        return await c.edit("ℹ️ AFK onsuz da söndürülüb.")
    dur = human(time.time() - c.s["afk_since"])
    c.s["afk"] = False
    c.ub.save()
    await c.edit(f"👋 Geri qayıtdın! AFK müddəti: {dur}")


@cmd("autoread", "Avto", "Şəxsi mesajları avtomatik oxunmuş edir")
async def c_autoread(c: Ctx):
    c.s["autoread"] = True
    c.ub.save()
    await c.edit("👁 Avto-oxu <b>aktivdir</b>.")


@cmd("autoreadoff", "Avto", "Avto-oxunu söndürür")
async def c_autoreadoff(c: Ctx):
    c.s["autoread"] = False
    c.ub.save()
    await c.edit("👁 Avto-oxu <b>söndürüldü</b>.")


@cmd("ttl", "Avto", "1 dəfəlik şəkil/video/səsi avtomatik Saxlanmışlara atır (default: aktiv)", "", ("birdefelik",))
async def c_ttl(c: Ctx):
    c.s["ttlsave"] = True
    c.ub.save()
    await c.edit("🔥 1 dəfəlik medianı avto-saxlama <b>aktivdir</b>. Gələnlər «Saxlanmışlar»a düşəcək.")


@cmd("ttloff", "Avto", "1 dəfəlik medianın avto-saxlanmasını söndürür")
async def c_ttloff(c: Ctx):
    c.s["ttlsave"] = False
    c.ub.save()
    await c.edit("🔥 1 dəfəlik medianı avto-saxlama <b>söndürüldü</b>.")


@cmd("filter", "Avto", "Bu çatda söz üçün avto cavab qoyur", "<söz> | <cavab>")
async def c_filter(c: Ctx):
    if "|" not in c.args:
        return await c.edit("❌ Format: <code>.filter salam | Salam, necəsən?</code>")
    word, reply = (x.strip() for x in c.args.split("|", 1))
    if not word or not reply:
        return await c.edit("❌ Söz və cavab boş ola bilməz.")
    c.s["filters"].setdefault(str(c.e.chat_id), {})[word.lower()] = reply
    c.ub.save()
    await c.edit(f"✅ Filtr əlavə olundu: <code>{esc(word)}</code>")


@cmd("filters", "Avto", "Bu çatdakı filtrlərin siyahısı")
async def c_filters(c: Ctx):
    f = c.s["filters"].get(str(c.e.chat_id), {})
    if not f:
        return await c.edit("ℹ️ Bu çatda filtr yoxdur.")
    await c.edit("<b>🔎 Filtrlər:</b>\n" + "\n".join(f"• <code>{esc(k)}</code> → {esc(v[:50])}" for k, v in f.items()))


@cmd("stop", "Avto", "Filtri silir", "<söz>")
async def c_stop(c: Ctx):
    f = c.s["filters"].get(str(c.e.chat_id), {})
    if c.args.lower() in f:
        del f[c.args.lower()]
        c.ub.save()
        return await c.edit("🗑 Filtr silindi.")
    await c.edit("❌ Belə filtr yoxdur.")


# ------------------------------- QEYD -------------------------------------- #
@cmd("note", "Qeyd", "Qeyd saxlayır (mətn yaz və ya mesaja cavab ver)", "<ad> [mətn | cavab]")
async def c_note(c: Ctx):
    parts = c.args.split(None, 1)
    if not parts:
        return await c.edit("❌ Qeydin adını yaz.")
    name = parts[0].lower()
    r = await c.reply_msg()
    if r:
        saved = await c.client.send_message("me", r)
        c.s["notes"][name] = {"saved": saved.id}
    elif len(parts) > 1:
        c.s["notes"][name] = {"text": parts[1]}
    else:
        return await c.edit("❌ Mətn yaz və ya mesaja cavab ver.")
    c.ub.save()
    await c.edit(f"📝 Qeyd saxlandı: <code>{esc(name)}</code>")


@cmd("get", "Qeyd", "Qeydi göndərir", "<ad>")
async def c_get(c: Ctx):
    n = c.s["notes"].get(c.args.lower())
    if not n:
        return await c.edit("❌ Belə qeyd yoxdur.")
    if "text" in n:
        await c.client.send_message(c.e.chat_id, n["text"], parse_mode=None)
    else:
        m = await c.client.get_messages("me", ids=n["saved"])
        if not m:
            return await c.edit("❌ Qeydin mənbə mesajı silinib.")
        await c.client.send_message(c.e.chat_id, m)
    await c.e.delete()


@cmd("notes", "Qeyd", "Bütün qeydlərin siyahısı")
async def c_notes(c: Ctx):
    if not c.s["notes"]:
        return await c.edit("ℹ️ Qeyd yoxdur.")
    await c.edit("<b>📝 Qeydlər:</b>\n" + "\n".join(f"• <code>{esc(k)}</code>" for k in c.s["notes"]))


@cmd("delnote", "Qeyd", "Qeydi silir", "<ad>")
async def c_delnote(c: Ctx):
    if c.s["notes"].pop(c.args.lower(), None) is None:
        return await c.edit("❌ Belə qeyd yoxdur.")
    c.ub.save()
    await c.edit("🗑 Qeyd silindi.")


@cmd("todo", "Qeyd", "Tapşırıq əlavə edir", "<mətn>")
async def c_todo(c: Ctx):
    if not c.args:
        return await c.edit("❌ Tapşırığı yaz.")
    c.s["todos"].append({"t": c.args, "d": False})
    c.ub.save()
    await c.edit(f"➕ Əlavə olundu (#{len(c.s['todos'])}).")


@cmd("todos", "Qeyd", "Tapşırıqların siyahısı")
async def c_todos(c: Ctx):
    if not c.s["todos"]:
        return await c.edit("ℹ️ Tapşırıq yoxdur.")
    await c.edit("<b>🗒 Tapşırıqlar:</b>\n" + "\n".join(
        f"{i}. {'✅' if t['d'] else '⬜'} {esc(t['t'])}" for i, t in enumerate(c.s["todos"], 1)))


@cmd("done", "Qeyd", "Tapşırığı tamamlandı kimi işarələyir", "<nömrə>")
async def c_done(c: Ctx):
    if not c.parts or not c.parts[0].isdigit() or not 1 <= int(c.parts[0]) <= len(c.s["todos"]):
        return await c.edit("❌ Düzgün nömrə yaz.")
    c.s["todos"][int(c.parts[0]) - 1]["d"] = True
    c.ub.save()
    await c.edit("✅ Tamamlandı.")


@cmd("deltodo", "Qeyd", "Tapşırığı silir (all — hamısını)", "<nömrə | all>")
async def c_deltodo(c: Ctx):
    if c.args.lower() == "all":
        c.s["todos"].clear()
    elif c.parts and c.parts[0].isdigit() and 1 <= int(c.parts[0]) <= len(c.s["todos"]):
        c.s["todos"].pop(int(c.parts[0]) - 1)
    else:
        return await c.edit("❌ Düzgün nömrə yaz.")
    c.ub.save()
    await c.edit("🗑 Silindi.")


@cmd("remind", "Qeyd", "Xatırlatma qurur (Saxlanmışlara yazır)", "<vaxt: 10m, 2h30m> <mətn>")
async def c_remind(c: Ctx):
    parts = c.args.split(None, 1)
    secs = parse_dur(parts[0]) if parts else 0
    if not secs or len(parts) < 2:
        return await c.edit("❌ Format: <code>.remind 30m çayı dəmlə</code>")
    rem = {"at": time.time() + secs, "text": parts[1]}
    c.s["reminders"].append(rem)
    c.ub.save()
    c.ub.schedule(rem)
    await c.edit(f"⏰ {human(secs)} sonra xatırladacağam.")


@cmd("reminders", "Qeyd", "Aktiv xatırlatmaların siyahısı")
async def c_reminders(c: Ctx):
    if not c.s["reminders"]:
        return await c.edit("ℹ️ Xatırlatma yoxdur.")
    await c.edit("<b>⏰ Xatırlatmalar:</b>\n" + "\n".join(
        f"{i}. {human(r['at'] - time.time())} sonra — {esc(r['text'])}" for i, r in enumerate(c.s["reminders"], 1)))


@cmd("delremind", "Qeyd", "Xatırlatmanı ləğv edir", "<nömrə>")
async def c_delremind(c: Ctx):
    if not c.parts or not c.parts[0].isdigit() or not 1 <= int(c.parts[0]) <= len(c.s["reminders"]):
        return await c.edit("❌ Düzgün nömrə yaz.")
    c.s["reminders"].pop(int(c.parts[0]) - 1)
    c.ub.save()
    await c.edit("🗑 Xatırlatma ləğv edildi.")


# ------------------------------- ALƏT -------------------------------------- #
@cmd("calc", "Alət", "Kalkulyator (+ - * / ** % sqrt sin cos log pi …)", "<ifadə>", ("hesabla",))
async def c_calc(c: Ctx):
    expr = (await text_arg(c)).replace("^", "**").replace("×", "*").replace("÷", "/")
    if not expr:
        return await c.edit("❌ İfadə yaz: <code>.calc 2*(3+4)</code>")
    try:
        res = safe_eval(ast.parse(expr, mode="eval"))
    except ZeroDivisionError:
        return await c.edit("❌ Sıfıra bölmək olmaz.")
    except Exception as ex:
        return await c.edit(f"❌ Hesablana bilmədi: {esc(ex)}")
    if isinstance(res, float) and res.is_integer() and abs(res) < 1e15:
        res = int(res)
    await c.edit(f"🧮 <code>{esc(expr)}</code> = <b>{esc(res)}</b>")


@cmd("tr", "Alət", "Tərcümə (default: az). Cavab ver və ya mətn yaz", "[dil] <mətn | cavab>", ("translate",))
async def c_tr(c: Ctx):
    lang, text = "az", c.args
    m = re.match(r"^([a-zA-Z]{2}(?:-[a-zA-Z]{2,4})?)(?:\s+(.*))?$", c.args, re.S)
    r = await c.reply_msg()
    if m and (m.group(2) or r):
        lang, text = m.group(1).lower(), m.group(2) or ""
    if not text and r:
        text = r.raw_text or ""
    if not text:
        return await c.edit("❌ Mətn yoxdur. Nümunə: <code>.tr en Salam</code>")
    data = await http_json("https://translate.googleapis.com/translate_a/single",
                           client="gtx", sl="auto", tl=lang, dt="t", q=text)
    out = "".join(p[0] for p in data[0] if p and p[0])
    await c.edit(f"🌐 <b>{esc(data[2])} → {esc(lang)}</b>\n{esc(out)}")


@cmd("weather", "Alət", "Hava proqnozu", "<şəhər>", ("hava",))
async def c_weather(c: Ctx):
    if not c.args:
        return await c.edit("❌ Şəhər yaz: <code>.weather Baku</code>")
    txt = await http_text(f"https://wttr.in/{quote(c.args)}", format="%l: %c %t (hiss: %f) | rütubət %h | külək %w", lang="az")
    await c.edit(f"🌤 {esc(txt.strip())}")


@cmd("pass", "Alət", "Təsadüfi güclü parol yaradır", "[uzunluq]")
async def c_pass(c: Ctx):
    n = min(max(int(c.parts[0]), 6), 64) if c.parts and c.parts[0].isdigit() else 16
    alphabet = string.ascii_letters + string.digits + "!@#$%^&*-_"
    await c.edit(f"🔑 <code>{esc(''.join(secrets.choice(alphabet) for _ in range(n)))}</code>")


@cmd("rand", "Alət", "Təsadüfi ədəd", "[min] [max]")
async def c_rand(c: Ctx):
    nums = [int(x) for x in c.parts[:2] if re.fullmatch(r"-?\d+", x)]
    a, b = (nums + [1, 100])[:2] if len(nums) < 2 else nums
    if a > b:
        a, b = b, a
    await c.edit(f"🎲 {a}–{b}: <b>{random.randint(a, b)}</b>")


@cmd("b64e", "Alət", "Base64-ə çevirir", "<mətn | cavab>")
async def c_b64e(c: Ctx):
    t = await text_arg(c)
    await c.edit(f"<code>{esc(base64.b64encode(t.encode()).decode())}</code>" if t else "❌ Mətn yoxdur.")


@cmd("b64d", "Alət", "Base64-dən açır", "<mətn | cavab>")
async def c_b64d(c: Ctx):
    t = await text_arg(c)
    try:
        await c.edit(f"<code>{esc(base64.b64decode(t.encode()).decode())}</code>")
    except Exception:
        await c.edit("❌ Düzgün Base64 deyil.")


def _hash_cmd(name: str, algo: str):
    @cmd(name, "Alət", f"{algo.upper()} hash hesablayır", "<mətn | cavab>")
    async def _h(c: Ctx):
        t = await text_arg(c)
        await c.edit(f"<code>{hashlib.new(algo, t.encode()).hexdigest()}</code>" if t else "❌ Mətn yoxdur.")
    return _h


_hash_cmd("md5", "md5")
_hash_cmd("sha1", "sha1")
_hash_cmd("sha256", "sha256")


@cmd("urlenc", "Alət", "URL kodlaşdırır", "<mətn | cavab>")
async def c_urlenc(c: Ctx):
    t = await text_arg(c)
    await c.edit(f"<code>{esc(quote(t, safe=''))}</code>" if t else "❌ Mətn yoxdur.")


@cmd("urldec", "Alət", "URL kodunu açır", "<mətn | cavab>")
async def c_urldec(c: Ctx):
    t = await text_arg(c)
    await c.edit(f"<code>{esc(unquote(t))}</code>" if t else "❌ Mətn yoxdur.")


@cmd("raw", "Alət", "Cavab verilən mesajın xam (TL) məlumatı", "<cavab>")
async def c_raw(c: Ctx):
    r = await c.reply_msg()
    if not r:
        return await c.edit("❌ Mesaja cavab ver.")
    await c.edit(f"<pre>{esc(r.stringify())[:3900]}</pre>")


@cmd("count", "Alət", "Mətndə simvol / söz / sətir sayı", "<mətn | cavab>", ("len",))
async def c_count(c: Ctx):
    t = await text_arg(c)
    if not t:
        return await c.edit("❌ Mətn yoxdur.")
    await c.edit(f"🔢 Simvol: <b>{len(t)}</b>\nSöz: <b>{len(t.split())}</b>\nSətir: <b>{len(t.splitlines())}</b>")


# ------------------------------- ÇAT --------------------------------------- #
@cmd("archive", "Çat", "Bu çatı arxivləyir")
async def c_archive(c: Ctx):
    await c.client.edit_folder(c.e.chat_id, 1)
    await c.flash("🗄 Arxivləndi.", 2)


@cmd("unarchive", "Çat", "Bu çatı arxivdən çıxarır")
async def c_unarchive(c: Ctx):
    await c.client.edit_folder(c.e.chat_id, 0)
    await c.flash("📂 Arxivdən çıxarıldı.", 2)


async def _mute_chat(c: Ctx, until: int):
    peer = await c.client.get_input_entity(c.e.chat_id)
    await c.client(tlf.account.UpdateNotifySettingsRequest(
        peer=tlt.InputNotifyPeer(peer=peer), settings=tlt.InputPeerNotifySettings(mute_until=until)))


@cmd("mutechat", "Çat", "Bu çatın bildirişlərini söndürür")
async def c_mutechat(c: Ctx):
    await _mute_chat(c, 2 ** 31 - 1)
    await c.flash("🔕 Bildirişlər söndürüldü.", 2)


@cmd("unmutechat", "Çat", "Bu çatın bildirişlərini yandırır")
async def c_unmutechat(c: Ctx):
    await _mute_chat(c, 0)
    await c.flash("🔔 Bildirişlər yandırıldı.", 2)


@cmd("block", "Çat", "İstifadəçini bloklayır", "[cavab | @user]")
async def c_block(c: Ctx):
    u = await c.target()
    if not isinstance(u, tlt.User):
        return await c.edit("❌ İstifadəçi tapılmadı.")
    await c.client(tlf.contacts.BlockRequest(id=await c.client.get_input_entity(u)))
    await c.edit(f"⛔ <b>{esc(fullname(u))}</b> bloklandı.")


@cmd("unblock", "Çat", "Blokdan çıxarır", "[cavab | @user]")
async def c_unblock(c: Ctx):
    u = await c.target()
    if not isinstance(u, tlt.User):
        return await c.edit("❌ İstifadəçi tapılmadı.")
    await c.client(tlf.contacts.UnblockRequest(id=await c.client.get_input_entity(u)))
    await c.edit(f"✅ <b>{esc(fullname(u))}</b> blokdan çıxarıldı.")


@cmd("read", "Çat", "Bu çatı oxunmuş edir")
async def c_read(c: Ctx):
    await c.client.send_read_acknowledge(c.e.chat_id)
    await c.flash("👁 Oxundu.", 2)


@cmd("readall", "Çat", "Bütün oxunmamış çatları oxunmuş edir")
async def c_readall(c: Ctx):
    n = 0
    async for d in c.client.iter_dialogs():
        if d.unread_count:
            try:
                await c.client.send_read_acknowledge(d.id)
                n += 1
            except Exception:
                pass
    await c.edit(f"👁 {n} çat oxunmuş edildi.")


@cmd("action", "Çat", "Çatda 'yazır…' kimi status göstərir", "[typing|audio|video|photo|document|location|contact] [san]")
async def c_action(c: Ctx):
    allowed = {"typing", "audio", "video", "photo", "document", "location", "contact", "round"}
    act = c.parts[0].lower() if c.parts else "typing"
    if act not in allowed:
        return await c.edit("❌ Növlər: " + ", ".join(sorted(allowed)))
    n = min(int(c.parts[1]), 60) if len(c.parts) > 1 and c.parts[1].isdigit() else 5
    await c.e.delete()
    async with c.client.action(c.e.chat_id, act):
        await asyncio.sleep(n)


# ------------------------------- SİSTEM ------------------------------------ #
@cmd("help", "Sistem", "Əmrlərin siyahısı və izahı", "[bölmə | əmr]", ("h", "komek", "kömək"))
async def c_help(c: Ctx):
    p = c.s["prefix"]
    q = norm(c.args.strip().lstrip(p))
    if not q:
        return await c.edit(help_overview(p))
    for cat in CATS:
        if norm(cat) == q:
            return await c.edit(help_category(cat, p))
    cm = REGISTRY.get(q)
    if not cm:
        return await c.edit("❌ Belə əmr/bölmə yoxdur. <code>.help</code> yaz.")
    al = f"\nƏvəzedicilər: {', '.join(esc(p + a) for a in cm.aliases)}" if cm.aliases else ""
    off = "\n⛔ Hazırda söndürülüb" if cm.name in c.s["disabled"] else ""
    await c.edit(f"<b>{esc(p + cm.name)}</b> — {esc(cm.desc)}\nİstifadə: <code>{esc(p + cm.name + (' ' + cm.usage if cm.usage else ''))}</code>\nBölmə: {cm.cat}{al}{off}")


@cmd("cmds", "Sistem", "Bütün əmr adları (qısa)")
async def c_cmds(c: Ctx):
    p = c.s["prefix"]
    out = []
    for cat in CATS:
        names = " ".join(f"{p}{x.name}" for x in CMDS if x.cat == cat)
        out.append(f"<b>{CAT_ICONS[cat]} {cat}:</b>\n<code>{esc(names)}</code>")
    await c.edit("\n\n".join(out))


@cmd("prefix", "Sistem", "Əmr prefiksini dəyişir (1-3 simvol)", "<yeni>")
async def c_prefix(c: Ctx):
    new = c.args.strip()
    if not new:
        return await c.edit(f"Cari prefiks: <code>{esc(c.s['prefix'])}</code>")
    if len(new) > 3 or re.search(r"[\sA-Za-z0-9]", new):
        return await c.edit("❌ Prefiks 1-3 simvol olmalı (hərf/rəqəm/boşluq olmaz). Nümunə: <code>.</code> <code>!</code> <code>$</code>")
    c.s["prefix"] = new
    c.ub.save()
    await c.edit(f"✅ Yeni prefiks: <code>{esc(new)}</code>")


@cmd("off", "Sistem", "Əmri söndürür", "<əmr>")
async def c_off(c: Ctx):
    cm = REGISTRY.get(c.args.strip().lower().lstrip(c.s["prefix"]))
    if not cm:
        return await c.edit("❌ Belə əmr yoxdur.")
    if cm.name in PROTECTED:
        return await c.edit("❌ Bu əmri söndürmək olmaz.")
    if cm.name not in c.s["disabled"]:
        c.s["disabled"].append(cm.name)
        c.ub.save()
    await c.edit(f"⛔ <code>{esc(cm.name)}</code> söndürüldü.")


@cmd("on", "Sistem", "Söndürülmüş əmri yandırır", "<əmr>")
async def c_on(c: Ctx):
    cm = REGISTRY.get(c.args.strip().lower().lstrip(c.s["prefix"]))
    if not cm:
        return await c.edit("❌ Belə əmr yoxdur.")
    if cm.name in c.s["disabled"]:
        c.s["disabled"].remove(cm.name)
        c.ub.save()
    await c.edit(f"✅ <code>{esc(cm.name)}</code> yandırıldı.")


@cmd("disabled", "Sistem", "Söndürülmüş əmrlərin siyahısı")
async def c_disabled(c: Ctx):
    d = c.s["disabled"]
    await c.edit("⛔ Söndürülmüş: " + ", ".join(f"<code>{esc(x)}</code>" for x in d) if d else "✅ Söndürülmüş əmr yoxdur.")


@cmd("logout", "Sistem", "Hesabı botdan ayırır və sessiyanı silir (təsdiq: .logout yes)", "yes")
async def c_logout(c: Ctx):
    if c.args.lower() != "yes":
        return await c.edit("⚠️ Əminsənsə: <code>.logout yes</code>")
    uid = c.ub.uid
    await c.edit("👋 Hesab ayrılır…")
    await c.ub.restore_profile()
    await stop_userbot(uid, logout=True)
    db.delete(uid)


# --------------------------------------------------------------------------- #
#  Userbot idarəsi
# --------------------------------------------------------------------------- #
def new_tg_client(api_id: int, api_hash: str, session: str | None = None) -> TelegramClient:
    return TelegramClient(StringSession(session), api_id, api_hash, device_model="PC 64bit",
                          system_version="Windows 10", app_version="4.16.8", lang_code="az", system_lang_code="az")


async def start_userbot(uid: int, api_id: int, api_hash: str, session: str | None = None,
                        client: TelegramClient | None = None, settings: dict | None = None) -> UserBot:
    await stop_userbot(uid)
    if client is None:
        client = new_tg_client(api_id, api_hash, session)
        await client.connect()
        if not await client.is_user_authorized():
            await client.disconnect()
            raise RuntimeError("sessiya etibarsızdır")
    if settings is None:
        row = db.get(uid)
        settings = row["settings"] if row else copy.deepcopy(DEFAULTS)
    ub = UserBot(uid, client, settings, api_id, api_hash)
    await ub.setup()
    RUNNING[uid] = ub
    return ub


async def stop_userbot(uid: int, logout: bool = False):
    ub = RUNNING.pop(uid, None)
    if not ub:
        return
    ub.shutdown()
    try:
        if logout:
            await ub.client.log_out()
        else:
            await ub.client.disconnect()
    except Exception:
        pass


async def restore_sessions():
    sem = asyncio.Semaphore(5)

    async def one(row):
        async with sem:
            try:
                await start_userbot(row["uid"], row["api_id"], row["api_hash"], session=row["session"], settings=row["settings"])
                log.info("userbot başladı: %s", row["uid"])
            except Exception as ex:
                log.warning("userbot açıla bilmədi (%s): %s", row["uid"], ex)

    await asyncio.gather(*(one(r) for r in db.all()))


async def start_web():
    """Render web servisi port dinləməlidir; həm də ping üçün ünvan verir."""
    from aiohttp import web

    async def ok(_):
        return web.Response(text="OK")

    app = web.Application()
    app.router.add_get("/", ok)
    app.router.add_get("/health", ok)
    runner = web.AppRunner(app)
    await runner.setup()
    await web.TCPSite(runner, "0.0.0.0", PORT).start()
    log.info("Veb server %s portunda işləyir", PORT)
    return runner


async def keepalive_loop():
    """Öz ictimai ünvanına dövri sorğu göndərir ki, server yatmasın."""
    if not PUBLIC_URL:
        log.info("RENDER_EXTERNAL_URL yoxdur — keepalive söndürülüb (lokal rejim).")
        return
    async with aiohttp.ClientSession(timeout=aiohttp.ClientTimeout(total=10)) as sess:
        while True:
            try:
                async with sess.get(PUBLIC_URL + "/health") as r:
                    await r.read()
            except Exception as ex:
                log.debug("keepalive: %s", ex)
            await asyncio.sleep(KEEPALIVE_SEC)


async def clock_loop():
    while True:
        await asyncio.sleep(60 - (time.time() % 60) + 1)
        for ub in list(RUNNING.values()):
            t = asyncio.create_task(ub.tick())
            ub.tasks.add(t)
            t.add_done_callback(ub.tasks.discard)


# =========================================================================== #
#  BOT (idarəetmə paneli + giriş axını)
# =========================================================================== #
router = Router()
LOGIN: dict[int, dict] = {}


def btn(text: str, data: str) -> InlineKeyboardButton:
    return InlineKeyboardButton(text=text, callback_data=data)


def kb_main(uid: int) -> InlineKeyboardMarkup:
    if uid in RUNNING:
        rows = [[btn("📊 Hesabım", "me"), btn("📜 Əmrlər", "cmds")],
                [btn("🔁 Başqa hesab bağla", "login"), btn("🚪 Çıxış", "logout")]]
    else:
        rows = [[btn("🔐 Hesabı bağla", "login")], [btn("📜 Əmrlər", "cmds")]]
    return InlineKeyboardMarkup(inline_keyboard=rows)


def kb_cats() -> InlineKeyboardMarkup:
    rows, row = [], []
    for i, cat in enumerate(CATS):
        row.append(btn(f"{CAT_ICONS[cat]} {cat}", f"cat:{i}"))
        if len(row) == 2:
            rows.append(row)
            row = []
    if row:
        rows.append(row)
    rows.append([btn("📖 Hamısını göstər", "all")])
    rows.append([btn("⬅️ Geri", "home")])
    return InlineKeyboardMarkup(inline_keyboard=rows)


def kb_cat_cmds(i: int) -> InlineKeyboardMarkup:
    rows, row = [], []
    for c in CMDS:
        if c.cat == CATS[i]:
            row.append(btn(c.name, f"c:{c.name}"))
            if len(row) == 3:
                rows.append(row)
                row = []
    if row:
        rows.append(row)
    rows.append([btn("⬅️ Bölmələr", "cmds")])
    return InlineKeyboardMarkup(inline_keyboard=rows)


def cmd_detail(c: Cmd, p: str = ".") -> str:
    example = p + c.name + (f" {c.usage}" if c.usage else "")
    al = f"\n🔁 Qısa yazılışı: {', '.join('<code>' + esc(p + a) + '</code>' for a in c.aliases)}" if c.aliases else ""
    return (f"<b>{CAT_ICONS[c.cat]} {esc(p + c.name)}</b>  <i>({c.cat})</i>\n\n"
            f"📖 <b>Nə işə yarayır:</b> {esc(c.desc)}\n\n"
            f"✍️ <b>İstifadə:</b>\n<code>{esc(example)}</code>{al}\n\n"
            f"💡 Bunu hesabında istənilən çatda yaz. Söndürmək: <code>{p}off {c.name}</code>")


def all_commands_chunks(p: str = ".") -> list[str]:
    chunks, cur = [], ""
    for cat in CATS:
        block = help_category(cat, p) + "\n\n"
        if len(cur) + len(block) > 3800:
            chunks.append(cur)
            cur = ""
        cur += block
    if cur:
        chunks.append(cur)
    return chunks


async def send_all_commands(m: Message):
    chunks = all_commands_chunks()
    for i, ch in enumerate(chunks):
        last = i == len(chunks) - 1
        await m.answer(ch + ("👇 Əmrə basıb ətraflı izahına bax:" if last else ""),
                       reply_markup=kb_cats() if last else None)


WELCOME = (
    "👋 <b>Userbot paneli</b>\n\n"
    "Hesabını bağla — sonra istənilən çatda <code>.help</code> yazaraq <b>{n}</b> əmrdən istifadə edə bilərsən "
    "(saat, clone, afk, admin alətləri, qeydlər və s.).\n\n"
    "🔒 Sessiya yalnız bu serverdə saxlanılır. İstənilən vaxt <code>/logout</code> ilə silə bilərsən."
)


async def safe_edit(cb: CallbackQuery, text: str, kb: InlineKeyboardMarkup):
    try:
        await cb.message.edit_text(text, reply_markup=kb)
    except TelegramBadRequest:
        pass


@router.message(CommandStart(), F.chat.type == "private")
async def bot_start(m: Message):
    LOGIN.pop(m.from_user.id, None)
    await m.answer(WELCOME.format(n=len(CMDS)), reply_markup=kb_main(m.from_user.id))


@router.message(Command("help", "emr", "commands", "cmds"), F.chat.type == "private")
async def bot_help(m: Message):
    await send_all_commands(m)


@router.message(Command("cancel"), F.chat.type == "private")
async def bot_cancel(m: Message):
    st = LOGIN.pop(m.from_user.id, None)
    if st and st.get("client"):
        try:
            await st["client"].disconnect()
        except Exception:
            pass
    await m.answer("❎ Giriş ləğv olundu.", reply_markup=kb_main(m.from_user.id))


@router.message(Command("me"), F.chat.type == "private")
async def bot_me(m: Message):
    await m.answer(status_text(m.from_user.id), reply_markup=kb_main(m.from_user.id))


@router.message(Command("logout"), F.chat.type == "private")
async def bot_logout_cmd(m: Message):
    kb = InlineKeyboardMarkup(inline_keyboard=[[btn("✅ Bəli, çıx", "logout_yes"), btn("❌ Xeyr", "home")]])
    await m.answer("Hesabı botdan ayırıb sessiyanı silmək istəyirsən?", reply_markup=kb)


@router.message(Command("users"), F.from_user.id.in_(ADMIN_IDS) if ADMIN_IDS else F.from_user.id == 0)
async def bot_users(m: Message):
    await m.answer(f"👥 Qeydiyyatlı: <b>{len(db.all())}</b>\n🟢 Aktiv: <b>{len(RUNNING)}</b>")


def status_text(uid: int) -> str:
    ub = RUNNING.get(uid)
    if not ub:
        return "ℹ️ Hesab bağlı deyil. «🔐 Hesabı bağla» düyməsini sıx."
    s = ub.s
    on = lambda v: "🟢" if v else "⚪️"
    return (
        f"📊 <b>{esc(fullname(ub.me))}</b>\n"
        f"⏱ İşləyir: {human(time.time() - ub.started)}\n"
        f"⚙️ Prefiks: <code>{esc(s['prefix'])}</code> | Zona: <code>{esc(s['tz'])}</code>\n"
        f"{on(s['saat'])} Ad saatı   {on(s['bsaat'])} Bio saatı\n"
        f"{on(s['afk'])} AFK   {on(s['autoread'])} Avto-oxu   {on(s['cloned'])} Clone\n"
        f"📝 Qeyd: {len(s['notes'])} | 🗒 Tapşırıq: {len(s['todos'])} | ⛔ Söndürülmüş əmr: {len(s['disabled'])}"
    )


@router.callback_query(F.data == "home")
async def cb_home(cb: CallbackQuery):
    await safe_edit(cb, WELCOME.format(n=len(CMDS)), kb_main(cb.from_user.id))
    await cb.answer()


@router.callback_query(F.data == "cmds")
async def cb_cmds(cb: CallbackQuery):
    await safe_edit(cb, help_overview("."), kb_cats())
    await cb.answer()


@router.callback_query(F.data.startswith("cat:"))
async def cb_cat(cb: CallbackQuery):
    i = int(cb.data.split(":")[1])
    await safe_edit(cb, help_category(CATS[i], ".") + "\n\n👇 Əmrə bas — nə işə yaradığını ətraflı göstərim:", kb_cat_cmds(i))
    await cb.answer()


@router.callback_query(F.data.startswith("c:"))
async def cb_cmd(cb: CallbackQuery):
    c = REGISTRY.get(cb.data[2:])
    if not c:
        return await cb.answer("Əmr tapılmadı", show_alert=True)
    back = InlineKeyboardMarkup(inline_keyboard=[[btn("⬅️ " + c.cat, f"cat:{CATS.index(c.cat)}"), btn("📚 Bölmələr", "cmds")]])
    await safe_edit(cb, cmd_detail(c), back)
    await cb.answer()


@router.callback_query(F.data == "all")
async def cb_all(cb: CallbackQuery):
    await send_all_commands(cb.message)
    await cb.answer()


@router.callback_query(F.data == "me")
async def cb_me(cb: CallbackQuery):
    await safe_edit(cb, status_text(cb.from_user.id), kb_main(cb.from_user.id))
    await cb.answer()


@router.callback_query(F.data == "logout")
async def cb_logout(cb: CallbackQuery):
    kb = InlineKeyboardMarkup(inline_keyboard=[[btn("✅ Bəli, çıx", "logout_yes"), btn("❌ Xeyr", "home")]])
    await safe_edit(cb, "Hesabı botdan ayırıb sessiyanı silmək istəyirsən?", kb)
    await cb.answer()


@router.callback_query(F.data == "logout_yes")
async def cb_logout_yes(cb: CallbackQuery):
    uid = cb.from_user.id
    ub = RUNNING.get(uid)
    if ub:
        await ub.restore_profile()
    await stop_userbot(uid, logout=True)
    db.delete(uid)
    await safe_edit(cb, "✅ Hesab ayrıldı, sessiya silindi.", kb_main(uid))
    await cb.answer()


@router.callback_query(F.data == "login")
async def cb_login(cb: CallbackQuery):
    uid = cb.from_user.id
    old = LOGIN.pop(uid, None)
    if old and old.get("client"):
        try:
            await old["client"].disconnect()
        except Exception:
            pass
    if DEFAULT_API_ID and DEFAULT_API_HASH:
        LOGIN[uid] = {"step": "phone", "api_id": DEFAULT_API_ID, "api_hash": DEFAULT_API_HASH}
        text = "📞 Telefon nömrəni beynəlxalq formatda göndər (məs: <code>+994501234567</code>).\nLəğv etmək: /cancel"
    else:
        LOGIN[uid] = {"step": "api_id"}
        text = ("🔑 <b>my.telegram.org</b> → «API development tools» bölməsindən götürdüyün <b>api_id</b> rəqəmini göndər.\n"
                "Ləğv etmək: /cancel")
    await cb.message.answer(text)
    await cb.answer()


async def _wipe(m: Message):
    try:
        await m.delete()
    except Exception:
        pass


@router.message(F.text, F.chat.type == "private")
async def bot_text(m: Message):
    uid = m.from_user.id
    st = LOGIN.get(uid)
    if not st:
        return await m.answer("Menyudan istifadə et 👇", reply_markup=kb_main(uid))
    text = (m.text or "").strip()
    step = st["step"]

    if step == "api_id":
        if not text.isdigit():
            return await m.answer("❌ api_id yalnız rəqəmlərdən ibarətdir. Yenidən göndər.")
        st["api_id"], st["step"] = int(text), "api_hash"
        return await m.answer("🔑 İndi <b>api_hash</b> göndər (32 simvollu kod).")

    if step == "api_hash":
        if not re.fullmatch(r"[0-9a-fA-F]{32}", text):
            return await m.answer("❌ api_hash 32 simvollu hex koddur. Yenidən göndər.")
        st["api_hash"], st["step"] = text, "phone"
        await _wipe(m)
        return await m.answer("📞 Telefon nömrəni göndər (məs: <code>+994501234567</code>).")

    if step == "phone":
        phone = "+" + re.sub(r"\D", "", text)
        if len(phone) < 8:
            return await m.answer("❌ Nömrə düzgün deyil. Nümunə: <code>+994501234567</code>")
        if st.get("client"):
            try:
                await st["client"].disconnect()
            except Exception:
                pass
        cl = new_tg_client(st["api_id"], st["api_hash"])
        try:
            await cl.connect()
            sent = await cl.send_code_request(phone)
        except errors.ApiIdInvalidError:
            await cl.disconnect()
            st.update(step="api_id", client=None)
            return await m.answer("❌ api_id / api_hash səhvdir. Yenidən <b>api_id</b> göndər.")
        except errors.PhoneNumberInvalidError:
            await cl.disconnect()
            return await m.answer("❌ Telefon nömrəsi yanlışdır.")
        except errors.PhoneNumberBannedError:
            await cl.disconnect()
            return await m.answer("❌ Bu nömrə Telegram tərəfindən bloklanıb.")
        except errors.FloodWaitError as ex:
            await cl.disconnect()
            return await m.answer(f"⏳ Çox cəhd. {ex.seconds} saniyə sonra yenə yoxla.")
        except Exception as ex:
            await cl.disconnect()
            log.exception("send_code")
            return await m.answer(f"❌ Xəta: <code>{esc(ex)}</code>")
        st.update(client=cl, phone=phone, hash=sent.phone_code_hash, step="code")
        return await m.answer(
            "📩 Telegram-dan gələn kodu göndər.\n\n"
            "⚠️ Kodu <b>boşluqla</b> yaz: <code>1 2 3 4 5</code> — əks halda Telegram kodu avtomatik ləğv edə bilər.")

    if step == "code":
        code = re.sub(r"\D", "", text)
        await _wipe(m)
        if not code:
            return await m.answer("❌ Kod göndər (məs: <code>1 2 3 4 5</code>).")
        cl = st["client"]
        try:
            await cl.sign_in(st["phone"], code, phone_code_hash=st["hash"])
        except errors.SessionPasswordNeededError:
            st["step"] = "password"
            return await m.answer("🔐 Hesabda iki mərhələli doğrulama var. <b>Parolu</b> göndər.")
        except errors.PhoneCodeInvalidError:
            return await m.answer("❌ Kod səhvdir. Yenidən göndər.")
        except errors.PhoneCodeExpiredError:
            try:
                sent = await cl.send_code_request(st["phone"])
                st["hash"] = sent.phone_code_hash
            except Exception:
                pass
            return await m.answer("⌛ Kodun vaxtı bitib. Yeni kod göndərildi, onu <b>boşluqla</b> yaz.")
        except errors.FloodWaitError as ex:
            return await m.answer(f"⏳ {ex.seconds} saniyə gözlə.")
        except Exception as ex:
            log.exception("sign_in")
            return await m.answer(f"❌ Xəta: <code>{esc(ex)}</code>")
        return await finish_login(m, st)

    if step == "password":
        await _wipe(m)
        try:
            await st["client"].sign_in(password=text)
        except errors.PasswordHashInvalidError:
            return await m.answer("❌ Parol səhvdir. Yenidən göndər.")
        except errors.FloodWaitError as ex:
            return await m.answer(f"⏳ {ex.seconds} saniyə gözlə.")
        except Exception as ex:
            log.exception("password")
            return await m.answer(f"❌ Xəta: <code>{esc(ex)}</code>")
        return await finish_login(m, st)


async def finish_login(m: Message, st: dict):
    uid = m.from_user.id
    cl: TelegramClient = st["client"]
    session = cl.session.save()
    row = db.get(uid)
    settings = row["settings"] if row else copy.deepcopy(DEFAULTS)
    db.save(uid, st["api_id"], st["api_hash"], session, settings)
    LOGIN.pop(uid, None)
    ub = await start_userbot(uid, st["api_id"], st["api_hash"], client=cl, settings=settings)
    await m.answer(
        f"✅ <b>{esc(fullname(ub.me))}</b> hesabı bağlandı!\n\n"
        "İndi istənilən çatda (məs. «Saxlanmışlar») yaz:\n"
        "<code>.ping</code> — yoxla\n<code>.help</code> — əmrlər\n<code>.saat</code> — adın qabağına saat",
        reply_markup=kb_main(uid))


# --------------------------------------------------------------------------- #
async def main():
    if not BOT_TOKEN:
        sys.exit("BOT_TOKEN təyin olunmayıb (.env faylına yaz).")
    bot = Bot(token=BOT_TOKEN, default=DefaultBotProperties(parse_mode=ParseMode.HTML))
    dp = Dispatcher()
    dp.include_router(router)
    await restore_sessions()
    try:
        await bot.set_my_commands([
            BotCommand(command="start", description="Əsas menyu"),
            BotCommand(command="emr", description="Bütün əmrlər və nə işə yaradıqları"),
            BotCommand(command="me", description="Hesabımın vəziyyəti"),
            BotCommand(command="logout", description="Hesabdan çıx"),
            BotCommand(command="cancel", description="Girişi ləğv et"),
        ])
    except Exception as ex:
        log.warning("bot menyusu qurulmadı: %s", ex)
    clock_task = asyncio.create_task(clock_loop())
    web_runner = await start_web()
    keepalive_task = asyncio.create_task(keepalive_loop())
    log.info("Hazırdır. %d əmr yükləndi, %d userbot aktivdir.", len(CMDS), len(RUNNING))
    try:
        await dp.start_polling(bot)
    finally:
        clock_task.cancel()
        keepalive_task.cancel()
        await web_runner.cleanup()
        for uid in list(RUNNING):
            await stop_userbot(uid)
        await bot.session.close()


if __name__ == "__main__":
    try:
        asyncio.run(main())
    except (KeyboardInterrupt, SystemExit):
        pass
