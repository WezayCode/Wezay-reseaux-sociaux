import os
import io
import re
import copy
import json
import math
import time
import sqlite3
import zlib
import random
import signal
import asyncio
import logging
import datetime
import threading
import traceback
import unicodedata
from functools import partial, lru_cache
import discord
from discord import app_commands
from discord.ext import commands, tasks
from PIL import Image, ImageDraw, ImageFont, ImageOps, ImageFilter
from pathlib import Path
from urllib.parse import urlparse
try:
    from zoneinfo import ZoneInfo
except ImportError:
    ZoneInfo = None
from dotenv import find_dotenv, load_dotenv
ENV_PATH = find_dotenv(usecwd=True)
load_dotenv(ENV_PATH or None)
_SECRETS = []
TOKEN_SHAPE = re.compile(r"[A-Za-z0-9_\-]{18,}\.[A-Za-z0-9_\-]{5,}\.[A-Za-z0-9_\-]{25,}")
TOKEN_LIKE = re.compile(r"(?:mfa\.[A-Za-z0-9_\-]{60,}|[A-Za-z0-9_\-]{18,}\.[A-Za-z0-9_\-]{5,}\.[A-Za-z0-9_\-]{25,})")

def redact(text) -> str:
    out = str(text)
    for secret in _SECRETS:
        if secret:
            out = out.replace(secret, "[masqué]")
    return TOKEN_LIKE.sub("[token masqué]", out)

def log(*parts):
    print(redact(" ".join(str(p) for p in parts)), flush=True)

def log_exc(error, prefix=""):
    text = "".join(traceback.format_exception(type(error), error, error.__traceback__))
    log(prefix + text.rstrip())

class RedactFormatter(logging.Formatter):
    def format(self, record):
        return redact(super().format(record))

def read_token() -> str:
    raw = os.environ.pop("DISCORD_TOKEN", "") or ""
    return raw.strip().strip("\"'").strip()

def token_problem(token: str):
    if not token:
        return "est absent du fichier .env"
    if not TOKEN_SHAPE.fullmatch(token):
        return "n'a pas le format d'un token de bot Discord"
    return None

def secure_env_file():
    if os.name != "posix" or not ENV_PATH:
        return
    try:
        path = Path(ENV_PATH)
        if path.is_file() and path.stat().st_mode & 0o077:
            path.chmod(0o600)
            log("🔒 Permissions du fichier .env restreintes à son propriétaire (600).")
    except OSError:
        pass

TOKEN = read_token()
_problem = token_problem(TOKEN)
if _problem:
    raise SystemExit(f"❌ DISCORD_TOKEN {_problem}. Copie .env.example en .env puis renseigne DISCORD_TOKEN "
                     "dans ce fichier uniquement (jamais dans le code).")
_SECRETS.append(TOKEN)
secure_env_file()
MESSAGE_CONTENT_ENABLED = os.getenv("MESSAGE_CONTENT_INTENT", "0").strip().lower() in ("1", "true", "yes", "oui")
STATS_LOOP_SECONDS = 30
STATS_EDIT_WINDOW = 610
STATS_EDIT_LIMIT = 2
DB_FILE = os.getenv("DB_FILE") or "bot.db"
DATA_FILE = "data.json"
REGLES = [
    "**1.** Respecte tout le monde : pas d'insultes, de harcèlement ni de discrimination.",
    "**2.** Pas de spam, de flood ni de pub sans autorisation.",
    "**3.** Pas de contenu NSFW, choquant ou illégal.",
    "**4.** Utilise les salons aux bons endroits.",
    "**5.** Écoute le staff : leurs décisions sont à respecter.",
    "**6.** Respecte les [conditions d'utilisation de Discord](https://discord.com/terms).",
]
DEFAULT_CONF = {
    "reglement_channel": None,
    "logs": None,
    "honeypot_channel": None,
    "honeypot_enabled": False,
    "honeypot_count": 0,
    "honeypot_message": None,
    "arrivee_channel": None,
    "depart_channel": None,
    "ping_channel": None,
    "booster_role": None,
    "exp_channel": None,
    "exp_enabled": True,
    "exp_multipliers": {},
    "exp_booster_mult": 1.0,
    "ticket_channel": None,
    "ticket_category": None,
    "staff_role": None,
    "stats_category": None,
    "stats_channels": {},
    "pending_unbans": [],
    "cmd_channel": None,
    "cmd_allowed": [],
    "cmd_lock_enabled": True,
    "cmd_staff_bypass": False,
    "voice_enabled": True,
    "voice_need_company": True,
    "voice_ignore_deaf": True,
    "socials": {},
    "role_arrivee_id": None,
    "role_membre_id": None,
    "tv_enabled": True,
    "tv_hub_channel": None,
    "tv_category": None,
    "tv_channels": {},
    "antilink_enabled": False,
    "antilink_warn": True,
    "antilink_staff_bypass": True,
    "antilink_channels": [],
    "antiping_enabled": False,
    "stay_channel": None,
    "rules": "",
    "rank_enabled": True,
    "rank_stack": True,
    "rank_announce": True,
    "rank_channel": None,
    "rank_message": "🏅 {membre} obtient le rôle **{role}** !",
    "rank_rewards": [],
}
XP_FILE = "xp.json"
VOICE_FILE = "voice.json"
XP_COOLDOWN = 60
MAX_XP = 10 ** 9
WARN_THRESHOLD = 3
WARN_TIMEOUT = datetime.timedelta(hours=1)
SOFTBAN_DELETE_SECONDS = 7 * 86400
GHOST_PING_DELAY = 4.0
VOICE_MAX_CREDIT = 300
DAILY_KEEP = 40
DAY_RE = re.compile(r"^\d{4}-\d{2}-\d{2}$")
TEXT_COMMAND_RE = re.compile(r"^[!/?$%&+=;~^.\-][A-Za-z0-9_]{2,}")
_bg_tasks = set()
_conf_cache = {}
_ranking = set()
_last_purge = ""
_card_sem = None
_closing_tickets = set()
_ticket_creating = set()
_honeypot_busy = set()
_softban_inflight = set()
_silent_leave = {}
_stat_edits = {}
PRESENCE_IDLE_SECONDS = 300
CONFIG_ACTIVE_SECONDS = 600
MENTION_COOLDOWN = 15
PRESENCE_VIEW = {
    "online": (discord.Status.online, "🟢 En ligne", "Prêt à aider"),
    "idle": (discord.Status.idle, "🌙 Inactif", "En veille"),
    "dnd": (discord.Status.dnd, "🔴 Configuration en cours", "Configuration en cours"),
}
_started_at = time.time()
_last_activity = time.time()
_presence_state = None
_config_touch = {}
_mention_seen = {}
_ping_hits = {}
_ping_block = {}
_ping_notice = {}
_link_warned = {}
PING_SPAM_LIMIT = 3
PING_SPAM_WINDOW = 30
PING_BLOCK_SECONDS = 15 * 60
LINK_WARN_COOLDOWN = 5
MENTION_RE = re.compile(r"<@!?(\d+)>")

def _load_tz():
    if ZoneInfo is not None:
        try:
            return ZoneInfo("Europe/Brussels")
        except Exception:
            pass
    return datetime.timezone.utc
LOCAL_TZ = _load_tz()

def open_db() -> sqlite3.Connection:
    conn = sqlite3.connect(DB_FILE)
    conn.execute("PRAGMA journal_mode=WAL")
    conn.execute("PRAGMA synchronous=NORMAL")
    conn.execute("PRAGMA wal_autocheckpoint=0")
    conn.executescript("""
        CREATE TABLE IF NOT EXISTS meta (key TEXT PRIMARY KEY, value TEXT);
        CREATE TABLE IF NOT EXISTS guilds (guild_id INTEGER PRIMARY KEY, conf TEXT NOT NULL);
        CREATE TABLE IF NOT EXISTS members (
            guild_id INTEGER, user_id INTEGER,
            xp INTEGER NOT NULL DEFAULT 0, voice INTEGER NOT NULL DEFAULT 0,
            messages INTEGER NOT NULL DEFAULT 0, streak INTEGER NOT NULL DEFAULT 0,
            best INTEGER NOT NULL DEFAULT 0, last TEXT NOT NULL DEFAULT '',
            PRIMARY KEY (guild_id, user_id)) WITHOUT ROWID;
        CREATE TABLE IF NOT EXISTS daily (
            guild_id INTEGER, user_id INTEGER, day TEXT,
            voice INTEGER NOT NULL DEFAULT 0, messages INTEGER NOT NULL DEFAULT 0,
            PRIMARY KEY (guild_id, user_id, day)) WITHOUT ROWID;
        CREATE TABLE IF NOT EXISTS warns (
            id INTEGER PRIMARY KEY, guild_id INTEGER, user_id INTEGER,
            reason TEXT, moderator_id INTEGER, date TEXT);
        CREATE TABLE IF NOT EXISTS backups (guild_id INTEGER PRIMARY KEY, data BLOB NOT NULL);
        CREATE INDEX IF NOT EXISTS members_xp ON members (guild_id, xp DESC);
        CREATE INDEX IF NOT EXISTS members_voice ON members (guild_id, voice DESC);
        CREATE INDEX IF NOT EXISTS members_messages ON members (guild_id, messages DESC);
        CREATE INDEX IF NOT EXISTS warns_member ON warns (guild_id, user_id);
        CREATE INDEX IF NOT EXISTS daily_guild_day ON daily (guild_id, day);
    """)
    conn.commit()
    return conn
db = open_db()
def commit_db():
    try:
        db.commit()
    except sqlite3.Error as exc:
        log(f"⚠️ Sauvegarde de la base impossible : {exc}")
def checkpoint_db():
    conn = sqlite3.connect(DB_FILE)
    try:
        conn.execute("PRAGMA wal_checkpoint(PASSIVE)")
    finally:
        conn.close()
def _conf_value_ok(default, value) -> bool:
    if isinstance(default, str):
        return isinstance(value, str)
    if isinstance(default, bool):
        return isinstance(value, bool)
    if isinstance(default, (dict, list)):
        return isinstance(value, type(default))
    if isinstance(value, bool):
        return False
    if isinstance(default, float):
        return isinstance(value, (int, float)) and math.isfinite(value)
    if isinstance(default, int):
        return isinstance(value, int) and value >= 0
    return value is None or (isinstance(value, int) and value > 0)
def guild_conf(guild_id: int) -> dict:
    conf = _conf_cache.get(guild_id)
    if conf is None:
        row = db.execute("SELECT conf FROM guilds WHERE guild_id=?", (guild_id,)).fetchone()
        try:
            conf = json.loads(row[0]) if row else {}
        except ValueError:
            conf = {}
        _conf_cache[guild_id] = conf
    for k, v in DEFAULT_CONF.items():
        if k not in conf or not _conf_value_ok(v, conf[k]):
            conf[k] = copy.deepcopy(v)
    return conf
def write_conf(guild_id: int, conf: dict):
    _conf_cache[guild_id] = conf
    db.execute("INSERT INTO guilds VALUES (?, ?) ON CONFLICT(guild_id) DO UPDATE SET conf=excluded.conf",
               (guild_id, json.dumps(conf, ensure_ascii=False, separators=(",", ":"))))
    commit_db()
def rid_arrivee(guild) -> int:
    return guild_conf(guild.id)["role_arrivee_id"] or 0
def rid_membre(guild) -> int:
    return guild_conf(guild.id)["role_membre_id"] or 0
xp_cooldowns = {}
voice_sessions = {}
def member_row(guild_id: int, user_id: int) -> dict:
    row = db.execute("SELECT xp, voice, messages, streak, best, last FROM members "
                     "WHERE guild_id=? AND user_id=?", (guild_id, user_id)).fetchone()
    return dict(zip(("xp", "voice", "messages", "streak", "best", "last"), row or (0, 0, 0, 0, 0, "")))
def ensure_member(guild_id: int, user_id: int):
    db.execute("INSERT OR IGNORE INTO members (guild_id, user_id) VALUES (?, ?)", (guild_id, user_id))
def set_xp(guild_id: int, user_id: int, value: int):
    ensure_member(guild_id, user_id)
    db.execute("UPDATE members SET xp=? WHERE guild_id=? AND user_id=?",
               (max(0, min(int(value), MAX_XP)), guild_id, user_id))
def reset_xp(guild_id: int, user_id: int = None):
    if user_id is None:
        db.execute("UPDATE members SET xp=0 WHERE guild_id=?", (guild_id,))
    else:
        db.execute("UPDATE members SET xp=0 WHERE guild_id=? AND user_id=?", (guild_id, user_id))
    commit_db()
def reset_activity(guild_id: int, user_id: int = None):
    where, args = "guild_id=?", [guild_id]
    if user_id is not None:
        where += " AND user_id=?"
        args.append(user_id)
    db.execute(f"UPDATE members SET voice=0, messages=0, streak=0, best=0, last='' WHERE {where}", args)
    db.execute(f"DELETE FROM daily WHERE {where}", args)
    commit_db()
def add_warn(guild_id: int, user_id: int, reason: str, moderator_id: int, date: str = None) -> int:
    date = date or discord.utils.utcnow().strftime("%d/%m/%Y %H:%M")
    db.execute("INSERT INTO warns (guild_id, user_id, reason, moderator_id, date) VALUES (?, ?, ?, ?, ?)",
               (guild_id, user_id, reason, moderator_id, date))
    commit_db()
    return count_warns(guild_id, user_id)
def count_warns(guild_id: int, user_id: int) -> int:
    return db.execute("SELECT COUNT(*) FROM warns WHERE guild_id=? AND user_id=?",
                      (guild_id, user_id)).fetchone()[0]
def last_warns(guild_id: int, user_id: int, limit: int = 5) -> list:
    rows = db.execute("SELECT reason, moderator_id, date FROM warns WHERE guild_id=? AND user_id=? "
                      "ORDER BY id DESC LIMIT ?", (guild_id, user_id, limit)).fetchall()
    return rows[::-1]
def clear_warns(guild_id: int, user_id: int):
    db.execute("DELETE FROM warns WHERE guild_id=? AND user_id=?", (guild_id, user_id))
    commit_db()

def today_key(ts=None) -> str:
    moment = datetime.datetime.fromtimestamp(ts if ts is not None else time.time(), LOCAL_TZ)
    return moment.strftime("%Y-%m-%d")
def shift_day(day: str, delta: int) -> str:
    moment = datetime.datetime.strptime(day, "%Y-%m-%d") + datetime.timedelta(days=delta)
    return moment.strftime("%Y-%m-%d")
def record_activity(guild_id: int, user_id: int, voice: int = 0, messages: int = 0):
    day = today_key()
    ensure_member(guild_id, user_id)
    rec = member_row(guild_id, user_id)
    streak = rec["streak"]
    if rec["last"] != day:
        streak = streak + 1 if rec["last"] == shift_day(day, -1) else 1
    db.execute("UPDATE members SET voice=voice+?, messages=messages+?, streak=?, best=MAX(best, ?), last=? "
               "WHERE guild_id=? AND user_id=?", (voice, messages, streak, streak, day, guild_id, user_id))
    db.execute("INSERT INTO daily VALUES (?, ?, ?, ?, ?) ON CONFLICT(guild_id, user_id, day) "
               "DO UPDATE SET voice=voice+excluded.voice, messages=messages+excluded.messages",
               (guild_id, user_id, day, voice, messages))
def purge_old_days():
    global _last_purge
    day = today_key()
    if day != _last_purge:
        _last_purge = day
        db.execute("DELETE FROM daily WHERE day < ?", (shift_day(day, -DAILY_KEEP),))
def current_streak(rec) -> int:
    if not isinstance(rec, dict):
        return 0
    today = today_key()
    if rec.get("last") in (today, shift_day(today, -1)):
        return int(rec.get("streak", 0))
    return 0
def voice_member_ok(member: discord.Member, channel, conf: dict) -> bool:
    if member.bot or channel is None:
        return False
    if channel == member.guild.afk_channel:
        return False
    state = member.voice
    if state is None:
        return False
    if conf["voice_ignore_deaf"] and (state.self_deaf or state.deaf):
        return False
    if conf["voice_need_company"]:
        humans = [m for m in channel.members if not m.bot]
        if len(humans) < 2:
            return False
    return True
def sync_voice(guild: discord.Guild, now=None):
    now = now if now is not None else time.time()
    conf = guild_conf(guild.id)
    active = set()
    if conf["voice_enabled"]:
        for vc in list(guild.voice_channels) + list(guild.stage_channels):
            for m in vc.members:
                if voice_member_ok(m, vc, conf):
                    active.add((guild.id, m.id))
    for key in [k for k in voice_sessions if k[0] == guild.id]:
        seconds = int(min(now - voice_sessions[key], VOICE_MAX_CREDIT))
        if seconds > 0:
            record_activity(guild.id, key[1], voice=seconds)
        if key in active:
            voice_sessions[key] = now
        else:
            voice_sessions.pop(key, None)
    for key in active:
        voice_sessions.setdefault(key, now)

def xp_needed(level: int) -> int:
    return 5 * level ** 2 + 50 * level + 100
def level_from_xp(total: int):
    try:
        total = min(max(int(total), 0), MAX_XP)
    except (TypeError, ValueError, OverflowError):
        total = 0
    level = 0
    while total >= xp_needed(level):
        total -= xp_needed(level)
        level += 1
    return level, total, xp_needed(level)
def _mult_value(mults: dict, key: str):
    try:
        v = float(mults[key])
    except (KeyError, TypeError, ValueError, OverflowError):
        return None
    if not math.isfinite(v) or v < 0:
        return None
    return min(v, 10.0)
def channel_multiplier(conf: dict, channel) -> float:
    mults = conf["exp_multipliers"]
    if isinstance(channel, discord.Thread):
        channel = channel.parent or channel
    v = _mult_value(mults, str(channel.id))
    if v is not None:
        return v
    cat_id = getattr(channel, "category_id", None)
    if cat_id:
        v = _mult_value(mults, str(cat_id))
        if v is not None:
            return v
    return 1.0
def mult_txt(v: float) -> str:
    return "aucune XP" if v <= 0 else f"x{v:g}"
def ch_txt(i):
    return f"<#{i}>" if i else "non défini"
def role_txt(i):
    return f"<@&{i}>" if i else "non défini"
def mentions(*users) -> discord.AllowedMentions:
    return discord.AllowedMentions(everyone=False, roles=False,
                                   users=list(users) if users else False, replied_user=False)
def esc(text) -> str:
    return discord.utils.escape_markdown(discord.utils.escape_mentions(str(text)))
@tasks.loop(seconds=10)
async def save_xp_loop():
    try:
        purge_old_days()
        commit_db()
        now = time.time()
        for k in [k for k, t in xp_cooldowns.items() if now - t >= XP_COOLDOWN]:
            xp_cooldowns.pop(k, None)
        for k in [k for k, t in _silent_leave.items() if now - t > 120]:
            _silent_leave.pop(k, None)
        for k in [k for k, t in _mention_seen.items() if now - t > 300]:
            _mention_seen.pop(k, None)
        for k in [k for k, v in _ping_hits.items() if not v or now - v[-1] > PING_SPAM_WINDOW]:
            _ping_hits.pop(k, None)
        for k in [k for k, t in _ping_block.items() if now > t]:
            _ping_block.pop(k, None)
        for d in (_ping_notice, _link_warned):
            for k in [k for k, t in d.items() if now - t > 300]:
                d.pop(k, None)
    except Exception as exc:
        log(f"⚠️ Erreur dans la boucle de sauvegarde : {type(exc).__name__}: {exc}")
@tasks.loop(seconds=30)
async def checkpoint_loop():
    try:
        await asyncio.to_thread(checkpoint_db)
    except sqlite3.Error as exc:
        log(f"⚠️ Écriture de la base sur le disque impossible : {exc}")
@tasks.loop(seconds=60)
async def voice_tick_loop():
    try:
        now = time.time()
        for guild in list(bot.guilds):
            sync_voice(guild, now)
            await asyncio.sleep(0)
        for guild_id, user_id in list(voice_sessions):
            guild = bot.get_guild(guild_id)
            member = guild.get_member(user_id) if guild else None
            if member:
                await apply_ranks(member)
    except Exception as exc:
        log(f"⚠️ Erreur dans la boucle vocale : {type(exc).__name__}: {exc}")
@voice_tick_loop.before_loop
async def _before_voice_tick_loop():
    await bot.wait_until_ready()


WELCOME_BACKGROUND_FILE = Path("fond_bienvenue.jpg")
GUILD_BACKGROUND_DIR = Path(DB_FILE).parent / "fonds"
BACKGROUND_MAX_BYTES = 10 * 1024 * 1024
BACKGROUND_MAX_PIXELS = 40_000_000
CARD_SIZE = (1920, 1080)
FONT_CANDIDATES = [
    "fonts/font.ttf",
    "DejaVuSans-Bold.ttf",
    "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf",
    "/usr/share/fonts/dejavu/DejaVuSans-Bold.ttf",
    "/usr/share/fonts/truetype/liberation/LiberationSans-Bold.ttf",
    "/usr/share/fonts/truetype/noto/NotoSans-Bold.ttf",
    "arialbd.ttf",
    "C:/Windows/Fonts/arialbd.ttf",
]

@lru_cache(maxsize=64)
def get_font(size: int):
    for font_path in FONT_CANDIDATES:
        try:
            return ImageFont.truetype(font_path, size)
        except OSError:
            continue
    try:
        return ImageFont.load_default(size)
    except TypeError:
        return ImageFont.load_default()

def _render_signature(ch: str):
    img = Image.new("L", (96, 96), 0)
    ImageDraw.Draw(img).text((10, 10), ch, font=get_font(64), fill=255)
    if img.getbbox() is None:
        return None
    return img.tobytes()

@lru_cache(maxsize=1)
def _notdef_signature():
    try:
        return _render_signature("\uffff")
    except Exception:
        return None

@lru_cache(maxsize=8192)
def glyph_ok(ch: str) -> bool:
    if ch == " ":
        return True
    try:
        sig = _render_signature(ch)
        if sig is None:
            return False
        return sig != _notdef_signature()
    except Exception:
        return ord(ch) < 128

def clean_text(text, fallback: str = "") -> str:
    out = []
    for ch in str(text or ""):
        cat = unicodedata.category(ch)
        if cat[0] == "C" or cat in ("Mn", "Me", "Zl", "Zp"):
            continue
        if ch.isspace():
            out.append(" ")
            continue
        if glyph_ok(ch):
            out.append(ch)
            continue
        norm = unicodedata.normalize("NFKC", ch)
        if norm != ch and all(glyph_ok(c) for c in norm):
            out.append(norm)
    result = re.sub(r"\s+", " ", "".join(out)).strip()
    return result or fallback

def safe_pseudo(member) -> str:
    display = clean_text(member.display_name)
    global_name = clean_text(getattr(member, "global_name", None))
    for cand in (display, global_name):
        if any(c.isalnum() for c in cand):
            return cand[:32]
    base = clean_text(member.name) or f"Membre {str(member.id)[-4:]}"
    specials = display or global_name
    return (f"{base} {specials}" if specials else base)[:32]

def fit_font(draw: ImageDraw.ImageDraw, text: str, max_size: int, max_width: int):
    size = max_size
    while size > 14:
        font = get_font(size)
        if draw.textlength(text, font=font) <= max_width:
            return font
        size -= 2
    return get_font(14)

def guild_background_file(guild_id: int) -> Path:
    return GUILD_BACKGROUND_DIR / f"{guild_id}.jpg"

def save_guild_background(guild_id: int, data: bytes):
    image = Image.open(io.BytesIO(data))
    if image.width * image.height > BACKGROUND_MAX_PIXELS:
        raise ValueError("image trop grande")
    image = ImageOps.fit(image.convert("RGB"), CARD_SIZE, method=Image.Resampling.LANCZOS)
    GUILD_BACKGROUND_DIR.mkdir(parents=True, exist_ok=True)
    target = guild_background_file(guild_id)
    temp = target.with_suffix(".tmp")
    image.save(temp, format="JPEG", quality=92)
    temp.replace(target)

def _default_background():
    width, height = CARD_SIZE
    background = Image.new("RGB", CARD_SIZE)
    draw = ImageDraw.Draw(background)
    top = (69, 57, 57)
    bottom = (20, 28, 31)
    for y in range(height):
        t = y / max(1, height - 1)
        color = tuple(int(top[i] * (1 - t) + bottom[i] * t) for i in range(3))
        draw.line((0, y, width, y), fill=color)
    return background

@lru_cache(maxsize=8)
def _prepared_background(path, version):
    background = None
    if path is not None:
        try:
            with Image.open(path) as source:
                background = ImageOps.fit(source.convert("RGB"), CARD_SIZE, method=Image.Resampling.LANCZOS)
        except (OSError, ValueError) as exc:
            log(f"⚠️ Impossible de lire {path} : {exc}")
    if background is None:
        background = _default_background()
    width, height = CARD_SIZE
    overlay = Image.new("RGBA", CARD_SIZE, (0, 0, 0, 0))
    overlay_draw = ImageDraw.Draw(overlay)
    for y in range(height):
        alpha = int(28 + 35 * (y / height))
        overlay_draw.line((0, y, width, y), fill=(8, 8, 12, alpha))
    return Image.alpha_composite(background.convert("RGBA"), overlay)

_bg_lock = threading.Lock()
def load_card_background(guild_id: int):
    path = version = None
    for candidate in (guild_background_file(guild_id), WELCOME_BACKGROUND_FILE):
        try:
            version = candidate.stat().st_mtime_ns
        except OSError:
            continue
        path = candidate
        break
    with _bg_lock:
        return _prepared_background(path, version).copy()
def make_card(guild_id: int, server_name: str, pseudo: str, avatar_bytes, subtitle: str,
              color_top=(88, 101, 242), color_bottom=(30, 31, 60)) -> io.BytesIO:
    width, height = CARD_SIZE
    server_name = clean_text(server_name, "le serveur")
    pseudo = clean_text(pseudo, "Membre")
    img = load_card_background(guild_id)
    draw = ImageDraw.Draw(img)
    title = (
        f"Bienvenue sur {server_name}"
        if subtitle.startswith("Bienvenue")
        else f"À bientôt sur {server_name}"
    )
    title_font = fit_font(draw, title, 100, width - 180)
    draw.text(
        (width // 2, 62), title, font=title_font, fill=(255, 255, 255, 255),
        anchor="mt", stroke_width=2, stroke_fill=(0, 0, 0, 115)
    )
    avatar_size = 540
    center_x, center_y = width // 2, 555
    try:
        avatar = Image.open(io.BytesIO(avatar_bytes)).convert("RGBA")
    except Exception:
        avatar = Image.new("RGBA", (256, 256), (88, 101, 242, 255))
    avatar = avatar.resize((avatar_size, avatar_size), Image.Resampling.LANCZOS)
    scale = 4
    mask = Image.new("L", (avatar_size * scale, avatar_size * scale), 0)
    ImageDraw.Draw(mask).ellipse(
        (0, 0, avatar_size * scale - 1, avatar_size * scale - 1), fill=255
    )
    mask = mask.resize((avatar_size, avatar_size), Image.Resampling.LANCZOS)
    outer = avatar_size // 2 + 15
    draw.ellipse(
        (center_x - outer, center_y - outer, center_x + outer, center_y + outer),
        fill=(255, 255, 255, 35), outline=(255, 255, 255, 220), width=7
    )
    draw.ellipse(
        (center_x - avatar_size // 2 - 5, center_y - avatar_size // 2 - 5,
         center_x + avatar_size // 2 + 5, center_y + avatar_size // 2 + 5),
        fill=(255, 255, 255, 255)
    )
    img.paste(avatar, (center_x - avatar_size // 2, center_y - avatar_size // 2), mask)
    draw = ImageDraw.Draw(img)
    name = pseudo[:48]
    name_font = fit_font(draw, name, 100, width - 180)
    draw.text(
        (width // 2, 855), name, font=name_font, fill=(255, 255, 255, 255),
        anchor="mt", stroke_width=2, stroke_fill=(0, 0, 0, 135)
    )
    sub_font = fit_font(draw, subtitle, 42, width - 220)
    draw.text(
        (width // 2, 970), subtitle, font=sub_font,
        fill=(238, 238, 245, 255), anchor="mt",
        stroke_width=1, stroke_fill=(0, 0, 0, 125)
    )
    draw.rounded_rectangle(
        (18, 18, width - 18, height - 18), radius=34,
        outline=(255, 255, 255, 90), width=3
    )
    buf = io.BytesIO()
    img.convert("RGB").save(buf, format="JPEG", quality=90)
    buf.seek(0)
    return buf
def card_texts(guild: discord.Guild, member, kind: str):
    if kind == "arrivee":
        count = guild.member_count or len(guild.members)
        return (f"Bienvenue ! Tu es le membre n°{count}",
                f"👋 Bienvenue {member.mention} sur **{esc(guild.name)}** !",
                dict(color_top=(88, 101, 242), color_bottom=(30, 31, 60)))
    return ("Au revoir, à bientôt !",
            f"😢 **{esc(member.display_name)}** a quitté **{esc(guild.name)}**.",
            dict(color_top=(237, 66, 69), color_bottom=(50, 20, 30)))
async def read_avatar(user):
    try:
        return await user.display_avatar.replace(format="png", size=256).read()
    except (discord.HTTPException, ValueError):
        return None
async def render_card(guild: discord.Guild, member, subtitle: str, colors: dict) -> io.BytesIO:
    avatar_bytes = await read_avatar(member)
    pseudo = safe_pseudo(member)
    if _card_sem is not None:
        async with _card_sem:
            return await asyncio.to_thread(make_card, guild.id, guild.name, pseudo, avatar_bytes, subtitle, **colors)
    return await asyncio.to_thread(make_card, guild.id, guild.name, pseudo, avatar_bytes, subtitle, **colors)
async def send_card(guild: discord.Guild, channel_id, member: discord.abc.User, kind: str):
    if not channel_id:
        log(f"Carte {kind} ignorée : aucun salon configuré pour {guild.name}.")
        return
    channel = guild.get_channel(channel_id)
    if channel is None:
        try:
            channel = await guild.fetch_channel(channel_id)
        except discord.HTTPException as exc:
            log(f"Salon de carte {kind} introuvable ({channel_id}) : {exc}")
            return
    if not isinstance(channel, discord.abc.Messageable):
        log(f"Salon de carte {kind} invalide ({channel_id}).")
        return
    try:
        subtitle, texte, colors = card_texts(guild, member, kind)
        buf = await render_card(guild, member, subtitle, colors)
        await channel.send(texte, file=discord.File(buf, filename=f"{kind}.jpg"),
                           allowed_mentions=mentions(member))
        log(f"Carte {kind} envoyée dans #{getattr(channel, 'name', channel_id)} pour {member}.")
    except Exception as exc:
        log(f"ERREUR carte {kind} pour {member} : {type(exc).__name__}: {exc}")

class CommandChannelError(app_commands.CheckFailure):
    def __init__(self, channel_id):
        super().__init__("Commande dans un mauvais salon")
        self.channel_id = channel_id
def channel_ids_for(channel) -> set:
    ids = set()
    if channel is None:
        return ids
    ids.add(channel.id)
    base = channel
    if isinstance(channel, discord.Thread):
        base = channel.parent
        if base is not None:
            ids.add(base.id)
    category_id = getattr(base, "category_id", None)
    if category_id:
        ids.add(category_id)
    return ids
def commands_allowed_here(conf: dict, channel) -> bool:
    if not conf["cmd_lock_enabled"] or not conf["cmd_channel"]:
        return True
    allowed = set(conf["cmd_allowed"])
    allowed.add(conf["cmd_channel"])
    return bool(channel_ids_for(channel) & allowed)
def is_ticket_channel(channel) -> bool:
    return (getattr(channel, "topic", None) or "").startswith("ticket:")
class GuardedTree(app_commands.CommandTree):
    async def interaction_check(self, interaction: discord.Interaction) -> bool:
        if interaction.type is not discord.InteractionType.application_command:
            return True
        guild = interaction.guild
        if guild is None:
            return True
        name = (interaction.data or {}).get("name", "")
        if name in ("config", "fond_bienvenue"):
            return True
        conf = guild_conf(guild.id)
        channel = interaction.channel
        if commands_allowed_here(conf, channel):
            return True
        if name == "fermer" and is_ticket_channel(channel):
            return True
        user = interaction.user
        if conf["cmd_staff_bypass"] and isinstance(user, discord.Member) and is_protected(user, conf):
            return True
        raise CommandChannelError(conf["cmd_channel"])

intents = discord.Intents.default()
intents.members = True
intents.guilds = True
intents.voice_states = True
intents.message_content = MESSAGE_CONTENT_ENABLED
class Bot(commands.AutoShardedBot):
    def __init__(self):
        super().__init__(command_prefix=commands.when_mentioned, help_command=None, intents=intents,
                         tree_cls=GuardedTree,
                         allowed_mentions=discord.AllowedMentions(everyone=False, roles=False,
                                                                  users=False, replied_user=False))
    async def setup_hook(self):
        global _card_sem
        _card_sem = asyncio.Semaphore(2)
        self.add_view(VerifyView())
        self.add_view(TicketView())
        self.add_view(TicketCloseView())
        self.add_view(TempVoiceView())
        if not save_xp_loop.is_running():
            save_xp_loop.start()
        if not retry_pending_unbans.is_running():
            retry_pending_unbans.start()
        if not update_stats_loop.is_running():
            update_stats_loop.start()
        if not checkpoint_loop.is_running():
            checkpoint_loop.start()
        if not voice_tick_loop.is_running():
            voice_tick_loop.start()
        if not presence_loop.is_running():
            presence_loop.start()
        try:
            asyncio.get_running_loop().add_signal_handler(
                signal.SIGTERM, lambda: _bg_tasks.add(asyncio.create_task(self.close())))
        except (NotImplementedError, RuntimeError):
            pass
        root_names = [command.name for command in self.tree.get_commands()]
        if len(root_names) != len(set(root_names)):
            duplicates = sorted({name for name in root_names if root_names.count(name) > 1})
            raise RuntimeError(f"Commandes Discord racine en double : {', '.join(duplicates)}")

        try:
            synced = await self.tree.sync()
            log(f"✅ {len(synced)} commandes globales synchronisées.")
        except discord.HTTPException as exc:
            log(f"⚠️ Synchronisation des commandes impossible : {exc}")
    async def close(self):
        try:
            for loop in (save_xp_loop, retry_pending_unbans, update_stats_loop, voice_tick_loop, presence_loop, checkpoint_loop):
                if loop.is_running():
                    loop.cancel()
            for guild in list(self.guilds):
                sync_voice(guild)
            commit_db()
        finally:
            await super().close()
bot = Bot()
async def send_log(guild: discord.Guild, embed: discord.Embed, file: discord.File = None) -> bool:
    conf = guild_conf(guild.id)
    if conf["logs"]:
        channel = guild.get_channel(conf["logs"])
        if isinstance(channel, discord.abc.Messageable):
            try:
                if file:
                    await channel.send(embed=embed, file=file)
                else:
                    await channel.send(embed=embed)
                return True
            except discord.HTTPException as exc:
                log(f"⚠️ Envoi du log impossible : {exc}")
    return False
def log_embed(titre, desc, couleur=discord.Color.orange()):
    return discord.Embed(title=titre, description=redact(desc)[:4000], color=couleur,
                         timestamp=discord.utils.utcnow())
def check_hierarchy(inter: discord.Interaction, target: discord.Member):
    if target.id == inter.user.id:
        return "Tu ne peux pas faire ça sur toi-même."
    if target.id == inter.guild.owner_id:
        return "Impossible sur le propriétaire du serveur."
    if inter.user.id != inter.guild.owner_id and target.top_role >= inter.user.top_role:
        return "Ce membre a un rôle supérieur ou égal au tien."
    if target.top_role >= inter.guild.me.top_role:
        return "Mon rôle est trop bas pour agir sur ce membre (remonte le rôle du bot)."
    return None
async def safe_reply(interaction: discord.Interaction, content: str):
    content = redact(content)
    try:
        if interaction.response.is_done():
            await interaction.followup.send(content, ephemeral=True)
        else:
            await interaction.response.send_message(content, ephemeral=True)
    except discord.HTTPException:
        pass
def bot_perms(guild: discord.Guild, **wanted) -> dict:
    mine = guild.me.guild_permissions
    if mine.administrator:
        return wanted
    return {k: v for k, v in wanted.items() if getattr(mine, k, False)}
async def grant_bot_access(guild: discord.Guild, channel):
    me = guild.me
    if me is None or me.guild_permissions.administrator:
        return
    wanted = ("view_channel", "send_messages", "read_message_history",
              "embed_links", "attach_files", "manage_messages")
    perms = {name: True for name in wanted if getattr(me.guild_permissions, name)}
    if not perms:
        return
    try:
        await channel.set_permissions(me, reason="Accès du bot au salon", **perms)
    except discord.HTTPException as exc:
        log(f"⚠️ Accès explicite du bot impossible sur #{getattr(channel, 'name', '?')} : {exc}")

def remove_pending_unban(guild_id: int, user_id):
    conf = guild_conf(guild_id)
    if user_id in conf["pending_unbans"]:
        conf["pending_unbans"] = [u for u in conf["pending_unbans"] if u != user_id]
        write_conf(guild_id, conf)
async def unban_with_retry(guild: discord.Guild, user_id: int, reason: str, attempts: int = 3) -> str:
    for attempt in range(attempts):
        try:
            await guild.unban(discord.Object(id=user_id), reason=reason[:500])
            return "unbanned"
        except discord.NotFound:
            return "not_banned"
        except discord.HTTPException as exc:
            log(f"⚠️ Unban de {user_id} échoué (essai {attempt + 1}/{attempts}) : {exc}")
            if attempt < attempts - 1:
                await asyncio.sleep(2 * (attempt + 1))
    return "failed"

def socials_text(conf: dict) -> str:
    entries = social_entries(conf)
    lines = []
    for key in SOCIALS:
        entry = entries.get(key)
        if entry:
            lines.append(f"{SOCIALS[key][1]} **{SOCIALS[key][0]}** : {entry['url']}"
                         + (f"\n> {entry['description']}" if entry["description"] else ""))
    return "\n".join(lines)

async def make_return_invite(guild: discord.Guild):
    candidates = [guild.system_channel, guild.rules_channel] + list(guild.text_channels)
    for ch in candidates:
        if ch is None:
            continue
        if not ch.permissions_for(guild.me).create_instant_invite:
            continue
        try:
            return await ch.create_invite(max_age=7 * 86400, max_uses=1, unique=True,
                                          reason="Invitation de retour après softban")
        except discord.HTTPException:
            continue
    return None

async def dm_softban(guild: discord.Guild, user, reason: str):
    invite = await make_return_invite(guild)
    conf = guild_conf(guild.id)
    embed = discord.Embed(
        title=f"🧹 Tu as été softban de {guild.name}",
        description=("Ce n'est **pas un ban définitif** : tes messages récents ont été supprimés "
                     "et tu peux revenir sur le serveur quand tu veux.\n"
                     f"**Raison :** {reason[:300]}\n\n"
                     "Merci de relire le règlement à ton retour 😉"),
        color=discord.Color.orange(), timestamp=discord.utils.utcnow())
    if invite:
        embed.add_field(name="🔗 Pour revenir", value=invite.url, inline=False)
    socials = socials_text(conf)
    if socials:
        embed.add_field(name="🌐 Nos réseaux", value=socials[:1024], inline=False)
    embed.set_footer(text=guild.name)
    try:
        msg = await user.send(embed=embed)
        return msg, invite
    except discord.HTTPException:
        return None, invite

async def softban_user(guild: discord.Guild, user, reason: str, silent: bool = False, notify: bool = True) -> str:
    key = (guild.id, user.id)
    _softban_inflight.add(key)
    dm_msg = invite = None
    try:
        conf = guild_conf(guild.id)
        if user.id not in conf["pending_unbans"]:
            conf["pending_unbans"].append(user.id)
        write_conf(guild.id, conf)
        if notify:
            dm_msg, invite = await dm_softban(guild, user, reason.split(" | ")[0].replace("Softban : ", ""))
        if silent:
            _silent_leave[key] = time.time()
        try:
            await guild.ban(user, reason=reason[:500], delete_message_seconds=SOFTBAN_DELETE_SECONDS)
        except discord.HTTPException as exc:
            _silent_leave.pop(key, None)
            log(f"⚠️ Ban de {user.id} impossible : {exc}")
            if exc.status in (403, 404):
                remove_pending_unban(guild.id, user.id)
            if dm_msg is not None:
                try:
                    await dm_msg.delete()
                except discord.HTTPException:
                    pass
            if invite is not None:
                try:
                    await invite.delete()
                except discord.HTTPException:
                    pass
            return "ban_failed"
        if await unban_with_retry(guild, user.id, "Softban") == "failed":
            return "unban_failed"
        remove_pending_unban(guild.id, user.id)
        return "ok"
    finally:
        _softban_inflight.discard(key)
@tasks.loop(seconds=60)
async def retry_pending_unbans():
    try:
        for guild in list(bot.guilds):
            conf = guild_conf(guild.id)
            for uid in list(conf["pending_unbans"]):
                if not isinstance(uid, int):
                    remove_pending_unban(guild.id, uid)
                    continue
                if (guild.id, uid) in _softban_inflight:
                    continue
                state = await unban_with_retry(guild, uid, "Softban (nouvelle tentative)", attempts=1)
                if state == "failed":
                    continue
                remove_pending_unban(guild.id, uid)
                if state == "unbanned":
                    await send_log(guild, log_embed(
                        "✅ Unban de rattrapage",
                        f"`{uid}` a été débanni automatiquement (softban qui n'avait pas été terminé).",
                        discord.Color.green()))
    except Exception as exc:
        log(f"⚠️ Erreur dans la reprise des unbans : {type(exc).__name__}: {exc}")
@retry_pending_unbans.before_loop
async def _before_retry_pending_unbans():
    await bot.wait_until_ready()

def guild_config_busy(guild_id: int) -> bool:
    config_busy()
    return any(key[0] == guild_id for key in _config_touch)
def touch_config(key):
    _config_touch[key] = time.time()
def config_busy() -> bool:
    now = time.time()
    for key in [k for k, t in _config_touch.items() if now - t > CONFIG_ACTIVE_SECONDS]:
        _config_touch.pop(key, None)
    return bool(_config_touch)
def desired_presence() -> str:
    if time.time() - _last_activity >= PRESENCE_IDLE_SECONDS:
        return "idle"
    return "online"
async def refresh_presence(force: bool = False):
    global _presence_state
    if not bot.is_ready():
        return
    state = desired_presence()
    if state == _presence_state and not force:
        return
    status, _, text = PRESENCE_VIEW[state]
    try:
        await bot.change_presence(status=status, activity=discord.Game(name=text))
    except (discord.HTTPException, discord.ConnectionClosed) as exc:
        log(f"⚠️ Changement de statut impossible : {exc}")
        return
    _presence_state = state
    schedule_stay_sync()
async def note_activity():
    global _last_activity
    _last_activity = time.time()
    await refresh_presence()
@tasks.loop(seconds=30)
async def presence_loop():
    try:
        await refresh_presence()
        await sync_stay_all()
    except Exception as exc:
        log(f"⚠️ Erreur dans la boucle de statut : {type(exc).__name__}: {exc}")
@presence_loop.before_loop
async def _before_presence_loop():
    await bot.wait_until_ready()
async def send_bot_info(message: discord.Message):
    now = time.time()
    if now - _mention_seen.get(message.channel.id, 0) < MENTION_COOLDOWN:
        return
    _mention_seen[message.channel.id] = now
    guild = message.guild
    conf = guild_conf(guild.id)
    embed = discord.Embed(
        title=f"👋 Salut {esc(message.author.display_name)}, moi c'est {bot.user.name} !",
        description="Voici tout ce que je peux faire pour toi sur **" + esc(guild.name) + "** :",
        color=discord.Color.blurple(), timestamp=discord.utils.utcnow())
    embed.set_thumbnail(url=bot.user.display_avatar.url)
    embed.add_field(name="✨ XP et niveaux",
                    value="Tu gagnes de l'XP en discutant et tu montes de niveau.\nUtilise `/rank` pour voir ta progression.",
                    inline=False)
    embed.add_field(name="🏆 Classements",
                    value="`/leaderboard` : classement en image par XP, temps en vocal, messages ou série de jours d'activité "
                          "(aujourd'hui, 7 jours, 30 jours ou depuis le début).", inline=False)
    embed.add_field(name="🔥 Ton activité",
                    value="Ton temps en vocal, tes messages et tes jours d'activité d'affilée sont comptabilisés. "
                          "Plus tu restes actif, plus ta série grandit !", inline=False)
    if conf["tv_enabled"] and conf["tv_hub_channel"]:
        embed.add_field(name="🎙️ Vocaux temporaires",
                        value=f"Rejoins {ch_txt(conf['tv_hub_channel'])} pour avoir ton propre salon vocal. "
                              "Tu peux le renommer, fixer une limite, le verrouiller, le cacher, expulser quelqu'un "
                              "ou donner la propriété du salon avec les boutons du panneau. "
                              "Il disparaît quand il est vide.", inline=False)
    if conf["ticket_channel"]:
        embed.add_field(name="🎫 Support",
                        value=f"Besoin d'aide ou d'un signalement ? Clique sur le bouton dans {ch_txt(conf['ticket_channel'])} "
                              "pour ouvrir un ticket privé avec le staff.", inline=False)
    if social_entries(conf):
        embed.add_field(name="🌐 Réseaux sociaux",
                        value="`/reseaux_sociaux` : retrouve nos chaînes et profils.", inline=False)
    if conf["booster_role"] or float(conf["exp_booster_mult"]) > 1:
        embed.add_field(name="💎 Boosters",
                        value="Booste le serveur pour recevoir un rôle exclusif"
                              + (f" et gagner **{mult_txt(float(conf['exp_booster_mult']))}** d'XP." if float(conf["exp_booster_mult"]) > 1 else "."),
                        inline=False)
    embed.add_field(name="👋 Arrivées et départs",
                    value="Une carte de bienvenue est créée pour chaque nouveau membre. "
                          "Accepte le règlement avec le bouton pour accéder au reste du serveur.", inline=False)
    regles = []
    if conf["antilink_enabled"]:
        regles.append("🔗 Les **liens sont interdits** : le message est supprimé et tu reçois un avertissement.")
    if conf["antiping_enabled"]:
        regles.append("📢 **Pas de spam de pings** : plus de 3 pings du même membre d'affilée = avertissement, "
                      "et tes pings de membres sont bloqués 15 minutes.")
    if conf["rank_enabled"] and conf["rank_rewards"]:
        embed.add_field(name="🏅 Rangs automatiques",
                        value="Des rôles se débloquent avec ton activité. Utilise `/rangs` pour les voir.", inline=False)
    regles.append("⚠️ **3 avertissements** = mise en sourdine automatique d'1 heure.")
    embed.add_field(name="🛡️ Protection du serveur", value="\n".join(regles), inline=False)
    embed.set_footer(text=guild.name)
    try:
        await message.reply(embed=embed, mention_author=False, allowed_mentions=mentions())
    except discord.HTTPException:
        pass

@bot.event
async def on_ready():
    global _last_activity
    log(f"✅ Connecté en tant que {bot.user} ({bot.user.id})")
    now = time.time()
    _last_activity = now
    for guild in list(bot.guilds):
        sync_voice(guild, now)
        await asyncio.sleep(0)
    await refresh_presence(force=True)
    for guild in bot.guilds:
        try:
            await tv_cleanup(guild)
        except Exception as exc:
            log(f"⚠️ Nettoyage des vocaux temporaires impossible : {type(exc).__name__}: {exc}")
@bot.event
async def on_interaction(interaction: discord.Interaction):
    await note_activity()
@bot.event
async def on_voice_state_update(member: discord.Member, before, after):
    if member.bot:
        return
    sync_voice(member.guild)
    if before.channel != after.channel:
        try:
            await tv_on_move(member, before, after)
        except Exception as exc:
            log(f"⚠️ Erreur vocaux temporaires : {type(exc).__name__}: {exc}")
async def ghost_ping(guild: discord.Guild, channel_id, member: discord.Member):
    if not channel_id:
        return
    channel = guild.get_channel(channel_id)
    if not isinstance(channel, discord.abc.Messageable):
        return
    try:
        msg = await channel.send(member.mention, allowed_mentions=mentions(member))
        await asyncio.sleep(GHOST_PING_DELAY)
        await msg.delete()
    except discord.HTTPException:
        pass
@bot.event
async def on_member_join(member: discord.Member):
    if member.bot:
        return
    conf = guild_conf(member.guild.id)
    await apply_ranks(member, announce=False)
    task = asyncio.create_task(ghost_ping(member.guild, conf["ping_channel"], member))
    _bg_tasks.add(task)
    task.add_done_callback(_bg_tasks.discard)
    role = member.guild.get_role(rid_arrivee(member.guild))
    if role:
        try:
            await member.add_roles(role, reason="Arrivée sur le serveur")
        except discord.HTTPException:
            pass
    await send_card(member.guild, conf["arrivee_channel"], member, "arrivee")
@bot.event
async def on_member_remove(member: discord.Member):
    if member.bot:
        return
    if _silent_leave.pop((member.guild.id, member.id), None):
        return
    conf = guild_conf(member.guild.id)
    await send_card(member.guild, conf["depart_channel"], member, "depart")
async def sync_boosters(guild: discord.Guild, role: discord.Role) -> int:
    n = 0
    for m in guild.premium_subscribers:
        if role not in m.roles:
            try:
                await m.add_roles(role, reason="Booster du serveur")
                n += 1
            except discord.HTTPException:
                pass
    return n
@bot.event
async def on_member_update(before: discord.Member, after: discord.Member):
    if before.premium_since == after.premium_since:
        return
    conf = guild_conf(after.guild.id)
    role = after.guild.get_role(conf["booster_role"]) if conf["booster_role"] else None
    if not role:
        return
    try:
        if after.premium_since and not before.premium_since:
            await after.add_roles(role, reason="Boost du serveur")
            await send_log(after.guild, log_embed(
                "💎 Nouveau boost", f"{after.mention} booste le serveur ! Rôle {role.mention} donné.",
                discord.Color.pink()))
        elif before.premium_since and not after.premium_since:
            await after.remove_roles(role, reason="Fin du boost")
            await send_log(after.guild, log_embed(
                "💔 Fin de boost", f"{after.mention} ne booste plus le serveur. Rôle {role.mention} retiré.",
                discord.Color.dark_grey()))
    except discord.HTTPException:
        pass

SOCIALS = {
    "youtube": ("YouTube", "▶️", "ex : https://youtube.com/@machaine", ("youtube.com", "youtu.be")),
    "twitch": ("Twitch", "🟣", "ex : https://twitch.tv/monpseudo", ("twitch.tv",)),
    "tiktok": ("TikTok", "🎵", "ex : https://tiktok.com/@monpseudo", ("tiktok.com",)),
}
SOCIAL_DESC_MAX = 300
SOCIAL_URL_MAX = 300

def social_clean_url(plat: str, raw):
    value = (raw or "").strip()
    if not value:
        return None, "Le lien est vide."
    if re.search(r"\s", value):
        return None, "Le lien ne doit pas contenir d'espace."
    if "://" not in value:
        value = "https://" + value
    try:
        parsed = urlparse(value)
        host = (parsed.hostname or "").lower()
    except ValueError:
        return None, "Lien invalide."
    if parsed.scheme not in ("http", "https") or not host:
        return None, "Lien invalide."
    domains = SOCIALS[plat][3]
    if not any(host == d or host.endswith("." + d) for d in domains):
        return None, f"Le lien doit pointer vers {' ou '.join(domains)}."
    if not parsed.path.strip("/"):
        return None, "Le lien doit mener à une chaîne ou à un profil, pas à la page d'accueil."
    if len(value) > SOCIAL_URL_MAX:
        return None, f"Le lien est trop long ({SOCIAL_URL_MAX} caractères maximum)."
    return value, None

def social_entries(conf: dict) -> dict:
    raw = conf.get("socials")
    out = {}
    if not isinstance(raw, dict):
        return out
    for key in SOCIALS:
        entry = raw.get(key)
        if not isinstance(entry, dict):
            continue
        url = entry.get("url")
        if not isinstance(url, str) or not url.startswith(("http://", "https://")):
            continue
        desc = entry.get("description")
        out[key] = {"url": url, "description": desc.strip()[:SOCIAL_DESC_MAX] if isinstance(desc, str) else ""}
    return out

class SocialModal(discord.ui.Modal):
    def __init__(self, view, plat, current, apply):
        super().__init__(title=f"Réseau : {SOCIALS[plat][0]}"[:45], timeout=600)
        self.view_ref, self.apply = view, apply
        current = current or {}
        self.lien = discord.ui.TextInput(
            label="Lien de la chaîne ou du profil"[:45], placeholder=SOCIALS[plat][2][:100],
            default=current.get("url") or None, max_length=SOCIAL_URL_MAX)
        self.description = discord.ui.TextInput(
            label="Description personnalisée"[:45], style=discord.TextStyle.paragraph, required=False,
            placeholder="Ce que les membres trouveront sur ce réseau"[:100],
            default=current.get("description") or None, max_length=SOCIAL_DESC_MAX)
        self.add_item(self.lien)
        self.add_item(self.description)
    async def on_submit(self, interaction: discord.Interaction):
        await self.apply(interaction, self.lien.value, self.description.value)
    async def on_error(self, interaction: discord.Interaction, error: Exception) -> None:
        log(f"ERREUR fenêtre de saisie : {type(error).__name__}: {error}")
        log_exc(error)
        await safe_reply(interaction, "❌ Une erreur est survenue.")

class SafeView(discord.ui.View):
    async def on_error(self, interaction: discord.Interaction, error: Exception, item) -> None:
        log(f"ERREUR interface {type(self).__name__} : {type(error).__name__}: {error}")
        log_exc(error)
        await safe_reply(interaction, "❌ Une erreur est survenue.")
class VerifyView(SafeView):
    def __init__(self):
        super().__init__(timeout=None)
    @discord.ui.button(label="J'accepte le règlement", style=discord.ButtonStyle.success,
                       emoji="✅", custom_id="reglement:accept")
    async def accept(self, interaction: discord.Interaction, button: discord.ui.Button):
        await interaction.response.defer(ephemeral=True)
        membre = interaction.guild.get_role(rid_membre(interaction.guild))
        arrivee = interaction.guild.get_role(rid_arrivee(interaction.guild))
        user = interaction.user
        if membre is None:
            return await interaction.followup.send(
                "❌ Le rôle membre est introuvable, préviens un admin.", ephemeral=True)
        if membre in user.roles:
            return await interaction.followup.send(
                "Tu as déjà accepté le règlement 😉", ephemeral=True)
        if not membre.is_assignable():
            return await interaction.followup.send(
                "❌ Je ne peux pas te donner ce rôle (hiérarchie), préviens un admin.", ephemeral=True)
        try:
            await user.add_roles(membre, reason="Règlement accepté")
        except discord.Forbidden:
            return await interaction.followup.send(
                "❌ Je n'ai pas la permission de te donner le rôle (hiérarchie).", ephemeral=True)
        except discord.HTTPException:
            return await interaction.followup.send(
                "❌ Erreur Discord, réessaie dans un instant.", ephemeral=True)
        if arrivee and arrivee in user.roles:
            try:
                await user.remove_roles(arrivee, reason="Règlement accepté")
            except discord.HTTPException as exc:
                log(f"⚠️ Retrait du rôle d'arrivée impossible pour {user.id} : {exc}")
        await interaction.followup.send(
            "✅ Règlement accepté, bienvenue sur le serveur !", ephemeral=True)
        await send_log(interaction.guild, log_embed(
            "✅ Règlement accepté", f"{user.mention} (`{user.id}`)", discord.Color.green()))
async def post_reglement(guild: discord.Guild, channel: discord.TextChannel):
    arrivee = guild.get_role(rid_arrivee(guild))
    membre = guild.get_role(rid_membre(guild))
    if not membre:
        raise RuntimeError("Choisis d'abord le rôle membre dans la section Règlement.")
    await grant_bot_access(guild, channel)
    if arrivee:
        await channel.set_permissions(guild.default_role, view_channel=False)
        await channel.set_permissions(arrivee, view_channel=True, send_messages=False,
                                      read_message_history=True, add_reactions=False)
    else:
        await channel.set_permissions(guild.default_role, view_channel=True, send_messages=False,
                                      read_message_history=True, add_reactions=False)
    await channel.set_permissions(membre, view_channel=False)
    embed = discord.Embed(
        title="📜 Règlement du serveur",
        description=(guild_conf(guild.id)["rules"] or "\n\n".join(REGLES))[:3900] + "\n\n━━━━━━━━━━━━━━━━━━\nClique sur le bouton ci-dessous pour accepter et accéder au serveur.",
        color=discord.Color.blurple())
    embed.set_footer(text=guild.name)
    await channel.purge(limit=20, check=lambda m: m.author.id == bot.user.id)
    await channel.send(embed=embed, view=VerifyView())
async def prepare_logs(guild: discord.Guild, channel: discord.TextChannel):
    await grant_bot_access(guild, channel)
    await channel.set_permissions(guild.default_role, view_channel=False)
    for rid in (rid_arrivee(guild), rid_membre(guild)):
        role = guild.get_role(rid)
        if role:
            await channel.set_permissions(role, view_channel=False)
def honeypot_counter_text(count: int) -> str:
    return f"-# 🤖 {count} bot{'s' if count > 1 else ''} piégé{'s' if count > 1 else ''}"
async def update_honeypot_counter(guild: discord.Guild, conf: dict):
    channel = guild.get_channel(conf["honeypot_channel"] or 0)
    if not isinstance(channel, discord.TextChannel) or not conf["honeypot_message"]:
        return
    try:
        await channel.get_partial_message(conf["honeypot_message"]).edit(
            content=honeypot_counter_text(conf["honeypot_count"]))
    except discord.HTTPException:
        pass
async def post_honeypot(guild: discord.Guild, channel: discord.TextChannel):
    await grant_bot_access(guild, channel)
    await channel.set_permissions(guild.default_role, view_channel=False)
    for rid in (rid_arrivee(guild), rid_membre(guild)):
        role = guild.get_role(rid)
        if role:
            await channel.set_permissions(role, view_channel=True, send_messages=True)
    pot = discord.Embed(
        title="🚫 NE PAS ÉCRIRE ICI",
        description="Ce salon est un piège anti-bot.\n**Toute personne qui écrit ici sera expulsée automatiquement.**",
        color=discord.Color.red())
    await channel.purge(limit=20, check=lambda m: m.author.id == bot.user.id)
    msg = await channel.send(content=honeypot_counter_text(guild_conf(guild.id)["honeypot_count"]), embed=pot)
    conf = guild_conf(guild.id)
    conf["honeypot_message"] = msg.id
    write_conf(guild.id, conf)
async def post_ticket_panel(guild: discord.Guild, channel: discord.TextChannel):
    arrivee = guild.get_role(rid_arrivee(guild))
    membre = guild.get_role(rid_membre(guild))
    await grant_bot_access(guild, channel)
    await channel.set_permissions(guild.default_role, view_channel=False)
    if arrivee:
        await channel.set_permissions(arrivee, view_channel=False)
    if membre:
        await channel.set_permissions(membre, view_channel=True, send_messages=False,
                                      read_message_history=True, add_reactions=False)
    embed = discord.Embed(
        title="🎫 Support",
        description="Besoin d'aide, une question, un signalement ?\n"
                    "Clique sur le bouton ci-dessous pour ouvrir un **ticket privé** avec le staff.",
        color=discord.Color.blurple())
    embed.set_footer(text=guild.name)
    await channel.purge(limit=20, check=lambda m: m.author.id == bot.user.id)
    await channel.send(embed=embed, view=TicketView())

STATS = {
    "membres": ("Membres", "👥", "👥 Membres : {membres}",
                lambda g: g.member_count or len(g.members)),
    "humains": ("Humains", "🧑", "🧑 Humains : {humains}",
                lambda g: sum(1 for m in g.members if not m.bot)),
    "bots": ("Bots", "🤖", "🤖 Bots : {bots}",
             lambda g: sum(1 for m in g.members if m.bot)),
    "vocal": ("En vocal", "🔊", "🔊 En vocal : {vocal}",
              lambda g: sum(1 for v in list(g.voice_channels) + list(g.stage_channels) for m in v.members if not m.bot)),
    "boosts": ("Boosts", "💎", "💎 Boosts : {boosts}",
               lambda g: g.premium_subscription_count or 0),
    "boosters": ("Boosters", "✨", "✨ Boosters : {boosters}",
                 lambda g: len(g.premium_subscribers)),
    "niveau": ("Niveau de boost", "🚀", "🚀 Niveau boost : {niveau}",
               lambda g: g.premium_tier),
    "salons": ("Salons", "💬", "💬 Salons : {salons}",
               lambda g: len(g.text_channels) + len(g.voice_channels)),
    "roles": ("Rôles", "🏷️", "🏷️ Rôles : {roles}",
              lambda g: max(0, len(g.roles) - 1)),
    "tickets": ("Tickets ouverts", "🎫", "🎫 Tickets : {tickets}",
                lambda g: sum(1 for c in g.text_channels if (c.topic or "").startswith("ticket:"))),
}
def stat_name(guild: discord.Guild, key: str, template: str) -> str:
    return template.replace("{" + key + "}", str(STATS[key][3](guild)))[:100]
def stat_overwrites(guild: discord.Guild) -> dict:
    overwrites = {guild.default_role: discord.PermissionOverwrite(view_channel=True, connect=False)}
    mine = bot_perms(guild, view_channel=True, manage_channels=True, connect=True)
    if mine:
        overwrites[guild.me] = discord.PermissionOverwrite(**mine)
    return overwrites
def stat_channel(guild: discord.Guild, entry):
    if not isinstance(entry, dict):
        return None
    channel = guild.get_channel(entry.get("id") or 0)
    return channel if isinstance(channel, discord.VoiceChannel) else None
async def edit_stat_channel(channel: discord.VoiceChannel, name: str) -> bool:
    now = time.time()
    history = [t for t in _stat_edits.get(channel.id, []) if now - t < STATS_EDIT_WINDOW]
    if len(history) >= STATS_EDIT_LIMIT:
        _stat_edits[channel.id] = history
        return False
    try:
        await channel.edit(name=name, reason="Mise à jour des statistiques")
    except discord.HTTPException as exc:
        log(f"⚠️ Mise à jour du salon de stats impossible : {exc}")
        _stat_edits[channel.id] = history
        return False
    history.append(now)
    _stat_edits[channel.id] = history
    return True
async def apply_stat(guild: discord.Guild, key: str, template: str):
    conf = guild_conf(guild.id)
    channel = stat_channel(guild, conf["stats_channels"].get(key))
    name = stat_name(guild, key, template)
    if channel is None:
        category = guild.get_channel(conf["stats_category"]) if conf["stats_category"] else None
        if not isinstance(category, discord.CategoryChannel):
            category = None
        channel = await guild.create_voice_channel(
            name=name, category=category, overwrites=stat_overwrites(guild),
            reason="Salon de statistiques")
        _stat_edits[channel.id] = [time.time()]
    elif channel.name != name:
        await edit_stat_channel(channel, name)
    conf = guild_conf(guild.id)
    conf["stats_channels"][key] = {"id": channel.id, "template": template}
    write_conf(guild.id, conf)
async def remove_stat(guild: discord.Guild, key: str):
    conf = guild_conf(guild.id)
    entry = conf["stats_channels"].pop(key, None)
    write_conf(guild.id, conf)
    channel = stat_channel(guild, entry)
    if channel is not None:
        try:
            await channel.delete(reason="Compteur de statistiques retiré")
        except discord.HTTPException as exc:
            log(f"⚠️ Suppression du salon de stats impossible : {exc}")
async def refresh_stats(guild: discord.Guild):
    conf = guild_conf(guild.id)
    for key, entry in list(conf["stats_channels"].items()):
        if key not in STATS or not isinstance(entry, dict):
            continue
        template = entry.get("template")
        channel = stat_channel(guild, entry)
        if channel is None or not isinstance(template, str):
            continue
        name = stat_name(guild, key, template)
        if channel.name != name:
            await edit_stat_channel(channel, name)
_stats_running = set()
async def _refresh_stats_task(guild: discord.Guild):
    try:
        await refresh_stats(guild)
    except Exception as exc:
        log(f"⚠️ Erreur dans la boucle des statistiques : {type(exc).__name__}: {exc}")
    finally:
        _stats_running.discard(guild.id)
@tasks.loop(seconds=STATS_LOOP_SECONDS)
async def update_stats_loop():
    for guild in list(bot.guilds):
        if guild.id in _stats_running or not guild_conf(guild.id)["stats_channels"]:
            continue
        _stats_running.add(guild.id)
        task = asyncio.create_task(_refresh_stats_task(guild))
        _bg_tasks.add(task)
        task.add_done_callback(_bg_tasks.discard)
@update_stats_loop.before_loop
async def _before_update_stats_loop():
    await bot.wait_until_ready()
class KeySelect(discord.ui.Select):
    def __init__(self, placeholder, handler, options, row):
        super().__init__(placeholder=placeholder, min_values=1, max_values=1, options=options, row=row)
        self.handler = handler
    async def callback(self, interaction: discord.Interaction):
        await self.handler(interaction, self.values[0])
class StatModal(discord.ui.Modal):
    def __init__(self, view, key, current, apply):
        super().__init__(title=f"Compteur : {STATS[key][0]}"[:45])
        self.view_ref, self.key, self.apply = view, key, apply
        self.nom = discord.ui.TextInput(label=f"Nom (garde {{{key}}})"[:45], default=current[:80], max_length=80)
        self.add_item(self.nom)
    async def on_submit(self, interaction: discord.Interaction):
        template = self.nom.value.strip()
        if "{" + self.key + "}" not in template:
            self.view_ref.notice = f"❌ Le nom doit contenir {{{self.key}}}."
            return await self.view_ref.update(interaction)
        await self.apply(interaction, template)
    async def on_error(self, interaction: discord.Interaction, error: Exception) -> None:
        log(f"ERREUR fenêtre de saisie : {type(error).__name__}: {error}")
        log_exc(error)
        await safe_reply(interaction, "❌ Une erreur est survenue.")

_restoring = set()
CH_KINDS = {
    discord.ChannelType.text: "text",
    discord.ChannelType.voice: "voice",
    discord.ChannelType.stage_voice: "stage",
    discord.ChannelType.forum: "forum",
    discord.ChannelType.news: "news",
    discord.ChannelType.category: "category",
}
CONF_ID_KEYS = ("reglement_channel", "logs", "honeypot_channel", "arrivee_channel", "depart_channel",
                "ping_channel", "booster_role", "exp_channel", "ticket_channel", "ticket_category",
                "staff_role", "stats_category", "cmd_channel", "tv_hub_channel", "tv_category", "stay_channel",
                "rank_channel")
def save_backup(guild_id: int, snap: dict):
    blob = zlib.compress(json.dumps(snap, ensure_ascii=False, separators=(",", ":")).encode("utf-8"))
    db.execute("INSERT OR REPLACE INTO backups VALUES (?, ?)", (guild_id, blob))
    commit_db()
def delete_backup_row(guild_id: int):
    db.execute("DELETE FROM backups WHERE guild_id=?", (guild_id,))
    commit_db()
def get_backup(guild_id: int):
    row = db.execute("SELECT data FROM backups WHERE guild_id=?", (guild_id,)).fetchone()
    if not row:
        return None
    try:
        snap = json.loads(zlib.decompress(row[0]).decode("utf-8"))
    except (zlib.error, ValueError):
        return None
    if isinstance(snap, dict) and isinstance(snap.get("channels"), list) and isinstance(snap.get("roles"), list):
        return snap
    return None
def snap_overwrites(channel) -> list:
    out = []
    for target, ow in channel.overwrites.items():
        allow, deny = ow.pair()
        out.append({"t": "role" if isinstance(target, discord.Role) else "member", "id": target.id,
                    "allow": allow.value, "deny": deny.value})
    return out
def make_snapshot(guild: discord.Guild) -> dict:
    roles = []
    for r in guild.roles:
        if r.is_default() or r.managed:
            continue
        roles.append({"id": r.id, "name": r.name, "color": r.colour.value, "hoist": r.hoist,
                      "mentionable": r.mentionable, "permissions": r.permissions.value,
                      "position": r.position})
    temp_ids = set(guild_conf(guild.id)["tv_channels"])
    channels = []
    for c in guild.channels:
        if str(c.id) in temp_ids:
            continue
        kind = CH_KINDS.get(c.type)
        if kind is None:
            continue
        rec = {"id": c.id, "name": c.name, "type": kind, "position": c.position,
               "category": getattr(c, "category_id", None), "overwrites": snap_overwrites(c)}
        if kind in ("text", "news", "forum"):
            rec["topic"] = getattr(c, "topic", None)
            rec["nsfw"] = bool(getattr(c, "nsfw", False))
            rec["slowmode"] = int(getattr(c, "slowmode_delay", 0) or 0)
        elif kind == "voice":
            rec["bitrate"] = c.bitrate
            rec["limit"] = c.user_limit
        elif kind == "stage":
            rec["topic"] = getattr(c, "topic", None)
        channels.append(rec)
    members = {}
    for m in guild.members:
        ids = [r.id for r in m.roles if not r.is_default() and not r.managed]
        if ids:
            members[str(m.id)] = ids
    return {
        "date": time.time(), "name": guild.name, "everyone": guild.default_role.permissions.value,
        "roles": roles, "channels": channels, "members": members,
        "settings": {
            "afk_channel": guild.afk_channel.id if guild.afk_channel else None,
            "afk_timeout": guild.afk_timeout,
            "system_channel": guild.system_channel.id if guild.system_channel else None,
            "verification": guild.verification_level.value,
            "notifications": guild.default_notifications.value,
            "content_filter": guild.explicit_content_filter.value,
        },
    }
def backup_counts(snap: dict):
    cats = sum(1 for x in snap["channels"] if x["type"] == "category")
    return len(snap["roles"]), cats, len(snap["channels"]) - cats, len(snap.get("members", {}))
async def create_channel_from(guild: discord.Guild, rec: dict, category, overwrites: dict):
    kind = rec["type"]
    name = (rec["name"] or "salon")[:100]
    base = {"overwrites": overwrites, "reason": "Restauration du serveur"}
    if kind == "category":
        return await guild.create_category(name, **base)
    if category is not None:
        base["category"] = category
    topic = rec.get("topic") or None
    if kind in ("text", "news"):
        opts = dict(base)
        if topic:
            opts["topic"] = topic
        if rec.get("nsfw"):
            opts["nsfw"] = True
        if kind == "text" and rec.get("slowmode"):
            opts["slowmode_delay"] = rec["slowmode"]
        if kind == "news":
            try:
                return await guild.create_text_channel(name, news=True, **opts)
            except discord.HTTPException:
                pass
        return await guild.create_text_channel(name, **opts)
    if kind == "voice":
        opts = dict(base)
        opts["bitrate"] = max(8000, min(int(rec.get("bitrate") or 64000), int(guild.bitrate_limit)))
        if rec.get("limit"):
            opts["user_limit"] = rec["limit"]
        return await guild.create_voice_channel(name, **opts)
    if kind == "stage":
        opts = dict(base)
        if topic:
            opts["topic"] = topic
        return await guild.create_stage_channel(name, **opts)
    if kind == "forum":
        opts = dict(base)
        if topic:
            opts["topic"] = topic
        if rec.get("nsfw"):
            opts["nsfw"] = True
        if rec.get("slowmode"):
            opts["slowmode_delay"] = rec["slowmode"]
        return await guild.create_forum(name, **opts)
    return None
async def safe_create(guild: discord.Guild, rec: dict, category, overwrites: dict, errors: list):
    for ows in (overwrites, {}):
        try:
            return await create_channel_from(guild, rec, category, ows)
        except discord.Forbidden:
            continue
        except discord.HTTPException as exc:
            errors.append(f"création de {rec['name']} ({exc.status})")
            return None
    errors.append(f"création de {rec['name']} (permissions)")
    return None
def remap_conf(guild: discord.Guild, idm: dict) -> dict:
    conf = guild_conf(guild.id)
    def m(v):
        return idm.get(v) if isinstance(v, int) else None
    for k in CONF_ID_KEYS:
        conf[k] = m(conf[k])
    conf["role_arrivee_id"] = m(conf["role_arrivee_id"])
    conf["role_membre_id"] = m(conf["role_membre_id"])
    conf["rank_rewards"] = [{**r, "role": idm[r["role"]]} for r in conf["rank_rewards"] if r["role"] in idm]
    conf["cmd_allowed"] = [idm[i] for i in conf["cmd_allowed"] if i in idm]
    conf["antilink_channels"] = [idm[i] for i in conf["antilink_channels"] if i in idm]
    conf["exp_multipliers"] = {str(idm[int(k)]): v for k, v in conf["exp_multipliers"].items()
                               if str(k).isdigit() and int(k) in idm}
    stats = {}
    for key, entry in conf["stats_channels"].items():
        if isinstance(entry, dict) and entry.get("id") in idm:
            stats[key] = {"id": idm[entry["id"]], "template": entry.get("template")}
    conf["stats_channels"] = stats
    conf["tv_channels"] = {}
    conf["honeypot_message"] = None
    write_conf(guild.id, conf)
    return conf
async def restore_snapshot(guild: discord.Guild, snap: dict, report) -> dict:
    me = guild.me
    mine = me.guild_permissions
    errors = []
    idm = {}
    done = {"salons_supprimes": 0, "roles_supprimes": 0, "roles": 0, "salons": 0, "membres": 0}
    channels = list(guild.channels)
    await report(f"🗑️ **Restauration en cours** : suppression des salons (0/{len(channels)})…")
    for i, c in enumerate(channels, 1):
        try:
            await c.delete(reason="Restauration du serveur")
            done["salons_supprimes"] += 1
        except discord.HTTPException as exc:
            errors.append(f"suppression du salon {c.name} ({exc.status})")
        if i % 10 == 0:
            await report(f"🗑️ **Restauration en cours** : suppression des salons ({i}/{len(channels)})…")
    roles = [r for r in sorted(guild.roles, key=lambda x: x.position, reverse=True) if r.is_assignable()]
    await report(f"🗑️ **Restauration en cours** : suppression des rôles (0/{len(roles)})…")
    for i, r in enumerate(roles, 1):
        try:
            await r.delete(reason="Restauration du serveur")
            done["roles_supprimes"] += 1
        except discord.HTTPException as exc:
            errors.append(f"suppression du rôle {r.name} ({exc.status})")
        if i % 10 == 0:
            await report(f"🗑️ **Restauration en cours** : suppression des rôles ({i}/{len(roles)})…")
    try:
        value = snap["everyone"] if mine.administrator else snap["everyone"] & mine.value
        await guild.default_role.edit(permissions=discord.Permissions(value), reason="Restauration du serveur")
    except discord.HTTPException as exc:
        errors.append(f"permissions @everyone ({exc.status})")
    role_list = sorted(snap["roles"], key=lambda x: x["position"], reverse=True)
    for i, rec in enumerate(role_list, 1):
        existing = guild.get_role(rec["id"])
        if existing is not None:
            idm[rec["id"]] = existing.id
            continue
        value = rec["permissions"] if mine.administrator else rec["permissions"] & mine.value
        try:
            role = await guild.create_role(
                name=rec["name"][:100], permissions=discord.Permissions(value),
                colour=discord.Colour(rec["color"]), hoist=rec["hoist"],
                mentionable=rec["mentionable"], reason="Restauration du serveur")
        except discord.HTTPException as exc:
            errors.append(f"création du rôle {rec['name']} ({exc.status})")
            continue
        idm[rec["id"]] = role.id
        done["roles"] += 1
        if i % 10 == 0:
            await report(f"🏷️ **Restauration en cours** : création des rôles ({i}/{len(role_list)})…")
    def resolve_role(rid):
        if rid == guild.id:
            return guild.default_role
        return guild.get_role(idm.get(rid, rid))
    def build_overwrites(items):
        out = {}
        for o in items:
            target = resolve_role(o["id"]) if o["t"] == "role" else guild.get_member(o["id"])
            if target is None:
                continue
            out[target] = discord.PermissionOverwrite.from_pair(
                discord.Permissions(o["allow"]), discord.Permissions(o["deny"]))
        return out
    ordered = sorted(snap["channels"], key=lambda x: x["position"])
    cats = [c for c in ordered if c["type"] == "category"]
    cat_ids = {c["id"] for c in cats}
    loose = [c for c in ordered if c["type"] != "category" and c.get("category") not in cat_ids]
    total = len(ordered)
    async def build_one(rec, category):
        existing = guild.get_channel(rec["id"])
        if existing is not None:
            idm[rec["id"]] = existing.id
            return existing
        created = await safe_create(guild, rec, category, build_overwrites(rec["overwrites"]), errors)
        if created is not None:
            idm[rec["id"]] = created.id
            done["salons"] += 1
            if done["salons"] % 10 == 0:
                await report(f"💬 **Restauration en cours** : création des salons ({done['salons']}/{total})…")
        return created
    for rec in loose:
        await build_one(rec, None)
    for cat in cats:
        category = await build_one(cat, None)
        for rec in [c for c in ordered if c.get("category") == cat["id"]]:
            await build_one(rec, category if isinstance(category, discord.CategoryChannel) else None)
    members = snap.get("members", {})
    await report(f"👥 **Restauration en cours** : rôles des membres (0/{len(members)})…")
    for i, (uid, rids) in enumerate(members.items(), 1):
        member = guild.get_member(int(uid))
        if member is None:
            continue
        wanted = [resolve_role(r) for r in rids]
        wanted = [r for r in wanted if r is not None and r not in member.roles and r.is_assignable()]
        if wanted:
            try:
                await member.add_roles(*wanted, reason="Restauration du serveur")
                done["membres"] += 1
            except discord.HTTPException as exc:
                errors.append(f"rôles de {member} ({exc.status})")
        if i % 25 == 0:
            await report(f"👥 **Restauration en cours** : rôles des membres ({i}/{len(members)})…")
    s = snap.get("settings") or {}
    try:
        kwargs = {}
        afk = guild.get_channel(idm.get(s.get("afk_channel"), 0))
        if isinstance(afk, discord.VoiceChannel):
            kwargs["afk_channel"] = afk
        system = guild.get_channel(idm.get(s.get("system_channel"), 0))
        if isinstance(system, discord.TextChannel):
            kwargs["system_channel"] = system
        if s.get("afk_timeout") is not None:
            kwargs["afk_timeout"] = s["afk_timeout"]
        if s.get("verification") is not None:
            kwargs["verification_level"] = discord.VerificationLevel(s["verification"])
        if s.get("notifications") is not None:
            kwargs["default_notifications"] = discord.NotificationLevel(s["notifications"])
        if s.get("content_filter") is not None:
            kwargs["explicit_content_filter"] = discord.ContentFilter(s["content_filter"])
        if kwargs:
            await guild.edit(reason="Restauration du serveur", **kwargs)
    except (discord.HTTPException, ValueError, TypeError) as exc:
        errors.append(f"paramètres du serveur ({exc})")
    await report("⚙️ **Restauration en cours** : reconfiguration du bot…")
    conf = remap_conf(guild, idm)
    for key, fn in (("reglement_channel", post_reglement), ("honeypot_channel", post_honeypot),
                    ("ticket_channel", post_ticket_panel)):
        ch = guild.get_channel(conf[key] or 0)
        if isinstance(ch, discord.TextChannel):
            try:
                await fn(guild, ch)
            except Exception as exc:
                errors.append(f"panneau {key} ({type(exc).__name__})")
    done["errors"] = errors
    return done
def restore_summary(done: dict) -> str:
    lines = [
        "✅ **Restauration terminée**",
        f"Supprimés : {done['salons_supprimes']} salon(s), {done['roles_supprimes']} rôle(s)",
        f"Recréés : {done['roles']} rôle(s), {done['salons']} salon(s)",
        f"Membres dont les rôles ont été redonnés : {done['membres']}",
    ]
    errors = done.get("errors", [])
    if errors:
        lines.append(f"⚠️ {len(errors)} erreur(s) :")
        lines.extend(f"• {e}" for e in errors[:8])
        if len(errors) > 8:
            lines.append(f"• … et {len(errors) - 8} autre(s)")
    return "\n".join(lines)
class RestoreModal(discord.ui.Modal):
    def __init__(self, view):
        super().__init__(title="Restaurer le serveur")
        self.view_ref = view
        self.confirmation = discord.ui.TextInput(label="Tape RESTAURER pour confirmer",
                                                 placeholder="RESTAURER", max_length=20)
        self.add_item(self.confirmation)
    async def on_submit(self, interaction: discord.Interaction):
        if self.confirmation.value.strip().upper() != "RESTAURER":
            self.view_ref.notice = "❌ Restauration annulée (confirmation incorrecte)."
            return await self.view_ref.update(interaction)
        await interaction.response.defer()
        await self.view_ref.run_restore(interaction)
    async def on_error(self, interaction: discord.Interaction, error: Exception) -> None:
        log(f"ERREUR fenêtre de saisie : {type(error).__name__}: {error}")
        log_exc(error)
        await safe_reply(interaction, "❌ Une erreur est survenue.")


TV_COOLDOWN = 8
TV_REGIONS = ["brazil", "hongkong", "india", "japan", "rotterdam", "russia", "singapore", "south-korea",
              "southafrica", "sydney", "us-central", "us-east", "us-south", "us-west"]
_tv_creating = set()
_tv_cool = {}
_tv_renames = {}

def tv_default_name(member) -> str:
    return f"🔊 {member.display_name}"[:100]

def tv_targets(guild: discord.Guild) -> list:
    out = [guild.default_role]
    for rid in (rid_membre(guild), rid_arrivee(guild)):
        role = guild.get_role(rid)
        if role is not None and role not in out:
            out.append(role)
    return out

async def tv_bot_access(guild: discord.Guild, channel):
    perms = bot_perms(guild, view_channel=True, connect=True, manage_channels=True, move_members=True,
                      send_messages=True, embed_links=True, read_message_history=True)
    if perms:
        try:
            await channel.set_permissions(guild.me, reason="Accès du bot au vocal temporaire", **perms)
        except discord.HTTPException as exc:
            log(f"⚠️ Accès du bot au vocal temporaire impossible : {exc}")

def tv_panel_embed(owner) -> discord.Embed:
    e = discord.Embed(
        title="🎙️ Ton salon vocal",
        description=(f"Propriétaire : {owner.mention}\n\n"
                     "Utilise les boutons ci-dessous pour régler **tout** le salon. "
                     "Seul le propriétaire peut les utiliser.\n"
                     "Impossible de donner des permissions à un autre membre, mais tu peux "
                     "**transférer la propriété** à quelqu'un qui est dans le vocal.\n"
                     "Le salon est supprimé automatiquement quand il est vide."),
        color=discord.Color.blurple())
    return e

async def tv_delete(channel) -> bool:
    guild = channel.guild
    try:
        await channel.delete(reason="Vocal temporaire supprimé")
    except discord.NotFound:
        pass
    except discord.HTTPException as exc:
        log(f"⚠️ Suppression du vocal temporaire impossible : {exc}")
        return False
    conf = guild_conf(guild.id)
    if conf["tv_channels"].pop(str(channel.id), None) is not None:
        write_conf(guild.id, conf)
    _tv_renames.pop(channel.id, None)
    return True

async def tv_set_owner(channel, new_member):
    guild = channel.guild
    conf = guild_conf(guild.id)
    old_id = conf["tv_channels"].get(str(channel.id))
    conf["tv_channels"][str(channel.id)] = new_member.id
    write_conf(guild.id, conf)
    try:
        old = guild.get_member(old_id) if old_id else None
        if old is not None and old.id != new_member.id:
            await channel.set_permissions(old, overwrite=None, reason="Fin de propriété du vocal")
        await channel.set_permissions(new_member, view_channel=True, connect=True,
                                      reason="Nouveau propriétaire du vocal")
    except discord.HTTPException as exc:
        log(f"⚠️ Changement de propriétaire : permissions non mises à jour : {exc}")

async def tv_create(member: discord.Member, hub, conf: dict):
    guild = member.guild
    key = (guild.id, member.id)
    now = time.time()
    if key in _tv_creating or now - _tv_cool.get(key, 0) < TV_COOLDOWN:
        return
    _tv_creating.add(key)
    _tv_cool[key] = now
    if len(_tv_cool) > 500:
        for k in [k for k, t in _tv_cool.items() if now - t > 60]:
            _tv_cool.pop(k, None)
    channel = None
    try:
        for cid, owner_id in list(conf["tv_channels"].items()):
            if owner_id == member.id:
                existing = guild.get_channel(int(cid)) if str(cid).isdigit() else None
                if isinstance(existing, discord.VoiceChannel):
                    await member.move_to(existing)
                    return
        mine = guild.me.guild_permissions
        if not (mine.administrator or (mine.manage_channels and mine.move_members)):
            await send_log(guild, log_embed(
                "⚠️ Vocaux temporaires",
                "Impossible de créer un salon : le bot a besoin de **Gérer les salons** et **Déplacer des membres**."))
            return
        category = guild.get_channel(conf["tv_category"] or 0)
        if not isinstance(category, discord.CategoryChannel):
            category = hub.category
        channel = await guild.create_voice_channel(
            tv_default_name(member), category=category,
            bitrate=max(8000, min(int(hub.bitrate), int(guild.bitrate_limit))),
            reason=f"Vocal temporaire de {member}")
        conf = guild_conf(guild.id)
        conf["tv_channels"][str(channel.id)] = member.id
        write_conf(guild.id, conf)
        await tv_bot_access(guild, channel)
        await channel.set_permissions(member, view_channel=True, connect=True, reason="Propriétaire du vocal")
        try:
            await member.move_to(channel, reason="Vocal temporaire")
        except discord.HTTPException:
            await tv_delete(channel)
            return
        try:
            await channel.send(embed=tv_panel_embed(member), view=TempVoiceView(),
                               allowed_mentions=mentions(member))
        except discord.HTTPException as exc:
            log(f"⚠️ Panneau du vocal temporaire impossible à envoyer : {exc}")
    except discord.HTTPException as exc:
        log(f"⚠️ Création du vocal temporaire impossible : {exc}")
        if channel is not None:
            await tv_delete(channel)
    finally:
        _tv_creating.discard(key)

async def tv_handle_leave(channel, member: discord.Member, conf: dict):
    humans = [m for m in channel.members if not m.bot]
    if not humans:
        await tv_delete(channel)
        return
    if conf["tv_channels"].get(str(channel.id)) == member.id:
        new_owner = humans[0]
        await tv_set_owner(channel, new_owner)
        try:
            await channel.send(f"👑 {new_owner.mention} est maintenant propriétaire du salon "
                               f"({esc(member.display_name)} est parti).",
                               allowed_mentions=mentions(new_owner))
        except discord.HTTPException:
            pass

async def tv_on_move(member: discord.Member, before, after):
    conf = guild_conf(member.guild.id)
    if before.channel is not None and str(before.channel.id) in conf["tv_channels"]:
        await tv_handle_leave(before.channel, member, conf)
    if (conf["tv_enabled"] and conf["tv_hub_channel"] and after.channel is not None
            and after.channel.id == conf["tv_hub_channel"]):
        await tv_create(member, after.channel, conf)

async def tv_cleanup(guild: discord.Guild):
    conf = guild_conf(guild.id)
    changed = False
    for cid, owner_id in list(conf["tv_channels"].items()):
        channel = guild.get_channel(int(cid)) if str(cid).isdigit() else None
        if not isinstance(channel, discord.VoiceChannel):
            conf["tv_channels"].pop(cid, None)
            changed = True
            continue
        humans = [m for m in channel.members if not m.bot]
        if not humans:
            await tv_delete(channel)
        elif owner_id not in [m.id for m in humans]:
            await tv_set_owner(channel, humans[0])
    if changed:
        write_conf(guild.id, conf)

@bot.event
async def on_guild_channel_delete(channel):
    if channel.guild.id in _restoring:
        return
    conf = guild_conf(channel.guild.id)
    changed = False
    if conf["tv_channels"].pop(str(channel.id), None) is not None:
        changed = True
    if conf["tv_hub_channel"] == channel.id:
        conf["tv_hub_channel"] = None
        changed = True
    if changed:
        write_conf(channel.guild.id, conf)

async def tv_guard(interaction: discord.Interaction, owner_only: bool = True):
    guild = interaction.guild
    channel = guild.get_channel(interaction.channel_id) if guild else None
    owner = None
    if isinstance(channel, discord.VoiceChannel):
        owner = guild_conf(guild.id)["tv_channels"].get(str(channel.id))
    if owner is None:
        await safe_reply(interaction, "❌ Ce salon n'est pas un vocal temporaire.")
        return None
    if owner_only and interaction.user.id != owner:
        await safe_reply(interaction, f"❌ Seul le propriétaire du salon (<@{owner}>) peut faire ça.")
        return None
    return channel

async def tv_edit(inter: discord.Interaction, channel, ok_text: str, **kwargs) -> bool:
    if not inter.response.is_done():
        await inter.response.defer(ephemeral=True)
    try:
        await channel.edit(reason="Vocal temporaire", **kwargs)
    except (discord.HTTPException, TypeError) as exc:
        log(f"⚠️ Modification du vocal temporaire impossible : {exc}")
        await inter.followup.send("❌ Modification impossible (limite Discord ou permissions du bot).", ephemeral=True)
        return False
    await inter.followup.send(ok_text, ephemeral=True)
    return True

def tv_rename_wait(channel) -> int:
    now = time.time()
    hist = [t for t in _tv_renames.get(channel.id, []) if now - t < STATS_EDIT_WINDOW]
    _tv_renames[channel.id] = hist
    if len(hist) >= STATS_EDIT_LIMIT:
        return int(STATS_EDIT_WINDOW - (now - hist[0])) + 1
    return 0

def tv_note_rename(channel):
    _tv_renames.setdefault(channel.id, []).append(time.time())

class TvModal(discord.ui.Modal):
    def __init__(self, title, label, default, max_length, apply):
        super().__init__(title=title[:45])
        self.apply = apply
        self.champ = discord.ui.TextInput(label=label[:45], max_length=max_length,
                                          default=str(default)[:max_length] if default is not None else None)
        self.add_item(self.champ)
    async def on_submit(self, interaction: discord.Interaction):
        await self.apply(interaction, self.champ.value)
    async def on_error(self, interaction: discord.Interaction, error: Exception) -> None:
        log(f"ERREUR fenêtre de saisie : {type(error).__name__}: {error}")
        log_exc(error)
        await safe_reply(interaction, "❌ Une erreur est survenue.")

class TvPickView(SafeView):
    def __init__(self, user_id: int, *items):
        super().__init__(timeout=90)
        self.user_id = user_id
        for item in items:
            self.add_item(item)
    async def interaction_check(self, interaction: discord.Interaction) -> bool:
        if interaction.user.id != self.user_id:
            await interaction.response.send_message("❌ Ce menu n'est pas à toi.", ephemeral=True)
            return False
        return True

class TvDeleteView(SafeView):
    def __init__(self, user_id: int, channel):
        super().__init__(timeout=60)
        self.user_id, self.channel = user_id, channel
    async def interaction_check(self, interaction: discord.Interaction) -> bool:
        return interaction.user.id == self.user_id
    @discord.ui.button(label="Oui, supprimer le salon", style=discord.ButtonStyle.danger, emoji="🗑️")
    async def confirm(self, interaction: discord.Interaction, button: discord.ui.Button):
        await interaction.response.edit_message(content="🗑️ Suppression du salon…", view=None)
        await tv_delete(self.channel)

async def tv_a_name(interaction: discord.Interaction):
    ch = await tv_guard(interaction)
    if ch is None:
        return
    async def apply(inter: discord.Interaction, value: str):
        name = " ".join(value.split())[:100]
        if not name:
            return await safe_reply(inter, "❌ Le nom est vide.")
        wait = tv_rename_wait(ch)
        if wait:
            return await safe_reply(inter, f"⏳ Discord limite les renommages : réessaie dans {wait // 60 + 1} min.")
        if await tv_edit(inter, ch, f"✅ Salon renommé : **{esc(name)}**", name=name):
            tv_note_rename(ch)
    await interaction.response.send_modal(TvModal("Renommer le salon", "Nouveau nom", ch.name, 100, apply))

async def tv_a_limit(interaction: discord.Interaction):
    ch = await tv_guard(interaction)
    if ch is None:
        return
    async def apply(inter: discord.Interaction, value: str):
        try:
            v = int(value.strip())
        except ValueError:
            return await safe_reply(inter, "❌ Entre un nombre entier.")
        if not 0 <= v <= 99:
            return await safe_reply(inter, "❌ La limite doit être entre 0 (illimité) et 99.")
        await tv_edit(inter, ch, f"✅ Limite : **{v if v else 'illimitée'}**", user_limit=v)
    await interaction.response.send_modal(TvModal("Limite de membres", "0 = illimité, max 99", ch.user_limit, 2, apply))

async def tv_a_bitrate(interaction: discord.Interaction):
    ch = await tv_guard(interaction)
    if ch is None:
        return
    max_kbps = max(8, int(ch.guild.bitrate_limit) // 1000)
    async def apply(inter: discord.Interaction, value: str):
        try:
            v = int(value.strip())
        except ValueError:
            return await safe_reply(inter, "❌ Entre un nombre entier (en kbps).")
        if not 8 <= v <= max_kbps:
            return await safe_reply(inter, f"❌ Le débit doit être entre 8 et {max_kbps} kbps.")
        await tv_edit(inter, ch, f"✅ Débit : **{v} kbps**", bitrate=v * 1000)
    await interaction.response.send_modal(
        TvModal(f"Débit (8 à {max_kbps} kbps)", "Débit en kbps", ch.bitrate // 1000, 4, apply))

async def tv_a_slow(interaction: discord.Interaction):
    ch = await tv_guard(interaction)
    if ch is None:
        return
    async def apply(inter: discord.Interaction, value: str):
        try:
            v = int(value.strip())
        except ValueError:
            return await safe_reply(inter, "❌ Entre un nombre entier de secondes.")
        if not 0 <= v <= 21600:
            return await safe_reply(inter, "❌ Le mode lent doit être entre 0 et 21600 secondes.")
        await tv_edit(inter, ch, f"🐌 Mode lent du chat : **{v}s**" if v else "🐇 Mode lent désactivé.",
                      slowmode_delay=v)
    await interaction.response.send_modal(
        TvModal("Mode lent du chat", "Secondes (0 = off)", getattr(ch, "slowmode_delay", 0) or 0, 5, apply))

async def tv_a_nsfw(interaction: discord.Interaction):
    ch = await tv_guard(interaction)
    if ch is None:
        return
    new = not ch.nsfw
    await tv_edit(interaction, ch, f"🔞 Salon NSFW : **{'activé' if new else 'désactivé'}**", nsfw=new)

async def tv_toggle_perm(interaction: discord.Interaction, perm: str, on_text: str, off_text: str):
    ch = await tv_guard(interaction)
    if ch is None:
        return
    await interaction.response.defer(ephemeral=True)
    guild = ch.guild
    state = getattr(ch.overwrites_for(guild.default_role), perm) is False
    try:
        for target in tv_targets(guild):
            await ch.set_permissions(target, reason="Vocal temporaire", **{perm: None if state else False})
    except discord.HTTPException:
        return await interaction.followup.send("❌ Impossible de modifier les permissions.", ephemeral=True)
    await interaction.followup.send(off_text if state else on_text, ephemeral=True)

async def tv_a_lock(interaction: discord.Interaction):
    await tv_toggle_perm(interaction, "connect", "🔒 Salon verrouillé : plus personne ne peut le rejoindre.",
                         "🔓 Salon déverrouillé.")

async def tv_a_hide(interaction: discord.Interaction):
    await tv_toggle_perm(interaction, "view_channel", "🙈 Salon caché pour les autres membres.",
                         "👁️ Salon visible pour tout le monde.")

async def tv_a_region(interaction: discord.Interaction):
    ch = await tv_guard(interaction)
    if ch is None:
        return
    async def pick(inter: discord.Interaction, value: str):
        region = None if value == "auto" else value
        await tv_edit(inter, ch, f"🌍 Région : **{value}**", rtc_region=region)
    options = [discord.SelectOption(label="Automatique", value="auto")]
    options += [discord.SelectOption(label=r, value=r) for r in TV_REGIONS]
    await interaction.response.send_message(
        "Choisis la région vocale :", ephemeral=True,
        view=TvPickView(interaction.user.id, KeySelect("Région…", pick, options, 0)))

async def tv_a_video(interaction: discord.Interaction):
    ch = await tv_guard(interaction)
    if ch is None:
        return
    full = ch.video_quality_mode == discord.VideoQualityMode.full
    mode = discord.VideoQualityMode.auto if full else discord.VideoQualityMode.full
    await tv_edit(interaction, ch, f"📹 Qualité vidéo : **{'automatique' if full else '720p'}**",
                  video_quality_mode=mode)

async def tv_a_kick(interaction: discord.Interaction):
    ch = await tv_guard(interaction)
    if ch is None:
        return
    async def pick(inter: discord.Interaction, member):
        if member.id == inter.user.id:
            return await safe_reply(inter, "❌ Tu ne peux pas t'expulser toi-même.")
        if not isinstance(member, discord.Member) or member not in ch.members:
            return await safe_reply(inter, "❌ Ce membre n'est pas dans ton salon.")
        if is_protected(member, guild_conf(inter.guild_id)):
            return await safe_reply(inter, "❌ Tu ne peux pas expulser un membre du staff.")
        try:
            await member.move_to(None, reason=f"Expulsé du vocal par {inter.user}")
        except discord.HTTPException:
            return await safe_reply(inter, "❌ Impossible d'expulser ce membre.")
        await inter.response.edit_message(content=f"👢 {esc(member.display_name)} a été expulsé du salon.", view=None)
    await interaction.response.send_message(
        "Choisis le membre à expulser du salon :", ephemeral=True,
        view=TvPickView(interaction.user.id, UserSel("Membre à expulser…", pick, 0)))

async def tv_a_transfer(interaction: discord.Interaction):
    ch = await tv_guard(interaction)
    if ch is None:
        return
    async def pick(inter: discord.Interaction, member):
        if member.id == inter.user.id:
            return await safe_reply(inter, "❌ Tu es déjà propriétaire.")
        if not isinstance(member, discord.Member) or member.bot or member not in ch.members:
            return await safe_reply(inter, "❌ Choisis un membre (pas un bot) qui est dans ton salon.")
        await tv_set_owner(ch, member)
        await inter.response.edit_message(content=f"👑 {esc(member.display_name)} est le nouveau propriétaire.", view=None)
        try:
            await ch.send(f"👑 {member.mention} est maintenant propriétaire du salon.",
                          allowed_mentions=mentions(member))
        except discord.HTTPException:
            pass
    await interaction.response.send_message(
        "Choisis le nouveau propriétaire (il doit être dans le vocal) :", ephemeral=True,
        view=TvPickView(interaction.user.id, UserSel("Nouveau propriétaire…", pick, 0)))

async def tv_a_claim(interaction: discord.Interaction):
    ch = await tv_guard(interaction, owner_only=False)
    if ch is None:
        return
    owner_id = guild_conf(ch.guild.id)["tv_channels"].get(str(ch.id))
    if interaction.user.id == owner_id:
        return await safe_reply(interaction, "Tu es déjà le propriétaire 😉")
    if interaction.user not in ch.members:
        return await safe_reply(interaction, "❌ Tu dois être dans le vocal pour le récupérer.")
    if any(m.id == owner_id for m in ch.members):
        return await safe_reply(interaction, "❌ Le propriétaire est toujours dans le salon.")
    await tv_set_owner(ch, interaction.user)
    await interaction.response.send_message(f"👑 {interaction.user.mention} est maintenant propriétaire du salon.",
                                            allowed_mentions=mentions(interaction.user))

async def tv_a_reset(interaction: discord.Interaction):
    ch = await tv_guard(interaction)
    if ch is None:
        return
    await interaction.response.defer(ephemeral=True)
    guild = ch.guild
    conf = guild_conf(guild.id)
    owner = guild.get_member(conf["tv_channels"].get(str(ch.id), 0))
    hub = guild.get_channel(conf["tv_hub_channel"] or 0)
    kwargs = dict(user_limit=0, nsfw=False, rtc_region=None, video_quality_mode=discord.VideoQualityMode.auto,
                  bitrate=max(8000, min(int(hub.bitrate) if isinstance(hub, discord.VoiceChannel) else 64000,
                                        int(guild.bitrate_limit))))
    renamed = False
    if owner is not None and not tv_rename_wait(ch):
        kwargs["name"] = tv_default_name(owner)
        renamed = True
    try:
        await ch.edit(reason="Réinitialisation du vocal temporaire", **kwargs)
        try:
            await ch.edit(slowmode_delay=0, reason="Réinitialisation du vocal temporaire")
        except (discord.HTTPException, TypeError):
            pass
        for target in tv_targets(guild):
            await ch.set_permissions(target, connect=None, view_channel=None, reason="Réinitialisation du vocal")
    except discord.HTTPException:
        return await interaction.followup.send("❌ Réinitialisation impossible.", ephemeral=True)
    if renamed:
        tv_note_rename(ch)
    await interaction.followup.send("♻️ Salon réinitialisé (nom, limite, débit, région, verrou, visibilité…).",
                                    ephemeral=True)

async def tv_a_delete(interaction: discord.Interaction):
    ch = await tv_guard(interaction)
    if ch is None:
        return
    await interaction.response.send_message("⚠️ Supprimer le salon ? Tout le monde sera déconnecté.",
                                            view=TvDeleteView(interaction.user.id, ch), ephemeral=True)

async def tv_a_info(interaction: discord.Interaction):
    ch = await tv_guard(interaction, owner_only=False)
    if ch is None:
        return
    guild = ch.guild
    ow = ch.overwrites_for(guild.default_role)
    owner_id = guild_conf(guild.id)["tv_channels"].get(str(ch.id))
    e = discord.Embed(title=f"ℹ️ {ch.name}", color=discord.Color.blurple())
    e.add_field(name="Propriétaire", value=f"<@{owner_id}>")
    e.add_field(name="Membres", value=f"{len([m for m in ch.members if not m.bot])}/{ch.user_limit or '∞'}")
    e.add_field(name="Débit", value=f"{ch.bitrate // 1000} kbps")
    e.add_field(name="Région", value=str(ch.rtc_region or "automatique"))
    e.add_field(name="Verrouillé", value="oui" if ow.connect is False else "non")
    e.add_field(name="Caché", value="oui" if ow.view_channel is False else "non")
    e.add_field(name="NSFW", value="oui" if ch.nsfw else "non")
    e.add_field(name="Vidéo", value="720p" if ch.video_quality_mode == discord.VideoQualityMode.full else "auto")
    await interaction.response.send_message(embed=e, ephemeral=True)

TV_ACTIONS = {
    "name": tv_a_name, "limit": tv_a_limit, "bitrate": tv_a_bitrate, "slow": tv_a_slow, "nsfw": tv_a_nsfw,
    "lock": tv_a_lock, "hide": tv_a_hide, "region": tv_a_region, "video": tv_a_video, "info": tv_a_info,
    "kick": tv_a_kick, "transfer": tv_a_transfer, "claim": tv_a_claim, "reset": tv_a_reset, "delete": tv_a_delete,
}
_S = discord.ButtonStyle.secondary
_R = discord.ButtonStyle.danger
TV_BUTTONS = [
    ("name", "Nom", "✏️", 0, _S), ("limit", "Limite", "👥", 0, _S), ("bitrate", "Débit", "🎚️", 0, _S),
    ("slow", "Mode lent", "🐌", 0, _S), ("nsfw", "NSFW", "🔞", 0, _S),
    ("lock", "Verrouiller", "🔒", 1, _S), ("hide", "Cacher", "🙈", 1, _S), ("region", "Région", "🌍", 1, _S),
    ("video", "Vidéo", "📹", 1, _S), ("info", "Infos", "ℹ️", 1, _S),
    ("kick", "Expulser", "👢", 2, _S), ("transfer", "Transférer", "👑", 2, _S),
    ("claim", "Récupérer", "🙋", 2, _S), ("reset", "Réinitialiser", "♻️", 2, _S),
    ("delete", "Supprimer", "🗑️", 2, _R),
]

class TvButton(discord.ui.Button):
    def __init__(self, key, label, emoji, row, style):
        super().__init__(label=label, emoji=emoji, style=style, row=row, custom_id=f"tv:{key}")
        self.key = key
    async def callback(self, interaction: discord.Interaction):
        await TV_ACTIONS[self.key](interaction)

class TempVoiceView(SafeView):
    def __init__(self):
        super().__init__(timeout=None)
        for key, label, emoji, row, style in TV_BUTTONS:
            self.add_item(TvButton(key, label, emoji, row, style))

def is_direct_mention(message: discord.Message) -> bool:
    if bot.user is None:
        return False
    content = message.content or ""
    return f"<@{bot.user.id}>" in content or f"<@!{bot.user.id}>" in content

_stay_lock = None
_stay_err = {}

def schedule_stay_sync():
    try:
        task = asyncio.get_running_loop().create_task(sync_stay_all())
    except RuntimeError:
        return
    _bg_tasks.add(task)
    task.add_done_callback(_bg_tasks.discard)

async def sync_stay_all():
    global _stay_lock
    if _stay_lock is None:
        _stay_lock = asyncio.Lock()
    async with _stay_lock:
        limit = asyncio.Semaphore(5)
        async def one(guild):
            async with limit:
                try:
                    await sync_stay(guild)
                except Exception as exc:
                    log(f"⚠️ Erreur vocal 24/7 : {type(exc).__name__}: {exc}")
        await asyncio.gather(*(one(guild) for guild in list(bot.guilds)))

async def sync_stay(guild: discord.Guild):
    conf = guild_conf(guild.id)
    target = guild.get_channel(conf["stay_channel"] or 0)
    vc = guild.voice_client
    if not isinstance(target, (discord.VoiceChannel, discord.StageChannel)) or guild_config_busy(guild.id):
        if vc is not None:
            try:
                await vc.disconnect(force=True)
            except Exception as exc:
                log(f"⚠️ Déconnexion vocale impossible : {exc}")
        return
    if vc is not None and vc.is_connected():
        if vc.channel is None or vc.channel.id != target.id:
            try:
                await vc.move_to(target)
            except Exception as exc:
                log(f"⚠️ Déplacement vocal impossible : {exc}")
        return
    if vc is not None:
        try:
            await vc.disconnect(force=True)
        except Exception:
            pass
    try:
        await asyncio.wait_for(target.connect(self_deaf=True, reconnect=True), timeout=30)
    except Exception as exc:
        now = time.time()
        if now - _stay_err.get(guild.id, 0) > 600:
            _stay_err[guild.id] = now
            log(f"⚠️ Connexion vocale 24/7 impossible ({type(exc).__name__}: {exc}). Vérifie que PyNaCl est "
                "installé (pip install -U PyNaCl) et que le bot a Voir le salon + Se connecter.")


TEXT = [discord.ChannelType.text]
CMD_TYPES = [discord.ChannelType.text, discord.ChannelType.voice, discord.ChannelType.category,
             discord.ChannelType.forum, discord.ChannelType.stage_voice, discord.ChannelType.news]
SECTIONS = [
    ("home", "Vue d'ensemble", "🔧"),
    ("reglement", "Règlement", "📜"),
    ("logs", "Logs", "📋"),
    ("arrivee", "Arrivées", "👋"),
    ("depart", "Départs", "🚪"),
    ("ping", "Ping d'arrivée", "🔔"),
    ("honeypot", "Honeypot", "🍯"),
    ("moderation", "Anti-liens / anti-ping", "🛡️"),
    ("booster", "Boosters", "💎"),
    ("xp", "XP", "✨"),
    ("rankup", "Rangs automatiques", "🏅"),
    ("commandes", "Salon des commandes", "⌨️"),
    ("vocal", "Vocal et activité", "🔊"),
    ("tickets", "Tickets", "🎫"),
    ("stats", "Statistiques", "📊"),
    ("reseaux", "Réseaux sociaux", "🌐"),
    ("tempvoc", "Vocaux temporaires", "🎙️"),
    ("restvoc", "Bot en vocal 24/7", "🎧"),
    ("sauvegarde", "Sauvegarde du serveur", "💾"),
    ("reset", "Tout réinitialiser", "🗑️"),
]
CHANNEL_KEY = {"reglement": "reglement_channel", "logs": "logs", "arrivee": "arrivee_channel",
               "depart": "depart_channel", "ping": "ping_channel", "honeypot": "honeypot_channel"}
SIMPLE_INFO = {
    "reglement": ("📜 Règlement", "Salon où le règlement est posté avec le bouton d'acceptation.\n"
                                  "Choisir un salon (re)poste le règlement et règle les permissions."),
    "logs": ("📋 Logs", "Salon des logs (sanctions, tickets, boosts...). Il est caché aux membres."),
    "arrivee": ("👋 Arrivées", "Salon des cartes de bienvenue."),
    "depart": ("🚪 Départs", "Salon des cartes d'au revoir (peut être le même que les arrivées)."),
    "ping": ("🔔 Ping d'arrivée", "Le nouvel arrivant est ping dans ce salon, puis le message est supprimé."),
    "honeypot": ("🍯 Honeypot", "Salon piège : quiconque y écrit est softban (si activé)."),
}
def xp_summary(c: dict) -> str:
    return (f"{'activée' if c['exp_enabled'] else 'désactivée'} | annonces : {ch_txt(c['exp_channel'])}\n"
            f"Boosters : {mult_txt(float(c['exp_booster_mult']))} | salons modifiés : {len(c['exp_multipliers'])}")
def tickets_summary(c: dict) -> str:
    return (f"Panneau : {ch_txt(c['ticket_channel'])}\nCatégorie : {ch_txt(c['ticket_category'])}\n"
            f"Staff : {role_txt(c['staff_role'])}")
def cmd_summary(c: dict) -> str:
    return (f"{ch_txt(c['cmd_channel'])} ({'verrou actif' if c['cmd_lock_enabled'] else 'verrou coupé'})\n"
            f"Autorisés en plus : {len(c['cmd_allowed'])}")
def voice_summary(c: dict) -> str:
    return (f"{'activé' if c['voice_enabled'] else 'désactivé'} | seul ignoré : "
            f"{'oui' if c['voice_need_company'] else 'non'} | sourdine ignorée : "
            f"{'oui' if c['voice_ignore_deaf'] else 'non'}")
def socials_summary(c: dict) -> str:
    entries = social_entries(c)
    if not entries:
        return "Aucun réseau configuré"
    return " ".join(f"{SOCIALS[k][1]} {SOCIALS[k][0]}" for k in SOCIALS if k in entries)
def moderation_summary(c: dict) -> str:
    return (f"Liens : {'🟢 actif' if c['antilink_enabled'] else '🔴 inactif'} | "
            f"pings : {'🟢 actif' if c['antiping_enabled'] else '🔴 inactif'}")
RANK_TYPES = {
    "niveau": ("Niveau", "✨"),
    "messages": ("Messages envoyés", "💬"),
    "vocal": ("Heures en vocal", "🔊"),
    "serie": ("Meilleure série (jours)", "🔥"),
}
RANK_MAX = 25
def rank_lines(conf: dict) -> str:
    lines = [f"{RANK_TYPES[r['type']][1]} <@&{r['role']}> : {RANK_TYPES[r['type']][0]} ≥ {r['value']}"
             for r in conf["rank_rewards"] if r.get("type") in RANK_TYPES]
    return "\n".join(lines) or "Aucun rang configuré."
async def apply_ranks(member: discord.Member, announce: bool = True, fallback=None) -> bool:
    conf = guild_conf(member.guild.id)
    rewards = [r for r in conf["rank_rewards"] if r.get("type") in RANK_TYPES]
    key = (member.guild.id, member.id)
    if member.bot or not conf["rank_enabled"] or not rewards or key in _ranking:
        return False
    rec = member_row(member.guild.id, member.id)
    stats = {"niveau": level_from_xp(rec["xp"])[0], "messages": rec["messages"],
             "vocal": rec["voice"] // 3600, "serie": rec["best"]}
    earned = [r for r in rewards if stats[r["type"]] >= r["value"]]
    if not earned:
        return False
    if not conf["rank_stack"]:
        top = {}
        for r in earned:
            if r["type"] not in top or r["value"] > top[r["type"]]["value"]:
                top[r["type"]] = r
        earned = list(top.values())
    wanted = {r["role"] for r in earned}
    owned = {role.id for role in member.roles}
    add = [role for role in map(member.guild.get_role, wanted - owned) if role and role.is_assignable()]
    remove = []
    if not conf["rank_stack"]:
        others = {r["role"] for r in rewards} - wanted
        remove = [role for role in member.roles if role.id in others and role.is_assignable()]
    if not add and not remove:
        return False
    _ranking.add(key)
    try:
        if add:
            await member.add_roles(*add, reason="Rang automatique")
        if remove:
            await member.remove_roles(*remove, reason="Rang automatique")
    except discord.HTTPException as exc:
        log(f"⚠️ Rang automatique impossible pour {member.id} : {exc}")
        return False
    finally:
        _ranking.discard(key)
    if announce and conf["rank_announce"] and add:
        channel = member.guild.get_channel(conf["rank_channel"] or 0) or fallback
        if isinstance(channel, discord.abc.Messageable):
            for role in add:
                text = conf["rank_message"].replace("{membre}", member.mention).replace("{role}", esc(role.name))
                try:
                    await channel.send(text[:2000], allowed_mentions=mentions(member))
                except discord.HTTPException:
                    break
    return True
def panel_embed(guild: discord.Guild, section: str, confirm=None, social=None) -> discord.Embed:
    c = guild_conf(guild.id)
    e = discord.Embed(color=discord.Color.blurple())
    if confirm:
        e.title, e.color = "⚠️ Confirmation", discord.Color.red()
        if confirm == "config":
            e.description = ("Tu vas **supprimer toute la configuration** (salons, rôles, rangs, tickets, honeypot, commandes, réseaux sociaux). "
                             "Les warns, l'XP et l'activité sont conservés. Les salons et messages déjà créés ne sont pas supprimés.")
        elif confirm == "voice":
            e.description = "Tu vas **remettre à zéro le vocal, les messages et les séries de tous les membres**. Action irréversible."
        else:
            e.description = "Tu vas **remettre à zéro l'XP de tous les membres**. Action irréversible."
        return e
    if section == "home":
        e.title = "🔧 Configuration"
        e.description = "Choisis une section dans le menu ci-dessous et modifie-la directement ici."
        e.add_field(name="📜 Règlement", value=ch_txt(c["reglement_channel"]))
        e.add_field(name="📋 Logs", value=ch_txt(c["logs"]))
        e.add_field(name="👋 Arrivées", value=ch_txt(c["arrivee_channel"]))
        e.add_field(name="🚪 Départs", value=ch_txt(c["depart_channel"]))
        e.add_field(name="🔔 Ping d'arrivée", value=ch_txt(c["ping_channel"]))
        e.add_field(name="🍯 Honeypot",
                    value=f"{ch_txt(c['honeypot_channel'])} ({'actif' if c['honeypot_enabled'] else 'inactif'})")
        e.add_field(name="🛡️ Anti-liens / anti-ping", value=moderation_summary(c))
        e.add_field(name="💎 Booster", value=role_txt(c["booster_role"]))
        e.add_field(name="✨ XP", value=xp_summary(c))
        e.add_field(name="🏅 Rangs automatiques",
                    value=f"{'actifs' if c['rank_enabled'] else 'désactivés'} | {len(c['rank_rewards'])} rang(s)")
        e.add_field(name="⌨️ Commandes", value=cmd_summary(c))
        e.add_field(name="🔊 Vocal", value=voice_summary(c))
        e.add_field(name="🎫 Tickets", value=tickets_summary(c))
        e.add_field(name="📊 Statistiques",
                    value=f"{len(c['stats_channels'])} compteur(s)\nCatégorie : {ch_txt(c['stats_category'])}")
        e.add_field(name="🌐 Réseaux sociaux", value=socials_summary(c))
        e.add_field(name="🎙️ Vocaux temporaires",
                    value=f"{ch_txt(c['tv_hub_channel'])} ({'actif' if c['tv_enabled'] else 'inactif'})")
        e.add_field(name="🎧 Bot en vocal 24/7", value=ch_txt(c["stay_channel"]))
        snap_home = get_backup(guild.id)
        e.add_field(name="💾 Sauvegarde",
                    value=f"<t:{int(snap_home['date'])}:R>" if snap_home else "aucune")
    elif section in SIMPLE_INFO:
        title, desc = SIMPLE_INFO[section]
        e.title = title
        e.description = f"{desc}\n\n**Salon actuel :** {ch_txt(c[CHANNEL_KEY[section]])}"
        if section == "honeypot":
            e.description += f"\n**État :** {'🟢 ACTIF' if c['honeypot_enabled'] else '🔴 DÉSACTIVÉ (log seulement)'}"
        if section == "reglement":
            e.description += (f"\n**Rôle membre :** {role_txt(c['role_membre_id'])}\n"
                              f"**Texte :** {'personnalisé' if c['rules'] else 'par défaut'}")
        if section == "arrivee":
            e.description += f"\n**Rôle d'arrivée (facultatif) :** {role_txt(c['role_arrivee_id'])}"
        if section in ("arrivee", "depart"):
            custom = guild_background_file(guild.id).exists()
            e.description += (f"\n**Image de fond :** {'personnalisée' if custom else 'par défaut'} "
                              "(commande `/fond_bienvenue`)")
    elif section == "rankup":
        e.title = "🏅 Rangs automatiques"
        e.description = (
            f"**État :** {'🟢 actif' if c['rank_enabled'] else '🔴 désactivé'}\n"
            f"**Cumul des rôles :** {'oui' if c['rank_stack'] else 'non (seul le plus haut de chaque type)'}\n"
            f"**Annonces :** {'oui' if c['rank_announce'] else 'non'} | salon : {ch_txt(c['rank_channel'])}\n"
            f"**Message :** {c['rank_message']}\n\n{rank_lines(c)}")
        e.set_footer(text="Choisis le type de condition, puis le rôle. Un seuil de 0 retire le rang.")
    elif section == "moderation":
        e.title = "🛡️ Anti-liens et anti-spam de pings"
        e.description = (
            f"**Anti-liens :** {'🟢 actif' if c['antilink_enabled'] else '🔴 désactivé'}\n"
            f"**Avertir automatiquement :** {'oui' if c['antilink_warn'] else 'non (suppression seule)'}\n"
            f"**Staff exempté :** {'oui' if c['antilink_staff_bypass'] else 'non'}\n\n"
            "Tout message contenant un lien est supprimé : `http://`, `https://`, `www.`, `nom.com`, `nom.gg/xxx`, "
            "`discord.gg`, `site(.)com`, `site [dot] com`, IP, liens cachés par du markdown ou des caractères "
            "invisibles, etc. Les tickets sont toujours exemptés. Les messages modifiés sont aussi contrôlés.\n\n"
            f"**Anti-spam de pings :** {'🟢 actif' if c['antiping_enabled'] else '🔴 désactivé'}\n"
            f"Plus de {PING_SPAM_LIMIT} pings du même membre en {PING_SPAM_WINDOW} s = warn + suppression de ses "
            f"pings de membres pendant {PING_BLOCK_SECONDS // 60} min.")
        if not MESSAGE_CONTENT_ENABLED:
            e.description += "\n\n⚠️ **L'anti-liens ne fonctionne pas** : mets `MESSAGE_CONTENT_INTENT=1` dans le `.env`."
        e.add_field(name="Salons / catégories où les liens sont autorisés",
                    value="\n".join(f"<#{i}>" for i in c["antilink_channels"][:20]) or "Aucun", inline=False)
        e.set_footer(text="Sélectionne un salon déjà autorisé dans le menu pour le retirer.")
    elif section == "booster":
        e.title = "💎 Boosters"
        e.description = ("Rôle donné automatiquement aux boosters du serveur.\n\n"
                         f"**Rôle actuel :** {role_txt(c['booster_role'])}")
    elif section == "xp":
        e.title = "✨ XP"
        e.description = xp_summary(c)
        mults = c["exp_multipliers"]
        lignes = []
        for cid in list(mults)[:15]:
            v = _mult_value(mults, cid)
            lignes.append(f"<#{cid}> → {mult_txt(v) if v is not None else 'valeur invalide'}")
        e.add_field(name="Multiplicateurs par salon / catégorie",
                    value="\n".join(lignes) or "Aucun (tout est à x1)", inline=False)
        e.set_footer(text="Choisis un salon/catégorie dans le 2e menu pour définir son multiplicateur (1 = retirer).")
    elif section == "commandes":
        e.title = "⌨️ Salon des commandes"
        e.description = (
            f"**Salon principal :** {ch_txt(c['cmd_channel'])}\n"
            f"**Verrou :** {'🟢 actif' if c['cmd_lock_enabled'] else '🔴 désactivé'}\n"
            f"**Staff exempté partout :** {'oui' if c['cmd_staff_bypass'] else 'non'}\n\n"
            "Les commandes ne marchent que dans le salon principal et dans les salons / catégories autorisés ci-dessous. "
            "Ailleurs, la commande est refusée en privé et les messages qui ressemblent à une commande sont supprimés.\n"
            "`/config` et `/fermer` (dans un ticket) restent toujours utilisables.")
        e.add_field(name="Autres salons / catégories autorisés",
                    value="\n".join(f"<#{i}>" for i in c["cmd_allowed"][:20]) or "Aucun", inline=False)
        footer = "Sélectionne un salon déjà autorisé dans le 2e menu pour le retirer."
        if not MESSAGE_CONTENT_ENABLED:
            footer += " La suppression des messages demande MESSAGE_CONTENT_INTENT=1."
        e.set_footer(text=footer)
    elif section == "vocal":
        e.title = "🔊 Vocal et activité"
        e.description = (
            f"{voice_summary(c)}\n\n"
            "Le bot compte le temps passé en vocal, les messages envoyés et les jours d'activité consécutifs. "
            "Ces chiffres alimentent `/leaderboard` et `/rank`.\n\n"
            f"Membres suivis : **{db.execute('SELECT COUNT(*) FROM members WHERE guild_id=?', (guild.id,)).fetchone()[0]}**\n"
            f"En vocal comptabilisé en ce moment : **{sum(1 for k in voice_sessions if k[0] == guild.id)}**")
        e.set_footer(text="Le salon AFK n'est jamais compté.")
    elif section == "tickets":
        e.title = "🎫 Tickets"
        e.description = tickets_summary(c)
        e.set_footer(text="Choisir le salon du panneau le (re)poste automatiquement.")
    elif section == "stats":
        e.title = "📊 Statistiques"
        lignes = []
        for key, entry in c["stats_channels"].items():
            if key in STATS and isinstance(entry, dict):
                lignes.append(f"{STATS[key][1]} <#{entry.get('id')}> → `{entry.get('template')}`")
        e.description = (f"**Catégorie :** {ch_txt(c['stats_category'])}\n\n"
                         + ("\n".join(lignes) or "Aucun compteur pour l'instant."))
        e.add_field(name="Variables disponibles", value=" ".join(f"`{{{k}}}`" for k in STATS), inline=False)
        e.set_footer(text="Vérification toutes les 30 s. Discord limite à 2 renommages / 10 min par salon.")
    elif section == "reseaux":
        e.title = "🌐 Réseaux sociaux"
        entries = social_entries(c)
        e.description = ("Renseigne à la main le lien et la description de chaque réseau. "
                         "Ils sont affichés par la commande `/reseaux_sociaux`.\n"
                         "Un réseau non configuré n'est pas affiché.")
        for k, (nom, em, _, _) in SOCIALS.items():
            entry = entries.get(k)
            label = f"{em} {nom}" + (" • sélectionné" if k == social else "")
            if entry:
                value = f"🟢 [Lien]({entry['url']})\n`{entry['url']}`"
                value += f"\n> {entry['description']}" if entry["description"] else "\n> *Pas de description*"
            else:
                value = "⚪ Non configuré"
            e.add_field(name=label, value=value[:1024], inline=False)
        e.set_footer(text="Choisis un réseau dans le menu, puis configure-le, modifie-le ou retire-le.")
    elif section == "tempvoc":
        e.title = "🎙️ Vocaux temporaires"
        e.description = (
            f"**État :** {'🟢 actif' if c['tv_enabled'] else '🔴 désactivé'}\n"
            f"**Salon « Rejoins pour créer » :** {ch_txt(c['tv_hub_channel'])}\n"
            f"**Catégorie des salons créés :** {ch_txt(c['tv_category'])}\n"
            f"**Salons temporaires en ce moment :** {len(c['tv_channels'])}\n\n"
            "Quand un membre rejoint le salon hub, le bot crée un vocal à son nom dans la catégorie choisie "
            "et l'y déplace. Le chat du vocal contient un panneau pour tout régler (nom, limite, débit, "
            "verrouillage, visibilité, région, mode lent…). Aucune permission ne peut être donnée à un autre "
            "membre : seule la propriété du salon peut être transférée. Le salon est supprimé quand il est vide.")
        e.set_footer(text="Le bot doit avoir : Gérer les salons, Déplacer des membres, Se connecter.")
    elif section == "restvoc":
        e.title = "🎧 Bot en vocal 24h/24"
        vc = guild.voice_client
        etat = "🟢 connecté" if vc is not None and vc.is_connected() else "⚪ non connecté"
        e.description = (
            f"**Salon :** {ch_txt(c['stay_channel'])}\n**État actuel :** {etat}\n\n"
            "🟢 En ligne ou 🌙 Inactif : le bot reste dans le salon.\n"
            "🔴 Configuration en cours (ne pas déranger) : le bot quitte le vocal, puis revient tout seul "
            "quand tu fermes le panneau `/config` (ou après 10 min sans y toucher).")
        e.set_footer(text="Nécessite PyNaCl installé et les permissions Voir le salon + Se connecter.")
    elif section == "sauvegarde":
        e.title = "💾 Sauvegarde du serveur"
        snap = get_backup(guild.id)
        if snap:
            r, cat, sal, mem = backup_counts(snap)
            e.description = (f"**Dernière sauvegarde :** <t:{int(snap['date'])}:F> (<t:{int(snap['date'])}:R>)\n"
                             f"Rôles : **{r}** | Catégories : **{cat}** | Salons : **{sal}** | Membres avec rôles : **{mem}**")
        else:
            e.description = "Aucune sauvegarde pour ce serveur."
        e.add_field(name="Ce qui est sauvegardé",
                    value="Rôles (nom, couleur, permissions, ordre), catégories, salons (type, sujet, mode lent, NSFW, "
                          "limites vocales), toutes les permissions des salons, catégories et rôles, rôles de chaque "
                          "membre, paramètres du serveur (AFK, salon système, vérification).", inline=False)
        e.add_field(name="⚠️ Restauration",
                    value="**Supprime TOUS les salons et rôles** puis reconstruit le serveur depuis la sauvegarde. "
                          "Réservé au propriétaire. Les messages ne sont pas restaurés. Fais ta sauvegarde quand le "
                          "serveur est sain, pas après un raid.", inline=False)
        e.set_footer(text="Mets le rôle du bot tout en haut de la liste des rôles avant de restaurer.")
    elif section == "reset":
        e.title = "🗑️ Tout réinitialiser"
        e.description = "Choisis ce que tu veux remettre à zéro. Une confirmation te sera demandée."
    return e
class SectionSelect(discord.ui.Select):
    def __init__(self, current: str):
        super().__init__(
            placeholder="Choisis une section…", row=0,
            options=[discord.SelectOption(label=l, value=v, emoji=em, default=(v == current))
                     for v, l, em in SECTIONS])
    async def callback(self, interaction: discord.Interaction):
        self.view.section = self.values[0]
        self.view.confirm = None
        await self.view.update(interaction)
class ChSelect(discord.ui.ChannelSelect):
    def __init__(self, placeholder, handler, types, row):
        super().__init__(placeholder=placeholder, channel_types=types, min_values=1, max_values=1, row=row)
        self.handler = handler
    async def callback(self, interaction: discord.Interaction):
        await self.handler(interaction, self.values[0])
class RoleSel(discord.ui.RoleSelect):
    def __init__(self, placeholder, handler, row):
        super().__init__(placeholder=placeholder, min_values=1, max_values=1, row=row)
        self.handler = handler
    async def callback(self, interaction: discord.Interaction):
        await self.handler(interaction, self.values[0])
class UserSel(discord.ui.UserSelect):
    def __init__(self, placeholder, handler, row):
        super().__init__(placeholder=placeholder, min_values=1, max_values=1, row=row)
        self.handler = handler
    async def callback(self, interaction: discord.Interaction):
        await self.handler(interaction, self.values[0])
class Btn(discord.ui.Button):
    def __init__(self, label, handler, style=discord.ButtonStyle.secondary, emoji=None, row=None):
        super().__init__(label=label, style=style, emoji=emoji, row=row)
        self.handler = handler
    async def callback(self, interaction: discord.Interaction):
        await self.handler(interaction)
class ValueModal(discord.ui.Modal):
    def __init__(self, view, title, label, placeholder, apply):
        super().__init__(title=title[:45])
        self.view_ref, self.apply = view, apply
        self.valeur = discord.ui.TextInput(label=label[:45], placeholder=placeholder, max_length=6)
        self.add_item(self.valeur)
    async def on_submit(self, interaction: discord.Interaction):
        try:
            v = float(self.valeur.value.replace(",", "."))
        except ValueError:
            self.view_ref.notice = "❌ Valeur invalide."
            return await self.view_ref.update(interaction)
        await self.apply(interaction, v)
    async def on_error(self, interaction: discord.Interaction, error: Exception) -> None:
        log(f"ERREUR fenêtre de saisie : {type(error).__name__}: {error}")
        log_exc(error)
        await safe_reply(interaction, "❌ Une erreur est survenue.")
class TextModal(discord.ui.Modal):
    def __init__(self, view, title, label, apply, default="", max_length=100, long=False, required=True):
        super().__init__(title=title[:45])
        self.view_ref, self.apply = view, apply
        self.champ = discord.ui.TextInput(
            label=label[:45], default=default[:max_length], max_length=max_length, required=required,
            style=discord.TextStyle.paragraph if long else discord.TextStyle.short)
        self.add_item(self.champ)
    async def on_submit(self, interaction: discord.Interaction):
        await self.apply(interaction, self.champ.value.strip())
    async def on_error(self, interaction: discord.Interaction, error: Exception) -> None:
        log_exc(error)
        await safe_reply(interaction, "❌ Une erreur est survenue.")
class ConfigView(SafeView):
    def __init__(self, guild: discord.Guild, owner_id: int):
        super().__init__(timeout=600)
        self.guild, self.owner_id = guild, owner_id
        self.section, self.confirm, self.notice = "home", None, None
        self.social_plat = "youtube"
        self.rank_type = "niveau"
        self.key = (guild.id, id(self))
        touch_config(self.key)
        schedule_stay_sync()
        self.build()
    async def interaction_check(self, interaction: discord.Interaction) -> bool:
        if interaction.user.id != self.owner_id:
            await interaction.response.send_message("❌ Ce panneau n'est pas à toi.", ephemeral=True)
            return False
        touch_config(self.key)
        return True
    async def on_timeout(self):
        _config_touch.pop(self.key, None)
        await sync_stay_all()
    async def update(self, interaction: discord.Interaction):
        self.build()
        kw = dict(content=redact(self.notice) if self.notice else None,
                  embed=panel_embed(self.guild, self.section, self.confirm, self.social_plat), view=self)
        self.notice = None
        if interaction.response.is_done():
            await interaction.edit_original_response(**kw)
        else:
            await interaction.response.edit_message(**kw)
    def build(self):
        self.clear_items()
        self.add_item(SectionSelect(self.section))
        if self.confirm:
            self.add_item(Btn("Oui, confirmer", self.do_confirm, discord.ButtonStyle.danger, "⚠️", 1))
            self.add_item(Btn("Annuler", self.cancel_confirm, discord.ButtonStyle.secondary, "✖️", 1))
            return
        s, c = self.section, guild_conf(self.guild.id)
        red = discord.ButtonStyle.danger
        grey = discord.ButtonStyle.secondary
        green = discord.ButtonStyle.success
        if s in CHANNEL_KEY:
            key = CHANNEL_KEY[s]
            self.add_item(ChSelect("Choisir un salon…", partial(self.pick_channel, key), TEXT, 1))
            if s == "reglement":
                self.add_item(Btn("Reposter", self.repost_reglement, emoji="🔄", row=2))
                self.add_item(Btn("Modifier le texte", self.ask_rules, emoji="✏️", row=2))
                self.add_item(RoleSel("Rôle membre (donné à l'acceptation)…",
                                      partial(self.pick_role, "role_membre_id"), 3))
            if s in ("arrivee", "depart"):
                self.add_item(Btn("Aperçu", partial(self.preview, s), emoji="👁️", row=2))
            if s == "arrivee":
                self.add_item(RoleSel("Rôle donné à l'arrivée…", partial(self.pick_role, "role_arrivee_id"), 3))
                self.add_item(Btn("Retirer le rôle", partial(self.clear_keys, ["role_arrivee_id"]), row=4))
            if s == "honeypot":
                on = c["honeypot_enabled"]
                self.add_item(Btn("Désactiver" if on else "Activer", self.toggle_honeypot,
                                  grey if on else green, "🔴" if on else "🟢", 2))
            self.add_item(Btn("Retirer", partial(self.clear_keys, [key]), red, "🗑️", 2))
        elif s == "moderation":
            on = c["antilink_enabled"]
            self.add_item(Btn(f"Anti-liens : {'activé' if on else 'désactivé'}",
                              partial(self.toggle_flag, "antilink_enabled", "🔗 Anti-liens activé.", "🔗 Anti-liens désactivé."),
                              green if on else grey, "🔗", 1))
            self.add_item(Btn(f"Avertir : {'oui' if c['antilink_warn'] else 'non'}",
                              partial(self.toggle_flag, "antilink_warn",
                                      "⚠️ Les liens donnent un avertissement.", "⚠️ Les liens sont supprimés sans avertissement."),
                              grey, "⚠️", 1))
            self.add_item(Btn(f"Staff exempté : {'oui' if c['antilink_staff_bypass'] else 'non'}",
                              partial(self.toggle_flag, "antilink_staff_bypass",
                                      "🛡️ Le staff peut poster des liens.", "🛡️ Le staff est aussi soumis à l'anti-liens."),
                              grey, "🛡️", 1))
            on_ping = c["antiping_enabled"]
            self.add_item(Btn(f"Anti-ping : {'activé' if on_ping else 'désactivé'}",
                              partial(self.toggle_flag, "antiping_enabled", "📢 Anti-spam de pings activé.",
                                      "📢 Anti-spam de pings désactivé."),
                              green if on_ping else grey, "📢", 2))
            self.add_item(Btn("Vider les salons autorisés", self.clear_link_channels, emoji="🧹", row=2))
            self.add_item(ChSelect("Autoriser / retirer les liens dans un salon ou une catégorie…",
                                   self.toggle_link_channel, CMD_TYPES, 3))
        elif s == "booster":
            self.add_item(RoleSel("Choisir le rôle booster…", partial(self.pick_role, "booster_role"), 1))
            self.add_item(Btn("Retirer", partial(self.clear_keys, ["booster_role"]), red, "🗑️", 2))
        elif s == "xp":
            self.add_item(ChSelect("Salon des annonces de niveau…", partial(self.pick_channel, "exp_channel"), TEXT, 1))
            self.add_item(ChSelect("Multiplicateur d'un salon / d'une catégorie…", self.ask_channel_mult,
                                   [discord.ChannelType.text, discord.ChannelType.voice,
                                    discord.ChannelType.category], 2))
            on = c["exp_enabled"]
            self.add_item(Btn("Désactiver l'XP" if on else "Activer l'XP", self.toggle_xp,
                              grey if on else green, "🔴" if on else "🟢", 3))
            self.add_item(Btn("XP boosters", self.ask_booster_mult, emoji="💎", row=3))
            self.add_item(Btn("Vider multiplicateurs", self.clear_mults, emoji="🧹", row=3))
            self.add_item(Btn("Retirer annonces", partial(self.clear_keys, ["exp_channel"]), red, "🗑️", 3))
            self.add_item(UserSel("Remettre l'XP d'un membre à zéro…", self.reset_member_xp, 4))
        elif s == "rankup":
            self.add_item(KeySelect("Type de condition…", self.pick_rank_type,
                                    [discord.SelectOption(label=v[0], value=k, emoji=v[1], default=(k == self.rank_type))
                                     for k, v in RANK_TYPES.items()], 1))
            self.add_item(RoleSel("Ajouter / modifier / retirer un rang…", self.ask_rank_value, 2))
            self.add_item(ChSelect("Salon des annonces de rang…", partial(self.pick_channel, "rank_channel"), TEXT, 3))
            on = c["rank_enabled"]
            self.add_item(Btn("Désactiver" if on else "Activer",
                              partial(self.toggle_flag, "rank_enabled", "🏅 Rangs activés.", "🏅 Rangs désactivés."),
                              grey if on else green, row=4))
            self.add_item(Btn(f"Cumul : {'oui' if c['rank_stack'] else 'non'}",
                              partial(self.toggle_flag, "rank_stack", "🏅 Les rôles se cumulent.",
                                      "🏅 Seul le rang le plus haut est gardé."), row=4))
            self.add_item(Btn(f"Annonces : {'oui' if c['rank_announce'] else 'non'}",
                              partial(self.toggle_flag, "rank_announce", "📣 Annonces activées.",
                                      "🔕 Annonces désactivées."), row=4))
            self.add_item(Btn("Message", self.ask_rank_message, emoji="✏️", row=4))
            self.add_item(Btn("Synchroniser", self.sync_ranks, green, "🔄", 4))
        elif s == "commandes":
            self.add_item(ChSelect("Salon principal des commandes…", partial(self.pick_channel, "cmd_channel"), TEXT, 1))
            self.add_item(ChSelect("Autoriser / retirer un salon ou une catégorie…", self.toggle_cmd_allowed, CMD_TYPES, 2))
            on = c["cmd_lock_enabled"]
            self.add_item(Btn("Désactiver le verrou" if on else "Activer le verrou",
                              partial(self.toggle_flag, "cmd_lock_enabled", "⌨️ Verrou activé.", "⌨️ Verrou désactivé."),
                              grey if on else green, "🔴" if on else "🟢", 3))
            bypass = c["cmd_staff_bypass"]
            self.add_item(Btn(f"Staff exempté : {'oui' if bypass else 'non'}",
                              partial(self.toggle_flag, "cmd_staff_bypass",
                                      "🛡️ Le staff peut utiliser les commandes partout.",
                                      "🛡️ Le staff est soumis au verrou."),
                              grey, "🛡️", 3))
            self.add_item(Btn("Vider les autorisations", self.clear_cmd_allowed, emoji="🧹", row=3))
            self.add_item(Btn("Retirer le salon principal", partial(self.clear_keys, ["cmd_channel"]), red, "🗑️", 4))
        elif s == "vocal":
            self.add_item(Btn(f"Suivi vocal : {'activé' if c['voice_enabled'] else 'désactivé'}",
                              partial(self.toggle_flag, "voice_enabled", "🔊 Suivi vocal activé.", "🔊 Suivi vocal désactivé."),
                              green if c["voice_enabled"] else grey, "🔊", 1))
            self.add_item(Btn(f"Ignorer si seul : {'oui' if c['voice_need_company'] else 'non'}",
                              partial(self.toggle_flag, "voice_need_company",
                                      "👥 Le temps seul en vocal est ignoré.", "👥 Le temps seul en vocal est compté."),
                              grey, "👥", 1))
            self.add_item(Btn(f"Ignorer sourdine : {'oui' if c['voice_ignore_deaf'] else 'non'}",
                              partial(self.toggle_flag, "voice_ignore_deaf",
                                      "🎧 Le temps en sourdine est ignoré.", "🎧 Le temps en sourdine est compté."),
                              grey, "🎧", 1))
            self.add_item(UserSel("Remettre l'activité d'un membre à zéro…", self.reset_member_activity, 2))
            self.add_item(Btn("Activité de tous à zéro", partial(self.ask_confirm, "voice"), red, "🧽", 3))
        elif s == "tickets":
            self.add_item(ChSelect("Salon du panneau de tickets…", partial(self.pick_channel, "ticket_channel"), TEXT, 1))
            self.add_item(ChSelect("Catégorie des tickets…", partial(self.pick_channel, "ticket_category"),
                                   [discord.ChannelType.category], 2))
            self.add_item(RoleSel("Rôle du staff…", partial(self.pick_role, "staff_role"), 3))
            self.add_item(Btn("Reposter le panneau", self.repost_tickets, emoji="🔄", row=4))
            self.add_item(Btn("Tout retirer", partial(self.clear_keys, ["ticket_channel", "ticket_category", "staff_role"]),
                              red, "🗑️", 4))
        elif s == "stats":
            self.add_item(ChSelect("Catégorie des statistiques…", self.pick_stats_category,
                                   [discord.ChannelType.category], 1))
            self.add_item(KeySelect("Ajouter / modifier un compteur…", self.ask_stat,
                                    [discord.SelectOption(label=v[0], value=k, emoji=v[1])
                                     for k, v in STATS.items()], 2))
            self.add_item(Btn("Créer la catégorie", self.create_stats_category, emoji="📁", row=3))
            self.add_item(Btn("Actualiser", self.refresh_stats_now, emoji="🔄", row=3))
            self.add_item(Btn("Tout supprimer", self.clear_stats, red, "🗑️", 3))
            existing = [k for k in c["stats_channels"] if k in STATS]
            if existing:
                self.add_item(KeySelect("Supprimer un compteur…", self.delete_stat,
                                        [discord.SelectOption(label=STATS[k][0], value=k, emoji=STATS[k][1])
                                         for k in existing], 4))
        elif s == "reseaux":
            p = self.social_plat
            configured = p in social_entries(c)
            self.add_item(KeySelect("Choisir un réseau…", self.pick_social_platform,
                                    [discord.SelectOption(label=v[0], value=k, emoji=v[1], default=(k == p),
                                                          description="Configuré" if k in social_entries(c) else "Non configuré")
                                     for k, v in SOCIALS.items()], 1))
            self.add_item(Btn("Modifier" if configured else "Configurer", self.ask_social,
                              green if not configured else grey, "✏️", 2))
            remove = Btn("Retirer ce réseau", self.remove_social, red, "🗑️", 2)
            remove.disabled = not configured
            self.add_item(remove)
            clear_all = Btn("Tout retirer", self.clear_socials, red, "🧹", 2)
            clear_all.disabled = not social_entries(c)
            self.add_item(clear_all)
        elif s == "tempvoc":
            self.add_item(ChSelect("Salon « Rejoins pour créer »…", partial(self.pick_channel, "tv_hub_channel"),
                                   [discord.ChannelType.voice], 1))
            self.add_item(ChSelect("Catégorie des salons créés…", partial(self.pick_channel, "tv_category"),
                                   [discord.ChannelType.category], 2))
            on = c["tv_enabled"]
            self.add_item(Btn("Désactiver" if on else "Activer",
                              partial(self.toggle_flag, "tv_enabled", "🎙️ Vocaux temporaires activés.",
                                      "🎙️ Vocaux temporaires désactivés."),
                              grey if on else green, "🔴" if on else "🟢", 3))
            self.add_item(Btn("Créer le salon hub", self.create_tv_hub, emoji="➕", row=3))
            self.add_item(Btn("Retirer", partial(self.clear_keys, ["tv_hub_channel", "tv_category"]), red, "🗑️", 3))
        elif s == "restvoc":
            self.add_item(ChSelect("Salon vocal où rester 24h/24…", partial(self.pick_channel, "stay_channel"),
                                   [discord.ChannelType.voice, discord.ChannelType.stage_voice], 1))
            self.add_item(Btn("Retirer", partial(self.clear_keys, ["stay_channel"]), red, "🗑️", 2))
        elif s == "sauvegarde":
            self.add_item(Btn("Sauvegarder maintenant", self.make_backup, green, "💾", 1))
            self.add_item(Btn("Restaurer (tout supprimer)", self.ask_restore, red, "♻️", 1))
            self.add_item(Btn("Supprimer la sauvegarde", self.delete_backup, red, "🗑️", 1))
        elif s == "reset":
            self.add_item(Btn("Réinitialiser la config", partial(self.ask_confirm, "config"), red, "🗑️", 1))
            self.add_item(Btn("Remettre toute l'XP à zéro", partial(self.ask_confirm, "xp"), red, "🧽", 1))
            self.add_item(Btn("Remettre l'activité à zéro", partial(self.ask_confirm, "voice"), red, "🧽", 1))
    async def pick_channel(self, key, interaction: discord.Interaction, picked):
        await interaction.response.defer()
        ch = self.guild.get_channel(picked.id)
        if ch is None:
            self.notice = "❌ Salon introuvable."
            return await self.update(interaction)
        try:
            if key == "reglement_channel":
                await post_reglement(self.guild, ch)
            elif key == "logs":
                await prepare_logs(self.guild, ch)
            elif key == "honeypot_channel":
                await post_honeypot(self.guild, ch)
            elif key == "ticket_channel":
                await post_ticket_panel(self.guild, ch)
        except RuntimeError as exc:
            self.notice = f"❌ {exc}"
            return await self.update(interaction)
        except discord.HTTPException:
            self.notice = "❌ Permissions manquantes (Gérer les salons / rôles / messages)."
            return await self.update(interaction)
        conf = guild_conf(self.guild.id)
        conf[key] = ch.id
        write_conf(self.guild.id, conf)
        self.notice = f"✅ Enregistré : {ch.mention}"
        await self.update(interaction)
    async def pick_role(self, key, interaction: discord.Interaction, role: discord.Role):
        await interaction.response.defer()
        if key in ("booster_role", "role_membre_id", "role_arrivee_id") and not role.is_assignable():
            self.notice = "❌ Je ne peux pas donner ce rôle (il est au-dessus du mien ou géré par une intégration)."
            return await self.update(interaction)
        conf = guild_conf(self.guild.id)
        conf[key] = role.id
        write_conf(self.guild.id, conf)
        self.notice = f"✅ Enregistré : {role.mention}"
        if key == "booster_role":
            n = await sync_boosters(self.guild, role)
            self.notice += f" ({n} booster(s) actuel(s) mis à jour)"
        await self.update(interaction)
    async def clear_keys(self, keys, interaction: discord.Interaction):
        conf = guild_conf(self.guild.id)
        for k in keys:
            conf[k] = None
        if "honeypot_channel" in keys:
            conf["honeypot_enabled"] = False
            conf["honeypot_message"] = None
        write_conf(self.guild.id, conf)
        self.notice = "🗑️ Retiré."
        await self.update(interaction)
    async def toggle_flag(self, key, text_on, text_off, interaction: discord.Interaction):
        conf = guild_conf(self.guild.id)
        conf[key] = not conf[key]
        write_conf(self.guild.id, conf)
        if key.startswith("voice_"):
            sync_voice(self.guild)
        self.notice = text_on if conf[key] else text_off
        await self.update(interaction)
    async def toggle_cmd_allowed(self, interaction: discord.Interaction, picked):
        conf = guild_conf(self.guild.id)
        if picked.id in conf["cmd_allowed"]:
            conf["cmd_allowed"] = [i for i in conf["cmd_allowed"] if i != picked.id]
            self.notice = f"🗑️ <#{picked.id}> n'est plus autorisé pour les commandes."
        else:
            conf["cmd_allowed"].append(picked.id)
            self.notice = f"✅ Commandes autorisées dans <#{picked.id}>."
        write_conf(self.guild.id, conf)
        await self.update(interaction)
    async def clear_cmd_allowed(self, interaction: discord.Interaction):
        conf = guild_conf(self.guild.id)
        conf["cmd_allowed"] = []
        write_conf(self.guild.id, conf)
        self.notice = "🧹 Autorisations vidées."
        await self.update(interaction)
    async def toggle_link_channel(self, interaction: discord.Interaction, picked):
        conf = guild_conf(self.guild.id)
        if picked.id in conf["antilink_channels"]:
            conf["antilink_channels"] = [i for i in conf["antilink_channels"] if i != picked.id]
            self.notice = f"🛡️ Les liens sont de nouveau bloqués dans <#{picked.id}>."
        else:
            conf["antilink_channels"].append(picked.id)
            self.notice = f"✅ Les liens sont autorisés dans <#{picked.id}>."
        write_conf(self.guild.id, conf)
        await self.update(interaction)
    async def clear_link_channels(self, interaction: discord.Interaction):
        conf = guild_conf(self.guild.id)
        conf["antilink_channels"] = []
        write_conf(self.guild.id, conf)
        self.notice = "🧹 Salons autorisés vidés."
        await self.update(interaction)
    async def repost_reglement(self, interaction: discord.Interaction):
        await interaction.response.defer()
        ch = self.guild.get_channel(guild_conf(self.guild.id)["reglement_channel"] or 0)
        if ch is None:
            self.notice = "❌ Choisis d'abord un salon."
        else:
            try:
                await post_reglement(self.guild, ch)
                self.notice = "✅ Règlement reposté."
            except (RuntimeError, discord.HTTPException) as exc:
                self.notice = f"❌ {exc}"
        await self.update(interaction)
    async def repost_tickets(self, interaction: discord.Interaction):
        await interaction.response.defer()
        ch = self.guild.get_channel(guild_conf(self.guild.id)["ticket_channel"] or 0)
        if ch is None:
            self.notice = "❌ Choisis d'abord le salon du panneau."
        else:
            try:
                await post_ticket_panel(self.guild, ch)
                self.notice = "✅ Panneau reposté."
            except discord.HTTPException:
                self.notice = "❌ Permissions manquantes."
        await self.update(interaction)
    async def preview(self, kind, interaction: discord.Interaction):
        await interaction.response.defer()
        user = interaction.user
        subtitle, _, colors = card_texts(self.guild, user, kind)
        try:
            buf = await render_card(self.guild, user, subtitle, colors)
        except Exception as exc:
            log(f"ERREUR aperçu carte : {type(exc).__name__}: {exc}")
            return await interaction.followup.send("❌ Impossible de générer l'aperçu (voir la console).",
                                                   ephemeral=True)
        await interaction.followup.send(file=discord.File(buf, filename="apercu.jpg"), ephemeral=True)
    async def toggle_honeypot(self, interaction: discord.Interaction):
        conf = guild_conf(self.guild.id)
        if not conf["honeypot_channel"] and not conf["honeypot_enabled"]:
            self.notice = "❌ Choisis d'abord un salon honeypot."
        else:
            conf["honeypot_enabled"] = not conf["honeypot_enabled"]
            write_conf(self.guild.id, conf)
            self.notice = "🍯 Honeypot **activé**." if conf["honeypot_enabled"] else "🍯 Honeypot **désactivé** (log seulement)."
        await self.update(interaction)
    async def toggle_xp(self, interaction: discord.Interaction):
        conf = guild_conf(self.guild.id)
        conf["exp_enabled"] = not conf["exp_enabled"]
        write_conf(self.guild.id, conf)
        self.notice = "✨ XP activée." if conf["exp_enabled"] else "✨ XP désactivée."
        await self.update(interaction)
    async def ask_channel_mult(self, interaction: discord.Interaction, picked):
        async def apply(inter: discord.Interaction, v: float):
            if not 0 <= v <= 10:
                self.notice = "❌ La valeur doit être entre 0 et 10."
                return await self.update(inter)
            conf = guild_conf(self.guild.id)
            if v == 1:
                conf["exp_multipliers"].pop(str(picked.id), None)
                self.notice = f"✨ <#{picked.id}> : XP normale (x1)."
            else:
                conf["exp_multipliers"][str(picked.id)] = v
                self.notice = f"✨ <#{picked.id}> : {mult_txt(v)}."
            write_conf(self.guild.id, conf)
            await self.update(inter)
        await interaction.response.send_modal(ValueModal(
            self, "Multiplicateur d'XP", "Multiplicateur (0 = aucune XP, 1 = normal)",
            "ex : 0.5 (moitié), 2 (double), 1 (retirer)", apply))
    async def ask_booster_mult(self, interaction: discord.Interaction):
        async def apply(inter: discord.Interaction, v: float):
            if not 1 <= v <= 10:
                self.notice = "❌ La valeur doit être entre 1 et 10."
                return await self.update(inter)
            conf = guild_conf(self.guild.id)
            conf["exp_booster_mult"] = v
            write_conf(self.guild.id, conf)
            self.notice = f"💎 XP des boosters : {mult_txt(v)}."
            await self.update(inter)
        await interaction.response.send_modal(ValueModal(
            self, "XP des boosters", "Multiplicateur (1 à 10)", "ex : 1.5", apply))
    async def clear_mults(self, interaction: discord.Interaction):
        conf = guild_conf(self.guild.id)
        conf["exp_multipliers"] = {}
        write_conf(self.guild.id, conf)
        self.notice = "🧹 Tous les multiplicateurs ont été retirés."
        await self.update(interaction)
    async def pick_rank_type(self, interaction: discord.Interaction, value: str):
        self.rank_type = value
        await self.update(interaction)
    async def ask_rank_value(self, interaction: discord.Interaction, role: discord.Role):
        if not role.is_assignable():
            self.notice = "❌ Je ne peux pas donner ce rôle (hiérarchie ou rôle géré)."
            return await self.update(interaction)
        if role.permissions.administrator or role.permissions.manage_guild or role.permissions.manage_roles:
            self.notice = "❌ Un rôle avec des permissions d'administration ne peut pas être un rang."
            return await self.update(interaction)
        kind = self.rank_type
        async def apply(inter, text):
            conf = guild_conf(self.guild.id)
            rewards = [r for r in conf["rank_rewards"] if r["role"] != role.id]
            if not (text.isdecimal() and int(text) <= 10 ** 7):
                self.notice = "❌ Entre un nombre entier entre 0 et 10 000 000."
            elif int(text) == 0:
                conf["rank_rewards"] = rewards
                write_conf(self.guild.id, conf)
                self.notice = f"🗑️ Rang {role.mention} retiré."
            elif len(rewards) >= RANK_MAX:
                self.notice = f"❌ Maximum {RANK_MAX} rangs."
            else:
                rewards.append({"role": role.id, "type": kind, "value": int(text)})
                conf["rank_rewards"] = sorted(rewards, key=lambda r: (r["type"], r["value"]))
                write_conf(self.guild.id, conf)
                self.notice = f"✅ {role.mention} : {RANK_TYPES[kind][0]} ≥ {int(text)}."
            await self.update(inter)
        await interaction.response.send_modal(TextModal(
            self, f"Rang : {RANK_TYPES[kind][0]}", "Seuil à atteindre (0 = retirer)", apply, max_length=8))
    async def ask_rank_message(self, interaction: discord.Interaction):
        async def apply(inter, text):
            conf = guild_conf(self.guild.id)
            conf["rank_message"] = text
            write_conf(self.guild.id, conf)
            self.notice = "✅ Message enregistré."
            await self.update(inter)
        await interaction.response.send_modal(TextModal(
            self, "Message de rang", "Variables : {membre} {role}", apply,
            default=guild_conf(self.guild.id)["rank_message"], max_length=300))
    async def ask_rules(self, interaction: discord.Interaction):
        async def apply(inter, text):
            conf = guild_conf(self.guild.id)
            conf["rules"] = text
            write_conf(self.guild.id, conf)
            self.notice = "✅ Règlement enregistré. Clique sur Reposter pour le publier."
            await self.update(inter)
        await interaction.response.send_modal(TextModal(
            self, "Texte du règlement", "Règlement (vide = texte par défaut)", apply,
            default=guild_conf(self.guild.id)["rules"] or "\n\n".join(REGLES),
            max_length=3900, long=True, required=False))
    async def sync_ranks(self, interaction: discord.Interaction):
        await interaction.response.defer()
        rows = db.execute("SELECT user_id FROM members WHERE guild_id=?", (self.guild.id,)).fetchall()
        changed = 0
        for (user_id,) in rows:
            member = self.guild.get_member(user_id)
            if member and await apply_ranks(member, announce=False):
                changed += 1
        self.notice = f"🔄 Synchronisation terminée : {changed} membre(s) mis à jour."
        await self.update(interaction)
    async def reset_member_xp(self, interaction: discord.Interaction, member):
        reset_xp(self.guild.id, member.id)
        self.notice = f"🧽 XP de {member.mention} remise à zéro."
        await self.update(interaction)
    async def reset_member_activity(self, interaction: discord.Interaction, member):
        reset_activity(self.guild.id, member.id)
        self.notice = f"🧽 Activité de {member.mention} remise à zéro."
        await self.update(interaction)
    async def pick_stats_category(self, interaction: discord.Interaction, picked):
        await interaction.response.defer()
        category = self.guild.get_channel(picked.id)
        if not isinstance(category, discord.CategoryChannel):
            self.notice = "❌ Catégorie introuvable."
            return await self.update(interaction)
        conf = guild_conf(self.guild.id)
        conf["stats_category"] = category.id
        write_conf(self.guild.id, conf)
        moved = 0
        for entry in conf["stats_channels"].values():
            channel = stat_channel(self.guild, entry)
            if channel is not None and channel.category_id != category.id:
                try:
                    await channel.edit(category=category, sync_permissions=False)
                    moved += 1
                except discord.HTTPException:
                    pass
        self.notice = f"✅ Catégorie enregistrée : {category.name}" + (f" ({moved} salon(s) déplacé(s))" if moved else "")
        await self.update(interaction)
    async def create_stats_category(self, interaction: discord.Interaction):
        await interaction.response.defer()
        try:
            category = await self.guild.create_category(
                "📊 Statistiques", overwrites=stat_overwrites(self.guild),
                position=0, reason="Catégorie des statistiques")
        except discord.HTTPException:
            self.notice = "❌ Permissions manquantes (Gérer les salons)."
            return await self.update(interaction)
        conf = guild_conf(self.guild.id)
        conf["stats_category"] = category.id
        write_conf(self.guild.id, conf)
        self.notice = f"✅ Catégorie créée : {category.mention}"
        await self.update(interaction)
    async def ask_stat(self, interaction: discord.Interaction, key):
        entry = guild_conf(self.guild.id)["stats_channels"].get(key)
        current = entry.get("template") if isinstance(entry, dict) else None
        if not isinstance(current, str):
            current = STATS[key][2]
        async def apply(inter: discord.Interaction, template: str):
            await inter.response.defer()
            try:
                await apply_stat(self.guild, key, template)
                self.notice = f"✅ Compteur « {STATS[key][0]} » enregistré."
            except discord.HTTPException:
                self.notice = "❌ Impossible de créer ou modifier le salon (permission Gérer les salons ?)."
            await self.update(inter)
        await interaction.response.send_modal(StatModal(self, key, current, apply))
    async def delete_stat(self, interaction: discord.Interaction, key):
        await interaction.response.defer()
        await remove_stat(self.guild, key)
        self.notice = f"🗑️ Compteur « {STATS[key][0]} » supprimé."
        await self.update(interaction)
    async def clear_stats(self, interaction: discord.Interaction):
        await interaction.response.defer()
        for key in list(guild_conf(self.guild.id)["stats_channels"]):
            await remove_stat(self.guild, key)
        self.notice = "🗑️ Tous les compteurs ont été supprimés."
        await self.update(interaction)
    async def refresh_stats_now(self, interaction: discord.Interaction):
        await interaction.response.defer()
        await refresh_stats(self.guild)
        self.notice = "🔄 Statistiques actualisées."
        await self.update(interaction)
    async def pick_social_platform(self, interaction: discord.Interaction, key):
        self.social_plat = key
        await self.update(interaction)
    async def ask_social(self, interaction: discord.Interaction):
        plat = self.social_plat
        current = social_entries(guild_conf(self.guild.id)).get(plat)
        async def apply(inter: discord.Interaction, link: str, description: str):
            url, error = social_clean_url(plat, link)
            if error:
                self.notice = f"❌ {error}"
                return await self.update(inter)
            conf = guild_conf(self.guild.id)
            conf["socials"][plat] = {"url": url, "description": (description or "").strip()[:SOCIAL_DESC_MAX]}
            write_conf(self.guild.id, conf)
            self.notice = f"✅ {SOCIALS[plat][0]} enregistré."
            await self.update(inter)
        await interaction.response.send_modal(SocialModal(self, plat, current, apply))
    async def remove_social(self, interaction: discord.Interaction):
        conf = guild_conf(self.guild.id)
        if self.social_plat in conf["socials"]:
            conf["socials"].pop(self.social_plat, None)
            write_conf(self.guild.id, conf)
            self.notice = f"🗑️ {SOCIALS[self.social_plat][0]} retiré."
        else:
            self.notice = f"❌ {SOCIALS[self.social_plat][0]} n'est pas configuré."
        await self.update(interaction)
    async def clear_socials(self, interaction: discord.Interaction):
        conf = guild_conf(self.guild.id)
        conf["socials"] = {}
        write_conf(self.guild.id, conf)
        self.notice = "🧹 Tous les réseaux sociaux ont été retirés."
        await self.update(interaction)
    async def make_backup(self, interaction: discord.Interaction):
        await interaction.response.defer()
        snap = make_snapshot(self.guild)
        save_backup(self.guild.id, snap)
        r, c, s, m = backup_counts(snap)
        self.notice = f"💾 Sauvegarde créée : {r} rôle(s), {c} catégorie(s), {s} salon(s), {m} membre(s) avec rôles."
        await self.update(interaction)
    async def delete_backup(self, interaction: discord.Interaction):
        await interaction.response.defer()
        delete_backup_row(self.guild.id)
        self.notice = "🗑️ Sauvegarde supprimée."
        await self.update(interaction)
    async def ask_restore(self, interaction: discord.Interaction):
        mine = self.guild.me.guild_permissions
        if interaction.user.id != self.guild.owner_id:
            self.notice = "❌ Seul le propriétaire du serveur peut lancer une restauration."
        elif get_backup(self.guild.id) is None:
            self.notice = "❌ Aucune sauvegarde : crée-en une d'abord."
        elif self.guild.id in _restoring:
            self.notice = "⏳ Une restauration est déjà en cours."
        elif not (mine.administrator or (mine.manage_channels and mine.manage_roles)):
            self.notice = "❌ Le bot a besoin des permissions Administrateur (ou Gérer les salons + Gérer les rôles)."
        else:
            return await interaction.response.send_modal(RestoreModal(self))
        await self.update(interaction)
    async def run_restore(self, interaction: discord.Interaction):
        snap = get_backup(self.guild.id)
        if snap is None or self.guild.id in _restoring:
            self.notice = "❌ Restauration impossible."
            return await self.update(interaction)
        _restoring.add(self.guild.id)
        async def report(text):
            try:
                await interaction.edit_original_response(content=text, embed=None, view=None)
            except discord.HTTPException:
                pass
        summary = "❌ La restauration a échoué (voir la console)."
        try:
            done = await restore_snapshot(self.guild, snap, report)
            summary = restore_summary(done)
        except Exception as exc:
            log(f"ERREUR restauration : {type(exc).__name__}: {exc}")
            log_exc(exc)
        finally:
            _restoring.discard(self.guild.id)
        await report(summary)
        await send_log(self.guild, log_embed("♻️ Serveur restauré", summary, discord.Color.green()))
        try:
            await interaction.user.send(summary[:1900])
        except discord.HTTPException:
            pass
        _config_touch.pop(self.key, None)
        self.stop()
    async def create_tv_hub(self, interaction: discord.Interaction):
        await interaction.response.defer()
        conf = guild_conf(self.guild.id)
        category = self.guild.get_channel(conf["tv_category"] or 0)
        if not isinstance(category, discord.CategoryChannel):
            category = None
        try:
            hub = await self.guild.create_voice_channel("➕ Crée ton salon", category=category,
                                                        reason="Salon hub des vocaux temporaires")
            await hub.set_permissions(self.guild.default_role, speak=False, send_messages=False)
        except discord.HTTPException:
            self.notice = "❌ Permissions manquantes (Gérer les salons)."
            return await self.update(interaction)
        conf = guild_conf(self.guild.id)
        conf["tv_hub_channel"] = hub.id
        write_conf(self.guild.id, conf)
        self.notice = f"✅ Salon hub créé : {hub.mention}"
        await self.update(interaction)
    async def ask_confirm(self, kind, interaction: discord.Interaction):
        self.confirm = kind
        await self.update(interaction)
    async def cancel_confirm(self, interaction: discord.Interaction):
        self.confirm = None
        await self.update(interaction)
    async def do_confirm(self, interaction: discord.Interaction):
        if self.confirm == "config":
            old = guild_conf(self.guild.id)
            write_conf(self.guild.id, {"pending_unbans": old["pending_unbans"],
                                       "tv_channels": old["tv_channels"]})
            guild_background_file(self.guild.id).unlink(missing_ok=True)
            self.notice = "🗑️ Configuration réinitialisée."
        elif self.confirm == "xp":
            reset_xp(self.guild.id)
            self.notice = "🧽 XP de tous les membres remise à zéro."
        elif self.confirm == "voice":
            reset_activity(self.guild.id)
            self.notice = "🧽 Activité de tous les membres remise à zéro."
        self.confirm = None
        await self.update(interaction)
@bot.tree.command(name="config", description="Ouvre le panneau de configuration du bot")
@app_commands.default_permissions(administrator=True)
@app_commands.checks.has_permissions(administrator=True)
@app_commands.guild_only()
async def config_cmd(interaction: discord.Interaction):
    view = ConfigView(interaction.guild, interaction.user.id)
    await interaction.response.send_message(
        embed=panel_embed(interaction.guild, "home"), view=view, ephemeral=True)
    await refresh_presence()


@bot.tree.command(name="fond_bienvenue", description="Change l'image de fond des cartes d'arrivée et de départ")
@app_commands.default_permissions(administrator=True)
@app_commands.checks.has_permissions(administrator=True)
@app_commands.guild_only()
@app_commands.describe(image="Image PNG ou JPG, idéalement 1920x1080 (vide = fond par défaut)")
async def fond_bienvenue(interaction: discord.Interaction, image: discord.Attachment = None):
    await interaction.response.defer(ephemeral=True)
    guild = interaction.guild
    if image is None:
        guild_background_file(guild.id).unlink(missing_ok=True)
        return await interaction.followup.send("🗑️ Fond par défaut rétabli.", ephemeral=True)
    if image.size > BACKGROUND_MAX_BYTES:
        return await interaction.followup.send("❌ Image trop lourde (10 Mo maximum).", ephemeral=True)
    try:
        data = await image.read()
        await asyncio.to_thread(save_guild_background, guild.id, data)
    except Exception as exc:
        log(f"⚠️ Image de fond refusée pour {guild.id} : {type(exc).__name__}: {exc}")
        return await interaction.followup.send("❌ Impossible d'utiliser cette image (PNG ou JPG attendu).",
                                               ephemeral=True)
    subtitle, _, colors = card_texts(guild, interaction.user, "arrivee")
    buf = await render_card(guild, interaction.user, subtitle, colors)
    await interaction.followup.send("✅ Image de fond enregistrée pour ce serveur. Aperçu :",
                                    file=discord.File(buf, filename="apercu.jpg"), ephemeral=True)


def is_protected(member: discord.Member, conf: dict) -> bool:
    if member.id == member.guild.owner_id:
        return True
    p = member.guild_permissions
    if (p.administrator or p.manage_guild or p.manage_messages or p.kick_members
            or p.ban_members or p.moderate_members):
        return True
    staff_id = conf.get("staff_role")
    return bool(staff_id and any(r.id == staff_id for r in member.roles))
async def handle_honeypot(message: discord.Message, conf: dict):
    user, guild = message.author, message.guild
    if is_protected(user, conf):
        return
    key = (guild.id, user.id)
    if key in _honeypot_busy:
        try:
            await message.delete()
        except discord.HTTPException:
            pass
        return
    _honeypot_busy.add(key)
    try:
        contenu = (message.content[:300] or "[vide]").replace("```", "'''")
        if conf["honeypot_enabled"]:
            try:
                await message.delete()
            except discord.HTTPException:
                pass
            me = guild.me
            if not me.guild_permissions.ban_members or user.top_role >= me.top_role:
                result = "⚠️ Softban impossible (permissions/hiérarchie)"
            else:
                state = await softban_user(guild, user, "Honeypot (softban)", silent=True)
                if state == "ban_failed":
                    result = "⚠️ Softban impossible (permissions/hiérarchie)"
                else:
                    if state == "ok":
                        result = "🔨 **Softban effectué**"
                    else:
                        result = ("🔨 Banni, mais ⚠️ **le unban a échoué** : nouvelle tentative automatique "
                                  "toutes les 60 s (sinon à débannir manuellement avec `/unban`).")
                    conf = guild_conf(guild.id)
                    conf["honeypot_count"] += 1
                    write_conf(guild.id, conf)
                    await update_honeypot_counter(guild, conf)
            await send_log(guild, log_embed(
                "🍯 Honeypot déclenché",
                f"{user} (`{user.id}`)\n{result}\nMessage : ```{contenu}```",
                discord.Color.red()))
        else:
            await send_log(guild, log_embed(
                "🍯 Honeypot (mode test)",
                f"{user.mention} (`{user.id}`) a écrit dans le honeypot.\n"
                f"Il **aurait été softban** si le honeypot était activé.\n"
                f"Message : ```{contenu}```"))
    finally:
        _honeypot_busy.discard(key)
async def handle_xp(message: discord.Message, conf: dict):
    if not conf["exp_enabled"]:
        return
    mult = channel_multiplier(conf, message.channel)
    if mult <= 0:
        return
    guild, user = message.guild, message.author
    key = (guild.id, user.id)
    now = time.time()
    if now - xp_cooldowns.get(key, 0) < XP_COOLDOWN:
        return
    xp_cooldowns[key] = now
    if user.premium_since:
        mult *= min(max(float(conf["exp_booster_mult"]), 1.0), 10.0)
    gain = max(1, round(random.randint(15, 25) * mult))
    old = member_row(guild.id, user.id)["xp"]
    new = min(old + gain, MAX_XP)
    set_xp(guild.id, user.id, new)
    old_lvl, new_lvl = level_from_xp(old)[0], level_from_xp(new)[0]
    if new_lvl > old_lvl:
        channel = guild.get_channel(conf["exp_channel"]) if conf["exp_channel"] else None
        if not isinstance(channel, discord.abc.Messageable):
            channel = message.channel
        try:
            await channel.send(f"🎉 {user.mention} passe au **niveau {new_lvl}** !",
                               allowed_mentions=mentions(user))
        except discord.HTTPException:
            pass

LINK_TLD_STRONG = ("com|net|org|info|biz|xyz|club|site|online|shop|store|app|dev|tech|top|vip|live|fun|win|icu|"
                   "tv|gg|gl|link|click|page|website|space|cloud|pro|mobi|eu|fr|be|uk|ru|cn|tk|ml|ga|cf|gq|pw|"
                   "ws|bz|gift|party|lol|wtf|games|chat|community|social|stream|download|xxx|porn|sex|bet|"
                   "casino|moe|cc|ly")
LINK_TLD_WEAK = ("it|is|to|so|in|my|at|as|do|no|de|me|us|ai|co|io|ac|sh|su|cx|nu|st|ca|ch|nl|es|pl|jp|kr|br|"
                 "id|ph|im|re|ar|am|fm")
_T_ALL = LINK_TLD_STRONG + "|" + LINK_TLD_WEAK

LINK_PATTERNS = (
    re.compile(r"(?:h\s*[tx]\s*[tx]\s*p\s*s?|ftps?|wss?)\s*:\s*/\s*/"),
    re.compile(r"(?<![a-z0-9])h[tx]{2}ps?\s*:\s*/"),
    re.compile(r"(?<![a-z0-9])www\s*\.\s*[a-z0-9]"),
    re.compile(r"(?<![a-z0-9])(?:discord|discordapp|dsc)\s*\.\s*(?:gg|com|io|me|li|dev|gift|new)(?![a-z0-9])"),
    re.compile(r"d\s*i\s*s\s*c\s*o\s*r\s*d\s*\.\s*g\s*g"),
    re.compile(r"(?<![a-z0-9])\.?gg\s*/\s*[a-z0-9-]{3,}"),
    re.compile(r"[a-z0-9][a-z0-9-]*\.(?:" + LINK_TLD_STRONG + r")(?![a-z0-9-])"),
    re.compile(r"[a-z0-9-]{2,}\s*\.\s*(?:" + LINK_TLD_STRONG + r")(?![a-z0-9-])\s*/"),
    re.compile(r"[a-z0-9-]+\.(?:" + _T_ALL + r")(?![a-z0-9-])(?::\d{2,5})?\s*/"),
    re.compile(r"[a-z0-9-]{2,}\.[a-z]{2,24}(?::\d{2,5})?/[^\s/]{2,}"),
    re.compile(r"(?<![\d.])\d{1,3}\.\d{1,3}\.\d{1,3}\.\d{1,3}(?!\d)"),
)
_OBF_BRACKET = re.compile(r"\s*[\(\[\{<]\s*(?:dot|point|\.)\s*[\)\]\}>]\s*")
_OBF_DOT = re.compile(r"\s+dot\s+(?=(?:" + _T_ALL + r")(?![a-z0-9-]))")

def link_normalize(text) -> str:
    out = []
    for ch in unicodedata.normalize("NFKC", str(text or "")):
        if ch.isspace():
            out.append(" ")
            continue
        if unicodedata.category(ch) in ("Cc", "Cf", "Mn", "Me"):
            continue
        if ch in "*_~|`":
            continue
        if ch in "。｡":
            ch = "."
        out.append(ch)
    t = "".join(out).lower().replace("\\", "")
    t = _OBF_BRACKET.sub(".", t)
    t = _OBF_DOT.sub(".", t)
    return t

def contains_link(content) -> bool:
    if not content:
        return False
    t = link_normalize(content)
    return any(p.search(t) for p in LINK_PATTERNS)

async def auto_warn(guild: discord.Guild, member: discord.Member, reason: str, log_extra: str = ""):
    total = add_warn(guild.id, member.id, reason, bot.user.id)
    timed_out = False
    me = guild.me
    if (total % WARN_THRESHOLD == 0 and not member.is_timed_out() and member.id != guild.owner_id
            and me.guild_permissions.moderate_members and member.top_role < me.top_role):
        try:
            await member.timeout(WARN_TIMEOUT, reason=f"{total} warns atteints")
            timed_out = True
        except discord.HTTPException:
            pass
    try:
        await member.send(f"⚠️ Tu as reçu un avertissement automatique sur **{esc(guild.name)}** : {reason}")
    except discord.HTTPException:
        pass
    await send_log(guild, log_embed(
        "⚠️ Warn automatique",
        f"**Membre :** {member} (`{member.id}`)\n**Raison :** {reason}\n**Total :** {total}"
        + ("\n🔇 Timeout automatique de 1h." if timed_out else "") + log_extra))
    return total, timed_out

async def handle_antilink(message: discord.Message, conf: dict) -> bool:
    if not conf["antilink_enabled"] or not MESSAGE_CONTENT_ENABLED:
        return False
    channel, user, guild = message.channel, message.author, message.guild
    if is_ticket_channel(channel):
        return False
    if channel_ids_for(channel) & set(conf["antilink_channels"]):
        return False
    if conf["antilink_staff_bypass"] and is_protected(user, conf):
        return False
    if not contains_link(message.content):
        return False
    try:
        await message.delete()
    except discord.HTTPException as exc:
        log(f"⚠️ Suppression d'un message avec lien impossible : {exc}")
        return False
    key = (guild.id, user.id)
    now = time.time()
    if now - _link_warned.get(key, 0) < LINK_WARN_COOLDOWN:
        return True
    _link_warned[key] = now
    extra = "\n**Message :** ```" + (message.content[:300] or "[vide]").replace("```", "'''") + "```"
    if conf["antilink_warn"]:
        total, _ = await auto_warn(guild, user, "Envoi d'un lien interdit", f"\n**Salon :** {channel.mention}" + extra)
        notice = f"🔗 {user.mention}, les liens sont interdits. Ton message a été supprimé et tu as reçu un avertissement ({total})."
    else:
        await send_log(guild, log_embed(
            "🔗 Lien supprimé", f"**Membre :** {user} (`{user.id}`)\n**Salon :** {channel.mention}" + extra))
        notice = f"🔗 {user.mention}, les liens sont interdits ici."
    try:
        await channel.send(notice, delete_after=6, allowed_mentions=mentions(user))
    except discord.HTTPException:
        pass
    return True

async def handle_ping_spam(message: discord.Message, conf: dict) -> bool:
    if not conf["antiping_enabled"]:
        return False
    author, guild = message.author, message.guild
    humans = {u.id for u in message.mentions if not u.bot}
    if MESSAGE_CONTENT_ENABLED:
        ids = [int(i) for i in MENTION_RE.findall(message.content or "")]
    else:
        ids = list(humans)
    ids = [i for i in ids if i in humans and i != author.id]
    if not ids or is_protected(author, conf):
        return False
    key = (guild.id, author.id)
    now = time.time()
    until = _ping_block.get(key, 0)
    if now < until:
        try:
            await message.delete()
        except discord.HTTPException:
            pass
        if now - _ping_notice.get(key, 0) > 20:
            _ping_notice[key] = now
            try:
                await message.channel.send(
                    f"🚫 {author.mention}, tes pings de membres sont bloqués encore {int(until - now) // 60 + 1} min.",
                    delete_after=6, allowed_mentions=mentions(author))
            except discord.HTTPException:
                pass
        return True
    triggered = False
    for target in ids:
        hk = (guild.id, author.id, target)
        hist = [t for t in _ping_hits.get(hk, []) if now - t < PING_SPAM_WINDOW]
        hist.append(now)
        _ping_hits[hk] = hist
        if len(hist) > PING_SPAM_LIMIT:
            triggered = True
    if not triggered:
        return False
    _ping_block[key] = now + PING_BLOCK_SECONDS
    for hk in [k for k in _ping_hits if k[0] == guild.id and k[1] == author.id]:
        _ping_hits.pop(hk, None)
    try:
        await message.delete()
    except discord.HTTPException:
        pass
    total, _ = await auto_warn(guild, author, "Spam de pings de membres",
                               f"\n**Salon :** {message.channel.mention}\nPings bloqués 15 min.")
    try:
        await message.channel.send(
            f"🚫 {author.mention}, arrête de ping en boucle : avertissement ({total}) et pings de membres "
            f"bloqués pendant 15 minutes.", delete_after=8, allowed_mentions=mentions(author))
    except discord.HTTPException:
        pass
    return True

def looks_like_command(content: str) -> bool:
    return bool(content) and bool(TEXT_COMMAND_RE.match(content.lstrip()))
@bot.event
async def on_message(message: discord.Message):
    if message.author.bot or not message.guild:
        return
    if not isinstance(message.author, discord.Member):
        return
    await note_activity()
    conf = guild_conf(message.guild.id)
    if message.channel.id == conf["honeypot_channel"]:
        await handle_honeypot(message, conf)
        return
    if await handle_antilink(message, conf):
        return
    if await handle_ping_spam(message, conf):
        return
    if (looks_like_command(message.content)
            and not commands_allowed_here(conf, message.channel)
            and not (conf["cmd_staff_bypass"] and is_protected(message.author, conf))):
        try:
            await message.delete()
        except discord.HTTPException:
            pass
        return
    if is_direct_mention(message) and (commands_allowed_here(conf, message.channel)
                                      or str(message.channel.id) in conf["tv_channels"]):
        await send_bot_info(message)
    record_activity(message.guild.id, message.author.id, messages=1)
    await handle_xp(message, conf)
    await apply_ranks(message.author, fallback=message.channel)
@bot.event
async def on_message_edit(before: discord.Message, after: discord.Message):
    if after.author.bot or not after.guild or not isinstance(after.author, discord.Member):
        return
    if before.content == after.content:
        return
    conf = guild_conf(after.guild.id)
    if after.channel.id == conf["honeypot_channel"]:
        return
    await handle_antilink(after, conf)

@bot.tree.command(name="kick", description="Expulse un membre")
@app_commands.default_permissions(kick_members=True)
@app_commands.checks.has_permissions(kick_members=True)
@app_commands.guild_only()
async def kick(interaction: discord.Interaction, membre: discord.Member,
               raison: app_commands.Range[str, 1, 300] = "Aucune raison"):
    if err := check_hierarchy(interaction, membre):
        return await interaction.response.send_message(f"❌ {err}", ephemeral=True)
    await interaction.response.defer()
    await membre.kick(reason=f"{raison} | par {interaction.user}"[:500])
    await interaction.followup.send(f"👢 {membre} expulsé. Raison : {raison}")
    await send_log(interaction.guild, log_embed(
        "👢 Kick", f"**Membre :** {membre} (`{membre.id}`)\n**Modo :** {interaction.user.mention}\n**Raison :** {raison}"))
@bot.tree.command(name="ban", description="Bannit un membre (ou softban : ban + unban immédiat)")
@app_commands.default_permissions(ban_members=True)
@app_commands.checks.has_permissions(ban_members=True)
@app_commands.guild_only()
@app_commands.describe(supprimer_jours="Jours de messages à supprimer (0-7)",
                       softban="Ban puis unban immédiat (supprime les messages récents, 7 jours)")
async def ban(interaction: discord.Interaction, membre: discord.Member,
              raison: app_commands.Range[str, 1, 300] = "Aucune raison",
              supprimer_jours: app_commands.Range[int, 0, 7] = 0, softban: bool = False):
    if err := check_hierarchy(interaction, membre):
        return await interaction.response.send_message(f"❌ {err}", ephemeral=True)
    await interaction.response.defer()
    if softban:
        state = await softban_user(interaction.guild, membre, f"Softban : {raison} | par {interaction.user}")
        if state == "ban_failed":
            return await interaction.followup.send(
                "❌ Impossible de bannir ce membre (permissions / hiérarchie).", ephemeral=True)
        if state == "unban_failed":
            await interaction.followup.send(
                f"⚠️ {membre} a été banni (messages supprimés) mais le **unban a échoué** : nouvelle tentative "
                f"automatique toutes les 60 s, sinon débannis-le avec `/unban {membre.id}`.")
            return await send_log(interaction.guild, log_embed(
                "⚠️ Softban incomplet", f"**Membre :** {membre} (`{membre.id}`)\n"
                                        f"Le unban a échoué, il reste banni (reprise automatique en cours).\n"
                                        f"**Modo :** {interaction.user.mention}"))
        titre, msg, couleur = "🧹 Softban", f"🧹 {membre} softban (messages supprimés). Raison : {raison}", discord.Color.orange()
    else:
        await membre.ban(reason=f"{raison} | par {interaction.user}"[:500],
                         delete_message_seconds=supprimer_jours * 86400)
        titre, msg, couleur = "🔨 Ban", f"🔨 {membre} banni. Raison : {raison}", discord.Color.red()
    await interaction.followup.send(msg)
    await send_log(interaction.guild, log_embed(
        titre, f"**Membre :** {membre} (`{membre.id}`)\n**Modo :** {interaction.user.mention}\n**Raison :** {raison}",
        couleur))
@bot.tree.command(name="unban", description="Débannit un utilisateur via son ID")
@app_commands.default_permissions(ban_members=True)
@app_commands.checks.has_permissions(ban_members=True)
@app_commands.guild_only()
async def unban(interaction: discord.Interaction, user_id: str):
    await interaction.response.defer()
    try:
        uid = int(user_id.strip())
        user = await bot.fetch_user(uid)
        await interaction.guild.unban(user)
    except (ValueError, discord.NotFound):
        return await interaction.followup.send("❌ Utilisateur introuvable ou non banni.")
    remove_pending_unban(interaction.guild_id, user.id)
    await interaction.followup.send(f"✅ {user} débanni.")
    await send_log(interaction.guild, log_embed(
        "✅ Unban", f"**Utilisateur :** {user} (`{user.id}`)\n**Modo :** {interaction.user.mention}", discord.Color.green()))
@bot.tree.command(name="timeout", description="Met un membre en sourdine (0 minute = retirer la sourdine)")
@app_commands.default_permissions(moderate_members=True)
@app_commands.checks.has_permissions(moderate_members=True)
@app_commands.guild_only()
@app_commands.describe(minutes="Durée en minutes (max 40320 = 28 jours, 0 = retirer)")
async def timeout(interaction: discord.Interaction, membre: discord.Member,
                  minutes: app_commands.Range[int, 0, 40320],
                  raison: app_commands.Range[str, 1, 300] = "Aucune raison"):
    if err := check_hierarchy(interaction, membre):
        return await interaction.response.send_message(f"❌ {err}", ephemeral=True)
    await interaction.response.defer()
    if minutes == 0:
        await membre.timeout(None, reason=f"Fin de sourdine | par {interaction.user}"[:500])
        await interaction.followup.send(f"🔊 Sourdine retirée pour {membre.mention}.",
                                        allowed_mentions=mentions(membre))
        return await send_log(interaction.guild, log_embed(
            "🔊 Untimeout", f"**Membre :** {membre} (`{membre.id}`)\n**Modo :** {interaction.user.mention}",
            discord.Color.green()))
    await membre.timeout(datetime.timedelta(minutes=minutes), reason=f"{raison} | par {interaction.user}"[:500])
    await interaction.followup.send(f"🔇 {membre.mention} en sourdine pour {minutes} min. Raison : {raison}",
                                    allowed_mentions=mentions(membre))
    await send_log(interaction.guild, log_embed(
        "🔇 Timeout", f"**Membre :** {membre} (`{membre.id}`)\n**Durée :** {minutes} min\n"
                      f"**Modo :** {interaction.user.mention}\n**Raison :** {raison}"))
@bot.tree.command(name="warn", description="Avertit un membre (3 warns = timeout 1h)")
@app_commands.default_permissions(moderate_members=True)
@app_commands.checks.has_permissions(moderate_members=True)
@app_commands.guild_only()
async def warn(interaction: discord.Interaction, membre: discord.Member,
               raison: app_commands.Range[str, 1, 300]):
    if err := check_hierarchy(interaction, membre):
        return await interaction.response.send_message(f"❌ {err}", ephemeral=True)
    await interaction.response.defer()
    total = add_warn(interaction.guild_id, membre.id, raison, interaction.user.id)
    msg = f"⚠️ {membre.mention} averti ({total} warn(s)). Raison : {raison}"
    if total % WARN_THRESHOLD == 0 and not membre.is_timed_out():
        try:
            await membre.timeout(WARN_TIMEOUT, reason=f"{total} warns atteints")
            msg += f"\n🔇 {total} warns : timeout automatique de 1h."
        except discord.HTTPException:
            pass
    await interaction.followup.send(msg, allowed_mentions=mentions(membre))
    try:
        await membre.send(f"⚠️ Tu as reçu un avertissement sur **{esc(interaction.guild.name)}** : {raison}")
    except discord.HTTPException:
        pass
    await send_log(interaction.guild, log_embed(
        "⚠️ Warn", f"**Membre :** {membre} (`{membre.id}`)\n**Modo :** {interaction.user.mention}\n"
                   f"**Raison :** {raison}\n**Total :** {total}"))
class WarnsView(SafeView):
    def __init__(self, membre: discord.Member):
        super().__init__(timeout=180)
        self.membre = membre
    @discord.ui.button(label="Effacer les warns", style=discord.ButtonStyle.danger, emoji="🧽")
    async def clear(self, interaction: discord.Interaction, button: discord.ui.Button):
        if not interaction.user.guild_permissions.moderate_members:
            return await interaction.response.send_message("❌ Permission manquante.", ephemeral=True)
        clear_warns(interaction.guild_id, self.membre.id)
        button.disabled = True
        await interaction.response.edit_message(content=f"🧽 Warns de {self.membre.mention} effacés.", view=self)
@bot.tree.command(name="userinfo", description="Infos et warns d'un membre (avec bouton pour effacer les warns)")
@app_commands.default_permissions(moderate_members=True)
@app_commands.checks.has_permissions(moderate_members=True)
@app_commands.guild_only()
async def userinfo(interaction: discord.Interaction, membre: discord.Member):
    warns = last_warns(interaction.guild_id, membre.id)
    total_warns = count_warns(interaction.guild_id, membre.id)
    e = discord.Embed(title=str(membre), color=membre.color)
    e.set_thumbnail(url=membre.display_avatar.url)
    e.add_field(name="ID", value=membre.id)
    e.add_field(name="Compte créé", value=discord.utils.format_dt(membre.created_at, "R"))
    e.add_field(name="A rejoint", value=discord.utils.format_dt(membre.joined_at, "R") if membre.joined_at else "?")
    if warns:
        texte = "\n".join(f"**{i}.** {reason} — <@{mod}> ({date})"
                          for i, (reason, mod, date) in enumerate(warns, total_warns - len(warns) + 1))
        e.add_field(name=f"⚠️ Warns ({total_warns})", value=texte[:1024], inline=False)
    else:
        e.add_field(name="⚠️ Warns", value="Aucun", inline=False)
    await interaction.response.send_message(embed=e, view=WarnsView(membre) if warns else discord.utils.MISSING,
                                            ephemeral=True)
@bot.tree.command(name="clear", description="Supprime des messages")
@app_commands.default_permissions(manage_messages=True)
@app_commands.checks.has_permissions(manage_messages=True)
@app_commands.guild_only()
async def clear(interaction: discord.Interaction, nombre: app_commands.Range[int, 1, 100],
                membre: discord.Member = None):
    if not hasattr(interaction.channel, "purge"):
        return await interaction.response.send_message("❌ Impossible de supprimer des messages ici.",
                                                       ephemeral=True)
    await interaction.response.defer(ephemeral=True)
    check = (lambda m: m.author.id == membre.id) if membre else None
    supprimes = await interaction.channel.purge(limit=nombre, check=check)
    await interaction.followup.send(f"🧹 {len(supprimes)} message(s) supprimé(s).")
    await send_log(interaction.guild, log_embed(
        "🧹 Clear", f"{len(supprimes)} message(s) dans {interaction.channel.mention} par {interaction.user.mention}"))
@bot.tree.command(name="slowmode", description="Définit le mode lent du salon (0 = off)")
@app_commands.default_permissions(manage_channels=True)
@app_commands.checks.has_permissions(manage_channels=True)
@app_commands.guild_only()
async def slowmode(interaction: discord.Interaction, secondes: app_commands.Range[int, 0, 21600]):
    if not isinstance(interaction.channel, (discord.TextChannel, discord.Thread, discord.VoiceChannel)):
        return await interaction.response.send_message("❌ Impossible de régler le mode lent ici.", ephemeral=True)
    await interaction.response.defer()
    await interaction.channel.edit(slowmode_delay=secondes)
    await interaction.followup.send(
        f"🐌 Mode lent : {secondes}s" if secondes else "🐇 Mode lent désactivé.")
@bot.tree.command(name="lock", description="Verrouille / déverrouille le salon pour le rôle membre")
@app_commands.default_permissions(manage_channels=True)
@app_commands.checks.has_permissions(manage_channels=True)
@app_commands.guild_only()
async def lock(interaction: discord.Interaction):
    membre = interaction.guild.get_role(rid_membre(interaction.guild))
    if membre is None:
        return await interaction.response.send_message("❌ Rôle membre introuvable.", ephemeral=True)
    if not isinstance(interaction.channel, discord.TextChannel):
        return await interaction.response.send_message("❌ Cette commande fonctionne dans un salon textuel.",
                                                       ephemeral=True)
    await interaction.response.defer()
    locked = interaction.channel.overwrites_for(membre).send_messages is False
    await interaction.channel.set_permissions(membre, send_messages=None if locked else False)
    if locked:
        await interaction.followup.send("🔓 Salon déverrouillé.")
        await send_log(interaction.guild, log_embed(
            "🔓 Unlock", f"{interaction.channel.mention} par {interaction.user.mention}", discord.Color.green()))
    else:
        await interaction.followup.send("🔒 Salon verrouillé.")
        await send_log(interaction.guild, log_embed(
            "🔒 Lock", f"{interaction.channel.mention} par {interaction.user.mention}"))

class TicketView(SafeView):
    def __init__(self):
        super().__init__(timeout=None)
    @discord.ui.button(label="Ouvrir un ticket", style=discord.ButtonStyle.primary,
                       emoji="📩", custom_id="ticket:open")
    async def open_ticket(self, interaction: discord.Interaction, button: discord.ui.Button):
        await interaction.response.defer(ephemeral=True)
        guild, user = interaction.guild, interaction.user
        key = (guild.id, user.id)
        if key in _ticket_creating:
            return await interaction.followup.send("⏳ Ton ticket est en cours de création…", ephemeral=True)
        _ticket_creating.add(key)
        try:
            await self._create(interaction, guild, user)
        finally:
            _ticket_creating.discard(key)
    async def _create(self, interaction: discord.Interaction, guild: discord.Guild, user: discord.Member):
        conf = guild_conf(guild.id)
        for ch in guild.text_channels:
            if ch.topic == f"ticket:{user.id}":
                return await interaction.followup.send(
                    f"❌ Tu as déjà un ticket ouvert : {ch.mention}", ephemeral=True)
        perms = bot_perms(guild, view_channel=True, send_messages=True, read_message_history=True,
                          attach_files=True)
        overwrites = {
            guild.default_role: discord.PermissionOverwrite(view_channel=False),
            user: discord.PermissionOverwrite(**perms),
            guild.me: discord.PermissionOverwrite(**bot_perms(guild, manage_channels=True, **perms)),
        }
        staff = guild.get_role(conf["staff_role"]) if conf["staff_role"] else None
        if staff:
            overwrites[staff] = discord.PermissionOverwrite(**bot_perms(guild, manage_messages=True, **perms))
        category = guild.get_channel(conf["ticket_category"]) if conf["ticket_category"] else None
        if not isinstance(category, discord.CategoryChannel):
            category = None
        base = re.sub(r"[^a-z0-9_-]", "", user.name.lower().replace(" ", "-")) or str(user.id)
        try:
            channel = await guild.create_text_channel(
                name=f"ticket-{base}"[:90], category=category, overwrites=overwrites,
                topic=f"ticket:{user.id}", reason=f"Ticket de {user}")
        except discord.HTTPException:
            return await interaction.followup.send(
                "❌ Impossible de créer le ticket (le bot a-t-il les permissions **Gérer les salons** "
                "et **Gérer les rôles** ? La catégorie est-elle pleine ?).",
                ephemeral=True)
        embed = discord.Embed(
            title="🎫 Ticket ouvert",
            description=f"Bonjour {user.mention}, explique ton problème, le staff va te répondre.\n"
                        f"Pour fermer le ticket, clique sur le bouton ci-dessous ou utilise `/fermer`.",
            color=discord.Color.green())
        allowed = discord.AllowedMentions(everyone=False, users=[user],
                                          roles=[staff] if staff else False, replied_user=False)
        try:
            await channel.send(content=f"{user.mention} {staff.mention if staff else ''}".strip(),
                               embed=embed, view=TicketCloseView(), allowed_mentions=allowed)
        except discord.HTTPException as exc:
            log(f"⚠️ Message d'accueil du ticket impossible : {exc}")
        await interaction.followup.send(f"✅ Ticket créé : {channel.mention}", ephemeral=True)
        await send_log(guild, log_embed(
            "🎫 Ticket ouvert", f"{user.mention} → {channel.mention}", discord.Color.green()))
async def build_transcript(channel) -> str:
    lines = []
    if not MESSAGE_CONTENT_ENABLED:
        lines.append("(Le contenu des messages n'est pas disponible : l'option MESSAGE_CONTENT_INTENT "
                     "n'est pas activée pour ce bot.)")
    async for m in channel.history(limit=1000, oldest_first=True):
        txt = m.clean_content or ""
        if m.attachments:
            txt += " " + " ".join(a.url for a in m.attachments)
        if m.embeds and not txt.strip():
            txt = "[embed]"
        lines.append(f"[{m.created_at:%d/%m/%Y %H:%M}] {m.author} : {txt}")
    return "\n".join(lines)
async def close_ticket_flow(interaction: discord.Interaction):
    channel, user, guild = interaction.channel, interaction.user, interaction.guild
    topic = getattr(channel, "topic", None) or ""
    if not topic.startswith("ticket:"):
        return await interaction.response.send_message("❌ Ce salon n'est pas un ticket.", ephemeral=True)
    try:
        owner_id = int(topic.split(":")[1])
    except (ValueError, IndexError):
        owner_id = 0
    conf = guild_conf(guild.id)
    staff = guild.get_role(conf["staff_role"]) if conf["staff_role"] else None
    allowed = (user.id == owner_id or (staff and staff in user.roles)
               or user.guild_permissions.manage_channels)
    if not allowed:
        return await interaction.response.send_message(
            "❌ Seul le créateur du ticket ou le staff peut le fermer.", ephemeral=True)
    if channel.id in _closing_tickets:
        return await interaction.response.send_message("⏳ Ce ticket est déjà en cours de fermeture.", ephemeral=True)
    _closing_tickets.add(channel.id)
    try:
        await interaction.response.send_message("🔒 Fermeture du ticket, sauvegarde de la transcription...")
        started = time.time()
        try:
            text = await build_transcript(channel)
        except discord.HTTPException as exc:
            log(f"⚠️ Transcription impossible pour #{channel.name} : {exc}")
            try:
                await interaction.edit_original_response(
                    content="❌ Transcription impossible (permission « Voir les anciens messages » ?). "
                            "Le ticket est conservé : réessaie après avoir corrigé les permissions.")
            except discord.HTTPException:
                pass
            return
        embed = log_embed(
            "🔒 Ticket fermé",
            f"**Salon :** #{channel.name}\n**Créateur :** <@{owner_id}>\n**Fermé par :** {user.mention}",
            discord.Color.red())
        data = text.encode("utf-8")
        limit = min(getattr(guild, "filesize_limit", 8 * 1024 * 1024), 8 * 1024 * 1024) - 100_000
        if len(data) > limit:
            data = data[-limit:].decode("utf-8", "ignore").encode("utf-8")
        def make_file():
            return discord.File(io.BytesIO(data), filename=f"transcript-{channel.name}.txt")
        delivered = await send_log(guild, embed, file=make_file())
        if not delivered:
            try:
                await user.send(f"📄 Transcription du ticket **#{channel.name}** "
                                f"(aucun salon de logs valide n'est configuré) :", file=make_file())
                delivered = True
            except discord.HTTPException:
                log(f"⚠️ Transcription de #{channel.name} non livrée (ni logs, ni MP possible).")
        if not delivered and conf["logs"]:
            try:
                await interaction.edit_original_response(
                    content="❌ Impossible d'envoyer la transcription dans le salon de logs ni en MP. "
                            "Le ticket est conservé : vérifie les permissions du bot sur le salon de logs.")
            except discord.HTTPException:
                pass
            return
        try:
            await interaction.edit_original_response(
                content="🔒 Ticket fermé, suppression du salon dans 5 secondes...")
        except discord.HTTPException:
            pass
        await asyncio.sleep(max(0.0, 5 - (time.time() - started)))
        try:
            await channel.delete(reason=f"Ticket fermé par {user}")
        except discord.HTTPException as exc:
            log(f"⚠️ Suppression de #{channel.name} impossible : {exc}")
            try:
                await interaction.followup.send(
                    "⚠️ Je n'ai pas pu supprimer le salon (permission « Gérer les salons »). "
                    "La transcription a bien été sauvegardée.")
            except discord.HTTPException:
                pass
    finally:
        _closing_tickets.discard(channel.id)
class TicketCloseView(SafeView):
    def __init__(self):
        super().__init__(timeout=None)
    @discord.ui.button(label="Fermer le ticket", style=discord.ButtonStyle.danger,
                       emoji="🔒", custom_id="ticket:close")
    async def close_ticket(self, interaction: discord.Interaction, button: discord.ui.Button):
        await close_ticket_flow(interaction)
@bot.tree.command(name="fermer", description="Ferme le ticket actuel (fonctionne uniquement dans un ticket)")
@app_commands.guild_only()
async def fermer(interaction: discord.Interaction):
    await close_ticket_flow(interaction)

def fmt_number(value: int) -> str:
    return f"{int(value):,}".replace(",", " ")
def fmt_duration(seconds: int) -> str:
    seconds = max(0, int(seconds))
    hours, rest = divmod(seconds, 3600)
    minutes = rest // 60
    if hours >= 100:
        return f"{fmt_number(hours)} h"
    if hours:
        return f"{hours} h {minutes:02d}"
    return f"{minutes} min"
def fmt_value(kind: str, value: int) -> str:
    if kind == "vocal":
        return fmt_duration(value)
    if kind == "messages":
        return f"{fmt_number(value)} msg"
    if kind == "serie":
        return f"{value} jour" + ("s" if value > 1 else "")
    return f"{fmt_number(value)} XP"

LB_SIZE = (1280, 1000)
LB_MEDALS = [(255, 215, 0), (203, 213, 225), (205, 127, 50)]
LB_THEMES = {
    "xp": {"titre": "CLASSEMENT XP", "accent": (250, 204, 21), "haut": (44, 34, 12), "bas": (12, 10, 8)},
    "vocal": {"titre": "TEMPS EN VOCAL", "accent": (88, 201, 242), "haut": (12, 36, 54), "bas": (8, 10, 18)},
    "messages": {"titre": "MESSAGES ENVOYÉS", "accent": (167, 139, 250), "haut": (34, 20, 58), "bas": (10, 8, 18)},
    "serie": {"titre": "SÉRIES D'ACTIVITÉ", "accent": (251, 146, 60), "haut": (54, 24, 10), "bas": (16, 9, 8)},
}
LB_PERIODS = {"all": "Depuis le début", "30": "30 derniers jours", "7": "7 derniers jours", "1": "Aujourd'hui"}

def round_avatar(avatar_bytes, size: int) -> Image.Image:
    try:
        av = Image.open(io.BytesIO(avatar_bytes)).convert("RGBA")
    except Exception:
        av = Image.new("RGBA", (128, 128), (88, 101, 242, 255))
    av = av.resize((size, size), Image.Resampling.LANCZOS)
    scale = 3
    mask = Image.new("L", (size * scale, size * scale), 0)
    ImageDraw.Draw(mask).ellipse((0, 0, size * scale - 1, size * scale - 1), fill=255)
    mask = mask.resize((size, size), Image.Resampling.LANCZOS)
    out = Image.new("RGBA", (size, size), (0, 0, 0, 0))
    out.paste(av, (0, 0), mask)
    return out

def make_leaderboard(kind: str, subtitle: str, rows: list) -> io.BytesIO:
    theme = LB_THEMES[kind]
    w, h = LB_SIZE
    accent = theme["accent"]
    base = Image.new("RGB", LB_SIZE)
    base_draw = ImageDraw.Draw(base)
    top, bottom = theme["haut"], theme["bas"]
    for y in range(h):
        t = y / (h - 1)
        base_draw.line((0, y, w, y), fill=tuple(int(top[i] * (1 - t) + bottom[i] * t) for i in range(3)))
    glow = Image.new("RGBA", LB_SIZE, (0, 0, 0, 0))
    ImageDraw.Draw(glow).ellipse((w // 2 - 460, -300, w // 2 + 460, 240), fill=accent + (70,))
    glow = glow.filter(ImageFilter.GaussianBlur(100))
    img = Image.alpha_composite(base.convert("RGBA"), glow).convert("RGB")
    d = ImageDraw.Draw(img, "RGBA")
    title = theme["titre"]
    d.text((w // 2, 36), title, font=fit_font(d, title, 64, w - 200), fill=(255, 255, 255, 255),
           anchor="mt", stroke_width=2, stroke_fill=(0, 0, 0, 140))
    sub = clean_text(subtitle, "Serveur")[:70]
    d.text((w // 2, 112), sub, font=fit_font(d, sub, 30, w - 200), fill=accent + (255,), anchor="mt")
    d.rounded_rectangle((w // 2 - 150, 160, w // 2 + 150, 164), radius=2, fill=accent + (220,))
    if not rows:
        d.text((w // 2, h // 2), "Personne dans le classement pour l'instant", font=get_font(40),
               fill=(230, 230, 240, 255), anchor="mm")
    else:
        best = max(1, rows[0]["value"])
        layout = {0: (w // 2, 420, 180), 1: (w // 2 - 340, 462, 150), 2: (w // 2 + 340, 492, 150)}
        floor = 632
        for pos in (1, 0, 2):
            if pos >= len(rows):
                continue
            r = rows[pos]
            cx, block_top, size = layout[pos]
            col = LB_MEDALS[pos]
            d.rounded_rectangle((cx - 140, block_top, cx + 140, floor), radius=24,
                                fill=(255, 255, 255, 24), outline=col + (210,), width=3)
            cy = block_top - size // 2 - 18
            d.ellipse((cx - size // 2 - 8, cy - size // 2 - 8, cx + size // 2 + 8, cy + size // 2 + 8),
                      fill=col + (255,))
            av = round_avatar(r["avatar"], size)
            img.paste(av, (cx - size // 2, cy - size // 2), av)
            bx, by = cx + size // 2 - 10, cy + size // 2 - 10
            d.ellipse((bx - 26, by - 26, bx + 26, by + 26), fill=col + (255,), outline=(20, 20, 28, 255), width=4)
            d.text((bx, by), str(pos + 1), font=get_font(30), fill=(20, 20, 28, 255), anchor="mm")
            name = clean_text(r["name"], "Membre")[:22]
            d.text((cx, block_top + 20), name, font=fit_font(d, name, 34, 250),
                   fill=(255, 255, 255, 255), anchor="mt")
            val = fmt_value(kind, r["value"])
            d.text((cx, block_top + 66), val, font=fit_font(d, val, 32, 250), fill=col + (255,), anchor="mt")
            if r["extra"]:
                d.text((cx, block_top + 110), r["extra"], font=fit_font(d, r["extra"], 22, 250),
                       fill=(205, 205, 220, 255), anchor="mt")
        y = 668
        for i, r in enumerate(rows[3:10], start=4):
            d.rounded_rectangle((90, y, w - 90, y + 38), radius=16, fill=(255, 255, 255, 18))
            d.text((128, y + 19), f"#{i}", font=get_font(24), fill=accent + (255,), anchor="lm")
            small = round_avatar(r["avatar"], 30)
            img.paste(small, (186, y + 4), small)
            name = clean_text(r["name"], "Membre")[:26]
            d.text((230, y + 19), name, font=fit_font(d, name, 24, 360), fill=(255, 255, 255, 255), anchor="lm")
            x0, x1 = 620, 960
            d.rounded_rectangle((x0, y + 12, x1, y + 26), radius=7, fill=(255, 255, 255, 30))
            fx = x0 + max(14, int((x1 - x0) * r["value"] / best))
            d.rounded_rectangle((x0, y + 12, fx, y + 26), radius=7, fill=accent + (235,))
            d.text((w - 124, y + 19), fmt_value(kind, r["value"]), font=get_font(24),
                   fill=(235, 235, 245, 255), anchor="rm")
            y += 44
    d.rounded_rectangle((16, 16, w - 16, h - 16), radius=30, outline=(255, 255, 255, 70), width=3)
    buf = io.BytesIO()
    img.save(buf, format="PNG", compress_level=4)
    buf.seek(0)
    return buf

def leaderboard_values(guild: discord.Guild, kind: str, period: str, viewer_id: int):
    field = {"vocal": "voice", "messages": "messages"}.get(kind)
    if kind == "xp":
        cursor = db.execute("SELECT user_id, xp FROM members WHERE guild_id=? AND xp>0 ORDER BY xp DESC", (guild.id,))
    elif kind == "serie":
        cursor = db.execute("SELECT user_id, streak FROM members WHERE guild_id=? AND streak>0 AND last>=? "
                            "ORDER BY streak DESC", (guild.id, shift_day(today_key(), -1)))
    elif period == "all":
        cursor = db.execute(f"SELECT user_id, {field} FROM members WHERE guild_id=? AND {field}>0 "
                            f"ORDER BY {field} DESC", (guild.id,))
    else:
        since = shift_day(today_key(), 1 - int(period))
        cursor = db.execute(f"SELECT user_id, SUM({field}) AS total FROM daily WHERE guild_id=? AND day>=? "
                            "GROUP BY user_id HAVING total>0 ORDER BY total DESC", (guild.id, since))
    top, mine, position = [], None, 0
    for user_id, value in cursor:
        member = guild.get_member(user_id)
        if member is None or member.bot:
            continue
        position += 1
        if len(top) < 10:
            top.append((member, value))
        if user_id == viewer_id:
            mine = (position, value)
        if len(top) >= 10 and mine:
            break
    cursor.close()
    return top, mine

@bot.tree.command(name="rank", description="Affiche ton niveau, ton XP et ton activité")
@app_commands.guild_only()
async def rank(interaction: discord.Interaction, membre: discord.Member = None):
    membre = membre or interaction.user
    await interaction.response.defer()
    sync_voice(interaction.guild)
    rec = member_row(interaction.guild_id, membre.id)
    total = rec["xp"]
    lvl, cur, need = level_from_xp(total)
    position = 1 + db.execute("SELECT COUNT(*) FROM members WHERE guild_id=? AND xp>?",
                              (interaction.guild_id, total)).fetchone()[0]
    filled = max(0, min(10, int(10 * cur / need)))
    e = discord.Embed(title=f"✨ {membre.display_name}", color=membre.color)
    e.set_thumbnail(url=membre.display_avatar.url)
    e.add_field(name="Niveau", value=lvl)
    e.add_field(name="Classement", value=f"#{position}")
    e.add_field(name="XP totale", value=total)
    e.add_field(name="🔊 Vocal", value=fmt_duration(rec["voice"]))
    e.add_field(name="💬 Messages", value=fmt_number(rec["messages"]))
    e.add_field(name="🔥 Série", value=fmt_value("serie", current_streak(rec)))
    e.add_field(name=f"Progression ({cur}/{need})", value="▰" * filled + "▱" * (10 - filled), inline=False)
    await interaction.followup.send(embed=e)

@bot.tree.command(name="leaderboard", description="Classement du serveur en image")
@app_commands.guild_only()
@app_commands.describe(categorie="Ce que tu veux classer",
                       periode="Période (vocal et messages uniquement)")
@app_commands.choices(
    categorie=[
        app_commands.Choice(name="✨ XP et niveaux", value="xp"),
        app_commands.Choice(name="🔊 Temps passé en vocal", value="vocal"),
        app_commands.Choice(name="💬 Messages envoyés", value="messages"),
        app_commands.Choice(name="🔥 Série de jours d'activité", value="serie"),
    ],
    periode=[
        app_commands.Choice(name="Depuis le début", value="all"),
        app_commands.Choice(name="30 derniers jours", value="30"),
        app_commands.Choice(name="7 derniers jours", value="7"),
        app_commands.Choice(name="Aujourd'hui", value="1"),
    ])
async def leaderboard(interaction: discord.Interaction, categorie: app_commands.Choice[str] = None,
                      periode: app_commands.Choice[str] = None):
    kind = categorie.value if categorie else "xp"
    period = periode.value if periode else "all"
    if kind in ("xp", "serie"):
        period = "all"
    await interaction.response.defer()
    guild = interaction.guild
    if kind == "vocal":
        sync_voice(guild)
    top, mine = leaderboard_values(guild, kind, period, interaction.user.id)
    avatars = await asyncio.gather(*(read_avatar(m) for m, _ in top))
    rows = []
    for (member, value), avatar in zip(top, avatars):
        extra = None
        if kind == "xp":
            extra = f"Niveau {level_from_xp(value)[0]}"
        elif kind == "serie":
            extra = f"Record : {member_row(guild.id, member.id)['best']} j"
        rows.append({"name": safe_pseudo(member), "value": value, "avatar": avatar, "extra": extra})
    label = LB_PERIODS[period] if kind in ("vocal", "messages") else ("Total" if kind == "xp" else "Série en cours")
    subtitle = f"{guild.name} - {label}"
    if _card_sem is not None:
        async with _card_sem:
            buf = await asyncio.to_thread(make_leaderboard, kind, subtitle, rows)
    else:
        buf = await asyncio.to_thread(make_leaderboard, kind, subtitle, rows)
    texte = f"Ta place : **#{mine[0]}** ({fmt_value(kind, mine[1])})" if mine else None
    await interaction.followup.send(content=texte, file=discord.File(buf, filename=f"leaderboard-{kind}.png"))

@bot.tree.command(name="reseaux_sociaux", description="Affiche les réseaux sociaux du serveur")
@app_commands.guild_only()
async def reseaux_sociaux(interaction: discord.Interaction):
    guild = interaction.guild
    entries = social_entries(guild_conf(guild.id))
    embed = discord.Embed(color=discord.Color.blurple(), timestamp=discord.utils.utcnow())
    embed.set_thumbnail(url=interaction.user.display_avatar.url)
    embed.set_footer(text=guild.name)
    if not entries:
        embed.title = "🌐 Réseaux sociaux"
        embed.description = ("✨ Aucun réseau social n'a encore été configuré.\n\n"
                             "Un administrateur peut les ajouter avec `/config` → **Réseaux sociaux**.")
        return await interaction.response.send_message(embed=embed)
    embed.title = "🌐 Retrouve-nous sur les réseaux"
    embed.description = (f"✨ Voici les réseaux sociaux de **{esc(guild.name)}**.\n"
                         "Clique sur un lien pour nous rejoindre !\n"
                         "━━━━━━━━━━━━━━━━━━")
    view = discord.ui.View(timeout=None)
    for key in SOCIALS:
        entry = entries.get(key)
        if not entry:
            continue
        nom, emoji = SOCIALS[key][0], SOCIALS[key][1]
        safe_url = entry["url"].replace("(", "%28").replace(")", "%29")
        value = f"🔗 [Ouvrir le profil]({safe_url})"
        if entry["description"]:
            value += "\n> " + entry["description"].replace("\n", "\n> ")
        embed.add_field(name=f"{emoji} {nom}", value=value[:1024], inline=False)
        view.add_item(discord.ui.Button(label=nom, emoji=emoji, style=discord.ButtonStyle.link,
                                        url=entry["url"][:512]))
    await interaction.response.send_message(embed=embed, view=view)

@bot.tree.command(name="rangs", description="Affiche les rangs à débloquer sur ce serveur")
@app_commands.guild_only()
async def rangs(interaction: discord.Interaction):
    conf = guild_conf(interaction.guild_id)
    text = rank_lines(conf) if conf["rank_enabled"] else "Les rangs automatiques sont désactivés."
    await interaction.response.send_message(
        embed=discord.Embed(title="🏅 Rangs", description=text[:4000], color=discord.Color.gold()))

@bot.tree.command(name="xp", description="Ajoute, retire ou définit l'XP d'un membre")
@app_commands.default_permissions(administrator=True)
@app_commands.checks.has_permissions(administrator=True)
@app_commands.guild_only()
@app_commands.choices(action=[
    app_commands.Choice(name="Ajouter", value="add"),
    app_commands.Choice(name="Retirer", value="remove"),
    app_commands.Choice(name="Définir", value="set"),
])
async def xp_cmd(interaction: discord.Interaction, action: app_commands.Choice[str], membre: discord.Member,
                 montant: app_commands.Range[int, 0, 1000000000]):
    if membre.bot:
        return await interaction.response.send_message("❌ Les bots n'ont pas d'XP.", ephemeral=True)
    await interaction.response.defer(ephemeral=True)
    old = member_row(interaction.guild_id, membre.id)["xp"]
    new = {"add": old + montant, "remove": old - montant, "set": montant}[action.value]
    set_xp(interaction.guild_id, membre.id, new)
    commit_db()
    await apply_ranks(membre)
    total = member_row(interaction.guild_id, membre.id)["xp"]
    await interaction.followup.send(
        f"✅ {membre.mention} : {total} XP (niveau {level_from_xp(total)[0]}).",
        ephemeral=True, allowed_mentions=mentions())

@bot.tree.error
async def on_app_command_error(interaction: discord.Interaction, error: app_commands.AppCommandError):
    original = getattr(error, "original", error)
    if isinstance(error, CommandChannelError):
        where = f"<#{error.channel_id}>" if error.channel_id else "le salon des commandes"
        msg = f"❌ Les commandes sont réservées à {where}."
    elif isinstance(error, app_commands.MissingPermissions):
        msg = "❌ Tu n'as pas la permission d'utiliser cette commande."
    elif isinstance(error, app_commands.NoPrivateMessage):
        msg = "❌ Cette commande fonctionne uniquement dans un serveur."
    elif isinstance(original, discord.Forbidden):
        msg = "❌ Je n'ai pas les permissions nécessaires (vérifie la hiérarchie des rôles)."
    else:
        msg = "❌ Une erreur est survenue. Réessaie, ou préviens un admin si ça continue."
        log_exc(error)
    await safe_reply(interaction, msg)
def run_bot():
    global TOKEN
    handler = logging.StreamHandler()
    handler.setFormatter(RedactFormatter("%(asctime)s %(levelname)s %(name)s: %(message)s", "%Y-%m-%d %H:%M:%S"))
    try:
        bot.run(TOKEN, log_handler=handler, log_level=logging.INFO)
    except discord.LoginFailure:
        log("❌ Token Discord rejeté par Discord. Régénère-le dans le portail développeur (Bot > Reset Token) "
            "et mets la nouvelle valeur dans le fichier .env.")
    except discord.PrivilegedIntentsRequired:
        log("❌ Un intent privilégié n'est pas activé sur le portail développeur Discord "
            "(Server Members Intent, et Message Content Intent si MESSAGE_CONTENT_INTENT=1).")
    finally:
        TOKEN = None
        commit_db()
        db.close()
def _read_legacy(path: str) -> dict:
    try:
        with open(path, "r", encoding="utf-8") as f:
            data = json.load(f)
    except FileNotFoundError:
        return {}
    if not isinstance(data, dict):
        raise ValueError(f"{path} n'a pas le format attendu")
    return {k: v for k, v in data.items() if str(k).isdigit() and isinstance(v, dict)}
def migrate_legacy():
    if db.execute("SELECT 1 FROM meta WHERE key='migrated'").fetchone():
        return
    with db:
        for gid, old in _read_legacy(DATA_FILE).items():
            conf = {k: v for k, v in old.items() if k in DEFAULT_CONF}
            db.execute("INSERT OR REPLACE INTO guilds VALUES (?, ?)",
                       (int(gid), json.dumps(conf, ensure_ascii=False)))
            for uid, liste in (old.get("warns") or {}).items():
                for w in liste:
                    db.execute("INSERT INTO warns (guild_id, user_id, reason, moderator_id, date) "
                               "VALUES (?, ?, ?, ?, ?)",
                               (int(gid), int(uid), w.get("raison", "?"), w.get("modo", 0), w.get("date", "?")))
        for gid, users in _read_legacy(XP_FILE).items():
            for uid, value in users.items():
                set_xp(int(gid), int(uid), value)
        for gid, users in _read_legacy(VOICE_FILE).items():
            for uid, rec in users.items():
                ensure_member(int(gid), int(uid))
                db.execute("UPDATE members SET voice=?, messages=?, streak=?, best=?, last=? "
                           "WHERE guild_id=? AND user_id=?",
                           (rec.get("voice", 0), rec.get("messages", 0), rec.get("streak", 0),
                            rec.get("best", 0), rec.get("last", ""), int(gid), int(uid)))
                for day, pair in rec.get("daily", {}).items():
                    db.execute("INSERT OR REPLACE INTO daily VALUES (?, ?, ?, ?, ?)",
                               (int(gid), int(uid), day, pair[0], pair[1]))
        for gid, snap in _read_legacy("backups.json").items():
            blob = zlib.compress(json.dumps(snap, ensure_ascii=False).encode("utf-8"))
            db.execute("INSERT OR REPLACE INTO backups VALUES (?, ?)", (int(gid), blob))
        db.execute("INSERT INTO meta VALUES ('migrated', '1')")
if __name__ == "__main__":
    migrate_legacy()
    run_bot()