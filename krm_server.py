#!/usr/bin/env python3
"""
krm_server.py (v2) - online relay + account server for KRM-262 "Glorious Blaze".

Python 3.8+, NO third party packages.

One port serves three kinds of connections:
  * WebSocket  (what krm_v6.gd uses for ONLINE mode; works behind HTTPS hosts
                like Render, which give you wss:// automatically)
  * plain TCP, one JSON per line (old client / local testing)
  * plain HTTP GET (health check, so hosts see the service as alive)

    python3 krm_server.py                    # 0.0.0.0:$PORT (default 24680)
    python3 krm_server.py --port 24680 --accounts krm_accounts.json

Environment:
    PORT              port to listen on (hosts like Render set this)
    UPSTASH_REDIS_REST_URL / UPSTASH_REDIS_REST_TOKEN   (database 1)
    UPSTASH_REDIS_REST_URL_2 / _TOKEN_2 ... up to _5      (optional extra free databases: accounts are
                      spread over them by username, so every free database adds its own storage and
                      command limits. Keep the number of databases FIXED once players exist.)
                      (free database at upstash.com). When both are set, ALL accounts (passwords, settings,
                      layout, guns) are stored there and survive Render restarts. Without them the
                      accounts only live in the local file, which free hosts wipe.
    KRM_AUTO_CREATE   "1" (default): an unknown username that logs in is
                      created on the spot. Free hosts wipe the disk when they
                      restart, so this lets players get their account back
                      automatically. Set "0" to require the REGISTER button.

Protocol (JSON objects):
  client -> server
    {"t":"auth","u":name,"h":sha256(password),"reg":bool,"v":game version}
    {"t":"create","mode":"ffa"|"1v1"} / {"t":"join","code":"ABC12"} / {"t":"leave"}
    {"t":"chat","m":text}                    global chat (account required)
    {"t":"who"}                              list of online players
    {"t":"freq","to":name} {"t":"facc","to":name} {"t":"fdel","to":name}
    {"t":"inv","to":name}                    invite to the room you are in
    {"t":"s",...}  {"t":"shot","w":0|1}      relayed to the room
    {"t":"hit","to":id,"d":dmg,"w":w}        relayed only to player `to`
    {"t":"kill","by":id,"on":id,"w":w,"g":gun,"did":dropid,"px":x,"py":y,"pz":z}
                                             relayed to the room (g/did/px/py/pz = the gun the
                                             dead player drops, extra fields are passed through)
    {"t":"pick","did":dropid}                a dropped gun was taken, relayed to the room
    {"t":"rcfg","host":id,"map":..,"limit":N} room settings from the host, relayed to the room
    {"t":"rgo","map":..,"limit":N}            host pressed START, relayed to the room
    {"t":"sync","d":{settings},"gun":id}      save sensitivity / gyro / layout / equipped gun on the account
    {"t":"agive","to":name,"g":gun}           ADMIN: give a locked gun to a player
    {"t":"arevoke","to":name,"g":gun}         ADMIN: take a locked gun away again
    {"t":"aann","m":text}                     ADMIN: global message (chat command "/ann text" does the same)
    {"t":"apass","to":name,"h":sha256(new password)}   ADMIN: set a new password for a player (not for admins)
    {"t":"perks","p":[ids]}                  equipped perks (hardline / quick fix / fast recover count here)
    {"t":"report","who":name,"cat":..,"msg":..}  player report, lands in the admins' mailbox
    {"t":"mail_get"} {"t":"mail_claim","id":..}
    {"t":"bot_start","limit":N}              a FIND MATCH game against bots begins (needed before bot_result)
    {"t":"bot_result","win":bool,"guns":[{"g":gun,"k":kills}]}   it ended: the server pays PTS_KILL per kill,
                                             capped by the kill limit and by how long the match took -> {"t":"result",...,"bot":true}
    {"t":"amail","to":name,"subject":..,"body":..,"coins":N}   ADMIN: mail + coin reward
    {"t":"acodes"}                            ADMIN: list the active redeem codes  -> {"t":"acodes","items":[..]}
    {"t":"acode","code":..,"coins":N,"g":gun,"hours":H,"max":M}   ADMIN: create a redeem code
    {"t":"adelcode","code":..}                ADMIN: delete a redeem code
    chat text "/codes CODE" (global chat)     redeem a code (never shown to other players)
    {"t":"draw","own":[..],"spent":N,"got":{}}  event draw progress
    {"t":"mylook","av":N,"ab":id,"cb":id,"ks":id,"img":jpg base64}   my picture + borders
    {"t":"looks","n":{name:version}}         ask for other players' looks  -> {"t":"look",...}
    chat "/delpic name"                      ADMIN: remove a profile picture
  server -> client
    {"t":"mailbox"|"mail_update","items":[..]}  {"t":"mail_claimed","cp":..,"m":..}
    {"t":"acct","d":{settings},"gun":id,"owned":[..],"locked":[..],"admin":bool,"admins":[names]}
                                             sent after every login and whenever the gun list changes
    {"t":"ann","n":admin,"m":text}           global message, shown at the top centre for everybody online
    {"t":"auth","ok":true,"id":N} / {"t":"auth","ok":false,"err":".."}
    {"t":"room","code":..,"seed":..,"mode":..,"you":id,"players":[{"id":..,"name":..}]}
    {"t":"hist","msgs":[{"n":..,"m":..}]}  {"t":"chat","n":name,"m":text}
    {"t":"who","players":[{"n":name,"s":"lobby"|"ffa"|"1v1"}]}
    {"t":"freq"|"facc"|"fdel","from":name}  {"t":"inv","from":name,"code":..,"mode":..}
    {"t":"info","m":".."}
    {"t":"joined","id":..,"name":..}  {"t":"left","id":..}  {"t":"err","m":".."}
    relayed messages carry "from": sender id

The server validates hit packets, shot rays, damage budgets, and Shipment map line-of-sight. Aim-snap telemetry is heuristic and is logged for review.
"""
import argparse
import asyncio
import base64
import hashlib
import hmac
import json
import logging
import math
import os
import random
import re
import secrets
import socket
import tempfile
import threading
import zlib
import time
import urllib.request
from collections import Counter, deque

MAX_PLAYERS = 8
MODES = {"ffa": 8, "1v1": 2}
CHAT_MAX_LEN = 120
CHAT_MIN_GAP = 0.8         # seconds between chat messages per player
CHAT_HISTORY = 40
INVITE_GAP = 1.5
PENDING_MAX = 30           # queued friend notices per offline player
PENDING_TTL = 7 * 86400
MAX_LINE = 20000           # biggest message: a profile picture upload
MAX_TEXT = 4096            # every other message
AUTH_TIMEOUT = 20.0        # seconds to log in after connecting
IDLE_TIMEOUT = 300.0       # drop clients that send nothing for this long
MAX_MSGS_PER_SEC = 60
MAX_WRITE_BUFFER = 256 * 1024
CODE_CHARS = "ABCDEFGHJKLMNPQRSTUVWXYZ23456789"   # no 0/O/1/I
CODE_LEN = 5
NAME_RX = re.compile(r"^[A-Za-z0-9_]{3,12}$")
HASH_RX = re.compile(r"^[0-9a-fA-F]{64}$")
WS_GUID = "258EAFA5-E914-47DA-95CA-C5AB0DC85B11"

# ---- force update --------------------------------------------------------
# The game sends its GAME_VERSION (the text in main.gd) when it logs in: {"t":"auth",...,"v":"0.7.1"}.
# The server knows the newest released version from:
#   KRM_RELEASES_URL    your website's release list, e.g. https://strikezone.x10.mx/api/releases.php
#                       The server reads it every minute, so when you publish a release in the admin
#                       section of the website, the update screen starts showing by itself (highest version wins).
#                       If the website cannot be reached, the last good value is kept (nobody gets locked out).
#   KRM_LATEST_VERSION  optional: set the version by hand (the higher of the two is used).
#   * game version equal or higher  -> plays normally, no update screen
#   * game version lower (or an old build that sends none) -> login is refused and the game shows UPDATE REQUIRED
#   * both empty (default) -> the check is OFF
# KRM_UPDATE_URL = the page the UPDATE NOW button opens.
LATEST_VERSION = os.environ.get("KRM_LATEST_VERSION", "").strip()
RELEASES_URL = os.environ.get("KRM_RELEASES_URL", "https://strikezone.x10.mx/api/releases.php").strip()
RELEASES_EVERY = float(os.environ.get("KRM_RELEASES_EVERY", "60"))
UPDATE_URL = os.environ.get("KRM_UPDATE_URL", "https://strikezone.x10.mx/").strip()
web_latest = ""            # newest version found on the website (last good value)


def ver_tuple(v):
    """'v0.7.2' -> (0, 7, 2); trailing zeros are dropped so 0.8 == 0.8.0; missing/bad -> ()."""
    out = []
    for part in str(v or "").strip().lstrip("vV").split("."):
        mt = re.match(r"\d+", part)
        out.append(int(mt.group()) if mt else 0)
    while out and out[-1] == 0:
        out.pop()
    return tuple(out)


def latest_version():
    a, b = LATEST_VERSION, web_latest
    return a if ver_tuple(a) >= ver_tuple(b) else b


def too_old(v):
    lv = latest_version()
    return bool(lv) and ver_tuple(v) < ver_tuple(lv)


def fetch_web_latest():
    """Highest version in the website's release list ({"rows":[{"version":"0.8",...},...]})."""
    import urllib.request
    req = urllib.request.Request(RELEASES_URL, headers={
        "User-Agent": "Mozilla/5.0 (KRM-server)", "Accept": "application/json"})
    with urllib.request.urlopen(req, timeout=10) as r:
        data = json.loads(r.read(2000000).decode("utf-8"))
    best = ""
    for row in data.get("rows", []):
        v = str(row.get("version", "")).strip().lstrip("vV")
        if v and ver_tuple(v) > ver_tuple(best):
            best = v
    return best


async def version_loop():
    global web_latest
    loop = asyncio.get_running_loop()
    failing = False
    while True:
        try:
            v = await loop.run_in_executor(None, fetch_web_latest)
            if v and v != web_latest:
                log.info("latest version on the website: %s", v)
            if v:
                web_latest = v
            failing = False
        except Exception as e:
            if not failing:
                log.warning("could not read %s: %s (keeping %r)", RELEASES_URL, e, web_latest)
            failing = True
        await asyncio.sleep(max(1.0, RELEASES_EVERY))


# ---- admins + locked guns -------------------------------------------------
# ADMIN_NAMES: these usernames are admins (comma separated in KRM_ADMINS).
# KRM_ADMIN_HASH (recommended): sha256 of YOUR password. When it is set, nobody can log in as an
#   admin name without that password, even if the host wiped the accounts file and anyone could
#   otherwise register "Kyergg" first.
#     python3 -c "import hashlib;print(hashlib.sha256(b'YOUR_PASSWORD').hexdigest())"
# LOCKED_GUNS: gun ids (the keys of GUNS in main.gd) that only admins own until an admin gives them.
ADMIN_NAMES = [n.strip() for n in os.environ.get("KRM_ADMINS", "Kyergg").split(",") if n.strip()]
ADMIN_SET = {n.lower() for n in ADMIN_NAMES}
ADMIN_HASH = os.environ.get("KRM_ADMIN_HASH", "").strip().lower()
LOCKED_GUNS = [g.strip() for g in os.environ.get("KRM_LOCKED_GUNS", "kilo,bluestar,karambit,ayakashi").split(",") if g.strip()]
DEFAULT_GUN = "krm"
# ---- points, coins, per-gun leaderboards
LB_GUNS = [g.strip() for g in os.environ.get("KRM_LB_GUNS", "krm,kilo,dlq33,ebr,ice,m1014,g28,nv4,jak12,by15").split(",") if g.strip()]
PTS_KILL = 100             # every kill
PTS_HEADSHOT = 20          # extra for a headshot (100 + 20)
LONG_MIN_DIST = 20.0       # metres: from here a kill gets a long range bonus ...
LONG_MAX_DIST = 60.0       # ... that grows to the maximum at this distance
LONG_BONUS_MIN = 5
LONG_BONUS_MAX = 24
COIN_DIV = 100             # coins     = match points / 100
LB_DIV = 75                # lb points = a gun's match points / 75 (rounded)
TAG_TOP = 10               # a player in the top 10 of a gun's leaderboard gets a tag next to the name
HIT_MEMORY = 8.0           # seconds a hit counts as "the hit that killed"
KILL_LIMIT_MIN = 1
KILL_LIMIT_MAX = 50
BOT_MIN_SECS_PER_KILL = 4.0   # a bot match cannot be finished faster than this per kill (anti-cheat)
BOT_START_TTL = 3600.0        # a bot match start is forgotten after this long


def kill_points(headshot, dist):
    """-> (points of one kill, long range bonus part)"""
    pts = PTS_KILL + (PTS_HEADSHOT if headshot else 0)
    far = 0
    if dist >= LONG_MIN_DIST:
        f = min(1.0, (dist - LONG_MIN_DIST) / (LONG_MAX_DIST - LONG_MIN_DIST))
        far = LONG_BONUS_MIN + int(round(f * (LONG_BONUS_MAX - LONG_BONUS_MIN)))
    return pts + far, far
# PERMANENT gifts. Render's free disk is wiped on every restart / sleep / deploy, so guns given in-game with
# the admin panel can vanish. Anything listed here survives, because environment variables are kept:
#   KRM_GIFTS = "alice:kilo,bob:kilo"      (username:gun, comma separated)
PERM_GIFTS = {}
for _e in os.environ.get("KRM_GIFTS", "").split(","):
    if ":" in _e:
        _u, _g = _e.split(":", 1)
        if _u.strip() and _g.strip():
            PERM_GIFTS.setdefault(_u.strip().lower(), set()).add(_g.strip())
GUN_RX = re.compile(r"^[a-z0-9_]{1,24}$")
ANN_MAX_LEN = 100
ANN_GAP = 2.0              # seconds between global messages
DB_STATS_EVERY = float(os.environ.get("KRM_DB_STATS_EVERY", "600"))   # log the database command count this often (seconds)
SAVE_EVERY = 3.0           # settings are written to disk at most this often

# settings the account keeps (everything else the client sends is ignored)
CFG_FLOATS = {"sens": (0.1, 6.0), "ads_mult": (0.1, 3.0), "gyro_sens": (0.05, 10.0),
              "gyro_ads_sens": (0.05, 10.0), "ui_scale": (0.3, 2.5), "ui_opacity": (0.05, 1.0),
              "fire_ads_swipe_sens": (0.1, 6.0)}
CFG_BOOLS = ("inv_y", "gyro_inv_x", "gyro_inv_y", "gyro_swap", "joy_fixed", "dmg_text",
             "tp_view", "hold_ads", "fire_ads")
CFG_ELEMS = ("joy", "fire", "fire2", "jump", "ads", "crouch", "reload", "knife", "inspect")
# every gun id in main.gd (dropped guns); LB_GUNS is only the ones with a leaderboard
GUN_IDS = ("krm", "kilo", "dlq33", "ebr", "ice", "m1014", "g28", "nv4", "jak12", "by15")
# Must match the "delay" values in the latest main.gd GUNS dictionary.
# KRM uses FIRE_DELAY=0.8. A 10% tolerance accommodates timer/network jitter
# without allowing meaningful rapid-fire acceleration.
GUN_FIRE_DELAYS = {
    "krm": 0.80,
    "kilo": 0.10,
    "dlq33": 1.20,
    "ebr": 1.10,
    "ice": 0.085,
    "m1014": 0.26,
    "g28": 0.32,
    "nv4": 0.09,
    "jak12": 0.15,
    "by15": 0.414,
}
GUN_FIRE_RATE_TOLERANCE = 0.90
# Maximum hit distances copied from the latest main.gd GUNS definitions.
# The extra 2m in validation below is a small allowance for network/state timing.
GUN_HIT_RANGES = {
    "krm": 36.0,
    "kilo": 70.0,
    "dlq33": 400.0,
    "ebr": 400.0,
    "ice": 70.0,
    "m1014": 30.0,
    "g28": 250.0,
    "nv4": 70.0,
    "jak12": 30.0,
    "by15": 30.0,
}
# Maximum damage ONE shot can deal = pellets x best pellet damage x head multiplier (from main.gd GUNS), plus a little margin.
# The old flat budget of 200 rejected every point-blank shotgun hit (KRM 12 x 26 = 312, M1014 / BY15 12 x 22 = 264), so those
# shots "hit" on the client but never damaged anybody.
# ANTI-CHEAT MODE. The strict hit / movement checks were dropping real hits (laggy phones, respawns, shots next to cover) so
# players "hit" an enemy and nothing happened. Default now: the checks only LOG a warning ([AC] lines) and the hit still counts;
# the damage of one shot is still capped per gun. Start the server with  KRM_STRICT_AC=1  to switch the old strict checks back on.
STRICT_AC = os.environ.get("KRM_STRICT_AC", "0").strip() == "1"

GUN_SHOT_BUDGET = {
    "krm": 340.0,
    "kilo": 60.0,
    "dlq33": 130.0,
    "ebr": 130.0,
    "ice": 60.0,
    "m1014": 300.0,
    "g28": 130.0,
    "nv4": 60.0,
    "jak12": 170.0,
    "by15": 300.0,
}
SHOTGUN_IDS = ("krm", "m1014", "jak12", "by15")
MELEE_HIT_RANGE = 2.6
HIT_RANGE_ALLOWANCE = 2.0
# ---- perks + regeneration (same numbers as main.gd)
PERK_IDS = ("gungho", "quickfix", "fastrecover", "martyrdom", "hardline", "slidestab", "pinpoint",
            "tracker", "lightweight")
PERK_SLOTS = 3
HARDLINE_MULT = 1.25
REGEN_DELAY = 10.0
REGEN_TICK = 0.5
REGEN_AMT = 25.0
REGEN_AMT_FAST = 33.75
DEAD_MIN = 1.5             # a state packet cannot revive a player sooner than this after death
# ---- profile look (picture + borders) and event draw
PIC_MAX = 10240            # a stored picture is never bigger than 10 KB
BORDER_IDS = ("none", "red", "cyan", "gold", "el_all", "el_water", "el_wind", "el_fire", "galaxy", "comet",
              "cypher", "yoru", "star", "viper", "sun")
KILL_IDS = ("white", "red", "cyan", "gold")
FREE_IDS = ("none", "red", "white")
DRAW_KEYS = tuple("avatar_border:" + x for x in ("galaxy", "comet", "star", "yoru", "viper", "cypher")) + \
    tuple("melee:" + x for x in ("karambit", "bluestar", "ayakashi"))
DRAW_EVENTS = ("cosmic", "valorant")
# ---- mailbox + reports
MAIL_MAX = 20
MAIL_SUBJECT_LEN = 80
MAIL_BODY_LEN = 500
MAIL_COINS_MAX = 100_000_000
REPORT_GAP = 15.0
REPORT_CATS = ("18+ PROFILE PIC", "CHEATING", "ABUSIVE CHAT", "OTHER")

log = logging.getLogger("krm")


def _num(v):
    return isinstance(v, (int, float)) and not isinstance(v, bool) and math.isfinite(v)


def clamp(v, lo, hi):
    return min(max(float(v), lo), hi)


def clean_cfg(d):
    """Keep only known settings with sane values (never trust the client)."""
    out = {}
    if not isinstance(d, dict):
        return out
    for k, (lo, hi) in CFG_FLOATS.items():
        if _num(d.get(k)):
            out[k] = round(clamp(d[k], lo, hi), 3)
    for k in CFG_BOOLS:
        if isinstance(d.get(k), bool):
            out[k] = d[k]
    gm = d.get("gyro_mode")
    if isinstance(gm, int) and not isinstance(gm, bool) and 0 <= gm <= 2:
        out["gyro_mode"] = gm
    lay = d.get("layout")
    if isinstance(lay, dict):
        cl = {}
        for k in CFG_ELEMS:
            a = lay.get(k)
            if isinstance(a, list) and len(a) >= 3 and all(_num(x) for x in a[:3]):
                cl[k] = [round(clamp(a[0], 0.0, 1.0), 4), round(clamp(a[1], 0.0, 1.0), 4),
                         round(clamp(a[2], 0.2, 4.0), 3)]
        out["layout"] = cl
    return out


def clean_text(s, limit):
    text = "".join(ch for ch in str(s) if ch.isprintable()).strip()
    return " ".join(text.split())[:limit]


# ------------------------------------------------------------------ accounts
class DBError(Exception):
    pass


class Accounts:
    """username -> {name, salt, key, cfg, guns, gun}. The game sends sha256(password); we add a
    per-user salt and PBKDF2 on top.

    Two storage modes:
      * file mode (default): every account lives in memory and in one JSON file.
      * database mode (UPSTASH_REDIS_REST_URL + UPSTASH_REDIS_REST_TOKEN set): ONE database key per
        account ("krm:u:<lowercase name>"). Accounts are loaded when the player logs in, kept in memory
        while they are online, written back in the background and dropped from memory on logout, so it
        scales to millions of accounts and only the accounts that changed are ever written."""

    PFX = "krm:u:"
    MARK = "krm:imported"
    SHARDS_KEY = "krm:shards"
    WARM_MAX = 256

    def __init__(self, path):
        self.path = path
        self.cache = {}                  # lowercase name -> record
        self.dirty = set()               # lowercase names changed since the last flush
        self.keep = lambda low: False    # set by the Server: is this player online?
        self.shards = []                 # [(url, token), ...]
        for i in range(1, 6):
            suf = "" if i == 1 else "_%d" % i
            u = os.environ.get("UPSTASH_REDIS_REST_URL" + suf, "").strip().rstrip("/")
            t = os.environ.get("UPSTASH_REDIS_REST_TOKEN" + suf, "").strip()
            if u and t:
                self.shards.append((u, t))
        self.db_on = bool(self.shards)
        self._plock = threading.Lock()
        self._clock = threading.Lock()
        self._cmds = Counter()           # database commands sent since the last stats log
        self._nomatch = {}               # lowercase name -> time until which 'no such account' is remembered
        self._top_cache = {}             # gun -> (time, top list)
        self._lb_pending = {}             # gun -> {player name: latest score}; coalesced every SAVE_EVERY
        self._pend = {}                  # db key -> json text not yet confirmed written
        self._pthread = None
        self._warm = deque()
        if os.path.exists(path):
            try:
                with open(path, "r", encoding="utf-8") as f:
                    local = json.load(f)
                for k, rec in local.items():
                    if isinstance(rec, dict):
                        rec["name"] = k
                        self.cache[k.lower()] = rec
            except (OSError, ValueError, AttributeError):
                log.warning("could not read %s, starting empty", path)
        if self.db_on:
            self._start_db()

    # ---- database access (Upstash Redis over HTTPS, no packages needed)
    def _shard_of(self, low):
        """Which database holds this (lowercase) username. crc32 is stable between runs."""
        return zlib.crc32(low.encode()) % len(self.shards)

    def _count(self, path, body):
        with self._clock:
            if path == "/pipeline":
                for c in body:
                    self._cmds[str(c[0]).upper()] += 1
            else:
                self._cmds[str(body[0]).upper()] += 1

    def take_stats(self):
        with self._clock:
            out = dict(self._cmds)
            self._cmds.clear()
        return out

    def _http(self, sh, path, body):
        url, token = self.shards[sh]
        self._count(path, body)
        req = urllib.request.Request(
            url + path, data=json.dumps(body).encode(), method="POST",
            headers={"Authorization": "Bearer " + token, "Content-Type": "application/json"})
        with urllib.request.urlopen(req, timeout=10) as r:
            return json.loads(r.read().decode())

    def _db_cmd(self, sh, *cmd):
        out = self._http(sh, "", list(cmd))
        if isinstance(out, dict) and out.get("error"):
            raise ValueError(str(out["error"]))
        return out.get("result")

    def _db_pipeline(self, sh, cmds):
        for i in range(0, len(cmds), 200):
            out = self._http(sh, "/pipeline", cmds[i:i + 200])
            for o in out:
                if isinstance(o, dict) and o.get("error"):
                    raise ValueError(str(o["error"]))

    def _start_db(self):
        n = len(self.shards)
        last = None
        for _ in range(4):
            try:
                for sh in range(n):
                    self._db_cmd(sh, "PING")
                last = None
                break
            except Exception as e:             # noqa: BLE001
                last = e
                time.sleep(1.5)
        if last is not None:
            # never risk the real data: fall back to the local file and do not write to the database
            log.error("database unreachable (%s) - running from the local file only", last)
            self.db_on = False
            return
        try:
            # the number of databases decides where every account lives, so it must never change
            stored = self._db_cmd(0, "GET", self.SHARDS_KEY)
            if stored is None:
                self._db_cmd(0, "SET", self.SHARDS_KEY, str(n), "NX")
            elif int(stored) != n:
                log.error("this deployment was set up with %s database(s) but %d are configured now - "
                          "refusing to use the database (it would look in the wrong place). "
                          "Set the same number of databases as before.", stored, n)
                self.db_on = False
                return
        except Exception as e:                 # noqa: BLE001
            log.error("database check failed (%s) - running from the local file only", e)
            self.db_on = False
            return
        try:
            if self.cache and not self._db_cmd(0, "GET", self.MARK):
                log.info("importing %d local accounts into the database (existing ones are kept)", len(self.cache))
                groups = {}
                for low, rec in self.cache.items():
                    groups.setdefault(self._shard_of(low), []).append(["SET", self.PFX + low, json.dumps(rec), "NX"])
                for sh, cmds in groups.items():
                    self._db_pipeline(sh, cmds)
                self._db_cmd(0, "SET", self.MARK, "1")
        except Exception as e:                 # noqa: BLE001
            log.error("import into the database failed (%s)", e)
        self.cache.clear()                     # from now on accounts are loaded on demand
        log.info("database mode: one key per account, %d database(s)", n)

    def _queue(self, low):
        rec = self.cache.get(low)
        if rec is None:
            return
        with self._plock:
            self._pend[self.PFX + low] = json.dumps(rec)
            if self._pthread is None:
                self._pthread = threading.Thread(target=self._worker, daemon=True)
                self._pthread.start()

    def _worker(self):
        wait = 5.0
        while True:
            with self._plock:
                items = dict(self._pend)
                if not items:
                    self._pthread = None
                    return
            groups = {}
            for k, v in items.items():
                groups.setdefault(self._shard_of(k[len(self.PFX):]), []).append((k, v))
            failed = False
            for sh, kv in groups.items():
                try:
                    self._db_pipeline(sh, [["SET", k, v] for k, v in kv])
                except Exception as e:         # noqa: BLE001
                    log.warning("database %d save failed (%s) - will retry", sh + 1, e)
                    failed = True
                    continue
                with self._plock:
                    for k, v in kv:
                        if self._pend.get(k) == v:
                            del self._pend[k]
            if failed:
                time.sleep(wait)
                wait = min(wait * 2, 120.0)      # 5, 10, 20 ... 120 s between retries
            else:
                wait = 5.0

    def wait_db(self):
        t = self._pthread
        if t is not None:
            t.join(timeout=15)

    # ---- records
    def _get(self, name, block=True):
        """The record of a user or None. block=False never touches the database (event-loop safe)."""
        low = str(name).lower()
        rec = self.cache.get(low)
        if rec is not None or not self.db_on or not block:
            return rec
        key = self.PFX + low
        with self._plock:
            txt = self._pend.get(key)
        if txt is None:
            try:
                txt = self._db_cmd(self._shard_of(low), "GET", key)
            except Exception as e:             # noqa: BLE001
                raise DBError(str(e))
        if txt is None:
            return None
        return self.cache.setdefault(low, json.loads(txt))

    def adopt(self, rec):
        self.cache.setdefault(rec["name"].lower(), rec)

    def release(self, name):
        """Player logged out: write pending changes and free the memory (database mode)."""
        if not self.db_on:
            return
        low = str(name).lower()
        if low in self.dirty:
            self.dirty.discard(low)
            self._queue(low)
        if low not in self.cache:
            return
        self._warm.append(low)               # bounded: the oldest ones are dropped below
        self._trim_warm()

    def warm(self, name):
        """Load a (possibly offline) user into memory, from a worker thread, before a sync handler needs it."""
        if not self.db_on or not NAME_RX.match(str(name)):
            return
        low = str(name).lower()
        if low in self.cache:
            return
        if self._nomatch.get(low, 0.0) > time.monotonic():
            return
        try:
            rec = self._get(name)
        except DBError:
            return
        if rec is None:
            if len(self._nomatch) > 2000:
                self._nomatch.clear()
            self._nomatch[low] = time.monotonic() + 120.0
            return
        self._warm.append(low)
        self._trim_warm()

    def _trim_warm(self):
        while len(self._warm) > self.WARM_MAX:
            old = self._warm.popleft()
            if not self.keep(old) and old not in self.dirty:
                self.cache.pop(old, None)

    # ---- saving
    def _mark(self, low, now):
        if now:
            if self.db_on:
                self._queue(low)
            else:
                self._save()
        else:
            self.dirty.add(low)

    def flush(self):
        # Collect a short window of leaderboard updates. One ZADD can update many players
        # in the SAME gun leaderboard, so busy matches no longer issue one ZADD per player.
        with self._plock:
            dirty = list(self.dirty)
            self.dirty.clear()
            pending_lb = self._lb_pending
            self._lb_pending = {}
        if not dirty and not pending_lb:
            return
        if self.db_on:
            for low in dirty:
                self._queue(low)
            for gun, scores in pending_lb.items():
                if not scores:
                    continue
                args = ["ZADD", self.LB_PFX + gun]
                for player, score in scores.items():
                    args.extend((score, player))
                try:
                    self._db_cmd(0, *args)
                except Exception as e:  # noqa: BLE001
                    log.warning("leaderboard batch update failed (%s) - will retry", e)
                    with self._plock:
                        retry = self._lb_pending.setdefault(gun, {})
                        for player, score in scores.items():
                            retry[player] = max(int(retry.get(player, 0)), int(score))
        else:
            if dirty:
                self._save()

    def _save(self):
        try:
            d = os.path.dirname(os.path.abspath(self.path))
            fd, tmp = tempfile.mkstemp(dir=d, suffix=".tmp")
            with os.fdopen(fd, "w", encoding="utf-8") as f:
                json.dump({r["name"]: r for r in list(self.cache.values())}, f)
            os.replace(tmp, self.path)
        except OSError as e:
            log.warning("could not save accounts: %s", e)

    @staticmethod
    def _key(client_hash, salt):
        return hashlib.pbkdf2_hmac(
            "sha256", client_hash.lower().encode(), bytes.fromhex(salt), 50_000
        ).hex()

    # ---- coins + per-gun leaderboards (sorted sets "krm:lb:<gun>" in database 1)
    LB_PFX = "krm:lb:"

    def stats(self, name):
        r = self._get(name, block=False) or {}
        return int(r.get("coin_pts", 0)), dict(r.get("lb", {}))

    def payout(self, name, pts, gun_pts):
        """Add a finished match: coins = pts / 100, every gun gets its own points / 75 (rounded)."""
        rec = self._get(name)
        if rec is None:
            raise DBError("no account")
        lb = rec.setdefault("lb", {})
        before, gains = {}, {}
        for g, gp in gun_pts.items():
            before[g] = int(lb.get(g, 0))
            gains[g] = int(gp / LB_DIV + 0.5)
            lb[g] = before[g] + gains[g]
        rec["coin_pts"] = int(rec.get("coin_pts", 0)) + int(pts)
        self._mark(rec["name"].lower(), True)
        if self.db_on and gains:
            with self._plock:
                for g in gains:
                    bucket = self._lb_pending.setdefault(g, {})
                    # Keep the newest absolute score for this player/gun. This avoids
                    # losing points when several match payouts land in one flush window.
                    bucket[rec["name"]] = lb[g]
        return {"gains": gains, "before": before, "after": {g: lb[g] for g in gains}, "coin_pts": int(rec["coin_pts"])}

    def lb_top(self, g, n=10):
        if self.db_on:
            raw = self._db_cmd(0, "ZREVRANGE", self.LB_PFX + g, 0, n - 1, "WITHSCORES") or []
            return [[raw[i], int(float(raw[i + 1]))] for i in range(0, len(raw) - 1, 2)]
        rows = sorted(((r["name"], int(r.get("lb", {}).get(g, 0))) for r in list(self.cache.values())), key=lambda x: -x[1])
        return [[a, b] for a, b in rows if b > 0][:n]

    def lb_top_cached(self, g, ttl):
        """Top 10 of a gun, shared by tags and the leaderboard screen (one database read per `ttl` seconds)."""
        now = time.monotonic()
        hit = self._top_cache.get(g)
        if hit is None or not self.db_on or now - hit[0] > ttl:
            hit = (now, self.lb_top(g, TAG_TOP))
            self._top_cache[g] = hit
        return hit[1]

    def lb_rank(self, name, g):
        """-> (rank 1.., points) or (0, 0)"""
        rec = self._get(name)
        score = int((rec or {}).get("lb", {}).get(g, 0))
        if rec is None or score <= 0:
            return 0, 0
        if self.db_on:
            r = self._db_cmd(0, "ZREVRANK", self.LB_PFX + g, rec["name"])
            return (int(r) + 1 if r is not None else 0), score
        better = sum(1 for x in list(self.cache.values()) if int(x.get("lb", {}).get(g, 0)) > score)
        return better + 1, score

    def lb_tag(self, name, fresh=()):
        """The best leaderboard spot of a player as "gun:rank" (only the top 10), else empty.
        Read from the cached top 10 lists (5 minutes old at most, 20 s for the guns in `fresh`, e.g. the
        guns that just got points), so a login costs no database command at all."""
        try:
            rec = self._get(name)
            if rec is None:
                return ""
            best = None
            for g in LB_GUNS:
                if int(rec.get("lb", {}).get(g, 0)) <= 0:
                    continue
                top = self.lb_top_cached(g, 300.0)
                for i, row in enumerate(top[:TAG_TOP]):
                    if row[0] == rec["name"]:
                        if best is None or i + 1 < best[1]:
                            best = (g, i + 1)
                        break
            return "%s:%d" % best if best else ""
        except Exception:                      # noqa: BLE001
            return ""

    # ---- accounts API
    def exists(self, name):
        return self._get(name) is not None

    def _find(self, name):
        rec = self._get(name, block=False)
        return rec["name"] if rec else None

    def register(self, name, client_hash):
        low = name.lower()
        if self._get(name) is not None:
            return False
        salt = secrets.token_hex(16)
        rec = {"name": name, "salt": salt, "key": self._key(client_hash, salt), "created": int(time.time())}
        if self.db_on:
            try:
                res = self._db_cmd(self._shard_of(low), "SET", self.PFX + low, json.dumps(rec), "NX")   # atomic: first one wins
            except Exception as e:             # noqa: BLE001
                raise DBError(str(e))
            if res != "OK":
                return False
            self.cache[low] = rec
            return True
        self.cache[low] = rec
        self._save()
        return True

    def force(self, name, client_hash):
        """(Re)create an account with exactly this password (used for the admin password in KRM_ADMIN_HASH)."""
        rec = self._get(name)
        if rec is None:
            rec = {"name": name, "created": int(time.time())}
        salt = secrets.token_hex(16)
        rec["salt"] = salt
        rec["key"] = self._key(client_hash, salt)
        self.cache[rec["name"].lower()] = rec
        self._mark(rec["name"].lower(), True)
        return rec["name"]

    def profile(self, name):
        """-> (settings dict, granted locked guns, equipped gun)"""
        r = self._get(name, block=False) or {}
        return dict(r.get("cfg", {})), list(r.get("guns", [])), str(r.get("gun", DEFAULT_GUN))

    def update(self, name, now=False, **fields):
        rec = self._get(name, block=False)
        if rec is None:
            return False
        # a write that changes nothing is skipped (the game re-sends the same settings, picture and
        # cosmetics on every login; each of those used to rewrite the whole account, picture included).
        # the same dict/list object = the caller changed the stored object itself, so we cannot compare: save to be safe.
        changed = {k: v for k, v in fields.items()
                   if (isinstance(v, (dict, list)) and rec.get(k) is v) or rec.get(k) != v}
        if not changed:
            return True
        rec.update(changed)
        self._mark(rec["name"].lower(), now)
        return True

    def check(self, name, client_hash):
        rec = self._get(name)
        if rec is None:
            return None
        ok = hmac.compare_digest(rec["key"], self._key(client_hash, rec["salt"]))
        return rec["name"] if ok else None


# ------------------------------------------------------------------ redeem codes
CODES_KEY = "krm:codes"
CODE_RX = re.compile(r"^[A-Za-z0-9_-]{3,20}$")
CODES_MAX = 100                    # active codes at once
CODE_ALPHABET = "ABCDEFGHJKLMNPQRSTUVWXYZ23456789"


class Codes:
    """Redeem codes made by admins: CODE -> {id, code, coins, gun, exp, max, used, by}.
    Loaded once at start, saved only when something changed (database key krm:codes, or a file next to the
    accounts file). A player can use a code once; `rd` in the account remembers the ids they used."""

    def __init__(self, accounts, path):
        self.acc = accounts
        self.path = path
        self.items = {}
        self.dirty = False
        self.ok = True             # False when the saved codes could not be read: never overwrite them then

    def load(self):
        try:
            txt = None
            if self.acc.db_on:
                txt = self.acc._db_cmd(0, "GET", CODES_KEY)
            elif os.path.exists(self.path):
                with open(self.path, "r", encoding="utf-8") as f:
                    txt = f.read()
            data = json.loads(txt) if txt else {}
            if isinstance(data, dict):
                self.items = {k: v for k, v in data.items() if isinstance(v, dict) and "id" in v and "exp" in v}
            log.info("redeem codes loaded: %d", len(self.items))
        except Exception as e:                 # noqa: BLE001
            self.ok = False
            log.error("could not read the redeem codes (%s) - codes are switched off so the saved ones are not overwritten", e)

    def snapshot(self):
        return json.dumps(self.items)

    def write(self, txt):
        """Worker thread."""
        if self.acc.db_on:
            self.acc._db_cmd(0, "SET", CODES_KEY, txt)
            return
        fd, tmp = tempfile.mkstemp(dir=os.path.dirname(os.path.abspath(self.path)), suffix=".tmp")
        with os.fdopen(fd, "w", encoding="utf-8") as f:
            f.write(txt)
        os.replace(tmp, self.path)

    def purge(self, now):
        """Drop codes that expired or have no uses left."""
        for k in [k for k, e in self.items.items()
                  if e["exp"] <= now or (e.get("max", 0) and e.get("used", 0) >= e["max"])]:
            del self.items[k]
            self.dirty = True

    def random_code(self):
        while True:
            c = "".join(secrets.choice(CODE_ALPHABET) for _ in range(8))
            if c not in self.items:
                return c


# ------------------------------------------------------------------ transport
def ws_frame(opcode, data=b""):
    n = len(data)
    head = bytes([0x80 | opcode])
    if n < 126:
        head += bytes([n])
    elif n < 65536:
        head += bytes([126]) + n.to_bytes(2, "big")
    else:
        head += bytes([127]) + n.to_bytes(8, "big")
    return head + data


def unmask(data, mask):
    n = len(data)
    if n == 0:
        return data
    m = (mask * (n // 4 + 1))[:n]
    return (int.from_bytes(data, "big") ^ int.from_bytes(m, "big")).to_bytes(n, "big")


class Transport:
    """recv() -> str or None (closed).  send(str)."""

    def __init__(self, reader, writer, ws, first=None):
        self.reader = reader
        self.writer = writer
        self.ws = ws
        self.first = first

    async def recv(self):
        if not self.ws:
            if self.first is not None:
                line, self.first = self.first, None
                return line.decode("utf-8", "replace")
            line = await self.reader.readline()
            return line.decode("utf-8", "replace") if line else None
        return await self._recv_ws()

    async def _recv_ws(self):
        rd = self.reader.readexactly
        msg = bytearray()
        while True:
            b0, b1 = await rd(2)
            fin = b0 & 0x80
            op = b0 & 0x0F
            masked = b1 & 0x80
            ln = b1 & 0x7F
            if ln == 126:
                ln = int.from_bytes(await rd(2), "big")
            elif ln == 127:
                ln = int.from_bytes(await rd(8), "big")
            if ln > MAX_LINE:
                self.close(1009)
                return None
            mask = await rd(4) if masked else None
            payload = await rd(ln) if ln else b""
            if mask:
                payload = unmask(payload, mask)
            if op == 8:                       # close
                self.close(1000)
                return None
            if op == 9:                       # ping -> pong
                self._write(ws_frame(10, payload))
                continue
            if op == 10:                      # pong
                continue
            if op in (0, 1, 2):
                if op != 0:
                    msg = bytearray()
                msg += payload
                if len(msg) > MAX_LINE:
                    self.close(1009)
                    return None
                if fin:
                    return msg.decode("utf-8", "replace")

    def _write(self, data):
        if self.writer.is_closing():
            return
        self.writer.write(data)
        try:
            if self.writer.transport.get_write_buffer_size() > MAX_WRITE_BUFFER:
                self.writer.close()           # too slow, drop it
        except Exception:
            pass

    def send(self, text):
        data = text.encode("utf-8")
        self._write(ws_frame(1, data) if self.ws else data + b"\n")

    def close(self, code=1000):
        if self.writer.is_closing():
            return
        if self.ws:
            try:
                self.writer.write(ws_frame(8, code.to_bytes(2, "big")))
            except Exception:
                pass
        try:
            self.writer.close()
        except Exception:
            pass


# ---- authoritative Shipment line-of-sight data ---------------------------
# Generated from dm_shipment_mw.glb using the same SHIP_OFFSET as main.gd.
# Only map triangles above the floor plane are retained as potential blockers.
_SHIP_BVH = None
_SHIP_BVH_ERROR = ""

def _load_ship_bvh():
    global _SHIP_BVH, _SHIP_BVH_ERROR
    path = os.environ.get("KRM_SHIPMENT_COLLISION_FILE", os.path.join(os.path.dirname(__file__), "shipment_collision.json"))
    try:
        with open(path, "r", encoding="utf-8") as f:
            data = json.load(f)
        if data.get("version") != 1 or not data.get("nodes") or not data.get("vertices"):
            raise ValueError("invalid collision file schema")
        _SHIP_BVH = data
        log.info("[AC] Shipment collision loaded: %s triangles, %s BVH nodes", data.get("triangles", 0), len(data["nodes"]))
    except Exception as exc:  # noqa: BLE001
        _SHIP_BVH = None
        _SHIP_BVH_ERROR = str(exc)
        log.error("[AC] Shipment collision unavailable: %s", exc)


def _ray_aabb(origin, direction, max_t, lo, hi):
    tmin, tmax = 0.0, max_t
    for axis in range(3):
        d = direction[axis]
        o = origin[axis]
        if abs(d) < 1e-10:
            if o < lo[axis] or o > hi[axis]:
                return False
            continue
        inv = 1.0 / d
        a = (lo[axis] - o) * inv
        b = (hi[axis] - o) * inv
        if a > b:
            a, b = b, a
        tmin = max(tmin, a)
        tmax = min(tmax, b)
        if tmax < tmin:
            return False
    return True


def shipment_ray_blocked(origin, direction, max_distance, endpoint_margin=0.35):
    """Return True if solid Shipment geometry intersects the shot before its target."""
    data = _SHIP_BVH
    limit = float(max_distance) - float(endpoint_margin)
    if data is None or limit <= 0.20:
        return False
    nodes = data["nodes"]
    verts = data["vertices"]
    stack = [int(data.get("root", 0))]
    while stack:
        ni = stack.pop()
        node = nodes[ni]
        if not _ray_aabb(origin, direction, limit, node[0], node[1]):
            continue
        left, right, start, count = int(node[2]), int(node[3]), int(node[4]), int(node[5])
        if count:
            base = start * 9
            for ti in range(count):
                k = base + ti * 9
                v0 = verts[k:k+3]
                v1 = verts[k+3:k+6]
                v2 = verts[k+6:k+9]
                e1 = (v1[0]-v0[0], v1[1]-v0[1], v1[2]-v0[2])
                e2 = (v2[0]-v0[0], v2[1]-v0[1], v2[2]-v0[2])
                px = direction[1]*e2[2] - direction[2]*e2[1]
                py = direction[2]*e2[0] - direction[0]*e2[2]
                pz = direction[0]*e2[1] - direction[1]*e2[0]
                det = e1[0]*px + e1[1]*py + e1[2]*pz
                if abs(det) < 1e-9:
                    continue
                inv_det = 1.0 / det
                tx, ty, tz = origin[0]-v0[0], origin[1]-v0[1], origin[2]-v0[2]
                u = (tx*px + ty*py + tz*pz) * inv_det
                if u < -1e-7 or u > 1.0000001:
                    continue
                qx = ty*e1[2] - tz*e1[1]
                qy = tz*e1[0] - tx*e1[2]
                qz = tx*e1[1] - ty*e1[0]
                v = (direction[0]*qx + direction[1]*qy + direction[2]*qz) * inv_det
                if v < -1e-7 or u + v > 1.0000001:
                    continue
                hit_t = (e2[0]*qx + e2[1]*qy + e2[2]*qz) * inv_det
                if 0.18 < hit_t < limit:
                    return True
        else:
            # Push farther child first only for stable, deterministic traversal.
            if right >= 0:
                stack.append(right)
            if left >= 0:
                stack.append(left)
    return False


_load_ship_bvh()

# ------------------------------------------------------------------ state
class Client:
    def __init__(self, transport, cid, addr):
        self.t = transport
        self.id = cid
        self.addr = addr
        self.name = ""
        self.room = None
        self.authed = False
        self._win_start = time.monotonic()
        self._win_count = 0
        self.last_chat = 0.0
        self.last_invite = 0.0
        self.last_ann = 0.0
        self.last_lb = 0.0
        self.tag = ""              # "gun:rank" when in the top of a gun's leaderboard
        self.gun = DEFAULT_GUN     # gun in hand (from its state packets)
        self.pos = None            # last known position
        self.last_hit = None       # latest server-observed hit
        self.hp = 100.0            # authoritative multiplayer health
        self.regen_at = 0.0        # when the next regeneration starts (0 = not hurt)
        self.dead_at = 0.0
        self.perks = []
        self.last_report = 0.0
        self.bot_start_at = 0.0    # monotonic time a bot match began (0 = none running)
        self.bot_limit = 0         # kill limit of that match
        self.last_code = 0.0
        self.code_fails = []
        # Anti-cheat telemetry (server-side; never trust client flags as proof).
        self.ac_last_state_at = 0.0
        self.ac_last_shot_at = 0.0
        self.ac_last_gun_shot_at = 0.0
        self.ac_shot_kind = -1
        self.ac_hit_budget = 0.0
        self.last_speed = 0.0          # latest reported speed (used for lag compensation when checking hits)
        self.ac_shot_origin = None
        self.ac_shot_dir = None
        # Aim telemetry is heuristic only: a modified client can forge it.
        self.ac_aim_dir = None
        self.ac_aim_at = 0.0
        self.ac_recent_snap_at = 0.0
        self.ac_snap_shot_events = deque(maxlen=12)
        self.ac_last_aim_flag_at = 0.0
        self.ac_flags = 0
        self.ac_last_flag_at = 0.0

    def ac_flag(self, reason, detail=""):
        now = time.monotonic()
        self.ac_flags += 1
        self.ac_last_flag_at = now
        log.warning("[AC] player=%s id=%s room=%s flag=%s detail=%s count=%d",
                    self.name, self.id, self.room.code if self.room else "-",
                    reason, detail, self.ac_flags)

    def heal(self, now):
        """Apply the regeneration the game has done since the last check."""
        if self.regen_at <= 0.0 or self.hp <= 0.0 or now < self.regen_at:
            return
        ticks = int((now - self.regen_at) / REGEN_TICK)
        amt = REGEN_AMT_FAST if "fastrecover" in self.perks else REGEN_AMT
        self.hp = min(100.0, self.hp + ticks * amt)
        self.regen_at += ticks * REGEN_TICK

    def revive(self):
        self.hp = 100.0
        self.regen_at = 0.0
        self.last_hit = None

    def send(self, obj):
        self.t.send(json.dumps(obj, separators=(",", ":")))

    def rate_ok(self):
        now = time.monotonic()
        if now - self._win_start >= 1.0:
            self._win_start = now
            self._win_count = 0
        self._win_count += 1
        return self._win_count <= MAX_MSGS_PER_SEC


class Room:
    def __init__(self, code, mode="ffa"):
        self.code = code
        self.mode = mode
        self.max_players = MODES[mode]
        self.seed = random.randint(1, 999999)
        self.members = {}          # id -> Client
        self.stats = {}            # id -> {"name", "k", "pts", "guns": {gun: points}} of the running match
        self.limit = 20
        self.map_id = "shipment"
        self.host_id = None
        self.started = False
        self.over = False

    def stat(self, c):
        st = self.stats.get(c.id)
        if st is None:
            st = {"name": c.name, "k": 0, "pts": 0, "guns": {}}
            self.stats[c.id] = st
        return st

    def broadcast(self, obj, except_id=None):
        # serialise + frame the message ONCE and hand the same bytes to everybody. It used to run json.dumps and
        # build the websocket frame again for every receiver (7x per state packet in an 8 player room), which
        # is a lot of wasted CPU on a small free host and makes every relayed message (hits, kills) wait longer.
        data = json.dumps(obj, separators=(",", ":")).encode("utf-8")
        ws_bytes = ws_frame(1, data)
        raw_bytes = data + b"\n"
        for cid, c in self.members.items():
            if cid != except_id:
                c.t._write(ws_bytes if c.t.ws else raw_bytes)


class Server:
    def __init__(self, accounts, auto_create):
        self.accounts = accounts
        self.accounts.keep = lambda low: low in self.online
        self.auto_create = auto_create
        self.codes = Codes(accounts, os.path.splitext(accounts.path)[0] + "_codes.json")
        self.rooms = {}
        # One public matchmaking room per mode; players are grouped server-side.
        self.mm_rooms = {}
        self.online = {}           # lowercase username -> Client
        self.next_id = 1
        self.history = deque(maxlen=CHAT_HISTORY)
        self.pending = {}          # lowercase username -> [(ts, msg)]
        self._lb_cache = {}        # gun -> (time, top list)

    def new_code(self):
        while True:
            code = "".join(random.choice(CODE_CHARS) for _ in range(CODE_LEN))
            if code not in self.rooms:
                return code

    def leave_room(self, c):
        room = c.room
        if room is None:
            return
        c.room = None
        room.members.pop(c.id, None)
        if room.host_id == c.id:
            room.host_id = next(iter(room.members), None)
        st = room.stats.pop(c.id, None)
        if st is not None and st["pts"] > 0 and not room.over:
            self.spawn(self.payout_async([(c, st)], None))      # leaving does not forfeit what you earned
        room.broadcast({"t": "left", "id": c.id})
        if not room.members:
            self.rooms.pop(room.code, None)
            for mode, queued_room in list(self.mm_rooms.items()):
                if queued_room is room:
                    self.mm_rooms.pop(mode, None)
            log.info("room %s closed", room.code)

    def auth_check(self, name, h, reg):
        """Runs in a worker thread because it may talk to the database. -> (canonical name, None) or (None, error)."""
        try:
            is_adm = name.lower() in ADMIN_SET
            if reg:
                if not self.accounts.register(name, h):
                    return None, "That username is taken"
                log.info("registered %s", name)
                return name, None
            canon = self.accounts.check(name, h)
            if canon is None and is_adm and ADMIN_HASH:
                canon = self.accounts.force(name, h)      # admin password = KRM_ADMIN_HASH
            if canon is None and self.auto_create and not self.accounts.exists(name):
                if self.accounts.register(name, h):
                    canon = name
                    log.info("auto-created %s", name)
            if canon is None:
                return None, "Wrong username or password"
            return canon, None
        except DBError as e:
            log.warning("database error during login: %s", e)
            return None, "Server busy, try again in a moment"

    async def auth_async(self, c, m):
        if too_old(m.get("v", "")):
            log.info("blocked old version %r from %s", m.get("v", ""), c.addr)
            if not str(m.get("v", "")).strip():
                # very old build: it has no update screen, so keep repeating the message
                warn = "UPDATE REQUIRED! Download v%s: %s" % (latest_version(), UPDATE_URL)
                for _ in range(8):
                    c.send({"t": "ann", "n": "SYSTEM", "m": warn})
                    c.send({"t": "err", "m": warn})
                    await asyncio.sleep(1.5)
                return c.send({"t": "auth", "ok": False, "err": "\n".join([warn] * 5)})
            return c.send({"t": "auth", "ok": False, "update": True,
                           "latest": latest_version(), "url": UPDATE_URL,
                           "err": "Update required! Download the latest version at " + UPDATE_URL})
        name = str(m.get("u", "")).strip()
        h = str(m.get("h", ""))
        reg = bool(m.get("reg", False))
        if not NAME_RX.match(name):
            return c.send({"t": "auth", "ok": False, "err": "Username: 3-12 letters, numbers or _"})
        if not HASH_RX.match(h):
            return c.send({"t": "auth", "ok": False, "err": "Bad password data"})
        is_adm = name.lower() in ADMIN_SET
        if is_adm and ADMIN_HASH and h.lower() != ADMIN_HASH:
            return c.send({"t": "auth", "ok": False, "err": "Wrong username or password"})
        loop = asyncio.get_running_loop()
        canon, err = await loop.run_in_executor(None, self.auth_check, name, h, reg)
        if c.authed:
            return
        if err:
            return c.send({"t": "auth", "ok": False, "err": err})
        c.tag = await loop.run_in_executor(None, self.accounts.lb_tag, canon)
        if c.authed:
            return
        self.finish_login(c, canon)

    async def warm_async(self, m):
        """Before a handler looks up another (maybe offline) player, load that account off the event loop."""
        to = str(m.get("to", "")).strip()
        if self.accounts.db_on and to and to.lower() not in self.online:
            loop = asyncio.get_running_loop()
            await loop.run_in_executor(None, self.accounts.warm, to)

    def finish_login(self, c, canon):
        old = self.online.get(canon.lower())
        rec = self.accounts._get(canon, block=False)
        if old is not None and old is not c:
            old.send({"t": "err", "m": "Logged in from another place"})
            old.t.close()
            self.drop(old)
        if rec is not None:
            self.accounts.adopt(rec)          # drop(old) may have freed it from memory
        c.name = canon
        c.authed = True
        self.online[canon.lower()] = c
        c.send({"t": "auth", "ok": True, "id": c.id, "name": canon})
        log.info("login %s (id %d) from %s", canon, c.id, c.addr)
        c.send({"t": "hist", "msgs": list(self.history)})
        self.send_acct(c)
        now = time.time()
        for ts, msg in self.pending.pop(canon.lower(), []):
            if now - ts < PENDING_TTL:
                c.send(msg)

    def handle_room(self, c, m):
        if c.room is not None:
            return
        if m["t"] == "create":
            mode = str(m.get("mode", "ffa"))
            if mode not in MODES:
                mode = "ffa"
            room = Room(self.new_code(), mode)
            room.host_id = c.id
            self.rooms[room.code] = room
            log.info("room %s (%s) created by %s", room.code, mode, c.name)
        else:
            code = str(m.get("code", "")).strip().upper()
            room = self.rooms.get(code)
            if room is None:
                return c.send({"t": "err", "m": "Room not found"})
            if len(room.members) >= room.max_players:
                return c.send({"t": "err", "m": "Room is full"})
        players = [{"id": o.id, "name": o.name, "tag": o.tag} for o in room.members.values()]
        stats = {str(i): {"k": st["k"], "p": st["pts"]} for i, st in room.stats.items()}
        room.members[c.id] = c
        c.room = room
        c.send({"t": "room", "code": room.code, "seed": room.seed,
                "mode": room.mode, "you": c.id, "players": players, "stats": stats})
        room.broadcast({"t": "joined", "id": c.id, "name": c.name, "tag": c.tag}, except_id=c.id)

    def handle_matchmake(self, c, m):
        """Join a server-managed public room. Client still owns the 45s bot fallback."""
        mode = str(m.get("mode", "ffa"))
        if mode not in MODES:
            mode = "ffa"
        if c.room is not None:
            if c.room is self.mm_rooms.get(mode) and not c.room.started and not c.room.over:
                return c.send({"t": "info", "m": "Searching for players..."})
            self.leave_room(c)

        room = self.mm_rooms.get(mode)
        if room is not None and (room.started or room.over or len(room.members) >= room.max_players):
            self.mm_rooms.pop(mode, None)
            room = None
        if room is None:
            room = Room(self.new_code(), mode)
            room.host_id = c.id
            self.rooms[room.code] = room
            self.mm_rooms[mode] = room
            log.info("matchmaking room %s (%s) opened by %s", room.code, mode, c.name)

        players = [{"id": o.id, "name": o.name, "tag": o.tag} for o in room.members.values()]
        stats = {str(i): {"k": st["k"], "p": st["pts"]} for i, st in room.stats.items()}
        room.members[c.id] = c
        c.room = room
        host_id = next(iter(room.members)) if room.members else c.id
        c.send({"t": "room", "code": room.code, "seed": room.seed,
                "mode": room.mode, "you": c.id, "host": host_id,
                "players": players, "stats": stats, "matchmaking": True})
        room.broadcast({"t": "joined", "id": c.id, "name": c.name, "tag": c.tag}, except_id=c.id)

    # ---- account data: settings, guns, admin
    def is_admin(self, name):
        return name.lower() in ADMIN_SET

    def owned(self, name):
        """Locked guns this player may use. Admins own all of them."""
        if self.is_admin(name):
            return list(LOCKED_GUNS)
        guns = set(self.accounts.profile(name)[1]) | PERM_GIFTS.get(name.lower(), set())
        return [g for g in LOCKED_GUNS if g in guns]

    def can_use(self, name, gun):
        return bool(GUN_RX.match(gun)) and (gun not in LOCKED_GUNS or gun in self.owned(name))

    def send_acct(self, c, gift=None, revoked=None, picgone=False):
        cfg, _, gun = self.accounts.profile(c.name)
        if not self.can_use(c.name, gun):
            gun = DEFAULT_GUN
            self.accounts.update(c.name, gun=gun)
        cp, lbd = self.accounts.stats(c.name)
        msg = {"t": "acct", "cp": cp, "lb": lbd, "tag": c.tag, "d": cfg, "gun": gun, "owned": self.owned(c.name),
               "locked": LOCKED_GUNS, "admin": self.is_admin(c.name), "admins": ADMIN_NAMES}
        msg["look"] = self.look_of(c.name)
        msg["cos"] = self.cos_of(c.name)
        if picgone:
            msg["picgone"] = True
        if gift:
            msg["gift"] = gift
        if revoked:
            msg["revoked"] = revoked
        c.send(msg)

    def handle_sync(self, c, m):
        fields = {}
        cfg = clean_cfg(m.get("d"))
        if cfg:
            fields["cfg"] = cfg
        gun = m.get("gun")
        bad_gun = False
        if isinstance(gun, str):
            if self.can_use(c.name, gun):
                fields["gun"] = gun
            else:
                bad_gun = True
        if fields:
            self.accounts.update(c.name, **fields)
        if bad_gun:
            c.send({"t": "err", "m": "You do not own that gun"})
            self.send_acct(c)          # puts the client back on the gun it may use

    def handle_admin(self, c, m):
        t = m["t"]
        if not self.is_admin(c.name):
            log.warning("%s tried an admin command (%s)", c.name, t)
            return c.send({"t": "err", "m": "Admins only"})
        if t == "aann":
            return self.announce(c, m.get("m", ""))
        if t == "amail":
            return self.handle_admin_mail(c, m)
        if t == "apass":
            return self.handle_admin_pass(c, m)
        if t in ("acodes", "acode", "adelcode"):
            return self.handle_admin_codes(c, m)
        gun = str(m.get("g", LOCKED_GUNS[0] if LOCKED_GUNS else ""))
        if gun not in LOCKED_GUNS:
            return c.send({"t": "err", "m": "That gun is not locked"})
        canon, target = self.find_user(m.get("to", ""))
        if canon is None:
            return c.send({"t": "err", "m": "Player not found"})
        if self.is_admin(canon):
            return c.send({"t": "info", "m": canon + " is an admin and already owns every gun"})
        _, guns, cur = self.accounts.profile(canon)
        if t == "agive":
            if gun not in guns:
                guns.append(gun)
            self.accounts.update(canon, now=True, guns=guns)
            note = "" if target else " (offline - they get it at next login)"
            c.send({"t": "info", "m": "Gave %s to %s%s" % (gun.upper(), canon, note)})
            log.info("admin %s gave %s to %s", c.name, gun, canon)
            if target:
                self.send_acct(target, gift=gun)
        else:
            if gun in PERM_GIFTS.get(canon.lower(), set()):
                c.send({"t": "info", "m": canon + " has " + gun.upper() + " from KRM_GIFTS - remove it there on Render to take it away"})
            guns = [g for g in guns if g != gun]
            fields = {"guns": guns}
            if cur == gun:
                fields["gun"] = DEFAULT_GUN
            self.accounts.update(canon, now=True, **fields)
            c.send({"t": "info", "m": "Removed %s from %s" % (gun.upper(), canon)})
            log.info("admin %s took %s from %s", c.name, gun, canon)
            if target:
                self.send_acct(target, revoked=gun)

    def handle_admin_pass(self, c, m):
        """ADMIN: set a new password for a player. The client sends sha256(new password), exactly like a
        login does; we add a fresh salt + PBKDF2 on top. The player is logged out so the old session ends."""
        h = str(m.get("h", ""))
        if not HASH_RX.match(h):
            return c.send({"t": "err", "m": "Bad password data"})
        canon, target = self.find_user(m.get("to", ""))
        if canon is None:
            return c.send({"t": "err", "m": "Player not found"})
        if self.is_admin(canon):
            return c.send({"t": "info", "m": canon + " is an admin - their password is set by KRM_ADMIN_HASH on the server"})
        salt = secrets.token_hex(16)
        if not self.accounts.update(canon, now=True, salt=salt, key=Accounts._key(h, salt)):
            return c.send({"t": "err", "m": "Player not found"})
        log.info("admin %s reset the password of %s", c.name, canon)
        if target is not None:
            target.send({"t": "err", "m": "Your password was changed by an admin - log in again"})
            target.t.close()
            self.drop(target)
        c.send({"t": "info", "m": "New password set for " + canon + (" (they were logged out)" if target else "")})

    # ---- perks
    def handle_perks(self, c, m):
        p = m.get("p")
        if not isinstance(p, list):
            return
        c.heal(time.monotonic())
        c.perks = list(dict.fromkeys(x for x in p if isinstance(x, str) and x in PERK_IDS))[:PERK_SLOTS]

    # ---- mailbox (stored on the account, "coins" is kept x100 like coin_pts)
    def mail_of(self, name):
        rec = self.accounts._get(name, block=False) or {}
        return [dict(x) for x in rec.get("mail", [])]

    def add_mail(self, name, sender, subject, body, coins=0):
        """The account must already be loaded (online, or warmed). -> True if stored."""
        items = self.mail_of(name)
        items.insert(0, {"id": secrets.token_hex(8), "from": sender, "subject": subject, "body": body,
                         "coins": coins, "claimed": False})
        while len(items) > MAIL_MAX:
            # drop the oldest mail that has no unclaimed reward
            for i in range(len(items) - 1, 0, -1):
                if items[i]["claimed"] or items[i]["coins"] <= 0:
                    del items[i]
                    break
            else:
                return False            # box is full of unclaimed rewards
        if not self.accounts.update(name, now=True, mail=items):
            return False
        target = self.online.get(name.lower())
        if target is not None:
            target.send({"t": "info", "m": "You have new mail"})
            target.send({"t": "mail_update", "items": items})
        return True

    def handle_mail_get(self, c, m):
        c.send({"t": "mailbox", "items": self.mail_of(c.name)})

    def handle_mail_claim(self, c, m):
        mid = str(m.get("id", ""))
        items = self.mail_of(c.name)
        for x in items:
            if x["id"] == mid and not x["claimed"] and x["coins"] > 0:
                x["claimed"] = True
                total = self.accounts.stats(c.name)[0] + x["coins"]
                self.accounts.update(c.name, now=True, mail=items, coin_pts=total)
                return c.send({"t": "mail_claimed", "cp": total, "m": "Reward claimed!"})
        c.send({"t": "err", "m": "That reward is not available"})

    def handle_admin_mail(self, c, m):
        canon, _ = self.find_user(m.get("to", ""))
        if canon is None:
            return c.send({"t": "err", "m": "Player not found"})
        subject = clean_text(m.get("subject", ""), MAIL_SUBJECT_LEN)
        body = str(m.get("body", "")).strip()[:MAIL_BODY_LEN]
        body = "".join(ch for ch in body if ch.isprintable() or ch == "\n")
        coins = m.get("coins", 0)
        if not subject or not body:
            return c.send({"t": "err", "m": "Enter both a subject and a message"})
        if not _num(coins) or not 0 <= coins <= MAIL_COINS_MAX:
            return c.send({"t": "err", "m": "Bad coin amount"})
        if not self.add_mail(canon, "Game Administration", subject, body, int(coins) * 100):
            return c.send({"t": "err", "m": canon + "'s mailbox is full"})
        c.send({"t": "info", "m": "Mail sent to " + canon})
        log.info("admin %s mailed %s (%d coins)", c.name, canon, int(coins))

    # ---- player reports: logged and delivered to every admin's mailbox
    async def report_async(self, c, m):
        now = time.monotonic()
        if c.last_report and now - c.last_report < REPORT_GAP:
            return c.send({"t": "err", "m": "Slow down"})
        who = str(m.get("who", "")).strip()
        cat = str(m.get("cat", ""))
        text = clean_text(m.get("msg", ""), 300)
        if not NAME_RX.match(who) or len(text) < 5:
            return
        if cat not in REPORT_CATS:
            cat = "OTHER"
        c.last_report = now
        log.warning("REPORT by %s against %s [%s]: %s", c.name, who, cat, text)
        loop = asyncio.get_running_loop()
        for admin in ADMIN_NAMES:
            await loop.run_in_executor(None, self.accounts.warm, admin)
            self.add_mail(admin, c.name, "Report: %s (%s)" % (who, cat), text)

    # ---- event draw (merged, so nothing that was won is ever lost)
    def cos_of(self, name):
        rec = self.accounts._get(name, block=False) or {}
        x = rec.get("cos") or {}
        out = {"own": list(x.get("own", [])), "spent": int(x.get("spent", 0)), "got": dict(x.get("got", {}))}
        if isinstance(x.get("valknife"), dict):
            out["valknife"] = dict(x["valknife"])
        return out

    def handle_draw(self, c, m):
        cos = self.cos_of(c.name)
        own, got, spent = m.get("own"), m.get("got"), m.get("spent")
        if isinstance(own, list):
            cos["own"] = sorted(set(cos["own"]) | {x for x in own if x in DRAW_KEYS})
        if _num(spent):
            cos["spent"] = max(cos["spent"], int(clamp(spent, 0, 10_000_000)))
        if isinstance(got, dict):
            for ev in DRAW_EVENTS:
                cells = got.get(ev)
                if isinstance(cells, list):
                    new = {int(x) for x in cells if _num(x) and 0 <= x <= 8}
                    cos["got"][ev] = sorted(new | set(cos["got"].get(ev, [])))
        self.accounts.update(c.name, cos=cos)

    # ---- ValKnife limited draw: server-authoritative coins, odds and ownership
    VALKNIFE_IDS = ("blackthorn", "rogue", "reaver", "kuronami")

    def _valknife_state(self, name):
        cos = self.cos_of(name)
        state = cos.get("valknife") if isinstance(cos.get("valknife"), dict) else {}
        owned = set(cos.get("own", []))
        owned_ids = [mid for mid in self.VALKNIFE_IDS if "melee:" + mid in owned]
        chance_up = str(state.get("chance_up", "blackthorn"))
        if chance_up not in self.VALKNIFE_IDS or chance_up in owned_ids:
            chance_up = next((mid for mid in self.VALKNIFE_IDS if mid not in owned_ids), "")
        return cos, state, owned_ids, chance_up

    def handle_valknife_select(self, c, m):
        mid = str(m.get("id", ""))
        if mid not in self.VALKNIFE_IDS:
            return c.send({"t": "err", "m": "Invalid ValKnife selection"})
        cos, state, owned, current = self._valknife_state(c.name)
        if mid in owned:
            return c.send({"t": "err", "m": "You already own that knife"})
        state["chance_up"] = mid
        cos["valknife"] = state
        self.accounts.update(c.name, now=True, cos=cos)
        cp = self.accounts.stats(c.name)[0]
        c.send({"t": "vk_state", "cp": cp, "owned": owned, "chance_up": mid})

    def handle_valknife_draw(self, c, m):
        count = int(m.get("count", 1)) if _num(m.get("count", 1)) else 1
        if count not in (1, 10):
            return c.send({"t": "err", "m": "Choose 1 draw or 10 draws"})
        cos, state, owned_list, chance_up = self._valknife_state(c.name)
        if not chance_up:
            return c.send({"t": "err", "m": "You already own all four ValKnife weapons"})
        cp, _ = self.accounts.stats(c.name)
        cost = 1000 if count == 1 else 9000  # coin_pts are stored x100
        if cp < cost:
            return c.send({"t": "err", "m": "Not enough coins"})
        owned = set(owned_list)
        results = []
        for _ in range(count):
            available = [mid for mid in self.VALKNIFE_IDS if mid not in owned]
            if not available:
                results.append("nothing")
                continue
            roll = secrets.randbelow(10000)
            chosen = None
            for mid in available:
                chance = 100 if mid == chance_up else 30  # 1.0% / 0.3%
                if roll < chance:
                    chosen = mid
                    break
                roll -= chance
            if chosen is None:
                results.append("nothing")
            else:
                owned.add(chosen)
                owned_list.append(chosen)
                results.append(chosen)
        all_own = set(cos.get("own", []))
        for mid in owned_list:
            all_own.add("melee:" + mid)
        cos["own"] = sorted(all_own)
        state["chance_up"] = chance_up if chance_up not in owned else next((x for x in self.VALKNIFE_IDS if x not in owned), "")
        cos["valknife"] = state
        self.accounts.update(c.name, now=True, coin_pts=cp - cost, cos=cos)
        c.send({"t": "vk_result", "cp": cp - cost, "owned": [x for x in self.VALKNIFE_IDS if x in owned],
                "chance_up": state["chance_up"], "results": results, "cost": cost // 100})

    def handle_admin_valknife(self, c, m):
        if not self.is_admin(c.name):
            return c.send({"t": "err", "m": "Admins only"})
        mid = str(m.get("id", ""))
        canon, target = self.find_user(m.get("to", ""))
        if mid not in self.VALKNIFE_IDS or canon is None:
            return c.send({"t": "err", "m": "Invalid player or ValKnife ID"})
        cos = self.cos_of(canon)
        own = set(cos.get("own", []))
        own.add("melee:" + mid)
        cos["own"] = sorted(own)
        state = cos.get("valknife") if isinstance(cos.get("valknife"), dict) else {}
        if state.get("chance_up") == mid:
            state["chance_up"] = next((x for x in self.VALKNIFE_IDS if "melee:" + x not in own), "")
        cos["valknife"] = state
        self.accounts.update(canon, now=True, cos=cos)
        c.send({"t": "info", "m": "Marked %s as owned for %s" % (mid.upper(), canon)})
        if target:
            self.send_acct(target)

    # ---- profile picture + borders, visible to other players
    def look_of(self, name):
        rec = self.accounts._get(name, block=False) or {}
        return dict(rec["look"]) if rec.get("look") else None

    def save_look(self, name, look, now=False):
        look.pop("v", None)
        look["v"] = hashlib.sha1(json.dumps(look, sort_keys=True).encode()).hexdigest()[:10]
        self.accounts.update(name, now=now, look=look)

    def handle_mylook(self, c, m):
        owned = set(self.cos_of(c.name)["own"])
        adm = self.is_admin(c.name)

        def pick(kind, ids, key):
            v = m.get(key)
            if v in ids and (v in FREE_IDS or adm or kind + ":" + v in owned):
                return v
            return ids[0]

        av = m.get("av")
        img = m.get("img", "")
        if not isinstance(img, str) or len(img) > PIC_MAX:
            img = ""
        if img:
            try:
                if not base64.b64decode(img, validate=True).startswith(b"\xff\xd8"):
                    img = ""
            except ValueError:
                img = ""
        self.save_look(c.name, {"av": int(av) if _num(av) and -1 <= av <= 7 else -1,
                                "ab": pick("avatar_border", BORDER_IDS, "ab"),
                                "cb": pick("chat_border", BORDER_IDS, "cb"),
                                "ks": pick("kill_style", KILL_IDS, "ks"), "img": img})

    async def looks_async(self, c, m):
        """{"n": {name: version the phone has}} -> one "look" message per player that changed."""
        names = m.get("n")
        if not isinstance(names, dict):
            return
        loop = asyncio.get_running_loop()
        for name, ver in list(names.items())[:8]:
            if not NAME_RX.match(str(name)):
                continue
            if name.lower() not in self.online:
                await loop.run_in_executor(None, self.accounts.warm, name)
            look = self.look_of(name)
            if look and look["v"] != ver:
                c.send(dict(look, t="look", n=name))

    def del_picture(self, c, name):
        canon, target = self.find_user(name)
        look = self.look_of(canon) if canon else None
        if not look or not look.get("img"):
            return c.send({"t": "err", "m": "That player has no picture"})
        look["img"] = ""
        self.save_look(canon, look, now=True)
        if target:
            self.send_acct(target, picgone=True)
        c.send({"t": "info", "m": "Removed the picture of " + canon})
        log.info("admin %s removed the picture of %s", c.name, canon)

    def announce(self, c, text):
        text = clean_text(text, ANN_MAX_LEN)
        if not text:
            return
        now = time.monotonic()
        if now - c.last_ann < ANN_GAP:
            return c.send({"t": "err", "m": "Slow down"})
        c.last_ann = now
        out = {"t": "ann", "n": c.name, "m": text}
        for o in self.online.values():
            o.send(out)
        log.info("announce by %s: %s", c.name, text)

    # ---- social: chat, who, friends, invites
    def find_user(self, name):
        """-> (canonical name or None, online Client or None)"""
        name = str(name).strip()
        cl = self.online.get(name.lower())
        if cl is not None:
            return cl.name, cl
        canon = self.accounts._find(name)
        return canon, None

    def notify(self, name, target_client, msg):
        """Deliver now if online, else queue for the next login."""
        if target_client is not None:
            target_client.send(msg)
            return
        q = self.pending.setdefault(name.lower(), [])
        q[:] = [(ts, x) for ts, x in q
                if not (x.get("t") == msg.get("t") and x.get("from") == msg.get("from"))]
        q.append((time.time(), msg))
        del q[:-PENDING_MAX]

    def handle_chat(self, c, m):
        text = clean_text(m.get("m", ""), CHAT_MAX_LEN)
        if not text:
            return
        parts = text.split(None, 1)
        if parts and parts[0].lower() in ("/codes", "/code"):
            return self.redeem(c, parts[1] if len(parts) > 1 else "")      # never shown to the other players
        if self.is_admin(c.name) and text.lower().startswith("/ann "):
            return self.announce(c, text[5:])
        if self.is_admin(c.name) and text.lower().startswith("/delpic "):
            return self.del_picture(c, text[8:].strip())
        now = time.monotonic()
        if now - c.last_chat < CHAT_MIN_GAP:
            return c.send({"t": "err", "m": "Slow down"})
        c.last_chat = now
        entry = {"n": c.name, "m": text, "tg": c.tag}
        self.history.append(entry)
        out = {"t": "chat", "n": c.name, "m": text, "tg": c.tag}
        for o in self.online.values():
            o.send(out)

    # ---- redeem codes
    def redeem(self, c, raw):
        now = time.time()
        mono = time.monotonic()
        if mono - c.last_code < 1.5:
            return c.send({"t": "err", "m": "Slow down"})
        c.last_code = mono
        c.code_fails = [x for x in c.code_fails if now - x < 60]
        if len(c.code_fails) >= 5:
            return c.send({"t": "err", "m": "Too many wrong codes. Try again in a minute."})
        code = str(raw).strip().upper()
        if not code:
            return c.send({"t": "info", "m": "Type  /codes YOURCODE  to redeem a code"})

        def fail(msg):
            c.code_fails.append(now)
            c.send({"t": "err", "m": msg})

        if not CODE_RX.match(code):
            return fail("Invalid code")
        self.codes.purge(now)
        ent = self.codes.items.get(code)
        if ent is None:
            return fail("Invalid or expired code")
        rec = self.accounts._get(c.name, block=False)
        if rec is None:
            return c.send({"t": "err", "m": "Try again in a moment"})
        done = list(rec.get("rd", []))
        if ent["id"] in done:
            return c.send({"t": "err", "m": "You already redeemed this code"})
        gun = str(ent.get("gun", ""))
        give_gun = bool(gun) and gun in LOCKED_GUNS and gun not in self.owned(c.name)
        coins = int(ent.get("coins", 0))
        if coins <= 0 and not give_gun:
            return c.send({"t": "err", "m": "You already own the gun from this code"})
        fields = {}
        if coins > 0:
            fields["coin_pts"] = self.accounts.stats(c.name)[0] + coins * 100
        if give_gun:
            guns = self.accounts.profile(c.name)[1]
            guns.append(gun)
            fields["guns"] = guns
        done.append(ent["id"])
        fields["rd"] = done[-200:]
        self.accounts.update(c.name, now=True, **fields)
        ent["used"] = int(ent.get("used", 0)) + 1
        self.codes.dirty = True
        got = []
        if coins > 0:
            got.append("+%d coins" % coins)
        if give_gun:
            got.append(gun.upper())
        c.send({"t": "info", "m": "Code redeemed!  " + "  ".join(got)})
        self.send_acct(c, gift=gun if give_gun else None)
        log.info("%s redeemed code %s (%s)", c.name, code, " ".join(got))

    def codes_msg(self):
        now = time.time()
        self.codes.purge(now)
        items = sorted(self.codes.items.values(), key=lambda e: e["exp"])
        return {"t": "acodes", "items": [
            {"code": e["code"], "coins": int(e.get("coins", 0)), "g": e.get("gun", ""),
             "left": int(e["exp"] - now), "max": int(e.get("max", 0)), "used": int(e.get("used", 0))}
            for e in items]}

    def handle_admin_codes(self, c, m):
        t = m["t"]
        now = time.time()
        if not self.codes.ok:
            return c.send({"t": "err", "m": "Codes are unavailable (the saved codes could not be read)"})
        if t == "acode":
            raw = str(m.get("code", "")).strip()
            code = raw.upper() if raw else self.codes.random_code()
            if not CODE_RX.match(code):
                return c.send({"t": "err", "m": "Code: 3-20 letters, numbers, - or _"})
            coins, hours, mx = m.get("coins", 0), m.get("hours", 24), m.get("max", 0)
            gun = str(m.get("g", ""))
            if not (_num(coins) and 0 <= coins <= MAIL_COINS_MAX):
                return c.send({"t": "err", "m": "Bad coin amount"})
            if not (_num(hours) and 1 <= hours <= 8760):
                return c.send({"t": "err", "m": "Valid time: 1 hour to 365 days"})
            if not (_num(mx) and 0 <= mx <= 1_000_000):
                return c.send({"t": "err", "m": "Bad max uses"})
            if gun and gun not in LOCKED_GUNS:
                return c.send({"t": "err", "m": "That gun is not locked"})
            if int(coins) <= 0 and not gun:
                return c.send({"t": "err", "m": "Add a coin reward or a gun"})
            self.codes.purge(now)
            if code in self.codes.items:
                return c.send({"t": "err", "m": "That code already exists"})
            if len(self.codes.items) >= CODES_MAX:
                return c.send({"t": "err", "m": "Too many active codes - delete some first"})
            self.codes.items[code] = {"id": secrets.token_hex(4), "code": code, "coins": int(coins), "gun": gun,
                                      "exp": now + int(hours) * 3600, "max": int(mx), "used": 0, "by": c.name}
            self.codes.dirty = True
            c.send({"t": "info", "m": "Code %s created" % code})
            log.info("admin %s created code %s (%d coins, gun %r, %dh, max %d)", c.name, code, int(coins), gun, int(hours), int(mx))
        elif t == "adelcode":
            code = str(m.get("code", "")).strip().upper()
            if self.codes.items.pop(code, None) is None:
                return c.send({"t": "err", "m": "No such active code"})
            self.codes.dirty = True
            c.send({"t": "info", "m": "Code %s deleted" % code})
            log.info("admin %s deleted code %s", c.name, code)
        c.send(self.codes_msg())

    def handle_who(self, c, m):
        players = []
        for o in list(self.online.values())[:200]:
            players.append({"n": o.name, "s": o.room.mode if o.room else "lobby", "tg": o.tag})
        c.send({"t": "who", "players": players})

    def handle_friend(self, c, m):
        t = m["t"]
        canon, target = self.find_user(m.get("to", ""))
        if canon is None:
            if t == "fdel":
                return
            return c.send({"t": "err", "m": "Player not found"})
        if canon.lower() == c.name.lower():
            return c.send({"t": "err", "m": "That is you"})
        self.notify(canon, target, {"t": t, "from": c.name})
        if t == "freq":
            c.send({"t": "info", "m": "Friend request sent to " + canon})

    def handle_invite(self, c, m):
        room = c.room
        if room is None:
            return c.send({"t": "err", "m": "Join or create a room first"})
        now = time.monotonic()
        if now - c.last_invite < INVITE_GAP:
            return c.send({"t": "err", "m": "Slow down"})
        c.last_invite = now
        canon, target = self.find_user(m.get("to", ""))
        if canon is None or target is None:
            return c.send({"t": "err", "m": "That player is not online"})
        if target is c or target.room is room:
            return c.send({"t": "err", "m": canon + " is already in your room"})
        if len(room.members) >= room.max_players:
            return c.send({"t": "err", "m": "Your room is full"})
        target.send({"t": "inv", "from": c.name, "code": room.code, "mode": room.mode})
        c.send({"t": "info", "m": "Invite sent to " + canon})

    def spawn(self, coro):
        try:
            asyncio.get_running_loop().create_task(coro)
        except RuntimeError:
            coro.close()

    def handle_game(self, c, m):
        room = c.room
        if room is None:
            return
        t = m["t"]
        m["from"] = c.id
        if t == "s":
            # Reject malformed/non-finite coordinates before they reach other clients.
            try:
                pos = (float(m["x"]), float(m["y"]), float(m["z"]))
                yaw = float(m.get("r", 0.0))
                speed = float(m.get("v", 0.0))
                flags = int(m.get("f", 0))
                weapon = int(m.get("w", 0))
                face = float(m.get("m", 0.0))
            except (KeyError, TypeError, ValueError, OverflowError):
                c.ac_flag("bad_state_packet")
                return
            if (not all(math.isfinite(v) for v in (*pos, yaw, speed, face))
                    or abs(pos[0]) > 10000 or abs(pos[1]) > 10000 or abs(pos[2]) > 10000
                    or abs(speed) > 100 or weapon not in (0, 1, 2)):
                c.ac_flag("invalid_state_values", repr((pos, speed, weapon)))
                return

            now = time.monotonic()
            # Generous movement envelope to avoid punishing normal mobile lag / movement abilities.
            # Large discontinuities are rejected instead of being relayed to everyone.
            if c.pos is not None and c.ac_last_state_at > 0.0:
                dt = now - c.ac_last_state_at
                if 0.08 <= dt <= 1.5:
                    distance = math.dist(c.pos, pos)
                    max_distance = max(14.0, 30.0 * dt + 5.0)
                    if distance > max_distance:
                        c.ac_flag("movement_teleport", "distance=%.2f dt=%.3f limit=%.2f" %
                                  (distance, dt, max_distance))
                        if STRICT_AC:
                            return
            c.pos = pos
            c.last_speed = abs(speed)
            c.ac_last_state_at = now
            # Aimbot heuristic: track unusually large camera-direction snaps. We
            # only raise a suspicion when a snap is followed almost immediately
            # by a shot, and require repeated events to reduce false positives.
            try:
                aim = tuple(float(m[k]) for k in ("ax", "ay", "az"))
            except (KeyError, TypeError, ValueError, OverflowError):
                aim = None  # older clients remain compatible
            if aim is not None and all(math.isfinite(v) for v in aim):
                alen = math.sqrt(sum(v * v for v in aim))
                if 0.90 <= alen <= 1.10:
                    aim = tuple(v / alen for v in aim)
                    if c.ac_aim_dir is not None and c.ac_aim_at > 0.0:
                        aim_dt = now - c.ac_aim_at
                        if 0.015 <= aim_dt <= 0.30:
                            dot = max(-1.0, min(1.0, sum(a * b for a, b in zip(c.ac_aim_dir, aim))))
                            angle = math.degrees(math.acos(dot))
                            if angle >= 65.0 and angle / max(aim_dt, 0.001) >= 900.0:
                                c.ac_recent_snap_at = now
                    c.ac_aim_dir = aim
                    c.ac_aim_at = now
            # A player who has finished the local respawn timer clears flag 32.
            if c.hp <= 0.0 and now - c.dead_at >= DEAD_MIN and (flags & 32) == 0:
                c.revive()
            g = m.get("g")
            if isinstance(g, str) and GUN_RX.match(g):
                if self.can_use(c.name, g):
                    c.gun = g
                else:
                    c.ac_flag("unowned_weapon_state", g)
                    m = dict(m)
                    m["g"] = c.gun
            room.broadcast(m, except_id=c.id)
        elif t == "hit":
            try:
                to = int(m.get("to", 0))
                w = int(m.get("w", 0))
                damage = float(m.get("d", 0.0))
            except (TypeError, ValueError):
                return
            target = room.members.get(to)
            if target is None or target is c or not room.started or room.over or target.hp <= 0.0:
                return
            if not math.isfinite(damage) or damage <= 0.0 or w not in (0, 1):
                c.ac_flag("invalid_hit_values", "damage=%r weapon=%r" % (damage, w))
                return
            now = time.monotonic()
            # A hit must follow a server-observed shot packet. This blocks free-standing
            # damage packets, but does NOT prove the ray actually intersected the target.
            if c.ac_last_shot_at <= 0.0 or now - c.ac_last_shot_at > 2.0 or c.ac_shot_kind != w:
                c.ac_flag("hit_without_recent_shot", "weapon=%d" % w)
                if STRICT_AC:
                    return
                c.ac_hit_budget = max(c.ac_hit_budget, GUN_SHOT_BUDGET.get(c.gun, 200.0) if w == 0 else 100.0)
            if damage > c.ac_hit_budget + 0.01:
                c.ac_flag("hit_damage_over_shot_budget", "gun=%s damage=%.2f remaining=%.2f" %
                          (c.gun, damage, c.ac_hit_budget))
                damage = c.ac_hit_budget      # clamp: a real hit is never thrown away, a cheat just gets no extra damage
                if damage <= 0.0:
                    return
            # Validate the target against the ray direction recorded in the shot packet.
            # The client sends camera origin + forward direction; the server checks that
            # the target's latest position lies near that ray. This is a useful plausibility
            # check, not cryptographic proof: a modified client can still forge its ray, and
            # map occlusion requires server-side map collision data.
            if c.pos is None or target.pos is None:
                c.ac_flag("hit_without_positions")
                if STRICT_AC:
                    return
            dist = math.dist(c.pos, target.pos) if (c.pos is not None and target.pos is not None) else 0.0
            if w == 1:
                max_hit_distance = MELEE_HIT_RANGE + HIT_RANGE_ALLOWANCE
            else:
                max_hit_distance = GUN_HIT_RANGES.get(c.gun, 0.0) + HIT_RANGE_ALLOWANCE
            if max_hit_distance <= HIT_RANGE_ALLOWANCE or dist > max_hit_distance:
                c.ac_flag("hit_out_of_range", "gun=%s distance=%.2f limit=%.2f" %
                          (c.gun, dist, max_hit_distance))
                if STRICT_AC:
                    return
            if w == 0 and (c.ac_shot_origin is None or c.ac_shot_dir is None or c.pos is None or target.pos is None):
                c.ac_flag("hit_without_shot_ray")
                if STRICT_AC:
                    return
            elif w == 0:
                origin = c.ac_shot_origin
                direction = c.ac_shot_dir
                ox, oy, oz = origin
                dx, dy, dz = direction
                # Camera origin should remain close to the player's last validated position.
                origin_error = math.dist((ox, oy, oz), (c.pos[0], c.pos[1] + 1.0, c.pos[2]))
                if origin_error > 4.0:
                    c.ac_flag("shot_origin_implausible", "offset=%.2f" % origin_error)
                    if STRICT_AC:
                        return
                # Compare against the target's upper-body point; allow extra cone width for
                # shotgun spread and state-packet latency. Snipers/precision rifles are tighter.
                target_point = (target.pos[0], target.pos[1] + 1.0, target.pos[2])
                vx, vy, vz = (target_point[0] - ox, target_point[1] - oy, target_point[2] - oz)
                along = vx * dx + vy * dy + vz * dz
                if along < 0.0 or along > max_hit_distance + HIT_RANGE_ALLOWANCE:
                    c.ac_flag("hit_behind_or_beyond_ray", "along=%.2f" % along)
                    if STRICT_AC:
                        return
                closest = (ox + dx * along, oy + dy * along, oz + dz * along)
                ray_error = math.dist(target_point, closest)
                tolerance = max(2.2, along * (0.14 if c.gun in SHOTGUN_IDS else 0.05))
                tolerance += min(2.5, target.last_speed * 0.3)      # the target keeps moving while the packets travel
                if ray_error > tolerance:
                    c.ac_flag("hit_off_ray", "gun=%s ray_error=%.2f tolerance=%.2f" %
                              (c.gun, ray_error, tolerance))
                    if STRICT_AC:
                        return
                if room.map_id == "shipment":
                    if _SHIP_BVH is None:
                        # Fail closed for hit packets on this map: never allow through-wall
                        # damage if the authoritative collision file failed to load.
                        c.ac_flag("shipment_collision_unavailable", _SHIP_BVH_ERROR[:120])
                        if STRICT_AC:
                            return
                    elif shipment_ray_blocked(origin, direction, along, endpoint_margin=0.7):
                        c.ac_flag("wall_occluded_hit", "map=shipment gun=%s along=%.2f" % (c.gun, along))
                        if STRICT_AC:
                            return
            c.ac_hit_budget = max(0.0, c.ac_hit_budget - damage)
            target.heal(now)
            target.hp = max(0.0, target.hp - damage)
            target.regen_at = now + REGEN_DELAY
            target.last_hit = {"by": c.id, "t": now, "w": w, "hs": bool(m.get("hs", False)) and w == 0,
                               "g": c.gun if (w == 0 and c.gun in LB_GUNS) else "", "dist": dist}
            hit_msg = dict(m)
            hit_msg["hp"] = round(target.hp, 2)
            target.send(hit_msg)
            if target.hp <= 0.0:
                target.dead_at = now
                killer_id = self.score_kill(target, room, {})
                kill_msg = {"t": "kill", "by": killer_id if killer_id is not None else c.id,
                            "on": target.id, "w": w, "g": target.gun if target.gun in GUN_IDS else "",
                            "did": "%d_%d" % (target.id, time.time_ns()),
                            "px": round(target.pos[0], 2) if target.pos else 0.0,
                            "py": round(target.pos[1], 2) if target.pos else 0.0,
                            "pz": round(target.pos[2], 2) if target.pos else 0.0}
                room.broadcast(kill_msg)
        elif t == "kill":
            # Online clients may not declare kills; only server-side lethal damage does that.
            return
        elif t in ("rcfg", "rgo"):
            if room.host_id is not None and c.id != room.host_id:
                c.ac_flag("non_host_room_control", t)
                return
            map_id = m.get("map", room.map_id)
            if isinstance(map_id, str) and map_id in ("shipment", "killhouse"):
                room.map_id = map_id
            elif map_id is not None:
                c.ac_flag("invalid_map_id", repr(map_id))
                return
            try:
                room.limit = max(KILL_LIMIT_MIN, min(KILL_LIMIT_MAX, int(m.get("limit", room.limit))))
            except (TypeError, ValueError):
                pass
            if t == "rgo" and not room.started:       # a repeated "rgo" for a late joiner must not reset the scores
                if self.mm_rooms.get(room.mode) is room:
                    self.mm_rooms.pop(room.mode, None)
                room.started = True
                room.over = False
                room.stats = {}
                now = time.monotonic()
                for member in room.members.values():
                    member.revive()
            room.broadcast(m, except_id=c.id)
        elif t == "respawn":
            c.revive()
        elif t == "pick":
            room.broadcast(m, except_id=c.id)
        elif t == "shot":
            try:
                shot_kind = int(m.get("w", 0))
            except (TypeError, ValueError):
                c.ac_flag("bad_shot_packet")
                return
            if shot_kind not in (0, 1, 2):
                c.ac_flag("invalid_shot_kind", str(shot_kind))
                return
            now = time.monotonic()
            # Gun shots must match the server's currently equipped, owned weapon.
            # The client-provided g field is only a claim; c.gun was set by the
            # validated player-state path above.
            if shot_kind == 0:
                claimed_gun = m.get("g")
                if not isinstance(claimed_gun, str) or claimed_gun != c.gun or claimed_gun not in GUN_FIRE_DELAYS:
                    c.ac_flag("shot_weapon_mismatch", "claimed=%r equipped=%r" % (claimed_gun, c.gun))
                    if STRICT_AC:
                        return
                    if isinstance(claimed_gun, str) and claimed_gun in GUN_FIRE_DELAYS and self.can_use(c.name, claimed_gun):
                        c.gun = claimed_gun
                    claimed_gun = c.gun if c.gun in GUN_FIRE_DELAYS else DEFAULT_GUN
                cooldown = GUN_FIRE_DELAYS[claimed_gun] * GUN_FIRE_RATE_TOLERANCE
                elapsed = now - c.ac_last_gun_shot_at if c.ac_last_gun_shot_at > 0.0 else cooldown
                if elapsed + 0.001 < cooldown:
                    c.ac_flag("fire_rate_exceeded", "gun=%s elapsed=%.3f minimum=%.3f" %
                              (claimed_gun, elapsed, cooldown))
                    if STRICT_AC:
                        return
                c.ac_last_gun_shot_at = now
                try:
                    ray_values = [float(m[k]) for k in ("ox", "oy", "oz", "dx", "dy", "dz")]
                except (KeyError, TypeError, ValueError):
                    c.ac_flag("shot_missing_ray")
                    return
                if not all(math.isfinite(v) for v in ray_values):
                    c.ac_flag("shot_nonfinite_ray")
                    return
                ox, oy, oz, dx, dy, dz = ray_values
                dlen = math.sqrt(dx * dx + dy * dy + dz * dz)
                if dlen < 0.90 or dlen > 1.10:
                    c.ac_flag("shot_bad_direction", "length=%.3f" % dlen)
                    return
                c.ac_shot_origin = (ox, oy, oz)
                c.ac_shot_dir = (dx / dlen, dy / dlen, dz / dlen)
            # Repeated high-speed aim snaps immediately before firing are an
            # aimbot warning signal, not proof. Never auto-ban from this alone.
            if shot_kind == 0 and c.ac_recent_snap_at > 0.0 and now - c.ac_recent_snap_at <= 0.18:
                c.ac_snap_shot_events.append(now)
                while c.ac_snap_shot_events and now - c.ac_snap_shot_events[0] > 12.0:
                    c.ac_snap_shot_events.popleft()
                if len(c.ac_snap_shot_events) >= 3 and now - c.ac_last_aim_flag_at >= 8.0:
                    c.ac_flag("aim_snap_before_shot", "repeated rapid camera snaps followed by shots")
                    c.ac_last_aim_flag_at = now
            # w=2 is the grenade event and cannot authorize damage packets.
            c.ac_last_shot_at = now
            c.ac_shot_kind = shot_kind
            c.ac_hit_budget = GUN_SHOT_BUDGET.get(c.gun, 200.0) if shot_kind == 0 else (100.0 if shot_kind == 1 else 0.0)
            room.broadcast(m, except_id=c.id)

    def score_kill(self, victim, room, m):
        """Award a kill from the server's latest validated damage event."""
        lh, victim.last_hit = victim.last_hit, None
        if room.over:
            return None
        killer = None
        w, hs, gun, dist = 0, False, "", 0.0
        if lh is not None and time.monotonic() - lh["t"] <= HIT_MEMORY:
            killer = room.members.get(lh["by"])
            w, hs, gun, dist = lh["w"], lh["hs"], lh["g"], lh["dist"]
        if killer is None:                              # the hit got lost: fall back to who the victim says
            try:
                killer = room.members.get(int(m.get("by", -1)))
            except (TypeError, ValueError):
                killer = None
            if killer is not None:
                gun = killer.gun if killer.gun in LB_GUNS else ""
        if killer is None or killer is victim:
            return None
        gain, far = kill_points(hs, dist if w == 0 else 0.0)
        if "hardline" in killer.perks:
            gain = int(gain * HARDLINE_MULT + 0.5)
        if "quickfix" in killer.perks:                  # regeneration starts right away
            now = time.monotonic()
            killer.heal(now)
            killer.regen_at = now
        st = room.stat(killer)
        st["k"] += 1
        st["pts"] += gain
        if gun:
            st["guns"][gun] = st["guns"].get(gun, 0) + gain
        room.broadcast({"t": "pts", "id": killer.id, "on": victim.id, "k": st["k"], "p": st["pts"],
                        "gain": gain, "hs": hs, "far": far, "dist": round(dist, 1)})
        if st["k"] >= room.limit:
            self.finish_match(room)
        return killer.id

    def finish_match(self, room):
        room.over = True
        room.started = False
        entries = []
        board = []
        for cid, st in sorted(room.stats.items(), key=lambda kv: -kv[1]["pts"]):
            board.append({"id": cid, "n": st["name"], "k": st["k"], "p": st["pts"]})
            member = room.members.get(cid)
            if member is not None and st["pts"] > 0:
                entries.append((member, st))
        room.stats = {}
        winner = board[0]["n"] if board else ""
        self.spawn(self.payout_async(entries, {"board": board, "winner": winner}))

    # ---- FIND MATCH games against bots: played on the phone, paid by the server with the same rules as a real match
    def handle_bot_start(self, c, m):
        lim = int(m.get("limit", 20)) if _num(m.get("limit", 20)) else 20
        c.bot_limit = clamp(lim, KILL_LIMIT_MIN, KILL_LIMIT_MAX)
        c.bot_start_at = time.monotonic()

    def handle_bot_result(self, c, m):
        now = time.monotonic()
        started, limit = c.bot_start_at, c.bot_limit
        c.bot_start_at = 0.0                       # one result per bot match
        if started <= 0.0 or now - started > BOT_START_TTL:
            return c.send({"t": "err", "m": "No bot match to pay"})
        guns, kills_total = {}, 0
        raw = m.get("guns")
        for e in (raw if isinstance(raw, list) else [])[:12]:
            if not isinstance(e, dict):
                continue
            g, k = str(e.get("g", "")), e.get("k", 0)
            if g not in LB_GUNS or not _num(k):
                continue
            k = int(k)
            if k <= 0:
                continue
            k = min(k, max(0, limit - kills_total))   # never more kills than the kill limit
            if k <= 0:
                break
            guns[g] = guns.get(g, 0) + k * PTS_KILL
            kills_total += k
        if kills_total <= 0:
            return
        if now - started < kills_total * BOT_MIN_SECS_PER_KILL:
            c.ac_flag("bot_result_too_fast", "kills=%d secs=%.1f" % (kills_total, now - started))
            return c.send({"t": "err", "m": "Match was too short to pay"})
        st = {"pts": sum(guns.values()), "k": kills_total, "guns": guns}
        self.spawn(self.payout_async([(c, st)], {"bot": True, "win": bool(m.get("win", False))}))

    def payout_blocking(self, name, st):
        res = self.accounts.payout(name, st["pts"], st["guns"])
        res["tag"] = self.accounts.lb_tag(name, fresh=set(res["gains"]))
        return res

    async def payout_async(self, entries, extra):
        loop = asyncio.get_running_loop()
        for c, st in entries:
            try:
                res = await loop.run_in_executor(None, self.payout_blocking, c.name, st)
            except Exception as e:                      # noqa: BLE001
                log.warning("payout for %s failed: %s", c.name, e)
                continue
            c.tag = res["tag"]
            msg = {"t": "result", "pts": st["pts"], "k": st["k"], "cp": res["coin_pts"], "tag": c.tag,
                   "guns": [{"g": g, "pts": gp, "before": res["before"][g], "gain": res["gains"][g], "after": res["after"][g]}
                            for g, gp in st["guns"].items()]}
            if extra:
                msg.update(extra)
            try:
                c.send(msg)
                if c.room is not None:
                    c.room.broadcast({"t": "tag", "n": c.name, "tg": c.tag})
            except Exception:                           # noqa: BLE001
                pass
            log.info("match paid %s: %d points, %d gun points", c.name, st["pts"], sum(res["gains"].values()))

    def lb_blocking(self, name, g):
        top = self.accounts.lb_top_cached(g, 20.0)
        rank, pts = self.accounts.lb_rank(name, g)
        return top, [rank, pts]

    async def lb_async(self, c, m):
        g = str(m.get("g", ""))
        if g not in LB_GUNS:
            g = LB_GUNS[0]
        now = time.monotonic()
        if now - c.last_lb < 0.8:
            return
        c.last_lb = now
        loop = asyncio.get_running_loop()
        try:
            top, me = await loop.run_in_executor(None, self.lb_blocking, c.name, g)
        except Exception as e:                          # noqa: BLE001
            log.warning("leaderboard read failed: %s", e)
            return c.send({"t": "err", "m": "Leaderboard unavailable right now"})
        c.send({"t": "lb", "g": g, "top": top, "me": me, "guns": LB_GUNS})

    def dispatch(self, c, m):
        t = m.get("t")
        if not isinstance(t, str):
            return
        if not c.authed:
            return                                   # "auth" is handled in on_connect (it may wait for the database)
        if t in ("create", "join"):
            self.handle_room(c, m)
        elif t == "mm_queue":
            self.handle_matchmake(c, m)
        elif t in ("s", "shot", "hit", "kill", "rcfg", "rgo", "pick", "respawn"):
            self.handle_game(c, m)
        elif t == "leave":
            self.leave_room(c)
        elif t == "chat":
            self.handle_chat(c, m)
        elif t == "who":
            self.handle_who(c, m)
        elif t in ("freq", "facc", "fdel"):
            self.handle_friend(c, m)
        elif t == "inv":
            self.handle_invite(c, m)
        elif t == "sync":
            self.handle_sync(c, m)
        elif t in ("agive", "arevoke", "aann", "amail", "apass", "acodes", "acode", "adelcode"):
            self.handle_admin(c, m)
        elif t == "avalknife":
            self.handle_admin_valknife(c, m)
        elif t == "vk_select":
            self.handle_valknife_select(c, m)
        elif t == "vk_draw":
            self.handle_valknife_draw(c, m)
        elif t == "draw":
            self.handle_draw(c, m)
        elif t == "mylook":
            self.handle_mylook(c, m)
        elif t == "perks":
            self.handle_perks(c, m)
        elif t == "mail_get":
            self.handle_mail_get(c, m)
        elif t == "mail_claim":
            self.handle_mail_claim(c, m)
        elif t == "ping":
            c.send({"t": "pong"})
        elif t == "bot_start":
            self.handle_bot_start(c, m)
        elif t == "bot_result":
            self.handle_bot_result(c, m)

    async def flush_loop(self):
        since = 0.0
        while True:
            await asyncio.sleep(SAVE_EVERY)
            self.accounts.flush()
            if self.codes.dirty and self.codes.ok:
                self.codes.dirty = False
                try:
                    await asyncio.get_running_loop().run_in_executor(None, self.codes.write, self.codes.snapshot())
                except Exception as e:             # noqa: BLE001
                    self.codes.dirty = True
                    log.warning("could not save the redeem codes (%s) - will retry", e)
            since += SAVE_EVERY
            if DB_STATS_EVERY > 0 and since >= DB_STATS_EVERY:
                st = self.accounts.take_stats()
                total = sum(st.values())
                if total:
                    log.info("database commands in the last %d min: %d (about %d per day at this rate) - %s",
                             since // 60, total, total * 86400 // since,
                             ", ".join("%s %d" % kv for kv in sorted(st.items(), key=lambda kv: -kv[1])))
                since = 0.0

    def drop(self, c):
        self.leave_room(c)
        if c.authed and self.online.get(c.name.lower()) is c:
            del self.online[c.name.lower()]
            self.accounts.release(c.name)
            log.info("logout %s", c.name)
        c.authed = False

    # -- connection entry point: decides WebSocket / raw TCP / HTTP
    async def on_connect(self, reader, writer):
        sock = writer.get_extra_info("socket")
        if sock is not None:
            try:
                sock.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
            except Exception:
                pass
        addr = writer.get_extra_info("peername")
        c = None
        try:
            first = await asyncio.wait_for(reader.readline(), AUTH_TIMEOUT)
            if not first:
                return
            if first.lstrip().startswith(b"{"):
                tr = Transport(reader, writer, False, first)
            else:
                tr = await self.http_phase(reader, writer, first)
                if tr is None:
                    return
            c = Client(tr, self.next_id, addr)
            self.next_id += 1
            while True:
                timeout = IDLE_TIMEOUT if c.authed else AUTH_TIMEOUT
                try:
                    text = await asyncio.wait_for(tr.recv(), timeout)
                except asyncio.TimeoutError:
                    break
                if text is None:
                    break
                if len(text) > MAX_LINE or not c.rate_ok():
                    continue
                try:
                    m = json.loads(text)
                except ValueError:
                    continue
                if isinstance(m, dict):
                    mt = m.get("t")
                    if len(text) > MAX_TEXT and not (c.authed and mt == "mylook"):
                        continue
                    if c.authed and mt == "chat" and str(m.get("m", "")).lower().startswith("/delpic ") \
                            and self.is_admin(c.name):
                        await self.warm_async({"to": str(m.get("m"))[8:].strip()})
                    if not c.authed and mt == "auth":
                        await self.auth_async(c, m)
                    elif c.authed and mt == "lb":
                        await self.lb_async(c, m)
                    elif c.authed and mt == "looks":
                        await self.looks_async(c, m)
                    elif c.authed and mt == "report":
                        await self.report_async(c, m)
                    else:
                        if c.authed and mt in ("freq", "facc", "fdel", "inv", "agive", "arevoke", "amail", "apass"):
                            await self.warm_async(m)
                        self.dispatch(c, m)
                    try:
                        await writer.drain()
                    except ConnectionError:
                        break
        except (ConnectionError, asyncio.IncompleteReadError,
                asyncio.TimeoutError, asyncio.LimitOverrunError, ValueError):
            pass
        except Exception:
            log.exception("connection error")
        finally:
            if c is not None:
                self.drop(c)
            try:
                writer.close()
            except Exception:
                pass

    async def http_phase(self, reader, writer, request_line):
        """Read HTTP headers. Upgrade -> WebSocket transport, else answer
        with a tiny status page and return None."""
        headers = {}
        for _ in range(100):
            line = await asyncio.wait_for(reader.readline(), AUTH_TIMEOUT)
            if line in (b"\r\n", b"\n", b""):
                break
            k, _, v = line.decode("latin-1").partition(":")
            headers[k.strip().lower()] = v.strip()
        key = headers.get("sec-websocket-key")
        if headers.get("upgrade", "").lower() == "websocket" and key:
            accept = base64.b64encode(
                hashlib.sha1((key + WS_GUID).encode()).digest()).decode()
            writer.write(("HTTP/1.1 101 Switching Protocols\r\n"
                          "Upgrade: websocket\r\nConnection: Upgrade\r\n"
                          "Sec-WebSocket-Accept: %s\r\n\r\n" % accept).encode())
            await writer.drain()
            return Transport(reader, writer, True)
        body = ("KRM-262 server running. Players online: %d, rooms: %d\n"
                % (len(self.online), len(self.rooms)))
        if request_line.startswith(b"HEAD"):
            body_bytes = b""
        else:
            body_bytes = body.encode()
        writer.write(("HTTP/1.1 200 OK\r\nContent-Type: text/plain\r\n"
                      "Content-Length: %d\r\nConnection: close\r\n\r\n"
                      % len(body.encode())).encode() + body_bytes)
        await writer.drain()
        return None


async def main():
    ap = argparse.ArgumentParser(description="KRM-262 online server")
    ap.add_argument("--host", default="0.0.0.0")
    ap.add_argument("--port", type=int, default=int(os.environ.get("PORT", "24680")))
    ap.add_argument("--accounts", default="krm_accounts.json")
    args = ap.parse_args()

    logging.basicConfig(level=logging.INFO,
                        format="%(asctime)s %(levelname)s %(message)s")
    auto = os.environ.get("KRM_AUTO_CREATE", "1") != "0"
    srv = Server(Accounts(args.accounts), auto)
    srv.codes.load()
    server = await asyncio.start_server(srv.on_connect, args.host, args.port,
                                        limit=MAX_LINE * 2)
    log.info("KRM server listening on %s:%d (auto-create accounts: %s)",
             args.host, args.port, auto)
    if ADMIN_NAMES and not ADMIN_HASH:
        log.warning("KRM_ADMIN_HASH is not set: whoever registers %s first becomes admin. "
                    "Set KRM_ADMIN_HASH to the sha256 of your password.", ", ".join(ADMIN_NAMES))
    flusher = asyncio.create_task(srv.flush_loop())
    vtask = asyncio.create_task(version_loop()) if RELEASES_URL else None
    if RELEASES_URL:
        log.info("reading the latest version from %s every %ss", RELEASES_URL, RELEASES_EVERY)
    try:
        async with server:
            await server.serve_forever()
    finally:
        flusher.cancel()
        if vtask is not None:
            vtask.cancel()
        srv.accounts.flush()
        srv.accounts.wait_db()
        if srv.codes.dirty and srv.codes.ok:
            try:
                srv.codes.write(srv.codes.snapshot())
            except Exception as e:                 # noqa: BLE001
                log.warning("could not save the redeem codes on shutdown: %s", e)


if __name__ == "__main__":
    try:
        asyncio.run(main())
    except KeyboardInterrupt:
        pass
     
