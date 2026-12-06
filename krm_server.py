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
    KRM_AUTO_CREATE   "1" (default): an unknown username that logs in is
                      created on the spot. Free hosts wipe the disk when they
                      restart, so this lets players get their account back
                      automatically. Set "0" to require the REGISTER button.

Protocol (JSON objects):
  client -> server
    {"t":"auth","u":name,"h":sha256(password),"reg":bool}
    {"t":"create","mode":"ffa"|"1v1"} / {"t":"join","code":"ABC12"} / {"t":"leave"}
    {"t":"chat","m":text}                    global chat (account required)
    {"t":"who"}                              list of online players
    {"t":"freq","to":name} {"t":"facc","to":name} {"t":"fdel","to":name}
    {"t":"inv","to":name}                    invite to the room you are in
    {"t":"s",...}  {"t":"shot","w":0|1}      relayed to the room
    {"t":"hit","to":id,"d":dmg,"w":w}        relayed only to player `to`
    {"t":"kill","by":id,"on":id,"w":w}       relayed to the room
    {"t":"rcfg","host":id,"map":..,"limit":N} room settings from the host, relayed to the room
    {"t":"rgo","map":..,"limit":N}            host pressed START, relayed to the room
  server -> client
    {"t":"auth","ok":true,"id":N} / {"t":"auth","ok":false,"err":".."}
    {"t":"room","code":..,"seed":..,"mode":..,"you":id,"players":[{"id":..,"name":..}]}
    {"t":"hist","msgs":[{"n":..,"m":..}]}  {"t":"chat","n":name,"m":text}
    {"t":"who","players":[{"n":name,"s":"lobby"|"ffa"|"1v1"}]}
    {"t":"freq"|"facc"|"fdel","from":name}  {"t":"inv","from":name,"code":..,"mode":..}
    {"t":"info","m":".."}
    {"t":"joined","id":..,"name":..}  {"t":"left","id":..}  {"t":"err","m":".."}
    relayed messages carry "from": sender id

The game trusts clients for hit/kill, so this is a relay, not anti-cheat.
"""
import argparse
import asyncio
import base64
import hashlib
import hmac
import json
import logging
import os
import random
import re
import secrets
import socket
import tempfile
import time
from collections import deque

MAX_PLAYERS = 8
MODES = {"ffa": 8, "1v1": 2}
CHAT_MAX_LEN = 120
CHAT_MIN_GAP = 0.8         # seconds between chat messages per player
CHAT_HISTORY = 40
INVITE_GAP = 1.5
PENDING_MAX = 30           # queued friend notices per offline player
PENDING_TTL = 7 * 86400
MAX_LINE = 4096            # bytes per message
AUTH_TIMEOUT = 20.0        # seconds to log in after connecting
IDLE_TIMEOUT = 300.0       # drop clients that send nothing for this long
MAX_MSGS_PER_SEC = 60
MAX_WRITE_BUFFER = 256 * 1024
CODE_CHARS = "ABCDEFGHJKLMNPQRSTUVWXYZ23456789"   # no 0/O/1/I
CODE_LEN = 5
NAME_RX = re.compile(r"^[A-Za-z0-9_]{3,12}$")
HASH_RX = re.compile(r"^[0-9a-fA-F]{64}$")
WS_GUID = "258EAFA5-E914-47DA-95CA-C5AB0DC85B11"

log = logging.getLogger("krm")


# ------------------------------------------------------------------ accounts
class Accounts:
    """username -> {salt, key}. The game sends sha256(password); we add a
    per-user salt and PBKDF2 on top."""

    def __init__(self, path):
        self.path = path
        self.data = {}
        if os.path.exists(path):
            try:
                with open(path, "r", encoding="utf-8") as f:
                    self.data = json.load(f)
            except (OSError, ValueError):
                log.warning("could not read %s, starting empty", path)

    @staticmethod
    def _key(client_hash, salt):
        return hashlib.pbkdf2_hmac(
            "sha256", client_hash.lower().encode(), bytes.fromhex(salt), 50_000
        ).hex()

    def _save(self):
        try:
            d = os.path.dirname(os.path.abspath(self.path))
            fd, tmp = tempfile.mkstemp(dir=d, suffix=".tmp")
            with os.fdopen(fd, "w", encoding="utf-8") as f:
                json.dump(self.data, f)
            os.replace(tmp, self.path)
        except OSError as e:
            log.warning("could not save accounts: %s", e)

    def exists(self, name):
        low = name.lower()
        return any(k.lower() == low for k in self.data)

    def _find(self, name):
        low = name.lower()
        for k in self.data:
            if k.lower() == low:
                return k
        return None

    def register(self, name, client_hash):
        if self.exists(name):
            return False
        salt = secrets.token_hex(16)
        self.data[name] = {"salt": salt, "key": self._key(client_hash, salt),
                           "created": int(time.time())}
        self._save()
        return True

    def check(self, name, client_hash):
        k = self._find(name)
        if k is None:
            return None
        rec = self.data[k]
        ok = hmac.compare_digest(rec["key"], self._key(client_hash, rec["salt"]))
        return k if ok else None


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

    def broadcast(self, obj, except_id=None):
        for cid, c in self.members.items():
            if cid != except_id:
                c.send(obj)


class Server:
    def __init__(self, accounts, auto_create):
        self.accounts = accounts
        self.auto_create = auto_create
        self.rooms = {}
        self.online = {}           # lowercase username -> Client
        self.next_id = 1
        self.history = deque(maxlen=CHAT_HISTORY)
        self.pending = {}          # lowercase username -> [(ts, msg)]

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
        room.broadcast({"t": "left", "id": c.id})
        if not room.members:
            self.rooms.pop(room.code, None)
            log.info("room %s closed", room.code)

    def handle_auth(self, c, m):
        name = str(m.get("u", "")).strip()
        h = str(m.get("h", ""))
        reg = bool(m.get("reg", False))
        if not NAME_RX.match(name):
            return c.send({"t": "auth", "ok": False, "err": "Username: 3-12 letters, numbers or _"})
        if not HASH_RX.match(h):
            return c.send({"t": "auth", "ok": False, "err": "Bad password data"})
        if reg:
            if not self.accounts.register(name, h):
                return c.send({"t": "auth", "ok": False, "err": "That username is taken"})
            canon = name
            log.info("registered %s", name)
        else:
            canon = self.accounts.check(name, h)
            if canon is None:
                if self.auto_create and not self.accounts.exists(name):
                    self.accounts.register(name, h)
                    canon = name
                    log.info("auto-created %s", name)
                else:
                    return c.send({"t": "auth", "ok": False, "err": "Wrong username or password"})
        old = self.online.get(canon.lower())
        if old is not None and old is not c:
            old.send({"t": "err", "m": "Logged in from another place"})
            old.t.close()
            self.drop(old)
        c.name = canon
        c.authed = True
        self.online[canon.lower()] = c
        c.send({"t": "auth", "ok": True, "id": c.id, "name": canon})
        log.info("login %s (id %d) from %s", canon, c.id, c.addr)
        c.send({"t": "hist", "msgs": list(self.history)})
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
            self.rooms[room.code] = room
            log.info("room %s (%s) created by %s", room.code, mode, c.name)
        else:
            code = str(m.get("code", "")).strip().upper()
            room = self.rooms.get(code)
            if room is None:
                return c.send({"t": "err", "m": "Room not found"})
            if len(room.members) >= room.max_players:
                return c.send({"t": "err", "m": "Room is full"})
        players = [{"id": o.id, "name": o.name} for o in room.members.values()]
        room.members[c.id] = c
        c.room = room
        c.send({"t": "room", "code": room.code, "seed": room.seed,
                "mode": room.mode, "you": c.id, "players": players})
        room.broadcast({"t": "joined", "id": c.id, "name": c.name}, except_id=c.id)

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
        text = "".join(ch for ch in str(m.get("m", "")) if ch.isprintable()).strip()
        text = " ".join(text.split())[:CHAT_MAX_LEN]
        if not text:
            return
        now = time.monotonic()
        if now - c.last_chat < CHAT_MIN_GAP:
            return c.send({"t": "err", "m": "Slow down"})
        c.last_chat = now
        entry = {"n": c.name, "m": text}
        self.history.append(entry)
        out = {"t": "chat", "n": c.name, "m": text}
        for o in self.online.values():
            o.send(out)

    def handle_who(self, c, m):
        players = []
        for o in list(self.online.values())[:200]:
            players.append({"n": o.name, "s": o.room.mode if o.room else "lobby"})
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

    def handle_game(self, c, m):
        room = c.room
        if room is None:
            return
        t = m["t"]
        m["from"] = c.id
        if t == "hit":
            try:
                to = int(m.get("to", 0))
            except (TypeError, ValueError):
                return
            target = room.members.get(to)
            if target is not None and target is not c:
                target.send(m)
        elif t in ("s", "shot", "kill", "rcfg", "rgo"):
            room.broadcast(m, except_id=c.id)

    def dispatch(self, c, m):
        t = m.get("t")
        if not isinstance(t, str):
            return
        if not c.authed:
            if t == "auth":
                self.handle_auth(c, m)
            return
        if t in ("create", "join"):
            self.handle_room(c, m)
        elif t in ("s", "shot", "hit", "kill", "rcfg", "rgo"):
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

    def drop(self, c):
        self.leave_room(c)
        if c.authed and self.online.get(c.name.lower()) is c:
            del self.online[c.name.lower()]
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
    server = await asyncio.start_server(srv.on_connect, args.host, args.port,
                                        limit=MAX_LINE * 2)
    log.info("KRM server listening on %s:%d (auto-create accounts: %s)",
             args.host, args.port, auto)
    async with server:
        await server.serve_forever()


if __name__ == "__main__":
    try:
        asyncio.run(main())
    except KeyboardInterrupt:
        pass
     
