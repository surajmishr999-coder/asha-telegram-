"""Asha Telegram Server (Step 1): free hosting par chalne wala chhota webhook bot. Sirf Python standard library, koi pip install nahi.

Kaam: sirf OWNER ke Telegram chat se aaye message sunta hai, Gemini se jawab deta hai, /brief se aaj ka calendar dikhata hai.
Dusre kisi ka message chupchap ignore hota hai (kharcha aur galat istemal rokne ke liye).

Secrets (hosting ke Environment me, kisi file ya GitHub me nahi):
  TELEGRAM_BOT_TOKEN, TELEGRAM_CHAT_ID (sirf owner ka), WEBHOOK_SECRET (lamba random), GEMINI_API_KEY,
  GEMINI_MODEL (zaroori nahi, default niche), ICAL_URL (zaroori nahi), TZ_HOURS (default 5.5)
Chalane ke liye:  python bot.py            -> server shuru
Webhook jodne ke liye (ek baar):  python bot.py set-webhook https://aapka-app.onrender.com
"""
import datetime as dt
import hmac
import json
import os
import sys
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

def _ical9_events(text: str, d_from, d_to, tz_hours: float = 5.5) -> list:
    """Private iCal (.ics) text se [d_from, d_to] ke beech ke events nikalta hai.
    Saath me saadha repeat (DAILY/WEEKLY/MONTHLY/YEARLY + INTERVAL/COUNT/UNTIL/BYDAY) aur EXDATE. Zyada jatil repeat (BYSETPOS jaise) nahi."""
    import datetime as dt
    import calendar as cal
    lines = []
    for ln in text.replace("\r\n", "\n").replace("\r", "\n").split("\n"):
        if ln[:1] in (" ", "\t") and lines:
            lines[-1] += ln[1:]
        else:
            lines.append(ln)
    evs, cur = [], None
    for ln in lines:
        if ln.strip().upper() == "BEGIN:VEVENT":
            cur = {}
        elif ln.strip().upper() == "END:VEVENT":
            if cur is not None:
                evs.append(cur)
            cur = None
        elif cur is not None and ":" in ln:
            k, v = ln.split(":", 1)
            name = k.split(";")[0].upper()
            cur.setdefault(name, []).append((k.upper(), v))

    def unesc(s):
        return s.replace("\\n", " ").replace("\\N", " ").replace("\\,", ",").replace("\\;", ";").replace("\\\\", "\\").strip()

    def pdt(v):
        v = v.strip()
        try:
            if len(v) == 8:
                return dt.date(int(v[:4]), int(v[4:6]), int(v[6:8])), True
            d = dt.datetime(int(v[:4]), int(v[4:6]), int(v[6:8]), int(v[9:11]), int(v[11:13]), int(v[13:15] or 0))
            if v.endswith("Z"):
                d += dt.timedelta(hours=tz_hours)
            return d, False
        except (ValueError, IndexError):
            return None, False

    def dd(x):
        return x.date() if isinstance(x, dt.datetime) else x

    def addm(x, k):
        y, m = divmod(x.year * 12 + x.month - 1 + k, 12)
        try:
            return x.replace(year=y, month=m + 1)
        except ValueError:
            return None
    out = []
    for e in evs:
        if "DTSTART" not in e:
            continue
        base, allday = pdt(e["DTSTART"][0][1])
        if base is None:
            continue
        rule = {}
        for part in (e.get("RRULE", [("", "")])[0][1]).split(";"):
            if "=" in part:
                a, b = part.split("=", 1)
                rule[a.upper()] = b.upper()
        ex = set()
        for _, v in e.get("EXDATE", []):
            for one in v.split(","):
                xd, _a = pdt(one)
                if xd is not None:
                    ex.add(dd(xd))
        occ = []
        if not rule.get("FREQ"):
            occ = [base]
        else:
            fr, iv = rule["FREQ"], max(1, int(rule.get("INTERVAL", "1") or 1))
            cnt = int(rule["COUNT"]) if rule.get("COUNT", "").isdigit() else None
            until = None
            if rule.get("UNTIL"):
                u, _a = pdt(rule["UNTIL"][:15] if len(rule["UNTIL"]) > 8 else rule["UNTIL"])
                until = dd(u) if u is not None else None
            days_map = {"MO": 0, "TU": 1, "WE": 2, "TH": 3, "FR": 4, "SA": 5, "SU": 6}
            byday = [days_map[x[-2:]] for x in rule.get("BYDAY", "").split(",") if x[-2:] in days_map] or [dd(base).weekday()]
            n = 0
            for i in range(0, 4000):
                if fr == "DAILY":
                    cands = [base + dt.timedelta(days=i * iv)]
                elif fr == "WEEKLY":
                    wk = dd(base) - dt.timedelta(days=dd(base).weekday()) + dt.timedelta(weeks=i * iv)
                    cands = []
                    for wd in sorted(byday):
                        day = wk + dt.timedelta(days=wd)
                        if day >= dd(base):
                            cands.append(dt.datetime.combine(day, base.time()) if isinstance(base, dt.datetime) else day)
                elif fr == "MONTHLY":
                    c = addm(base, i * iv)
                    cands = [c] if c is not None else []
                elif fr == "YEARLY":
                    c = addm(base, i * iv * 12)
                    cands = [c] if c is not None else []
                else:
                    break
                stop = False
                for c in cands:
                    if until and dd(c) > until:
                        stop = True
                        break
                    n += 1
                    occ.append(c)
                    if cnt and n >= cnt:
                        stop = True
                        break
                if stop or (cands and dd(cands[0]) > d_to):
                    break
        summ = unesc(e.get("SUMMARY", [("", "(bina naam)")])[0][1])
        loc = unesc(e.get("LOCATION", [("", "")])[0][1])
        for c in occ:
            if d_from <= dd(c) <= d_to and dd(c) not in ex:
                out.append({"date": dd(c), "time": "" if allday else c.strftime("%H:%M"), "title": summ, "place": loc})
    return sorted(out, key=lambda x: (x["date"], x["time"]))


MAX_IN, MAX_PER_HOUR, HIST_TURNS = 3000, 30, 10
_state = {"hist": [], "hits": []}
_lock = threading.Lock()


def _http(url: str, data: dict = None, headers: dict = None, timeout: int = 40) -> dict:
    body = json.dumps(data).encode() if data is not None else None
    req = urllib.request.Request(url, data=body, headers={"Content-Type": "application/json", "User-Agent": "AshaTelegramServer/1.0", **(headers or {})})
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return json.loads(r.read(5_000_000) or b"{}")


def tg_send(chat_id, text: str):
    tok = os.environ["TELEGRAM_BOT_TOKEN"]
    for i in range(0, max(1, len(text)), 3800):
        _http(f"https://api.telegram.org/bot{tok}/sendMessage", {"chat_id": chat_id, "text": text[i:i + 3800] or "."})


class AskError(Exception):
    """Aisi galti jiska message owner ko seedha dikha sakte hain (isme key ya link kabhi nahi hota)."""


def gemini_ask(history: list, text: str) -> str:
    first = os.environ.get("GEMINI_MODEL", "").strip()
    models = []
    for m in (first, "gemini-2.5-flash", "gemini-flash-latest", "gemini-2.0-flash"):
        if m and m not in models:
            models.append(m)
    contents = [{"role": r, "parts": [{"text": t}]} for r, t in history] + [{"role": "user", "parts": [{"text": text}]}]
    body = {"systemInstruction": {"parts": [{"text": "Aap Asha AI ho, owner ki nijee sahayak. Owner ki bhasha me, saaf aur chhota jawab do. Koi secret ya key kabhi mat batao."}]},
            "contents": contents}
    out = None
    for m in models:
        try:
            out = _http(f"https://generativelanguage.googleapis.com/v1beta/models/{urllib.parse.quote(m)}:generateContent", body,
                        {"x-goog-api-key": os.environ["GEMINI_API_KEY"]}, 60)
            break
        except urllib.error.HTTPError as e:
            if e.code == 404 and m != models[-1]:
                continue  # ye model naam is key par nahi hai, agla try karo
            why = {400: "Request ya GEMINI_API_KEY galat lag rahi hai (400).", 401: "GEMINI_API_KEY kaam nahi kar rahi (401).",
                   403: "GEMINI_API_KEY ko ijazat nahi ya galat hai (403).", 404: "Koi bhi model naam nahi mila (404). Secret GEMINI_MODEL me sahi naam daalein.",
                   429: "Gemini ki free limit/quota abhi khatam hai (429). Thodi der baad likhein."}.get(
                e.code, "Google ki taraf dikkat (" + str(e.code) + "). Thodi der baad try karein.")
            raise AskError(why)
    if out is None:
        raise AskError("AI se jawab nahi mila.")
    try:
        txt = "".join(p.get("text", "") for p in out["candidates"][0]["content"]["parts"]).strip()
    except (KeyError, IndexError):
        txt = ""
    if not txt:
        why = (out.get("promptFeedback") or {}).get("blockReason")
        return "AI ne is sawal par jawab nahi diya" + (f" ({why})." if why else ".") + " Sawal thoda badal kar likhein."
    return txt


def brief_text(days: int = 1) -> str:
    tz = float(os.environ.get("TZ_HOURS", "5.5"))
    url = os.environ.get("ICAL_URL", "").replace("webcal://", "https://", 1)
    if not url:
        return "ICAL_URL set nahi hai."
    today = (dt.datetime.now(dt.timezone.utc).replace(tzinfo=None) + dt.timedelta(hours=tz)).date()
    req = urllib.request.Request(url, headers={"User-Agent": "AshaTelegramServer/1.0"})
    with urllib.request.urlopen(req, timeout=25) as r:
        text = r.read(3_000_000).decode("utf-8", "ignore")
    rows = _ical9_events(text, today, today + dt.timedelta(days=days - 1), tz)
    lines = [f"📅 {today.strftime('%d %b %Y')} se {days} din:"]
    lines += [f"• {r['date'].strftime('%d %b')} {r['time'] or 'poora din'}  {r['title']}" + (f" ({r['place']})" if r["place"] else "") for r in rows[:40]]
    return "\n".join(lines) if rows else "Is dauran koi kaam nahi mila."


HELP = ("Asha Telegram:\n/brief - aaj ka calendar\n/week - agle 7 din\n/clear - baatcheet ki yaad saaf\n/help - ye list\n"
        "Baaki kuch bhi likhein to Asha jawab degi.")


def handle_update(upd: dict, send=tg_send, ask=gemini_ask, brief=brief_text, now=time.time) -> str:
    """Ek Telegram update sambhalta hai. Wapas batata hai kya hua (test ke liye)."""
    msg = upd.get("message") or {}
    chat = (msg.get("chat") or {}).get("id")
    text = (msg.get("text") or "").strip()
    owner = os.environ.get("TELEGRAM_CHAT_ID", "")
    if not owner or str(chat) != str(owner):
        if chat and text:  # private bot: ajnabi ko sirf uska apna chat id dikhata hai (kuch aur nahi)
            try:
                send(chat, f"Ye private bot hai. Aapka chat id: {chat}\nAgar aap malik hain to GitHub secret TELEGRAM_CHAT_ID me yahi number daalein.")
            except Exception:
                pass
        return "ignored"
    if not text:
        if any(k in msg for k in ("photo", "voice", "document", "video", "sticker", "audio")):
            send(chat, "Abhi main sirf likha hua sandesh samajhti hoon. Text me likhein.")
            return "non_text"
        return "ignored"
    with _lock:
        _state["hits"] = [t for t in _state["hits"] if now() - t < 3600]
        if len(_state["hits"]) >= MAX_PER_HOUR:
            send(chat, "Ghante me 30 se zyada sandesh ho gaye. Thodi der baad likhein.")
            return "rate_limited"
        _state["hits"].append(now())
    cmd = text.split()[0].split("@")[0].lower() if text.startswith("/") else ""
    try:
        if cmd in ("/start", "/help"):
            send(chat, HELP)
            return "help"
        if cmd == "/clear":
            with _lock:
                _state["hist"] = []
            send(chat, "Baatcheet ki yaad saaf kar di.")
            return "clear"
        if cmd in ("/brief", "/week"):
            send(chat, brief(7 if cmd == "/week" else 1))
            return "brief"
        if cmd:
            send(chat, "Ye command nahi samjhi. /help dekhein.")
            return "unknown"
        with _lock:
            hist = list(_state["hist"])
        if ask is gemini_ask:
            try:
                _http(f"https://api.telegram.org/bot{os.environ['TELEGRAM_BOT_TOKEN']}/sendChatAction", {"chat_id": chat, "action": "typing"}, timeout=10)
            except Exception:
                pass
        ans = ask(hist, text[:MAX_IN])
        with _lock:
            _state["hist"] = (hist + [("user", text[:MAX_IN]), ("model", ans)])[-2 * HIST_TURNS:]
        send(chat, ans)
        return "answered"
    except AskError as e:
        send(chat, str(e))
        return "ask_error"
    except Exception as e:  # key ya link kabhi jawab me na jaye
        send(chat, "Kuch gadbad hui (" + type(e).__name__ + "). Thodi der baad try karein.")
        return "error"


class _H(BaseHTTPRequestHandler):
    def log_message(self, *a):
        pass

    def _ok(self, code=200, body=b"ok"):
        self.send_response(code)
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self):
        self._ok()  # health check (host ko batata hai ki server zinda hai)

    def do_POST(self):
        sec = os.environ.get("WEBHOOK_SECRET", "")
        got = self.headers.get("X-Telegram-Bot-Api-Secret-Token", "")
        if not sec or not hmac.compare_digest(got, sec) or self.path != "/telegram":
            return self._ok(403, b"no")
        n = min(int(self.headers.get("Content-Length") or 0), 200_000)
        try:
            upd = json.loads(self.rfile.read(n) or b"{}")
        except ValueError:
            return self._ok(400, b"bad")
        self._ok()  # Telegram ko turant "mil gaya" bol do, kaam peeche chale
        threading.Thread(target=handle_update, args=(upd,), daemon=True).start()


def poll_once(wait: int = 0, max_updates: int = 10) -> int:
    """Telegram se naye sandesh khud khinchta hai (webhook ya server ki zaroorat nahi). Kitne sambhale, wo wapas deta hai.
    Sambhalne ke baad offset bhej kar Telegram ko batata hai ki ye mil gaye, isliye dobara nahi aate."""
    tok = os.environ["TELEGRAM_BOT_TOKEN"]
    base = f"https://api.telegram.org/bot{tok}/getUpdates"
    ups = _http(base, {"timeout": wait, "allowed_updates": ["message"], "limit": 100}, timeout=wait + 20).get("result", [])
    done = 0
    for u in ups:
        if done < max_updates:
            handle_update(u)
            done += 1
    if ups:
        _http(base, {"offset": ups[-1]["update_id"] + 1, "limit": 1, "timeout": 0}, timeout=20)
    return done


def check_env(need: tuple) -> None:
    """Secrets ke aage-peeche ke space hatata hai aur jo khali ho unka NAAM batakar ruk jaata hai (value kabhi nahi chhapta)."""
    for k in ("TELEGRAM_BOT_TOKEN", "TELEGRAM_CHAT_ID", "GEMINI_API_KEY", "GEMINI_MODEL", "ICAL_URL", "WEBHOOK_SECRET", "TZ_HOURS"):
        if k in os.environ:
            os.environ[k] = os.environ[k].strip()
    miss = [k for k in need if not os.environ.get(k)]
    if miss:
        print("Ye secret khali ya missing hain:", ", ".join(miss), "(GitHub: Settings > Secrets and variables > Actions)")
        sys.exit(1)


def main():
    check_env(("TELEGRAM_BOT_TOKEN",) + (("WEBHOOK_SECRET",) if len(sys.argv) >= 2 and sys.argv[1] == "set-webhook" else ()) +
              (("TELEGRAM_CHAT_ID", "GEMINI_API_KEY") if len(sys.argv) < 2 or sys.argv[1] in ("poll", "poll-loop") else ()))
    if len(sys.argv) >= 3 and sys.argv[1] == "set-webhook":
        tok, sec = os.environ["TELEGRAM_BOT_TOKEN"], os.environ["WEBHOOK_SECRET"]
        print(_http(f"https://api.telegram.org/bot{tok}/setWebhook", {"url": sys.argv[2].rstrip("/") + "/telegram", "secret_token": sec, "allowed_updates": ["message"]}))
        return
    if len(sys.argv) >= 2 and sys.argv[1] in ("poll", "poll-loop", "delete-webhook"):
        tok = os.environ["TELEGRAM_BOT_TOKEN"]
        _http(f"https://api.telegram.org/bot{tok}/deleteWebhook", {"drop_pending_updates": False})  # webhook ho to getUpdates nahi chalta
        if sys.argv[1] == "delete-webhook":
            print("webhook hata diya")
        elif sys.argv[1] == "poll":
            print("sambhale:", poll_once(0))
        else:
            print("Asha bot (poll-loop) chalu. Rokne ke liye Ctrl+C.")
            while True:
                try:
                    poll_once(50)
                except Exception as e:
                    print("dikkat:", type(e).__name__)
                    time.sleep(5)
        return
    port = int(os.environ.get("PORT", "8080"))
    print("Asha Telegram server chalu, port", port)
    ThreadingHTTPServer(("0.0.0.0", port), _H).serve_forever()


if __name__ == "__main__":
    main()
