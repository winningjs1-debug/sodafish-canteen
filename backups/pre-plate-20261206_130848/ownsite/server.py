#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
小鱼小食堂 · 自有服务端（OTP 发码 + 跨设备共享订单账本）
=========================================================
按参考站(xiuxiu.0668899.xyz)的接口协议等价实现，邮件格式完全自控：
  标题：【小鱼开饭啦】
  正文：各位小鱼宝宝，记得及时保存你的领取码~

接口（与前端 postOtp 的 {status,data} 包装对齐）：
  POST /api/otp/send    {qq, book_id}        -> 200 {ok,ttl,cooldown,msg} / 429 {retry_after,error}
  POST /api/otp/verify  {qq, book_id, code}  -> 200 {grant} / {error}
  GET  /api/share                            -> {ok,books:[...]}
  GET  /api/health                           -> {ok, mail_mode, orders}
  POST /api/orders       {订单对象}          -> {ok, count}  读者下单上报（同源，自动）
  GET  /api/orders?pass=口令                  -> {ok, orders} 店主读取全部订单
  POST /api/orders/sync  {pass, orders:[...]} -> {ok, count}  店主发放/驳回后回写
  GET  /api/orders/lookup?no=单号&token=凭证  -> {ok, order}  读者任意设备查单

纯标准库实现，零第三方依赖；状态落 otp_state.json、订单落 orders_shared.json；
发信凭证放 config.json（smtp_user / smtp_pass），未配置时进入 MOCK 模式。
店主口令默认 nanafish，可在 config.json 的 admin_pass 覆盖。
"""
import os, json, time, secrets, threading, smtplib, ssl, re, mimetypes
from datetime import datetime, timedelta, timezone
from http.server import ThreadingHTTPServer, BaseHTTPRequestHandler
from email.mime.text import MIMEText
from email.header import Header
from urllib.parse import urlparse, unquote, parse_qs

# 打标溯源核心（同目录独立模块，失败不影响主服务）
try:
    import stamp_core
except Exception as _e:
    stamp_core = None
    print("stamp_core load failed:", _e, flush=True)

BASE = os.path.dirname(os.path.abspath(__file__))
PORT = int(os.environ.get("PORT", "3000"))
STATE_FILE = os.path.join(BASE, "otp_state.json")
CONFIG_FILE = os.path.join(BASE, "config.json")
ORDERS_FILE = os.path.join(BASE, "orders_shared.json")
GATE_FILE = os.path.join(BASE, "openpass_state.json")
HOURS_FILE = os.path.join(BASE, "business_hours.json")
OTP_CONFIG_FILE = os.path.join(BASE, "otp_config.json")
DEFAULT_OPEN_PASS = "鱼鱼咕嘟12"
# 默认营业：每天 09:00–22:00（北京时间），循环固定时段；后台可改。
# days 用 Python weekday：0=周一 … 6=周日；windows 可多段，end<=start 表示跨零点。
DEFAULT_HOURS = {"enabled": True, "days": [0, 1, 2, 3, 4, 5, 6],
                 "windows": [{"start": "09:00", "end": "22:00"}]}

MAIL_SUBJECT = "【小鱼开饭啦】"
MAIL_BODY_TMPL = "各位小鱼宝宝，记得及时保存你的领取码~\n\n你的领取码：{code}\n请在 10 分钟内到食堂餐盘填入，超时需重新发送。\n\n—— 小鱼小食堂"
TTL = 600           # 领取码 10 分钟
COOLDOWN = 60       # 同 QQ 重发冷却 60 秒
DAILY_LIMIT = 3     # 同 QQ 每日最多 3 次
CODE_LEN = 6

_lock = threading.Lock()
_state = {"codes": {}, "sent": {}, "daily": {}}   # codes[qq|book]= {code,exp}; sent[qq]=ts; daily[date|qq]=n
_config = {}
_orders = []   # 跨设备共享订单账本：每个用户下单后上报，店主后台统一读取/发放/回写
MAX_ORDERS = 3000
_gate = {"pass": DEFAULT_OPEN_PASS}   # 进店口令权威值：明文只存服务端内存/文件，绝不下发浏览器
_pass_try = {}   # 进店口令试错限流：ip -> [失败次数, 下次可试时间戳]
_hours = dict(DEFAULT_HOURS)   # 营业时段权威值：服务端按北京时间精确判定，循环每天/每周
_otp_config = {"enabled": True}  # 邮箱验证独立开关：不依赖任何书目上架状态
CN_TZ = timezone(timedelta(hours=8))   # 固定北京时间，不受服务器所在时区影响

DAY = lambda: time.strftime("%Y-%m-%d", time.localtime())


def load_all():
    global _state, _config, _orders, _gate, _hours
    if os.path.exists(STATE_FILE):
        try:
            _state.update(json.load(open(STATE_FILE, encoding="utf-8")))
        except Exception:
            pass
    if os.path.exists(CONFIG_FILE):
        try:
            _config.update(json.load(open(CONFIG_FILE, encoding="utf-8")))
        except Exception:
            pass
    if os.path.exists(ORDERS_FILE):
        try:
            data = json.load(open(ORDERS_FILE, encoding="utf-8"))
            if isinstance(data, list):
                _orders = data
        except Exception:
            pass
    global _gate
    if os.path.exists(GATE_FILE):
        try:
            data = json.load(open(GATE_FILE, encoding="utf-8"))
            if isinstance(data, dict) and "pass" in data:
                _gate = {"pass": str(data.get("pass") or "")}
        except Exception:
            pass
    if os.path.exists(HOURS_FILE):
        try:
            data = json.load(open(HOURS_FILE, encoding="utf-8"))
            if isinstance(data, dict):
                h = dict(DEFAULT_HOURS)
                h.update(data)
                if isinstance(h.get("days"), list):
                    h["days"] = sorted(set(int(d) for d in h["days"] if str(d).isdigit() and 0 <= int(d) <= 6))
                if isinstance(h.get("windows"), list):
                    h["windows"] = [w for w in h["windows"] if isinstance(w, dict) and w.get("start") and w.get("end")][:8]
                _hours = h
        except Exception:
            pass
    if os.path.exists(OTP_CONFIG_FILE):
        try:
            data = json.load(open(OTP_CONFIG_FILE, encoding="utf-8"))
            if isinstance(data, dict) and "enabled" in data:
                _otp_config = {"enabled": bool(data.get("enabled"))}
        except Exception:
            pass
    if stamp_core is not None:
        stamp_core.load(BASE)


def save_orders():
    try:
        tmp = ORDERS_FILE + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(_orders[-MAX_ORDERS:], f, ensure_ascii=False)
        os.replace(tmp, ORDERS_FILE)
    except Exception as e:
        print("save_orders error:", e)


def admin_ok(passwd):
    expected = str(_config.get("admin_pass") or "nanafish")
    return str(passwd or "") == expected


def save_gate():
    try:
        tmp = GATE_FILE + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(_gate, f, ensure_ascii=False)
        os.replace(tmp, GATE_FILE)
    except Exception as e:
        print("save_gate error:", e)


def save_hours():
    try:
        tmp = HOURS_FILE + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(_hours, f, ensure_ascii=False)
        os.replace(tmp, HOURS_FILE)
    except Exception as e:
        print("save_hours error:", e)


def save_otp_config():
    try:
        tmp = OTP_CONFIG_FILE + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(_otp_config, f, ensure_ascii=False)
        os.replace(tmp, OTP_CONFIG_FILE)
    except Exception as e:
        print("save_otp_config error:", e)


def hm_to_min(s):
    m = re.match(r"^(\d{1,2}):(\d{2})$", str(s or "").strip())
    if not m:
        return None
    h, mi = int(m.group(1)), int(m.group(2))
    if h > 23 or mi > 59:
        return None
    return h * 60 + mi


def min_to_hm(v):
    return "%02d:%02d" % ((v // 60) % 24, v % 60)


def hours_status(now=None):
    """按北京时间精确判定营业状态；循环每天/每周固定时段，支持跨零点。"""
    h = _hours
    now = now or datetime.now(CN_TZ)
    if now.tzinfo is None:
        now = now.replace(tzinfo=CN_TZ)
    else:
        now = now.astimezone(CN_TZ)
    cur = now.hour * 60 + now.minute
    wd = now.weekday()          # 0=周一 … 6=周日
    enabled = bool(h.get("enabled"))
    days = set(int(d) for d in (h.get("days") or []) if str(d).isdigit() and 0 <= int(d) <= 6)
    wins = []
    for w in (h.get("windows") or []):
        s, e = hm_to_min(w.get("start")), hm_to_min(w.get("end"))
        if s is not None and e is not None:
            wins.append((s, e))

    def covers(day, m):
        if day not in days:
            return False
        for s, e in wins:
            if s < e:
                if s <= m < e:
                    return True
            else:               # 跨零点：22:00–06:00 之类
                if m >= s or m < e:
                    return True
        return False

    open_now = bool(enabled and covers(wd, cur))
    next_open, next_close = "", ""
    if enabled and wins:
        for delta in range(1, 8 * 1440):
            t = cur + delta
            d = (wd + t // 1440) % 7
            m = t % 1440
            st = covers(d, m)
            day_tag = "今天" if t // 1440 == 0 else ("明天" if t // 1440 == 1 else "后天")
            if open_now and not st:
                next_close = day_tag + " " + min_to_hm(m)
                break
            if (not open_now) and st:
                next_open = day_tag + " " + min_to_hm(m)
                break
    return {
        "enabled": enabled, "open": open_now,
        "now_cn": now.strftime("%Y-%m-%d %H:%M"),
        "weekday": wd,
        "next_open": next_open, "next_close": next_close,
        "days": sorted(days),
        "windows": [{"start": min_to_hm(s), "end": min_to_hm(e)} for s, e in wins],
    }


def public_order(o):
    """读者查单只返回自己的公开字段，不暴露 QQ/昵称/凭证以外的隐私。"""
    return {
        "order_no": o.get("order_no", ""),
        "query_token": o.get("query_token", ""),
        "pickup_code": o.get("pickup_code", ""),
        "item_count": o.get("item_count", 0),
        "total_cents": o.get("total_cents", 0),
        "status": o.get("status", "待核对"),
        "delivery": o.get("delivery"),
        "created_at": o.get("created_at", ""),
    }


def public_pickup(o):
    """按取餐码查进度：只返回书目/状态，不暴露凭证、QQ、链接等隐私。"""
    books = [{"code": c, "title": ""} for c in (o.get("book_ids") or [])]
    return {
        "found": True,
        "order_no": o.get("order_no", ""),
        "status": o.get("status", "待核对"),
        "item_count": o.get("item_count", 0),
        "books": books,
        "created_at": o.get("created_at", ""),
    }


def save_state():
    try:
        tmp = STATE_FILE + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(_state, f, ensure_ascii=False)
        os.replace(tmp, STATE_FILE)
    except Exception as e:
        print("save_state error:", e)


def mail_ready():
    return bool(_config.get("smtp_user") and _config.get("smtp_pass"))


def send_mail(qq, code):
    """返回 (ok, err, mode)。有凭证走 QQ SMTP；否则 MOCK 仅打印日志。"""
    body = MAIL_BODY_TMPL.format(code=code)
    if not mail_ready():
        print("[MOCK MAIL] to=%s@qq.com subject=%s code=%s" % (qq, MAIL_SUBJECT, code), flush=True)
        return True, "", "mock"
    host = _config.get("smtp_host", "smtp.qq.com")
    port = int(_config.get("smtp_port", 465))
    user = _config["smtp_user"]
    msg = MIMEText(body, "plain", "utf-8")
    msg["Subject"] = Header(MAIL_SUBJECT, "utf-8")
    msg["From"] = user
    msg["To"] = qq + "@qq.com"
    try:
        ctx = ssl.create_default_context()
        if port == 465:
            srv = smtplib.SMTP_SSL(host, port, context=ctx, timeout=20)
        else:
            srv = smtplib.SMTP(host, port, timeout=20)
            srv.starttls(context=ctx)
        with srv:
            srv.login(user, _config["smtp_pass"])
            srv.sendmail(user, [qq + "@qq.com"], msg.as_string())
        return True, "", "smtp"
    except Exception as e:
        print("send_mail error:", e, flush=True)
        return False, str(e), "smtp"


class Handler(BaseHTTPRequestHandler):
    server_version = "SodaFishOTP/1.0"

    def log_message(self, fmt, *args):
        print("[http] %s - %s" % (self.address_string(), fmt % args), flush=True)

    def _json(self, obj, status=200):
        data = json.dumps(obj, ensure_ascii=False).encode("utf-8")
        self.send_response(status)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(data)))
        self.send_header("Cache-Control", "no-store")
        self.send_header("Access-Control-Allow-Origin", "*")
        self.send_header("Access-Control-Allow-Headers", "Content-Type")
        self.send_header("Access-Control-Allow-Methods", "GET,POST,OPTIONS")
        self.end_headers()
        self.wfile.write(data)

    def _body(self):
        try:
            n = int(self.headers.get("Content-Length", "0"))
            return json.loads(self.rfile.read(n) or b"{}")
        except Exception:
            return {}

    def do_OPTIONS(self):
        self._json({}, 204)

    def do_GET(self):
        u = urlparse(self.path)
        path = u.path
        q = parse_qs(u.query)
        if path == "/api/health":
            return self._json({"ok": True, "mail_mode": "smtp" if mail_ready() else "mock",
                               "orders": len(_orders)})
        if path == "/api/openpass":
            # 只返回「是否启用 + 长度 + 营业状态」，绝不把明文口令下发到浏览器
            with _lock:
                p = str(_gate.get("pass", DEFAULT_OPEN_PASS) or "")
            return self._json({"ok": True, "enabled": bool(p), "length": len(p),
                               "hours": hours_status()})
        if path == "/api/hours":
            # 后台读取营业时段配置（含当前营业状态、下次开门/打烊时间）
            return self._json({"ok": True, "hours": hours_status(), "config": _hours})
        if path == "/api/share":
            return self._json({"ok": True, "books": [{"id": 1, "title": "小鱼小食堂", "share_close_at": "2099-01-01 00:00:00", "claim_mode": "email"}]})
        if path == "/api/otp/config":
            # 邮箱验证独立开关：与书目上架状态无关，读者端据此决定是否要求邮箱码
            return self._json({"ok": True, "enabled": bool(_otp_config.get("enabled", True))})
        if path == "/api/stamp/config":
            # 读者端：打标是否开启 / 是否展示可见戳（不含任何记录）
            cfg = stamp_core.config() if stamp_core else {"enabled": False, "show_stamp": False, "label": "专属领取编号"}
            return self._json({"ok": True, "enabled": bool(cfg.get("enabled")),
                               "show_stamp": bool(cfg.get("show_stamp")), "label": cfg.get("label", "专属领取编号")})
        if path == "/api/stamp/admin":
            # 店主后台：打标溯源管理台数据（需店主口令）
            if stamp_core is None:
                return self._json({"ok": False, "error": "打标模块未加载"}, 500)
            if not admin_ok(q.get("pass", [""])[0]):
                return self._json({"ok": False, "error": "口令不对"}, 403)
            with _lock:
                recs = stamp_core.query(q.get("q", [""])[0])
                return self._json({"ok": True, "config": stamp_core.config(), "stats": stamp_core.stats(),
                                   "alerts": stamp_core.alerts(), "records": recs[:500]})
        if path == "/api/stamp/export":
            if stamp_core is None:
                return self._json({"ok": False, "error": "打标模块未加载"}, 500)
            if not admin_ok(q.get("pass", [""])[0]):
                return self._json({"ok": False, "error": "口令不对"}, 403)
            fmt = q.get("fmt", ["csv"])[0]
            rows = stamp_core.export_rows("json" if fmt == "json" else "csv")
            if fmt == "json":
                return self._json({"ok": True, "rows": rows})
            text = "\ufeff" + "\r\n".join(rows)
            data = text.encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "text/csv; charset=utf-8")
            self.send_header("Content-Disposition", 'attachment; filename="sodafish-stamp-records.csv"')
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)
            return
        if path == "/api/orders":
            if not admin_ok(q.get("pass", [""])[0]):
                return self._json({"ok": False, "error": "口令不对"}, 403)
            with _lock:
                return self._json({"ok": True, "orders": [dict(o) for o in _orders]})
        if path == "/api/orders/lookup":
            no = str(q.get("no", [""])[0]).strip()
            token = str(q.get("token", [""])[0]).strip()
            if not no or not token:
                return self._json({"ok": False, "error": "单号或凭证不对"})
            with _lock:
                hit = next((o for o in _orders if o.get("order_no") == no and o.get("query_token") == token), None)
            if not hit:
                return self._json({"ok": False, "error": "没查到这张单子"})
            return self._json({"ok": True, "order": public_order(hit)})
        if path == "/api/orders/pickup":
            code = str(q.get("code", [""])[0]).strip()
            if not re.fullmatch(r"\d{4}", code):
                return self._json({"ok": False, "error": "取餐码是 4 位数字"})
            with _lock:
                hit = next((o for o in _orders if str(o.get("pickup_code", "")) == code), None)
            if not hit:
                return self._json({"ok": False, "error": "没查到这张取餐码"})
            return self._json({"ok": True, "pickup": public_pickup(hit)})
        if path.startswith("/api/"):
            return self._json({"error": "not found"}, 404)
        return self._static(path)

    def do_POST(self):
        path = urlparse(self.path).path
        b = self._body()
        if path == "/api/otp/send":
            return self.otp_send(b)
        if path == "/api/otp/verify":
            return self.otp_verify(b)
        if path == "/api/otp/config/set":
            return self.otp_config_set(b)
        if path == "/api/orders":
            return self.order_report(b)
        if path == "/api/orders/sync":
            return self.order_sync(b)
        if path == "/api/openpass/set":
            return self.openpass_set(b)
        if path == "/api/openpass/verify":
            return self.openpass_verify(b)
        if path == "/api/hours/set":
            return self.hours_set(b)
        if path == "/api/stamp/claim":
            return self.stamp_claim(b)
        if path == "/api/stamp/config/set":
            return self.stamp_config_set(b)
        if path == "/api/stamp/trace":
            return self.stamp_trace(b)
        return self._json({"error": "not found"}, 404)

    def openpass_set(self, b):
        """店主后台设置进店口令：口令有误/空口令拒绝，明文只落服务端文件。"""
        if not admin_ok(b.get("pass", "")):
            return self._json({"ok": False, "error": "店主口令不对"}, 403)
        v = str(b.get("open_pass", "") or "").strip()[:40]
        with _lock:
            _gate["pass"] = v
            save_gate()
        return self._json({"ok": True, "enabled": bool(v)})

    def hours_set(self, b):
        """店主后台设置循环营业时段：北京时间、可多段、可跨零点，保存后立即生效。"""
        global _hours
        if not admin_ok(b.get("pass", "")):
            return self._json({"ok": False, "error": "店主口令不对"}, 403)
        days = b.get("days")
        if not isinstance(days, list):
            return self._json({"ok": False, "error": "请选择营业日"})
        days = sorted(set(int(d) for d in days if str(d).isdigit() and 0 <= int(d) <= 6))
        wins = []
        raw = b.get("windows")
        if not isinstance(raw, list) or not raw:
            return self._json({"ok": False, "error": "请至少设置一个营业时段"})
        for w in raw[:8]:
            if not isinstance(w, dict):
                continue
            s, e = hm_to_min(w.get("start")), hm_to_min(w.get("end"))
            if s is None or e is None or s == e:
                return self._json({"ok": False, "error": "营业时段格式不对（HH:MM）"})
            wins.append({"start": min_to_hm(s), "end": min_to_hm(e)})
        if not wins:
            return self._json({"ok": False, "error": "请至少设置一个营业时段"})
        with _lock:
            _hours = {"enabled": bool(b.get("enabled")), "days": days, "windows": wins}
            save_hours()
        return self._json({"ok": True, "hours": hours_status()})

    def openpass_verify(self, b):
        """读者输口令：先判营业时段，打烊时口令正确也进不去；再核对口令，只回对/错。"""
        ip = self.client_address[0] if self.client_address else "?"
        now = time.time()
        hs = hours_status()
        if not hs["open"]:
            if not hs["enabled"]:
                pass  # 未启用营业限制，继续核对口令
            else:
                tip = "食堂已打烊，现在不开放进店哦～"
                if hs["next_open"]:
                    tip += "下次开门：" + hs["next_open"] + "（北京时间）"
                return self._json({"ok": False, "closed": True, "error": tip, "hours": hs})
        try:
            cnt, until = _pass_try.get(ip, (0, 0))
        except Exception:
            cnt, until = 0, 0
        if now < until:
            return self._json({"ok": False, "error": "试错太多次，请稍后再试", "retry_after": int(until - now)}, 429)
        with _lock:
            expected = str(_gate.get("pass", DEFAULT_OPEN_PASS) or "")
        got = str(b.get("open_pass", "") or "")
        if expected and got.strip() == expected:
            _pass_try.pop(ip, None)
            return self._json({"ok": True})
        cnt = int(cnt or 0) + 1
        _pass_try[ip] = (cnt, now + 60) if cnt >= 5 else (cnt, 0)
        return self._json({"ok": False, "error": "口令不对，再想想～"})

    def order_report(self, b):
        """读者下单后自动上报：同一 order_no 幂等覆盖，不重复入账。"""
        no = str(b.get("order_no", "")).strip()
        if not no or not b.get("query_token"):
            return self._json({"ok": False, "error": "订单信息不完整"})
        o = {
            "order_no": no,
            "query_token": str(b.get("query_token", "")).strip(),
            "pickup_code": str(b.get("pickup_code", "")).strip(),
            "book_ids": b.get("book_ids") if isinstance(b.get("book_ids"), list) else [],
            "item_count": int(b.get("item_count") or 0),
            "total_cents": int(b.get("total_cents") or 0),
            "nickname": b.get("nickname"),
            "reader_note": b.get("reader_note"),
            "qq": str(b.get("qq", "")).strip(),
            "status": b.get("status") or "待核对",
            "delivery": b.get("delivery"),
            "created_at": b.get("created_at") or time.strftime("%Y-%m-%dT%H:%M:%S"),
        }
        with _lock:
            idx = next((i for i, x in enumerate(_orders) if x.get("order_no") == no), -1)
            if idx >= 0:
                _orders[idx] = o
            else:
                _orders.append(o)
                if len(_orders) > MAX_ORDERS:
                    del _orders[:-MAX_ORDERS]
            save_orders()
        return self._json({"ok": True, "count": len(_orders)})

    def order_sync(self, b):
        """店主发放/驳回后把最新状态整份回写，所有设备立即看到同一份账本。"""
        if not admin_ok(b.get("pass")):
            return self._json({"ok": False, "error": "口令不对"}, 403)
        rows = b.get("orders")
        if not isinstance(rows, list):
            return self._json({"ok": False, "error": "订单数据不对"})
        clean = [dict(x) for x in rows if isinstance(x, dict) and x.get("order_no")]
        with _lock:
            _orders[:] = clean[-MAX_ORDERS:]
            save_orders()
        return self._json({"ok": True, "count": len(_orders)})

    def otp_config_set(self, b):
        """店主设置邮箱验证开关；与书目上架状态完全解耦。"""
        if not admin_ok(b.get("pass", "")):
            return self._json({"ok": False, "error": "口令不对"}, 403)
        global _otp_config
        with _lock:
            _otp_config = {"enabled": bool(b.get("enabled", True))}
            save_otp_config()
        return self._json({"ok": True, "enabled": _otp_config["enabled"]})

    def stamp_claim(self, b):
        """读者领餐打标：必须凭单号+查询凭证在服务端权威账本核对到真实订单，
           才生成唯一领取编号并留痕；凭证不对/订单不存在一律拒绝（杜绝自产二传）。"""
        if stamp_core is None:
            return self._json({"ok": False, "error": "打标模块未加载"}, 500)
        cfg = stamp_core.config()
        if not cfg.get("enabled", True):
            return self._json({"ok": False, "error": "打标未开启"})
        no = str(b.get("order_no", "") or "").strip()
        token = str(b.get("token", "") or "").strip()
        ip = self.client_address[0] if self.client_address else "?"
        ua = self.headers.get("User-Agent", "")
        with _lock:
            order = stamp_core.find_order(_orders, no, token)
            if not order:
                return self._json({"ok": False, "error": "单号或凭证不对，无法生成领取编号"})
            if order.get("status") != "已发放":
                return self._json({"ok": False, "error": "订单尚未发放，请稍后再领"})
            rec, err = stamp_core.issue(BASE, order, ip, ua, source="canteen")
        if err:
            return self._json({"ok": False, "error": err})
        return self._json({"ok": True, "stamp": rec["stamp"], "uid": rec["uid"],
                           "hash": rec["hash"], "label": cfg.get("label", "专属领取编号"),
                           "show_stamp": bool(cfg.get("show_stamp", True))})

    def stamp_config_set(self, b):
        if stamp_core is None:
            return self._json({"ok": False, "error": "打标模块未加载"}, 500)
        if not admin_ok(b.get("pass", "")):
            return self._json({"ok": False, "error": "口令不对"}, 403)
        d = {k: b[k] for k in stamp_core.DEFAULT_CONFIG if k in b}
        with _lock:
            cfg = stamp_core.set_config(BASE, d)
        return self._json({"ok": True, "config": cfg})

    def stamp_trace(self, b):
        if stamp_core is None:
            return self._json({"ok": False, "error": "打标模块未加载"}, 500)
        if not admin_ok(b.get("pass", "")):
            return self._json({"ok": False, "error": "口令不对"}, 403)
        text = str(b.get("text", "") or "")[:200000]
        hits = stamp_core.trace(text)
        return self._json({"ok": True, "hits": hits, "count": len(hits)})

    def otp_send(self, b):
        qq = re.sub(r"\s", "", str(b.get("qq", "")))
        if not re.fullmatch(r"[0-9]{5,12}", qq):
            return self._json({"ok": False, "error": "先填 5~12 位 QQ 号"})
        now = time.time()
        with _lock:
            last = float(_state["sent"].get(qq, 0))
            if now - last < COOLDOWN:
                return self._json({"ok": False, "retry_after": int(COOLDOWN - (now - last)) + 1, "error": "操作有点频繁，请稍后再试"}, 429)
            daykey = DAY() + "|" + qq
            if int(_state["daily"].get(daykey, 0)) >= DAILY_LIMIT:
                return self._json({"ok": False, "code": "OTP_DAILY_LIMIT", "error": "今天申请次数已用完，明天再试或联系店主"})
            code = "%0*d" % (CODE_LEN, secrets.randbelow(10 ** CODE_LEN))
            ok, err, mode = send_mail(qq, code)
            if not ok:
                return self._json({"ok": False, "error": "邮件发送失败，请稍后再试或联系店主"})
            _state["codes"][qq] = {"code": code, "exp": now + TTL}
            _state["sent"][qq] = now
            _state["daily"][daykey] = int(_state["daily"].get(daykey, 0)) + 1
            save_state()
        print("[OTP] send qq=%s mode=%s" % (qq, mode), flush=True)
        return self._json({"ok": True, "ttl": TTL, "cooldown": COOLDOWN, "msg": "领取码已发到 " + qq + "@qq.com"})

    def otp_verify(self, b):
        qq = re.sub(r"\s", "", str(b.get("qq", "")))
        code = re.sub(r"\s", "", str(b.get("code", "")))
        if not re.fullmatch(r"[0-9]{5,12}", qq) or not re.fullmatch(r"[0-9]{%d}" % CODE_LEN, code):
            return self._json({"error": "领取码不对或已过期"})
        with _lock:
            rec = _state["codes"].get(qq)
            if not rec or rec.get("code") != code or rec.get("exp", 0) < time.time():
                return self._json({"error": "领取码不对或已过期"})
            del _state["codes"][qq]   # 一次性：验证通过即作废
            save_state()
        grant = secrets.token_urlsafe(18)
        return self._json({"ok": True, "grant": grant})

    def _static(self, path):
        if path == "/":
            path = "/index.html"
        rel = unquote(path).lstrip("/")
        fp = os.path.normpath(os.path.join(BASE, rel))
        # 敏感文件永不对外托管：发信凭证、验证码状态、服务端源码
        blocked = {"config.json", "otp_state.json", "otp_state.json.tmp", "server.py",
                   "orders_shared.json", "orders_shared.json.tmp", "openpass_state.json", "openpass_state.json.tmp",
                   "business_hours.json", "business_hours.json.tmp",
                   "otp_config.json", "otp_config.json.tmp",
                   "stamp_records.json", "stamp_records.json.tmp",
                   "stamp_config.json", "stamp_config.json.tmp"}
        if os.path.basename(fp) in blocked or fp.endswith(".py") or fp.endswith(".tmp"):
            return self._json({"error": "not found"}, 404)
        if not fp.startswith(BASE + os.sep) or not os.path.isfile(fp):
            return self._json({"error": "not found"}, 404)
        ctype = mimetypes.guess_type(fp)[0] or "application/octet-stream"
        if ctype.startswith("text/") or "javascript" in ctype or "json" in ctype:
            ctype += "; charset=utf-8"
        data = open(fp, "rb").read()
        self.send_response(200)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(data)))
        self.end_headers()
        self.wfile.write(data)


if __name__ == "__main__":
    load_all()
    mode = "SMTP" if mail_ready() else "MOCK(未配置发信凭证)"
    print("SodaFish OTP server on :%d  mail=%s" % (PORT, mode), flush=True)
    ThreadingHTTPServer(("0.0.0.0", PORT), Handler).serve_forever()
