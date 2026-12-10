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
import os, json, time, secrets, threading, smtplib, ssl, re, mimetypes, hashlib
import urllib.request, urllib.error
from datetime import datetime, timedelta, timezone
from http.server import ThreadingHTTPServer, BaseHTTPRequestHandler
from email.mime.text import MIMEText
from email.mime.multipart import MIMEMultipart
from email.header import Header
from email.utils import formataddr
from html import escape as _html_escape
from urllib.parse import urlparse, unquote, parse_qs, quote, urlencode
import epub_service as EPS

BASE = os.path.dirname(os.path.abspath(__file__))
PORT = int(os.environ.get("PORT", "3000"))
STATE_FILE = os.path.join(BASE, "otp_state.json")
CONFIG_FILE = os.path.join(BASE, "config.json")
ORDERS_FILE = os.path.join(BASE, "orders_shared.json")
GATE_FILE = os.path.join(BASE, "openpass_state.json")
HOURS_FILE = os.path.join(BASE, "business_hours.json")
OTP_CONFIG_FILE = os.path.join(BASE, "otp_config.json")
PLATE_FILE = os.path.join(BASE, "plate_state.json")   # 餐牌号计数器：全店唯一、按下单顺序发放
ACCOUNTS_FILE = os.path.join(BASE, "accounts.json")   # 登录账号库：QQ号 -> 档案（密码只存散列，绝不明文）
SITE_FILE = os.path.join(BASE, "site_control.json")   # 门禁：整站装修锁 / 单区锁（只锁「今日限定」，不动主菜单）
SESSION_FILE = os.path.join(BASE, "meal_sessions.json")  # 场次：一批菜 + 时间窗 + 玩法（限时 / 限量答题）
EPUB_DIR = os.path.join(BASE, "epub_store")              # 站内 EPUB 原件（仅服务端可读，静态托管已屏蔽）
EPUB_META_FILE = os.path.join(BASE, "epub_editions.json")  # 多版本元数据 + 下载计数
DEFAULT_OPEN_PASS = "鱼鱼咕嘟12"
# 出餐口领取密码：食堂后台做同源代理，密码本身仍只存在出餐口服务端
GATE_BASE = os.environ.get("GATE_BASE", "https://book-stamp-trace.app.workbuddy.host").rstrip("/")
GATE_ADMIN_KEY = os.environ.get("GATE_ADMIN_KEY", "nanafish")
GATE_SHARE = os.environ.get("GATE_SHARE", "WIBFHVAXWJ")   # 出餐口所有后台接口都要求 sharecode
_PWD_ALPHABET = "23456789ACDEFGHJKLMNPQRSTUVWXYZ"   # 与出餐口一致：去掉 0O1IB 等易混字符
# 默认营业：每天 09:00–22:00（北京时间），循环固定时段；后台可改。
# days 用 Python weekday：0=周一 … 6=周日；windows 可多段，end<=start 表示跨零点。
DEFAULT_HOURS = {"enabled": True, "days": [0, 1, 2, 3, 4, 5, 6],
                 "windows": [{"start": "09:00", "end": "22:00"}]}

# 标题沿用图一格式：【店名】您的XX码：具体验证码（5分钟内有效）
# 用 {code} 占位，发送时填入真实验证码；{code} 前的前缀同时用于判断邮件类型。
MAIL_SUBJECT = "【小鱼开饭啦】您的领取码：{code}（5分钟内有效）"
MAIL_BODY_TMPL = "各位小鱼宝宝，记得及时保存你的领取码~\n\n你的领取码：{code}\n请在 5 分钟内到食堂餐盘填入，超时需重新发送。\n\n—— 小鱼小食堂"
# 免密码登录验证码：与「领取码」分开的邮件模板和独立状态命名空间，互不干扰
AUTH_MAIL_SUBJECT = "【小鱼小食堂】您的登录验证码：{code}（5分钟内有效）"
AUTH_MAIL_BODY_TMPL = "欢迎光临小鱼小食堂~\n\n你的登录验证码：{code}\n请在 5 分钟内填入，用于免密码登录并自动关联你的订单与书单。\n如非本人操作请忽略。\n\n—— 小鱼小食堂"
# 重置密码验证码：与登录码文案、用途隔离，避免拿登录码改密码
AUTH_RESET_SUBJECT = "【小鱼小食堂】您的重置验证码：{code}（5分钟内有效）"
AUTH_RESET_BODY_TMPL = "小鱼小食堂 · 重置密码\n\n你的重置验证码：{code}\n请在 5 分钟内填入，用于设置新的 4~6 位数字密码。\n如非本人操作请忽略，你的原密码不会被修改。\n\n—— 小鱼小食堂"

# ── 蓝色系卡片式验证码邮件 ────────────────────────────────────────────
# 邮件客户端会剥离 <style>，故全部内联；用 table 布局而非 flex/grid；
# 配色取自食堂自身的蓝：深 #2e5a7c / 中 #3b6b8c / 浅 #eaf3fa / 边 #c6d9e8。
# 用 __TOKEN__ 占位替换，避免与 CSS 的 { } 和 width:100% 冲突。
MAIL_HTML_TMPL = """<div style="margin:0;padding:0;background-color:#eef2f7;">
<table role="presentation" width="100%" cellpadding="0" cellspacing="0" border="0" style="background-color:#eef2f7;padding:26px 12px;">
<tr><td align="center" valign="top">
<table role="presentation" width="100%" cellpadding="0" cellspacing="0" border="0" style="width:100%;max-width:520px;background-color:#f7fafc;border:1px solid #d5e3ef;border-radius:14px;padding:26px 24px 22px;font-family:-apple-system,BlinkMacSystemFont,'Segoe UI','PingFang SC','Microsoft YaHei',sans-serif;">
<tr><td style="padding:0 0 2px 0;">
<div style="color:#3b6b8c;font-size:13px;font-weight:bold;letter-spacing:.6px;">🐟 小鱼小食堂 · 邮箱安全验证</div>
</td></tr>
<tr><td style="padding:14px 0 0 0;">
<div style="color:#35485a;font-size:21px;font-weight:bold;line-height:1.5;">__TITLE__</div>
</td></tr>
<tr><td style="padding:16px 0 0 0;">
<div style="color:#6b7885;font-size:14px;line-height:1.9;">您好（QQ <span style="color:#2e6da4;text-decoration:underline;">__QQ__</span>），请在页面中输入以下 6 位__LABEL__完成校验：</div>
</td></tr>
<tr><td style="padding:18px 0 0 0;">
<table role="presentation" width="100%" cellpadding="0" cellspacing="0" border="0" style="background-color:#eaf3fa;border:1px solid #c6d9e8;border-radius:10px;">
<tr><td align="center" style="padding:22px 10px;">
<div style="color:#2e5a7c;font-size:34px;font-weight:bold;letter-spacing:10px;white-space:nowrap;font-family:'Courier New',Consolas,monospace;">__CODE__</div>
</td></tr></table>
</td></tr>
<tr><td style="padding:18px 0 0 0;">
<div style="border-top:1px dashed #d9e6f1;padding-top:14px;color:#8e99a6;font-size:12.5px;line-height:2;">
· 验证码 5 分钟内有效，且仅限本次操作使用。<br>
· 请勿向任何人转发或泄露此验证码。<br>
· 若非您本人发起，请直接忽略本邮件。
</div>
</td></tr>
<tr><td align="center" style="padding:18px 0 0 0;">
<div style="color:#a9bccd;font-size:11px;letter-spacing:2px;">SodaFish Canteen · 小鱼小食堂</div>
</td></tr>
</table>
</td></tr></table></div>"""

_MAIL_KINDS = {
    "pickup": ("确认下单，验证 QQ 邮箱", "领取码"),
    "login":  ("登录并验证 QQ 邮箱", "登录验证码"),
    "reset":  ("重置密码，验证 QQ 邮箱", "重置验证码"),
}


def mail_kind_of(subject):
    """由邮件主题判断是哪一类验证码，用于选卡片标题/名称。
    标题含 {code} 具体验证码，故按 {code} 之前的固定前缀匹配，不再全等比较。"""
    s = subject or ""
    if AUTH_RESET_SUBJECT.split("{code}")[0] in s:
        return "reset"
    if AUTH_MAIL_SUBJECT.split("{code}")[0] in s:
        return "login"
    return "pickup"


def build_mail_html(qq, code, subject=None):
    """生成蓝色卡片式验证码邮件 HTML（纯内联 + table，兼容 QQ 邮箱手机端）。"""
    title, label = _MAIL_KINDS[mail_kind_of(subject)]
    return (MAIL_HTML_TMPL
            .replace("__TITLE__", _html_escape(title))
            .replace("__QQ__", _html_escape(str(qq)))
            .replace("__LABEL__", _html_escape(label))
            .replace("__CODE__", _html_escape(str(code))))


TTL = 300           # 验证码统一 5 分钟（领取码/登录/重置共用）
COOLDOWN = 60       # 同 QQ 重发冷却 60 秒
DAILY_LIMIT = 3     # 同 QQ 每日最多 3 次
CODE_LEN = 6
AUTH_COOLDOWN = 60  # 登录验证码重发冷却
AUTH_DAILY_LIMIT = 5  # 登录验证码每日上限（比领取码宽松）

_lock = threading.Lock()
_state = {"codes": {}, "sent": {}, "daily": {}, "auth_codes": {}, "auth_sent": {}, "auth_daily": {}}   # codes[qq|book]= {code,exp}; sent[qq]=ts; daily[date|qq]=n; auth_* 为登录验证码独立命名空间
_config = {}
_orders = []   # 跨设备共享订单账本：每个用户下单后上报，店主后台统一读取/发放/回写
MAX_ORDERS = 3000
_gate = {"pass": DEFAULT_OPEN_PASS, "epoch": 1}   # 进店口令权威值：明文只存服务端内存/文件，绝不下发浏览器
_pass_try = {}   # 进店口令试错限流：ip -> [失败次数, 下次可试时间戳]
_hours = dict(DEFAULT_HOURS)   # 营业时段权威值：服务端按北京时间精确判定，循环每天/每周
_otp_config = {"enabled": True}  # 邮箱验证独立开关：不依赖任何书目上架状态
_plate_next = 1   # 下一个餐牌号（整数，展示时补零）；写入订单时原子递增，绝不重复
_accounts = {"users": {}}   # 登录账号库：qq -> {salt, pin_hash, nickname, created, banned, tokens:{tok:exp}}
_epub = {"editions": {}, "downloads": {}}  # code -> [版本...]；editionId -> 下载次数
ACCOUNT_TOKEN_TTL = 7 * 24 * 3600   # 登录令牌 7 天有效；口令每次进店仍须手动输入
_auth_try = {}   # 登录/注册/店长通道试错限流：ip -> [失败次数, 下次可试时间戳]
CN_TZ = timezone(timedelta(hours=8))   # 固定北京时间，不受服务器所在时区影响

# 门禁：整站锁（装修页）+ 单区锁（只锁今日限定）。默认全关——上线不打断任何现有访客。
_site = {"locked": False,
         "title": "小食堂正在备菜中",
         "message": "主厨正在后厨忙活，收拾好就开门，过会儿再来逛逛～",
         "section_locked": False}
# 场次：一个场次 = 一批菜 + 一个时间窗 + 一种玩法。时间存毫秒时间戳（跨时区无歧义），
# 到点上下架由服务端时间实时判定，不依赖任何页面开着。
_sessions = []

DAY = lambda: time.strftime("%Y-%m-%d", time.localtime())


def load_epub():
    """加载 EPUB 多版本元数据；原件目录若不存在则建好。"""
    global _epub
    try:
        if os.path.exists(EPUB_META_FILE):
            d = json.load(open(EPUB_META_FILE, encoding="utf-8"))
            if isinstance(d, dict):
                _epub["editions"] = d.get("editions") if isinstance(d.get("editions"), dict) else {}
                _epub["downloads"] = d.get("downloads") if isinstance(d.get("downloads"), dict) else {}
    except Exception:
        pass
    try:
        os.makedirs(EPUB_DIR, exist_ok=True)
    except Exception:
        pass


def save_epub():
    tmp = EPUB_META_FILE + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(_epub, f, ensure_ascii=False)
    os.replace(tmp, EPUB_META_FILE)


def _has_entitlement(qq, code):
    """按书授权：订单里买过/领过这本书（且未作废）即视为拥有。调用处须持 _lock。"""
    code = str(code or "").strip()
    if not qq or not code:
        return False
    for o in _orders:
        if str(o.get("qq") or "") != qq:
            continue
        if str(o.get("status") or "") in ("已取消", "作废", "无效"):
            continue
        for c in (o.get("book_ids") or []):
            if str(c) == code:
                return True
    return False


def load_all():
    global _state, _config, _orders, _gate, _hours, _plate_next, _accounts, _site, _sessions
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
                _gate = {"pass": str(data.get("pass") or ""),
                         "epoch": int(data.get("epoch") or 1)}
        except Exception:
            pass
    # 门禁：文件不存在 / 坏了都按「全关」起步，绝不把读者挡在门外
    if os.path.exists(SITE_FILE):
        try:
            data = json.load(open(SITE_FILE, encoding="utf-8"))
            if isinstance(data, dict):
                _site.update({
                    "locked": bool(data.get("locked")),
                    "title": str(data.get("title") or _site["title"])[:60],
                    "message": str(data.get("message") or _site["message"])[:400],
                    "section_locked": bool(data.get("section_locked")),
                })
        except Exception:
            pass
    if os.path.exists(SESSION_FILE):
        try:
            data = json.load(open(SESSION_FILE, encoding="utf-8"))
            if isinstance(data, dict) and isinstance(data.get("sessions"), list):
                _sessions = [x for x in data["sessions"] if isinstance(x, dict) and x.get("id")]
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
    # 餐牌号计数器：取「文件值」与「账本里已发最大号」的较大者，重启不重号
    if os.path.exists(PLATE_FILE):
        try:
            data = json.load(open(PLATE_FILE, encoding="utf-8"))
            n = int(data.get("next") or 1)
            if n > _plate_next:
                _plate_next = n
        except Exception:
            pass
    # 登录账号库：只取合法档案，坏了当空库起步
    if os.path.exists(ACCOUNTS_FILE):
        try:
            data = json.load(open(ACCOUNTS_FILE, encoding="utf-8"))
            if isinstance(data, dict) and isinstance(data.get("users"), dict):
                _accounts = {"users": data["users"]}
        except Exception:
            pass
    load_p12()
    load_epub()


def save_orders():
    try:
        tmp = ORDERS_FILE + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(_orders[-MAX_ORDERS:], f, ensure_ascii=False)
        os.replace(tmp, ORDERS_FILE)
    except Exception as e:
        print("save_orders error:", e)


def save_plate():
    try:
        tmp = PLATE_FILE + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump({"next": _plate_next}, f, ensure_ascii=False)
        os.replace(tmp, PLATE_FILE)
    except Exception as e:
        print("save_plate error:", e)


def next_plate():
    """发下一个餐牌号：跳过账本里已存在的号，保证全店唯一、按顺序递增。调用处须持 _lock。"""
    global _plate_next
    used = set()
    for x in _orders:
        p = x.get("plate_no")
        if isinstance(p, int):
            used.add(p)
    n = _plate_next
    while n in used:
        n += 1
    _plate_next = n + 1
    save_plate()
    return n


def ensure_plates():
    """给账本里还没领餐牌号的订单补号（按账本顺序，即下单顺序）。调用处须持 _lock。"""
    changed = False
    for x in _orders:
        if not isinstance(x.get("plate_no"), int):
            x["plate_no"] = next_plate()
            changed = True
    if changed:
        save_orders()
    return changed


def admin_ok(passwd):
    expected = str(_config.get("admin_pass") or "nanafish")
    return str(passwd or "") == expected


class _NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


_GATE_OPENER = urllib.request.build_opener(_NoRedirect)


def _gate_request(path, fields=None, timeout=12):
    """食堂后台 → 出餐口后台的服务端调用（浏览器不跨域，也不接触出餐口密钥）。"""
    sep = "&" if "?" in path else "?"
    url = GATE_BASE + path + sep + "sharecode=" + quote(GATE_SHARE, safe="")
    data = urlencode(fields).encode("utf-8") if fields else None
    req = urllib.request.Request(url, data=data, method="POST" if data is not None else "GET",
                                 headers={"User-Agent": "sodafish-admin/1.0",
                                          "Content-Type": "application/x-www-form-urlencoded; charset=utf-8"})
    try:
        with _GATE_OPENER.open(req, timeout=timeout) as r:
            return r.read().decode("utf-8", "replace")
    except urllib.error.HTTPError as he:
        # 出餐口后台保存成功后是 303 跳回管理页；不跟随跳转即可拿到成功状态
        if data is not None and he.code in (301, 302, 303, 307, 308):
            return ""
        raise


def gate_dlp_state():
    """读出餐口当前领取密码：全店默认 + 每本书独立密码。"""
    body = _gate_request("/api/dlpass?key=" + quote(GATE_ADMIN_KEY, safe=""))
    d = json.loads(body)
    if not d.get("ok"):
        raise ValueError(d.get("error") or "出餐口没有返回密码")
    return {"default": str(d.get("default") or ""), "books": d.get("books") or {}}


def gate_dlp_change(op, code="", pwd="", title=""):
    """换密码：roll_all / roll_default / roll_one / set / clear。"""
    code = re.sub(r"[^0-9A-Za-z_-]", "", str(code or "")).upper()[:24]
    pwd = re.sub(r"[^0-9A-Za-z_-]", "", str(pwd or ""))[:20]
    title = re.sub(r"[\x00-\x1f\x7f]", "", str(title or "")).strip()[:60]
    key = quote(GATE_ADMIN_KEY, safe="")
    if op == "roll_all":
        _gate_request("/dlpass/roll?key=" + key, {"scope": "all"})
    elif op == "roll_default":
        _gate_request("/dlpass/roll?key=" + key, {"scope": "def"})
    elif op == "roll_one":
        if not code:
            raise ValueError("没有选书目")
        new = "".join(secrets.choice(_PWD_ALPHABET) for _ in range(6))
        _gate_request("/dlpass/set?key=" + key,
                      {"code": code, "pwd": new, "title": title, "op": "save"})
        return new
    elif op in ("set", "clear"):
        if not code:
            raise ValueError("没有选书目")
        _gate_request("/dlpass/set?key=" + key,
                      {"code": code, "pwd": pwd, "title": title,
                       "op": "clear" if op == "clear" else "save"})
    else:
        raise ValueError("未知操作")
    return ""


# ---------- 登录账号系统 ----------
# 账号=QQ号，密码=4~6 位纯数字（PIN），与参考站一致；服务端只存「盐+sha256」散列。
# 登录成功发 7 天令牌；进店口令仍是每次手动输入——账号+口令双钥都对了才放行。

def save_accounts():
    try:
        tmp = ACCOUNTS_FILE + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(_accounts, f, ensure_ascii=False)
        os.replace(tmp, ACCOUNTS_FILE)
    except Exception as e:
        print("save_accounts error:", e)


def _hash_pin(salt, pin):
    return hashlib.sha256((str(salt) + ":" + str(pin)).encode("utf-8")).hexdigest()


def _mask_email(qq):
    """脱敏邮箱：139****88@qq.com。前端只展示这个，不回显完整地址。"""
    s = str(qq or "")
    if len(s) < 5:
        return "***@qq.com"
    return s[:3] + "****" + s[-2:] + "@qq.com"


def _acct_state(u):
    """账号状态机（对齐电子鸡排店并扩展）：
    new / legacy_no_pin / active / otp_only / reset_required / banned。
    - active=有密码可直登；otp_only=免密建号，只能用验证码或补设密码；
    - reset_required=店主清空了密码，强制重设后才能用密码登录；
    - legacy_no_pin 由 auth_status 结合历史订单判定（见该函数）。"""
    if not u:
        return "new"
    if u.get("banned"):
        return "banned"
    if u.get("pin_cleared"):
        return "reset_required"
    if not str(u.get("pin_hash") or ""):
        return "otp_only"
    return "active"


def _token_exp(tok):
    """令牌到期时间戳（秒）。找不到返回 0。调用处须持 _lock。"""
    now = time.time()
    for u in _accounts["users"].values():
        toks = u.get("tokens") if isinstance(u.get("tokens"), dict) else {}
        exp = toks.get(tok)
        if isinstance(exp, (int, float)) and exp > now:
            return int(exp)
    return 0


def _auth_limited(ip):
    """登录/注册/店长通道共用限流：5 次失败锁 60 秒。返回 None 或 (retry_after, 提示)。"""
    now = time.time()
    try:
        cnt, until = _auth_try.get(ip, (0, 0))
    except Exception:
        cnt, until = 0, 0
    if now < until:
        return int(until - now)
    return None


def _auth_fail(ip):
    now = time.time()
    try:
        cnt, _ = _auth_try.get(ip, (0, 0))
    except Exception:
        cnt = 0
    cnt = int(cnt or 0) + 1
    _auth_try[ip] = (cnt, now + 60) if cnt >= 5 else (cnt, 0)


def _auth_clear(ip):
    _auth_try.pop(ip, None)


def _issue_token(u):
    """给账号发新令牌并顺手清过期令牌。调用处须持 _lock。"""
    now = time.time()
    toks = u.get("tokens") if isinstance(u.get("tokens"), dict) else {}
    toks = {t: exp for t, exp in toks.items() if isinstance(exp, (int, float)) and exp > now}
    tok = secrets.token_hex(32)
    toks[tok] = now + ACCOUNT_TOKEN_TTL
    u["tokens"] = dict(list(toks.items())[-20:])   # 每号最多留 20 个活动令牌
    return tok


def _user_by_token(tok):
    """按令牌找账号（过期令牌视为无效）。调用处须持 _lock。"""
    if not tok:
        return None
    now = time.time()
    for u in _accounts["users"].values():
        toks = u.get("tokens") if isinstance(u.get("tokens"), dict) else {}
        exp = toks.get(tok)
        if isinstance(exp, (int, float)) and exp > now:
            return u
    return None


def save_gate():
    try:
        tmp = GATE_FILE + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(_gate, f, ensure_ascii=False)
        os.replace(tmp, GATE_FILE)
    except Exception as e:
        print("save_gate error:", e)


def save_site():
    try:
        tmp = SITE_FILE + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(_site, f, ensure_ascii=False)
        os.replace(tmp, SITE_FILE)
    except Exception as e:
        print("save_site error:", e)


def save_sessions():
    try:
        tmp = SESSION_FILE + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump({"sessions": _sessions}, f, ensure_ascii=False)
        os.replace(tmp, SESSION_FILE)
    except Exception as e:
        print("save_sessions error:", e)


def now_ms():
    return int(time.time() * 1000)


def session_status(s, ts=None):
    """场次状态：upcoming / active / ended。纯按服务端时间算，到点自动上下架，
    不依赖定时任务，也不怕进程重启——时间就是唯一权威。"""
    ts = now_ms() if ts is None else int(ts)
    try:
        start = int(s.get("startAtMs") or 0)
        end = int(s.get("endAtMs") or 0)
    except Exception:
        return "ended"
    if s.get("ended"):
        return "ended"
    if ts < start:
        return "upcoming"
    if ts >= end:
        return "ended"
    return "active"


def claim_count(sid):
    """该场次已被领走几个名额：以账号库里的凭证为准，一人一场一份。
    调用处须持 _lock。"""
    n = 0
    for u in _accounts["users"].values():
        cl = u.get("claims") if isinstance(u.get("claims"), dict) else {}
        if sid in cl:
            n += 1
    return n


def session_public(s, qq=""):
    """对外场次：不下发答案；限量场次在结束前只给题面。
    已登录读者额外带 my_claim（我领到第几号），前端据此显示「已领取」。"""
    ts = now_ms()
    st = session_status(s, ts)
    sid = str(s.get("id"))
    quota = int(s.get("quota") or 0)
    used = claim_count(sid)
    mine = None
    if qq:
        u = _accounts["users"].get(qq) or {}
        cl = u.get("claims") if isinstance(u.get("claims"), dict) else {}
        mine = cl.get(sid)
    return {
        "id": sid,
        "name": str(s.get("name") or "今日限定")[:40],
        "mode": "limited" if s.get("mode") == "limited" else "timed",
        "status": st,
        "note": str(s.get("note") or "")[:200],
        "startAtMs": int(s.get("startAtMs") or 0),
        "endAtMs": int(s.get("endAtMs") or 0),
        "quota": quota,
        "claimed": used,
        "remaining": max(0, quota - used) if quota > 0 else None,
        "question": str(s.get("question") or "")[:120] if st != "ended" else "",
        "items": [str(c) for c in (s.get("items") or [])][:60],
        "my_claim": mine if isinstance(mine, dict) else None,
        "server_now": ts,
    }


def site_public():
    return {
        "locked": bool(_site.get("locked")),
        "title": str(_site.get("title") or ""),
        "message": str(_site.get("message") or ""),
        "section_locked": bool(_site.get("section_locked")),
    }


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
        "plate_no": o.get("plate_no"),
        "item_count": o.get("item_count", 0),
        "total_cents": o.get("total_cents", 0),
        "status": o.get("status", "待核对"),
        "picked_at": o.get("picked_at"),
        "delivery": o.get("delivery"),
        "created_at": o.get("created_at", ""),
    }


def public_pickup(o):
    """按取餐码查进度：只返回书目/状态，不暴露凭证、QQ、链接等隐私。"""
    books = [{"code": c, "title": ""} for c in (o.get("book_ids") or [])]
    return {
        "found": True,
        "order_no": o.get("order_no", ""),
        "plate_no": o.get("plate_no"),
        "status": o.get("status", "待核对"),
        "item_count": o.get("item_count", 0),
        "books": books,
        "created_at": o.get("created_at", ""),
    }



# ==========================================================
# P1 / P2 增设：文案表 / 经营台账 / 心愿排产 / 账号风控 / 溯源检测
# 以上既有逻辑一律不动，这里只做追加；读者端不登录、不点开就完全无感。
# ==========================================================
COPY_FILE = os.path.join(BASE, "page_copy.json")     # 文案表：key -> {v, hidden}
WISH_FILE = os.path.join(BASE, "wish_queue.json")    # 备菜队列 + 阈值 + 已入库
RISK_FILE = os.path.join(BASE, "risk_state.json")    # 设备指纹 / 行为留痕
TRACE_MAX = 100 * 1024 * 1024                        # 溯源上传上限 100 MB

COPY_DEFAULTS = [
    ("shopTitle", "SodaFish 小食堂", "店招"),
    ("notice", "今日主菜已上齐，慢慢挑，别着急～\n每周五晚八点更新菜单。", "公告板"),
    ("menuTitle", "今日菜单 · 主厨手选", "主页"),
    ("sessionTitle", "今日限定 · 出餐窗口", "主页"),
    ("wishTitle", "食客心愿榜", "主页"),
    ("tableTitle", "我的餐桌", "主页"),
    ("pickupHint", "取餐码请收好，凭码到出餐口取专属副本", "取餐码"),
    ("footerNote", "谢谢你来吃饭，下次见 🐟", "页脚"),
    ("claimOk", "领到啦，已记到你的账号里", "今日限定"),
    ("soldOut", "本场限量名额已领完", "今日限定"),
    ("lockTitle", "小食堂正在备菜中", "门禁"),
    ("lockBody", "主厨正在后厨忙活，收拾好就开门，过会儿再来逛逛～", "门禁"),
    ("otpHint", "收不到信？看看垃圾箱，或稍等 60 秒再试", "登录"),
    ("pinHint", "四位数字，只有你自己知道", "登录"),
    ("copyNote", "专属副本含身份指纹，请勿外传", "我的餐桌"),
    ("adminKicker", "SODAFISH · OWNER DESK", "后台"),
]
COPY_DEF = {k: v for k, v, _src in COPY_DEFAULTS}
COPY_SRC = {k: src for k, _v, src in COPY_DEFAULTS}
COPY_CATS = ["主菜", "甜点", "汤品", "其他"]

_copy = {}   # 只存「与默认不同的覆盖」；没改过就是空，减少脏数据
_wish = {"threshold": 10, "queue": [], "done": [], "updated": 0}
_risk = {"devices": {}, "logins": {}}
_qpin_try = {}   # 4 位查询密码试错限流：ip -> [失败次数, 下次可试时间戳]


def _save_json_atomic(path, obj):
    """原子写：先写 .tmp 再 replace，断电也不会留半截文件。"""
    try:
        tmp = path + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(obj, f, ensure_ascii=False)
        os.replace(tmp, path)
    except Exception as e:
        print("save %s error:" % os.path.basename(path), e)


def load_p12():
    """读取 P1/P2 三个状态文件；坏了就当没配过，绝不因此起不来。"""
    global _copy, _wish, _risk
    if os.path.exists(COPY_FILE):
        try:
            d = json.load(open(COPY_FILE, encoding="utf-8"))
            ks = d.get("keys") if isinstance(d, dict) else None
            if isinstance(ks, dict):
                got = {}
                for k, v in ks.items():
                    if k in COPY_DEF and isinstance(v, dict):
                        got[k] = {"v": str(v.get("v", ""))[:4000],
                                  "hidden": bool(v.get("hidden"))}
                _copy = got
        except Exception as e:
            print("load page_copy error:", e)
    if os.path.exists(WISH_FILE):
        try:
            d = json.load(open(WISH_FILE, encoding="utf-8"))
            if isinstance(d, dict):
                th = int(d.get("threshold") or 10)
                _wish = {
                    "threshold": max(1, min(99, th)),
                    "queue": [q for q in (d.get("queue") or []) if isinstance(q, dict) and q.get("t")][:60],
                    "done": [str(x)[:60] for x in (d.get("done") or [])][:400],
                    "updated": int(d.get("updated") or 0),
                }
        except Exception as e:
            print("load wish_queue error:", e)
    if os.path.exists(RISK_FILE):
        try:
            d = json.load(open(RISK_FILE, encoding="utf-8"))
            if isinstance(d, dict):
                _risk = {
                    "devices": d.get("devices") if isinstance(d.get("devices"), dict) else {},
                    "logins": d.get("logins") if isinstance(d.get("logins"), dict) else {},
                }
        except Exception as e:
            print("load risk_state error:", e)


def save_copy():
    _save_json_atomic(COPY_FILE, {"keys": _copy, "updated": int(time.time())})


def save_wish():
    _save_json_atomic(WISH_FILE, _wish)


def save_risk():
    _save_json_atomic(RISK_FILE, _risk)


def copy_public():
    """读者端拿到的文案：已合并默认值；留空或标了 hidden 一律不下发内容。
    changed 让前台只覆盖「店主真改过」的键，绝不把默认值硬套到现有版面上。"""
    out = {}
    for k, dv, _src in COPY_DEFAULTS:
        it = _copy.get(k) or {}
        v = str(it.get("v", dv))
        hidden = bool(it.get("hidden")) or not v.strip()
        out[k] = {"v": "" if hidden else v, "hidden": hidden,
                  "changed": (k in _copy) and (v != dv or hidden)}
    return out


def copy_admin():
    """后台文案表：带默认值、来源、是否改过，方便一键恢复。"""
    rows = []
    for k, dv, src in COPY_DEFAULTS:
        it = _copy.get(k) or {}
        v = str(it.get("v", dv))
        rows.append({
            "key": k, "v": v, "d": dv, "src": src,
            "hidden": bool(it.get("hidden")) or not v.strip(),
            "changed": v != dv,
        })
    return rows


def _order_dt(s):
    """订单时间统一到北京时间。带 Z / 偏移的按 UTC 解析，裸时间按北京时间。"""
    t = str(s or "").strip()
    if not t:
        return None
    try:
        d = datetime.fromisoformat(t.replace("Z", "+00:00"))
    except Exception:
        d = None
        for fmt in ("%Y-%m-%dT%H:%M:%S", "%Y-%m-%d %H:%M:%S", "%Y-%m-%d"):
            try:
                d = datetime.strptime(t[:19], fmt)
                break
            except Exception:
                continue
        if d is None:
            return None
    if d.tzinfo is None:
        d = d.replace(tzinfo=CN_TZ)
    return d.astimezone(CN_TZ)


def ledger_summary():
    """经营台账。口径写死：只算「已完成」，北京时间自然日/自然月，整单金额按菜品数均摊。
    调用处须持 _lock。"""
    now = datetime.now(CN_TZ)
    today_key, month_key = now.strftime("%Y-%m-%d"), now.strftime("%Y-%m")
    today = month = total = 0
    n_today = n_month = n_all = 0
    per = {}
    for o in _orders:
        if str(o.get("status") or "") != "已完成":
            continue
        try:
            cents = int(o.get("total_cents") or 0)
        except Exception:
            cents = 0
        d = _order_dt(o.get("created_at"))
        total += cents
        n_all += 1
        if d:
            if d.strftime("%Y-%m-%d") == today_key:
                today += cents
                n_today += 1
            if d.strftime("%Y-%m") == month_key:
                month += cents
                n_month += 1
        ids = [str(c) for c in (o.get("book_ids") or []) if str(c).strip()]
        if not ids:
            continue
        share = int(round(cents / float(len(ids))))
        for c in ids:
            r = per.setdefault(c, {"code": c, "qty": 0, "cents": 0})
            r["qty"] += 1
            r["cents"] += share
    rows = sorted(per.values(), key=lambda r: (-r["cents"], r["code"]))
    return {
        "today_cents": today, "month_cents": month, "total_cents": total,
        "today_orders": n_today, "month_orders": n_month, "total_orders": n_all,
        "today": today_key, "month": month_key,
        "rows": rows[:200],
        "basis": "只统计「已完成」小票；按北京时间自然日/自然月切分；整单金额按菜品数均摊",
    }


def wish_recalc(threshold, wishes):
    """心愿墙自动排产：票数达标 → 按 主菜→甜点→汤品→其他 轮换进队列。
    手动排期永远排在最前且不被覆盖；已入库的不再推荐。
    调用处须持 _lock。"""
    try:
        th = int(threshold or 10)
    except Exception:
        th = 10
    th = max(1, min(99, th))
    done = set(str(x) for x in (_wish.get("done") or []))
    old = [q for q in (_wish.get("queue") or []) if isinstance(q, dict) and q.get("t")]
    old_step = {str(q.get("t")): int(q.get("step") or 0) for q in old}
    manual = [q for q in old if q.get("by") == "手动"]
    taken = set(str(q.get("t")) for q in manual)
    cands = []
    for w in (wishes if isinstance(wishes, list) else [])[:200]:
        if not isinstance(w, dict):
            continue
        t = str(w.get("t") or "").strip()[:60]
        if not t or t in taken or t in done:
            continue
        taken.add(t)
        try:
            v = int(w.get("v") or 0)
        except Exception:
            v = 0
        if v < th:
            continue
        cat = str(w.get("cat") or "其他")[:8]
        if cat not in COPY_CATS:
            cat = "其他"
        cands.append({"t": t, "cat": cat, "v": v, "code": str(w.get("code") or "")[:24]})
    buckets = {c: [] for c in COPY_CATS}
    for it in cands:
        buckets[it["cat"]].append(it)
    for c in COPY_CATS:
        buckets[c].sort(key=lambda x: (-x["v"], x["t"]))
    auto = []
    while any(buckets[c] for c in COPY_CATS):
        for c in COPY_CATS:
            if buckets[c]:
                auto.append(buckets[c].pop(0))
    queue = manual + [{"t": a["t"], "cat": a["cat"], "by": "自动",
                       "step": old_step.get(a["t"], 0), "code": a["code"]} for a in auto[:24]]
    _wish["threshold"] = th
    _wish["queue"] = queue
    _wish["updated"] = int(time.time())
    return queue


def acct_row(qq, u):
    """账号风控表一行（QQ 脱敏，但保留后四位便于店主核对）。调用处须持 _lock。"""
    dev = (_risk.get("devices") or {}).get(qq)
    dev = dev if isinstance(dev, dict) else {}
    pin_hash = str(u.get("pin_hash") or "")
    if pin_hash:
        pin = "已设"
    elif u.get("pin_cleared"):
        pin = "已清空"
    else:
        pin = "未设"
    claims = u.get("claims") if isinstance(u.get("claims"), dict) else {}
    return {
        "qq": (qq[:3] + "****" + qq[-2:]) if len(qq) >= 6 else qq,
        "qq_full": qq,
        "nick": str(u.get("nickname") or "")[:16],
        "fp": str(dev.get("fp") or ""),
        "pin": pin,
        "banned": bool(u.get("banned")),
        "reason": str(u.get("banned_reason") or ""),
        "src": str(u.get("via") or "食堂注册")[:16],
        "dl": len(claims),
        "last": str(dev.get("at") or ""),
        "created": str(u.get("created") or ""),
    }


def my_table(qq):
    """一个账号看全部：订单 / 已发链接 / 专属副本 / 限时权益。调用处须持 _lock。"""
    u = _accounts["users"].get(qq) or {}
    orders, links, copies = [], [], []
    for o in reversed(_orders):
        if str(o.get("qq") or "") != qq:
            continue
        try:
            cents = int(o.get("total_cents") or 0)
        except Exception:
            cents = 0
        orders.append({
            "no": str(o.get("order_no") or ""),
            "pickup": str(o.get("pickup_code") or ""),
            "plate": o.get("plate_no"),
            "items": int(o.get("item_count") or 0),
            "book_ids": [str(c) for c in (o.get("book_ids") or [])][:40],
            "cents": cents,
            "status": str(o.get("status") or "待核对"),
            "picked_at": str(o.get("picked_at") or ""),
            "picked_uid": o.get("picked_uid"),
            "reply": str(o.get("reply") or o.get("admin_note") or ""),
            "at": str(o.get("created_at") or ""),
            "dtime": (_order_dt(o.get("created_at")).strftime("%m-%d %H:%M")
                      if _order_dt(o.get("created_at")) else ""),
        })
        d = o.get("delivery")
        if not isinstance(d, dict):
            continue
        items = d.get("items") if isinstance(d.get("items"), list) else []
        if items:
            for it in items:
                if not isinstance(it, dict):
                    continue
                url = str(it.get("url") or "").strip()
                if not url:
                    continue
                code = str(it.get("code") or d.get("code") or "").strip()
                title = str(it.get("title") or "").strip()
                links.append({"book": title, "url": url, "code": code,
                              "at": (_order_dt(o.get("created_at")).strftime("%m-%d %H:%M")
                                     if _order_dt(o.get("created_at")) else "")})
                if ".epub" in url.lower() or ".epub" in title.lower():
                    copies.append({"file": title or url.rsplit("/", 1)[-1][:80], "url": url,
                                   "size": str(it.get("size") or ""),
                                   "at": (_order_dt(o.get("created_at")).strftime("%m-%d %H:%M")
                                          if _order_dt(o.get("created_at")) else "")})
        elif str(d.get("url") or "").strip():
            url = str(d.get("url") or "").strip()
            links.append({"book": "", "url": url, "code": str(d.get("code") or ""),
                          "at": (_order_dt(o.get("created_at")).strftime("%m-%d %H:%M")
                                 if _order_dt(o.get("created_at")) else "")})
            if ".epub" in url.lower():
                copies.append({"file": url.rsplit("/", 1)[-1][:80], "url": url, "size": "",
                               "at": (_order_dt(o.get("created_at")).strftime("%m-%d %H:%M")
                                      if _order_dt(o.get("created_at")) else "")})
    claims = u.get("claims") if isinstance(u.get("claims"), dict) else {}
    perks = []
    for sid, c in claims.items():
        if not isinstance(c, dict):
            continue
        perks.append({"name": str(c.get("name") or "今日限定"), "rank": int(c.get("rank") or 0),
                      "code": str(c.get("code") or ""), "at": str(c.get("at") or "")})
    perks.sort(key=lambda x: x["at"], reverse=True)
    return {
        "qq": (qq[:3] + "****" + qq[-2:]) if len(qq) >= 6 else qq,
        "nick": str(u.get("nickname") or "")[:16],
        "banned": bool(u.get("banned")),
        "banned_reason": str(u.get("banned_reason") or ""),
        "stats": {"orders": len(orders), "links": len(links),
                  "copies": len(copies), "perks": len(perks)},
        "orders": orders[:100], "links": links[:60],
        "copies": copies[:60], "perks": perks[:60],
    }


def _zw_decode(t):
    """从正文里解出 bookmark 的零宽 payload（uid|ts|mac）。不验 HMAC——
    验签需要出餐口的密钥，这里只取编号，验真仍归出餐口。"""
    zd, z0, z1 = "\u200d", "\u200b", "\u200c"
    for m in re.finditer(zd + "([" + z0 + z1 + "]{16,})" + zd, t):
        bits = "".join("1" if c == z1 else "0" for c in m.group(1))
        if len(bits) % 8:
            continue
        try:
            raw = bytes(int(bits[i:i + 8], 2) for i in range(0, len(bits), 8))
            s2 = raw.decode("utf-8")
        except Exception:
            continue
        parts = s2.split("|")
        if len(parts) == 3 and parts[0].isdigit():
            return int(parts[0]), parts[1], len(bits) // 8
    return None, "", 0


def trace_epub(data, name="upload.epub"):
    """本地直解 EPUB 取证：全程内存操作，不落盘、不外传。
    只读 metadata 与正文零宽字符，不解压图片、不执行任何内容。"""
    import io, zipfile
    out = {"ok": False, "name": str(name or "upload.epub")[:120],
           "size": "%.1f MB" % (len(data) / 1048576.0)}
    if not data:
        out["error"] = "文件是空的"
        return out
    if len(data) > TRACE_MAX:
        out["error"] = "文件超过 100 MB，请先在本地确认是不是完整成品书"
        return out
    if data[:4] not in (b"PK\x03\x04",):
        out["error"] = "不是有效的 EPUB（缺少 ZIP 文件头）"
        return out
    try:
        zf = zipfile.ZipFile(io.BytesIO(data))
    except Exception as e:
        out["error"] = "压缩包打不开（可能被截断）：%s" % str(e)[:80]
        return out
    with zf:
        names = zf.namelist()
        if len(names) > 6000:
            out["error"] = "内部条目过多（%d 个），已拒绝解析" % len(names)
            return out
        for n in names:
            if n.startswith("/") or ".." in n.split("/"):
                out["error"] = "发现可疑路径，已拒绝解析：%s" % n[:80]
                return out
        if "META-INF/container.xml" not in names:
            out["error"] = "缺少 META-INF/container.xml，不是完整 EPUB"
            return out
        opf_path = ""
        try:
            cx = zf.read("META-INF/container.xml").decode("utf-8", "ignore")
            m = re.search(r'full-path\s*=\s*"([^"]+)"', cx)
            if m:
                opf_path = m.group(1)
        except Exception:
            pass
        meta = {}
        if opf_path and opf_path in names:
            try:
                opf = zf.read(opf_path).decode("utf-8", "ignore")
                for mm in re.finditer(r'<meta\b[^>]*?name\s*=\s*"([^"]+)"[^>]*?content\s*=\s*"([^"]*)"', opf):
                    meta[mm.group(1)] = mm.group(2)
                for mm in re.finditer(r'<meta\b[^>]*?content\s*=\s*"([^"]*)"[^>]*?name\s*=\s*"([^"]+)"', opf):
                    meta.setdefault(mm.group(2), mm.group(1))
            except Exception:
                pass
        zw_files = 0
        mark_files = 0
        uid_zw, ts_zw, zw_len = None, "", 0
        scanned = 0
        for n in names:
            if not re.search(r"\.(x?html?|xml)$", n, re.I):
                continue
            if n.lower().endswith(".opf") or n.startswith("META-INF/"):
                continue
            try:
                if zf.getinfo(n).file_size > 8 * 1024 * 1024:
                    continue
                t = zf.read(n).decode("utf-8", "ignore")
            except Exception:
                continue
            scanned += 1
            if "sodayu-mark" in t or "sodayu-sign.css" in t or 'data-sig="' in t:
                mark_files += 1
            if "\u200b" in t or "\u200c" in t:
                zw_files += 1
                if uid_zw is None:
                    uid_zw, ts_zw, zw_len = _zw_decode(t)
    uid = str(meta.get("book-trace-id") or meta.get("guard-uid") or "").strip()
    fp = str(meta.get("guard-fp") or meta.get("book-trace-sig") or "").strip()
    label = str(meta.get("book-trace-label") or "").strip()
    layers = {
        "bookmark": bool(uid) or zw_files > 0,
        "signature": ("sodayu-signature" in meta) or mark_files > 0,
        "guard": bool(meta.get("guard-fp")) or bool(meta.get("guard-uid")),
    }
    hits = sum(1 for v in layers.values() if v)
    conf = 0.0
    if hits:
        conf = min(99.9, 45.0 + hits * 15.0 + (8.0 if fp else 0.0))
    out.update({
        "ok": True,
        "uid": uid or (str(uid_zw) if uid_zw else ""),
        "uid_from": "opf" if uid else ("zero-width" if uid_zw else ""),
        "fp": fp,
        "label": label,
        "layers": layers,
        "hits": hits,
        "conf": conf,
        "zw_files": zw_files,
        "zw_ts": ts_zw,
        "signed_files": mark_files,
        "scanned": scanned,
        "level": ("三层全命中" if hits == 3 else ("命中 %d 层" % hits if hits else "未命中任何标记")),
        "has_epub": True,
    })
    return out

def save_state():
    try:
        tmp = STATE_FILE + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(_state, f, ensure_ascii=False)
        os.replace(tmp, STATE_FILE)
    except Exception as e:
        print("save_state error:", e)


_last_mail_error = ""   # 最近一次发信失败摘要（脱敏，供店主排查；绝不含密钥）


def mail_ready():
    # SODA_MAIL_MOCK=1 可强制走 MOCK（本地调试/测试用，验证码打印在服务端日志，不真发信）
    if os.environ.get("SODA_MAIL_MOCK") == "1":
        return False
    return bool(_config.get("brevo_api_key") or
                (_config.get("smtp_user") and _config.get("smtp_pass")))


def mail_mode():
    """当前实际发信通道：brevo(代发) / smtp(直发) / mock(仅日志)。"""
    if os.environ.get("SODA_MAIL_MOCK") == "1":
        return "mock"
    if _config.get("brevo_api_key"):
        return "brevo"
    if _config.get("smtp_user") and _config.get("smtp_pass"):
        return "smtp"
    return "mock"


def _mail_from_hdr():
    """发件人抬头：配置了 mail_from_name/mail_from_addr 就显示
    「SodaFish小食堂 <no-reply@域名>」式代发抬头（不暴露私人邮箱），
    没配则回落到登录邮箱本身（兼容老 QQ SMTP 直发）。"""
    user = str(_config.get("smtp_user") or "")
    addr = str(_config.get("mail_from_addr") or user).strip() or user
    name = str(_config.get("mail_from_name") or "").strip()
    return (formataddr((name, addr)) if name else addr), addr


def send_brevo(qq, code, from_hdr, from_addr, subject=None, body=None):
    """Brevo 官方 API 代发：发件人显示配置的小号地址，不暴露任何私人邮箱。
    返回 (ok, err)；异常抛给调用方回退 SMTP。subject/body 可选，登录验证码用专用模板。"""
    import urllib.request, urllib.error
    name = str(_config.get("mail_from_name") or "SodaFish小食堂").strip() or "SodaFish小食堂"
    payload = {
        "sender": {"name": name, "email": from_addr},
        "to": [{"email": qq + "@qq.com"}],
        "subject": subject or MAIL_SUBJECT,
        "textContent": (body or MAIL_BODY_TMPL).format(code=code),
        "htmlContent": build_mail_html(qq, code, subject),
    }
    req = urllib.request.Request(
        "https://api.brevo.com/v3/smtp/email",
        data=json.dumps(payload, ensure_ascii=False).encode("utf-8"),
        headers={"accept": "application/json", "content-type": "application/json",
                 "api-key": str(_config["brevo_api_key"])},
        method="POST")
    try:
        with urllib.request.urlopen(req, timeout=20) as r:
            r.read()
        return True, ""
    except urllib.error.HTTPError as e:
        detail = e.read().decode("utf-8", "ignore")[:300]
        print("brevo api HTTP %s: %s" % (e.code, detail), flush=True)
        return False, "Brevo HTTP %s: %s" % (e.code, detail)
    except Exception as e:
        print("brevo api error:", e, flush=True)
        return False, str(e)


def send_mail(qq, code, subject=None, body_tmpl=None):
    """返回 (ok, err, mode)。优先 Brevo API 代发(隐藏私人邮箱)，失败回退 SMTP，都没配走 MOCK。
    subject/body_tmpl 可选：登录验证码传专用模板，默认沿用领取码模板。"""
    global _last_mail_error
    subject = subject or MAIL_SUBJECT
    # 标题含 {code} 占位，填入真实验证码后再发（图一格式：标题直接显示验证码）
    subject = subject.format(code=code) if "{code}" in subject else subject
    body = (body_tmpl or MAIL_BODY_TMPL).format(code=code)
    if not mail_ready():
        print("[MOCK MAIL] to=%s@qq.com subject=%s code=%s" % (qq, subject, code), flush=True)
        return True, "", "mock"
    from_hdr, from_addr = _mail_from_hdr()
    brevo_err = ""
    if _config.get("brevo_api_key"):
        ok, err = send_brevo(qq, code, from_hdr, from_addr, subject, body_tmpl)
        if ok:
            _last_mail_error = ""
            return True, "", "brevo"
        # API 不通（如 IP 未被授权）→ 回退 SMTP，保证验证码发得出去
        brevo_err = "Brevo: " + str(err)[:160]
        print("brevo failed, fallback to SMTP", flush=True)
    if not (_config.get("smtp_user") and _config.get("smtp_pass")):
        _last_mail_error = brevo_err
        return False, "代发通道暂时不可用，请稍后再试", "brevo"
    host = _config.get("smtp_host", "smtp.qq.com")
    port = int(_config.get("smtp_port", 465))
    user = _config["smtp_user"]
    msg = MIMEMultipart("alternative")
    msg["Subject"] = Header(subject or MAIL_SUBJECT, "utf-8")
    msg["From"] = from_hdr
    msg["To"] = qq + "@qq.com"
    msg.attach(MIMEText(body, "plain", "utf-8"))
    msg.attach(MIMEText(build_mail_html(qq, code, subject), "html", "utf-8"))
    try:
        ctx = ssl.create_default_context()
        if port == 465:
            srv = smtplib.SMTP_SSL(host, port, context=ctx, timeout=20)
        else:
            srv = smtplib.SMTP(host, port, timeout=20)
            srv.starttls(ctx)
        with srv:
            srv.login(user, _config["smtp_pass"])
            srv.sendmail(user, [qq + "@qq.com"], msg.as_string())   # 信封发件人用登录账号，收件人看到的抬头是 From 头
        _last_mail_error = ""
        return True, "", "smtp"
    except Exception as e:
        _last_mail_error = (brevo_err + " | " if brevo_err else "") + "SMTP: " + str(e)[:120]
        print("send_mail error:", e, flush=True)
        return False, str(e), "smtp"


class Handler(BaseHTTPRequestHandler):
    server_version = "SodaFishOTP/1.0"

    def log_message(self, fmt, *args):
        print("[http] %s - %s" % (self.address_string(), fmt % args), flush=True)

    def _json(self, obj, status=200, extra_headers=None):
        data = json.dumps(obj, ensure_ascii=False).encode("utf-8")
        self.send_response(status)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(data)))
        self.send_header("Cache-Control", "no-store")
        self.send_header("Access-Control-Allow-Origin", "*")
        self.send_header("Access-Control-Allow-Headers", "Content-Type")
        self.send_header("Access-Control-Allow-Methods", "GET,POST,OPTIONS")
        for k, v in (extra_headers or {}).items():
            self.send_header(k, str(v))
        self.end_headers()
        self.wfile.write(data)

    def _binary(self, data, filename, ctype="application/octet-stream"):
        """下发文件流（EPUB 专属副本用）。文件名按 RFC5987 编码，中文不乱码。"""
        # HTTP 头只能装 latin-1：filename 用 ASCII 白名单，中文名只放在 RFC5987 的 filename* 里
        safe = re.sub(r"[^A-Za-z0-9_.\-]", "_", str(filename or "download.epub"))[:120]
        self.send_response(200)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(data)))
        self.send_header("Content-Disposition",
                         "attachment; filename=\"%s\"; filename*=UTF-8''%s" %
                         (safe, quote(filename or "download.epub")))
        self.send_header("Cache-Control", "no-store")
        self.send_header("Access-Control-Allow-Origin", "*")
        self.end_headers()
        self.wfile.write(data)

    def _acct_cookie(self, tok=None):
        """双向 SSO 共享 Cookie：食堂与出餐口同在 *.app.workbuddy.host 下，
        种父域 Cookie 两端都能收到——一边登录、两边都是登录态。
        只在本站真部署在 workbuddy 网关域下时才带 Domain（本地测试不带，避免浏览器拒收）。"""
        host = (self.headers.get("Host") or "").lower()
        if tok:
            c = "soda_acct=%s; Path=/; Max-Age=604800; Secure; SameSite=Lax" % tok
            if host.endswith(".app.workbuddy.host"):
                c += "; Domain=app.workbuddy.host"
        else:
            c = "soda_acct=; Path=/; Max-Age=0; Secure; SameSite=Lax"
            if host.endswith(".app.workbuddy.host"):
                c += "; Domain=app.workbuddy.host"
        return {"Set-Cookie": c}

    def _body(self):
        try:
            n = int(self.headers.get("Content-Length", "0"))
            return json.loads(self.rfile.read(n) or b"{}")
        except Exception:
            return {}

    def do_OPTIONS(self):
        self._json({}, 204)

    def do_PUT(self):
        # 鸡排店对齐：/api/auth/tasted/{code} 用 PUT，其余仍走 POST
        return self.do_POST()

    def do_GET(self):
        u = urlparse(self.path)
        path = u.path
        q = parse_qs(u.query)
        if path == "/api/health":
            return self._json({"ok": True, "mail_mode": mail_mode(),
                               "mail_last_error": _last_mail_error[:200],
                               "orders": len(_orders)})
        if path == "/api/openpass":
            # 只返回「是否启用 + 长度 + 营业状态」，绝不把明文口令下发到浏览器
            with _lock:
                p = str(_gate.get("pass", DEFAULT_OPEN_PASS) or "")
                epoch = int(_gate.get("epoch") or 1)
                site = site_public()
            return self._json({"ok": True, "enabled": bool(p), "length": len(p),
                               "hours": hours_status(), "epoch": epoch, "site": site})
        if path == "/api/gate/dlp":
            # 店主后台：读出餐口当前领取密码（默认 + 每本书独立），仅店主可见
            if not admin_ok(q.get("pass", [""])[0]):
                return self._json({"ok": False, "error": "店主口令不对"}, 403)
            try:
                d = gate_dlp_state()
                return self._json({"ok": True, "default": d["default"], "books": d["books"]})
            except Exception as e:
                return self._json({"ok": False, "error": "读取出餐口密码失败：%s" % e})
        if path == "/api/site":
            # 门禁状态：整站锁 / 单区锁 / 口令撤销代数（epoch）
            with _lock:
                epoch = int(_gate.get("epoch") or 1)
                site = site_public()
            return self._json({"ok": True, "site": site, "epoch": epoch,
                               "server_now": now_ms()})
        if path == "/api/sessions":
            # 前台「今日限定 · 出餐窗口」：只发进行中与即将开始的场次
            qq = self._reader_qq()
            with _lock:
                rows = [session_public(s, qq) for s in _sessions]
                section_locked = bool(_site.get("section_locked"))
                locked = bool(_site.get("locked"))
            rows = [r for r in rows if r["status"] in ("active", "upcoming")]
            rows.sort(key=lambda r: (0 if r["status"] == "active" else 1, r["startAtMs"]))
            return self._json({"ok": True, "sessions": rows, "section_locked": section_locked,
                               "site_locked": locked, "server_now": now_ms()})
        if path == "/api/hours":
            # 后台读取营业时段配置（含当前营业状态、下次开门/打烊时间）
            return self._json({"ok": True, "hours": hours_status(), "config": _hours})
        if path == "/api/share":
            return self._json({"ok": True, "books": [{"id": 1, "title": "小鱼小食堂", "share_close_at": "2099-01-01 00:00:00", "claim_mode": "email"}]})
        if path == "/api/otp/config":
            # 邮箱验证独立开关：与书目上架状态无关，读者端据此决定是否要求邮箱码
            return self._json({"ok": True, "enabled": bool(_otp_config.get("enabled", True))})
        if path == "/api/orders":
            if not admin_ok(q.get("pass", [""])[0]):
                return self._json({"ok": False, "error": "口令不对"}, 403)
            with _lock:
                ensure_plates()   # 老订单没号的按下单顺序补号，之后每单必有唯一餐牌号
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
        if path == "/api/admin/sessions":
            # 后台看全部场次（含已结束），并带答案供编辑回填；口令不对一律拒绝
            if not admin_ok(q.get("pass", [""])[0]):
                return self._json({"ok": False, "error": "店主口令不对"}, 403)
            with _lock:
                rows = []
                for s in _sessions:
                    r = session_public(s)
                    r["answer"] = str(s.get("answer") or "")
                    r["ended"] = bool(s.get("ended"))
                    rows.append(r)
            rows.sort(key=lambda r: r["startAtMs"])
            return self._json({"ok": True, "sessions": rows, "server_now": now_ms()})
        if path == "/api/copy":
            # 读者端文案：只读，不带任何后台字段
            with _lock:
                return self._json({"ok": True, "copy": copy_public()})
        if path == "/api/my/table":
            tok = str(q.get("token", [""])[0]).strip()
            if not tok:
                ck = self.headers.get("Cookie") or ""
                mm = re.search(r"(?:^|;\s*)soda_acct=([^;]+)", ck)
                if mm:
                    tok = unquote(mm.group(1)).strip()
            with _lock:
                u = _user_by_token(tok)
                qq = ""
                if u:
                    for kk, vv in _accounts["users"].items():
                        if vv is u:
                            qq = kk
                            break
                if not qq:
                    return self._json({"ok": False, "login_required": True,
                                       "error": "先登录账号，才能看到你的餐桌"}, 401)
                data = my_table(qq)
            self._note_device(qq)
            data["ok"] = True
            return self._json(data)
        if path == "/api/admin/copy":
            if not admin_ok(q.get("pass", [""])[0]):
                return self._json({"ok": False, "error": "店主口令不对"}, 403)
            with _lock:
                return self._json({"ok": True, "rows": copy_admin()})
        if path == "/api/admin/ledger":
            if not admin_ok(q.get("pass", [""])[0]):
                return self._json({"ok": False, "error": "店主口令不对"}, 403)
            with _lock:
                return self._json(dict(ledger_summary(), ok=True))
        if path == "/api/admin/wish":
            if not admin_ok(q.get("pass", [""])[0]):
                return self._json({"ok": False, "error": "店主口令不对"}, 403)
            with _lock:
                return self._json({"ok": True, "threshold": int(_wish.get("threshold") or 10),
                                   "queue": list(_wish.get("queue") or []),
                                   "done": list(_wish.get("done") or []),
                                   "updated": int(_wish.get("updated") or 0)})
        if path == "/api/admin/accounts":
            if not admin_ok(q.get("pass", [""])[0]):
                return self._json({"ok": False, "error": "店主口令不对"}, 403)
            kw = str(q.get("q", [""])[0]).strip().lower()
            with _lock:
                rows = []
                for kk, vv in _accounts["users"].items():
                    if not isinstance(vv, dict):
                        continue
                    r = acct_row(kk, vv)
                    if kw and kw not in r["qq_full"].lower() and kw not in r["nick"].lower():
                        continue
                    rows.append(r)
            rows.sort(key=lambda r: r["created"], reverse=True)
            return self._json({"ok": True, "accounts": rows,
                               "banned": sum(1 for r in rows if r["banned"])})
        if path == "/api/admin/logs":
            if not admin_ok(q.get("pass", [""])[0]):
                return self._json({"ok": False, "error": "店主口令不对"}, 403)
            qq = str(q.get("qq", [""])[0]).strip()
            with _lock:
                u = _accounts["users"].get(qq) or {}
                claims = u.get("claims") if isinstance(u.get("claims"), dict) else {}
                dev = (_risk.get("devices") or {}).get(qq)
                dev = dev if isinstance(dev, dict) else {}
                rows = []
                for c in claims.values():
                    if not isinstance(c, dict):
                        continue
                    rows.append({
                        "t": str(c.get("at") or ""),
                        "ev": "领取「%s」" % str(c.get("name") or "今日限定"),
                        "dt": "第 %s 位 · %s" % (int(c.get("rank") or 0), str(c.get("code") or "")),
                    })
            rows.sort(key=lambda r: r["t"], reverse=True)
            return self._json({"ok": True, "logs": rows[:80], "device": dev})
        # ---------- EPUB 站内闭环：服务端权威时钟 / 我的书库 / 按需打标下载 ----------
        if path == "/api/time":
            return self._json({"ok": True, "server_now": now_ms(), "tz": "Asia/Shanghai"})
        if path == "/api/epub/my":
            qq = self._reader_qq()
            if not qq:
                return self._json({"ok": False, "error": "请先登录后再领取专属副本", "qqAuthRequired": True}, 401)
            with _lock:
                u0 = _accounts["users"].get(qq) or {}
                tasted_ids = [str(k) for k in (u0.get("tasted") or {}).keys()] if isinstance(u0.get("tasted"), dict) else []
                mine = []
                for code, eds in _epub["editions"].items():
                    if not _has_entitlement(qq, code):
                        continue
                    rows = []
                    for e in eds if isinstance(eds, list) else []:
                        if not isinstance(e, dict) or e.get("isPublished") is False:
                            continue
                        eid = str(e.get("editionId") or "")
                        ready = os.path.isfile(os.path.join(EPUB_DIR, str(e.get("file") or "")))
                        rows.append({
                            "editionId": eid,
                            "label": str(e.get("label") or "通用版"),
                            "versionCode": str(e.get("versionCode") or ""),
                            "editionType": str(e.get("editionType") or "general"),
                            "changelog": str(e.get("changelog") or "")[:240],
                            "isDefault": bool(e.get("isDefault")),
                            "fileSizeBytes": int(e.get("fileSizeBytes") or 0),
                            "imageCount": int(e.get("imageCount") or 0),
                            "downloadCount": int(_epub["downloads"].get(eid) or 0),
                            "tempStatus": "ready" if ready else "missing",
                            "expired": False,
                        })
                    if rows:
                        rows.sort(key=lambda r: (0 if r["isDefault"] else 1, r["label"]))
                        mine.append({"code": str(code), "editions": rows})
            return self._json({"ok": True, "books": mine, "tastedBookIds": tasted_ids,
                               "server_now": now_ms()})
        if path.startswith("/api/epub/download/"):
            eid = unquote(path[len("/api/epub/download/"):]).strip()[:120]
            qq = self._reader_qq()
            if not qq:
                return self._json({"ok": False, "error": "请先登录后再领取专属副本", "qqAuthRequired": True}, 401)
            with _lock:
                hit = None
                for code, eds in _epub["editions"].items():
                    for e in eds if isinstance(eds, list) else []:
                        if isinstance(e, dict) and str(e.get("editionId") or "") == eid:
                            hit = (str(code), e)
                            break
                    if hit:
                        break
                if not hit:
                    return self._json({"ok": False, "error": "这个版本不存在或已下架"}, 404)
                code, e = hit
                if not _has_entitlement(qq, code):
                    return self._json({"ok": False, "error": "你还没有这本书的领餐权益"}, 403)
                src = os.path.join(EPUB_DIR, str(e.get("file") or ""))
                if not os.path.isfile(src):
                    return self._json({"ok": False, "error": "原件暂未上传完成，请稍后再试"}, 404)
                try:
                    raw = open(src, "rb").read()
                except Exception:
                    return self._json({"ok": False, "error": "原件读取失败"}, 500)
                fp = EPS.fp_of(qq)
                try:
                    data, marks = EPS.stamp_epub(raw, fp, qq, code)
                except Exception as ex:
                    print("[EPUB] stamp failed:", ex, flush=True)
                    data, marks = raw, {}
                _epub["downloads"][eid] = int(_epub["downloads"].get(eid) or 0) + 1
                save_epub()
                label = str(e.get("label") or "通用版").replace("/", "_")
                name = "%s_%s_%s.epub" % (str(e.get("title") or code), label, fp[:8])
            print("[EPUB] download qq=%s code=%s edition=%s marks=%s" % (qq, code, eid, marks), flush=True)
            return self._binary(data, name, "application/epub+zip")
        if path == "/api/admin/epub/editions":
            q = parse_qs(urlparse(self.path).query)
            if not admin_ok(q.get("pass", [""])[0]):
                return self._json({"ok": False, "error": "店主口令不对"}, 403)
            code = str(q.get("code", [""])[0]).strip()
            with _lock:
                eds = _epub["editions"].get(code, []) if code else []
                rows = []
                for e in eds if isinstance(eds, list) else []:
                    if not isinstance(e, dict):
                        continue
                    r = dict(e)
                    r["downloadCount"] = int(_epub["downloads"].get(str(e.get("editionId") or ""), 0))
                    rows.append(r)
            return self._json({"ok": True, "code": code, "editions": rows})
        if path.startswith("/api/"):
            return self._json({"error": "not found"}, 404)
        return self._static(path)

    def do_POST(self):
        path = urlparse(self.path).path
        if path == "/api/admin/trace":
            return self.trace_upload()
        if path == "/api/admin/epub/upload":
            return self.epub_upload()
        b = self._body()
        if path.startswith("/api/auth/tasted/"):
            return self.auth_tasted(path, b)
        if path == "/api/admin/epub/editions":
            return self.admin_epub_editions(b)
        if path == "/api/qq/status":
            return self.auth_status(b)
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
        if path == "/api/orders/picked":
            return self.order_picked(b)
        if path == "/api/openpass/set":
            return self.openpass_set(b)
        if path == "/api/openpass/verify":
            return self.openpass_verify(b)
        if path == "/api/gate/dlp/change":
            return self.gate_dlp_change(b)
        if path == "/api/auth/register":
            return self.auth_register(b)
        if path == "/api/auth/login":
            return self.auth_login(b)
        if path == "/api/auth/check":
            return self.auth_check(b)
        if path == "/api/auth/logout":
            return self.auth_logout(b)
        if path == "/api/auth/otp/send":
            return self.auth_otp_send(b)
        if path == "/api/auth/otp/login":
            return self.auth_otp_login(b)
        if path == "/api/auth/status":
            return self.auth_status(b)
        if path == "/api/auth/pin/reset":
            return self.auth_pin_reset(b)
        if path == "/api/auth/pin/set":
            return self.auth_pin_set(b)
        if path == "/api/auth/nickname":
            return self.auth_nickname(b)
        if path == "/api/admin/copy":
            return self.admin_copy_set(b)
        if path == "/api/admin/wish":
            return self.admin_wish_op(b)
        if path == "/api/admin/accounts":
            return self.admin_account_op(b)
        if path == "/api/my/qpin":
            return self.my_qpin_set(b)
        if path == "/api/my/orders":
            return self.my_orders_by_pin(b)
        if path == "/api/owner/verify":
            return self.owner_verify(b)
        if path == "/api/hours/set":
            return self.hours_set(b)
        if path == "/api/sessions/claim":
            return self.session_claim(b)
        if path == "/api/admin/site":
            return self.admin_site(b)
        if path == "/api/admin/gate/revoke":
            return self.admin_gate_revoke(b)
        if path == "/api/admin/sessions":
            return self.admin_session_save(b)
        if path == "/api/admin/sessions/end":
            return self.admin_session_end(b)
        if path == "/api/admin/sessions/delete":
            return self.admin_session_delete(b)
        return self._json({"error": "not found"}, 404)

    def gate_dlp_change(self, b):
        """店主后台：一键/单本换领取密码，或手动保存某本书的密码。"""
        if not admin_ok(b.get("pass", "")):
            return self._json({"ok": False, "error": "店主口令不对"}, 403)
        op = str(b.get("op") or "")
        if op not in ("roll_all", "roll_default", "roll_one", "set", "clear"):
            return self._json({"ok": False, "error": "未知操作"})
        try:
            new = gate_dlp_change(op, b.get("code", ""), b.get("pwd", ""), b.get("title", ""))
            d = gate_dlp_state()
            return self._json({"ok": True, "new": new,
                               "default": d["default"], "books": d["books"]})
        except Exception as e:
            return self._json({"ok": False, "error": "出餐口换密码失败：%s" % e})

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

    # ---------- 门禁 / 场次 ----------
    def _reader_qq(self, b=None):
        """读者身份：优先 body.token（POST），其次父域共享 Cookie soda_acct。
        未登录返回 ""。注意：内部会取 _lock，勿在持锁时调用。"""
        tok = str((b or {}).get("token") or "").strip()
        if not tok:
            # GET 下载链接无法传 body，允许 ?token= 兜底（Cookie 仍优先）
            tok = str(parse_qs(urlparse(self.path).query).get("token", [""])[0]).strip()
        if not tok:
            ck = self.headers.get("Cookie") or ""
            m = re.search(r"(?:^|;\s*)soda_acct=([^;]+)", ck)
            if m:
                tok = unquote(m.group(1)).strip()
        if not tok:
            return ""
        with _lock:
            u = _user_by_token(tok)
            if not u:
                return ""
            for qq, v in _accounts["users"].items():
                if v is u:
                    return qq
        return ""

    def session_claim(self, b):
        """抢名额：服务端原子判定（时间窗 / 单区锁 / 登录 / 封禁 / 答案 / 名额），
        并发下也不会超发——计数与落库在同一把锁里完成。"""
        sid = str(b.get("session") or "").strip()
        code = str(b.get("code") or "").strip()
        answer = str(b.get("answer") or "").strip()
        qq = self._reader_qq(b)
        with _lock:
            s = next((x for x in _sessions if str(x.get("id")) == sid), None)
            if not s:
                return self._json({"ok": False, "error": "这一场活动不存在"}, 404)
            if _site.get("locked"):
                return self._json({"ok": False, "error": "食堂正在备菜，暂时不能领取", "site_locked": True}, 423)
            if _site.get("section_locked"):
                return self._json({"ok": False, "error": "今日限定正在换菜，稍后再来～", "section_locked": True}, 423)
            st = session_status(s)
            if st == "upcoming":
                return self._json({"ok": False, "status": st, "error": "还没到出餐时间，先等等～"}, 409)
            if st == "ended":
                return self._json({"ok": False, "status": st, "error": "这一场已经收摊啦"}, 410)
            if not qq:
                return self._json({"ok": False, "error": "先登录账号再领取哦", "login_required": True}, 401)
            u = _accounts["users"].get(qq) or {}
            if u.get("banned"):
                return self._json({"ok": False, "error": "这个账号被暂停使用，请联系店主"}, 403)
            items = [str(c) for c in (s.get("items") or [])]
            if code and code not in items:
                return self._json({"ok": False, "error": "这道菜不在本场里"})
            cl = u.get("claims") if isinstance(u.get("claims"), dict) else {}
            quota = int(s.get("quota") or 0)
            used = claim_count(sid)
            if sid in cl:
                old = cl.get(sid) if isinstance(cl.get(sid), dict) else {}
                return self._json({"ok": True, "already_claimed": True,
                                   "rankNo": old.get("rank") or 0,
                                   "remaining": max(0, quota - used) if quota > 0 else None,
                                   "message": "你已经领过这一场啦，去「我的餐桌」看看～"})
            if s.get("mode") == "limited":
                expect = str(s.get("answer") or "").strip()
                if expect and answer.lower() != expect.lower():
                    return self._json({"ok": False, "wrong_answer": True, "error": "答案不对，再想想～"})
            if quota > 0 and used >= quota:
                return self._json({"ok": False, "sold_out": True, "error": "本场名额已经抢完啦"}, 409)
            rank = used + 1
            cl[sid] = {"rank": rank, "code": code,
                       "name": str(s.get("name") or ""),
                       "at": time.strftime("%Y-%m-%dT%H:%M:%S")}
            u["claims"] = cl
            save_accounts()
            left = max(0, quota - rank) if quota > 0 else None
        print("[SESSION] claim qq=%s sid=%s rank=%s" % (qq, sid, rank), flush=True)
        return self._json({"ok": True, "rankNo": rank, "claimed": rank,
                           "remaining": left, "message": "领取成功，已记到你的账号里"})

    def admin_site(self, b):
        """门禁开关：整站装修锁 + 单区锁 + 装修页文案。只改传入的字段。"""
        if not admin_ok(b.get("pass", "")):
            return self._json({"ok": False, "error": "店主口令不对"}, 403)
        with _lock:
            if "locked" in b:
                _site["locked"] = bool(b.get("locked"))
            if "section_locked" in b:
                _site["section_locked"] = bool(b.get("section_locked"))
            if "title" in b:
                _site["title"] = str(b.get("title") or "")[:60]
            if "message" in b:
                _site["message"] = str(b.get("message") or "")[:400]
            save_site()
            return self._json({"ok": True, "site": site_public()})

    def admin_gate_revoke(self, b):
        """撤销所有已授权访客：口令撤销代数 +1，所有开着的页面在 20 秒内被重新拦回门口。
        不必改口令本身，熟人分享出去的那份也立刻失效。"""
        if not admin_ok(b.get("pass", "")):
            return self._json({"ok": False, "error": "店主口令不对"}, 403)
        with _lock:
            _gate["epoch"] = int(_gate.get("epoch") or 1) + 1
            save_gate()
            epoch = _gate["epoch"]
        print("[GATE] revoke all visitors -> epoch=%s" % epoch, flush=True)
        return self._json({"ok": True, "epoch": epoch})

    def admin_session_save(self, b):
        """新建 / 修改场次。时间以毫秒时间戳存（前端本地时区输入后自行换算），
        到点上下架由服务端时间判定，无需任何定时任务。"""
        if not admin_ok(b.get("pass", "")):
            return self._json({"ok": False, "error": "店主口令不对"}, 403)
        raw = b.get("session") if isinstance(b.get("session"), dict) else {}
        name = str(raw.get("name") or "").strip()[:40]
        items = [str(c).strip() for c in (raw.get("items") or []) if str(c).strip()][:60]
        if not name:
            return self._json({"ok": False, "error": "先给这一场起个名字"})
        if not items:
            return self._json({"ok": False, "error": "至少选一道菜"})
        try:
            start = int(raw.get("startAtMs") or 0)
            end = int(raw.get("endAtMs") or 0)
        except Exception:
            return self._json({"ok": False, "error": "时间格式不对"})
        if start <= 0 or end <= 0 or end <= start:
            return self._json({"ok": False, "error": "结束时间要晚于开始时间"})
        if end - start > 30 * 86400 * 1000:
            return self._json({"ok": False, "error": "单场最长 30 天"})
        mode = "limited" if raw.get("mode") == "limited" else "timed"
        try:
            quota = int(raw.get("quota") or 0)
        except Exception:
            quota = 0
        quota = max(0, min(quota, 9999))
        if mode == "limited" and quota <= 0:
            return self._json({"ok": False, "error": "限量场次请填名额（每场最多领几人）"})
        sid = str(raw.get("id") or "").strip()
        with _lock:
            rec = {
                "id": sid or secrets.token_hex(4),
                "name": name, "mode": mode, "quota": quota,
                "question": str(raw.get("question") or "").strip()[:120],
                "answer": str(raw.get("answer") or "").strip()[:120],
                "note": str(raw.get("note") or "").strip()[:200],
                "startAtMs": start, "endAtMs": end,
                "items": items, "ended": False,
                "created": time.strftime("%Y-%m-%dT%H:%M:%S"),
            }
            idx = next((i for i, x in enumerate(_sessions) if str(x.get("id")) == rec["id"]), -1)
            if idx >= 0:
                rec["created"] = _sessions[idx].get("created") or rec["created"]
                _sessions[idx] = rec
            else:
                _sessions.append(rec)
            save_sessions()
            pub = session_public(rec)
        return self._json({"ok": True, "session": pub, "id": rec["id"]})

    def admin_session_end(self, b):
        """提前结束：把结束时间收到此刻，状态立刻变 ended。"""
        if not admin_ok(b.get("pass", "")):
            return self._json({"ok": False, "error": "店主口令不对"}, 403)
        sid = str(b.get("id") or "").strip()
        with _lock:
            s = next((x for x in _sessions if str(x.get("id")) == sid), None)
            if not s:
                return self._json({"ok": False, "error": "没有这一场"})
            s["ended"] = True
            s["endAtMs"] = min(int(s.get("endAtMs") or 0), now_ms())
            save_sessions()
        return self._json({"ok": True})

    def admin_session_delete(self, b):
        if not admin_ok(b.get("pass", "")):
            return self._json({"ok": False, "error": "店主口令不对"}, 403)
        sid = str(b.get("id") or "").strip()
        with _lock:
            before = len(_sessions)
            _sessions[:] = [x for x in _sessions if str(x.get("id")) != sid]
            save_sessions()
            n = before - len(_sessions)
        return self._json({"ok": True, "removed": n})

    # ---------- 登录账号接口 ----------
    def auth_register(self, b):
        """注册：QQ号 + 4~6 位纯数字密码（+昵称可选）。同号已存在则让用户直接登录。"""
        ip = self.client_address[0] if self.client_address else "?"
        lim = _auth_limited(ip)
        if lim:
            return self._json({"ok": False, "error": "试错太多次，请 %d 秒后再试" % lim, "retry_after": lim}, 429)
        qq = re.sub(r"\s", "", str(b.get("qq", "")))
        pin = re.sub(r"\s", "", str(b.get("pin", "")))
        if not re.fullmatch(r"[0-9]{5,12}", qq):
            return self._json({"ok": False, "error": "账号请填 5~12 位 QQ 号"})
        if not re.fullmatch(r"[0-9]{4,6}", pin):
            return self._json({"ok": False, "error": "密码请填 4~6 位纯数字"})
        nick = str(b.get("nickname", "") or "").strip()[:12]
        with _lock:
            users = _accounts["users"]
            if qq in users:
                _auth_fail(ip)
                return self._json({"ok": False, "error": "这个账号已经注册过啦，直接登录就好～", "exists": True})
            users[qq] = {
                "salt": secrets.token_hex(8),
                "pin_hash": "",
                "nickname": nick or ("鱼客" + qq[-4:]),
                "created": time.strftime("%Y-%m-%dT%H:%M:%S"),
                "banned": False,
                "tokens": {},
            }
            users[qq]["pin_hash"] = _hash_pin(users[qq]["salt"], pin)
            tok = _issue_token(users[qq])
            exp = _token_exp(tok)
            save_accounts()
        _auth_clear(ip)
        print("[AUTH] register qq=%s" % qq, flush=True)
        # 种父域 SSO Cookie：食堂登录后，出餐口打开即登录态（双向互通）
        return self._json({"ok": True, "token": tok, "qq": qq, "nickname": users[qq]["nickname"],
                           "state": "active", "expires_at": exp}, 200, self._acct_cookie(tok))

    def auth_login(self, b):
        """登录：QQ号 + 密码核对散列；对上了发 7 天令牌。"""
        ip = self.client_address[0] if self.client_address else "?"
        lim = _auth_limited(ip)
        if lim:
            return self._json({"ok": False, "error": "试错太多次，请 %d 秒后再试" % lim, "retry_after": lim}, 429)
        qq = re.sub(r"\s", "", str(b.get("qq", "")))
        pin = str(b.get("pin", "") or "")
        with _lock:
            u = _accounts["users"].get(qq)
            if not u or _hash_pin(u.get("salt", ""), pin) != str(u.get("pin_hash", "")):
                _auth_fail(ip)
                return self._json({"ok": False, "error": "账号或密码不对，再想想～"})
            if u.get("banned"):
                return self._json({"ok": False, "error": "这个账号被暂停使用，请联系店主"})
            tok = _issue_token(u)
            exp = _token_exp(tok)
            save_accounts()
        _auth_clear(ip)
        print("[AUTH] login qq=%s" % qq, flush=True)
        tasted = [str(k) for k in (u.get("tasted") or {}).keys()] if isinstance(u.get("tasted"), dict) else []
        # 种父域 SSO Cookie：食堂登录后，出餐口打开即登录态（双向互通）
        return self._json({"ok": True, "token": tok, "qq": qq, "nickname": str(u.get("nickname") or qq),
                           "state": "active", "expires_at": exp, "tastedBookIds": tasted},
                          200, self._acct_cookie(tok))

    def auth_check(self, b):
        """令牌自检：前端进店页用它判断「账号这把钥匙还在不在」。"""
        tok = str(b.get("token", "") or "")
        with _lock:
            u = _user_by_token(tok)
            if not u:
                return self._json({"ok": False, "error": "登录已过期"})
            qq = next((k for k, v in _accounts["users"].items() if v is u), "")
            tasted = [str(k) for k in (u.get("tasted") or {}).keys()] if isinstance(u.get("tasted"), dict) else []
            return self._json({"ok": True, "qq": qq, "nickname": str(u.get("nickname") or qq),
                               "state": _acct_state(u), "has_pin": bool(str(u.get("pin_hash") or "")),
                               "masked": _mask_email(qq), "expires_at": _token_exp(tok),
                               "tastedBookIds": tasted})

    def auth_logout(self, b):
        """退出登录：只吊销当前设备令牌；同时清除两端共享的 SSO Cookie。"""
        tok = str(b.get("token", "") or "")
        with _lock:
            u = _user_by_token(tok)
            if u and isinstance(u.get("tokens"), dict):
                u["tokens"].pop(tok, None)
                save_accounts()
        return self._json({"ok": True}, 200, self._acct_cookie(None))

    # ---------- 状态查询：输入 QQ 先问服务端「这个号是什么状态」 ----------
    def auth_status(self, b):
        """对齐电子鸡排店的 /api/qq/status：前端只给一个 QQ 号，服务端判定状态，
        前端据此自动路由（新用户直接发码建号 / 老用户填密码或走验证码 / 免密号补设密码 / 封禁拦截）。
        同时下发脱敏邮箱与「服务端权威冷却剩余秒数」，避免前端自己猜倒计时。"""
        qq = re.sub(r"\s", "", str(b.get("qq", "")))
        if not re.fullmatch(r"[0-9]{5,12}", qq):
            return self._json({"ok": False, "error": "请输入 5~12 位 QQ 号"})
        now = time.time()
        with _lock:
            u = _accounts["users"].get(qq)
            state = _acct_state(u)
            last = float(_state["auth_sent"].get(qq, 0))
            cool = int(max(0, AUTH_COOLDOWN - (now - last))) if last else 0
            daykey = DAY() + "|" + qq
            used = int(_state["auth_daily"].get(daykey, 0))
            nickname = str((u or {}).get("nickname") or "") if u else ""
            tasted = [str(k) for k in ((u or {}).get("tasted") or {}).keys()] if isinstance((u or {}).get("tasted"), dict) else []
            # 历史订单但还没账号：鸡排店的 legacy_no_pin 态，注册后自动关联旧单
            has_legacy = any(str(o.get("qq") or "") == qq and
                             str(o.get("status") or "") not in ("已取消", "作废", "无效")
                             for o in _orders)
            if state == "new" and has_legacy:
                state = "legacy_no_pin"
        masked = _mask_email(qq)
        print("[AUTH-STATUS] qq=%s state=%s legacy=%s" % (qq, state, has_legacy), flush=True)
        return self._json({
            "ok": True, "qq": qq, "state": state,
            "is_new": state in ("new", "legacy_no_pin"),
            "has_pin": state == "active",
            "masked": masked,
            "maskedEmail": masked,                       # 鸡排店字段名兼容
            "nickname": nickname,
            "tastedBookIds": tasted,
            "pinResetPending": state == "reset_required",
            "hasLegacyOrdersWithoutPin": state == "legacy_no_pin",
            "resendCooldownSec": cool,                   # 鸡排店字段名兼容
            "cooldown": cool,
            "daily_left": max(0, AUTH_DAILY_LIMIT - used),
            "banned": state == "banned",
            "banReason": str((u or {}).get("banned_reason") or "") if u else "",
        })

    def auth_pin_reset(self, b):
        """忘记密码：邮箱验证码 → 直接重置为新密码并登录。仅接受 purpose=reset 的验证码，
        与登录码互相隔离，避免把登录码拿来改密码。"""
        ip = self.client_address[0] if self.client_address else "?"
        lim = _auth_limited(ip)
        if lim:
            return self._json({"ok": False, "error": "试错太多次，请 %d 秒后再试" % lim, "retry_after": lim}, 429)
        qq = re.sub(r"\s", "", str(b.get("qq", "")))
        code = re.sub(r"\s", "", str(b.get("code", "")))
        pin = re.sub(r"\s", "", str(b.get("pin", "")))
        if not re.fullmatch(r"[0-9]{5,12}", qq):
            return self._json({"ok": False, "error": "请输入 5~12 位 QQ 号"})
        if not re.fullmatch(r"[0-9]{%d}" % CODE_LEN, code):
            return self._json({"ok": False, "error": "请输入邮件里的 6 位验证码"})
        if not re.fullmatch(r"[0-9]{4,6}", pin):
            return self._json({"ok": False, "error": "新密码请填 4~6 位纯数字"})
        with _lock:
            users = _accounts["users"]
            if qq not in users:
                _auth_fail(ip)
                return self._json({"ok": False, "error": "这个号还没注册过，直接发验证码进店就好"})
            rec = _state["auth_codes"].get(qq + "|reset")
            if (not rec or rec.get("code") != code or rec.get("exp", 0) < time.time()
                    or rec.get("purpose") != "reset"):
                _auth_fail(ip)
                return self._json({"ok": False, "error": "验证码不对或已过期，请重新获取"})
            del _state["auth_codes"][qq + "|reset"]
            u = users[qq]
            if u.get("banned"):
                return self._json({"ok": False, "error": "这个账号被暂停使用，请联系店主"})
            if not str(u.get("salt") or ""):
                u["salt"] = secrets.token_hex(8)
            u["pin_hash"] = _hash_pin(u["salt"], pin)
            u["pin_reset_at"] = time.strftime("%Y-%m-%dT%H:%M:%S")
            u["pin_cleared"] = False      # 已用重置码设好新密码，退出强制重设态
            u["banned"] = False
            tok = _issue_token(u)
            save_state()
            save_accounts()
            exp = _token_exp(tok)
            nickname = str(u.get("nickname") or qq)
        _auth_clear(ip)
        print("[AUTH] pin reset qq=%s" % qq, flush=True)
        return self._json({"ok": True, "token": tok, "qq": qq, "nickname": nickname,
                           "expires_at": exp, "reset": True}, 200, self._acct_cookie(tok))

    def auth_pin_set(self, b):
        """免密账号（验证码建号）补设密码；也允许已登录用户改密码（须带旧密码）。
        带 token 走改密/补设，不带 token 且旧密码为空时拒绝。"""
        tok = str(b.get("token", "") or "")
        pin = re.sub(r"\s", "", str(b.get("pin", "")))
        old = str(b.get("old_pin", "") or "")
        if not re.fullmatch(r"[0-9]{4,6}", pin):
            return self._json({"ok": False, "error": "新密码请填 4~6 位纯数字"})
        with _lock:
            u = _user_by_token(tok)
            if not u:
                return self._json({"ok": False, "error": "登录已过期，请重新登录"})
            has_pin = bool(str(u.get("pin_hash") or ""))
            if has_pin:
                salt = str(u.get("salt") or "")
                if _hash_pin(salt, old) != str(u.get("pin_hash")):
                    return self._json({"ok": False, "error": "原密码不对"})
            if not str(u.get("salt") or ""):
                u["salt"] = secrets.token_hex(8)
            u["pin_hash"] = _hash_pin(u["salt"], pin)
            u["pin_cleared"] = False      # 重设完成，退出 reset_required 态
            save_accounts()
            qq = next((k for k, v in _accounts["users"].items() if v is u), "")
        print("[AUTH] pin set qq=%s had=%s" % (qq, has_pin), flush=True)
        return self._json({"ok": True, "qq": qq, "has_pin": True})

    def auth_nickname(self, b):
        """改昵称：凭令牌改自己的显示名（订单/领取记录会跟着变）。"""
        tok = str(b.get("token", "") or "")
        nick = str(b.get("nickname", "") or "").strip()[:12]
        if not nick:
            return self._json({"ok": False, "error": "昵称不能为空"})
        with _lock:
            u = _user_by_token(tok)
            if not u:
                return self._json({"ok": False, "error": "登录已过期，请重新登录"})
            u["nickname"] = nick
            save_accounts()
            qq = next((k for k, v in _accounts["users"].items() if v is u), "")
        return self._json({"ok": True, "qq": qq, "nickname": nick})

    # ---------- 免密码邮箱验证码登录（鸡排店式：QQ号单字段、自动判断新老用户）----------
    def auth_otp_send(self, b):
        """登录验证码：QQ号 → 发验证码到 QQ 邮箱。独立于领餐码，带冷却/每日上限/试错限流。
        返回 is_new 让前端显示「新用户将自动建号 / 欢迎回来」，对应自动判断新老用户。"""
        ip = self.client_address[0] if self.client_address else "?"
        lim = _auth_limited(ip)
        if lim:
            return self._json({"ok": False, "error": "操作太频繁，请 %d 秒后再试" % lim, "retry_after": lim}, 429)
        qq = re.sub(r"\s", "", str(b.get("qq", "")))
        if not re.fullmatch(r"[0-9]{5,12}", qq):
            return self._json({"ok": False, "error": "请输入 5~12 位 QQ 号"})
        purpose = str(b.get("purpose") or "login").strip().lower()
        if purpose not in ("login", "register", "reset"):
            purpose = "login"
        now = time.time()
        with _lock:
            users = _accounts["users"]
            is_new = qq not in users
            if purpose == "reset" and is_new:
                return self._json({"ok": False, "is_new": True, "state": "new",
                                   "error": "这个号还没注册过，直接发登录验证码进店就好"})
            last = float(_state["auth_sent"].get(qq, 0))
            if now - last < AUTH_COOLDOWN:
                return self._json({"ok": False, "is_new": is_new,
                                   "masked": _mask_email(qq),
                                   "retry_after": int(AUTH_COOLDOWN - (now - last)) + 1,
                                   "error": "验证码已发送，请稍后再试"}, 429)
            daykey = DAY() + "|" + qq
            if int(_state["auth_daily"].get(daykey, 0)) >= AUTH_DAILY_LIMIT:
                return self._json({"ok": False, "code": "AUTH_OTP_DAILY_LIMIT",
                                   "error": "今天验证次数已用完，明天再试或联系店主"})
            code = "%0*d" % (CODE_LEN, secrets.randbelow(10 ** CODE_LEN))
            if purpose == "reset":
                subj, tmpl = AUTH_RESET_SUBJECT, AUTH_RESET_BODY_TMPL
            else:
                subj, tmpl = AUTH_MAIL_SUBJECT, AUTH_MAIL_BODY_TMPL
            ok, err, mode = send_mail(qq, code, subj, tmpl)
            if not ok:
                return self._json({"ok": False, "error": "邮件发送失败，请稍后重试或联系店主"})
            # 登录码与重置码分槽存放，互不覆盖（之前共用一个槽，先点登录再点忘记密码会让登录码失效）
            _state["auth_codes"][qq + "|" + purpose] = {"code": code, "exp": now + TTL, "purpose": purpose}
            _state["auth_sent"][qq] = now
            _state["auth_daily"][daykey] = int(_state["auth_daily"].get(daykey, 0)) + 1
            save_state()
        _auth_clear(ip)
        print("[AUTH-OTP] send qq=%s mode=%s is_new=%s purpose=%s" % (qq, mode, is_new, purpose), flush=True)
        masked = _mask_email(qq)
        return self._json({"ok": True, "ttl": TTL, "cooldown": AUTH_COOLDOWN,
                           "is_new": is_new, "purpose": purpose, "masked": masked,
                           "state": "new" if is_new else "active",
                           "msg": "验证码已发到 " + masked})

    def auth_otp_login(self, b):
        """验证码登录：校验通过后自动判断新老用户——老用户直接发令牌，新用户自动建号再发令牌。
        全自动关联：账号主键就是 QQ 号，订单/领取记录/书单按同一 QQ 归集。新用户无需设密码。"""
        ip = self.client_address[0] if self.client_address else "?"
        lim = _auth_limited(ip)
        if lim:
            return self._json({"ok": False, "error": "试错太多次，请 %d 秒后再试" % lim, "retry_after": lim}, 429)
        qq = re.sub(r"\s", "", str(b.get("qq", "")))
        code = re.sub(r"\s", "", str(b.get("code", "")))
        if not re.fullmatch(r"[0-9]{5,12}", qq) or not re.fullmatch(r"[0-9]{%d}" % CODE_LEN, code):
            return self._json({"ok": False, "error": "QQ 号或验证码格式不对"})
        with _lock:
            rec = _state["auth_codes"].get(qq + "|login")
            if not rec or rec.get("code") != code or rec.get("exp", 0) < time.time():
                _auth_fail(ip)
                return self._json({"ok": False, "error": "验证码不对或已过期"})
            del _state["auth_codes"][qq + "|login"]   # 一次性：验证通过即作废
            save_state()
            users = _accounts["users"]
            is_new = qq not in users
            if is_new:
                users[qq] = {
                    "salt": secrets.token_hex(8),
                    "pin_hash": "",   # 免密码账号：无 PIN，只能靠验证码登录
                    "nickname": str(b.get("nickname", "") or "").strip()[:12] or ("鱼客" + qq[-4:]),
                    "created": time.strftime("%Y-%m-%dT%H:%M:%S"),
                    "banned": False,
                    "tokens": {},
                    "via": "otp",   # 标记来源：邮箱验证码免密码建号
                }
            u = users[qq]
            if u.get("banned"):
                return self._json({"ok": False, "error": "这个账号被暂停使用，请联系店主"})
            tok = _issue_token(u)
            save_accounts()
            nickname = str(u.get("nickname") or qq)
            exp = _token_exp(tok)
            state = _acct_state(u)
        _auth_clear(ip)
        print("[AUTH-OTP] login qq=%s is_new=%s state=%s" % (qq, is_new, state), flush=True)
        tasted = [str(k) for k in (u.get("tasted") or {}).keys()] if isinstance(u.get("tasted"), dict) else []
        return self._json({"ok": True, "token": tok, "qq": qq, "nickname": nickname,
                           "is_new": is_new, "state": state,
                           "expires_at": exp, "masked": _mask_email(qq),
                           "tastedBookIds": tasted},
                          200, self._acct_cookie(tok))

    def owner_verify(self, b):
        """店长特殊直入通道：只核店主管理口令（nanafish），不碰食客账号库。
        营业时段与食客口令门同一套判定：打烊时店长也从正门进不去（打理请走店主后台）。"""
        ip = self.client_address[0] if self.client_address else "?"
        hs = hours_status()
        if hs["enabled"] and not hs["open"]:
            tip = "食堂已打烊，现在不开放进店哦～"
            if hs["next_open"]:
                tip += "下次开门：" + hs["next_open"] + "（北京时间）"
            return self._json({"ok": False, "closed": True, "error": tip, "hours": hs})
        lim = _auth_limited(ip)
        if lim:
            return self._json({"ok": False, "error": "试错太多次，请 %d 秒后再试" % lim, "retry_after": lim}, 429)
        if admin_ok(str(b.get("pass", "") or "")):
            _auth_clear(ip)
            with _lock:
                epoch = int(_gate.get("epoch") or 1)
            return self._json({"ok": True, "owner": True, "epoch": epoch})
        _auth_fail(ip)
        return self._json({"ok": False, "error": "店主口令不对"})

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
            with _lock:
                epoch = int(_gate.get("epoch") or 1)
            return self._json({"ok": True, "epoch": epoch})
        cnt = int(cnt or 0) + 1
        _pass_try[ip] = (cnt, now + 60) if cnt >= 5 else (cnt, 0)
        return self._json({"ok": False, "error": "口令不对，再想想～"})

    def order_report(self, b):
        """读者下单后自动上报：同一 order_no 幂等覆盖，不重复入账。
        入账同时发放餐牌号：新单现场发号，重报单保留原号——全店唯一、按序递增。"""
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
            if idx < 0:
                # 鱼牌号（群头衔）必填：新单没填直接拒收，不进账本、不发餐牌号；
                # 已入账老单的幂等重报不受影响，保证补报队列不被卡死。
                nick = str(b.get("nickname") or "").strip()
                if not nick:
                    return self._json({"ok": False, "error": "请先填好鱼牌号（群里的头衔号）再下单"})
                o["nickname"] = nick[:16]
            if idx >= 0:
                # 重报没带鱼牌号时保留账本里的原名，绝不被空值覆盖
                o["nickname"] = str(b.get("nickname") or "").strip()[:16] or \
                    str(_orders[idx].get("nickname") or "").strip() or None
                o["plate_no"] = _orders[idx].get("plate_no") if isinstance(_orders[idx].get("plate_no"), int) else next_plate()
                _orders[idx] = o
            else:
                o["plate_no"] = next_plate()
                _orders.append(o)
                if len(_orders) > MAX_ORDERS:
                    del _orders[:-MAX_ORDERS]
            save_orders()
        return self._json({"ok": True, "count": len(_orders), "plate_no": o.get("plate_no")})

    def order_picked(self, b):
        """出餐口核销回写：读者在出餐口领到专属副本后，把订单标记为已取餐。
        只有「已发放/已完成」的单子能核销；同一单重复核销幂等，保留首次时间。"""
        if not admin_ok(b.get("pass")):
            return self._json({"ok": False, "error": "口令不对"}, 403)
        plate = b.get("plate")
        try:
            pn = int(re.search(r"(\d+)", str(plate if plate is not None else "")).group(1))
        except Exception:
            pn = None
        no = str(b.get("order_no") or "").strip()
        uid = b.get("uid")
        acct = b.get("acct") if isinstance(b.get("acct"), dict) else {}
        with _lock:
            hit = None
            for o in _orders:
                if no and str(o.get("order_no") or "") == no:
                    hit = o
                    break
                if pn is not None and o.get("plate_no") == pn:
                    hit = o
                    break
            if not hit:
                return self._json({"ok": False, "error": "没有这个餐牌号的订单"})
            st = str(hit.get("status") or "待核对")
            if st in ("待核对", "已驳回", "已取消", "作废", "无效"):
                return self._json({"ok": False, "error": "订单还没发放，不能核销", "status": st})
            first = not hit.get("picked_at")
            if first:
                hit["picked_at"] = str(b.get("at") or time.strftime("%Y-%m-%dT%H:%M:%S"))
                hit["picked_uid"] = uid
                hit["picked_acct"] = {"qq": str(acct.get("qq") or "")[:20],
                                      "nickname": str(acct.get("nickname") or "")[:40]}
                hit["status"] = "已完成"
                save_orders()
        return self._json({"ok": True, "first": first, "order_no": hit.get("order_no"),
                           "plate_no": hit.get("plate_no"), "status": hit.get("status"),
                           "picked_at": hit.get("picked_at")})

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
            ensure_plates()   # 回写若丢了餐牌号字段，按序补齐，绝不重号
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

    # ---------- P1 / P2 handler（只追加） ----------
    def _client_ip(self):
        xf = self.headers.get("X-Forwarded-For") or ""
        if xf:
            return xf.split(",")[0].strip()[:64]
        try:
            return str(self.client_address[0])[:64]
        except Exception:
            return ""

    def _note_device(self, qq):
        """记一次设备指纹：UA + IP 的散列前 16 位。指纹变了才落盘，避免频繁写文件。"""
        ua = str(self.headers.get("User-Agent") or "")[:200]
        ip = self._client_ip()
        fp = hashlib.sha256((ua + "|" + ip).encode("utf-8")).hexdigest()[:16]
        with _lock:
            dev = _risk.setdefault("devices", {})
            old = dev.get(qq) if isinstance(dev.get(qq), dict) else {}
            if old.get("fp") != fp:
                dev[qq] = {"fp": fp, "ua": ua[:120], "ip": ip,
                           "at": time.strftime("%Y-%m-%dT%H:%M:%S")}
                save_risk()
        return fp

    def admin_copy_set(self, b):
        """改一条文案 / 隐藏 / 恢复默认。与前台就地编辑共用同一份存储。"""
        if not admin_ok(b.get("pass", "")):
            return self._json({"ok": False, "error": "店主口令不对"}, 403)
        k = str(b.get("key") or "").strip()
        if k not in COPY_DEF:
            return self._json({"ok": False, "error": "没有这个文案键"})
        with _lock:
            if b.get("reset"):
                _copy.pop(k, None)
            else:
                v = str(b.get("value") if b.get("value") is not None else "").strip()
                hidden = bool(b.get("hidden")) or not v
                if v == COPY_DEF[k] and not hidden:
                    _copy.pop(k, None)
                else:
                    _copy[k] = {"v": v[:4000], "hidden": hidden}
            save_copy()
            return self._json({"ok": True, "rows": copy_admin()})

    def admin_wish_op(self, b):
        """备菜队列：重算 / 调序 / 完成入库 / 手动排期 / 删除 / 推进阶段 / 改阈值。"""
        if not admin_ok(b.get("pass", "")):
            return self._json({"ok": False, "error": "店主口令不对"}, 403)
        op = str(b.get("op") or "recalc")
        with _lock:
            if op == "recalc":
                ws = b.get("wishes")
                if isinstance(ws, list) and ws:
                    wish_recalc(b.get("threshold", _wish.get("threshold")), ws)
                else:
                    # 没带心愿池（页面还没导入票数）时只改阈值，绝不清空已有队列
                    try:
                        _wish["threshold"] = max(1, min(99, int(b.get("threshold") or _wish.get("threshold") or 10)))
                    except Exception:
                        pass
                    _wish["updated"] = int(time.time())
                save_wish()
                return self._json({"ok": True, "threshold": int(_wish["threshold"]),
                                   "queue": list(_wish["queue"])})
            q = list(_wish.get("queue") or [])
            if op == "move":
                i, d = int(b.get("i") or 0), int(b.get("dir") or 0)
                j = i + d
                if 0 <= i < len(q) and 0 <= j < len(q):
                    q[i], q[j] = q[j], q[i]
                    _wish["queue"] = q
                    save_wish()
                return self._json({"ok": True, "queue": q})
            if op == "done":
                i = int(b.get("i") or 0)
                if 0 <= i < len(q):
                    it = q.pop(i)
                    done = list(_wish.get("done") or [])
                    t = str(it.get("t") or "")
                    if t and t not in done:
                        done.append(t)
                    _wish["done"] = done[-400:]
                    _wish["queue"] = q
                    save_wish()
                return self._json({"ok": True, "queue": q})
            if op == "manual":
                t = str(b.get("t") or "").strip()[:60]
                if not t:
                    return self._json({"ok": False, "error": "请先填书名"})
                cat = str(b.get("cat") or "主菜")[:8]
                if cat not in COPY_CATS:
                    cat = "其他"
                q.insert(0, {"t": t, "cat": cat, "by": "手动", "step": 0})
                _wish["queue"] = q[:60]
                save_wish()
                return self._json({"ok": True, "queue": _wish["queue"]})
            if op == "del":
                i = int(b.get("i") or 0)
                if 0 <= i < len(q):
                    q.pop(i)
                _wish["queue"] = q
                save_wish()
                return self._json({"ok": True, "queue": q})
            if op == "step":
                i, st = int(b.get("i") or 0), int(b.get("step") or 0)
                if 0 <= i < len(q):
                    q[i]["step"] = max(0, min(4, st))
                _wish["queue"] = q
                save_wish()
                return self._json({"ok": True, "queue": q})
            return self._json({"ok": False, "error": "未知操作"})

    def admin_account_op(self, b):
        """封禁 / 解封 / 清空密码。封禁同时清空令牌，出餐口那边立刻失效。"""
        if not admin_ok(b.get("pass", "")):
            return self._json({"ok": False, "error": "店主口令不对"}, 403)
        qq = str(b.get("qq") or "").strip()
        op = str(b.get("op") or "").strip()
        with _lock:
            u = _accounts["users"].get(qq)
            if not isinstance(u, dict):
                return self._json({"ok": False, "error": "没有这个账号"}, 404)
            if op == "ban":
                u["banned"] = True
                u["banned_reason"] = str(b.get("reason") or "违反站内规则")[:120]
                u["tokens"] = {}
            elif op == "unban":
                u["banned"] = False
                u["banned_reason"] = ""
            elif op == "clearpin":
                u["pin_hash"] = ""
                u["pin_cleared"] = True
                u["tokens"] = {}
            else:
                return self._json({"ok": False, "error": "未知操作"})
            save_accounts()
            return self._json({"ok": True, "account": acct_row(qq, u)})

    def my_qpin_set(self, b):
        """设置 / 重设 4 位查询密码：换设备忘单号时，用 QQ + 这 4 位把单子找回来。"""
        tok = str(b.get("token") or "").strip()
        pin = str(b.get("pin") or "").strip()
        if not re.fullmatch(r"\d{4}", pin):
            return self._json({"ok": False, "error": "查询密码是 4 位数字"})
        with _lock:
            u = _user_by_token(tok)
            if not u:
                return self._json({"ok": False, "login_required": True, "error": "请先登录"}, 401)
            if u.get("banned"):
                return self._json({"ok": False, "error": "账号已被暂停使用"}, 403)
            salt = secrets.token_hex(8)
            u["query_pin_salt"] = salt
            u["query_pin_hash"] = hashlib.sha256((salt + ":" + pin).encode("utf-8")).hexdigest()
            save_accounts()
        return self._json({"ok": True, "message": "查询密码已设置"})

    def my_orders_by_pin(self, b):
        """凭 QQ + 4 位查询密码找回自己的单子。只回摘要，绝不下发链接与副本地址。"""
        qq = re.sub(r"\s", "", str(b.get("qq") or ""))
        pin = str(b.get("pin") or "").strip()
        ip = self._client_ip()
        now = time.time()
        rec = _qpin_try.get(ip) or [0, 0.0]
        if rec[1] > now:
            return self._json({"ok": False, "retry_after": int(rec[1] - now) + 1,
                               "error": "试错次数太多，稍后再试"}, 429)
        if not re.fullmatch(r"[0-9]{5,12}", qq) or not re.fullmatch(r"\d{4}", pin):
            return self._json({"ok": False, "error": "QQ 或 4 位密码格式不对"})
        with _lock:
            u = _accounts["users"].get(qq)
            salt = str((u or {}).get("query_pin_salt") or "")
            want = str((u or {}).get("query_pin_hash") or "")
            got = hashlib.sha256((salt + ":" + pin).encode("utf-8")).hexdigest() if salt else ""
            if not isinstance(u, dict) or not want or not secrets.compare_digest(got, want):
                n = int(rec[0]) + 1
                _qpin_try[ip] = [n, now + (min(600, 30 * n) if n >= 3 else 0)]
                return self._json({"ok": False, "error": "QQ 或查询密码不对"})
            _qpin_try.pop(ip, None)
            data = my_table(qq)
        data["ok"] = True
        data["limited"] = True
        data["links"] = []
        data["copies"] = []
        data["note"] = "查询密码只回订单摘要；要看链接与专属副本请登录账号"
        return self._json(data)

    def epub_upload(self):
        """店主上传 EPUB 原件：body 为原始字节，元数据走 query。"""
        q = parse_qs(urlparse(self.path).query)
        if not admin_ok(q.get("pass", [""])[0]):
            return self._json({"ok": False, "error": "店主口令不对"}, 403)
        try:
            n = int(self.headers.get("Content-Length") or 0)
        except Exception:
            n = 0
        if n <= 0:
            return self._json({"ok": False, "error": "没有收到文件内容"}, 400)
        if n > 100 * 1024 * 1024:
            return self._json({"ok": False, "error": "文件超过 100 MB"}, 413)
        buf = bytearray()
        remain = n
        while remain > 0:
            chunk = self.rfile.read(min(1 << 20, remain))
            if not chunk:
                break
            buf += chunk
            remain -= len(chunk)
        data = bytes(buf)
        info = EPS.analyze_epub(data)
        if not info.get("ok"):
            return self._json({"ok": False, "error": info.get("error") or "不是有效的 EPUB"}, 400)
        code = re.sub(r"[^A-Za-z0-9_\-]", "", q.get("code", [""])[0])[:40]
        if not code:
            return self._json({"ok": False, "error": "请指定书目编号"}, 400)
        eid = secrets.token_hex(6)
        fname = eid + ".epub"
        try:
            with open(os.path.join(EPUB_DIR, fname), "wb") as f:
                f.write(data)
        except Exception as e:
            return self._json({"ok": False, "error": "原件保存失败：%s" % str(e)[:80]}, 500)
        ed = {
            "editionId": eid, "code": code,
            "label": str(q.get("label", ["通用版"])[0])[:60],
            "versionCode": str(q.get("versionCode", [""])[0])[:40],
            "editionType": "stk" if str(q.get("editionType", ["general"])[0]) == "stk" else "general",
            "isDefault": str(q.get("isDefault", ["false"])[0]).lower() in ("1", "true", "yes"),
            "isPublished": str(q.get("isPublished", ["true"])[0]).lower() not in ("0", "false", "no"),
            "changelog": str(q.get("changelog", [""])[0])[:240],
            "file": fname,
            "originalFilename": str(q.get("name", ["book.epub"])[0])[:120],
            "fileSizeBytes": len(data),
            "imageCount": int(info.get("imageCount") or 0),
            "watermarkableImageCount": int(info.get("watermarkableImageCount") or 0),
            "createdAt": datetime.now(CN_TZ).isoformat(timespec="seconds"),
        }
        with _lock:
            eds = _epub["editions"].setdefault(code, [])
            if ed["isDefault"]:
                for x in eds:
                    if isinstance(x, dict):
                        x["isDefault"] = False
            eds.append(ed)
            save_epub()
        print("[EPUB] upload code=%s edition=%s size=%s imgs=%s" %
              (code, eid, len(data), ed["watermarkableImageCount"]), flush=True)
        return self._json({"ok": True, "edition": ed})

    def admin_epub_editions(self, b):
        """后台版本管理：编辑 / 发布 / 删除。有下载记录的版本禁止硬删。"""
        if not admin_ok(b.get("pass", "")):
            return self._json({"ok": False, "error": "店主口令不对"}, 403)
        action = str(b.get("action") or "")
        code = re.sub(r"[^A-Za-z0-9_\-]", "", str(b.get("code") or ""))[:40]
        eid = str(b.get("editionId") or "")[:40]
        with _lock:
            eds = _epub["editions"].get(code, [])
            ed = next((x for x in eds if isinstance(x, dict) and
                       str(x.get("editionId") or "") == eid), None)
            if not ed:
                return self._json({"ok": False, "error": "找不到这个版本"}, 404)
            if action == "delete":
                if int(_epub["downloads"].get(eid) or 0) > 0:
                    return self._json({"ok": False,
                                       "error": "这个版本已有专属副本下载记录，不能硬删；请上传新版迭代"}, 400)
                _epub["editions"][code] = [x for x in eds if x is not ed]
                _epub["downloads"].pop(eid, None)
                try:
                    os.remove(os.path.join(EPUB_DIR, str(ed.get("file") or "")))
                except Exception:
                    pass
            else:
                for k in ("label", "versionCode", "editionType", "changelog"):
                    if k in b:
                        ed[k] = str(b.get(k) or "")[:240]
                for k in ("isDefault", "isPublished"):
                    if k in b:
                        ed[k] = bool(b.get(k))
                if ed.get("isDefault"):
                    for x in eds:
                        if x is not ed and isinstance(x, dict):
                            x["isDefault"] = False
            save_epub()
        return self._json({"ok": True})

    def auth_tasted(self, path, b):
        """按书「已品鉴」标记：乐观更新后由服务端权威回填（对齐鸡排店）。"""
        code = unquote(path[len("/api/auth/tasted/"):]).strip()[:40]
        qq = self._reader_qq(b)          # 注意：此函数内部会取锁，不能放进 with _lock
        if not qq:
            return self._json({"ok": False, "error": "请先登录", "qqAuthRequired": True}, 401)
        want = bool(b.get("tasted"))
        with _lock:
            u = _accounts["users"].get(qq)
            if not isinstance(u, dict):
                return self._json({"ok": False, "error": "账号不存在"}, 404)
            t = u.get("tasted") if isinstance(u.get("tasted"), dict) else {}
            if want:
                t[code] = int(time.time())
            else:
                t.pop(code, None)
            u["tasted"] = t
            save_accounts()
            ids = [str(k) for k in t.keys()]
        return self._json({"ok": True, "tastedBookIds": ids, "code": code, "tasted": want})

    def trace_upload(self):
        """接收原始 EPUB 字节做本地取证：不落盘、不入库、读完即丢。"""
        q = parse_qs(urlparse(self.path).query)
        if not admin_ok(q.get("pass", [""])[0]):
            return self._json({"ok": False, "error": "店主口令不对"}, 403)
        try:
            n = int(self.headers.get("Content-Length") or 0)
        except Exception:
            n = 0
        if n <= 0:
            return self._json({"ok": False, "error": "没有收到文件内容"})
        if n > TRACE_MAX:
            return self._json({"ok": False, "error": "文件超过 100 MB，请先在本地确认"}, 413)
        buf = bytearray()
        remain = n
        while remain > 0:
            chunk = self.rfile.read(min(1 << 20, remain))
            if not chunk:
                break
            buf += chunk
            remain -= len(chunk)
        name = unquote(q.get("name", ["upload.epub"])[0])[:120]
        raw = bytes(buf)
        res = trace_epub(raw, name)
        # 多路互证：食堂原有 OPF/零宽/署名 + 鸡排店 DCT/CSS/XHTML 三路
        try:
            fore = EPS.forensic_epub(raw)
            if fore.get("ok"):
                res["multi"] = fore
                res["uid"] = fore.get("uid") or res.get("uid") or ""
                res["fingerprintHex"] = fore.get("fingerprintHex") or ""
                res["conf"] = fore.get("conf") or 0
                res["methods"] = fore.get("methods") or []
                res["evidences"] = fore.get("evidences") or []
                res["level"] = fore.get("level") or ""
                res["hits"] = max(int(res.get("hits") or 0), int(fore.get("hits") or 0))
        except Exception as ex:
            print("[TRACE] multi-layer failed:", ex, flush=True)
        uid = str(res.get("uid") or "")
        if uid:
            with _lock:
                for kk, uu in _accounts["users"].items():
                    if not isinstance(uu, dict):
                        continue
                    # 老 trace_uid 直查；新 16 位指纹由 QQ 派生反查
                    if str(uu.get("trace_uid") or "") == uid or EPS.fp_of(kk) == uid:
                        res["match"] = acct_row(kk, uu)
                        res["trace_qq"] = kk
                        break
        return self._json(res)

    def _static(self, path):
        if path == "/":
            path = "/index.html"
        rel = unquote(path).lstrip("/")
        fp = os.path.normpath(os.path.join(BASE, rel))
        # 敏感文件永不对外托管：发信凭证、验证码状态、服务端源码
        blocked = {"config.json", "otp_state.json", "otp_state.json.tmp", "server.py",
                   "epub_editions.json", "epub_editions.json.tmp", "epub_service.py",
                   "orders_shared.json", "orders_shared.json.tmp", "openpass_state.json", "openpass_state.json.tmp",
                   "business_hours.json", "business_hours.json.tmp",
                   "otp_config.json", "otp_config.json.tmp",
                   "plate_state.json", "plate_state.json.tmp",
                   "site_control.json", "site_control.json.tmp",
                   "meal_sessions.json", "meal_sessions.json.tmp",
                   "accounts.json", "accounts.json.tmp"}
        if os.path.basename(fp) in blocked or fp.endswith(".py") or fp.endswith(".tmp"):
            return self._json({"error": "not found"}, 404)
        # EPUB 原件只能通过 /api/epub/download 经授权+打标后下发，绝不静态裸奔
        if os.path.commonpath([fp, EPUB_DIR]) == EPUB_DIR:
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
    mode = {"brevo": "BREVO 代发", "smtp": "SMTP 直发", "mock": "MOCK(未配置)"}[mail_mode()]
    print("SodaFish OTP server on :%d  mail=%s" % (PORT, mode), flush=True)
    ThreadingHTTPServer(("0.0.0.0", PORT), Handler).serve_forever()
