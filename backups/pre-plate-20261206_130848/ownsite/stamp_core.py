# -*- coding: utf-8 -*-
"""
SodaFish 小食堂 · 打标溯源核心（纯标准库）
=========================================
对接店主后台「🏷️ 打标溯源」功能区，服务于现有领餐流程：

设计原则（贴合食堂实际：发放的是网盘链接，不是可现场生成的 EPUB 文件）：
  1. 服务端权威校验：领取必须先凭「单号 + 查询凭证」在共享账本核对到真实订单，
     绝不允许凭空生成领取记录 —— 杜绝自产。
  2. 一次领取一个唯一编号（UID）：服务端 secrets 生成，不可预测、不可伪造。
  3. 可见分发戳：把 UID 尾 6 位 + 领取序号渲染成明显编号，展示给读者，
     外传截图/OCR 可凭戳反查到这一次领取 —— 杜绝二传。
  4. 每次领取留痕：领取码(脱敏)、来源、设备/浏览器、IP、时间、可见戳、哈希。
  5. 智能提醒：同凭证多设备/IP、同 IP 高频、短时间刷量自动标记。
  6. 上传可疑文件（txt/md/epub）按可见戳或 UID 反查记录。

所有状态落 stamp_records.json，敏感文件禁止静态托管。
"""
import os, re, json, time, secrets, hashlib, threading
from datetime import datetime, timezone, timedelta

CN_TZ = timezone(timedelta(hours=8))

STAMP_STATE_FILE = "stamp_records.json"     # 相对 BASE
STAMP_CONFIG_FILE = "stamp_config.json"
MAX_RECORDS = 5000

DEFAULT_CONFIG = {
    "enabled": True,          # 打标溯源总开关
    "show_stamp": True,       # 读者领餐时展示可见分发戳
    "require_verify": True,   # 必须单号+凭证校验通过才发编号（杜绝自产）
    "label": "专属领取编号",
}

_lock = threading.Lock()
_config = dict(DEFAULT_CONFIG)
_records = []   # 每条：uid, order_no, token_mask, qq_mask, books, ip, ua, device,
                #       stamp, hash, ts, source, seq


def now_cn():
    return datetime.now(CN_TZ).strftime("%Y-%m-%d %H:%M:%S")


def day_cn():
    return datetime.now(CN_TZ).strftime("%Y-%m-%d")


def mask_token(t):
    t = str(t or "")
    if len(t) <= 4:
        return "*" * len(t)
    return t[:2] + "*" * (len(t) - 4) + t[-2:]


def mask_qq(q):
    q = str(q or "")
    if len(q) <= 4:
        return "*" * len(q)
    return q[:2] + "****" + q[-2:]


def device_of(ua):
    ua = str(ua or "")
    if "MicroMessenger" in ua:
        return "微信内置"
    if "Android" in ua:
        return "安卓手机"
    if "iPhone" in ua or "iPad" in ua:
        return "苹果设备"
    if "Windows" in ua:
        return "电脑 Windows"
    if "Macintosh" in ua:
        return "电脑 Mac"
    return "其他设备"


def browser_of(ua):
    ua = str(ua or "")
    for k, v in (("Edg/", "Edge"), ("Chrome/", "Chrome"), ("Firefox/", "Firefox"),
                 ("MicroMessenger", "微信"), ("Safari/", "Safari")):
        if k in ua:
            return v
    return "浏览器"


def stamp_hash(uid, order_no, token, ts, seq):
    raw = "%s|%s|%s|%s|%s" % (uid, order_no, token, ts, seq)
    return hashlib.sha256(raw.encode("utf-8")).hexdigest()[:16]


def load(base):
    global _config, _records
    cp = os.path.join(base, STAMP_CONFIG_FILE)
    if os.path.exists(cp):
        try:
            d = json.load(open(cp, encoding="utf-8"))
            if isinstance(d, dict):
                _config.update(DEFAULT_CONFIG)
                _config.update({k: d[k] for k in DEFAULT_CONFIG if k in d})
        except Exception:
            pass
    rp = os.path.join(base, STAMP_STATE_FILE)
    if os.path.exists(rp):
        try:
            d = json.load(open(rp, encoding="utf-8"))
            if isinstance(d, list):
                _records = d[-MAX_RECORDS:]
        except Exception:
            pass


def save(base):
    for fn, obj in ((STAMP_CONFIG_FILE, _config), (STAMP_STATE_FILE, _records[-MAX_RECORDS:])):
        fp = os.path.join(base, fn)
        try:
            tmp = fp + ".tmp"
            with open(tmp, "w", encoding="utf-8") as f:
                json.dump(obj, f, ensure_ascii=False)
            os.replace(tmp, fp)
        except Exception as e:
            print("stamp save error:", fn, e, flush=True)


def config():
    with _lock:
        return dict(_config)


def set_config(base, d):
    with _lock:
        for k in DEFAULT_CONFIG:
            if k in d:
                if isinstance(DEFAULT_CONFIG[k], bool):
                    _config[k] = bool(d[k])
                else:
                    _config[k] = str(d[k])[:40]
        save(base)
        return dict(_config)


def issue(base, order, ip, ua, source="canteen"):
    """凭已核对的真实订单生成一次专属领取记录。order 必须来自服务端权威账本。"""
    with _lock:
        if not _config.get("enabled", True):
            return None, "打标溯源功能未开启"
        order_no = str(order.get("order_no", "") or "").strip()
        token = str(order.get("query_token", "") or "").strip()
        if not order_no or not token:
            return None, "订单信息不完整"
        seq = sum(1 for r in _records if r.get("order_no") == order_no) + 1
        uid = "SF" + secrets.token_hex(5).upper()          # SF + 10 位十六进制
        tail = uid[-6:]
        # 可见戳：纯字母数字段 + UID尾6位 + 序号，段间用 - 分隔，便于上传文件正则反查
        seg = re.sub(r"[^0-9A-Z]", "", (order_no or "GUEST").upper())[-6:] or "GUEST"
        stamp = "%s-%s-%02d" % (seg, tail, seq)
        ts = datetime.now(CN_TZ).strftime("%Y%m%d%H%M%S")
        h = stamp_hash(uid, order_no, token, ts, seq)
        rec = {
            "uid": uid,
            "order_no": order_no,
            "token_mask": mask_token(token),
            "qq_mask": mask_qq(order.get("qq", "")),
            "books": [str(b) for b in (order.get("book_ids") or [])],
            "ip": str(ip or ""),
            "ua": str(ua or "")[:280],
            "device": device_of(ua),
            "browser": browser_of(ua),
            "stamp": stamp,
            "hash": h,
            "ts": now_cn(),
            "date": day_cn(),
            "source": source,
            "seq": seq,
        }
        _records.append(rec)
        if len(_records) > MAX_RECORDS:
            del _records[:-MAX_RECORDS]
        save(base)
        return dict(rec), ""


def find_order(orders, no, token):
    if not orders:
        return None
    no = str(no or "").strip()
    token = str(token or "").strip()
    if not no or not token:
        return None
    return next((o for o in orders
                 if str(o.get("order_no", "")).strip() == no
                 and str(o.get("query_token", "")).strip() == token), None)


def alerts(records=None):
    """智能提醒：重复领取码跨设备/IP、同 IP 高频、短时间刷量。"""
    rs = _records if records is None else records
    now = time.time()
    out = []
    # 同订单多设备/多 IP（凭证外传的典型信号）
    by_order = {}
    for r in rs:
        by_order.setdefault(r.get("order_no", "?"), []).append(r)
    for no, rows in by_order.items():
        ips = set(x.get("ip") for x in rows if x.get("ip"))
        devs = set(x.get("device") for x in rows if x.get("device"))
        if len(rows) >= 2 and (len(ips) >= 2 or len(devs) >= 2):
            out.append({"level": "high", "text": "单号 " + no + " 在 " + str(len(ips)) +
                        " 个 IP、" + str(len(devs)) + " 种设备上领取 " + str(len(rows)) + " 次，疑似凭证外传"})
    # 同 IP 高频（24h）
    by_ip = {}
    for r in rs:
        try:
            t = time.mktime(time.strptime(r.get("ts", ""), "%Y-%m-%d %H:%M:%S"))
        except Exception:
            continue
        if now - t > 86400:
            continue
        by_ip.setdefault(r.get("ip", "?"), []).append(t)
    for ip, ts in by_ip.items():
        if len(ts) >= 8:
            out.append({"level": "high", "text": "IP " + str(ip) + " 24 小时内领取 " + str(len(ts)) + " 次，高频异常"})
        elif len(ts) >= 5:
            out.append({"level": "mid", "text": "IP " + str(ip) + " 24 小时内领取 " + str(len(ts)) + " 次，请留意"})
    # 短时间刷量（10 分钟内 >= 6 次）
    recent = []
    for r in rs:
        try:
            t = time.mktime(time.strptime(r.get("ts", ""), "%Y-%m-%d %H:%M:%S"))
        except Exception:
            continue
        if now - t <= 600:
            recent.append(t)
    if len(recent) >= 6:
        out.append({"level": "high", "text": "最近 10 分钟内领取 " + str(len(recent)) + " 次，短时刷量异常"})
    if not out:
        out.append({"level": "ok", "text": "[正常] 暂未发现重复领取、同 IP 高频或短时间刷量。"})
    return out


def stats(records=None):
    rs = _records if records is None else records
    today = day_cn()
    return {
        "total": len(rs),
        "today": sum(1 for r in rs if r.get("date") == today),
        "codes": len(set(r.get("token_mask") for r in rs)),
        "ips": len(set(r.get("ip") for r in rs if r.get("ip"))),
        "last": rs[-1].get("ts") if rs else "无",
    }


def query(q=""):
    q = str(q or "").strip().lower()
    with _lock:
        rs = list(reversed(_records))
    if not q:
        return rs
    return [r for r in rs if any(q in str(r.get(k, "")).lower()
                                 for k in ("uid", "order_no", "token_mask", "qq_mask", "ip", "stamp", "hash", "device", "books"))]


def trace(text):
    """从可疑文件内容里提取可见戳/UID/哈希，反查领取记录。"""
    text = str(text or "")
    hits = []
    with _lock:
        rs = list(_records)
    # 精确 UID
    uids = set(re.findall(r"SF[0-9A-Fa-f]{10}", text.upper()))
    # 可见戳形如 XXXXXX-XXXXXX-01
    stamps = set(re.findall(r"[0-9A-Za-z]{4,8}-[0-9A-Fa-f]{6}-\d{2}", text))
    # 哈希前 16 位
    hashes = set(re.findall(r"\b[0-9a-f]{16}\b", text))
    for r in rs:
        matched = []
        if r.get("uid", "").upper() in uids:
            matched.append("UID")
        if r.get("stamp") in stamps:
            matched.append("可见戳")
        if r.get("hash") in hashes:
            matched.append("哈希")
        if matched:
            hits.append({"record": dict(r), "matched": "+".join(matched)})
    return hits


def export_rows(fmt="csv"):
    with _lock:
        rs = list(reversed(_records))
    fields = ["uid", "order_no", "token_mask", "qq_mask", "books", "ip", "device", "browser", "stamp", "hash", "ts", "source", "seq"]
    if fmt == "json":
        return [{k: r.get(k) for k in fields} for r in rs]
    lines = [",".join(fields)]
    for r in rs:
        def cell(v):
            s = ",".join(str(x) for x in v) if isinstance(v, list) else str(v if v is not None else "")
            return '"' + s.replace('"', '""') + '"'
        lines.append(",".join(cell(r.get(k)) for k in fields))
    return lines
