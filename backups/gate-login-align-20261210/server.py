# -*- coding: utf-8 -*-
"""Soda出餐口 + 一键打标工具站（合并版）

一个服务两个门面：
  /            —— Soda出餐口（用户看）：领取码 + 下载密码 → 专属打标副本
  /tool?key=   —— 一键打标工具（自己用）：上传 EPUB/TXT/MD 全层打标
  /trace?key=  —— 在线溯源
  /records?key=—— 打标记录 + 下载记录 + 导出

公网部署：PORT=8000 python server.py --serve --host 0.0.0.0
本地使用：python server.py --serve / --list / --trace 文件
"""
import os
import sys
import re
import io
import csv
import json
import time
import html
import shutil
import zipfile
import secrets
import argparse
import tempfile
import threading
import urllib.request
import urllib.error
import urllib.parse
from datetime import datetime
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import urlparse, parse_qs, quote
from collections import Counter

BASE = os.path.dirname(os.path.abspath(__file__))
if BASE not in sys.path:
    sys.path.insert(0, BASE)
import bookmark as B
import signature as S
try:
    import guard as G          # 溯源取证增强层（L3/L4 指纹 + 完整性清单 + 回连信标）
except Exception:
    G = None

# 取证层参数：密度 every=1（每段都打指纹），信标默认开启
GUARD_EVERY = 1
GUARD_BEACON = True

CONFIG_PATH = os.path.join(BASE, 'config.json')
REG = os.path.join(BASE, '打标记录.json')
DL_REG = os.path.join(BASE, '下载登记.json')
FILES_DIR = os.path.join(BASE, 'files')
MENU_DIR = os.path.join(BASE, 'menu')
MENU_REG = os.path.join(BASE, 'menu.json')
RISK_REG = os.path.join(BASE, '风控.json')
LABEL = 'sodayu'
LOCK = threading.Lock()


# ---------- 配置 / 登记 ----------
def load_config():
    if os.path.exists(CONFIG_PATH):
        with open(CONFIG_PATH, 'r', encoding='utf-8') as f:
            return json.load(f)
    return {'admin_token': 'change-me', 'tool_password': 'nanafish',
            'download_password': 'sodayu',
            'label': LABEL, 'max_upload_mb': 300}


# ---------- 与 SodaFish 小食堂的营业/口令连通 ----------
# 出餐口不再自己存营业时间和口令，全部以食堂服务端为权威：
#   - 食堂 GET  /api/openpass        → 营业状态（是否开门、下次开门时间）
#   - 食堂 POST /api/openpass/verify → 口令校验（打烊时正确口令也进不去）
# 这样：食堂开门出餐口就开、食堂关门出餐口也关；改食堂密码出餐口同步生效。
CANTEEN_BASE = os.environ.get('CANTEEN_BASE', 'https://wbapp-gs3eugedcgdizs2ix64qgs.app.workbuddy.host')
CANTEEN_SHARE = os.environ.get('CANTEEN_SHARE', 'MDRBOBFSHV')
_GATE_CACHE = {'ts': 0.0, 'data': None}
_GATE_TTL = 20          # 营业状态缓存 20 秒（食堂前端也是 20 秒刷新）
_GATE_TIMEOUT = 6       # 食堂接口超时；超时按「开门+需口令」保守处理，绝不因网络故障放行下载


def _canteen_url(path):
    base = CANTEEN_BASE.rstrip('/')
    sep = '&' if '?' in path else '?'
    return base + path + sep + 'sharecode=' + urllib.parse.quote(CANTEEN_SHARE)


def canteen_gate_status(force=False):
    """读食堂营业状态。返回 {open, enabled, need_pass, next_open, next_close, reachable}。
    食堂不可达时按「营业中、需口令」处理（不误关，也不免口令）。"""
    now = time.time()
    if not force and _GATE_CACHE['data'] is not None and now - _GATE_CACHE['ts'] < _GATE_TTL:
        return dict(_GATE_CACHE['data'])
    out = {'open': True, 'enabled': True, 'need_pass': True,
           'next_open': '', 'next_close': '', 'reachable': False}
    try:
        req = urllib.request.Request(_canteen_url('/api/openpass'),
                                     headers={'User-Agent': 'soda-gate/1.0'})
        with urllib.request.urlopen(req, timeout=_GATE_TIMEOUT) as r:
            d = json.loads(r.read().decode('utf-8'))
        hs = d.get('hours') or {}
        out['open'] = bool(hs.get('open', True))
        out['enabled'] = bool(hs.get('enabled', False))
        out['need_pass'] = bool(d.get('enabled', True))
        out['next_open'] = str(hs.get('next_open') or '')
        out['next_close'] = str(hs.get('next_close') or '')
        out['reachable'] = True
    except Exception as e:
        print('[gate] 食堂状态读取失败，按营业中+需口令处理: %s' % e)
    _GATE_CACHE['ts'] = now
    _GATE_CACHE['data'] = dict(out)
    return out


def canteen_verify_pass(pass_text):
    """把口令交给食堂服务端校验（口令不落在出餐口），只返回布尔。
    食堂 /api/openpass/verify 内部已含营业时段判定：打烊时返回 closed。"""
    body = json.dumps({'open_pass': str(pass_text or '')}).encode('utf-8')
    try:
        req = urllib.request.Request(_canteen_url('/api/openpass/verify'), data=body,
                                     headers={'Content-Type': 'application/json',
                                              'User-Agent': 'soda-gate/1.0'})
        with urllib.request.urlopen(req, timeout=_GATE_TIMEOUT) as r:
            d = json.loads(r.read().decode('utf-8'))
        return bool(d.get('ok'))
    except urllib.error.HTTPError as he:
        # 429 等也被拒绝
        return False
    except Exception as e:
        print('[gate] 食堂口令校验失败: %s' % e)
        return False


def canteen_auth_proxy(path, payload):
    """统一账号代理：注册/登录/令牌自检/退出/店长通道原样转给食堂账号系统。
    账号库只存食堂一处，两端账号互通；出餐口不落任何密码。"""
    body = json.dumps(payload or {}).encode('utf-8')
    try:
        req = urllib.request.Request(_canteen_url(path), data=body,
                                     headers={'Content-Type': 'application/json',
                                              'User-Agent': 'soda-gate/1.0'})
        with urllib.request.urlopen(req, timeout=_GATE_TIMEOUT + 6) as r:
            return json.loads(r.read().decode('utf-8'))
    except urllib.error.HTTPError as he:
        try:
            return json.loads(he.read().decode('utf-8'))
        except Exception:
            return {'ok': False, 'error': '食堂账号服务暂时不可用，请稍后再试'}
    except Exception as e:
        print('[gate] 食堂账号代理失败 %s: %s' % (path, e))
        return {'ok': False, 'error': '食堂账号服务暂时不可用，请稍后再试'}


def canteen_get_proxy(path, qs):
    """只读接口透传：把查询串原样带给食堂，账号 / 文案 / 台账 / 心愿队列 /
    风控留痕都只有食堂一份数据，出餐口不复制、不落盘。"""
    if isinstance(qs, dict):
        qs = urllib.parse.urlencode(qs, doseq=True)
    url = _canteen_url(path)
    if qs:
        url += '&' + str(qs)
    try:
        req = urllib.request.Request(url, headers={'User-Agent': 'soda-gate/1.0'})
        with urllib.request.urlopen(req, timeout=_GATE_TIMEOUT + 6) as r:
            return json.loads(r.read().decode('utf-8'))
    except urllib.error.HTTPError as he:
        try:
            return json.loads(he.read().decode('utf-8'))
        except Exception:
            return {'ok': False, 'error': '食堂服务暂时不可用'}
    except Exception as e:
        print('[gate] 只读代理失败 %s: %s' % (path, e))
        return {'ok': False, 'error': '食堂服务暂时不可用'}


_ORDERS_CACHE = {'ts': 0.0, 'data': None}
_ORDERS_TTL = 15          # 订单账本缓存 15 秒（统计页手动刷新可 force）

_ACCT_CACHE = {'ts': 0.0, 'data': {}}
_ACCT_TTL = 120           # 令牌校验缓存 2 分钟，避免高频请求反复打食堂


def resolve_acct_token(token):
    """拿账号令牌到食堂校验（带 2 分钟缓存），返回 {qq, nickname} 或 None。"""
    token = str(token or '').strip()
    if not token:
        return None
    now = time.time()
    c = _ACCT_CACHE['data'].get(token)
    if c and now - c[0] < _ACCT_TTL:
        return c[1] if c[1] else None
    d = canteen_auth_proxy('/api/auth/check', {'token': token})
    info = None
    if d.get('ok'):
        info = {'qq': str(d.get('qq') or '')[:20],
                'nickname': str(d.get('nickname') or '')[:40]}
    _ACCT_CACHE['data'][token] = (now, info)
    # 防缓存无限增长
    if len(_ACCT_CACHE['data']) > 500:
        for tk in list(_ACCT_CACHE['data'])[:200]:
            _ACCT_CACHE['data'].pop(tk, None)
    return info


def parse_acct(headers, fields):
    """识别领餐人统一账号：优先 Cookie 里的共享令牌（双向 SSO），
    其次门页表单附带的账号字段；令牌有效以食堂返回为准，无效则用表单信息兜底。
    账号只用于后台记录展示，不参与风控判定。"""
    tok = ''
    ck = headers.get('Cookie', '') or ''
    m = re.search(r'(?:^|;\s*)soda_acct=([^;]+)', ck)
    if m:
        tok = urllib.parse.unquote(m.group(1)).strip()[:200]
    if not tok:
        tok = re.sub(r'[^\w.-]', '', str(fields.get('acct_token') or ''))[:200]
    qq = re.sub(r'[^\w-]', '', str(fields.get('acct_qq') or ''))[:20]
    nick = str(fields.get('acct_nick') or '')[:40]
    info = resolve_acct_token(tok)
    if info:
        return {'qq': info['qq'] or qq, 'nickname': info['nickname'] or nick,
                'verified': True}
    return {'qq': qq, 'nickname': nick, 'verified': False}


def canteen_fetch_orders(force=False):
    """读食堂订单账本（含个人信息），供出餐口后台统一识别/标记/溯源。
    仅服务端用店主口令访问，口令不出服务端；失败返回空列表 + 错误说明。"""
    now = time.time()
    if not force and _ORDERS_CACHE['data'] is not None and now - _ORDERS_CACHE['ts'] < _ORDERS_TTL:
        return dict(_ORDERS_CACHE['data'])
    cfg = load_config()
    pwd = str(cfg.get('canteen_admin_pass') or cfg.get('tool_password') or '')
    out = {'ok': False, 'orders': [], 'error': '', 'ts': now}
    try:
        req = urllib.request.Request(_canteen_url('/api/orders?pass=' + urllib.parse.quote(pwd)),
                                     headers={'User-Agent': 'soda-gate/1.0'})
        with urllib.request.urlopen(req, timeout=_GATE_TIMEOUT) as r:
            d = json.loads(r.read().decode('utf-8'))
        if d.get('ok') and isinstance(d.get('orders'), list):
            out['ok'] = True
            out['orders'] = d['orders']
        else:
            out['error'] = str(d.get('error') or '食堂账本读取失败')
    except Exception as e:
        out['error'] = '连不上食堂：%s' % e
        print('[orders] 食堂账本读取失败: %s' % e)
    _ORDERS_CACHE['ts'] = now
    _ORDERS_CACHE['data'] = dict(out)
    return out


def canteen_lookup_order(plate, order_no=''):
    """在食堂账本里按餐牌号/单号找单。返回 (order, err)。
    这是「必须从食堂下单才能领」的唯一入口：食堂是账本，出餐口只照着账本发餐。"""
    data = canteen_fetch_orders()
    if not data.get('ok'):
        return None, '食堂账本暂时连不上（%s），稍后再试' % (data.get('error') or '网络问题')
    pn = _norm_plate(plate)
    no = str(order_no or '').strip()
    for o in data.get('orders') or []:
        if no and str(o.get('order_no') or '') == no:
            return o, ''
        if pn is not None and _norm_plate(o.get('plate_no', '')) == pn:
            return o, ''
    return None, '食堂账本里没有餐牌号「%s」的订单，请回食堂「我的餐桌」核对餐牌号再试' % (
        str(plate or '').strip() or '空')


def canteen_mark_picked(order, uid, acct):
    """领餐成功后回写食堂：订单标记「已完成」并记下领取人与时间。
    失败不影响发餐（文件已经打好标了），只记日志，后台仍能看到出餐口记录。"""
    cfg = load_config()
    pwd = str(cfg.get('canteen_admin_pass') or cfg.get('tool_password') or '')
    payload = json.dumps({
        'pass': pwd,
        'plate': order.get('plate_no'),
        'order_no': order.get('order_no'),
        'uid': uid,
        'acct': {'qq': (acct or {}).get('qq') or '', 'nickname': (acct or {}).get('nickname') or ''},
    }).encode('utf-8')
    try:
        req = urllib.request.Request(_canteen_url('/api/orders/picked'), data=payload,
                                     headers={'Content-Type': 'application/json',
                                              'User-Agent': 'soda-gate/1.0'})
        with urllib.request.urlopen(req, timeout=_GATE_TIMEOUT) as r:
            return json.loads(r.read().decode('utf-8'))
    except Exception as e:
        print('[pickup] 回写食堂订单失败: %s' % e)
        return {'ok': False, 'error': str(e)}


def item_book_codes(cfg, item_s, item=None):
    """这道菜对应的食堂书目编号。菜品可自带 book_code(s)，常设菜回落到配置。"""
    if isinstance(item, dict):
        v = item.get('book_codes') or item.get('book_code')
        if v:
            return [str(x) for x in (v if isinstance(v, list) else [v])]
    if str(item_s or 'default') == 'default':
        v = cfg.get('canteen_book_codes') or os.environ.get('CANTEEN_BOOK_CODES')
        if v:
            return [str(x) for x in (v if isinstance(v, list) else str(v).split(',')) if str(x).strip()]
    return []


_PWD_ALPHABET = '23456789ACDEFGHJKLMNPQRSTUVWXYZ'   # 去掉 0O1IB 等易混字符


def new_download_password(n=6):
    """生成一串好念、好打、不易混淆的领取密码（每本书可以各不相同）。"""
    import secrets
    return ''.join(secrets.choice(_PWD_ALPHABET) for _ in range(n))


def find_menu_item(item_s):
    """按菜品编号取菜单记录（不判断上下架），用于读这本书的领取密码。"""
    try:
        uid = int(item_s)
    except (TypeError, ValueError):
        return None
    for it in load_menu().get('items', []):
        if it.get('uid') == uid:
            return it
    return None


def download_passwords(cfg, item_s, item=None, order=None):
    """这道菜 / 这张单可用的领取密码集合。

    优先级：订单书目的独立密码 > 菜品单独密码 > 书目编号对应的密码 > 全店默认密码。
    只要某本书设了独立密码，全店默认密码就不再对这本书生效——
    否则「每本不同」形同虚设。给了 order 就按订单里的书判，防止拿别本书的密码来领。
    """
    vals = set()
    codes = []
    if isinstance(order, dict):
        codes = [str(x).strip().upper() for x in (order.get('book_ids') or []) if str(x).strip()]
    if not codes:
        codes = [str(x).strip().upper() for x in item_book_codes(cfg, item_s, item)]
    # 独立密码写在「领取密码.json」，后台与下载必须读同一份，否则换了密码不生效
    bp = dict(cfg.get('book_passwords') or {})
    try:
        bp.update(load_book_pw().get('books') or {})
    except Exception:
        pass
    for code in codes:
        v = bp.get(code) or bp.get(code.lower()) or ''
        if isinstance(v, dict):
            v = v.get('pwd') or ''          # 领取密码.json 里每本书是一条 {pwd,at,title} 记录
        v = str(v).strip()
        if v:
            vals.add(v)
    if vals:
        return vals
    if isinstance(item, dict):
        v = str(item.get('pwd') or '').strip()
        if v:
            vals.add(v)
    if not vals:
        vals.add(str(cfg.get('download_password') or 'sodayu'))
    return vals


def _atomic_save(path, d):
    tmp = path + '.tmp'
    with open(tmp, 'w', encoding='utf-8') as f:
        json.dump(d, f, ensure_ascii=False, indent=2)
    os.replace(tmp, path)
    try:
        shutil.copyfile(path, path + '.bak')
    except Exception:
        pass


def load_rec():
    if not os.path.exists(REG):
        return {'version': 1, 'records': []}
    with open(REG, 'r', encoding='utf-8') as f:
        return json.load(f)


def save_rec(d):
    _atomic_save(REG, d)


def load_dl():
    if not os.path.exists(DL_REG):
        return {'version': 1, 'records': []}
    with open(DL_REG, 'r', encoding='utf-8') as f:
        return json.load(f)


def save_dl(d):
    _atomic_save(DL_REG, d)


def load_menu():
    if not os.path.exists(MENU_REG):
        return {'version': 1, 'items': []}
    with open(MENU_REG, 'r', encoding='utf-8') as f:
        return json.load(f)


def save_menu(d):
    _atomic_save(MENU_REG, d)


def load_risk():
    if not os.path.exists(RISK_REG):
        return {'version': 1, 'profiles': {}}
    with open(RISK_REG, 'r', encoding='utf-8') as f:
        return json.load(f)


def save_risk(d):
    _atomic_save(RISK_REG, d)


# 风控判定阈值（可在 config.json 覆盖）
RISK_DEFAULTS = {
    'risk_ref_spread': 3,     # 同一来源链接被 >=N 个不同领取码使用 → 记分享者违规
    'risk_ip_multi': 3,       # 同一 IP 出现 >=N 个不同领取码 → 嫌疑标记
    'risk_burst_count': 5,    # 同一领取码 N 分钟内领取 >=M 次 → 高频嫌疑
    'risk_burst_minutes': 30,
    'risk_max_strikes': 2,    # 累计违规达到 N 次 → 红牌黑名单
}


def risk_profile(d, kind, key):
    pk = '%s:%s' % (kind, key)
    return d['profiles'].setdefault(pk, {
        'kind': kind, 'key': key, 'card': '', 'strikes': 0,
        'pending_yellow': False, 'devices': [], 'codes': [], 'ips': [],
        'refs': [], 'history': [], 'last_flags': [], 'last_seen': '',
        'dl_times': [],
    })


def _risk_history(prof, now, rtype, detail):
    prof.setdefault('history', []).append({'time': now, 'type': rtype, 'detail': detail})
    del prof['history'][:-30]


def _lock_ips(risk, prof, now, src_key):
    """红牌连坐：锁定该身份所有已知 IP/网络。"""
    locked = 0
    for dfp in prof.get('devices', []):
        dip = dfp.split('|')[0]
        if not dip:
            continue
        ip2 = risk_profile(risk, 'ip', dip)
        if ip2.get('card') != 'red':
            ip2['card'] = 'red'
            _risk_history(ip2, now, '连坐锁定', '关联黑名单身份 %s' % src_key)
            locked += 1
    return locked


def _apply_strike(risk, prof, reason, now, cfg):
    """给档案记一次违规。返回 'yellow' 或 'red'（red=已达黑名单并连坐锁定）。"""
    prof['strikes'] = prof.get('strikes', 0) + 1
    if prof['strikes'] >= int(cfg.get('risk_max_strikes',
                                      RISK_DEFAULTS['risk_max_strikes'])):
        prof['card'] = 'red'
        prof['pending_yellow'] = False
        _risk_history(prof, now, '红牌',
                      '%s（累计违规%d次，列入黑名单）' % (reason, prof['strikes']))
        _lock_ips(risk, prof, now, '%s:%s' % (prof['kind'], prof['key']))
        return 'red'
    prof['card'] = 'yellow'
    prof['pending_yellow'] = True
    _risk_history(prof, now, '黄牌', reason)
    return 'yellow'


BLACK_MSG = ('多次违规，该身份及其所有设备/网络已被列入黑名单，'
             '永久禁止从出餐口领取文件。')


def assess_risk(code, ip, device, browser, ref, ack=False, cfg=None):
    """二传风控判定。返回 (verdict, flags, profile_key, message)
    verdict: ok / ok-ack / yellow / black。

    判定分两级：
      嫌疑标记（仅后台可见，用户无感知，不处罚）：
        同IP多码 / 换浏览器 / 换网络 / 使用扩散链接 / 高频领取
      违规（第1次黄牌弹窗警告 → 第2次红牌黑名单+连坐锁定）：
        换设备（同一领取码出现全新网络+全新设备）
        分享链接扩散（同一链接被 >=N 个不同领取码使用，违规记在分享者名下）
    """
    cfg = cfg or {}
    th_spread = int(cfg.get('risk_ref_spread', RISK_DEFAULTS['risk_ref_spread']))
    th_ipmulti = int(cfg.get('risk_ip_multi', RISK_DEFAULTS['risk_ip_multi']))
    th_burst_n = int(cfg.get('risk_burst_count', RISK_DEFAULTS['risk_burst_count']))
    th_burst_min = int(cfg.get('risk_burst_minutes', RISK_DEFAULTS['risk_burst_minutes']))
    with LOCK:
        risk = load_risk()
        now_dt = datetime.now()
        now = now_dt.strftime('%Y-%m-%d %H:%M')
        flags = []   # 嫌疑/违规标记（后台可见）
        kind = 'code' if code else 'ip'
        pkey = '%s:%s' % (kind, code or ip)
        prof = risk_profile(risk, kind, code or ip)
        ip_prof = risk_profile(risk, 'ip', ip)

        # 0) 黑名单直接拦截（身份或其任一已知设备/网络被锁）
        if prof.get('card') == 'red':
            return 'black', flags, pkey, '该领取身份已被列入黑名单，已永久停止出餐服务，如有疑问请联系作者。'
        if ip_prof.get('card') == 'red':
            return 'black', flags, 'ip:' + ip, '此设备/网络已被锁定，禁止从出餐口领取文件，如有疑问请联系作者。'

        prof['last_seen'] = now

        # 1) 环境变化分级判定
        #    同一领取码出现新指纹时：IP 和设备型号都变了 → 违规（真换设备）
        #    只换了网络（IP变、设备没变）→ 嫌疑（换WiFi/流量很常见）
        #    只换了浏览器/UA（IP、设备都没变）→ 嫌疑（换浏览器很常见）
        fp = '%s|%s|%s' % (ip, device, browser)
        known_before = list(prof.get('devices', []))
        if fp not in known_before:
            prof.setdefault('devices', []).append(fp)
            del prof['devices'][:-12]
        if known_before:
            old_ips = {d.split('|')[0] for d in known_before}
            old_devs = {d.split('|')[1] for d in known_before if len(d.split('|')) >= 2}
            if ip not in old_ips and device not in old_devs:
                flags.append('换设备违规')
            elif ip not in old_ips:
                flags.append('换网络嫌疑')
            else:
                flags.append('换浏览器嫌疑')

        # 2) 分享链接扩散：链接被 >=N 个不同领取码使用 → 违规记在分享者（首个使用者）名下
        ref_key = (ref or '')[:120]
        if ref_key and code:
            ref_prof = risk_profile(risk, 'ref', ref_key)
            if code not in ref_prof.setdefault('codes', []):
                ref_prof['codes'].append(code)
                del ref_prof['codes'][:-50]
            n_users = len(ref_prof['codes'])
            if n_users >= th_spread and not ref_prof.get('sharer_struck'):
                ref_prof['sharer_struck'] = True
                sharer = ref_prof['codes'][0]
                _risk_history(ref_prof, now, '扩散',
                              '链接已被 %d 个不同身份使用，违规记在分享者 %s 名下' % (n_users, sharer))
                if code == sharer:
                    flags.append('分享链接扩散')
                    v = _apply_strike(risk, prof,
                                      '分享链接扩散（其分享的链接被%d个身份使用）' % n_users, now, cfg)
                    if v == 'red':
                        save_risk(risk)
                        print('  ⛔ 红牌黑名单: %s IP=%s 原因=分享链接扩散' % (pkey, ip))
                        return 'black', flags, pkey, BLACK_MSG
                else:
                    # 当前领取者只记嫌疑；分享者不在场，直接在分享者档案记违规
                    flags.append('使用扩散链接嫌疑')
                    sprof = risk_profile(risk, 'code', sharer)
                    if sprof.get('card') != 'red':
                        v = _apply_strike(risk, sprof,
                                          '分享链接扩散（其分享的链接被%d个身份使用）' % n_users, now, cfg)
                        if v == 'red':
                            print('  ⛔ 分享者红牌黑名单(离线记录): %s' % sharer)
            elif n_users >= th_spread:
                flags.append('使用扩散链接嫌疑')

        # 3) 同IP多码：仅嫌疑标记，不记违规（校园/公司网会误伤）
        if code and code not in ip_prof.setdefault('codes', []):
            ip_prof['codes'].append(code)
            del ip_prof['codes'][:-50]
        if len(ip_prof.get('codes', [])) >= th_ipmulti:
            flags.append('同IP多码嫌疑')

        # 4) 高频领取：同一领取码短时间内反复领取 → 仅嫌疑标记
        times = prof.setdefault('dl_times', [])
        times.append(now_dt.timestamp())
        del times[:-120]
        recent = [t for t in times if t >= now_dt.timestamp() - th_burst_min * 60]
        if len(recent) >= th_burst_n:
            flags.append('高频领取嫌疑')

        # 5) 当前身份的违规落地（换设备违规）
        if '换设备违规' in flags:
            v = _apply_strike(risk, prof, '换设备违规（同一领取码更换了全新网络+设备）', now, cfg)
            if v == 'red':
                save_risk(risk)
                print('  ⛔ 红牌黑名单: %s IP=%s 原因=换设备违规' % (pkey, ip))
                return 'black', flags, pkey, BLACK_MSG

        prof['last_flags'] = flags

        # 6) 未确认的黄牌：确认后放行；未确认则持续弹警告
        if prof.get('pending_yellow'):
            if ack:
                prof['pending_yellow'] = False
                _risk_history(prof, now, '黄牌确认', '用户已确知警告并领取')
                save_risk(risk)
                return 'ok-ack', flags, pkey, ''
            reason = ''
            for h in reversed(prof.get('history', [])):
                if h.get('type') == '黄牌':
                    reason = h.get('detail', '')
                    break
            save_risk(risk)
            return 'yellow', flags, pkey, ('系统检测到疑似二次传播行为（%s），已记录黄牌警告一次。'
                                           '请确认知悉后继续领取；再次违规将列入黑名单，永久禁止领取。'
                                           % (reason or '行为异常'))
        save_risk(risk)
        return 'ok', flags, pkey, ''


def next_uid():
    with LOCK:
        used = []
        used += [x.get('uid', 0) for x in B.load_reg().get('distributions', [])]
        used += [x.get('uid', 0) for x in load_rec().get('records', [])]
        used += [x.get('uid', 0) for x in load_dl().get('records', [])]
        return max(used or [0]) + 1


def register_stamp(uid, meta):
    with LOCK:
        rec = {
            'uid': uid,
            'filename': meta.get('filename', ''),
            'outname': meta.get('outname', ''),
            'ext': meta.get('ext', ''),
            'size': meta.get('size', 0),
            'sha256': meta.get('sha', ''),
            'ts': meta.get('ts', ''),
            'time': datetime.now().strftime('%Y-%m-%d %H:%M:%S'),
            'label': meta.get('label', LABEL),
            'note': meta.get('note', ''),
            'every': meta.get('every', 2),
            'visible_stamp': meta.get('stamp', ''),
            'sig': meta.get('sig'),
            'mark_len': meta.get('mark_len', 0),
            'token': meta.get('token', ''),
            'ip': meta.get('ip', ''),
            'guard': meta.get('guard'),
            'book_title': meta.get('book_title', ''),
            'book_author': meta.get('book_author', ''),
        }
        mr = load_rec()
        mr.setdefault('records', []).append(rec)
        save_rec(mr)
        br = B.load_reg()
        br.setdefault('distributions', []).append({
            'uid': uid,
            'recipient': rec['note'] or ('打标工具站 · ' + rec['filename'][:40]),
            'label': rec['label'],
            'note': ' | '.join(x for x in ['打标工具站', rec['note'], rec['ip']] if x),
            'time': rec['time'],
            'source': rec['filename'],
            'marked_file': rec['outname'],
            'sha256': rec['sha256'],
            'size': rec['size'],
            'mark_len': rec['mark_len'],
            'stamp': rec['visible_stamp'],
            'ip': rec['ip'],
        })
        B.save_reg(br)
    return rec


def register_download(uid, meta):
    with LOCK:
        rec = dict(meta)
        rec['uid'] = uid
        rec['time'] = datetime.now().strftime('%Y-%m-%d %H:%M:%S')
        dr = load_dl()
        dr.setdefault('records', []).append(rec)
        save_dl(dr)
        br = B.load_reg()
        br.setdefault('distributions', []).append({
            'uid': uid,
            'recipient': rec.get('code') or '（未填领取码）',
            'label': rec.get('label', LABEL),
            'note': ' | '.join(x for x in ['出餐口下载', rec.get('ref_label', ''), rec.get('ip', '')] if x),
            'time': rec['time'],
            'source': rec.get('source', ''),
            'marked_file': rec.get('outname', ''),
            'sha256': rec.get('sha', ''),
            'size': rec.get('size', 0),
            'mark_len': rec.get('mark_len', 0),
            'stamp': rec.get('stamp', ''),
            'ip': rec.get('ip', ''),
        })
        B.save_reg(br)
    return rec


def clean_old_files(max_hours=24):
    try:
        cutoff = time.time() - max_hours * 3600
        for n in os.listdir(FILES_DIR):
            p = os.path.join(FILES_DIR, n)
            try:
                if os.path.isfile(p) and os.path.getmtime(p) < cutoff:
                    os.remove(p)
            except OSError:
                pass
    except OSError:
        pass


# ---------- 打标 ----------
def stamp_one(upload_path, out_path, opts):
    uid = next_uid()
    key = B.get_key()
    ts = str(int(time.time()))
    mark = B.encode_mark(uid, key, ts)
    label = opts['label']
    stamp = B.visible_stamp(uid, key, ts, label) if opts['visible'] else None
    ext = opts['ext']

    if ext == '.epub':
        B.mark_epub(upload_path, out_path, mark, uid, key, ts, stamp,
                    opts['every'], label, sig=opts['sign'])
        sig = None
        if opts['sign']:
            try:
                S.add_signature(out_path, out_path)
                sig = S.verify(out_path)
            except Exception as e:
                print('  可见署名层失败（隐形token仍在）: %s' % e)
    else:
        B.mark_txt(upload_path, out_path, mark, B.detect_enc(upload_path),
                   stamp, sig=opts['sign'])
        sig = None

    # —— 取证增强层（纯叠加，失败不影响原标记）——
    guard_info = None
    if G is not None:
        gtmp = out_path + '.guarded'
        try:
            gmeta = {'code': opts.get('code', ''), 'device': opts.get('device', ''),
                     'ip': opts.get('ip', ''), 'book': opts.get('book', ''), 'ts': ts}
            rep = G.guard_file(out_path, gtmp, uid, gmeta,
                               beacon_url=opts.get('beacon_url'),
                               every=int(opts.get('guard_every', GUARD_EVERY)))
            os.replace(gtmp, out_path)
            guard_info = {'nonce': rep['payload']['nonce'],
                          'beacon': bool(opts.get('beacon_url')),
                          'segments': rep['manifest']['n']}
        except Exception as e:
            print('  取证层叠加失败（原标记仍在）: %s' % e)
            if os.path.exists(gtmp):
                try:
                    os.remove(gtmp)
                except OSError:
                    pass

    return {
        'uid': uid, 'ts': ts, 'sha': B.sha256(out_path),
        'size': os.path.getsize(out_path), 'mark_len': len(mark),
        'stamp': stamp or '', 'label': label, 'every': opts['every'],
        'sig': sig, 'ext': ext, 'guard': guard_info,
    }


def find_file(rec):
    if not rec.get('token'):
        return None
    p = os.path.join(FILES_DIR, rec['token'] + rec.get('ext', '.epub'))
    return p if os.path.exists(p) else None


def guess_book_info(path, filename=''):
    """智能识别书名与作者：EPUB 读 OPF 元数据；TXT/MD 读文首；兜底清洗文件名。"""
    title, author = '', ''
    ext = os.path.splitext(path)[1].lower()
    try:
        if ext == '.epub':
            with zipfile.ZipFile(path) as z:
                opf_name = None
                try:
                    container = z.read('META-INF/container.xml').decode('utf-8', 'ignore')
                    m = re.search(r'full-path="([^"]+)"', container)
                    if m:
                        opf_name = m.group(1)
                except KeyError:
                    pass
                if not opf_name:
                    cands = [n for n in z.namelist() if n.lower().endswith('.opf')]
                    opf_name = cands[0] if cands else None
                if opf_name:
                    opf = z.read(opf_name).decode('utf-8', 'ignore')
                    mt = re.search(r'<dc:title[^>]*>([^<]+)</dc:title>', opf, re.I)
                    ma = re.search(r'<dc:creator[^>]*>([^<]+)</dc:creator>', opf, re.I)
                    if mt:
                        title = mt.group(1).strip()
                    if ma:
                        author = re.sub(r'\s*[,，;；/]\s*(author|creator).*$', '', ma.group(1).strip(), flags=re.I)
        else:
            enc = 'utf-8'
            try:
                enc = B.detect_enc(path)
            except Exception:
                pass
            with open(path, 'r', encoding=enc, errors='ignore') as f:
                head = f.read(4096)
            mt = re.search(r'《([^》]{2,60})》', head)
            if mt:
                title = mt.group(1).strip()
            ma = re.search(r'(?:^|\n)\s*(?:作者|Author|by)[:：]?\s*([^\n\r《》]{2,40})', head, re.I)
            if ma:
                author = ma.group(1).strip()[:30].strip()
            if not title:
                for line in head.splitlines():
                    line = line.strip().lstrip('\ufeff')
                    if len(line) >= 2 and not re.match(
                            r'^(作者|文案|简介|首发|排版|制作|转载|声明|免责|更新|章节|目录|序章|正文)', line):
                        title = line[:50]
                        break
    except Exception as e:
        print('  书名识别失败（用文件名兜底）: %s' % e)
    if not title:
        base = os.path.splitext(os.path.basename(filename or path))[0]
        base = re.sub(r'\s*[（(]\s*(z[\s.\-]*lib|1lib)[^）)]*\)?\s*', '', base, flags=re.I)
        # 文件名里末尾的括号组通常是作者，如 "书名 (云和松阳)"
        mp = re.search(r'[（(]\s*([^）()]{2,30})\s*[）)]\s*$', base)
        if mp and not author:
            author = mp.group(1).strip()
        base = re.sub(r'\s*[（(][^）)]*[）)]\s*$', '', base)
        title = base.strip() or '未命名'
    return title[:80], author[:40]


# ---------- 请求辅助 ----------
def key_ok(given, expected):
    return secrets.compare_digest(str(given).encode('utf-8'), str(expected).encode('utf-8'))


def auth_ok(key, cfg):
    """工具台口令：管理口令或鱼图标口令均可。"""
    return key_ok(key, cfg.get('admin_token', '')) or key_ok(key, cfg.get('tool_password', ''))


def get_client_ip(headers, addr):
    xf = headers.get('X-Forwarded-For', '') or ''
    real = headers.get('X-Real-IP', '') or ''
    ip = xf.split(',')[0].strip() if xf else (real.strip() or addr[0])
    return ip, (xf + ' | ' + real)[:240]


def build_beacon_url(headers, qs):
    """回连信标绝对地址：取当前请求的 Host + sharecode，保证阅读器能直接回连。
    取不到 Host 时返回 None（仅关闭信标，不影响打标）。"""
    if not GUARD_BEACON:
        return None
    try:
        host = (headers.get('Host') or '').strip()
        if not host or 'localhost' in host or host.startswith('127.'):
            return None
        url = 'https://%s/api/beacon' % host
        sc = (qs.get('sharecode') or [''])[0]
        if sc:
            url += '?sharecode=' + quote(sc, safe='')
        return url
    except Exception:
        return None


def parse_multipart(body, ctype):
    fields, files = {}, {}
    m = re.search(r'boundary=(?:"([^"]+)"|([^;]+))', ctype or '', re.I)
    if not m:
        return fields, files
    boundary = (m.group(1) or m.group(2)).strip().strip('"')
    delim = ('--' + boundary).encode('utf-8')
    for part in body.split(delim):
        p = part.strip(b'\r\n')
        if not p or p == b'--':
            continue
        head, sep, data = p.partition(b'\r\n\r\n')
        if not sep:
            continue
        h = head.decode('utf-8', 'ignore')
        nm = re.search(r'name="([^"]*)"', h)
        if not nm:
            continue
        name = nm.group(1)
        fn = re.search(r'filename="([^"]*)"', h)
        if fn and fn.group(1):
            files[name] = (os.path.basename(fn.group(1)), data.rstrip(b'\r\n'))
        else:
            fields[name] = data.decode('utf-8', 'ignore').strip()
    return fields, files


def parse_form(body):
    from urllib.parse import unquote_plus
    out = {}
    for kv in body.decode('utf-8', 'ignore').split('&'):
        k, _, v = kv.partition('=')
        if k:
            out[unquote_plus(k)] = unquote_plus(v)
    return out


def detect_device(ua):
    ua = ua or ''
    if 'MicroMessenger' in ua:
        return '微信内'
    if 'QQ/' in ua:
        return 'QQ内'
    if 'iPhone' in ua or 'iPad' in ua or 'Android' in ua or 'Mobile' in ua:
        return '手机'
    return '电脑'


def detect_browser(ua):
    ua = ua or ''
    if 'MicroMessenger' in ua:
        return '微信'
    if 'QQ/' in ua:
        return 'QQ'
    if 'Edg/' in ua:
        return 'Edge'
    if 'Chrome' in ua:
        return 'Chrome'
    if 'Firefox' in ua:
        return 'Firefox'
    if 'Safari' in ua:
        return 'Safari'
    return '其他'


def ref_label(ref):
    ref = (ref or '')[:200]
    if not ref:
        return '直接访问'
    low = ref.lower()
    if 'qq.com' in low or 'qzone' in low:
        return 'QQ'
    if 'weixin' in low or 'wechat' in low:
        return '微信'
    if 'workbuddy' in low:
        return '分享链接'
    return ref[:60]


def human_size(n):
    if n >= 1048576:
        return '%.1f MB' % (n / 1048576.0)
    if n >= 1024:
        return '%.1f KB' % (n / 1024.0)
    return '%d B' % n


def sig_text(sg):
    if not sg:
        return '未检出'
    if all([sg.get('metadata'), sg.get('css'), sg.get('image'),
            sg.get('css_linked') == sg.get('pages'),
            sg.get('dom_mark') == sg.get('pages')]):
        return '四层齐全'
    return 'metadata=%s CSS=%s 图片=%s 链接=%d/%d DOM=%d/%d' % (
        sg.get('metadata'), sg.get('css'), sg.get('image'),
        sg.get('css_linked', 0), sg.get('pages', 0),
        sg.get('dom_mark', 0), sg.get('pages', 0))


# ---------- 溯源 ----------
def trace_file(path, display=None):
    cfg = load_config()
    key = B.get_key()
    reg = B.load_reg()
    own = {r.get('uid'): r for r in load_rec().get('records', [])}
    dl = {r.get('uid'): r for r in load_dl().get('records', [])}

    votes = {}
    total = 0
    coverage = {}
    stamp_hits = []
    label_set = {cfg.get('label', LABEL), LABEL}
    stamp_pat = re.compile(r'内部流转编号\s*(\d{8})-(\d{4})-([0-9A-F]{4})')

    html_total = 0
    sig_tokens = 0
    for name, text in B.read_markables(path):
        if name.lower().endswith(('.xhtml', '.html', '.htm')):
            html_total += 1
        toks = B.decode_sigs(text)
        if toks:
            sig_tokens += len(toks)
        for m in re.finditer(r'name="book-trace-label"\s+content="([^"]+)"', text):
            label_set.add(m.group(1))
        hits = B.decode_marks(text, key)
        if hits:
            coverage[name] = len(hits)
        for uid, ts in hits:
            votes[uid] = votes.get(uid, 0) + 1
            total += 1
        for m in stamp_pat.finditer(text):
            date_s, uid_s, code_s = m.groups()
            try:
                ts2 = str(int(time.mktime(time.strptime(date_s, '%Y%m%d'))))
                if any(code_s in B.visible_stamp(int(uid_s), key, ts2, lbl) for lbl in label_set):
                    stamp_hits.append(int(uid_s))
            except Exception:
                pass

    h = B.sha256(path)
    try:
        sig = S.verify(path)
    except Exception:
        sig = None
    # 取证增强层：解 L3/L4 指纹 + 完整性清单 + 信标日志（失败不阻断原溯源）
    forensic = None
    if G is not None:
        try:
            forensic = G.verify_file(path)
        except Exception as e:
            forensic = {'error': str(e)}
    exact_own = [r for r in own.values() if r.get('sha256') == h]
    exact_dl = [r for r in dl.values() if r.get('sha256') == h]
    exact_reg = [d for d in reg.get('distributions', []) if d.get('sha256') == h]
    ranked = sorted(votes.items(), key=lambda x: -x[1])
    stamp_uid = Counter(stamp_hits).most_common(1)[0][0] if stamp_hits else None
    if exact_own:
        uid = exact_own[0].get('uid')
        why = '文件哈希与本站打标记录完全一致'
    elif exact_dl:
        uid = exact_dl[0].get('uid')
        why = '文件哈希与出餐口下载记录完全一致'
    elif exact_reg:
        uid = exact_reg[0].get('uid')
        why = '文件哈希与分发登记完全一致'
    elif stamp_uid:
        uid = stamp_uid
        why = '可见分发戳命中'
    elif ranked:
        uid = ranked[0][0]
        why = '隐形水印投票命中'
    else:
        uid = None
        why = '未检出有效标记'

    own_rec = own.get(uid)
    dl_rec = dl.get(uid)
    registry = [d for d in reg.get('distributions', []) if d.get('uid') == uid]
    confidence = round(ranked[0][1] * 100.0 / total, 1) if ranked and total else 0.0

    if dl_rec:
        summary = '锁定：出餐口 UID %d，领取码“%s”，%s / %s，IP %s，时间 %s。' % (
            uid, dl_rec.get('code') or '（未填）', dl_rec.get('device', ''),
            dl_rec.get('browser', ''), dl_rec.get('ip', ''), dl_rec.get('time', ''))
    elif own_rec:
        summary = '锁定：工具站 UID %d，打标时间 %s，文件“%s”。' % (
            uid, own_rec.get('time', ''), own_rec.get('filename', ''))
    elif registry:
        d = registry[0]
        summary = '登记库匹配：接收者“%s”，UID %s，分发时间 %s。' % (
            d.get('recipient', ''), uid, d.get('time', ''))
    else:
        summary = '水印有效，但登记表中没有对应 UID；可能是其他批次或伪造。'

    return {
        'display': display or os.path.basename(path),
        'hash': h,
        'labels': sorted(label_set),
        'coverage': {'pages': len(coverage), 'html_total': html_total, 'hits': total,
                     'max_per_page': max(coverage.values()) if coverage else 0},
        'votes': ranked[:8],
        'total': total,
        'stamp_uid': stamp_uid,
        'stamp_hits': len(stamp_hits),
        'confidence': confidence,
        'exact': bool(exact_own or exact_dl or exact_reg),
        'why': why,
        'uid': uid,
        'own': own_rec,
        'dl': dl_rec,
        'registry': registry[0] if registry else None,
        'summary': summary,
        'signature': sig,
        'sig_tokens': sig_tokens,
        'forensic': forensic,
    }


# ---------- 页面模板 ----------
STYLE = """
:root{--bg:#f6f7f9;--card:#fff;--ink:#1f2430;--sub:#6b7280;--line:#e5e7eb;
--accent:#3b6ef5;--ok:#0a8f5b;--warn:#b45309;--err:#c23b3b}
*{box-sizing:border-box;margin:0;padding:0}
body{font-family:-apple-system,'Segoe UI','Microsoft YaHei',sans-serif;background:var(--bg);
color:var(--ink);line-height:1.6;padding:32px 16px 60px}
.wrap{max-width:860px;margin:0 auto}
h1{font-size:26px;margin-bottom:6px}
.sub{color:var(--sub);font-size:14px;margin-bottom:24px}
.card{background:var(--card);border:1px solid var(--line);border-radius:14px;padding:24px;margin-bottom:20px}
.card h2{font-size:17px;margin-bottom:14px}
label{display:block;font-size:13px;color:var(--sub);margin:12px 0 6px}
input[type=text],input[type=password],input[type=number],select{width:100%;padding:10px 12px;
border:1px solid var(--line);border-radius:8px;font-size:14px;background:#fff}
.drop{border:2px dashed #c7cfdd;border-radius:12px;padding:36px 16px;text-align:center;cursor:pointer;
transition:.15s;background:#fbfcfe}
.drop.on{border-color:var(--accent);background:#f0f4ff}
.drop b{color:var(--accent)}
.drop .fn{margin-top:8px;font-size:14px;color:var(--ink)}
.btn{display:inline-block;background:var(--accent);color:#fff;border:0;border-radius:8px;
padding:11px 26px;font-size:15px;cursor:pointer;margin-top:16px}
.btn:disabled{opacity:.5;cursor:not-allowed}
.btn.ghost{background:#fff;color:var(--ink);border:1px solid var(--line)}
.row{display:flex;gap:14px;flex-wrap:wrap}
.row>div{flex:1;min-width:180px}
.chk{display:flex;align-items:center;gap:8px;font-size:14px;color:var(--ink);margin-top:12px}
.chk input{width:16px;height:16px}
.hint{font-size:12px;color:var(--sub);margin-top:4px}
.ok{color:var(--ok)}.warn{color:var(--warn)}.err{color:var(--err)}
table{width:100%;border-collapse:collapse;font-size:13px;margin-top:12px}
th,td{border-bottom:1px solid var(--line);padding:8px 6px;text-align:left;word-break:break-all}
th{color:var(--sub);font-weight:600;white-space:nowrap}
.kv{display:grid;grid-template-columns:110px 1fr;gap:6px 12px;font-size:14px;margin-top:10px}
.kv .k{color:var(--sub)}
.badge{display:inline-block;background:#eef2ff;color:var(--accent);border-radius:99px;
padding:2px 10px;font-size:12px;margin-right:6px}
.empty{color:var(--sub);text-align:center;padding:20px}
.mono{font-family:Consolas,monospace;font-size:12px}
a{color:var(--accent);text-decoration:none}
.top{display:flex;justify-content:space-between;align-items:baseline;margin-bottom:20px}
h3{font-size:15px;margin:18px 0 4px}
"""


def page(title, body, cls='', extra_css='', extra_head=''):
    return ('<!DOCTYPE html><html lang="zh-CN"><head><meta charset="utf-8">'
            '<meta name="viewport" content="width=device-width,initial-scale=1">'
            '<title>%s</title>%s<style>%s%s</style></head>'
            '<body class="%s"><div class="wrap">%s</div></body></html>'
            % (html.escape(title), extra_head, STYLE, extra_css, html.escape(cls), body))


# —— Soda出餐口（公开）· 复古邮票风 ——
PORTAL_CSS = """
body.portal{
  --paper:#efe7d3;          /* 陈年纸张底色 */
  --cream:#fffcf2;          /* 邮票票面 */
  --ink:#42382a;            /* 墨棕 */
  --ink2:#6e5f48;           /* 浅墨 */
  --red:#a63a32;            /* 印章红 */
  --blue:#3c5a6e;           /* 邮戳蓝 */
  --gold:#9c7c3c;           /* 鎏金 */
  --accent:var(--red);
  color:var(--ink);
  font-family:'Noto Serif SC','Source Han Serif SC','Songti SC',STSong,SimSun,Georgia,'Times New Roman',serif;
  background-color:var(--paper);
  background-image:
    radial-gradient(ellipse 120% 60% at 50% -10%, rgba(255,251,240,.75), transparent 70%),
    radial-gradient(ellipse 90% 50% at 50% 115%, rgba(146,116,72,.14), transparent 70%),
    repeating-linear-gradient(0deg, rgba(120,92,58,.03) 0 1px, transparent 1px 3px),
    repeating-linear-gradient(90deg, rgba(120,92,58,.025) 0 1px, transparent 1px 3px);
}
/* ===== 三端自适应布局骨架 =====
   手机(<481px)：单栏纵排，窄边距
   平板(481-859px)：单栏居中 640px
   桌面(≥860px)：顶部双栏——左主邮票标题框 + 右公告信笺，下方通栏菜单 */
body.portal .wrap{max-width:680px}
body.portal a{color:var(--blue)}

/* ===== 邮票齿孔通用技法：票面四周打半圆齿孔，drop-shadow 跟随齿孔轮廓 ===== */
.stamp-face,.hero,.dish,#modal{
  background-color:var(--cream);
  background-image:
    radial-gradient(circle, var(--paper) 3.5px, transparent 4px),
    radial-gradient(circle, var(--paper) 3.5px, transparent 4px),
    radial-gradient(circle, var(--paper) 3.5px, transparent 4px),
    radial-gradient(circle, var(--paper) 3.5px, transparent 4px);
  background-size:12px 12px,12px 12px,12px 12px,12px 12px;
  background-position:0 -6px, 0 calc(100% - 6px), -6px 0, calc(100% - 6px) 0;
  background-repeat:repeat-x,repeat-x,repeat-y,repeat-y;
  border-radius:4px;
  filter:drop-shadow(0 2px 5px rgba(66,56,42,.16)) drop-shadow(0 8px 22px rgba(66,56,42,.08));
}

/* ===== 主邮票（标题框·层次第一级） ===== */
.hero{position:relative;width:min(380px,92%);margin:2rem auto .4rem;text-align:center;
  padding:1.7rem 1.35rem 1.5rem}
.hero::before{content:'';position:absolute;inset:7px;border:1px solid rgba(66,56,42,.35);
  outline:3px double rgba(66,56,42,.22);outline-offset:2px;pointer-events:none;border-radius:2px}
/* 邮戳：红色圆形验讫章（已移除）
.hero::after —— 不再使用 */
/* 作者入口：最初版白底圆形头像框 */
.hero-fish{display:inline-flex;align-items:center;justify-content:center;width:60px;height:60px;
  cursor:pointer;user-select:none;background:#fff;border-radius:50%;overflow:hidden;
  box-shadow:0 4px 16px rgba(47,158,143,.18);transition:transform .2s,box-shadow .2s}
.hero-fish img{width:100%;height:100%;object-fit:cover;display:block;border-radius:50%}
.hero-fish:hover{transform:translateY(-3px) scale(1.05);box-shadow:0 8px 22px rgba(47,158,143,.28)}
.hero-en{font-size:.62rem;letter-spacing:4px;color:var(--blue);margin-top:12px;text-transform:uppercase}
body.portal h1{font-size:clamp(1.4rem,3.4vw + .5rem,1.72rem);font-weight:700;letter-spacing:2px;
  margin:6px 0 8px;color:var(--ink);line-height:1.35}
.hero-sub{font-size:.66rem;letter-spacing:2px;color:var(--ink2);text-transform:uppercase}

/* ===== 公告（信笺·层次第二级） ===== */
.notice{position:relative;width:min(560px,94%);margin:1.3rem auto 0;padding:1.05rem 1.3rem;
  text-align:left;font-size:.82rem;line-height:1.75;color:var(--ink2);
  border:4px solid transparent;
  border-image:repeating-linear-gradient(45deg,
    var(--red) 0 10px, var(--cream) 10px 20px,
    var(--blue) 20px 30px, var(--cream) 30px 40px) 4;
  background:var(--cream);border-radius:0;
  box-shadow:0 1px 4px rgba(66,56,42,.14)}
.notice b{color:var(--ink)}
.notice-title{font-weight:700;font-size:.9rem;color:var(--red);margin-bottom:.35rem;letter-spacing:1px}

/* ===== 今日菜单（分隔标题·层次第三级） ===== */
.menu-sec{display:flex;align-items:center;gap:.9rem;margin:2.4rem 0 1.4rem}
.menu-sec::before,.menu-sec::after{content:'';flex:1;border-top:1px solid rgba(66,56,42,.3);
  border-bottom:1px solid rgba(66,56,42,.18);height:3px}
.menu-sec h2{font-size:clamp(1.15rem,2vw + .4rem,1.3rem);letter-spacing:4px;border:0;margin:0;
  color:var(--ink);white-space:nowrap}
.menu-sec .en{font-size:.66rem;letter-spacing:2px;color:var(--gold);text-transform:uppercase;white-space:nowrap}

/* ===== 菜品（小邮票·层次第四级，与公告同宽对齐） ===== */
.dish{width:min(560px,94%);margin:0 auto 16px;padding:1.2rem 1.4rem;transition:filter .2s}
.dish:hover{filter:drop-shadow(0 4px 9px rgba(66,56,42,.24)) drop-shadow(0 10px 24px rgba(66,56,42,.1))}
.dish-tag{display:inline-block;font-size:.7rem;font-weight:700;letter-spacing:2px;
  color:var(--red);border:1px solid rgba(166,58,50,.55);background:rgba(166,58,50,.06);
  padding:2px 9px;border-radius:2px}
.dish summary{cursor:pointer;list-style:none;display:flex;align-items:baseline;gap:.6rem;
  flex-wrap:wrap;margin-top:.55rem}
.dish summary::-webkit-details-marker{display:none}
.dish summary::after{content:'▸';margin-left:auto;color:var(--gold);font-size:.85rem;transition:transform .2s}
.dish[open] summary::after{transform:rotate(90deg)}
.dish summary b{font-size:1.06rem;font-weight:700;letter-spacing:1px;color:var(--ink)}
.dish-meta{font-size:.74rem;color:var(--gold)}
.dish form{margin-top:1rem;padding-top:1rem;border-top:1px dashed rgba(66,56,42,.35)}

/* ===== 领餐教程（常设·免密码直达） ===== */
.dish.guide-dish{border:1px dashed rgba(166,58,50,.45);background:rgba(166,58,50,.035)}
.guide-open{display:flex;align-items:baseline;gap:.6rem;flex-wrap:wrap;margin-top:.55rem;text-decoration:none;color:inherit}
.guide-open b{font-size:1.06rem;font-weight:700;letter-spacing:1px;color:var(--ink)}
.guide-open .dish-meta{font-size:.74rem;color:var(--gold)}
.guide-go{margin-left:auto;font-size:.78rem;font-weight:700;letter-spacing:1px;color:var(--red);
  border:1px solid rgba(166,58,50,.55);background:rgba(255,252,242,.7);padding:.25rem .7rem;border-radius:2px;
  transition:all .2s}
.guide-open:hover .guide-go{background:var(--red);color:#fdf6e9;border-color:var(--red)}
body.portal .dish.guide-dish:hover{filter:drop-shadow(0 4px 9px rgba(166,58,50,.2))}

/* ===== 表单与按钮 ===== */
body.portal label{font-size:.8rem;color:var(--ink2);letter-spacing:1px}
body.portal input[type=text],body.portal input[type=password]{
  font-size:.9rem;padding:.6rem 1rem;border:1px solid rgba(66,56,42,.4);border-radius:2px;
  background:rgba(255,252,242,.7);color:var(--ink);font-family:inherit;outline:none;
  transition:border-color .2s,box-shadow .2s,background .2s}
body.portal input[type=text]:focus,body.portal input[type=password]:focus{
  border-color:var(--red);box-shadow:0 0 0 3px rgba(166,58,50,.1);background:#fffdf6}
body.portal input::placeholder{color:rgba(110,95,72,.55)}
body.portal .btn{font-size:.92rem;font-weight:700;padding:.6rem 1.6rem;border-radius:2px;
  letter-spacing:2px;cursor:pointer;background:var(--cream);color:var(--ink);
  border:1px solid rgba(66,56,42,.45);font-family:inherit;transition:all .2s;margin-top:1rem}
body.portal .btn:hover{transform:translateY(-1px);box-shadow:0 4px 10px rgba(66,56,42,.16);
  border-color:var(--ink)}
body.portal .btn:disabled{opacity:.5;cursor:not-allowed;transform:none;box-shadow:none}
body.portal .dl button[type=submit],body.portal .btn.solid{
  background:var(--red);color:#fdf6e9;border:1px solid rgba(120,42,36,.7);
  text-shadow:0 1px 0 rgba(0,0,0,.12)}
body.portal .dl button[type=submit]:hover{background:#8f2f28;border-color:#8f2f28}
body.portal .hint{font-size:.78rem;color:var(--ink2)}
body.portal .hint.err{color:var(--red)}

/* ===== 弹窗：加盖火漆的信笺 ===== */
body.portal #mask{background:rgba(56,46,34,.5);backdrop-filter:blur(2px)}
body.portal #modal{max-width:440px;padding:30px 30px 26px;position:relative}
body.portal #modal::before{content:'';position:absolute;inset:10px;
  border:1px solid rgba(166,58,50,.4);pointer-events:none;border-radius:2px}
body.portal #modal h2{letter-spacing:2px;color:var(--ink)}

/* ===== 空状态 ===== */
body.portal .empty{border:1px dashed rgba(66,56,42,.4);border-radius:2px;background:var(--cream);
  padding:1.6rem;color:var(--ink2)}

/* ===== 三端自适应：三个框阶梯层次 =====
   桌面端：标题邮票(380) → 公告信笺(560) → 今日菜单(680)，居中金字塔层次
   平板端：整体收窄一档，层次比例不变
   手机端：全部近满宽，仍保留 宽→更宽 的微妙层次 */

/* —— 平板（641px–1024px）—— */
@media (min-width:641px) and (max-width:1024px){
  body.portal .wrap{max-width:640px}
  body.portal .hero{width:min(340px,86%);margin-top:2rem;padding:1.9rem 1.4rem 1.7rem}
  body.portal .hero-fish{width:60px;height:60px}
  body.portal h1{font-size:1.45rem}
  body.portal .notice{width:min(520px,90%);margin-top:1.2rem;padding:1.05rem 1.25rem;font-size:.82rem}
  body.portal .menu-sec{margin:2.2rem 0 1.2rem}
  body.portal .dish{padding:1.05rem 1.2rem}
}

/* —— 手机（≤640px）—— */
@media (max-width:640px){
  body{padding:20px 12px 44px}
  body.portal .wrap{max-width:100%}
  body.portal .hero{width:min(280px,74%);margin:1.6rem auto .5rem;padding:1.3rem 1rem 1.15rem}
  body.portal .hero::before{inset:7px}
  body.portal .hero-fish{width:50px;height:50px}
  body.portal .hero-en{font-size:.56rem;letter-spacing:3px;margin-top:10px}
  body.portal h1{font-size:1.2rem;letter-spacing:2px;margin:6px 0 7px}
  body.portal .hero-sub{font-size:.58rem;letter-spacing:2px}
  body.portal .notice{width:min(330px,84%);margin-top:1.3rem;padding:.9rem 1rem;font-size:.76rem;line-height:1.68;
    border-width:3px;
    border-image:repeating-linear-gradient(45deg,
      var(--red) 0 8px, var(--cream) 8px 16px,
      var(--blue) 16px 24px, var(--cream) 24px 32px) 3}
  body.portal .notice-title{font-size:.8rem}
  body.portal .menu-sec{width:90%;margin:2.1rem auto 1.15rem;gap:.6rem}
  body.portal .menu-sec h2{font-size:1.08rem;letter-spacing:3px}
  body.portal .menu-sec .en{font-size:.6rem}
  body.portal .dish{width:90%;padding:.95rem 1rem 1.3rem;margin:0 auto 12px}
  body.portal .dish summary b{font-size:.98rem}
  body.portal .guide-open b{font-size:.98rem}
  body.portal .guide-go{width:100%;margin-left:0;margin-top:.6rem;text-align:center}
  body.portal .dish-meta{margin-top:.35rem}
  body.portal .dish form{margin-top:.8rem;padding-top:.8rem}
  body.portal label{font-size:.75rem}
  body.portal input[type=text],body.portal input[type=password]{font-size:.85rem;padding:.55rem .8rem}
  body.portal .dish form .btn{width:100%}
  body.portal .btn{font-size:.88rem;padding:.55rem 1.3rem}
  body.portal .hint{font-size:.72rem}
  body.portal #mask{padding:14px}
  body.portal #modal{width:96%;margin:7vh auto 0;padding:24px 20px 22px}
}

/* —— 小屏手机（≤380px）：再收一档，防止挤压 —— */
@media (max-width:380px){
  body.portal .hero{width:78%;padding:1.1rem .85rem 1rem}
  body.portal h1{font-size:1.05rem}
  body.portal .notice{width:88%;font-size:.72rem;padding:.8rem .85rem}
  body.portal .dish{width:92%;padding:.85rem .85rem 1.15rem}
}

/* ===== 进店口令门：与食堂同步营业时间 + 共用开业密码（淡蓝水彩，三端自适应） ===== */
#ogGate{position:fixed;inset:0;z-index:60;display:flex;align-items:center;justify-content:center;
  padding:1.2rem;background:rgba(238,245,251,.92);backdrop-filter:blur(6px)}
#ogGate[hidden]{display:none !important}
.og-card{width:min(360px,94%);text-align:center;padding:1.4rem 1.3rem 1.5rem;
  border-radius:18px;background:#fffdfa;border:1.6px solid #9cc4de;
  box-shadow:0 10px 30px rgba(85,120,160,.16)}
.og-fish{width:52px;height:52px;margin:0 auto .3rem;border-radius:50%;overflow:hidden;
  box-shadow:0 3px 12px rgba(90,140,180,.25)}
.og-fish img{width:100%;height:100%;object-fit:cover;display:block}
.og-en{font-family:'Great Vibes',cursive;font-size:1.5rem;color:#7ba1cc;line-height:1}
.og-title{font-family:'Ma Shan Zheng','Kaiti SC','KaiTi',cursive;font-size:1.55rem;color:#48607a;
  letter-spacing:2px;margin:.15rem 0 .35rem}
.og-sub{font-size:.82rem;color:#8496a7;line-height:1.6;margin-bottom:.9rem}
.og-hours{font-size:.8rem;color:#577fb0;background:#eaf2fa;border-radius:16px;
  padding:.35rem .8rem;margin-bottom:.9rem;line-height:1.6}
.og-hours.closed{color:#b05a5a;background:#fdf0ef}
.og-pass-wrap{position:relative;width:100%}
/* 中文键盘关键：type=text + text-security 打点，不用 type=password */
.og-input{width:100%;font-family:'Kaiti SC','KaiTi',serif;font-size:1.05rem;text-align:center;
  letter-spacing:2px;color:#4f6478;background:rgba(255,255,255,.7);border:none;
  border-bottom:1.5px dashed #9cc4de;padding:.55rem 2.5rem;outline:none;
  -webkit-text-security:disc}
.og-input.og-plain{-webkit-text-security:none}
.og-input:focus{border-bottom-color:#577fb0;background:#fff}
.og-eye{position:absolute;right:3px;top:50%;transform:translateY(-50%);width:34px;height:34px;
  border:none;background:transparent;color:#8496a7;cursor:pointer;border-radius:50%;
  display:flex;align-items:center;justify-content:center;padding:0}
.og-eye svg{width:20px;height:20px;fill:none;stroke:currentColor;stroke-width:1.7;
  stroke-linecap:round;stroke-linejoin:round}
.og-eye .eye-off{display:none}
.og-eye.is-shown .eye-on{display:none}
.og-eye.is-shown .eye-off{display:block}
.og-btn{width:100%;margin-top:.9rem;border:none;border-radius:999px;padding:.55rem 1rem;
  font-size:.95rem;font-family:'Kaiti SC','KaiTi',serif;letter-spacing:1px;cursor:pointer;
  background:#8fbcd9;color:#fff;transition:background .2s}
.og-btn:hover{background:#7aaccc}
.og-btn:disabled{opacity:.55;cursor:not-allowed}
.og-btn.closed{background:#d7a0a0}
.og-msg{font-size:.8rem;color:#b05a5a;margin-top:.5rem;min-height:1.2rem}
/* ===== 统一账号区（与食堂同一账号） ===== */
#ogUserZone[hidden]{display:none !important}
/* 底部一行小字：登录 · 注册 · 验证码登录 · 忘记密码（同高齐平，当前项蓝字+下划虚线） */
.og-switch{display:flex;align-items:center;justify-content:center;flex-wrap:nowrap;
  margin:.15rem 0 .05rem;line-height:1}
.og-switch[hidden]{display:none !important}
.og-switch .dot{display:inline-flex;align-items:center;justify-content:center;
  width:.8rem;height:1.5rem;opacity:.4;font-style:normal;font-size:.72rem;line-height:1;color:#8496a7}
.og-switch .og-tab{display:inline-flex;align-items:center;justify-content:center;
  flex:0 0 auto;max-width:none;height:1.5rem;box-sizing:border-box;
  border:0;border-bottom:1px dashed transparent;border-radius:0;background:transparent;
  padding:0 .16rem;color:#8496a7;font-family:'Kaiti SC','KaiTi',serif;font-size:.8rem;
  line-height:1;letter-spacing:.3px;cursor:pointer;transition:color .15s,border-color .15s}
.og-switch .og-tab:hover{color:#577fb0}
.og-switch .og-tab.on{background:transparent;color:#577fb0;border-bottom-color:#8fbcd9;font-weight:700}
#ogForgotWrap{display:inline-flex;align-items:center}
#ogForgotWrap[hidden]{display:none !important}
@media (max-width:380px){
  .og-switch .og-tab{font-size:.755rem;padding:0 .1rem;letter-spacing:0}
  .og-switch .dot{width:.6rem;font-size:.66rem}
}
.og-field{margin-bottom:.5rem}
.og-field .og-input{padding:.5rem 1rem}
#ogPin{-webkit-text-security:disc}
#ogPin.og-plain{-webkit-text-security:none}
.og-pin-row{position:relative}
.og-send{position:absolute;right:3px;top:50%;transform:translateY(-50%);height:calc(100% - 6px);
  padding:0 .55rem;border:1px dashed #9cc4de;border-radius:12px;background:transparent;
  color:#5c8a9c;font-family:'Kaiti SC','KaiTi',serif;font-size:.78rem;letter-spacing:1px;
  cursor:pointer;white-space:nowrap;transition:all .15s}
.og-send:disabled{opacity:.5;cursor:default}
.og-acct-msg{min-height:.95rem;margin:.15rem 0 .3rem;font-size:.76rem}
.og-acct-in{display:flex;align-items:center;justify-content:center;gap:.45rem;margin-bottom:.85rem;
  font-size:.92rem;color:#4f6478}
.og-acct-in[hidden]{display:none !important}
.og-acct-dot{color:#5c8a6e;font-weight:700}
.og-swap{border:none;background:transparent;color:#8496a7;font-size:.76rem;cursor:pointer;
  text-decoration:underline dashed;padding:0}
/* 状态机登录：新增类，纯追加，不改上面任何既有规则 */
.soda-auth-hint{font-size:.74rem;line-height:1.45;margin:.1rem 0 .1rem;color:#8496a7}
.soda-auth-hint.is-warn{color:#b05a5a}
.soda-auth-hint.is-ok{color:#5c8a6e}
.soda-auth-link{text-align:right;margin:0 0 .2rem}
.og-owner{position:absolute;top:.6rem;right:.65rem;width:32px;height:32px;border:1px dashed #9cc4de;
  border-radius:50%;background:transparent;color:#8496a7;cursor:pointer;display:flex;
  align-items:center;justify-content:center;opacity:.55;transition:all .15s;padding:0}
.og-owner:hover,.og-owner.on{opacity:1;color:#577fb0;border-color:#577fb0}
.og-owner svg{width:18px;height:18px;fill:none;stroke:currentColor;stroke-width:1.7;
  stroke-linecap:round;stroke-linejoin:round}
@media (max-width:640px){
  #ogGate{padding:.9rem}
  .og-card{padding:1.1rem 1rem 1.2rem;width:96%}
  .og-title{font-size:1.3rem}
  .og-fish{width:46px;height:46px}
}
"""
PORTAL_TPL = """
<!-- 进店门：统一账号（与食堂互通）+ 今日口令；👑 店长特殊通道只输管理口令 -->
<div id="ogGate" hidden>
  <div class="og-card" style="position:relative">
    <button class="og-owner" id="ogOwnerBtn" type="button" aria-label="店长通道" title="店长通道">
      <svg viewBox="0 0 24 24" aria-hidden="true"><path d="M3 18h18l-1.5-9-4.5 3.5L12 5 9 12.5 4.5 9 3 18Z"/><circle cx="12" cy="3.6" r="1.3"/><circle cx="3.4" cy="8.4" r="1.1"/><circle cx="20.6" cy="8.4" r="1.1"/></svg>
    </button>
    <div class="og-fish"><img src="/fish.jpg" alt="小鱼"></div>
    <div class="og-en">Pickup Window</div>
    <div class="og-title">𓂂𓈒🐟 出餐口 · 进店口令</div>
    <div class="og-sub" id="ogSub">食堂账号 + 今日口令 · 双钥进店领餐 ♡</div>
    <div class="og-hours" id="ogHours">正在确认营业状态…</div>
    <div id="ogUserZone">
      <div class="og-acct-in" id="ogAcctIn" hidden>
        <span class="og-acct-dot">✓</span><span id="ogAcctName"></span>
        <button class="og-swap" id="ogAcctSwap" type="button">换账号</button>
      </div>
      <div id="ogAcctForm">
        <div class="og-field">
          <input class="og-input" id="ogAcc" type="text" inputmode="numeric" pattern="[0-9]*"
                 maxlength="12" placeholder="账号 · QQ号" autocomplete="off" autocorrect="off"
                 autocapitalize="off" spellcheck="false" enterkeyhint="next"
                 style="-webkit-text-security:none">
        </div>
        <div class="og-field og-pin-row" id="ogOtpRow" hidden>
          <input class="og-input" id="ogOtp" type="text" inputmode="numeric" pattern="[0-9]*"
                 maxlength="6" placeholder="邮箱验证码 · 6 位" autocomplete="off" autocorrect="off"
                 autocapitalize="off" spellcheck="false" enterkeyhint="go"
                 style="padding-right:96px">
          <button class="og-send" id="ogOtpSend" type="button">获取验证码</button>
        </div>
        <div class="og-field og-pin-row" id="ogPinRow">
          <input class="og-input" id="ogPin" type="text" inputmode="numeric" pattern="[0-9]*"
                 maxlength="6" placeholder="密码 · 4~6 位数字" autocomplete="off" autocorrect="off"
                 autocapitalize="off" spellcheck="false" enterkeyhint="go">
          <button class="og-eye" id="ogPinEye" type="button" aria-label="显示密码" title="显示密码">
            <svg class="eye-on" viewBox="0 0 24 24" aria-hidden="true"><path d="M2 12s3.6-6 10-6 10 6 10 6-3.6 6-10 6-10-6-10-6Z"/><circle cx="12" cy="12" r="3"/></svg>
            <svg class="eye-off" viewBox="0 0 24 24" aria-hidden="true"><path d="M2 12s3.6-6 10-6c2.4 0 4.4.9 6 2.2M22 12s-3.6 6-10 6c-2.4 0-4.4-.9-6-2.2"/><path d="M9.9 9.9a3 3 0 0 0 4.2 4.2"/><path d="M3 3l18 18"/></svg>
          </button>
        </div>
        <div class="og-field" id="ogNickRow" hidden>
          <input class="og-input" id="ogNick" type="text" lang="zh-CN" maxlength="12"
                 placeholder="昵称（选填）" autocomplete="off" autocorrect="off" spellcheck="false"
                 enterkeyhint="done" style="-webkit-text-security:none">
        </div>
        <div class="og-field og-pin-row" id="ogNewPinRow" hidden>
          <input class="og-input" id="ogNewPin" type="text" inputmode="numeric" pattern="[0-9]*"
                 maxlength="6" placeholder="新密码 · 4~6 位数字" autocomplete="off" autocorrect="off"
                 autocapitalize="off" spellcheck="false" enterkeyhint="go">
        </div>
        <div class="soda-auth-hint" id="ogAcctHint" hidden></div>
        <div class="og-msg og-acct-msg" id="ogAcctMsg"></div>
        <div class="og-switch" id="ogTabs">
          <button class="og-tab on" id="ogTabLogin" type="button">登录</button>
          <i class="dot">·</i>
          <button class="og-tab" id="ogTabReg" type="button">注册</button>
          <i class="dot">·</i>
          <button class="og-tab" id="ogTabOtp" type="button">验证码登录</button>
          <span id="ogForgotWrap"><i class="dot">·</i><button class="og-tab" id="ogForgot" type="button">忘记密码</button></span>
        </div>
      </div>
    </div>
    <div class="og-pass-wrap" id="ogPassWrap">
      <input class="og-input" id="ogInput" type="text" inputmode="text" lang="zh-CN"
             maxlength="40" placeholder="今日口令" autocomplete="off" autocorrect="off"
             autocapitalize="off" spellcheck="false" enterkeyhint="go">
      <button class="og-eye" id="ogEye" type="button" aria-label="显示口令" title="显示口令">
        <svg class="eye-on" viewBox="0 0 24 24" aria-hidden="true"><path d="M2 12s3.6-6 10-6 10 6 10 6-3.6 6-10 6-10-6-10-6Z"/><circle cx="12" cy="12" r="3"/></svg>
        <svg class="eye-off" viewBox="0 0 24 24" aria-hidden="true"><path d="M2 12s3.6-6 10-6c2.4 0 4.4.9 6 2.2M22 12s-3.6 6-10 6c-2.4 0-4.4-.9-6-2.2"/><path d="M9.9 9.9a3 3 0 0 0 4.2 4.2"/><path d="M3 3l18 18"/></svg>
      </button>
    </div>
    <button class="og-btn" id="ogBtn" type="button" disabled>开门领餐 →</button>
    <div class="og-msg" id="ogMsg"></div>
  </div>
</div>
<div class="hero">
  <div class="hero-fish" id="fish" title="作者入口"><img src="/fish.jpg" alt="作者入口"></div>
  <div class="hero-en">Sodayu Books</div>
  <h1>__TITLE__</h1>
</div>
<div class="notice">
  <div class="notice-title">📌 取餐小提示</div>
  <div class="notice-body">
    ① 每份文件都是<b>你的专属副本</b>，编号独一无二，领了就是你的。<br>
    ② <b>严禁转给别人，严禁修改内容，严禁去水印</b>——文件里有隐形记号，一旦外传，一查就知道最早是谁传出去的。<br>
    ③ 违规规则：<b>换设备领取、把链接散给别人</b>这类行为，<b>第1次弹窗警告</b>；<b>第2次直接拉黑</b>，以后永远领不了，没有例外。<br>
    ④ 领取先看食堂：<b>必须先在食堂下单、店长发放</b>，拿到餐牌号（Aa001 这种）；到出餐口用<b>同一个食堂账号登录</b>，填餐牌号 + <b>这本书的领取密码</b>才能领（每本书密码不同，店长单独发）。没下单的号领不到。
  </div>
</div>
<div class="menu-sec"><h2>今日菜单</h2><span class="en">Today's Specials</span></div>
__MENU__
<div id="mask" style="display:none;position:fixed;inset:0;z-index:9;padding:20px">
  <div id="modal" style="max-width:430px;margin:9vh auto 0;padding:26px 24px 24px"></div>
</div>
<script>
/* ===== 进店门：统一账号（与食堂互通）+ 今日口令双钥；👑 店长通道只输管理口令 ===== */
(function(){
  var gate=document.getElementById('ogGate'), inp=document.getElementById('ogInput'),
      btn=document.getElementById('ogBtn'), msg=document.getElementById('ogMsg'),
      hours=document.getElementById('ogHours'), sub=document.getElementById('ogSub'),
      wrap=document.getElementById('ogPassWrap'), eye=document.getElementById('ogEye');
  if(!gate||!inp)return;
  var KEY='sodaGateOK';
  var ACCT_KEY='soda_acct';
  var passOK=false;   /* 本次是否已通过门（服务端打烊/下载仍会权威拦截） */
  var ogMode='login', ownerMode=false, busy=false, acct=null;
  var ogAuthPurpose='login';   /* otp 模式下：login(验证码登录/建号) | reset(忘记密码重置) */
  var ogLastState='';          /* 服务端状态：new / active / otp_only / banned */
  try{acct=JSON.parse(localStorage.getItem(ACCT_KEY)||'null')}catch(e){acct=null}
  function saveAcct(a){try{if(a)localStorage.setItem(ACCT_KEY,JSON.stringify(a));else localStorage.removeItem(ACCT_KEY)}catch(e){}acct=a}
  /* 双向 SSO Cookie：网关会剥掉服务端 Set-Cookie，改由前端写父域 Cookie（食堂↔出餐口同在 *.app.workbuddy.host 下互通） */
  function sodaCkDomain(){try{var h=location.hostname.toLowerCase();return h.indexOf('.app.workbuddy.host')>=0?'; Domain=app.workbuddy.host':''}catch(e){return ''}}
  function sodaSetAcctCk(tok){try{document.cookie='soda_acct='+encodeURIComponent(tok)+'; Path=/; Max-Age=604800; Secure; SameSite=Lax'+sodaCkDomain()}catch(e){}}
  function sodaClearAcctCk(){try{document.cookie='soda_acct=; Path=/; Max-Age=0; Secure; SameSite=Lax'+sodaCkDomain()}catch(e){}}
  function postJSON(url,body,cb){
    fetch(url,{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify(body||{})})
      .then(function(r){return r.json()}).then(function(d){cb(d&&d.ok,d)}).catch(function(){cb(false,null)});
  }

  /* 中文键盘关键：type=text + text-security 打点，不用 type=password；老浏览器回退 */
  var secOK=false;
  try{secOK=window.CSS&&CSS.supports&&CSS.supports('-webkit-text-security','disc')}catch(e){}
  if(!secOK)inp.type='password';
  function paint(show){
    inp.classList.toggle('og-plain',show);
    if(!secOK)inp.type=show?'text':'password';
    eye.classList.toggle('is-shown',show);
    eye.setAttribute('aria-label',show?'隐藏口令':'显示口令');
    eye.setAttribute('title',show?'隐藏口令':'显示口令');
  }
  eye.addEventListener('click',function(){
    var show=secOK?!inp.classList.contains('og-plain'):inp.type==='password';
    paint(show); try{inp.focus()}catch(e){}
  });
  /* 密码小眼睛（与口令同一套遮蔽方案） */
  var pin=document.getElementById('ogPin'), peye=document.getElementById('ogPinEye');
  if(peye&&pin){
    if(!secOK)pin.type='password';
    peye.addEventListener('click',function(){
      var show=secOK?!pin.classList.contains('og-plain'):pin.type==='password';
      pin.classList.toggle('og-plain',show);
      if(!secOK)pin.type=show?'text':'password';
      peye.classList.toggle('is-shown',show);
    });
    pin.addEventListener('keydown',function(e){
      if(e.isComposing||e.keyCode===229)return;
      if(e.key==='Enter'){e.preventDefault();try{inp.focus()}catch(err){}}
    });
  }
  /* 登录/注册/验证码登录 tab */
  var tabL=document.getElementById('ogTabLogin'), tabR=document.getElementById('ogTabReg'), tabO=document.getElementById('ogTabOtp');
  var otpRow=document.getElementById('ogOtpRow'), pinRow=document.getElementById('ogPinRow');
  var newPinRow=document.getElementById('ogNewPinRow'), newPinInput=document.getElementById('ogNewPin');
  var hintEl=document.getElementById('ogAcctHint'), forgotWrap=document.getElementById('ogForgotWrap');
  var otpInput=document.getElementById('ogOtp'), otpBtn=document.getElementById('ogOtpSend'), otpCool=0, otpTimer=null;
  var statusQq='', statusTimer=null;
  function paintTabs(){
    var isReset=(ogMode==='otp'&&ogAuthPurpose==='reset');
    tabL.classList.toggle('on',ogMode==='login');
    tabR.classList.toggle('on',ogMode==='reg');
    tabO.classList.toggle('on',ogMode==='otp');
    document.getElementById('ogNickRow').hidden=ogMode!=='reg';
    otpRow.hidden=ogMode!=='otp';
    pinRow.hidden=(ogMode==='otp');
    if(newPinRow)newPinRow.hidden=!isReset;
    if(forgotWrap)forgotWrap.hidden=ogMode!=='login';
    tabL.textContent='登录';
    tabR.textContent='注册';
    tabO.textContent=isReset?'重置密码':'验证码登录';
    document.getElementById('ogAcctMsg').textContent='';
  }
  function showHint(t,cls){
    if(!hintEl)return;
    hintEl.className='soda-auth-hint'+(cls?' '+cls:'');
    hintEl.textContent=t||'';
    hintEl.hidden=!t;
  }
  /* 输入 QQ 即问服务端状态：新号/老号/免密号/封禁，前端据此自动提示与路由 */
  function queryStatus(){
    var acc=(document.getElementById('ogAcc').value||'').replace(/\\s/g,'');
    if(!/^\\d{5,12}$/.test(acc)){showHint('');statusQq='';return}
    if(acc===statusQq)return;
    statusQq=acc;
    postJSON('/api/auth/status',{qq:acc},function(ok,d){
      if(!ok||!d||d.qq!==statusQq)return;
      ogLastState=d.state||'';
      if(d.state==='banned')showHint('这个号已被暂停使用，请联系店主','is-warn');
      else if(d.state==='new')showHint('新号 · 用验证码登录会自动建号，不用单独注册','is-ok');
      else if(d.state==='otp_only')showHint('这个号还没设密码 · 直接用验证码登录即可','is-ok');
      else showHint('欢迎回来'+(d.nickname?' · '+d.nickname:'')+' · 输密码或改用验证码','is-ok');
      if(d.cooldown>0&&otpCool<=0)startOtpCool(d.cooldown);
    });
  }
  document.getElementById('ogAcc').addEventListener('input',function(){
    if(statusTimer)clearTimeout(statusTimer);
    statusTimer=setTimeout(queryStatus,450);
  });
  document.getElementById('ogAcc').addEventListener('blur',queryStatus);
  tabL.addEventListener('click',function(){ogMode='login';ogAuthPurpose='login';resetOtpCool();showHint('');paintTabs();syncAcctBtn()});
  tabR.addEventListener('click',function(){ogMode='reg';ogAuthPurpose='login';resetOtpCool();showHint('');paintTabs();syncAcctBtn()});
  tabO.addEventListener('click',function(){ogMode='otp';ogAuthPurpose='login';paintTabs();syncAcctBtn();showHint('想改密码？点下面「忘记密码」走重置')});
  document.getElementById('ogForgot').addEventListener('click',function(){
    ogMode='otp';ogAuthPurpose='reset';paintTabs();syncAcctBtn();
    showHint('输入 QQ 号 → 获取验证码 → 填新密码，即可重置','is-ok');
    queryStatus();
  });
  function resetOtpCool(){if(otpTimer){clearInterval(otpTimer);otpTimer=null}otpCool=0;otpBtn.textContent='获取验证码';otpBtn.disabled=false}
  function startOtpCool(sec){
    otpCool=Math.max(0,Math.ceil(Number(sec)||0));
    if(otpTimer)clearInterval(otpTimer);
    function tick(){if(otpCool<=0){resetOtpCool();return}otpBtn.textContent='重发('+otpCool+'s)';otpBtn.disabled=true;otpCool--}
    tick(); otpTimer=setInterval(tick,1000);
  }
  otpBtn.addEventListener('click',function(){
    var acc=(document.getElementById('ogAcc').value||'').replace(/\\s/g,'');
    if(!/^\\d{5,12}$/.test(acc)){document.getElementById('ogAcctMsg').textContent='先填 5~12 位 QQ 号';return}
    if(otpCool>0)return;
    otpBtn.disabled=true; otpBtn.textContent='发送中…';
    document.getElementById('ogAcctMsg').textContent='';
    postJSON('/api/auth/otp/send',{qq:acc,purpose:ogAuthPurpose},function(ok,d){
      if(ok&&d){
        document.getElementById('ogAcctMsg').textContent=d.msg||'验证码已发到 '+acc+'@qq.com';
        try{(ogAuthPurpose==='reset'&&newPinInput?newPinInput:otpInput).focus()}catch(e){}
        startOtpCool(d.cooldown||60);
      }else{
        otpBtn.disabled=false; otpBtn.textContent='获取验证码';
        if(d&&d.retry_after)startOtpCool(d.retry_after);
        document.getElementById('ogAcctMsg').textContent=(d&&d.error)||'发送失败，请重试';
      }
    });
  });
  /* 店长特殊通道：点切店长模式（只输管理口令），再点切回 */
  var ownerBtn=document.getElementById('ogOwnerBtn'), uz=document.getElementById('ogUserZone');
  function paintOwner(){
    uz.hidden=ownerMode;
    sub.textContent=ownerMode?'👑 店长通道 · 请输入店主管理口令 ♡':'食堂账号 + 今日口令 · 双钥进店领餐 ♡';
    inp.placeholder=ownerMode?'店主管理口令':'今日口令';
    btn.textContent=btn.hidden?'开门领餐 →':(ownerMode?'店长直入 →':'开门领餐 →');
    ownerBtn.classList.toggle('on',ownerMode);
  }
  ownerBtn.addEventListener('click',function(){ownerMode=!ownerMode;inp.value='';msg.textContent='';paintOwner();try{inp.focus()}catch(e){}});
  /* 换账号 */
  document.getElementById('ogAcctSwap').addEventListener('click',function(){
    var tok=acct&&acct.token; saveAcct(null); sodaClearAcctCk(); paintAcct();
    if(tok)postJSON('/api/auth/logout',{token:tok},function(){});
  });
  function paintAcct(){
    var inEl=document.getElementById('ogAcctIn'), form=document.getElementById('ogAcctForm');
    if(acct&&acct.token){
      document.getElementById('ogAcctName').textContent='已登录：'+(acct.nickname||acct.qq||'');
      inEl.hidden=false; form.hidden=true;
    }else{ inEl.hidden=true; form.hidden=false; }
  }
  paintAcct();
  /* 双向 SSO：本机有令牌就静默自检；没登录但父域 Cookie 有令牌（在食堂/出餐口另一端登录过）自动恢复 */
  function sodaReadCk(k){
    var m=document.cookie.match(new RegExp('(?:^|;\\s*)'+k+'=([^;]*)'));
    return m?decodeURIComponent(m[1]):'';
  }
  function sodaTryCk(){
    var ckTok=sodaReadCk('soda_acct');
    if(!ckTok)return;
    postJSON('/api/auth/check',{token:ckTok},function(ok,d){
      if(ok&&d&&d.ok){saveAcct({token:ckTok,qq:d.qq||'',nickname:d.nickname||d.qq||''});paintAcct()}
      else{sodaClearAcctCk()}
    });
  }
  if(acct&&acct.token){
    postJSON('/api/auth/check',{token:acct.token},function(ok,d){
      if(ok&&d&&d.ok){acct.nickname=d.nickname||acct.nickname;paintAcct()}
      else{saveAcct(null);sodaTryCk()}
    });
  }else{sodaTryCk()}

  function syncAcctBtn(){
    if(ownerMode){btn.disabled=!inp.value.trim();return}
    if(ogMode==='otp'){btn.disabled=!(otpInput.value.trim()&&(document.getElementById('ogAcc').value||'').trim());return}
    btn.disabled=!inp.value.trim();
  }
  inp.addEventListener('input',syncAcctBtn);
  otpInput.addEventListener('input',syncAcctBtn);
  document.getElementById('ogAcc').addEventListener('input',syncAcctBtn);
  inp.addEventListener('keydown',function(e){
    if(e.isComposing||e.keyCode===229)return;   /* 中文输入法组字时不抢回车 */
    if(e.key==='Enter'&&!btn.disabled)submit();
  });

  function showGate(show){gate.hidden=!show}
  function entered(){
    showGate(false);
    passOK=true;
  }
  function applyState(st){
    if(st&&st.open===false&&st.enabled){
      /* 食堂打烊：出餐口同步关闭，隐藏菜单，只显示打烊提示 */
      var tip='🌙 食堂已打烊，出餐口也休息啦 ♡';
      if(st.next_open)tip+='<br>下次开门：'+st.next_open+'（北京时间）';
      hours.innerHTML=tip; hours.classList.add('closed');
      wrap.hidden=true; btn.hidden=true; uz.hidden=true; ownerBtn.hidden=true; msg.textContent='';
      showGate(true);
      return;
    }
    hours.classList.remove('closed');
    var h='<b>营业中</b> · 与小食堂同步';
    if(st&&st.next_close)h+=' · '+st.next_close+' 打烊';
    hours.innerHTML=h;
    wrap.hidden=false; btn.hidden=false; ownerBtn.hidden=false;
    paintOwner();
    /* 已验证过（本会话）直接进入，否则弹门 */
    var remembered=false;
    try{remembered=sessionStorage.getItem(KEY)==='1'}catch(e){}
    if(remembered){entered();return}
    showGate(true);
    try{inp.focus()}catch(e){}
  }
  function load(){
    fetch('/api/gate?refresh=1').then(function(r){return r.json()}).then(function(d){
      if(d&&d.ok)applyState(d); else applyState({open:true,enabled:false});
    }).catch(function(){applyState({open:true,enabled:false})});
  }
  function submit(){
    if(busy)return;
    var v=inp.value.trim(); if(!v)return;
    busy=true; btn.disabled=true; msg.textContent='正在核对…';
    /* 店长特殊通道：只核店主管理口令 */
    if(ownerMode){
      postJSON('/api/owner/verify',{pass:v},function(ok,d){
        busy=false; btn.disabled=false;
        if(ok&&d&&d.ok&&d.owner){try{sessionStorage.setItem(KEY,'1')}catch(e){}msg.textContent='';entered()}
        else msg.textContent=(d&&d.error)||'核对服务暂时连不上，请稍后再试';
      });
      return;
    }
    /* 用户双钥：第 1 把=账号（本机令牌有效则复用），第 2 把=今日口令 */
    function afterAcct(){
      fetch('/api/gate/verify',{method:'POST',headers:{'Content-Type':'application/json'},
        body:JSON.stringify({open_pass:v})}).then(function(r){return r.json()}).then(function(d){
        busy=false; btn.disabled=false;
        if(d&&d.ok){
          try{sessionStorage.setItem(KEY,'1')}catch(e){}
          msg.textContent=''; entered();
        }else{
          msg.textContent=(d&&(d.error||d.closed))||'口令不对，再想想～';
        }
      }).catch(function(){busy=false;btn.disabled=false;msg.textContent='网络开了小差，请重试'});
    }
    if(acct&&acct.token){afterAcct();return}
    var acc=(document.getElementById('ogAcc').value||'').replace(/\\s/g,'');
    if(!/^\\d{5,12}$/.test(acc)){busy=false;btn.disabled=false;
      document.getElementById('ogAcctMsg').textContent='账号请填 5~12 位 QQ 号';return}
    /* 免密号误走密码登录：自动切到验证码，少一次失败 */
    if(ogMode==='login'&&ogLastState==='otp_only'){
      busy=false;btn.disabled=false;
      var tO=document.getElementById('ogTabOtp'); if(tO)tO.click();
      document.getElementById('ogAcctMsg').textContent='这个号没设密码，已切到验证码登录';
      try{otpInput.focus()}catch(e){}
      return;
    }
    /* 验证码登录 / 忘记密码重置：QQ号 + 邮箱验证码 → 自动判断新老用户、自动建号或重置 */
    if(ogMode==='otp'){
      var code=(otpInput.value||'').replace(/\\s/g,'');
      if(!/^\\d{6}$/.test(code)){busy=false;btn.disabled=false;
        document.getElementById('ogAcctMsg').textContent='请填 6 位邮箱验证码';return}
      document.getElementById('ogAcctMsg').textContent='';
      if(ogAuthPurpose==='reset'){
        var np=(newPinInput&&newPinInput.value||'').replace(/\\s/g,'');
        if(!/^\\d{4,6}$/.test(np)){busy=false;btn.disabled=false;
          document.getElementById('ogAcctMsg').textContent='新密码请填 4~6 位纯数字';
          try{newPinInput.focus()}catch(e){}
          return}
        postJSON('/api/auth/pin/reset',{qq:acc,code:code,pin:np},function(ok,d){
          if(ok&&d&&d.token){
            saveAcct({token:d.token,qq:d.qq||acc,nickname:d.nickname||acc});
            sodaSetAcctCk(d.token);
            resetOtpCool(); otpInput.value=''; if(newPinInput)newPinInput.value='';
            ogAuthPurpose='login'; paintAcct(); afterAcct();
          }else{
            busy=false; btn.disabled=false;
            document.getElementById('ogAcctMsg').textContent=(d&&d.error)||'重置失败，请重试';
          }
        });
        return;
      }
      postJSON('/api/auth/otp/login',{qq:acc,code:code},function(ok,d){
        if(ok&&d&&d.token){
          saveAcct({token:d.token,qq:d.qq||acc,nickname:d.nickname||acc});
          sodaSetAcctCk(d.token);
          resetOtpCool(); otpInput.value=''; paintAcct(); afterAcct();
        }else{
          busy=false; btn.disabled=false;
          document.getElementById('ogAcctMsg').textContent=(d&&d.error)||'登录失败，请重试';
          if(d&&d.reset_pin_required){ogMode='otp';ogAuthPurpose='reset';paintTabs()}
        }
      });
      return;
    }
    var pw=(pin.value||'').replace(/\\s/g,'');
    if(!/^\\d{4,6}$/.test(pw)){busy=false;btn.disabled=false;
      document.getElementById('ogAcctMsg').textContent='密码请填 4~6 位纯数字';return}
    document.getElementById('ogAcctMsg').textContent='';
    var reg=ogMode==='reg';
    postJSON(reg?'/api/auth/register':'/api/auth/login',
      reg?{qq:acc,pin:pw,nickname:(document.getElementById('ogNick').value||'').trim()}:{qq:acc,pin:pw},
      function(ok,d){
        if(ok&&d&&d.ok&&d.token){
          saveAcct({token:d.token,qq:d.qq||acc,nickname:d.nickname||acc});
          sodaSetAcctCk(d.token);
          paintAcct(); afterAcct();
        }else{
          busy=false; btn.disabled=false;
          document.getElementById('ogAcctMsg').textContent=(d&&d.error)||'账号核对服务暂时连不上，请稍后再试';
        }
      });
  }
  btn.addEventListener('click',submit);
  load();
  /* 每 20 秒复查营业状态，到点打烊自动弹门并拦下菜单 */
  setInterval(function(){
    fetch('/api/gate').then(function(r){return r.json()}).then(function(d){
      if(d&&d.ok&&d.open===false&&d.enabled)applyState(d);
    }).catch(function(){});
  },20000);
})();

var mask=document.getElementById('mask'),modal=document.getElementById('modal');
function showM(h){modal.innerHTML=h;mask.style.display='block'}
function closeM(){mask.style.display='none'}

document.getElementById('fish').onclick=function(){
var p=prompt('输入口令进入工具台：');
if(p){var s=new URLSearchParams(location.search);
var sc=s.get('sharecode')?'&sharecode='+encodeURIComponent(s.get('sharecode')):'';
location.href='/tool?key='+encodeURIComponent(p)+sc;}
};

function sendDL(f, withAck){
  var b=f.querySelector('button'),m=f.querySelector('.hint');
  var pw=f.querySelector('[name=password]').value;
  if(!pw){m.textContent='请输入这本书的领取密码';m.className='hint err';return false}
  var cb=f.querySelector('[name=code]');
  if(cb&&!cb.value.trim()){m.textContent='请填食堂餐牌号（Aa001 这种，在食堂「我的餐桌」看）';m.className='hint err';cb.focus();return false}
  b.disabled=true;b.textContent='正在准备…';
  showM('<h2 style="margin-bottom:10px">🍳 正在为你打标专属副本…</h2>'
       +'<div class="hint" id="pinfo">已接收 0%</div>'
       +'<div style="height:8px;background:#e5e7eb;border-radius:99px;margin-top:10px">'
       +'<div id="bar" style="height:8px;width:0;background:var(--accent);border-radius:99px;transition:width .2s"></div></div>'
       +'<div class="hint" style="margin-top:10px">文件较大时需要几十秒，请勿关闭页面</div>');
  var fd=new FormData(f);
  fd.append('ref', document.referrer||'');
  if(withAck)fd.append('ack','1');
  try{var a=JSON.parse(localStorage.getItem(ACCT_KEY)||'null');
    if(a&&a.token){fd.append('acct_token',a.token||'');fd.append('acct_qq',a.qq||'');fd.append('acct_nick',a.nickname||'')}
  }catch(e){}
  var xhr=new XMLHttpRequest();
  xhr.open('POST', f.getAttribute('action') + location.search);
  xhr.responseType='blob';
  xhr.onprogress=function(e){if(e.lengthComputable){
    var p=Math.round(e.loaded*100/e.total);
    var bar=document.getElementById('bar'),pi=document.getElementById('pinfo');
    if(bar)bar.style.width=p+'%';
    if(pi)pi.textContent='已接收 '+p+'%';}};
  xhr.onload=function(){
    b.disabled=false;b.textContent='⬇ 领取专属副本';
    var ct=(xhr.getResponseHeader('Content-Type')||'');
    if(ct.indexOf('json')>-1){
      xhr.response.text().then(function(t){
        var j=JSON.parse(t);
        if(j.verdict==='black'){
          showM('<h2 class="err" style="margin-bottom:12px">🚫 '+j.title+'</h2>'
          +'<div style="font-size:14px;line-height:1.9">'+j.message+'</div>'
          +'<button class="btn" style="margin-top:14px" onclick="closeM()">关闭</button>');
        } else if(j.verdict==='yellow'){
          showM('<h2 style="margin-bottom:12px;color:#b8860b">⚠️ 黄牌警告</h2>'
          +'<div style="font-size:14px;line-height:1.9">'+j.message+'</div>'
          +'<div style="font-size:13px;color:var(--sub);margin-top:8px">继续领取表示你已知悉上述警告。</div>'
          +'<button class="btn" id="ackbtn" style="margin-top:14px">我已知悉，继续领取</button> '
          +'<button class="btn ghost" style="margin-top:14px" onclick="closeM()">取消</button>');
          document.getElementById('ackbtn').onclick=function(){closeM();sendDL(f,true)};
        }
      });
      return;
    }
    if(xhr.status===200 && ct.indexOf('text/html')===-1){
      var cd=xhr.getResponseHeader('Content-Disposition')||'';
      var mm=cd.match(/filename\\*=UTF-8''([^;\\s]+)/);
      var name=mm?decodeURIComponent(mm[1]):'book.epub';
      var url=URL.createObjectURL(xhr.response);
      var a=document.createElement('a');a.href=url;a.download=name;
      document.body.appendChild(a);a.click();a.remove();
      setTimeout(function(){URL.revokeObjectURL(url)},60000);
      showM('<h2 class="ok" style="margin-bottom:12px">✅ 专属副本已领取成功</h2>'
       +'<div style="font-size:14px;line-height:1.9">'
       +'<p>🔖 本副本已打上<b>隐形溯源标记</b>，唯一编号绑定本次领取</p>'
       +'<p>🚫 <b>禁止二次传播、禁止二次修改、禁止去除水印</b></p>'
       +'<p>📡 本副本一旦外传，可精确追查到领取人与时间</p>'
       +'<p style="color:var(--sub);font-size:13px">请使用 Kindle / Reeden 正常阅读，水印完全不可见。</p></div>'
       +'<div style="margin-top:12px;padding:10px 12px;border:1px solid rgba(166,58,50,.35);border-radius:4px;background:rgba(255,252,242,.78);font-size:12px;line-height:1.75;color:var(--ink2)">'
       +'<b style="color:var(--red)">温馨提示：</b>您下载的电子书已嵌入【个人专属隐形水印】，仅限个人阅读，请不要二次传播或倒卖。<br>'
       +'已交给浏览器下载，进度请在下载栏查看；iPhone 下载完在「文件」App 里。'
       +'</div>'
       +'<div style="text-align:center;font-size:11px;color:var(--sub);margin-top:10px">领取码请勿转发，链接仅限本人使用</div>'
       +'<button class="btn" style="margin-top:14px" onclick="closeM()">我知道了，开始阅读</button>');
    } else {
      xhr.response.text().then(function(t){
        var doc=new DOMParser().parseFromString(t,'text/html');
        var h=doc.querySelector('h2'),p=doc.querySelector('.card p');
        showM('<h2 class="err">❌ 领取失败</h2>'
        +'<div style="font-size:14px;line-height:1.8">'+(h?h.textContent:'')+'<br>'+(p?p.textContent:'')+'</div>'
        +'<button class="btn" style="margin-top:14px" onclick="closeM()">返回重试</button>');
      });
    }};
  xhr.onerror=function(){b.disabled=false;
    showM('<h2 class="err">❌ 网络错误</h2><div style="font-size:14px">请检查网络后重试。</div>'
    +'<button class="btn" style="margin-top:14px" onclick="closeM()">关闭</button>')};
  xhr.send(fd);
}

document.querySelectorAll('form.dl').forEach(function(f){
f.onsubmit=function(){sendDL(f,false);return false};
});
</script>
"""


def _guide_dish_html(share=''):
    """常设菜单第一道：领餐教程。免领取密码，点开即读。"""
    href = '/guide'
    if share:
        href += '?sharecode=' + urllib.parse.quote(str(share), safe='')
    return ("""<div class="dish guide-dish">
  <span class="dish-tag">教程</span>
  <a class="guide-open" href="%s" target="_blank" rel="noopener noreferrer">
    <b>《食客指南》</b>
    <span class="dish-meta">领餐教程 · 图文 · 点开即看</span>
    <span class="guide-go">📖 打开领餐教程 →</span>
  </a>
</div>""" % html.escape(href, quote=True))


def _dish_html(item, idx):
    uid_v = 'default' if item.get('uid') == 0 else str(item['uid'])
    meta = ' · '.join(x for x in (item.get('author', ''), item.get('size_text', ''),
                                  item.get('time', '')) if x)
    tag = 'NO.%04d' % item.get('uid', 0) if item.get('uid') else 'HOUSE'
    return ("""<div class="dish">
  <span class="dish-tag">%s</span>
  <details>
    <summary><b>《%s》</b><span class="dish-meta">%s</span></summary>
    <form method="post" action="/download" class="dl">
      <input type="hidden" name="item" value="%s">
      <div class="row">
        <div><label>食堂餐牌号（必填，如 Aa001）</label>
          <input type="text" name="code" maxlength="40" placeholder="在食堂「我的餐桌」里看" required></div>
        <div><label>本书领取密码（必填，问店长要）</label>
          <input type="password" name="password" maxlength="40" placeholder="每本书不一样，别填错"></div>
      </div>
      <button class="btn" type="submit">⬇ 领取专属副本</button>
      <div class="hint"></div>
    </form>
  </details>
</div>""" % (tag, html.escape(item['title']), html.escape(meta), uid_v))


def render_portal(cfg, share=''):
    author = cfg.get('author', 'SodaFish & 花卷')
    menu = load_menu()
    dishes = []

    sp = os.path.join(BASE, cfg.get('source', 'source.epub'))
    if os.path.exists(sp):
        dishes.append({'uid': 0, 'title': cfg.get('source_name', '不想了 1.0 （Reeden版）'),
                       'author': author,
                       'size_text': human_size(os.path.getsize(sp)),
                       'time': '常设'})
    for it in menu.get('items', []):
        if not it.get('on', True):
            continue
        dishes.append({'uid': it['uid'], 'title': it.get('title', ''),
                       'author': it.get('author', ''),
                       'size_text': human_size(it.get('size', 0)),
                       'time': (it.get('time') or '')[5:16]})

    menu_html = _guide_dish_html(share)
    if dishes:
        menu_html += ''.join(_dish_html(d, i) for i, d in enumerate(dishes))
        menu_html += ('<div class="hint" style="text-align:center;margin-top:.4rem">'
                      '领取后自动开始下载；每人领到的编号都不一样，二次传播会被追到。</div>')
    else:
        menu_html += '<div class="empty">老板还没上菜，稍后再来看看～</div>'

    return page(cfg.get('portal_title', 'Soda出餐口'),
                (PORTAL_TPL.replace('__TITLE__', html.escape(cfg.get('portal_title', 'Soda出餐口')))
                 .replace('__AUTHOR__', html.escape(author))
                 .replace('__MENU__', menu_html)),
                cls='portal', extra_css=PORTAL_CSS, extra_head='')


def render_pw_error():
    return page('密码不对',
                '<div class="card"><h2 class="err">❌ 领取密码不对</h2>'
                '<p style="font-size:14px">每本书的领取密码都不一样，请照店长发你的那一串原样输入（大小写要一致）。<br>记不清就回去问店长要这本书的密码，别试全店通用密码。</p>'
                '<p style="margin-top:12px"><a href="/">← 返回出餐口</a></p></div>')


def render_dl_error(msg):
    return page('出错了', '<div class="card"><h2 class="err">❌ 出错了</h2>'
                '<p style="font-size:14px">%s</p><p style="margin-top:12px"><a href="/">← 返回出餐口</a></p></div>'
                % html.escape(msg))


# —— 今日菜单编辑板（需口令） ——
MENU_TPL = """
<div class="card">
  <h2>🍳 上传新菜（直接上架）</h2>
  <div class="drop" id="drop">
    <div>拖拽文件到这里，或 <b>点击选择</b></div>
    <div class="hint">支持 .epub / .txt / .md，最大 __MAXMB__ MB · 书名作者自动识别</div>
    <div class="fn" id="fname"></div>
  </div>
  <input type="file" id="file" accept=".epub,.txt,.md" hidden>
  <div class="row">
    <div><label>书名（留空 = 自动识别）</label>
      <input type="text" id="mtitle" placeholder="识别结果会填到这里"></div>
    <div><label>作者（留空 = 自动识别）</label>
      <input type="text" id="mauthor" placeholder="识别结果会填到这里"></div>
  </div>
  <div class="row">
    <div><label>书目编号（可选，对食堂订单用）</label>
      <input type="text" id="mbook" placeholder="如 B0102"></div>
    <div><label>本书领取密码（可选）</label>
      <input type="text" id="mpwd" placeholder="留空 = 用全店默认，稍后也能改"></div>
  </div>
  <button class="btn" id="go">📤 上传并上架</button>
  <div class="hint" id="msg"></div>
</div>
<div class="card">
  <h2>⭐ 常设菜品（默认源书）</h2>
  <form method="post" action="/menu/save?key=__KEY__">
    <input type="hidden" name="item" value="default">
    <div class="row">
      <div><label>书名</label><input type="text" name="title" value="__DEF_TITLE__"></div>
      <div><label>作者</label><input type="text" name="author" value="__DEF_AUTHOR__"></div>
    </div>
    <div class="row">
      <div><label>全店默认领取密码（没单独设密码的书都用它）</label>
        <div style="display:flex;gap:6px">
          <input type="text" name="pwd" id="defPwd" value="__DEF_PWD__" placeholder="留空 = 用 sodayu" autocomplete="off">
          <button type="button" class="btn" style="padding:6px 10px;font-size:13px" onclick="rollDef()">🎲 换一个</button>
        </div>
        <div class="hint" style="margin-top:4px">换完点保存立即生效，旧密码当场失效；已发放的读者请记得把新密码发过去。</div></div>
    </div>
    <button class="btn" type="submit">💾 保存常设菜品</button>
  </form>
</div>
<div class="card">
  <h2>📋 菜单管理</h2>
  <div style="display:flex;gap:10px;flex-wrap:wrap;align-items:center;margin-bottom:12px">
    <form method="post" action="/menu/pwd?key=__KEY__" style="margin:0"
          onsubmit="return confirm('给菜单里每本书各生成一个新密码？\n生成后这些书的旧密码立即失效。')">
      <input type="hidden" name="all" value="1">
      <button class="btn" type="submit" style="padding:8px 16px">🎲 一键给所有书换新密码</button>
    </form>
    <span class="hint" style="margin:0">每本书可以有独立的领取密码；留空的书才用全店默认。</span>
  </div>
  __ROWS__
</div>
<script>
function rollDef(){
  var a='23456789ACDEFGHJKLMNPQRSTUVWXYZ',o='';
  for(var i=0;i<6;i++)o+=a[Math.floor(Math.random()*a.length)];
  var el=document.getElementById('defPwd'); if(el){el.value=o;}
}
function pwdRoll(uid){
  var a='23456789ACDEFGHJKLMNPQRSTUVWXYZ',o='';
  for(var i=0;i<6;i++)o+=a[Math.floor(Math.random()*a.length)];
  var el=document.getElementById('pwd'+uid); if(el){el.value=o;}
}
var drop=document.getElementById('drop'),file=document.getElementById('file'),
go=document.getElementById('go'),msg=document.getElementById('msg'),mt=document.getElementById('mtitle'),
ma=document.getElementById('mauthor'),mb=document.getElementById('mbook'),mp=document.getElementById('mpwd');
drop.onclick=function(){file.click()};
drop.ondragover=function(e){e.preventDefault();drop.classList.add('on')};
drop.ondragleave=function(){drop.classList.remove('on')};
drop.ondrop=function(e){e.preventDefault();drop.classList.remove('on');
if(e.dataTransfer.files.length){file.files=e.dataTransfer.files;show()}};
file.onchange=show;
function show(){var f=file.files[0];if(!f)return;
fname.textContent='已选择：'+f.name+'（'+(f.size/1048576).toFixed(1)+' MB）';
if(!mt.value&&f.name.lastIndexOf('.')>0){mt.value=f.name.slice(0,f.name.lastIndexOf('.'))}}
go.onclick=function(){
var f=file.files[0];
if(!f){msg.textContent='请先选择文件';msg.className='hint err';return}
go.disabled=true;msg.textContent='正在上传并上架…';msg.className='hint';
var fd=new FormData();fd.append('file',f);
fd.append('title',mt.value);fd.append('author',ma.value);
fd.append('book_code',mb.value);fd.append('pwd',mp.value);
var xhr=new XMLHttpRequest();xhr.open('POST','/menu/upload?key=__KEY__');xhr.responseType='document';
xhr.onload=function(){
if(xhr.status===200){document.open();document.write(xhr.response.documentElement.outerHTML);document.close()}
else{go.disabled=false;msg.textContent='失败：'+xhr.statusText;msg.className='hint err'}};
xhr.onerror=function(){go.disabled=false;msg.textContent='网络错误，请重试';msg.className='hint err'};
xhr.send(fd)};
</script>
"""


def _menu_row(it, key):
    k = quote(key, safe='')
    uid = it['uid']
    on = it.get('on', True)
    state = ('<span style="color:#2a9d5c">🟢 上架中</span>' if on
             else '<span style="color:#999">⚪ 已下架</span>')
    toggle = '⬇ 下架' if on else '⬆ 上架'
    return ("""<div style="border:1px solid var(--line);border-radius:10px;padding:12px 14px;margin-bottom:12px">
  <div style="font-size:14px;margin-bottom:8px"><b>UID %d</b> · %s · 原件 %s · 上架时间 %s</div>
  <form method="post" action="/menu/save?key=%s" style="display:flex;gap:8px;flex-wrap:wrap;align-items:flex-end">
    <input type="hidden" name="item" value="%d">
    <div style="flex:1;min-width:180px"><label>书名</label>
      <input type="text" name="title" value="%s"></div>
    <div style="flex:1;min-width:140px"><label>作者</label>
      <input type="text" name="author" value="%s"></div>
    <div style="min-width:110px"><label>书目编号</label>
      <input type="text" name="book_code" value="%s" placeholder="如 B0102" style="text-transform:uppercase"></div>
    <div style="min-width:190px"><label>本书领取密码</label>
      <div style="display:flex;gap:6px">
        <input type="text" name="pwd" id="pwd%d" value="%s" placeholder="留空 = 全店默认" autocomplete="off">
        <button type="button" class="btn" style="padding:6px 10px;font-size:13px"
          onclick="pwdRoll(%d)">🎲</button>
      </div></div>
    <button class="btn" type="submit" style="padding:8px 14px">💾</button>
  </form>
  <div style="margin-top:8px;display:flex;gap:12px">
    <form method="post" action="/menu/toggle?key=%s" style="display:inline">
      <input type="hidden" name="item" value="%d">
      <button class="btn" type="submit" style="padding:6px 14px;font-size:13px">%s</button>
    </form>
    <form method="post" action="/menu/delete?key=%s" style="display:inline"
          onsubmit="return confirm('确定从菜单中删除 UID %d 吗？文件也会一并删除。')">
      <input type="hidden" name="item" value="%d">
      <button class="btn" type="submit" style="padding:6px 14px;font-size:13px;background:#c0392b">🗑 删除</button>
    </form>
  </div>
</div>""" % (uid, state, html.escape(it.get('filename') or '-'), html.escape(it.get('time') or ''),
             k, uid,
             html.escape(it.get('title', '')), html.escape(it.get('author', '')),
             html.escape(it.get('book_code', '')), uid, html.escape(it.get('pwd', '')), uid,
             k, uid, toggle, k, uid, uid))


def render_menu_editor(cfg, key):
    k = quote(key, safe='')
    menu = load_menu()
    items = menu.get('items', [])
    rows = ''.join(_menu_row(it, key) for it in items) or \
        '<div class="empty">菜单还是空的——上传新菜，或在打标完成后点「发放到出餐口」。</div>'
    on_n = sum(1 for it in items if it.get('on', True))
    body = (nav_for(cfg, key) +
            MENU_TPL.replace('__KEY__', k)
            .replace('__MAXMB__', str(cfg.get('max_upload_mb', 300)))
            .replace('__DEF_TITLE__', html.escape(cfg.get('source_name', '')))
            .replace('__DEF_AUTHOR__', html.escape(cfg.get('author', '')))
            .replace('__DEF_PWD__', html.escape(str(cfg.get('download_password') or '')))
            .replace('__ROWS__', rows))
    summary = ('<div class="card"><h2>📈 当前状态</h2><div style="font-size:14px">'
               '菜单共 %d 道菜，其中 %d 道上架中 · 用户在出餐口领取时每人重新生成专属编号副本'
               '</div></div>' % (len(items), on_n))
    return page('今日菜单编辑板', body.replace('<div class="card">\n  <h2>🍳 上传新菜',
                summary + '<div class="card">\n  <h2>🍳 上传新菜', 1))


# —— 打标工具站（需口令） ——

# —— 每本书的领取密码（出餐口后台可一键智能换新）——
DLP_CSS = """
.dlp-tip{font-size:14px;line-height:1.8}
.dlp-head{display:grid;grid-template-columns:1.1fr 1fr .9fr .7fr auto;gap:10px;
  font-size:12px;color:#8a97a3;padding:0 0 6px;border-bottom:1px solid #eef1f4}
.dlp-row{display:grid;grid-template-columns:1.1fr 1fr .9fr .7fr auto;gap:10px;
  align-items:center;padding:11px 0;border-bottom:1px dashed #e6ebf0}
.dlp-row:last-child{border-bottom:0}
.dlp-row input[type=text]{margin:0}
.dlp-code{font-family:ui-monospace,Menlo,Consolas,monospace;font-weight:700;font-size:14px}
.dlp-code small{display:block;font-weight:400;color:#98a4af;font-size:11px;margin-top:2px}
.dlp-pw{display:flex;gap:6px}
.dlp-pw input{font-family:ui-monospace,Menlo,Consolas,monospace;letter-spacing:2px;font-size:15px}
.dlp-pw button{padding:6px 10px;font-size:14px}
.dlp-st{font-size:12px}
.dlp-st b{display:inline-block;border-radius:20px;padding:2px 10px;font-weight:700}
.dlp-st .own{background:#e7f5ec;color:#2a7a4b}
.dlp-st .def{background:#eef2f6;color:#7a8794}
.dlp-at{font-size:12px;color:#98a4af}
.dlp-ops{display:flex;gap:6px;justify-content:flex-end}
.dlp-ops button{padding:6px 10px;font-size:13px}
.dlp-add{display:grid;grid-template-columns:160px 1fr 160px auto;gap:10px;align-items:end}
.dlp-big{display:flex;gap:10px;flex-wrap:wrap;align-items:center}
.dlp-big form{margin:0}
.dlp-big button{padding:9px 18px;font-size:14px}
@media(max-width:700px){
  .dlp-head{display:none}
  .dlp-row{grid-template-columns:1fr 1fr;gap:8px;padding:14px 0}
  .dlp-row .dlp-book{grid-column:1/-1}
  .dlp-row .dlp-ops{grid-column:1/-1;justify-content:flex-start}
  .dlp-add{grid-template-columns:1fr 1fr}
}
"""


def _book_pwd_path():
    return os.path.join(BASE, '领取密码.json')


def load_book_pw():
    """每本书的领取密码单独存一个文件，不塞进 config，改密码时互不影响。"""
    p = _book_pwd_path()
    if not os.path.exists(p):
        return {'version': 1, 'books': {}}
    try:
        with open(p, 'r', encoding='utf-8') as f:
            d = json.load(f)
        if isinstance(d, dict) and isinstance(d.get('books'), dict):
            return d
    except Exception:
        pass
    return {'version': 1, 'books': {}}


def save_book_pw(d):
    d['version'] = 1
    _atomic_save(_book_pwd_path(), d)


def book_codes_known(cfg):
    """要管密码的书目：常设菜映射的书 + 已设过密码/书名的书（去重保序）。"""
    out = []
    def add(c):
        c = str(c or '').strip().upper()
        if c and c not in out:
            out.append(c)
    v = cfg.get('canteen_book_codes') or os.environ.get('CANTEEN_BOOK_CODES')
    if v:
        for x in (v if isinstance(v, list) else str(v).split(',')):
            add(x)
    books = load_book_pw().get('books') or {}
    for c in books.keys():
        add(c)
    for c in (cfg.get('book_titles') or {}).keys():
        add(c)
    return out


def _fmt_at(s):
    s = str(s or '')
    return (s[5:16].replace('T', ' ')) if len(s) >= 16 else '—'


def render_dlpass(cfg, key, msg=''):
    k = quote(key, safe='')
    defpwd = html.escape(str(cfg.get('download_password') or ''))
    books = load_book_pw().get('books') or {}
    titles = cfg.get('book_titles') or {}
    codes = book_codes_known(cfg)
    rows = []
    for code in codes:
        rec = books.get(code) or {}
        pwd = html.escape(str(rec.get('pwd') or ''))
        title = str(rec.get('title') or titles.get(code) or '')
        at = html.escape(_fmt_at(rec.get('at')))
        st = ('<b class="own">独立密码</b>' if pwd else '<b class="def">用全店默认</b>')
        cq = html.escape(code)
        rows.append(
            f'<form class="dlp-row" method="post" action="/dlpass/set?key={k}">'
            f'<input type="hidden" name="code" value="{cq}">'
            f'<div class="dlp-book"><span class="dlp-code">{cq}'
            f'<small>{html.escape(title or "未命名书目")}</small></span></div>'
            f'<div class="dlp-pw"><input type="text" name="pwd" id="pwd_{cq}" value="{pwd}" '
            f'placeholder="留空=用默认（{defpwd}）" autocomplete="off">'
            f'<button type="button" class="btn" onclick="rollOne(\'{cq}\')">🎲</button></div>'
            f'<div class="dlp-st">{st}</div>'
            f'<div class="dlp-at">{at}</div>'
            f'<div class="dlp-ops">'
            f'<button class="btn" type="submit" name="op" value="save">💾 保存</button>'
            f'<button class="btn" type="submit" name="op" value="clear" '
            f'style="background:#e9edf1;color:#5b6b7a" '
            f'onclick="return confirm(\'清掉 {cq} 的独立密码？清掉后这本书改用全店默认密码。\')">清空</button>'
            f'</div></form>')
    if not rows:
        rows.append('<div class="empty">还没有书目——先在食堂上架书目，或在下面添加。</div>')
    flash = (f'<div class="card" style="border-color:#bfe3cc">'
             f'<h2 class="ok" style="margin:0">{msg}</h2></div>') if msg else ''
    js = ("<script>var AL='" + _PWD_ALPHABET + "';"
          "function gen(){var o='';for(var i=0;i<6;i++)o+=AL[Math.floor(Math.random()*AL.length)];return o}"
          "function rollOne(c){var el=document.getElementById('pwd_'+c);if(el){el.value=gen();el.focus()}}"
          "function rollNew(){var el=document.getElementById('pwd_new');if(el){el.value=gen();el.focus()}}"
          "function copyPwList(){var out=[];"
          "document.querySelectorAll('.dlp-row').forEach(function(f){"
          "var c=f.querySelector('input[name=code]').value;"
          "var t=f.querySelector('.dlp-code small').textContent.trim();"
          "var pw=f.querySelector('input[name=pwd]').value.trim()||'" + defpwd + "';"
          "out.push((t&&t!=='未命名书目'?t+'（'+c+'）':c)+'：'+pw)});"
          "var txt='SodaFish 小食堂 · 领取密码\\n'+out.join('\\n');"
          "if(navigator.clipboard&&navigator.clipboard.writeText){navigator.clipboard.writeText(txt)}"
          "else{var ta=document.createElement('textarea');ta.value=txt;document.body.appendChild(ta);ta.select();document.execCommand('copy');ta.remove()}"
          "alert('已复制，可直接发给食客：\\n\\n'+txt)}"
          "</script>")
    body = (nav_for(cfg, key) + flash +
            '<div class="card"><h2>🔑 每本书一套领取密码</h2>'
            '<div class="dlp-tip">食客在食堂下单领餐时，出餐口会按 <b>订单里的书</b> 校验密码：'
            '这本书设了独立密码，就只认这一串（全店默认对它失效）；没设的书才用全店默认 '
            f'<b class="mono">{defpwd}</b>。<br>换新后旧密码立即失效，记得把新密码发给对应书的食客——'
            '<b>每本不一样，别发错</b>。</div>'
            '<div class="dlp-big" style="margin-top:14px">'
            f'<form method="post" action="/dlpass/roll?key={k}">'
            '<input type="hidden" name="scope" value="all">'
            '<button class="btn" type="submit" onclick="return confirm(\'给上面每本书各生成一套新密码？旧密码立即失效。\')">🎲 一键给每本书换新（各一套）</button></form>'
            f'<form method="post" action="/dlpass/roll?key={k}">'
            '<input type="hidden" name="scope" value="def">'
            '<button class="btn" type="submit" style="background:#8a97a3">🎲 只换全店默认密码</button></form>'
            '<button class="btn" type="button" style="background:#c8a24a" onclick="copyPwList()">📋 复制密码清单（发食客用）</button>'
            '</div></div>'
            '<div class="card"><div class="dlp-head"><div>书目</div><div>领取密码</div>'
            '<div>状态</div><div>上次更换</div><div></div></div>' + ''.join(rows) + '</div>'
            '<div class="card"><h2>➕ 添加一本</h2>'
            f'<form class="dlp-add" method="post" action="/dlpass/set?key={k}">'
            '<div><label>书目编号</label><input type="text" name="code" placeholder="如 B0103" '
            'style="text-transform:uppercase" required></div>'
            '<div><label>书名（自己认得就行）</label><input type="text" name="title" placeholder="如 不想了 2.0"></div>'
            '<div><label>领取密码</label><div class="dlp-pw"><input type="text" name="pwd" id="pwd_new" '
            'placeholder="留空=用默认" autocomplete="off">'
            '<button type="button" class="btn" onclick="rollNew()">🎲</button></div></div>'
            '<button class="btn" type="submit" name="op" value="save">➕ 添加</button></form>'
            '<div class="hint" style="margin-top:8px">密码建议 6 位、去掉易混字符（0O1IB 不用），好念也好打；'
            '点 🎲 由系统生成。</div></div>' + js)
    return page('领取密码', body, extra_css=DLP_CSS)


def nav_for(cfg, key):
    k = quote(key, safe='')
    return ('<div class="top"><div><h1>🛠 打标工具台</h1>'
            '<div class="sub">上传 EPUB / TXT / MD → 唯一编号 → 隐形水印 + 署名 + 可见戳　|　'
            '<a href="/">出餐口</a></div></div>'
            '<div><a href="/orders?key=%s">📋 订单</a> · <a href="/tool?key=%s">打标</a> · '
            '<a href="/menu?key=%s">今日菜单</a> · <a href="/dlpass?key=%s">🔑 领取密码</a> · '
            '<a href="/trace?key=%s">溯源</a> · <a href="/records?key=%s">记录</a></div></div>'
            % (k, k, k, k, k, k))


INDEX_TPL = """
<div class="card">
  <h2>① 选择文件</h2>
  <div class="drop" id="drop">
    <div>拖拽文件到这里，或 <b>点击选择</b></div>
    <div class="hint">支持 .epub / .txt / .md，最大 __MAXMB__ MB</div>
    <div class="fn" id="fname"></div>
  </div>
  <input type="file" id="file" accept=".epub,.txt,.md" hidden>
</div>
<div class="card">
  <h2>② 打标选项</h2>
  <div class="row">
    <div>
      <label>标记号（写进元数据与可见戳）</label>
      <input type="text" id="label" value="__LABEL__">
    </div>
    <div>
      <label>接收人 / 备注（用于登记，方便追查）</label>
      <input type="text" id="note" placeholder="例如：微信群-小明">
    </div>
  </div>
  <div class="row">
    <div>
      <label>水印密度（每 N 段埋 1 处，数字越小越密集）</label>
      <select id="every"><option>1</option><option selected>2</option><option>4</option><option>8</option></select>
    </div>
  </div>
  <div class="chk"><input type="checkbox" id="visible" checked><label for="visible" style="margin:0">书末加可见分发戳</label></div>
  <div class="chk"><input type="checkbox" id="sign" checked><label for="sign" style="margin:0">叠加 sodayu 手写署名水印（仅 EPUB 可见层）</label></div>
  <button class="btn" id="go">🔒 开始打标</button>
  <div class="hint" id="msg"></div>
</div>
<div class="card">
  <h2>③ 发放</h2>
  <div style="font-size:14px">打标完成后点「📤 发放到出餐口」，成品即上架出餐口菜单；
  用户下载时每人重新生成专属编号，原有 UID 不受影响。</div>
</div>
<script>
var drop=document.getElementById('drop'),file=document.getElementById('file'),
fname=document.getElementById('fname'),go=document.getElementById('go'),msg=document.getElementById('msg');
drop.onclick=function(){file.click()};
drop.ondragover=function(e){e.preventDefault();drop.classList.add('on')};
drop.ondragleave=function(){drop.classList.remove('on')};
drop.ondrop=function(e){e.preventDefault();drop.classList.remove('on');
if(e.dataTransfer.files.length){file.files=e.dataTransfer.files;show()}};
file.onchange=show;
function show(){var f=file.files[0];if(!f)return;
fname.textContent='已选择：'+f.name+'（'+(f.size/1048576).toFixed(1)+' MB）';msg.textContent=''}
go.onclick=function(){
var f=file.files[0];
if(!f){msg.textContent='请先选择文件';msg.className='hint err';return}
go.disabled=true;msg.textContent='正在打标，请勿关闭页面…';msg.className='hint';
var fd=new FormData();
fd.append('file',f);
fd.append('label',document.getElementById('label').value);
fd.append('note',document.getElementById('note').value);
fd.append('every',document.getElementById('every').value);
fd.append('visible',document.getElementById('visible').checked?'1':'0');
fd.append('sign',document.getElementById('sign').checked?'1':'0');
var xhr=new XMLHttpRequest();
xhr.open('POST','/stamp?key=__KEY__');
xhr.responseType='document';
xhr.onload=function(){
if(xhr.status===200){document.open();document.write(xhr.response.documentElement.outerHTML);document.close()}
else{go.disabled=false;
var t='';try{t=xhr.response.body?xhr.response.body.textContent:xhr.statusText}catch(e){t=xhr.statusText}
msg.textContent='失败：'+t;msg.className='hint err'}};
xhr.onerror=function(){go.disabled=false;msg.textContent='网络错误，请重试';msg.className='hint err'};
xhr.send(fd)};
</script>
"""


def render_tool_index(cfg, key):
    body = (nav_for(cfg, key) +
            INDEX_TPL.replace('__MAXMB__', str(cfg.get('max_upload_mb', 300)))
                     .replace('__LABEL__', html.escape(cfg.get('label', LABEL), quote=True))
                     .replace('__KEY__', quote(key, safe='')))
    return page('打标工具台', body)


RESULT_TPL = """
<div class="card">
  <h2 class="ok">✅ 打标完成 — <span class="badge">UID __UID__</span></h2>
  <div class="kv">
    <div class="k">下载成品</div><div class="v"><a class="btn ghost" style="margin:0" href="/file?token=__TOKEN__">⬇ 下载打标后的文件</a></div>
    <div class="k">输出文件名</div><div class="v">__OUTNAME__</div>
    <div class="k">大小 / 哈希</div><div class="v mono">__SIZE__ · __SHA__</div>
    <div class="k">标记号</div><div class="v">__LABEL__</div>
    <div class="k">登记备注</div><div class="v">__NOTE__</div>
    <div class="k">识别书名</div><div class="v">__BOOK__</div>
    <div class="k">水印密度</div><div class="v">每 __EVERY__ 段 1 处</div>
    <div class="k">可见分发戳</div><div class="v mono">__STAMP__</div>
    <div class="k">署名水印</div><div class="v">__SIG__</div>
    <div class="k">打标时间</div><div class="v">__TIME__</div>
  </div>
  <div class="hint" style="margin-top:14px">
    成品链接 24 小时内有效。请把<b>打标后的文件</b>发给你要追踪的人。
  </div>
</div>
<div class="card"><h2>下一步</h2>
  <p><a href="/publish?key=__KEY__&amp;uid=__UID__">📤 发放到出餐口</a>　　<a href="/tool?key=__KEY__">← 再打一本</a>　　<a href="/trace?key=__KEY__">去溯源 →</a></p>
  <div class="hint">发放后，用户在出餐口首页菜单即可领取；每人下载时都会<b>重新生成新的专属编号</b>，照样能一人一追。</div>
</div>
"""


def render_result(rec, cfg, key):
    sig_disp = (sig_text(rec.get('sig')) if rec.get('ext') == '.epub'
                else ('隐形token层' if rec.get('ext') else '—'))
    return page('打标完成 — UID %s' % rec['uid'],
                (nav_for(cfg, key) + RESULT_TPL
                 .replace('__UID__', html.escape(str(rec['uid'])))
                 .replace('__KEY__', quote(key, safe=''))
                 .replace('__TOKEN__', html.escape(rec['token'], quote=True))
                 .replace('__OUTNAME__', html.escape(rec['outname']))
                 .replace('__SIZE__', human_size(rec['size']))
                 .replace('__SHA__', html.escape(rec['sha256'][:24] + '…'))
                 .replace('__LABEL__', html.escape(rec['label']))
                 .replace('__NOTE__', html.escape(rec['note'] or '（未填）'))
                 .replace('__BOOK__', html.escape(
                     (rec.get('book_title') or '（未识别）') +
                     (' · ' + rec['book_author'] if rec.get('book_author') else '')))
                 .replace('__EVERY__', str(rec['every']))
                 .replace('__STAMP__', html.escape(rec['visible_stamp'] or '（未启用）'))
                 .replace('__SIG__', html.escape(sig_disp))
                 .replace('__TIME__', html.escape(rec['time']))))


TRACE_TPL = """
<div class="card">
  <h2>🔍 上传疑似外传的文件，锁定来源</h2>
  <div class="drop" id="drop">
    <div>拖拽文件到这里，或 <b>点击选择</b></div>
    <div class="hint">支持 .epub / .txt / .md（被泄露的副本）</div>
    <div class="fn" id="fname"></div>
  </div>
  <input type="file" id="file" accept=".epub,.txt,.md" hidden>
  <button class="btn" id="go">开始溯源</button>
  <div class="hint" id="msg"></div>
</div>
<script>
var drop=document.getElementById('drop'),file=document.getElementById('file'),
go=document.getElementById('go'),msg=document.getElementById('msg');
drop.onclick=function(){file.click()};
drop.ondragover=function(e){e.preventDefault();drop.classList.add('on')};
drop.ondragleave=function(){drop.classList.remove('on')};
drop.ondrop=function(e){e.preventDefault();drop.classList.remove('on');
if(e.dataTransfer.files.length){file.files=e.dataTransfer.files;
document.getElementById('fname').textContent='已选择：'+e.dataTransfer.files[0].name}};
file.onchange=function(){var f=file.files[0];if(f)document.getElementById('fname').textContent='已选择：'+f.name};
go.onclick=function(){
var f=file.files[0];
if(!f){msg.textContent='请先选择文件';msg.className='hint err';return}
go.disabled=true;msg.textContent='正在分析水印…';msg.className='hint';
var fd=new FormData();fd.append('file',f);
var xhr=new XMLHttpRequest();xhr.open('POST','/trace?key=__KEY__');xhr.responseType='document';
xhr.onload=function(){
if(xhr.status===200){document.open();document.write(xhr.response.documentElement.outerHTML);document.close()}
else{go.disabled=false;msg.textContent='失败：'+xhr.statusText;msg.className='hint err'}};
xhr.onerror=function(){go.disabled=false;msg.textContent='网络错误，请重试';msg.className='hint err'};
xhr.send(fd)};
</script>
"""


def render_trace_form(cfg, key):
    return page('溯源', nav_for(cfg, key) + TRACE_TPL.replace('__KEY__', quote(key, safe='')))


def render_forensic_card(f, key):
    """把 guard.verify_file 的取证报告渲染成 HTML 卡片。"""
    if not f:
        return ''
    if f.get('error'):
        return ('<div class="card"><h2>🛡 取证增强层</h2>'
                '<p style="font-size:14px;color:var(--warn)">取证层解析失败：%s</p></div>'
                % html.escape(str(f['error'])))
    verdict = f.get('verdict', '')
    vcls = 'ok' if verdict == '完整' else ('err' if verdict == '已篡改' else 'warn')
    lk = f.get('locked', {}) or {}
    rows = [('锁定领取码', lk.get('code', '')), ('设备', lk.get('device', '')),
            ('IP', lk.get('ip', '')), ('打标时间戳', lk.get('ts', '')),
            ('书名', lk.get('book', '')), ('取证随机数', lk.get('nonce', ''))]
    dist = f.get('distribution') or {}
    if dist:
        rows += [('登记接收者', dist.get('recipient', '')), ('登记时间', dist.get('time', ''))]
    kv = ''.join('<div class="k">%s</div><div class="v mono">%s</div>'
                 % (html.escape(k), html.escape(str(v))) for k, v in rows if v)
    ch = f.get('change', {}) or {}
    n_mod, n_rem, n_add = len(ch.get('modified', [])), len(ch.get('removed', [])), len(ch.get('added', []))
    detail = ''
    if n_mod or n_rem or n_add:
        items = []
        for m in ch.get('modified', [])[:8]:
            items.append('✏️ 第 %s 段被改写 → %s' % (m.get('seg'), html.escape(str(m.get('text_after', ''))[:80])))
        for m in ch.get('removed', [])[:8]:
            items.append('🗑 第 %s 段被删除' % m.get('seg'))
        for m in ch.get('added', [])[:8]:
            items.append('➕ 新增第 %s 段：%s' % (m.get('seg'), html.escape(str(m.get('text', ''))[:80])))
        detail = ('<div style="font-size:13px;color:var(--err);margin-top:8px">%s</div>'
                  % '<br/>'.join(items))
        if n_mod + n_rem + n_add > 24:
            detail += '<div style="font-size:12px;color:var(--sub)">（仅显示前 24 处中的 8 处…）</div>'
    layer = f.get('layer', {}) or {}
    layer_s = ' · '.join('%s %s' % (k, v) for k, v in layer.items()) if layer else ''
    beacon_log = f.get('beacon_log') or []
    if beacon_log:
        b_rows = ''.join('<div style="font-size:13px">📡 %s · IP %s · %s</div>'
                         % (html.escape(b.get('time', '')), html.escape(b.get('ip', '')),
                            html.escape((b.get('ua') or '')[:60]))
                         for b in beacon_log[-5:])
        detail += ('<div style="margin-top:8px"><b style="font-size:13px">信标回连记录（最近 %d 次）：</b>%s</div>'
                   % (len(beacon_log), b_rows))
    if f.get('fallback'):
        detail += ('<div style="font-size:13px;color:var(--warn);margin-top:8px">⚠ %s</div>'
                   % html.escape(f['fallback']))
    return ('<div class="card"><h2 class="%s">🛡 取证增强层：%s</h2>'
            '<div style="font-size:14px">%s%s</div>'
            '<div class="kv">%s'
            '<div class="k">指纹层存活</div><div class="v mono">%s</div>'
            '</div></div>'
            % (vcls, html.escape(verdict),
               ('清单签名有效，逐段比对完成 %d 段' % ch.get('total', 0)) if f.get('manifest_ok')
               else '文件内清单缺失，用后台清单比对' if ch.get('total') else '',
               detail, kv, html.escape(layer_s)))


def render_trace_result(r, cfg, key):
    hit = r['dl'] or r['own'] or r['registry']
    d = hit or {}
    rows = [('UID', d.get('uid', '')), ('标记号', d.get('label', '')),
            ('领取码/备注', d.get('code', d.get('recipient', d.get('note', '')))),
            ('来源', d.get('ref_label', d.get('source', d.get('filename', '')))),
            ('设备/浏览器', ((d.get('device') or '') + ' ' + (d.get('browser') or '')).strip()),
            ('IP', d.get('ip', '')), ('时间', d.get('time', '')),
            ('可见戳', d.get('stamp', d.get('visible_stamp', ''))),
            ('文件哈希', d.get('sha256', ''))]
    kv = ''.join('<div class="k">%s</div><div class="v mono">%s</div>'
                 % (html.escape(k), html.escape(str(v))) for k, v in rows if v)
    cls = 'ok' if hit else 'err'
    head = '🎯 %s' % ('锁定来源' if hit else '未匹配到登记记录')
    k = quote(key, safe='')
    body = (nav_for(cfg, key) + '<div class="card"><h2 class="%s">%s</h2>'
            '<div style="font-size:15px">%s</div>'
            '<div class="kv">'
            '<div class="k">判定依据</div><div class="v">%s</div>'
            '<div class="k">水印覆盖</div><div class="v">%s</div>'
            '<div class="k">署名水印</div><div class="v">%s</div>'
            '<div class="k">署名token</div><div class="v">%s 处</div>'
            '<div class="k">文件哈希</div><div class="v mono">%s</div>'
            '%s</div></div>'
            '<div class="card"><p><a href="/trace?key=%s">← 再溯源一个</a></p></div>'
            ) % (cls, head,
                 html.escape(r['summary']),
                 html.escape(r['why']),
                 ('%d/%d 页含水印，共 %d 处，置信度 %.1f%%' % (r['coverage']['pages'],
                  r['coverage']['html_total'], r['coverage']['hits'], r['confidence']))
                 if r['coverage']['hits'] else '未检出 UID 水印',
                 html.escape(sig_text(r.get('signature'))),
                 r['sig_tokens'],
                 html.escape(r['hash'][:24] + '…'),
                 kv, k) + render_forensic_card(r.get('forensic'), key)
    return page('溯源结果', body)


def render_login():
    return page('需要口令', '<div class="card"><h2>🔒 这是自用工具</h2>'
                '<p style="font-size:14px;margin-bottom:12px">在链接后加 <span class="mono">?key=管理口令</span> 访问。'
                '普通用户请从 <a href="/">出餐口</a> 下载。</p></div>')


RECORDS_TPL = """
<div class="top"><div><h1>📋 记录</h1><div class="sub">打标 __COUNT1__ 条 · 下载 __COUNT2__ 条</div></div>
<div><a href="/orders?key=__KEY__">📋 订单</a> · <a href="/tool?key=__KEY__">打标</a> · <a href="/trace?key=__KEY__">溯源</a> ·
<a href="/api/export?key=__KEY__&amp;fmt=csv">打标CSV</a> ·
<a href="/api/export?key=__KEY__&amp;fmt=dl">下载CSV</a> ·
<a href="/api/export?key=__KEY__&amp;fmt=json">JSON</a></div></div>
__RISK__
__FORENSIC__
<div class="card">
  <form method="get" action="/records"><input type="hidden" name="key" value="__KEY__">
    <div class="row"><div><input type="text" name="q" value="__Q__" placeholder="搜索 UID / 领取码 / 文件名 / IP"></div>
    <div style="flex:0"><button class="btn" style="margin:0">搜索</button></div></div>
  </form>
  <h3>⬇ 出餐口下载记录</h3>
  <table><thead><tr><th>UID</th><th>领取码</th><th>账号</th><th>来源</th><th>设备</th><th>IP</th>
  <th>时间</th><th>可见戳</th><th>大小</th><th></th></tr></thead>
  <tbody>__DLROWS__</tbody></table>
  <h3>🛠 打标记录（工具台上传）</h3>
  <table><thead><tr><th>UID</th><th>文件名</th><th>备注</th><th>大小</th><th>标记号</th>
  <th>署名</th><th>IP</th><th>时间</th><th>成品</th><th></th></tr></thead>
  <tbody>__ROWS__</tbody></table>
</div>
"""


def _risk_badge(r):
    rk = r.get('risk') or {}
    out = []
    if rk.get('card') == 'red':
        out.append('<span class="badge" style="background:#fdeaea;color:#c23b3b">⛔黑名单</span>')
    elif rk.get('card') == 'yellow' or rk.get('ack'):
        out.append('<span class="badge" style="background:#fff7e0;color:#b45309">⚠️黄牌</span>')
    for f in rk.get('flags', []):
        out.append('<span class="badge">🔍%s</span>' % html.escape(f))
    if r.get('guard'):
        out.append('<span class="badge" style="background:#e8f7ef;color:#0a8f5b">🛡取证</span>')
    return ' ' + ' '.join(out) if out else ''


def _forensic_card_html(cfg=None):
    """后台取证监控面板：指纹层状态 + 信标回连记录（自动追踪统一显示）。"""
    if G is None:
        return ''
    cfg = cfg or {}
    try:
        every = int(cfg.get('guard_every', GUARD_EVERY))
    except (TypeError, ValueError):
        every = GUARD_EVERY
    beacon_on = bool(cfg.get('guard_beacon', GUARD_BEACON))
    try:
        manifests = G.load_manifest() or {}
    except Exception:
        manifests = {}
    beacon = {}
    if os.path.exists(G.BEACON):
        try:
            beacon = json.load(open(G.BEACON, encoding='utf-8'))
        except Exception:
            beacon = {}
    # UID → 领取码（出餐口下载记录）
    code_of = {}
    for r in load_dl().get('records', []):
        code_of.setdefault(str(r.get('uid')), r.get('code') or '')
    total_hits = sum(len(v) for v in beacon.values() if isinstance(v, list))
    entries = []
    for uid_s, logs in beacon.items():
        if not isinstance(logs, list):
            continue
        for b in logs:
            entries.append((str(b.get('time', '')), str(uid_s), b))
    entries.sort(key=lambda x: x[0], reverse=True)
    rows = []
    for t, uid_s, b in entries[:12]:
        rows.append('<tr><td class="mono">%s</td><td class="mono">UID %s</td><td>%s</td>'
                    '<td class="mono">%s</td><td>%s</td></tr>' % (
                        html.escape(t), html.escape(uid_s),
                        html.escape(code_of.get(uid_s) or '—'),
                        html.escape(b.get('ip', '')),
                        html.escape((b.get('ua') or '')[:60])))
    stat = ('<div style="display:flex;gap:22px;flex-wrap:wrap;font-size:14px;margin-bottom:10px">'
            '<div>🛡 指纹密度：<b>%s</b></div>'
            '<div>📡 回连信标：<b>%s</b></div>'
            '<div>🗂 已建档清单：<b>%d 本</b></div>'
            '<div>🌐 累计回连：<b>%d 次</b></div>'
            '</div>'
            % ('每段 1 枚（every=%d）' % every if every == 1 else '每 %d 段 1 枚' % every,
               '已开启（自动追踪）' if beacon_on else '关闭',
               len(manifests), total_hits))
    if rows:
        tbl = ('<table><thead><tr><th>回连时间</th><th>哪份文件</th><th>领取码</th>'
               '<th>对方 IP</th><th>阅读器/设备</th></tr></thead><tbody>%s</tbody></table>'
               % ''.join(rows))
    else:
        tbl = ('<p style="font-size:13px;color:var(--sub)">暂无回连记录。有人用<b>联网阅读器</b>打开'
               '打标书时，会自动出现在这里（时间 / 哪份文件 / 对方 IP / 设备）。'
               '离线打开不触发——随时可用「溯源」上传文件做逐段取证比对。</p>')
    return ('<div class="card"><h2>🛡 取证追踪 · 自动监控</h2>%s%s</div>' % (stat, tbl))


def _risk_card_html(key, cfg=None):
    """后台风控面板：判定标准 + 黄牌/黑名单名单 + 疑点监控 + 解封按钮（仅后台可见）。"""
    cfg = cfg or {}
    risk = load_risk()
    th = {k: int(cfg.get(k, v)) for k, v in RISK_DEFAULTS.items()}
    k = quote(key, safe='')
    rows = []
    watch_rows = []
    for pk, p in sorted(risk.get('profiles', {}).items(),
                        key=lambda kv: kv[1].get('last_seen', '') or '', reverse=True):
        if p.get('kind') not in ('code', 'ip'):
            continue
        card = p.get('card', '')
        kind_txt = '领取身份' if p['kind'] == 'code' else '设备/网络'
        his = p.get('history') or []
        last = his[-1] if his else {}
        last_txt = '%s %s' % (last.get('type', ''), last.get('detail', '')) if last else '—'
        unban = ('<a href="/api/unban?key=%s&amp;kind=%s&amp;k=%s" '
                 'onclick="return confirm(\'确定解除 %s 的风控状态吗？\')">解除</a>'
                 % (k, quote(p['kind'], safe=''), quote(str(p.get('key', '')), safe=''),
                    html.escape(str(p.get('key', '')))))
        if card in ('yellow', 'red'):
            state = ('<span class="badge" style="background:#fdeaea;color:#c23b3b">⛔红牌黑名单</span>'
                     if card == 'red'
                     else '<span class="badge" style="background:#fff7e0;color:#b45309">⚠️黄牌警告</span>')
            rows.append('<tr><td>%s</td><td class="mono">%s</td><td>%s</td><td class="mono">%d</td>'
                        '<td>%d</td><td style="font-size:12px">%s</td>'
                        '<td style="font-size:12px">%s</td><td>%s</td></tr>' % (
                            kind_txt, html.escape(str(p.get('key', ''))), state,
                            p.get('strikes', 0), len(p.get('devices', [])),
                            html.escape(p.get('last_seen', '') or '—'),
                            html.escape(last_txt), unban))
        else:
            lf = [f for f in (p.get('last_flags') or []) if not f.endswith('违规')]
            if not lf:
                continue
            watch_rows.append('<tr><td>%s</td><td class="mono">%s</td><td>%s</td>'
                              '<td>%d</td><td style="font-size:12px">%s</td>'
                              '<td style="font-size:12px">%s</td><td>%s</td></tr>' % (
                                  kind_txt, html.escape(str(p.get('key', ''))),
                                  ' '.join('<span class="badge">🔍%s</span>' % html.escape(f)
                                           for f in lf) or '—',
                                  p.get('strikes', 0),
                                  html.escape(p.get('last_seen', '') or '—'),
                                  html.escape(last_txt), unban))
    # —— 黄牌 / 黑名单 ——
    if rows:
        punish = ('<table><thead><tr><th>类型</th><th>身份</th><th>状态</th><th>违规次数</th>'
                  '<th>已知设备/网络</th><th>最近活动</th><th>最近风控事件</th><th></th></tr></thead>'
                  '<tbody>%s</tbody></table>' % ''.join(rows))
    else:
        punish = '<div class="hint" style="padding:8px 0">当前没有黄牌或黑名单档案。</div>'
    # —— 疑点监控 ——
    if watch_rows:
        watch = ('<h3 style="margin-top:16px">🔍 疑点监控（仅嫌疑标记，未处罚）</h3>'
                 '<table><thead><tr><th>类型</th><th>身份</th><th>最近嫌疑标记</th><th>违规次数</th>'
                 '<th>最近活动</th><th>最近风控事件</th><th></th></tr></thead>'
                 '<tbody>%s</tbody></table>' % ''.join(watch_rows[:20]))
    else:
        watch = '<div class="hint" style="padding:8px 0">暂无疑点档案（嫌疑标记只在用户行为可疑时出现）。</div>'
    return ('<div class="card"><h2>🛡 二传风控面板（仅后台可见）</h2>'
            '<div class="hint" style="line-height:2">'
            '<b>判定标准</b><br>'
            '🔍 <b>嫌疑标记</b>（仅此面板可见，用户无感知，不处罚）：'
            '同IP多码（同一IP≥%d个领取码）· 换浏览器 · 换网络（只换IP设备没变）· '
            '使用扩散链接（领取了已被≥%d人用过的链接）· 高频领取（%d分钟内领取≥%d次）<br>'
            '⚠️ <b>黄牌（第1次违规）</b>：换设备（同一领取码换了全新网络+全新设备）· '
            '分享链接扩散（同一链接被≥%d人使用，违规记在分享者名下）——弹窗警告，用户确认后可继续领取<br>'
            '⛔ <b>红牌黑名单（累计%d次违规）</b>：身份及其所有已知设备/网络永久锁定，'
            '禁止从出餐口领取文件，绝不开放</div>'
            '<h3 style="margin-top:16px">⚠️⛔ 黄牌 / 黑名单名单</h3>%s%s</div>'
            % (th['risk_ip_multi'], th['risk_ref_spread'], th['risk_burst_minutes'],
               th['risk_burst_count'], th['risk_ref_spread'], th['risk_max_strikes'],
               punish, watch))


def render_records(records, dlrecords, cfg, q):
    token = cfg.get('admin_token', '')
    k = quote(token, safe='')
    rows = []
    for r in reversed(records[-300:]):
        uid_s = html.escape(str(r.get('uid', '')), quote=True)
        p = find_file(r)
        dl = ('<a href="/file?token=%s">下载</a>' % html.escape(r['token'], quote=True)) if p else '过期'
        rows.append('<tr><td class="mono">%s</td><td>%s</td><td>%s</td><td>%s</td>'
                    '<td>%s</td><td>%s</td><td class="mono">%s</td><td>%s</td><td>%s</td>'
                    '<td><a href="/api/delete?key=%s&amp;uid=%s" '
                    'onclick="return confirm(\'确定删除 UID %s？\')">删除</a></td></tr>' % (
                        uid_s,
                        html.escape(r.get('filename') or ''),
                        html.escape(r.get('note') or '—'),
                        human_size(r.get('size', 0)),
                        html.escape(r.get('label') or ''),
                        html.escape(sig_text(r.get('sig')) if r.get('ext') == '.epub' else '隐形层')
                        + (' <span class="badge" style="background:#e8f7ef;color:#0a8f5b">🛡取证</span>'
                           if r.get('guard') else ''),
                        html.escape(r.get('ip') or ''),
                        html.escape(r.get('time') or ''),
                        dl, k, uid_s, uid_s))
    dlrows = []
    for r in reversed(dlrecords[-300:]):
        uid_s = html.escape(str(r.get('uid', '')), quote=True)
        ac = r.get('acct') or {}
        acct_txt = ''
        if ac.get('qq') or ac.get('nickname'):
            acct_txt = html.escape((ac.get('nickname') or ac.get('qq') or '') +
                                   ('（' + ac['qq'] + '）' if ac.get('qq') and ac.get('nickname') else ''))
            if ac.get('verified'):
                acct_txt = '<span class="badge" style="background:#e8f7ef;color:#0a8f5b">✓</span> ' + acct_txt
        else:
            acct_txt = '<span style="color:#9ca3af">未登录</span>'
        dlrows.append('<tr><td class="mono">%s</td><td>%s%s</td><td>%s</td><td>%s</td><td>%s</td>'
                      '<td class="mono">%s</td><td>%s</td><td class="mono">%s</td><td>%s</td>'
                      '<td><a href="/api/dldelete?key=%s&amp;uid=%s" '
                      'onclick="return confirm(\'确定删除下载记录 UID %s？\')">删除</a></td></tr>' % (
                          uid_s,
                          html.escape(r.get('code') or '（未填）'),
                          _risk_badge(r),
                          acct_txt,
                          html.escape(r.get('ref_label') or '直接访问'),
                          html.escape(((r.get('device') or '') + '/' + (r.get('browser') or '')).strip(' /')),
                          html.escape(r.get('ip') or ''),
                          html.escape(r.get('time') or ''),
                          html.escape((r.get('stamp') or '').replace('sodayu · ', '') or '-'),
                          human_size(r.get('size', 0)),
                          k, uid_s, uid_s))
    body = (RECORDS_TPL
            .replace('__COUNT1__', str(len(records)))
            .replace('__COUNT2__', str(len(dlrecords)))
            .replace('__KEY__', k)
            .replace('__Q__', html.escape(q, quote=True))
            .replace('__RISK__', _risk_card_html(token, cfg))
            .replace('__FORENSIC__', _forensic_card_html(cfg))
            .replace('__DLROWS__', ''.join(dlrows) or
                     '<tr><td colspan="10" class="empty">还没有下载记录。</td></tr>')
            .replace('__ROWS__', ''.join(rows) or
                     '<tr><td colspan="10" class="empty">还没有打标记录。</td></tr>'))
    return page('记录', body)


# ---------- 食堂订单同步统计（统一识别/标记/溯源） ----------
def _plate_label(n):
    """餐牌号显示：1 -> Aa001。"""
    try:
        n = int(n)
    except (TypeError, ValueError):
        return str(n or '—')
    return 'Aa%03d' % n if n < 1000 else 'Aa%d' % n


def _norm_plate(s):
    """把领取码文本归一化成数字餐牌号（Aa001 / aa1 / 001 / Aa1 都归到 1）。"""
    m = re.search(r'(\d+)', str(s or ''))
    return int(m.group(1)) if m else None


def _order_risk(pn, picked_rec, profiles, cfg):
    """按餐牌号聚合风控状态，供订单表实时显示违规 / 疑似标记。
    返回 (level, badge_html, flags_text)；level: normal / suspect / yellow / red。"""
    flags = []
    card = ''
    strikes = 0
    detail = ''
    try:
        max_strikes = int(cfg.get('risk_max_strikes', RISK_DEFAULTS['risk_max_strikes']))
    except (TypeError, ValueError):
        max_strikes = RISK_DEFAULTS['risk_max_strikes']

    def addf(f):
        f = str(f or '')
        if f and f not in flags:
            flags.append(f)

    # 1) 领餐时落盘的风控快照
    if picked_rec:
        rk = picked_rec.get('risk') or {}
        rc = str(rk.get('card') or '')
        if rc == 'red':
            card = 'red'
        elif rc == 'yellow' and card != 'red':
            card = 'yellow'
        for f in (rk.get('flags') or []):
            addf(f)

    # 2) 实时风控档案：code 档案按餐牌号归一化匹配；ip 档案看是否关联此餐牌号
    if pn is not None:
        for k, p in (profiles or {}).items():
            if not isinstance(p, dict):
                continue
            kind = p.get('kind') or (k.split(':', 1)[0] if ':' in k else '')
            if kind == 'code':
                pkey = p.get('key') or (k.split(':', 1)[1] if ':' in k else '')
                if _norm_plate(pkey) != pn:
                    continue
                pc = str(p.get('card') or '')
                if pc == 'red':
                    card = 'red'
                elif pc == 'yellow' and card != 'red':
                    card = 'yellow'
                strikes = max(strikes, int(p.get('strikes') or 0))
                for f in (p.get('last_flags') or []):
                    addf(f)
                his = p.get('history') or []
                if his:
                    h = his[-1]
                    detail = '%s %s' % (h.get('type', ''), h.get('detail', ''))
            elif kind == 'ip':
                if any(_norm_plate(c) == pn for c in (p.get('codes') or [])):
                    for f in (p.get('last_flags') or []):
                        if '嫌疑' in str(f):
                            addf(f)
                    if str(p.get('card') or '') == 'red' and card != 'red':
                        card = 'red'
                        detail = '关联设备/网络被锁定'

    has_viol = any(('违规' in f) or ('扩散' in f and '使用' not in f) for f in flags)
    has_susp = any('嫌疑' in f for f in flags)
    if card == 'red' or strikes >= max_strikes:
        level = 'red'
    elif card == 'yellow' or has_viol or strikes > 0:
        level = 'yellow'
    elif has_susp:
        level = 'suspect'
    else:
        level = 'normal'

    if level == 'red':
        badge = '<span class="rk rk-red">⛔ 黑名单</span>'
    elif level == 'yellow':
        badge = '<span class="rk rk-yellow">⚠️ %s</span>' % ('黄牌' if card == 'yellow' else '违规')
    elif level == 'suspect':
        badge = '<span class="rk rk-suspect">🔍 疑似用户</span>'
    else:
        badge = '<span class="rk rk-normal">✅ 正常</span>'
    if strikes:
        badge += '<span class="rk-n">%d次</span>' % strikes
    if flags:
        tip = detail or '、'.join(flags)
        badge += '<div class="rk-flags" title="%s">%s</div>' % (
            html.escape(tip, quote=True), html.escape(' · '.join(flags[:3])))
    return level, badge, '、'.join(flags)


def render_canteen_orders(cfg, force=False):
    key = quote(cfg.get('admin_token', ''), safe='')
    data = canteen_fetch_orders(force=force)
    orders = data.get('orders') or []
    dl = load_dl().get('records', [])
    try:
        profiles = load_risk().get('profiles') or {}
    except Exception:
        profiles = {}

    # 出餐口领餐记录：按归一化餐牌号聚合（同一号可能多次领，取最新）
    picked = {}
    for r in dl:
        pn = _norm_plate(r.get('code'))
        if pn is None:
            continue
        if pn not in picked or str(r.get('time', '')) > str(picked[pn].get('time', '')):
            picked[pn] = r

    # 统计
    total = len(orders)
    pending = sum(1 for o in orders if o.get('status') == '待核对')
    issued = sum(1 for o in orders if o.get('status') not in ('待核对', '已驳回'))
    total_cents = sum(int(o.get('total_cents') or 0) for o in orders)
    picked_n = 0
    risk_stat = {'red': 0, 'yellow': 0, 'suspect': 0}

    rows = []
    for o in sorted(orders, key=lambda x: x.get('created_at') or '', reverse=True):
        pn = o.get('plate_no')
        picked_rec = picked.get(_norm_plate(pn)) if pn is not None else None
        if not picked_rec and o.get('picked_at'):
            # 食堂侧已核销但出餐口本地记录缺失（重装/换机）：以食堂回写为准
            picked_rec = {'uid': o.get('picked_uid') or '—',
                          'time': str(o.get('picked_at') or ''),
                          'acct': o.get('picked_acct') or {'qq': o.get('qq') or ''},
                          'code': _plate_label(pn), 'from': 'canteen'}
        if picked_rec:
            picked_n += 1
        plate = _plate_label(pn)
        status = str(o.get('status') or '待核对')
        status_bucket = ('待核对' if status == '待核对' else
                         '已驳回' if status == '已驳回' else '已发放')
        st_cls = ('st-pending' if status == '待核对' else
                  'st-issued' if status not in ('已驳回',) else 'st-reject')
        if picked_rec:
            ac = picked_rec.get('acct') or {}
            acct_bits = []
            if ac.get('nickname'):
                acct_bits.append(ac['nickname'])
            if ac.get('qq') and ac.get('qq') != str(o.get('qq') or ''):
                acct_bits.append(ac['qq'])
            same_qq = bool(ac.get('qq')) and str(ac.get('qq')) == str(o.get('qq') or '')
            acct_show = (' · 👤' + '／'.join(acct_bits) +
                         ('✓' if same_qq else '') if acct_bits else '')
            pick = ('<span class="pk-yes">✅ 已领</span>'
                    '<div class="pk-meta">UID %s · %s%s</div>' % (
                        html.escape(str(picked_rec.get('uid', ''))),
                        html.escape(str(picked_rec.get('time', ''))[5:16]),
                        html.escape(acct_show)))
        else:
            pick = '<span class="pk-no">⏳ 未领</span>'
        books = '、'.join(str(b) for b in (o.get('book_ids') or [])) or '—'
        level, risk_badge, flags_text = _order_risk(pn, picked_rec, profiles, cfg)
        if level in risk_stat:
            risk_stat[level] += 1
        search_blob = '%s %s %s %s %s %s' % (
            plate, o.get('order_no') or '', o.get('nickname') or '',
            o.get('qq') or '', books, flags_text)
        search_blob = html.escape(search_blob.lower(), quote=True)
        rows.append(
            '<tr data-risk="%s" data-pick="%s" data-status="%s" data-search="%s">'
            '<td class="plate">%s</td>'
            '<td class="mono sm">%s</td>'
            '<td>%s</td><td class="mono sm">%s</td>'
            '<td>%s</td>'
            '<td class="sm">%s</td><td class="ctr">%s</td>'
            '<td class="ctr">¥%.2f</td>'
            '<td class="ctr"><span class="st %s">%s</span></td>'
            '<td class="ctr">%s</td>'
            '<td class="mono sm">%s</td></tr>' % (
                level, 'yes' if picked_rec else 'no',
                html.escape(status_bucket, quote=True), search_blob,
                html.escape(plate),
                html.escape(str(o.get('order_no') or '')),
                html.escape(str(o.get('nickname') or '—')),
                html.escape(str(o.get('qq') or '—')),
                risk_badge,
                html.escape(books),
                html.escape(str(o.get('item_count') or 0)),
                int(o.get('total_cents') or 0) / 100.0,
                st_cls, html.escape(status),
                pick,
                html.escape(str(o.get('created_at') or '')[5:16])))

    err_bar = ''
    if not data.get('ok'):
        err_bar = ('<div class="oc-err">⚠️ 读取食堂账本失败：%s'
                   '<a href="/orders?key=%s&amp;refresh=1">重试</a></div>' % (
                       html.escape(data.get('error') or '未知错误'), key))
    sync_time = datetime.now().strftime('%H:%M:%S')

    css = """
<style>
.oc-wrap{max-width:1180px;margin:0 auto;padding:0 14px 40px}
.oc-wrap .top{margin:0 -14px}
.oc-cards{display:grid;grid-template-columns:repeat(6,1fr);gap:10px;margin:18px 0}
.oc-card{background:#fff;border:1px solid #e3d9c6;border-radius:10px;padding:14px 12px;
  box-shadow:0 2px 8px rgba(66,56,42,.06)}
.oc-card .n{font-size:1.9rem;font-weight:700;color:#2e5a7c;line-height:1}
.oc-card .l{font-size:.78rem;color:#8a7a60;margin-top:6px;letter-spacing:1px}
.oc-card.c2 .n{color:#d18a2e}.oc-card.c3 .n{color:#3a9d6e}.oc-card.c4 .n{color:#a63a32}
.oc-card.c5 .n{color:#c9402f}.oc-card.c6 .n{color:#c9851f}
.oc-bar{display:flex;align-items:center;gap:10px;margin:6px 0 14px;flex-wrap:wrap}
.oc-bar .t{font-size:.82rem;color:#8a7a60}
.oc-bar a{font-size:.82rem;background:#3c5a6e;color:#fff;padding:6px 14px;border-radius:6px;
  text-decoration:none}
.oc-bar a:hover{background:#2e5a7c}
.oc-err{background:#fff2f0;border:1px solid #f0c4bd;color:#a63a32;padding:10px 14px;
  border-radius:8px;margin-bottom:14px;font-size:.86rem}
.oc-err a{margin-left:10px;color:#a63a32;font-weight:700}
.oc-tbl{width:100%%;border-collapse:collapse;background:#fff;border-radius:10px;overflow:hidden;
  box-shadow:0 2px 12px rgba(66,56,42,.08);font-size:.82rem}
.oc-tbl th{background:#f3ede0;color:#6e5f48;font-weight:700;padding:11px 10px;text-align:left;
  white-space:nowrap;border-bottom:2px solid #e3d9c6}
.oc-tbl td{padding:10px;border-bottom:1px solid #f0e9da;vertical-align:middle}
.oc-tbl tr:hover td{background:#faf6ec}
.oc-tbl .sm{font-size:.74rem}.oc-tbl .ctr{text-align:center}
.oc-tbl .plate{font-weight:700;color:#2e5a7c;font-size:.95rem;white-space:nowrap}
.st{display:inline-block;padding:2px 9px;border-radius:20px;font-size:.72rem;white-space:nowrap}
.st-pending{background:#fff4e0;color:#c9831f}.st-issued{background:#e6f6ee;color:#2e8f60}
.st-reject{background:#fdeaea;color:#b5453d}
.pk-yes{color:#2e8f60;font-weight:700;font-size:.78rem;white-space:nowrap}
.pk-no{color:#b0a080;font-size:.78rem;white-space:nowrap}
.pk-meta{font-size:.66rem;color:#9a8b72;margin-top:2px;white-space:nowrap}
.oc-empty{text-align:center;color:#9a8b72;padding:30px}
.oc-filter{display:flex;gap:8px;flex-wrap:wrap;align-items:center;background:#fff;
  border:1px solid #e3d9c6;border-radius:10px;padding:10px 12px;margin-bottom:10px}
.oc-filter input[type=text]{flex:1;min-width:190px;border:1px solid #d8cdb8;border-radius:6px;
  padding:7px 10px;font-size:.82rem;color:#4a4033;background:#fffdf8}
.oc-filter select{border:1px solid #d8cdb8;border-radius:6px;padding:7px 8px;
  font-size:.8rem;color:#5c4e3a;background:#fffdf8}
.oc-filter button{border:1px solid #d8cdb8;background:#f6efdf;color:#6e5f48;
  border-radius:6px;padding:7px 12px;font-size:.8rem;cursor:pointer}
.oc-filter button:hover{background:#eaddc3}
.oc-filter .auto{margin-left:auto;font-size:.78rem;color:#8a7a60;display:flex;
  align-items:center;gap:4px;white-space:nowrap;cursor:pointer}
.oc-riskbar{display:flex;align-items:center;gap:8px;flex-wrap:wrap;background:#fff8f4;
  border:1px solid #eecfc0;border-left:4px solid #c9402f;border-radius:8px;
  padding:9px 12px;margin-bottom:10px;font-size:.82rem;color:#7a5a48}
.oc-riskbar b{color:#a63a32}
.oc-riskbar a{color:#a63a32;font-weight:700;text-decoration:none;
  padding:3px 9px;border:1px solid #e6b7a8;border-radius:5px;background:#fff;margin-left:6px}
.oc-riskbar a:hover{background:#a63a32;color:#fff}
.oc-count{font-size:.78rem;color:#8a7a60;margin:0 0 8px}
.rk{display:inline-block;padding:2px 8px;border-radius:20px;font-size:.72rem;
  white-space:nowrap;font-weight:700}
.rk-red{background:#fdeaea;color:#b5392f}
.rk-yellow{background:#fff4dd;color:#b06a13}
.rk-suspect{background:#fff0e2;color:#b5651d}
.rk-normal{background:#eef6ef;color:#3a8b5e}
.rk-n{margin-left:4px;font-size:.66rem;color:#a63a32;font-weight:700}
.rk-flags{font-size:.64rem;color:#a0896c;margin-top:3px;max-width:190px;
  overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
@media(max-width:760px){
  .oc-cards{grid-template-columns:repeat(3,1fr)}
  .oc-scroll{overflow-x:auto}
  .oc-tbl{min-width:1080px}
  .oc-filter .auto{margin-left:0}
}
</style>"""

    if risk_stat['red'] or risk_stat['yellow'] or risk_stat['suspect']:
        parts = []
        if risk_stat['red']:
            parts.append('⛔ 黑名单 <b>%d</b>' % risk_stat['red'])
        if risk_stat['yellow']:
            parts.append('⚠️ 违规/黄牌 <b>%d</b>' % risk_stat['yellow'])
        if risk_stat['suspect']:
            parts.append('🔍 疑似用户 <b>%d</b>' % risk_stat['suspect'])
        risk_html = ('<div class="oc-riskbar">🛡 <b>实时风控监控</b>：%s'
                     '<a href="javascript:;" onclick="ocQuick(\'bad\')">只看违规/疑似</a>'
                     '<a href="javascript:;" onclick="ocQuick(\'red\')">只看黑名单</a></div>'
                     % ' · '.join(parts))
    else:
        risk_html = ('<div class="oc-riskbar" style="border-left-color:#3a9d6e">'
                     '🛡 <b>实时风控监控</b>：✅ 当前订单暂无违规或疑似标记</div>')

    body = (nav_for(cfg, key) +
            '<div class="oc-wrap">'
            '<div class="oc-cards">'
            '<div class="oc-card"><div class="n">%d</div><div class="l">全部订单</div></div>'
            '<div class="oc-card c2"><div class="n">%d</div><div class="l">待核对</div></div>'
            '<div class="oc-card c3"><div class="n">%d</div><div class="l">已发放</div></div>'
            '<div class="oc-card c4"><div class="n">%d</div><div class="l">已领餐</div></div>'
            '<div class="oc-card c5"><div class="n">%d</div><div class="l">违规/黄牌</div></div>'
            '<div class="oc-card c6"><div class="n">%d</div><div class="l">疑似用户</div></div>'
            '</div>'
            '<div class="oc-bar"><span class="t">同步时间 %s · 金额合计 ¥%.2f</span>'
            '<a href="/orders?key=%s&amp;refresh=1">🔄 立即刷新</a>'
            '<a href="%s/admin.html?sharecode=%s" target="_blank" rel="noopener">🏠 回食堂后台</a></div>'
            '%s%s'
            '<div class="oc-filter">'
            '<input type="text" id="fq" placeholder="🔎 搜昵称 / QQ / 餐牌号 / 单号" oninput="ocFilter()">'
            '<select id="frisk" onchange="ocFilter()">'
            '<option value="">风控：全部</option>'
            '<option value="red">⛔ 黑名单</option>'
            '<option value="yellow">⚠️ 违规/黄牌</option>'
            '<option value="suspect">🔍 疑似用户</option>'
            '<option value="bad">🚨 违规+疑似</option>'
            '<option value="normal">✅ 正常</option>'
            '</select>'
            '<select id="fpick" onchange="ocFilter()">'
            '<option value="">领餐：全部</option>'
            '<option value="yes">✅ 已领</option>'
            '<option value="no">⏳ 未领</option>'
            '</select>'
            '<select id="fstatus" onchange="ocFilter()">'
            '<option value="">状态：全部</option>'
            '<option value="待核对">待核对</option>'
            '<option value="已发放">已发放</option>'
            '<option value="已驳回">已驳回</option>'
            '</select>'
            '<button type="button" onclick="ocReset()">清除筛选</button>'
            '<label class="auto"><input type="checkbox" id="ocAuto" onchange="ocAutoToggle()"> 自动刷新30秒</label>'
            '</div>'
            '<div class="oc-count" id="ocCount"></div>'
            '<div class="oc-scroll"><table class="oc-tbl"><thead><tr>'
            '<th>餐牌号</th><th>单号</th><th>昵称</th><th>QQ</th><th>风控标记</th><th>书目</th><th>份数</th>'
            '<th>金额</th><th>订单状态</th><th>领餐情况</th><th>下单时间</th>'
            '</tr></thead><tbody id="ocBody">%s</tbody></table></div>'
            '</div>'
            '<script>'
            'function ocFilter(){'
            'var q=(document.getElementById("fq").value||"").toLowerCase().trim();'
            'var r=document.getElementById("frisk").value;'
            'var p=document.getElementById("fpick").value;'
            'var s=document.getElementById("fstatus").value;'
            'var n=0;var trs=document.querySelectorAll("#ocBody tr");'
            'for(var i=0;i<trs.length;i++){var tr=trs[i];var ok=true;'
            'if(q&&(tr.getAttribute("data-search")||"").indexOf(q)<0)ok=false;'
            'if(r){var lv=tr.getAttribute("data-risk")||"normal";'
            'if(r==="bad"){if(lv==="normal")ok=false;}else if(lv!==r)ok=false;}'
            'if(p&&tr.getAttribute("data-pick")!==p)ok=false;'
            'if(s&&tr.getAttribute("data-status")!==s)ok=false;'
            'tr.style.display=ok?"":"none";if(ok)n++;}'
            'document.getElementById("ocCount").textContent="显示 "+n+" / "+trs.length+" 条订单";'
            'try{sessionStorage.setItem("ocF",JSON.stringify({q:q,r:r,p:p,s:s}));}catch(e){}'
            '}'
            'function ocReset(){document.getElementById("fq").value="";'
            'document.getElementById("frisk").value="";'
            'document.getElementById("fpick").value="";'
            'document.getElementById("fstatus").value="";ocFilter();}'
            'function ocQuick(v){document.getElementById("frisk").value=v;ocFilter();'
            'document.getElementById("fq").scrollIntoView({behavior:"smooth",block:"center"});}'
            'var ocTimer=null;'
            'function ocAutoToggle(){'
            'if(document.getElementById("ocAuto").checked){'
            'ocTimer=setInterval(function(){location.reload();},30000);'
            '}else{if(ocTimer)clearInterval(ocTimer);ocTimer=null;}'
            'try{sessionStorage.setItem("ocAuto",document.getElementById("ocAuto").checked?"1":"0");}catch(e){}'
            '}'
            'try{var f=JSON.parse(sessionStorage.getItem("ocF")||"{}");'
            'document.getElementById("fq").value=f.q||"";'
            'document.getElementById("frisk").value=f.r||"";'
            'document.getElementById("fpick").value=f.p||"";'
            'document.getElementById("fstatus").value=f.s||"";'
            'document.getElementById("ocAuto").checked=sessionStorage.getItem("ocAuto")==="1";'
            '}catch(e){}'
            'ocFilter();if(document.getElementById("ocAuto").checked)ocAutoToggle();'
            '</script>'
            ) % (
                total, pending, issued, picked_n,
                risk_stat['yellow'], risk_stat['suspect'],
                sync_time, total_cents / 100.0, key,
                CANTEEN_BASE.rstrip('/'), CANTEEN_SHARE, err_bar, risk_html,
                ''.join(rows) or
                '<tr><td colspan="11" class="oc-empty">食堂暂无订单记录 🍽</td></tr>')
    return page('食堂订单', body, extra_css=css)


# ---------- Handler ----------
class Handler(BaseHTTPRequestHandler):
    server_version = 'SodaBookStamp/2.0'
    protocol_version = 'HTTP/1.1'

    def log_message(self, fmt, *args):
        print('[%s] %s' % (datetime.now().strftime('%H:%M:%S'), fmt % args))

    def _send(self, code, body, ctype='text/html; charset=utf-8', extra=None):
        if isinstance(body, str):
            body = body.encode('utf-8')
        self.send_response(code)
        self.send_header('Content-Type', ctype)
        self.send_header('Content-Length', str(len(body)))
        self.send_header('Cache-Control', 'no-store')
        self.send_header('X-Content-Type-Options', 'nosniff')
        for k, v in (extra or {}).items():
            self.send_header(k, str(v))
        self.end_headers()
        try:
            self.wfile.write(body)
        except (BrokenPipeError, ConnectionResetError):
            pass

    def _acct_cookie(self, tok=None):
        """双向 SSO 共享 Cookie：食堂与出餐口同在 *.app.workbuddy.host 下，
        种父域 Cookie 两端都能收到——一边登录、两边都是登录态。
        只在 Host 是 workbuddy 网关域时才带 Domain（本地测试不带，避免浏览器拒收）。"""
        host = (self.headers.get('Host') or '').lower()
        if tok:
            c = 'soda_acct=%s; Path=/; Max-Age=604800; Secure; SameSite=Lax' % tok
            if host.endswith('.app.workbuddy.host'):
                c += '; Domain=app.workbuddy.host'
        else:
            c = 'soda_acct=; Path=/; Max-Age=0; Secure; SameSite=Lax'
            if host.endswith('.app.workbuddy.host'):
                c += '; Domain=app.workbuddy.host'
        return {'Set-Cookie': c}

    def _send_file(self, path, outname):
        ctype = 'application/epub+zip' if path.endswith('.epub') else 'text/plain; charset=utf-8'
        self.send_response(200)
        self.send_header('Content-Type', ctype)
        self.send_header('Content-Disposition', "attachment; filename*=UTF-8''" + quote(outname))
        self.send_header('Content-Length', str(os.path.getsize(path)))
        self.send_header('Cache-Control', 'no-store')
        self.send_header('X-Content-Type-Options', 'nosniff')
        self.end_headers()
        try:
            with open(path, 'rb') as f:
                while True:
                    chunk = f.read(1 << 20)
                    if not chunk:
                        break
                    self.wfile.write(chunk)
        except (BrokenPipeError, ConnectionResetError):
            pass

    def _qs(self):
        u = urlparse(self.path)
        return u.path, parse_qs(u.query, keep_blank_values=True)

    def _q(self, qs, name, default=''):
        return (qs.get(name, [default])[0] or '')

    def do_GET(self):
        path, qs = self._qs()
        cfg = self.server.config
        if path in ('/', '/index.html'):
            os.makedirs(FILES_DIR, exist_ok=True)
            clean_old_files()
            self._send(200, render_portal(cfg, self._q(qs, 'sharecode')))
        elif path in ('/guide', '/guide.html'):
            # 领餐教程：常设入口，免领取密码、免后台口令，点开即读
            fp = os.path.join(BASE, 'guide.html')
            try:
                with open(fp, 'rb') as f:
                    data = f.read()
            except OSError:
                self._send(404, 'Not found')
                return
            self._send(200, data.decode('utf-8'))
        elif path == '/download':
            self._send(405, render_dl_error('请从出餐口页面点击领取按钮。'))
        elif path == '/tool':
            key = self._q(qs, 'key')
            if not auth_ok(key, cfg):
                self._send(403, render_login())
                return
            os.makedirs(FILES_DIR, exist_ok=True)
            clean_old_files()
            self._send(200, render_tool_index(cfg, key))
        elif path == '/menu':
            key = self._q(qs, 'key')
            if not auth_ok(key, cfg):
                self._send(403, render_login())
                return
            self._send(200, render_menu_editor(cfg, key))
        elif path == '/trace':
            key = self._q(qs, 'key')
            if not auth_ok(key, cfg):
                self._send(403, render_login())
                return
            self._send(200, render_trace_form(cfg, key))
        elif path == '/dlpass':
            key = self._q(qs, 'key')
            if not auth_ok(key, cfg):
                self._send(403, render_login())
                return
            self._send(200, render_dlpass(cfg, key, '✅ 已保存' if self._q(qs, 'ok') else ''))
        elif path == '/api/dlpass':
            key = self._q(qs, 'key')
            if not auth_ok(key, cfg):
                self._send(403, json.dumps({'ok': False, 'error': 'forbidden'}),
                           'application/json; charset=utf-8')
                return
            self._send(200, json.dumps({
                'ok': True,
                'default': str(cfg.get('download_password') or ''),
                'books': load_book_pw().get('books') or {},
            }, ensure_ascii=False), 'application/json; charset=utf-8')
        elif path == '/records':
            self.records(self._q(qs, 'key'), self._q(qs, 'q'))
        elif path == '/orders':
            key = self._q(qs, 'key')
            if not auth_ok(key, cfg):
                self._send(403, render_login())
                return
            self._send(200, render_canteen_orders(cfg, force=('refresh' in qs)))
        elif path == '/file':
            self.serve_file(self._q(qs, 'token'))
        elif path == '/api/export':
            self.export(self._q(qs, 'key'), self._q(qs, 'fmt', 'csv'))
        elif path == '/api/delete':
            self.delete_record(self._q(qs, 'key'), self._q(qs, 'uid'))
        elif path == '/api/dldelete':
            self.delete_dl(self._q(qs, 'key'), self._q(qs, 'uid'))
        elif path == '/publish':
            self.publish(self._q(qs, 'key'), self._q(qs, 'uid'))
        elif path == '/unpublish':
            self.unpublish(self._q(qs, 'key'), self._q(qs, 'uid'))
        elif path == '/api/gate':
            # 出餐口营业门：实时读食堂营业状态（前端据此显示打烊/口令门）
            st = canteen_gate_status(force=('refresh' in qs))
            self._send(200, json.dumps({'ok': True, **st}, ensure_ascii=False),
                       'application/json; charset=utf-8')
        elif path == '/api/beacon':
            # 回连信标：EPUB 里的隐藏远程图片，联网阅读器打开时触发（尽力而为）
            try:
                uid = int(self._q(qs, 'uid', '0') or 0)
            except ValueError:
                uid = 0
            if uid and G is not None:
                try:
                    ip, _xf = get_client_ip(self.headers, self.client_address)
                    G.log_beacon(uid, ip, self.headers.get('User-Agent', '')[:240])
                except Exception:
                    pass
            gif = (b'GIF89a\x01\x00\x01\x00\x80\x00\x00\x00\x00\x00\xff\xff\xff'
                   b'!\xf9\x04\x01\x00\x00\x00\x00,\x00\x00\x00\x00\x01\x00\x01\x00'
                   b'\x00\x02\x02D\x01\x00;')
            self.send_response(200)
            self.send_header('Content-Type', 'image/gif')
            self.send_header('Cache-Control', 'no-store')
            self.send_header('Content-Length', str(len(gif)))
            self.end_headers()
            self.wfile.write(gif)
        elif path == '/health':
            self._send(200, json.dumps({'ok': True, 'service': 'soda-book-stamp',
                                        'stamped': len(load_rec().get('records', [])),
                                        'downloads': len(load_dl().get('records', []))},
                                       ensure_ascii=False), 'application/json; charset=utf-8')
        elif path == '/fish.jpg':
            fp = os.path.join(BASE, 'fish_entry.jpg')
            try:
                with open(fp, 'rb') as f:
                    data = f.read()
                self.send_response(200)
                self.send_header('Content-Type', 'image/jpeg')
                self.send_header('Cache-Control', 'public, max-age=86400')
                self.send_header('Content-Length', str(len(data)))
                self.end_headers()
                self.wfile.write(data)
            except OSError:
                self.send_response(404)
                self.send_header('Content-Length', '0')
                self.end_headers()
        elif path in ('/api/copy', '/api/my/table', '/api/admin/copy',
                      '/api/admin/ledger', '/api/admin/wish',
                      '/api/admin/accounts', '/api/admin/logs'):
            # 只读透传：文案表 / 我的餐桌 / 经营台账 / 备菜队列 / 账号风控 / 留痕
            d = canteen_get_proxy(path, qs)
            self._send(200, json.dumps(d, ensure_ascii=False), 'application/json; charset=utf-8')
        elif path == '/favicon.ico':
            self.send_response(204)
            self.send_header('Content-Length', '0')
            self.end_headers()
        else:
            self._send(404, 'Not found')

    def do_POST(self):
        path, qs = self._qs()
        cfg = self.server.config
        if path == '/api/gate/verify':
            # 口令代理校验：转给食堂服务端，口令不落出餐口
            try:
                n = int(self.headers.get('Content-Length') or 0)
                b = json.loads(self.rfile.read(n).decode('utf-8')) if n else {}
            except Exception:
                b = {}
            st = canteen_gate_status()
            if not st['open']:
                self._send(200, json.dumps({'ok': False, 'closed': True,
                                            'error': '食堂已打烊，现在不开放领餐哦～',
                                            'next_open': st.get('next_open', '')},
                                           ensure_ascii=False), 'application/json; charset=utf-8')
                return
            ok = canteen_verify_pass(b.get('open_pass', ''))
            self._send(200, json.dumps({'ok': ok} if ok else
                                       {'ok': False, 'error': '口令不对，再想想～'},
                                       ensure_ascii=False), 'application/json; charset=utf-8')
        elif path in ('/api/auth/register', '/api/auth/login', '/api/auth/check',
                      '/api/auth/logout', '/api/owner/verify',
                      '/api/auth/otp/send', '/api/auth/otp/login',
                      '/api/auth/status', '/api/auth/pin/reset',
                      '/api/auth/pin/set', '/api/auth/nickname',
                      '/api/admin/copy', '/api/admin/wish', '/api/admin/accounts',
                      '/api/my/qpin', '/api/my/orders'):
            # 统一账号代理：请求原样转给食堂账号系统，账号两端互通、密码只存食堂
            try:
                n = int(self.headers.get('Content-Length') or 0)
                b = json.loads(self.rfile.read(n).decode('utf-8')) if n else {}
            except Exception:
                b = {}
            d = canteen_auth_proxy(path, b)
            # 双向 SSO：登录/注册成功 → 种父域共享 Cookie（食堂↔出餐口互通）；退出 → 清除
            ck = None
            if d.get('ok') and d.get('token'):
                ck = self._acct_cookie(d['token'])
            elif path == '/api/auth/logout':
                ck = self._acct_cookie(None)
            self._send(200, json.dumps(d, ensure_ascii=False),
                       'application/json; charset=utf-8', extra=ck)
        elif path == '/download':
            self.download()
        elif path == '/stamp':
            key = self._q(qs, 'key') or ''
            if not auth_ok(key, cfg):
                self._send(403, render_login())
                return
            self.stamp(key)
        elif path == '/trace':
            key = self._q(qs, 'key')
            if not auth_ok(key, cfg):
                self._send(403, render_login())
                return
            self.trace(key)
        elif path == '/menu/upload':
            key = self._q(qs, 'key')
            if not auth_ok(key, cfg):
                self._send(403, render_login())
                return
            self.menu_upload(key)
        elif path == '/menu/save':
            key = self._q(qs, 'key')
            if not auth_ok(key, cfg):
                self._send(403, render_login())
                return
            self.menu_save(key)
        elif path == '/menu/toggle':
            key = self._q(qs, 'key')
            if not auth_ok(key, cfg):
                self._send(403, render_login())
                return
            self.menu_toggle(key)
        elif path == '/menu/delete':
            key = self._q(qs, 'key')
            if not auth_ok(key, cfg):
                self._send(403, render_login())
                return
            self.menu_delete(key)
        elif path == '/menu/pwd':
            key = self._q(qs, 'key')
            if not auth_ok(key, cfg):
                self._send(403, render_login())
                return
            self.menu_pwd(key)
        elif path == '/dlpass/set':
            key = self._q(qs, 'key')
            if not auth_ok(key, cfg):
                self._send(403, render_login())
                return
            self.dlpass_set(key)
        elif path == '/dlpass/roll':
            key = self._q(qs, 'key')
            if not auth_ok(key, cfg):
                self._send(403, render_login())
                return
            self.dlpass_roll(key)
        elif path == '/api/unban':
            key = self._q(qs, 'key')
            if not auth_ok(key, cfg):
                self._send(403, render_login())
                return
            self.unban(key)
        else:
            self._send(404, 'Not found')

    def _read_upload(self):
        cfg = self.server.config
        try:
            length = int(self.headers.get('Content-Length', '0'))
        except ValueError:
            self._send(411, '需要 Content-Length')
            return None, None, None
        max_bytes = int(cfg.get('max_upload_mb', 300) or 300) * 1048576
        if length <= 0 or length > max_bytes:
            self._send(413, '文件过大（上限 %d MB）或为空' % cfg.get('max_upload_mb', 300))
            return None, None, None
        body = self.rfile.read(length)
        return parse_multipart(body, self.headers.get('Content-Type', ''))

    # —— 出餐口下载 ——
    def resolve_item(self, cfg, item_s):
        """返回 (source_path, title, ext) 或 None。"""
        if not item_s or item_s == 'default':
            sp = os.path.join(BASE, cfg.get('source', 'source.epub'))
            if not os.path.exists(sp):
                return None
            return sp, cfg.get('source_name', '不想了 1.0 （Reeden版）'), '.epub'
        try:
            uid = int(item_s)
        except ValueError:
            return None
        for it in load_menu().get('items', []):
            if it.get('uid') == uid and it.get('on', True):
                p = os.path.join(MENU_DIR, '%d_src%s' % (uid, it.get('ext', '.epub')))
                if os.path.exists(p):
                    return p, it.get('title', '未命名'), it.get('ext', '.epub')
                # 原件丢失时回退到已打标成品（同人同号）
                m = os.path.join(MENU_DIR, '%d%s' % (uid, it.get('ext', '.epub')))
                if os.path.exists(m):
                    return m, it.get('title', '未命名'), it.get('ext', '.epub')
        return None

    def download(self):
        cfg = self.server.config
        # 硬连通：食堂打烊时，出餐口不接受任何领餐请求（绕过前端也不行）
        st = canteen_gate_status()
        if not st['open']:
            tip = '食堂已打烊，现在不开放领餐哦～'
            if st.get('next_open'):
                tip += '下次开门：' + st['next_open'] + '（北京时间）'
            self._send(200, render_dl_error(tip))
            return
        try:
            length = int(self.headers.get('Content-Length', '0'))
        except ValueError:
            length = 0
        if length <= 0 or length > 65536:
            self._send(400, render_dl_error('请求无效'))
            return
        raw = self.rfile.read(length)
        if 'multipart/form-data' in (self.headers.get('Content-Type', '') or ''):
            # 门页 JS 用 FormData/XHR 提交（multipart）；兼容老式 urlencoded 表单
            fields, _files = parse_multipart(raw, self.headers.get('Content-Type', ''))
        else:
            fields = parse_form(raw)
        pw = fields.get('password', '')
        item_s = fields.get('item', 'default')
        resolved = self.resolve_item(cfg, item_s)
        if not resolved:
            self._send(404, render_dl_error('这道菜已经下架了，看看菜单里的其他菜吧。'))
            return
        source, title, ext = resolved
        code = re.sub(r'[\x00-\x1f\x7f]', '', fields.get('code', ''))[:40]
        ip, xf = get_client_ip(self.headers, self.client_address)
        ua = self.headers.get('User-Agent', '')[:240]
        ref = fields.get('ref', '')
        device, browser = detect_device(ua), detect_browser(ua)
        # —— 统一账号：识别领餐人（食堂账号系统为准，失败不阻断领餐）——
        acct = parse_acct(self.headers, fields)
        # —— 食堂订单核销：必须先在食堂下单并发放，才能在这里领 ——
        order, oerr = canteen_lookup_order(code)
        if not order:
            self._send(200, render_dl_error(oerr))
            return
        o_status = str(order.get('status') or '待核对')
        if o_status == '待核对':
            self._send(200, render_dl_error(
                '这张单还在食堂核对中，等店长发放后再来领哦～（餐牌号 %s）' % _plate_label(order.get('plate_no'))))
            return
        if o_status in ('已驳回', '已取消', '作废', '无效'):
            self._send(200, render_dl_error(
                '这张单在食堂是「%s」状态，不能领餐。有疑问请找店长核对。' % o_status))
            return
        o_qq = str(order.get('qq') or '').strip()
        a_qq = str(acct.get('qq') or '').strip()
        if o_qq:
            if not acct.get('verified'):
                self._send(200, render_dl_error(
                    '这张餐牌号绑定的是食堂账号 %s，请先用该账号登录再来领（食堂与出餐口共用同一个账号）。'
                    % (o_qq[:2] + '***' + o_qq[-2:] if len(o_qq) > 4 else o_qq)))
                return
            if a_qq != o_qq:
                self._send(200, render_dl_error(
                    '这张餐牌号是另一个食堂账号下的单，不能代领。请用下单的那个账号登录。'))
                return
        # 书目核对：订单点的书必须和这道菜一致（菜品没配书号时跳过，兼容老单）
        item_s = fields.get('item', 'default')
        item_rec = None
        if item_s and item_s != 'default':
            for it in load_menu().get('items', []):
                if str(it.get('uid')) == str(item_s):
                    item_rec = it
                    break
        allowed = item_book_codes(cfg, item_s, item_rec)
        o_books = [str(x) for x in (order.get('book_ids') or [])]
        if allowed and o_books and not (set(allowed) & set(o_books)):
            self._send(200, render_dl_error(
                '订单里的书和这道菜对不上（订单：%s）。请回食堂确认点的是哪一本。' % '、'.join(o_books[:4])))
            return
        # —— 领取密码：按订单里的书判（每本书一套密码），没单独设密码的书才回落到全店默认 ——
        allowed_pw = download_passwords(cfg, item_s, item_rec, order)
        if not any(key_ok(pw, p) for p in allowed_pw):
            print('  密码错误 IP=%s 餐牌号=%s 书目=%s' % (
                self.client_address[0], _plate_label(order.get('plate_no')), ','.join(o_books[:4])))
            self._send(403, render_pw_error())
            return
        print('  核销: 餐牌号=%s 订单=%s 状态=%s 账号=%s' % (
            _plate_label(order.get('plate_no')), order.get('order_no'), o_status, a_qq or '—'))
        print('  出餐: 菜品=%s 领取码=%s IP=%s %s/%s ref=%s%s' % (
            title[:30], code or '（未填）', ip, device, browser, ref[:40],
            ' 账号=%s' % (acct.get('qq') or acct.get('nickname') or '（未登录）')
            if (acct.get('qq') or acct.get('nickname')) else ''))
        # —— 二传风控：黄牌 / 黑名单 ——
        verdict, flags, pkey, msg = assess_risk(code, ip, device, browser, ref,
                                                ack=fields.get('ack', '') == '1', cfg=cfg)
        if verdict == 'black':
            self._send(403, json.dumps({'verdict': 'black', 'title': '已被列入黑名单',
                                        'message': msg}, ensure_ascii=False),
                       'application/json; charset=utf-8')
            return
        if verdict == 'yellow':
            self._send(200, json.dumps({'verdict': 'yellow', 'title': '黄牌警告',
                                        'message': msg, 'flags': flags}, ensure_ascii=False),
                       'application/json; charset=utf-8')
            return
        fd, tmp = tempfile.mkstemp(suffix=ext, prefix='dl_', dir=BASE)
        os.close(fd)
        # 文件名标注 Kindle 版时跳过远程信标（远程资源是转换器的红线），指纹层照常
        beacon_url = build_beacon_url(self.headers, parse_qs(urlparse(self.path).query))
        if beacon_url and re.search(r'kindle', title or '', re.I):
            beacon_url = None
        try:
            meta = stamp_one(source, tmp,
                             {'label': cfg.get('label', LABEL),
                              'every': int(cfg.get('every', 2)),
                              'visible': True, 'sign': ext == '.epub', 'ext': ext,
                              'code': code, 'device': device, 'ip': ip,
                              'book': title,
                              'beacon_url': beacon_url,
                              'guard_every': int(cfg.get('guard_every', GUARD_EVERY))})
            safe_code = re.sub(r'[\\/:*?"<>|\s]+', '_', code)[:20] if code else ''
            outname = '【YU】%s%s' % (title[:60], ext)
            register_download(meta['uid'], {
                'code': code, 'ref': ref[:200], 'ref_label': ref_label(ref),
                'item': title, 'ip': ip, 'ip_forward': xf, 'ua': ua,
                'device': device, 'browser': browser,
                'acct': acct,
                'order_no': str(order.get('order_no') or ''),
                'plate': _plate_label(order.get('plate_no')),
                'ts': meta['ts'], 'sha': meta['sha'], 'size': meta['size'],
                'outname': outname, 'source': title,
                'label': meta['label'], 'every': meta['every'],
                'stamp': meta['stamp'], 'mark_len': meta['mark_len'], 'sig': meta.get('sig'),
                'guard': meta.get('guard'),
                'risk': {'card': ('yellow' if verdict in ('ok-ack',) else ''),
                         'ack': verdict == 'ok-ack', 'flags': flags, 'profile': pkey},
            })
            print('  已出餐 UID=%d 菜品=%s 领取码=%s IP=%s' % (
                meta['uid'], title[:30], code or '（未填）', ip))
            # 回写食堂：订单 → 已完成（读者「我的餐桌」立刻看到已取餐）
            mk = canteen_mark_picked(order, meta['uid'], acct)
            if not mk.get('ok'):
                print('  [warn] 食堂核销回写失败：%s' % (mk.get('error') or ''))
            self._send_file(tmp, outname)
        except Exception as e:
            import traceback
            traceback.print_exc()
            self._send(500, render_dl_error('打标出错：%s' % e))
        finally:
            try:
                os.remove(tmp)
            except OSError:
                pass

    # —— 工具台打标 ——
    def stamp(self, key):
        cfg = self.server.config
        fields, files = self._read_upload()
        if files is None:
            return
        if 'file' not in files:
            self._send(400, '未收到文件')
            return
        filename, data = files['file']
        ext = os.path.splitext(filename)[1].lower()
        if ext not in ('.epub', '.txt', '.md'):
            self._send(400, '仅支持 .epub / .txt / .md，收到的是 %s' % (ext or '(无后缀)'))
            return
        label = re.sub(r'[\x00-\x1f\x7f]', '', fields.get('label', ''))[:40] or cfg.get('label', LABEL)
        note = re.sub(r'[\x00-\x1f\x7f]', '', fields.get('note', ''))[:80]
        try:
            every = max(1, min(16, int(fields.get('every', '2') or 2)))
        except ValueError:
            every = 2
        visible = fields.get('visible', '1') == '1'
        sign = fields.get('sign', '1') == '1'

        os.makedirs(FILES_DIR, exist_ok=True)
        clean_old_files()
        token = secrets.token_hex(12)
        fd, up = tempfile.mkstemp(suffix=ext, prefix='up_', dir=BASE)
        try:
            os.write(fd, data)
            os.close(fd)
            # 保留原始上传件（供"发放到出餐口"后按人重新打标）
            src_copy = os.path.join(FILES_DIR, token + '_src' + ext)
            with open(src_copy, 'wb') as sf:
                sf.write(data)
            if ext == '.epub':
                try:
                    zipfile.ZipFile(up).testzip()
                except zipfile.BadZipFile:
                    os.remove(up)
                    self._send(400, '这不是有效的 EPUB 文件（无法解压）。请检查文件是否完整。')
                    return
            out_path = os.path.join(FILES_DIR, token + ext)
            book_title, book_author = guess_book_info(up, filename)
            ip, _xf = get_client_ip(self.headers, self.client_address)
            # 文件名标注 Kindle 版时跳过远程信标（远程资源是转换器的红线），指纹层照常
            beacon_url = build_beacon_url(self.headers, parse_qs(urlparse(self.path).query))
            if beacon_url and re.search(r'kindle', filename or '', re.I):
                beacon_url = None
            meta = stamp_one(up, out_path,
                             {'label': label, 'every': every, 'visible': visible,
                              'sign': sign, 'ext': ext,
                              'ip': ip, 'book': book_title,
                              'beacon_url': beacon_url,
                              'guard_every': int(cfg.get('guard_every', GUARD_EVERY))})
            outname = '【YU】%s%s' % (os.path.splitext(filename)[0][:60], ext)
            meta.update({'filename': filename, 'outname': outname, 'note': note,
                         'token': token, 'ip': ip,
                         'book_title': book_title, 'book_author': book_author})
            rec = register_stamp(meta['uid'], meta)
            print('  已打标 UID=%d 文件=%s 备注=%s IP=%s' % (rec['uid'], filename, note or '—', ip))
            self._send(200, render_result(rec, cfg, key))
        except Exception as e:
            import traceback
            traceback.print_exc()
            self._send(500, '打标失败: %s' % html.escape(str(e)))
        finally:
            if os.path.exists(up):
                os.remove(up)

    def serve_file(self, token):
        if not token or not re.fullmatch(r'[0-9a-f]{24}', token):
            self._send(400, 'token 无效')
            return
        rec = next((r for r in load_rec().get('records', []) if r.get('token') == token), None)
        p = find_file(rec) if rec else None
        if not p:
            self._send(404, '文件不存在或已过期（24 小时）。请重新打标。')
            return
        self._send_file(p, rec.get('outname') or os.path.basename(p))

    def trace(self, key):
        cfg = self.server.config
        fields, files = self._read_upload()
        if files is None:
            return
        if 'file' not in files:
            self._send(400, '未收到文件')
            return
        filename, data = files['file']
        ext = os.path.splitext(filename)[1].lower()
        if ext not in ('.epub', '.txt', '.md'):
            self._send(400, '仅支持 .epub / .txt / .md')
            return
        fd, tmp = tempfile.mkstemp(suffix=ext, prefix='trace_', dir=BASE)
        try:
            os.write(fd, data)
            os.close(fd)
            result = trace_file(tmp, filename)
            self._send(200, render_trace_result(result, cfg, key))
        except Exception as e:
            self._send(500, '溯源失败: %s' % html.escape(str(e)))
        finally:
            if os.path.exists(tmp):
                os.remove(tmp)

    def _filter(self, records, q):
        if not q:
            return records
        ql = q.lower()
        return [r for r in records
                if ql in str(r.get('uid', '')).lower()
                or ql in (r.get('filename') or '').lower()
                or ql in (r.get('code') or '').lower()
                or ql in (r.get('note') or '').lower()
                or ql in (r.get('ip') or '').lower()
                or ql in (r.get('label') or '').lower()]

    def records(self, key, q):
        cfg = self.server.config
        if not auth_ok(key, cfg):
            self._send(403, render_login())
            return
        records = self._filter(load_rec().get('records', []), q)
        dlrecords = self._filter(load_dl().get('records', []), q)
        self._send(200, render_records(records, dlrecords, cfg, q))

    def export(self, key, fmt):
        cfg = self.server.config
        if not auth_ok(key, cfg):
            self._send(403, render_login())
            return
        if fmt == 'json':
            body = json.dumps({'stamps': load_rec().get('records', []),
                               'downloads': load_dl().get('records', [])},
                              ensure_ascii=False, indent=2)
            self._send(200, body, 'application/json; charset=utf-8',
                       {'Content-Disposition': "attachment; filename*=UTF-8''" + quote('打标与下载记录.json')})
            return
        if fmt == 'dl':
            records = load_dl().get('records', [])
            cols = [('uid', 'UID'), ('code', '领取码'), ('ref_label', '来源'), ('device', '设备'),
                    ('browser', '浏览器'), ('ip', 'IP'), ('time', '时间'), ('outname', '文件名'),
                    ('stamp', '可见戳'), ('size', '字节'), ('sha', '哈希')]
            fname = '下载记录.csv'
        else:
            records = load_rec().get('records', [])
            cols = [('uid', 'UID'), ('filename', '原文件名'), ('outname', '输出文件名'),
                    ('note', '备注'), ('size', '字节'), ('label', '标记号'), ('every', '密度'),
                    ('visible_stamp', '可见戳'), ('ip', 'IP'), ('time', '时间'),
                    ('sha256', '哈希'), ('token', '下载token')]
            fname = '打标记录.csv'
        out = io.StringIO()
        w = csv.writer(out)
        w.writerow([c[1] for c in cols])
        for r in records:
            w.writerow([r.get(c[0], '') for c in cols])
        self._send(200, '\ufeff' + out.getvalue(), 'text/csv; charset=utf-8',
                   {'Content-Disposition': "attachment; filename*=UTF-8''" + quote(fname)})

    def delete_record(self, key, uid_s):
        cfg = self.server.config
        if not auth_ok(key, cfg):
            self._send(403, render_login())
            return
        try:
            uid = int(uid_s)
        except ValueError:
            self._send(400, 'UID 无效')
            return
        with LOCK:
            mr = load_rec()
            mr['records'] = [r for r in mr.get('records', []) if r.get('uid') != uid]
            save_rec(mr)
            br = B.load_reg()
            br['distributions'] = [d for d in br.get('distributions', []) if d.get('uid') != uid]
            B.save_reg(br)
        self._send(200, json.dumps({'ok': True, 'deleted': uid}, ensure_ascii=False),
                   'application/json; charset=utf-8')

    # —— 发放到出餐口 / 下架 ——
    def publish(self, key, uid_s):
        cfg = self.server.config
        if not auth_ok(key, cfg):
            self._send(403, render_login())
            return
        try:
            uid = int(uid_s)
        except ValueError:
            self._send(400, 'UID 无效')
            return
        mr = load_rec()
        rec = next((r for r in mr.get('records', []) if r.get('uid') == uid), None)
        if not rec:
            self._send(404, '没有这条打标记录')
            return
        src = os.path.join(FILES_DIR, rec.get('token', '') + '_src' + rec.get('ext', ''))
        if not os.path.exists(src):
            self._send(410, '<div class="card"><h2 class="err">原文件已过期（保留24小时）</h2>'
                        '<p style="font-size:14px">请重新打标后再发放。成品链接还可用：'
                        '<a href="/file?token=%s">下载成品</a></p>'
                        '<p style="margin-top:12px"><a href="/tool?key=%s">← 返回工具台</a></p></div>'
                        % (html.escape(rec.get('token', ''), quote=True), quote(key, safe='')))
            return
        os.makedirs(MENU_DIR, exist_ok=True)
        # 智能命名：备注 > 上传时识别的书名 > 文件名
        title = (rec.get('note') or rec.get('book_title')
                 or os.path.splitext(rec.get('filename') or '未命名')[0])
        author = rec.get('book_author', '')
        msrc = os.path.join(MENU_DIR, '%d_src%s' % (uid, rec.get('ext', '.epub')))
        shutil.copyfile(src, msrc)
        master = os.path.join(MENU_DIR, '%d%s' % (uid, rec.get('ext', '.epub')))
        stamped = find_file(rec)
        if stamped:
            shutil.copyfile(stamped, master)
        with LOCK:
            menu = load_menu()
            menu['items'] = [i for i in menu.get('items', []) if i.get('uid') != uid]
            menu['items'].append({
                'uid': uid, 'title': title, 'author': author,
                'filename': rec.get('filename', ''),
                'ext': rec.get('ext', '.epub'), 'size': rec.get('size', 0),
                'time': datetime.now().strftime('%Y-%m-%d %H:%M'), 'on': True,
            })
            save_menu(menu)
            mr2 = load_rec()
            for r in mr2.get('records', []):
                if r.get('uid') == uid:
                    r['published'] = True
            save_rec(mr2)
        print('  已上架 UID=%d 菜品=%s' % (uid, title))
        k = quote(key, safe='')
        self._send(200, page('已上架',
                     '<div class="card"><h2 class="ok">📤 已发放到出餐口 — 《%s》</h2>'
                     '<div class="kv">'
                     '<div class="k">菜单名称</div><div class="v">%s%s</div>'
                     '<div class="k">编号</div><div class="v mono">UID %d</div>'
                     '<div class="k">状态</div><div class="v">已上架，用户可在首页菜单领取</div>'
                     '</div>'
                     '<p style="margin-top:16px"><a href="/">查看出餐口 →</a>　　'
                     '<a href="/menu?key=%s">菜单编辑板</a>　　'
                     '<a href="/tool?key=%s">返回工具台</a></p></div>'
                     % (html.escape(title), html.escape(title),
                        html.escape(' · ' + author if author else ''), uid,
                        quote(key, safe=''), quote(key, safe=''))))

    def unpublish(self, key, uid_s):
        cfg = self.server.config
        if not auth_ok(key, cfg):
            self._send(403, render_login())
            return
        try:
            uid = int(uid_s)
        except ValueError:
            self._send(400, 'UID 无效')
            return
        with LOCK:
            menu = load_menu()
            removed = [i for i in menu.get('items', []) if i.get('uid') == uid]
            menu['items'] = [i for i in menu.get('items', []) if i.get('uid') != uid]
            save_menu(menu)
            mr = load_rec()
            for r in mr.get('records', []):
                if r.get('uid') == uid:
                    r['published'] = False
            save_rec(mr)
            for it in removed:
                for suffix in ('_src', ''):
                    p = os.path.join(MENU_DIR, '%d%s%s' % (uid, suffix, it.get('ext', '.epub')))
                    if os.path.exists(p):
                        try:
                            os.remove(p)
                        except OSError:
                            pass
        self._send(200, json.dumps({'ok': True, 'unpublished': uid}, ensure_ascii=False),
                   'application/json; charset=utf-8')

    def _menu_fields(self):
        length = int(self.headers.get('Content-Length', '0') or 0)
        if length <= 0 or length > 65536:
            return {}
        return parse_form(self.rfile.read(length))

    def menu_upload(self, key):
        cfg = self.server.config
        fields, files = self._read_upload()
        if files is None:
            return
        if 'file' not in files:
            self._send(400, '未收到文件')
            return
        filename, data = files['file']
        ext = os.path.splitext(filename)[1].lower()
        if ext not in ('.epub', '.txt', '.md'):
            self._send(400, '仅支持 .epub / .txt / .md，收到的是 %s' % (ext or '(无后缀)'))
            return
        os.makedirs(MENU_DIR, exist_ok=True)
        uid = next_uid()
        src = os.path.join(MENU_DIR, '%d_src%s' % (uid, ext))
        with open(src, 'wb') as f:
            f.write(data)
        if ext == '.epub':
            try:
                zipfile.ZipFile(src).testzip()
            except zipfile.BadZipFile:
                os.remove(src)
                self._send(400, '这不是有效的 EPUB 文件（无法解压）。')
                return
        # 智能识别书名 / 作者，手动填写优先
        auto_title, auto_author = guess_book_info(src, filename)
        title = re.sub(r'[\x00-\x1f\x7f]', '', fields.get('title', '')).strip() or auto_title
        author = re.sub(r'[\x00-\x1f\x7f]', '', fields.get('author', '')).strip() or auto_author
        pwd_up = re.sub(r'[^0-9A-Za-z_-]', '', fields.get('pwd', ''))[:20]
        book_up = re.sub(r'[^0-9A-Za-z_-]', '', fields.get('book_code', '')).upper()[:24]
        item = {'uid': uid, 'title': title, 'author': author,
                'filename': filename[:120], 'ext': ext, 'size': len(data),
                'time': datetime.now().strftime('%Y-%m-%d %H:%M'), 'on': True}
        if pwd_up:
            item['pwd'] = pwd_up
        if book_up:
            item['book_code'] = book_up
        with LOCK:
            menu = load_menu()
            menu['items'] = [i for i in menu.get('items', []) if i.get('uid') != uid]
            menu.setdefault('items', []).append(item)
            save_menu(menu)
        print('  已上架新菜 UID=%d 书名=%s 作者=%s' % (uid, title, author or '—'))
        k = quote(key, safe='')
        rec_note = '' if auto_title == title else ('（自动识别为《%s》，已按你的填写覆盖）' % auto_title)
        self._send(200, page('已上架',
                     (nav_for(cfg, key) +
                      '<div class="card"><h2 class="ok">📤 新菜已上架 — 《%s》</h2>'
                      '<div class="kv">'
                      '<div class="k">书名</div><div class="v">%s%s</div>'
                      '<div class="k">作者</div><div class="v">%s</div>'
                      '<div class="k">编号</div><div class="v mono">UID %d</div>'
                      '<div class="k">大小</div><div class="v">%s</div>'
                      '<div class="k">状态</div><div class="v">已上架，出餐口菜单立即可见</div>'
                      '</div>'
                      '<div class="hint">用户领取时系统用这份原件现场打标，每人拿到独立编号的专属副本。</div>'
                      '<p style="margin-top:16px"><a href="/">查看出餐口 →</a>　　'
                      '<a href="/menu?key=%s">返回菜单编辑板</a></p></div>'
                      % (html.escape(title), html.escape(title),
                         html.escape(rec_note), html.escape(author or '（未识别）'),
                         uid, human_size(len(data)), k))))

    def menu_save(self, key):
        cfg = self.server.config
        fields = self._menu_fields()
        item_s = fields.get('item', '')
        title = re.sub(r'[\x00-\x1f\x7f]', '', fields.get('title', '')).strip()[:80]
        author = re.sub(r'[\x00-\x1f\x7f]', '', fields.get('author', '')).strip()[:40]
        pwd_new = re.sub(r'[^0-9A-Za-z_-]', '', fields.get('pwd', ''))[:20]
        book_new = re.sub(r'[^0-9A-Za-z_-]', '', fields.get('book_code', '')).upper()[:24]
        if not title:
            self._send(400, page('出错了', '<div class="card"><h2 class="err">书名不能为空</h2>'
                        '<p><a href="/menu?key=%s">← 返回菜单编辑板</a></p></div>'
                        % quote(key, safe='')))
            return
        if item_s == 'default':
            with LOCK:
                cfg['source_name'] = title
                cfg['author'] = author
                if pwd_new:
                    cfg['download_password'] = pwd_new
                _atomic_save(CONFIG_PATH, cfg)
            self.server.config = cfg
            print('  常设菜品已改名：%s / %s' % (title, author or '—'))
        else:
            try:
                uid = int(item_s)
            except ValueError:
                self._send(400, '菜品编号无效')
                return
            with LOCK:
                menu = load_menu()
                hit = False
                for it in menu.get('items', []):
                    if it.get('uid') == uid:
                        it['title'] = title
                        it['author'] = author
                        if pwd_new:
                            it['pwd'] = pwd_new
                        else:
                            it.pop('pwd', None)
                        if book_new:
                            it['book_code'] = book_new
                        else:
                            it.pop('book_code', None)
                        hit = True
                if not hit:
                    self._send(404, '菜单里没有这道菜')
                    return
                save_menu(menu)
            print('  菜品已改名 UID=%d：%s / %s' % (uid, title, author or '—'))
        self._send(200, page('已保存',
                     nav_for(cfg, key) +
                     '<div class="card"><h2 class="ok">✅ 已保存</h2>'
                     '<div style="font-size:14px">《%s》%s</div>'
                     '<p style="margin-top:14px"><a href="/">查看出餐口 →</a>　　'
                     '<a href="/menu?key=%s">返回菜单编辑板</a></p></div>'
                     % (html.escape(title), html.escape(' · ' + author if author else ''),
                        quote(key, safe=''))))

    def menu_toggle(self, key):
        cfg = self.server.config
        fields = self._menu_fields()
        try:
            uid = int(fields.get('item', ''))
        except ValueError:
            self._send(400, '菜品编号无效')
            return
        with LOCK:
            menu = load_menu()
            hit, hit_on, state_title = False, False, ''
            for it in menu.get('items', []):
                if it.get('uid') == uid:
                    it['on'] = not it.get('on', True)
                    hit_on = it['on']
                    state_title = it.get('title', '')
                    hit = True
            if not hit:
                self._send(404, '菜单里没有这道菜')
                return
            save_menu(menu)
        print('  菜品状态切换 UID=%d -> %s' % (uid, '上架' if hit_on else '下架'))
        self._send(200, page('已' + ('上架' if hit_on else '下架'),
                     nav_for(cfg, key) +
                     '<div class="card"><h2 class="ok">✅ 菜品已%s</h2>'
                     '<div style="font-size:14px">《%s》</div>'
                     '<p style="margin-top:14px"><a href="/menu?key=%s">返回菜单编辑板</a>　　'
                     '<a href="/">查看出餐口 →</a></p></div>'
                     % (('上架' if hit_on else '下架'),
                        html.escape(state_title), quote(key, safe=''))))

    def menu_delete(self, key):
        cfg = self.server.config
        fields = self._menu_fields()
        try:
            uid = int(fields.get('item', ''))
        except ValueError:
            self._send(400, '菜品编号无效')
            return
        with LOCK:
            menu = load_menu()
            removed = [i for i in menu.get('items', []) if i.get('uid') == uid]
            menu['items'] = [i for i in menu.get('items', []) if i.get('uid') != uid]
            save_menu(menu)
            for it in removed:
                for suffix in ('_src', ''):
                    p = os.path.join(MENU_DIR, '%d%s%s' % (uid, suffix, it.get('ext', '.epub')))
                    if os.path.exists(p):
                        try:
                            os.remove(p)
                        except OSError:
                            pass
            mr = load_rec()
            for r in mr.get('records', []):
                if r.get('uid') == uid:
                    r['published'] = False
            save_rec(mr)
        print('  已删除菜品 UID=%d' % uid)
        self._send(200, page('已删除',
                     nav_for(cfg, key) +
                     '<div class="card"><h2 class="ok">🗑 菜品已删除</h2>'
                     '<div style="font-size:14px">UID %d 已从菜单移除，原件一并删除。</div>'
                     '<p style="margin-top:14px"><a href="/menu?key=%s">返回菜单编辑板</a></p></div>'
                     % (uid, quote(key, safe=''))))

    def menu_pwd(self, key):
        """智能换密码：给每本书各生成一个新领取密码（也可只换指定的一本）。"""
        cfg = self.server.config
        fields = self._menu_fields()
        only = str(fields.get('item') or '').strip()
        made = []
        def_pwd = ''
        with LOCK:
            menu = load_menu()
            items = menu.get('items', [])
            for it in items:
                if only and str(it.get('uid')) != only:
                    continue
                p = new_download_password()
                it['pwd'] = p
                made.append((it.get('uid'), it.get('title', '未命名'), p))
            if made:
                save_menu(menu)
            elif not only:
                # 菜单里还没有书：那就换「常设书」用的全店默认密码，一样能智能换新
                def_pwd = new_download_password()
                cfg['download_password'] = def_pwd
                _atomic_save(CONFIG_PATH, cfg)
        print('  领取密码已换新：%s' % ('、'.join('UID %d' % u for u, _, _ in made) or '全店默认'))
        rows = ''.join(
            '<div class="kv"><div class="k">UID %d</div><div class="v">《%s》　'
            '<b class="mono" style="font-size:16px;letter-spacing:1px">%s</b></div></div>'
            % (u, html.escape(t), html.escape(pw)) for u, t, pw in made)
        if not rows and def_pwd:
            rows = ('<div class="kv"><div class="k">全店默认</div><div class="v">'
                    '菜单里还没有单独上架的书，已换掉常设菜品的领取密码：　'
                    '<b class="mono" style="font-size:16px;letter-spacing:1px">%s</b></div></div>'
                    % html.escape(def_pwd))
        if not rows:
            rows = '<div class="empty">菜单里还没有书，先去上架一本。</div>'
        self._send(200, page('密码已换新',
                     nav_for(cfg, key) +
                     '<div class="card"><h2 class="ok">🎲 领取密码已换新</h2>'
                     '<div style="font-size:14px;margin-bottom:10px">旧密码立即失效。'
                     '把这些密码分别发给对应书的食客——每本书不一样，别发错。</div>'
                     + rows +
                     '<div class="hint">想再换一次？回菜单编辑板点「🎲 一键给所有书换新密码」。</div>'
                     '<p style="margin-top:16px"><a href="/menu?key=%s">← 返回菜单编辑板</a>　　'
                     '<a href="/">查看出餐口 →</a></p></div>'
                     % quote(key, safe='')))

    def _dlp_back(self, key, ok='1'):
        self._send(303, '', extra={'Location': '/dlpass?key=%s&ok=%s'
                                   % (quote(key, safe=''), quote(ok, safe=''))})

    def dlpass_set(self, key):
        """保存/清空某本书的领取密码（出餐口后台）。"""
        cfg = self.server.config
        fields = self._menu_fields()
        code = re.sub(r'[^0-9A-Za-z_-]', '', str(fields.get('code') or '')).upper()[:24]
        pwd = re.sub(r'[^0-9A-Za-z_-]', '', str(fields.get('pwd') or ''))[:20]
        title = re.sub(r'[\x00-\x1f\x7f]', '', str(fields.get('title') or '')).strip()[:60]
        op = str(fields.get('op') or 'save')
        if not code:
            self._dlp_back(key, '0')
            return
        with LOCK:
            d = load_book_pw()
            books = d.setdefault('books', {})
            rec = books.get(code) or {}
            if op == 'clear' or not pwd:
                rec.pop('pwd', None)
                rec.pop('at', None)
            else:
                rec['pwd'] = pwd
                rec['at'] = time.strftime('%Y-%m-%dT%H:%M:%S')
            if title:
                rec['title'] = title
            if rec.get('pwd') or rec.get('title'):
                books[code] = rec
            else:
                books.pop(code, None)
            save_book_pw(d)
        print('  领取密码 %s：%s' % (code, '已清空（用全店默认）' if not (books.get(code) or {}).get('pwd')
                                    else '已更新'))
        self._dlp_back(key)

    def dlpass_roll(self, key):
        """智能换新：给每本书各生成一套新密码，或只换全店默认。"""
        cfg = self.server.config
        fields = self._menu_fields()
        scope = str(fields.get('scope') or 'all')
        n = 0
        if scope == 'def':
            with LOCK:
                cfg['download_password'] = new_download_password()
                _atomic_save(CONFIG_PATH, cfg)
            self.server.config = cfg
            print('  全店默认领取密码已换新')
        else:
            with LOCK:
                d = load_book_pw()
                books = d.setdefault('books', {})
                for code in book_codes_known(cfg):
                    rec = books.get(code) or {}
                    rec['pwd'] = new_download_password()
                    rec['at'] = time.strftime('%Y-%m-%dT%H:%M:%S')
                    books[code] = rec
                    n += 1
                if n:
                    save_book_pw(d)
                else:
                    cfg['download_password'] = new_download_password()
                    _atomic_save(CONFIG_PATH, cfg)
            if not n:
                self.server.config = cfg
            print('  领取密码已换新：%d 本书' % n if n else '  领取密码已换新：全店默认')
        self._dlp_back(key)

    def unban(self, key):
        cfg = self.server.config
        fields = self._menu_fields()
        kind = fields.get('kind', '')
        k = fields.get('k', '')
        if kind not in ('code', 'ip') or not k:
            self._send(400, '参数无效')
            return
        with LOCK:
            risk = load_risk()
            prof = risk_profile(risk, kind, k)
            prof['card'] = ''
            prof['pending_yellow'] = False
            _risk_history(prof, datetime.now().strftime('%Y-%m-%d %H:%M'),
                          '解除', '作者后台手动解除风控')
            save_risk(risk)
        print('  解除风控: %s:%s' % (kind, k))
        self._send(200, page('已解除',
                     nav_for(cfg, key) +
                     '<div class="card"><h2 class="ok">✅ 已解除风控</h2>'
                     '<div style="font-size:14px">%s「%s」已恢复正常领取资格。</div>'
                     '<p style="margin-top:14px"><a href="/records?key=%s">返回记录</a></p></div>'
                     % ('领取身份' if kind == 'code' else '设备/网络',
                        html.escape(k), quote(key, safe=''))))

    def delete_dl(self, key, uid_s):
        cfg = self.server.config
        if not auth_ok(key, cfg):
            self._send(403, render_login())
            return
        try:
            uid = int(uid_s)
        except ValueError:
            self._send(400, 'UID 无效')
            return
        with LOCK:
            dr = load_dl()
            dr['records'] = [r for r in dr.get('records', []) if r.get('uid') != uid]
            save_dl(dr)
            br = B.load_reg()
            br['distributions'] = [d for d in br.get('distributions', []) if d.get('uid') != uid]
            B.save_reg(br)
        self._send(200, json.dumps({'ok': True, 'deleted': uid}, ensure_ascii=False),
                   'application/json; charset=utf-8')


class Server(ThreadingHTTPServer):
    daemon_threads = True
    allow_reuse_address = True


# ---------- CLI ----------
def cmd_list(args):
    mr = load_rec()
    print('== 打标记录 ==')
    for r in reversed(mr.get('records', [])):
        print('UID %-5s %s | %s | %s | %s' % (r.get('uid'), r.get('time'),
              (r.get('filename') or '')[:32], (r.get('note') or '—')[:20],
              human_size(r.get('size', 0))))
    dr = load_dl()
    print('== 下载记录 ==')
    for r in reversed(dr.get('records', [])):
        print('UID %-5s %s | 领取码 %s | %s %s | IP %s' % (
            r.get('uid'), r.get('time'), r.get('code') or '（未填）',
            r.get('device', ''), r.get('browser', ''), r.get('ip', '')))


def cmd_trace(args):
    r = trace_file(args.file)
    print('=== 溯源报告 ===')
    print('文件: %s' % r['display'])
    print('哈希: %s' % r['hash'])
    print('元数据标记号: %s' % ', '.join(x for x in r['labels'] if x))
    if r.get('signature'):
        print('署名水印: %s' % sig_text(r['signature']))
    if r.get('sig_tokens'):
        print('署名隐形token: %d 处' % r['sig_tokens'])
    if r['coverage']['hits']:
        c = r['coverage']
        print('章节覆盖: %d/%d 页含水印，共 %d 处，置信度 %.1f%%'
              % (c['pages'], c['html_total'], c['hits'], r['confidence']))
    if r['stamp_uid']:
        print('可见分发戳: 命中 UID %d（%d 处）' % (r['stamp_uid'], r['stamp_hits']))
    print('判定依据: %s' % r['why'])
    print('结果: %s' % r['summary'])


def cmd_serve(args):
    cfg = load_config()
    os.makedirs(FILES_DIR, exist_ok=True)
    srv = Server((args.host, args.port), Handler)
    srv.config = cfg
    print('服务已启动: http://%s:%d' % (args.host, args.port))
    print('出餐口: /  |  工具台: /tool?key=%s  |  记录: /records?key=%s' % (
        cfg.get('admin_token', ''), cfg.get('admin_token', '')))
    print('下载密码: %s' % cfg.get('download_password', ''))
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        print('\n已停止')


def main():
    p = argparse.ArgumentParser(description='Soda出餐口 + 一键打标工具站')
    g = p.add_mutually_exclusive_group()
    g.add_argument('--serve', action='store_true', help='启动网页服务')
    g.add_argument('--list', action='store_true', help='查看打标与下载记录')
    g.add_argument('--trace', metavar='FILE', help='溯源一个文件')
    p.add_argument('--host', default='127.0.0.1')
    p.add_argument('--port', type=int, default=int(os.environ.get('PORT', '8790')))
    a = p.parse_args()
    if a.serve:
        cmd_serve(a)
    elif a.list:
        cmd_list(a)
    elif a.trace:
        cmd_trace(a)
    else:
        p.print_help()


if __name__ == '__main__':
    main()
