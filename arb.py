# -*- coding: utf-8 -*-
# Arb Scanner — spot↔perp (OKX, Bybit, Gate, BitMart)
# GUI-сканер спредов + позиции + балансы + логи JSON + печать сырых ответов
from __future__ import annotations

import math
from typing import Dict, Any, Optional, List, Tuple, Callable
import time, json, queue, threading, logging, hmac, hashlib, base64, datetime
from logging.handlers import RotatingFileHandler
from urllib.parse import urlencode, urlsplit
import requests
import tkinter as tk
from tkinter import ttk
import concurrent.futures as cf
import os, os.path
from threading import Lock
from transfer_center_gui import open_transfer_center


from collections import deque
import statistics

from networks import (
    transfer_networks_for,
    real_transfer_networks,
    parse_route_exchanges,
)

# ===== Импорт торговых функций =====
from OKX_main import (
    okx_spot_buy_by_usdt, okx_spot_sell_all,
    okx_open_short_by_usdt, okx_close_short_market,
    okx_order_avg_px_single,
    okx_http_warmup
)
from bybit_main import (
    get_avg_fill_price,
    bybit_close_short_market, bybit_open_short_by_usdt,
    bybit_spot_market_sell_all, bybit_spot_market_buy_by_quote,
    bybit_latest_funding_per_symbol_24h,
    bybit_http_warmup
)
from gate_main import (
    gate_spot_buy_by_usdt, gate_spot_sell_all,
    gate_open_short_by_usdt, gate_close_short_market,
    get_gate_fee, gate_fee_from_order_perp_usdt,
    gate_http_warmup
)


from BitMart_main import (
    bitmart_spot_buy_by_usdt, bitmart_spot_sell_all,
    bitmart_open_short_by_usdt, bitmart_close_short_market,
    bitmart_perp_order_avg_price, bitmart_spot_order_avg_price
)

from mexc_main import (
    mexc_spot_market_buy, mexc_spot_market_sell_all,
    mexc_spot_order_avg_and_fee, mexc_http_warmup
)

from kucoin_main import (
    kucoin_spot_market_buy, kucoin_spot_market_sell_all,
    kucoin_futures_market_short_usdt, kucoin_futures_close_short,
    kucoin_get_avg_fill_price, kucoin_http_warmup
)

from market_info import (
    okx_spot_prices_vols, okx_perp_prices_vols,
    bybit_spot_prices_vols, bybit_linear_tickers,
    gate_spot_prices_vols, gate_perp_prices_vols,
    bitmart_spot_prices_vols, bitmart_perp_prices_vols,
    mexc_spot_prices_vols,
    kucoin_spot_all_prices, kucoin_futures_all_usdt_prices,
    _gate_next_funding_ts,

)
# === Быстрый доступ к ценам по одной паре (для hot-обновления строк) ===
PRICE_FETCHERS = {
    "OKX":   {"spot": okx_spot_prices_vols,   "perp": okx_perp_prices_vols},
    "Bybit": {"spot": bybit_spot_prices_vols, "perp": bybit_linear_tickers},
    "Gate":  {"spot": gate_spot_prices_vols,  "perp": gate_perp_prices_vols},
    "BitMart":{"spot": bitmart_spot_prices_vols,"perp": bitmart_perp_prices_vols},
    "MEXC":  {"spot": mexc_spot_prices_vols,  "perp": None},
    "KuCoin": {"spot": kucoin_spot_all_prices,"perp": kucoin_futures_all_usdt_prices},
}

def _fast_price(exchange: str, market: str, symbol_std: str) -> float | None:
    """Вернёт последнюю цену из словаря тикеров конкретной биржи по std-символу."""
    func = (PRICE_FETCHERS.get(exchange) or {}).get(market)
    if not func:
        return None
    try:
        d = func() or {}
        it = d.get(symbol_std)
        if not it:
            return None
        px = float(it.get("price") or 0.0)
        return px if px > 0 else None
    except Exception:
        return None

from spread_history import SpreadHistoryDB


gate_http_warmup()
okx_http_warmup()
bybit_http_warmup()
mexc_http_warmup()
kucoin_http_warmup()

CREDS_JSON = "api_creds.json"
APP_TITLE = "Arb Scanner"
BLACKLIST_JSON = "blacklist.json"

# ===== Константы =====
MIN_EPISODE_SEC = 5
DISPLAY_MIN_AVG_LIFE_SEC = 5
DISPLAY_MIN_CURR_AGE_SEC = 2.0       # минимальный возраст текущего эпизода для показа
DISPLAY_CURR_AGE_FRAC = 0.25         # ещё требуем ≥25% от среднего

TIMEOUT = 5
SCAN_PERIOD_SEC = 1
DEFAULT_MIN_SPREAD = 0.80        # %
DEFAULT_BUDGET = 20            # USDT на НОГУ
DEFAULT_FEE_BPS = 8              # базисные пункты на НОГУ
DEFAULT_MIN_VOL_USDT = 500000.0  # минимальный объём 24ч на каждой ноге
USER_AGENT = "arb-scanner/2.2"

TRANSFER_NETWORKS = {
    ("OKX", "Bybit"): {
        "USDT": ["TRC20", "ERC20", "SOL"],
        "*": ["ERC20"],
    },
    ("Gate", "Bybit"): {
        "USDT": ["ERC20", "TRC20"],
        "*": ["ERC20"],
    },
    ("BitMart", "Bybit"): {
        "USDT": ["TRC20", "ERC20"],
        "*": ["ERC20"],
    },
    ("OKX", "Gate"): {
        "USDT": ["ERC20", "TRC20"],
        "*": ["ERC20"],
    },
}

TAKER_FEE_SPOT = {"okx": 0.0008, "gate": 0.0010, "bitmart": 0.0010}
TAKER_FEE_PERP = {"bybit": 0.00055, "gate": 0.00050}

MAKER_FEE_SPOT = {"okx": 0.0005, "gate": 0.0008, "bitmart": 0.0008}
MAKER_FEE_PERP = {"bybit": 0.00020, "gate": 0.00020}

COMMON_WALLET = {
    "Bybit": True,
    "OKX":   True,
    "Gate":  True,
    "BitMart": False,
    "KuCoin": False,
}


# ===== HTTP =====
# одна сессия на поток: избавляемся от конкуренции, но сохраняем keep-alive (быстрее, чем новая на каждый запрос)
_thread_local = threading.local()

def http_json(method, url, *, params=None, data=None, headers=None, timeout=TIMEOUT):
    s = getattr(_thread_local, "session", None)
    if s is None:
        s = requests.Session()
        s.headers.update({"User-Agent": USER_AGENT})
        _thread_local.session = s
    r = s.request(method, url, params=params, data=data, headers=headers, timeout=timeout)
    try:
        r.raise_for_status()
    except requests.HTTPError as e:
        body = ""
        try: body = r.text[:500]
        except: pass
        raise requests.HTTPError(f"{e} | body={body}") from e
    return r.json()


# ===== Утиль =====
def format_ts(ts: float) -> str:
    lt = time.localtime(ts); return time.strftime("%Y-%m-%d %H:%M:%S", lt)



def get_avg_price_and_fee_except_gate(birzha, order_id, symvol, spot, api_key, api_secret, pass_thing):
    rez = {}
    birzha = (birzha or "").lower()
    for i in range(3):
        try:
            if birzha == 'okx':
                rez = okx_order_avg_px_single(order_id, symvol, api_key, api_secret, pass_thing, spot)
            elif birzha == 'bybit':
                rez = get_avg_fill_price(order_id, spot, symvol, api_key, api_secret)
            elif birzha == 'bitmart':
                if spot:
                    rez = bitmart_spot_order_avg_price(order_id, api_key, api_secret, pass_thing)
                else:
                    rez = bitmart_perp_order_avg_price(order_id, api_key, symvol)
            elif birzha == 'mexc':
                # symvol может прийти как "BASE/QUOTE" или "BASE_QUOTE" — приведём к "BASEQUOTE"
                sym_api = (symvol or "").replace("/", "").replace("_", "").replace("-", "").upper()
                rez = mexc_spot_order_avg_and_fee(
                    symbol=sym_api,
                    order_id=str(order_id),
                    api_key=api_key,
                    api_secret=api_secret)
            elif birzha == 'kucoin':
                rez = kucoin_get_avg_fill_price(order_id, spot, symvol, api_key, api_secret, pass_thing)
            else:
                raise ValueError(f"Unknown exchange: {birzha}")

            # если получили ответ — выходим из цикла
            if rez:
                return rez

        except Exception as e:
            print(f'Ошибка при получении средней цены или комиссии попытка {i + 1}: {e}')
            time.sleep(1)

    return None


# ===== Приватные помощники для БАЛАНСОВ =====
# ---- OKX ----
def _okx_headers(api_key:str, api_secret:str, passphrase:str, method:str, path_with_query:str, body:str="") -> Dict[str,str]:
    ts = datetime.datetime.now(datetime.UTC).isoformat(timespec="milliseconds").replace("+00:00","Z")
    pre = f"{ts}{method.upper()}{path_with_query}{body}"
    sign = base64.b64encode(hmac.new(api_secret.encode(), pre.encode(), hashlib.sha256).digest()).decode()
    return {
        "OK-ACCESS-KEY": api_key,
        "OK-ACCESS-SIGN": sign,
        "OK-ACCESS-TIMESTAMP": ts,
        "OK-ACCESS-PASSPHRASE": passphrase,
        "x-simulated-trading": "0",
        "Accept": "application/json",
    }

def okx_balances_usdt(api_key:str, api_secret:str, passphrase:str) -> Tuple[float,float]:
    try:
        path = "/api/v5/asset/balances?ccy=USDT"
        h = _okx_headers(api_key, api_secret, passphrase, "GET", path)
        j = http_json("GET", "https://www.okx.com"+path, headers=h)
        spot = 0.0
        for it in j.get("data", []):
            if (it.get("ccy") or "").upper()=="USDT":
                try: spot = float(it.get("availBal") or it.get("cashBal") or 0.0)
                except: spot = 0.0
        path2 = "/api/v5/account/balance?ccy=USDT"
        h2 = _okx_headers(api_key, api_secret, passphrase, "GET", path2)
        j2 = http_json("GET", "https://www.okx.com"+path2, headers=h2)
        perp = 0.0
        for acc in j2.get("data", []):
            for d in acc.get("details", []):
                if (d.get("ccy") or "").upper()=="USDT":
                    try: perp = float(d.get("availEq") or d.get("eq") or d.get("cashBal") or 0.0)
                    except: perp = 0.0
        return round(spot,8), round(perp,8)
    except Exception as e:
        print("[BAL_OKX_ERROR]", e)
        return 0.0, 0.0

# ---- Bybit ----
def _bybit_headers(api_key:str, api_secret:str, params:Dict[str,Any]) -> Dict[str,str]:
    ts = str(int(time.time()*1000))
    recv = "20000"
    qs = urlencode(sorted((k, str(v)) for k,v in params.items()))
    payload = f"{ts}{api_key}{recv}{qs}"
    sign = hmac.new(api_secret.encode(), payload.encode(), hashlib.sha256).hexdigest()
    return {
        "X-BAPI-API-KEY": api_key,
        "X-BAPI-TIMESTAMP": ts,
        "X-BAPI-RECV-WINDOW": recv,
        "X-BAPI-SIGN": sign,
        "Accept": "application/json",
    }

def _bybit_wallet_usdt(api_key:str, api_secret:str, account_type:str) -> float:
    try:
        p = {"accountType": account_type}
        h = _bybit_headers(api_key, api_secret, p)
        j = http_json("GET", "https://api.bybit.com/v5/account/wallet-balance", params=p, headers=h)
        total = 0.0
        for acc in j.get("result", {}).get("list", []):
            for coin in acc.get("coin", []):
                if (coin.get("coin") or "").upper()=="USDT":
                    try:
                        total += float(coin.get("availableToWithdraw") or coin.get("walletBalance") or 0.0)
                    except:
                        pass
        return round(total, 8)
    except Exception as e:

        print(f"[BAL_BYBIT_ERROR {account_type}]", e)
        return 0.0

def bybit_balances_usdt(api_key:str, api_secret:str) -> Tuple[float,float]:
    spot = _bybit_wallet_usdt(api_key, api_secret, "SPOT")
    contract = _bybit_wallet_usdt(api_key, api_secret, "CONTRACT")
    unified = _bybit_wallet_usdt(api_key, api_secret, "UNIFIED")
    perp = round(contract + unified, 8)
    return spot, perp

# ---- Gate ----
_GDT_DELTA = 0.0  # поправка времени Gate, сек

def _gate_server_time():
    try:
        j = http_json("GET", "https://api.gateio.ws/api/v4/time")
        v = j.get("server_time") or j.get("serverTime")
        return float(v)
    except Exception:
        return None

def gate_sync_time_if_needed():
    global _GDT_DELTA
    st = _gate_server_time()
    if st is None:
        return
    local = time.time()
    _GDT_DELTA = float(st) - local

def _gate_sign(secret:str, method:str, path:str, query:str, body:str, ts:str) -> str:
    q = query or ""
    raw = body if body is not None else ""
    body_hash = hashlib.sha512(raw.encode()).hexdigest()
    s = "\n".join([method.upper(), path, q, body_hash, ts])
    return hmac.new(secret.encode(), s.encode(), hashlib.sha512).hexdigest()

def _gate_headers(api_key:str, api_secret:str, method:str, url:str, body:str="", params_dict: Optional[Dict[str,Any]]=None) -> Dict[str,str]:
    u = urlsplit(url)
    path = u.path
    if params_dict:
        query = urlencode([(k, str(v)) for k, v in params_dict.items()])
    else:
        query = u.query
    ts = str(int(time.time() + _GDT_DELTA))
    sign = _gate_sign(api_secret, method, path, query, body or "", ts)
    h = {
        "KEY": api_key,
        "SIGN": sign,
        "Timestamp": ts,
        "Accept": "application/json",
    }
    if method.upper() in ("POST", "PUT", "PATCH"):
        h["Content-Type"] = "application/json"
    return h

def gate_balances_usdt(api_key:str, api_secret:str) -> Tuple[float,float]:
    gate_sync_time_if_needed()
    spot = 0.0; perp = 0.0
    try:
        url_spot = "https://api.gateio.ws/api/v4/spot/accounts"
        p_spot = {"currency": "USDT"}
        h = _gate_headers(api_key, api_secret, "GET", url_spot, params_dict=p_spot)
        j = http_json("GET", url_spot, params=p_spot, headers=h)
        if isinstance(j, list) and j:
            it = j[0]
            if (it.get("currency") or "").upper()=="USDT":
                spot = float(it.get("available") or it.get("available_bal") or it.get("balance") or 0.0)
        else:
            url_all = "https://api.gateio.ws/api/v4/spot/accounts"
            h2 = _gate_headers(api_key, api_secret, "GET", url_all)
            j2 = http_json("GET", url_all, headers=h2)
            if isinstance(j2, list):
                for it in j2:
                    if (it.get("currency") or "").upper()=="USDT":
                        spot = float(it.get("available") or it.get("available_bal") or it.get("balance") or 0.0)
                        break
    except Exception as e:
        print("[BAL_GATE_ERROR spot]", e)

    try:
        url_perp = "https://api.gateio.ws/api/v4/futures/usdt/accounts"
        h3 = _gate_headers(api_key, api_secret, "GET", url_perp, params_dict=None)
        j3 = http_json("GET", url_perp, headers=h3)
        if isinstance(j3, dict):
            perp = float(j3.get("available") or j3.get("balance") or 0.0)
    except Exception as e:
        print("[BAL_GATE_ERROR perp]", e)

    return round(spot,8), round(perp,8)

# ---- BitMart ----
def bitmart_balances_usdt(api_key:str, api_secret:str, memo:str) -> Tuple[float,float]:
    spot = 0.0
    try:
        j = http_json(
            "GET",
            "https://api-cloud.bitmart.com/spot/v1/wallet",
            headers={"X-BM-KEY": api_key, "Accept": "application/json"},
            timeout=TIMEOUT
        )

        data = (j.get("data") or {}).get("wallet") or []
        for it in data:
            ccy = (it.get("id") or it.get("currency") or "").upper()
            if ccy == "USDT":
                spot = float(it.get("available") or 0.0)
                break
    except Exception as e:
        print("[BAL_BITMART_ERROR spot]", e)

    perp = 0.0
    try:
        j2 = http_json(
            "GET",
            "https://api-cloud-v2.bitmart.com/contract/private/assets-detail",
            headers={"X-BM-KEY": api_key, "Accept": "application/json"},
            timeout=TIMEOUT
        )

        for it in (j2.get("data") or []):
            if (str(it.get("currency") or "")).upper() == "USDT":
                ab = it.get("available_balance")
                eq = it.get("equity")
                try:
                    perp = float(ab if ab not in (None, "") else (eq or 0.0))
                except:
                    perp = 0.0
                break
    except Exception as e:
        print("[BAL_BITMART_ERROR perp]", e)

    return round(spot, 8), round(perp, 8)

# ---- MEXC ----
def mexc_balances_usdt(api_key: str, api_secret: str) -> Tuple[float, float]:
    """
    Возвращает (spot_usdt, perp_usdt) для MEXC.
    На MEXC у нас тут только спот, поэтому perp = 0.0.
    Берём доступный (free) USDT на споте.
    """
    try:
        base = "https://api.mexc.com"
        ts = int(time.time() * 1000)
        recv = 20000
        # важно: подписываем именно ту же строку, которую отправляем
        qs = urlencode([("timestamp", ts), ("recvWindow", recv)])
        sign = hmac.new(api_secret.encode(), qs.encode(), hashlib.sha256).hexdigest()
        url = f"{base}/api/v3/account?{qs}&signature={sign}"

        j = http_json(
            "GET",
            url,
            headers={"X-MEXC-APIKEY": api_key, "Accept": "application/json"},
            timeout=TIMEOUT
        )

        spot = 0.0
        for b in (j.get("balances") or []):
            if (b.get("asset") or "").upper() == "USDT":
                # берём доступную часть (free), как и на других биржах
                spot = float(b.get("free") or 0.0)
                break

        return round(spot, 8), 0.0
    except Exception as e:
        print("[BAL_MEXC_ERROR]", e)
        return 0.0, 0.0

# ---- KuCoin ----
def _kc_passphrase_v3(api_secret: str, api_passphrase: str) -> str:
    return base64.b64encode(hmac.new(api_secret.encode("utf-8"),
                                     api_passphrase.encode("utf-8"),
                                     hashlib.sha256).digest()).decode("utf-8")

def _kc_signature_v3(api_secret: str, timestamp: str, method: str, path: str, body_str: str = "") -> str:
    prehash = f"{timestamp}{method}{path}{body_str}"
    return base64.b64encode(hmac.new(api_secret.encode("utf-8"),
                                     prehash.encode("utf-8"),
                                     hashlib.sha256).digest()).decode("utf-8")

def _kc_headers_v3(api_key: str, api_secret: str, api_passphrase: str,
                   method: str, path: str, body_str: str = "") -> Dict[str, str]:
    ts = str(int(time.time() * 1000))
    return {
        "KC-API-KEY": api_key,
        "KC-API-SIGN": _kc_signature_v3(api_secret, ts, method, path, body_str),
        "KC-API-TIMESTAMP": ts,
        "KC-API-PASSPHRASE": _kc_passphrase_v3(api_secret, api_passphrase),
        "KC-API-KEY-VERSION": "3",
        "Content-Type": "application/json",
        "Accept": "application/json",
    }

def kucoin_balances_usdt(api_key: str, api_secret: str, passphrase: str) -> Tuple[float, float]:
    """
    Возвращает (spot_usdt, perp_usdt) для KuCoin.
    SPOT:   GET https://api.kucoin.com/api/v1/accounts?type=trade&currency=USDT
    FUTURE: GET https://api-futures.kucoin.com/api/v1/account-overview?currency=USDT
    """
    spot = 0.0; perp = 0.0
    try:
        # SPOT
        path_s = "/api/v1/accounts?type=trade&currency=USDT"
        hs = _kc_headers_v3(api_key, api_secret, passphrase, "GET", path_s, "")
        js = http_json("GET", "https://api.kucoin.com"+path_s, headers=hs, timeout=TIMEOUT)
        for it in (js.get("data") or []):
            if (it.get("currency") or "").upper() == "USDT":
                try: spot += float(it.get("available") or 0.0)
                except: pass
    except Exception as e:
        print("[BAL_KUCOIN_ERROR spot]", e)

    try:
        # FUTURES
        path_f = "/api/v1/account-overview?currency=USDT"
        hf = _kc_headers_v3(api_key, api_secret, passphrase, "GET", path_f, "")
        jf = http_json("GET", "https://api-futures.kucoin.com"+path_f, headers=hf, timeout=TIMEOUT)
        data = jf.get("data") or {}
        def _f(x):
            try: return float(x or 0.0)
            except Exception: return 0.0
        perp = _f(data.get("availableBalance"))  # available USDT на деривативах
        # при желании можно учитывать equity/maxWithdraw — пока берём доступный баланс
    except Exception as e:
        print("[BAL_KUCOIN_ERROR perp]", e)

    return round(spot, 8), round(perp, 8)

# ===== Сканер (фоновый поток) =====
class ScanWorker(threading.Thread):
    def __init__(self, out_queue: "queue.Queue[Dict[str,Any]]",
                 min_spread_ref, min_vol_ref,
                 creds_ref=None,
                 show_transfers_getter: Callable[[], bool] | None = None,
                 selected_exchanges_getter: Callable[[], Dict[str, bool]] | None = None):

        super().__init__(daemon=True)
        self.creds_ref = creds_ref or (lambda ex: {})
        self.out_queue = out_queue
        self.stop_ev = threading.Event()
        self.min_spread_ref = min_spread_ref
        self.min_vol_ref = min_vol_ref
        self._xfer_cache: Dict[Tuple[str,str], Tuple[float, List[str]]] = {}
        self._xfer_ttl = 600.0
        self._show_transfers = show_transfers_getter or (lambda: True)

        self._ex_enabled = selected_exchanges_getter or (lambda: {
            "OKX": True, "Bybit": True, "Gate": True, "BitMart": True, "MEXC": True, "KuCoin": False
        })

        self.spread_stats: Dict[Tuple[str, str], deque] = {}
        # Флаг: как только по ключу был хотя бы один спред ≥ min_spread — начинаем собирать все
        self.spread_all_after_hit: Dict[Tuple[str, str], bool] = {}

        # --- небольшой вспомогательный пул для фоновых задач ---
        self._aux_pool = cf.ThreadPoolExecutor(max_workers=4)

        # Постоянный пул для загрузки рыночных данных (чтобы не создавать его на каждом цикле)
        self._scan_pool = cf.ThreadPoolExecutor(max_workers=12)

        # --- кеш медиан, чтобы не пересчитывать без нужды ---
        self._median_cache: Dict[Tuple[str, str], Tuple[int, float]] = {}  # {(sym, route): (n_len, median)}
        self._last_cycle_end = time.time()  # когда завершилась предыдущая итерация
        self._median_time_ms = 0.0

        # старт активного эпизода по ключу или None
        self.spread_episode_start: Dict[Tuple[str, str], float | None] = {}
        # очередь длительностей эпизодов по ключу
        self.spread_life: Dict[Tuple[str, str], deque] = {}
        self.hist = SpreadHistoryDB("spreads.db")

    def stop(self):
        self.stop_ev.set()
        try:
            self._aux_pool.shutdown(wait=False, cancel_futures=True)
            try:
                self._scan_pool.shutdown(wait=False, cancel_futures=True)
            except Exception:
                pass
        except Exception:
            pass

    def _fetch_all(self):
        en = {}
        try:
            en = self._ex_enabled() or {}
        except Exception:
            en = {}

        futs = {}

        if en.get("OKX", True):
            futs["okx_sp"] = self._scan_pool.submit(okx_spot_prices_vols)
            futs["okx_pp"] = self._scan_pool.submit(okx_perp_prices_vols)

        if en.get("Bybit", True):
            futs["by_lin"] = self._scan_pool.submit(bybit_linear_tickers)
            futs["by_sp"] = self._scan_pool.submit(bybit_spot_prices_vols)

        if en.get("Gate", True):
            futs["gt_sp"] = self._scan_pool.submit(gate_spot_prices_vols)
            futs["gt_pp"] = self._scan_pool.submit(gate_perp_prices_vols)

        if en.get("BitMart", True):
            futs["bm_sp"] = self._scan_pool.submit(bitmart_spot_prices_vols)
            futs["bm_pp"] = self._scan_pool.submit(bitmart_perp_prices_vols)

        if en.get("MEXC", True):
            futs["mx_sp"] = self._scan_pool.submit(mexc_spot_prices_vols)

        # >>> KUCOIN <<<
        if en.get("KuCoin", False):
            futs["kc_sp"] = self._scan_pool.submit(kucoin_spot_all_prices)
            futs["kc_pp"] = self._scan_pool.submit(kucoin_futures_all_usdt_prices)

        res = {}
        for k, f in futs.items():
            try:
                res[k] = f.result(timeout=min(TIMEOUT, 5))
            except Exception as e:
                print(f"[FETCH_ERR {k}] - {repr(e)}")
        return res


    def _withdraw_networks_cached(self, exchange_pair: tuple[str, str], base: str) -> list[str]:
        # exchange_pair = (spot_ex, perp_ex)
        try:
            if not self._show_transfers():
                return []
        except Exception:
            return []

        try:
            key = (f"{exchange_pair[0].upper()}->{exchange_pair[1].upper()}", base.upper())
            now = time.time()
            hit = self._xfer_cache.get(key)
            if hit and (now - hit[0] < self._xfer_ttl):
                return hit[1]

            nets = real_transfer_networks(exchange_pair[0], exchange_pair[1], base)  # <-- из networks.py
            self._xfer_cache[key] = (now, nets)
            return nets
        except Exception:
            return []

    def _transfer_label(self, route: str, std_symbol: str) -> str:
        try:
            if not self._show_transfers():
                return "выкл"
        except Exception:
            pass

        spot_ex, perp_ex = parse_route_exchanges(route)  # <-- из networks.py
        if not spot_ex or not perp_ex:
            return "—"
        base = std_symbol.split("/", 1)[0].upper() if "/" in std_symbol else std_symbol.upper()
        nets = self._withdraw_networks_cached((spot_ex, perp_ex), base)
        if nets:
            return f"OK ({', '.join(nets)})"
        # если реальных сетей нет/не удалось — используем форматер из модуля
        return transfer_networks_for(route, std_symbol)

    def _q75(self, dq: deque[float]) -> float:
        # 75-й перцентиль на небольшом буфере (до 64) — сортировки достаточно
        arr = sorted(map(float, dq))
        if not arr:
            return 0.0
        # позиция в стиле "inclusive"
        pos = 0.75 * (len(arr) - 1)
        lo = int(pos)
        hi = min(len(arr)-1, lo + 1)
        w = pos - lo
        return arr[lo] * (1 - w) + arr[hi] * w

    def _update_episode_and_note(self, key: Tuple[str, str], spread: float, min_spread: float) -> tuple[str | None, float | None]:
        """
        Обновляет состояние эпизода (start/stop, длительности) и
        формирует человекочитаемую строку для колонки "медиан":
        'median (avgLife — currAge)'. Возвращает (note, avg_life_seconds).
        """
        now = time.time()

        # 1) вычислим порог T
        dq = self.spread_stats.get(key)
        if dq and len(dq) >= 32:
            T = max(float(min_spread), float(self._q75(dq)))
        else:
            T = float(min_spread)

        # 2) текущая активность
        start = self.spread_episode_start.get(key)

        # 3) переходы автомата: без grace, без пропусков
        if spread >= T:
            if start is None:
                self.spread_episode_start[key] = now  # старт нового эпизода
        else:
            if start is not None:
                # завершаем эпизод
                dur = max(0.0, now - float(start))
                q = self.spread_life.get(key)
                if q is None:
                    q = deque(maxlen=1000)
                    self.spread_life[key] = q
                # учитываем только «не мусорные» эпизоды
                if dur >= float(MIN_EPISODE_SEC):
                    q.append(dur)
                    # Persist episode into history DB
                    try:
                        sym, route = key
                        self.hist.on_episode_close(sym, route, int(start), int(now))
                    except Exception:
                        pass
                self.spread_episode_start[key] = None  # сброс

        # 4) текущий возраст эпизода
        start = self.spread_episode_start.get(key)
        curr_age = (now - float(start)) if start is not None else 0.0

        # 5) среднее время жизни по накопленным эпизодам
        q = self.spread_life.get(key)

        avg_life = (sum(q) / len(q)) if (q and len(q) >= 20) else None

        # Показываем только если есть среднее (>=20 эпизодов).
        # Если среднего нет — НИЧЕГО не показываем (даже текущий возраст).
        if (avg_life is not None) and (float(avg_life) >= DISPLAY_MIN_AVG_LIFE_SEC):
            if curr_age > 0:
                note = f"({avg_life:.1f}s — {curr_age:.1f}s)"
            else:
                note = f"({avg_life:.1f}s)"
        else:
            note = None

        return note, avg_life

    def run(self):
        while not self.stop_ev.is_set():
            try:
                t0 = time.time()

                gap = t0 - self._last_cycle_end  # wall-gap со времени окончания прошлой итерации
                self._median_time_ms = 0.0


                R = self._fetch_all()
                okx_sp = R.get("okx_sp", {})
                okx_pp = R.get("okx_pp", {})
                by_sp = R.get("by_sp", {})
                by_lin = R.get("by_lin", {})
                gt_sp = R.get("gt_sp", {})
                gt_pp = R.get("gt_pp", {})
                bm_sp = R.get("bm_sp", {})
                bm_pp = R.get("bm_pp", {})
                mx_sp = R.get("mx_sp", {})
                kc_sp = R.get("kc_sp", {})
                kc_pp = R.get("kc_pp", {})

                touched_keys = set()


                def _prices(d):
                    return {k: float(v.get("price") or 0.0) for k, v in (d or {}).items()}

                def _vols(d):
                    return {k: float(v.get("vol") or 0.0) for k, v in (d or {}).items()}

                def _fund(d):
                    return {k: float(v.get("fundingRate")) for k, v in (d or {}).items()
                            if v.get("fundingRate") not in (None, "")}

                okx_sp_p, okx_sp_v = _prices(okx_sp), _vols(okx_sp)
                okx_pp_p, okx_pp_v = _prices(okx_pp), _vols(okx_pp)
                gt_sp_p, gt_sp_v = _prices(gt_sp), _vols(gt_sp)
                gt_pp_p, gt_pp_v = _prices(gt_pp), _vols(gt_pp)
                bm_sp_p, bm_sp_v = _prices(bm_sp), _vols(bm_sp)
                bm_pp_p, bm_pp_v = _prices(bm_pp), _vols(bm_pp)

                by_sp_p, by_sp_v = _prices(by_sp), _vols(by_sp)
                by_pp_p, by_pp_v = _prices(by_lin), _vols(by_lin)
                mx_sp_p, mx_sp_v = _prices(mx_sp), _vols(mx_sp)

                kc_sp_p, kc_sp_v = _prices(kc_sp), _vols(kc_sp)
                kc_pp_p, kc_pp_v = _prices(kc_pp), _vols(kc_pp)


                by_pp_fr = _fund(by_lin)
                gt_pp_fr = _fund(gt_pp)
                bm_pp_fr = _fund(bm_pp)
                okx_pp_fr = {}
                kc_pp_fr = _fund(kc_pp)

                SPOT = {"OKX": okx_sp_p, "Gate": gt_sp_p, "Bybit": by_sp_p, "BitMart": bm_sp_p, "MEXC": mx_sp_p, "KuCoin": kc_sp_p}
                SPOT_V = {"OKX": okx_sp_v, "Gate": gt_sp_v, "Bybit": by_sp_v, "BitMart": bm_sp_v, "MEXC": mx_sp_v, "KuCoin": kc_sp_v}

                PERP = {"Bybit": by_pp_p, "Gate": gt_pp_p, "OKX": okx_pp_p, "BitMart": bm_pp_p, "KuCoin": kc_pp_p}
                PERP_V = {"Bybit": by_pp_v, "Gate": gt_pp_v, "OKX": okx_pp_v, "BitMart": bm_pp_v, "KuCoin": kc_pp_v}

                FUND = {"Bybit": by_pp_fr, "Gate": gt_pp_fr, "OKX": okx_pp_fr, "BitMart": bm_pp_fr, "KuCoin": kc_pp_fr}

                # === NEXT funding time (ms) из фидов, если биржа его даёт ===
                def _next_ts(d):
                    out = {}
                    for k, v in (d or {}).items():  # v — вложенный словарь по символу
                        ts = v.get("nextFundingTime") or v.get("funding_time")
                        if ts not in (None, "", 0):
                            try:
                                out[k] = int(ts)  # уже в миллисекундах
                            except Exception:
                                pass
                    return out

                NEXT = {
                    "Bybit": _next_ts(by_lin),  # by_lin — исходный дикт из market_info.bybit_linear_tickers()
                    "Gate": {},  # для Gate считаем отдельно через _gate_next_funding_ts()
                    "OKX": {},  # у OKX не берём next, оставляем общий 8h слот
                    "BitMart": _next_ts(bm_pp),  # bm_pp — исходный дикт из market_info.bitmart_perp_prices_vols()
                    "KuCoin": _next_ts(kc_pp),
                }

                rows = []
                min_spread = float(self.min_spread_ref() or 0.0)
                min_vol = float(self.min_vol_ref() or 0.0)

                def push(route, sym, sp_price, pp_price, vol_sp, vol_pp, fr=None, next_ts=None):
                    if sp_price <= 0 or pp_price <= 0:
                        return

                    if (vol_sp or 0.0) < min_vol or (vol_pp or 0.0) < min_vol:
                        return

                    spread = (pp_price / sp_price - 1.0) * 100.0
                    # Сохраняем тик в историю (все тики с вал. ценами и объёмами)
                    try:
                        self.hist.on_tick(int(time.time()), sym, route, float(spread), True)
                    except Exception:
                        pass

                    # --- КЛЮЧ ДЛЯ СТАТИСТИКИ ---
                    key = (sym, route)

                    touched_keys.add(key)

                    # --- РЕШЕНИЕ: добавлять ли этот спред в буфер? ---
                    # 1) если по ключу уже был «хит» (>= min_spread), то собираем вообще все спреды
                    # 2) если «хита» ещё не было, то добавляем только спреды ≥ min_spread
                    hit = self.spread_all_after_hit.get(key, False)
                    should_collect = (spread >= min_spread) or hit

                    if should_collect:
                        dq = self.spread_stats.get(key)
                        if dq is None:
                            dq = deque(maxlen=64)  # ограничение размера
                            self.spread_stats[key] = dq
                        dq.append(float(spread))

                        # Если впервые поймали «хит» — помечаем, что дальше собираем все
                        if not hit and spread >= min_spread:
                            self.spread_all_after_hit[key] = True

                    # --- Эпизоды (время жизни) и подпись к медиане ---
                    life_note, _avg_life = self._update_episode_and_note(key, spread, min_spread)

                    if spread < min_spread:
                        return

                    # --- Медиана: пересчитываем на каждом тике при len >= 50 ---
                    dq = self.spread_stats.get(key)
                    median_val = None
                    if dq is not None and len(dq) >= 50:
                        _t_m0 = time.time()
                        m = float(statistics.median(dq))
                        _t_m1 = time.time()
                        self._median_time_ms += (_t_m1 - _t_m0) * 1000.0
                        # можно хранить в кэше для статистики/диагностики, но не полагаться на длину
                        self._median_cache[key] = (len(dq), m)
                        median_val = m

                    # Соберём display-строку
                    if median_val is None:
                        profit_note = None
                    else:
                        profit_note = f"{median_val:.3f}"
                    # 12h-нота из истории
                    try:
                        hist_note = self.hist.short_window_note(sym, route, hours=2, thr=3.0)
                        profit_note = hist_note if not profit_note else f"{profit_note} | {hist_note}"
                    except Exception:
                        pass

                    if "Gate perp" in route and not next_ts:
                        nxt = _gate_next_funding_ts(sym)  # это может подождать
                    else:
                        nxt = next_ts
                    # ---- текущий возраст эпизода (для фильтра в GUI)
                    st = self.spread_episode_start.get(key)
                    curr_age = (time.time() - float(st)) if st is not None else 0.0

                    rows.append({
                        "symbol": sym, "route": route,
                        "spot": float(sp_price), "perp": float(pp_price),
                        "spread": spread, "profit": median_val, "profit_note": profit_note,
                        "funding": fr,
                        "funding_next_ts": nxt,
                        "vol_spot": vol_sp, "vol_perp": vol_pp,
                        "transfer": self._transfer_label(route, sym),
                        "avg_life": _avg_life,
                        "curr_age": curr_age,
                    })



                for spot_ex, spot_map in SPOT.items():
                    if not spot_map: continue
                    for perp_ex, perp_map in PERP.items():
                        if spot_ex == perp_ex or not perp_map: continue
                        route = f"{spot_ex} spot \u2192 {perp_ex} perp"
                        for sym, sp in spot_map.items():
                            pp = perp_map.get(sym)
                            if not pp: continue
                            vol_sp = (SPOT_V.get(spot_ex) or {}).get(sym, 0.0)
                            vol_pp = (PERP_V.get(perp_ex) or {}).get(sym, 0.0)
                            fr = (FUND.get(perp_ex) or {}).get(sym)
                            next_ts = (NEXT.get(perp_ex, {}) or {}).get(sym) if perp_ex != "Gate" else None
                            push(route, sym, sp, pp, vol_sp, vol_pp, fr, next_ts)

                def _sort_key(r):
                    p = r.get("profit")
                    # None -> очень маленькое число, чтобы не ломать сравнение
                    p = -1e18 if (p is None or p == "" or p == "NaN") else float(p)
                    return (p, float(r.get("spread") or 0.0))

                rows.sort(key=_sort_key, reverse=True)

                # --- Завершим эпизоды, которые не встретились в этом цикле ---
                now = time.time()
                for k, start in list(self.spread_episode_start.items()):
                    if start is not None and k not in touched_keys:
                        dur = max(0.0, now - float(start))
                        q = self.spread_life.get(k) or deque(maxlen=1000)
                        if dur >= float(MIN_EPISODE_SEC):
                            q.append(dur)
                            try:
                                self.hist.on_episode_close(k[0], k[1], int(start), int(now))
                            except Exception:
                                pass
                        self.spread_life[k] = q
                        self.spread_episode_start[k] = None

                prices = {
                    "OKX": {"spot": okx_sp_p, "perp": okx_pp_p},
                    "Gate": {"spot": gt_sp_p, "perp": gt_pp_p},
                    "Bybit": {"spot": by_sp_p, "perp": by_pp_p},
                    "BitMart": {"spot": bm_sp_p, "perp": bm_pp_p},
                    "MEXC": {"spot": mx_sp_p, "perp": {}},  # у MEXC только spot
                    "KuCoin": {"spot": kc_sp_p, "perp": kc_pp_p},
                }
                payload = {"rows": rows, "prices": prices, "ts": time.time()}

                try:
                    while True: self.out_queue.get_nowait()
                except queue.Empty:
                    pass
                self.out_queue.put(payload)

                dt = time.time() - t0

                # --- простой "светофор" по времени цикла ---
                # зелёный: быстро; жёлтый: средне; красный: долго
                try:
                    thr_green = 0.30  # сек
                    thr_yellow = 0.80  # сек
                    if dt <= thr_green:
                        lvl = "GREEN"
                    elif dt <= thr_yellow:
                        lvl = "YELLOW"
                    else:
                        lvl = "RED"
                    print(
                        f"{datetime.datetime.now().strftime('%Y-%m-%d %H:%M:%S')} [SCAN {lvl}] "
                        f"dt={dt:.3f}s gap={gap:.3f}s rows={len(rows)} "
                        f"keys={len(self.spread_stats)} med={len(self._median_cache)} "
                        f"t_median={self._median_time_ms:.1f}ms")

                except Exception:
                    pass
                self._last_cycle_end = time.time()
                self.stop_ev.wait(max(0.0, SCAN_PERIOD_SEC - dt))
            except Exception:
                time.sleep(SCAN_PERIOD_SEC)

class HotRowThread(threading.Thread):
    """Опрос одной пары раз в period секунд и перерисовка соответствующей строки в таблице."""
    def __init__(self, app, route: str, symbol: str, *,
                 spot_ex: str, perp_ex: str,
                 threshold_pct: float = 5.0, period: float = 0.5):
        super().__init__(daemon=True)
        self.app = app
        self.route = route
        self.symbol = symbol
        self.spot_ex = spot_ex
        self.perp_ex = perp_ex
        self.period = float(period)
        self.thr = float(threshold_pct)
        self.stop_ev = threading.Event()
        self.last = None  # (spot, perp, spread)

    def stop(self):
        self.stop_ev.set()

    def run(self):
        below_once = False
        while not self.stop_ev.is_set():
            s = _fast_price(self.spot_ex, "spot", self.symbol)
            p = _fast_price(self.perp_ex, "perp", self.symbol)
            sp = None
            if s and p:
                sp = (p / s - 1.0) * 100.0
                self.last = (s, p, sp)
                # перерисовка строки в UI-потоке
                self.app.after(0, self.app._apply_hot_update, self.route, self.symbol, s, p, sp)

            # условие остановки: N подряд тиков ниже порога ИЛИ нет цен
            if not hasattr(self, "below_cnt"):
                self.below_cnt = 0

            if sp is None:
                # пропуск котировки считаем как «ниже порога», чтобы поток не висел бесконечно
                self.below_cnt += 1
            elif sp < self.thr:
                self.below_cnt += 1
            else:
                self.below_cnt = 0

            # порог подряд: сейчас у тебя 5 — оставь или поменяй на нужное число
            if self.below_cnt >= 5:
                break

            time.sleep(self.period)

        # финализация в UI-потоке
        self.app.after(0, self.app._hot_stop, self.route, self.symbol)


# ======= GUI =======
class App(tk.Tk):
    def __init__(self):
        super().__init__()
        self.title(APP_TITLE); self.geometry("1400x980")

        self._op_enter_pool = cf.ThreadPoolExecutor(max_workers=1, thread_name_prefix="enter")
        self._op_exit_pool = cf.ThreadPoolExecutor(max_workers=1, thread_name_prefix="exit")

        # Прогрев HTTP-сессий для уменьшения холодной задержки
        try:
            self.after(100, self._warm_http_sessions)
        except Exception:
            pass

        # API-ключи
        self.okx_key=tk.StringVar(); self.okx_sec=tk.StringVar(); self.okx_pass=tk.StringVar()
        self.by_key=tk.StringVar();  self.by_sec=tk.StringVar()
        self.gt_key=tk.StringVar();  self.gt_sec=tk.StringVar()
        self.bm_key=tk.StringVar();  self.bm_sec=tk.StringVar(); self.bm_memo=tk.StringVar()
        self.mx_key = tk.StringVar()
        self.mx_sec = tk.StringVar()
        # KuCoin (key/secret/passphrase)
        self.kc_key = tk.StringVar()
        self.kc_sec = tk.StringVar()
        self.kc_pass = tk.StringVar()

        self._load_creds_from_file()

        # параметры
        self.min_spread=tk.DoubleVar(value=DEFAULT_MIN_SPREAD)
        self.budget=tk.DoubleVar(value=DEFAULT_BUDGET)
        self._exit_loop_enabled = tk.BooleanVar(value=True)
        self.fee_bps=tk.IntVar(value=DEFAULT_FEE_BPS)
        self.min_vol=tk.DoubleVar(value=DEFAULT_MIN_VOL_USDT)
        # чекбокс "Антифантом" (вкл по умолчанию)
        self.chk_antighost = tk.BooleanVar(value=True)

        # фильтр по биржам
        self.chk_okx=tk.BooleanVar(value=False)
        self.chk_byb=tk.BooleanVar(value=False)
        self.chk_gate=tk.BooleanVar(value=False)
        self.chk_bm=tk.BooleanVar(value=False)
        self.chk_mexc = tk.BooleanVar(value=False)
        self.chk_kucoin = tk.BooleanVar(value=False)

        # --- автоторговля (только тест-режим пока) ---
        self.auto_state = tk.StringVar(value="остановлено")  # текст в UI
        self.entry_overrides = {}  # планы входа по тикеру: {(route, symbol): {...}}
        self.exit_plans = {}  # планы выхода по тикеру: {(route, symbol): {...}}
        self.active_entries = set()  # {(route, symbol)} — пары, для которых уже идёт набор
        # --- Hot-rows (горячая перерисовка строк) ---
        self.HOT_THR = 2.0       # % порог включения/отключения
        self.HOT_PERIOD = 0.2    # период опроса одной пары, сек
        self.HOT_MAX = 20      # максимум одновременно активных hot-строк
        self._hot_threads: Dict[Tuple[str,str], HotRowThread] = {}  # {(route, symbol): thread}

        # Пауза/плей для перерисовки таблиц
        self.table_paused = tk.BooleanVar(value=False)
        self.pause_btn_txt = tk.StringVar(value='⏸ Пауза')
        self.auto_running = False  # общий флаг
        self.test_limit = tk.IntVar(value=3)  # кол-во тестовых сделок
        self._auto_stop_ev = threading.Event()  # стоп-сигнал
        self._auto_threads = set()  # фоновые потоки вотчерoв
        self.test_positions: Dict[Tuple[str, str], Dict[str, Any]] = {}  # {(route, symbol): {...}}
        self._test_lock = Lock()

        # сортировка
        self.sort_col="profit"
        self.sort_desc=True

        # данные
        self.all_rows:List[Dict[str,Any]]=[]
        self.rows:List[Dict[str,Any]]=[]
        self.last_prices:Dict[str, Dict[str, Dict[str,float]]] = {}
        self.positions:Dict[Tuple[str,str], Dict[str,Any]] = {}
        # Чёрный список пар (route, symbol)
        self.blacklist = set()
        self._load_blacklist()

        self.closed_trades: List[Dict[str, Any]] = []  # закрытые сделки за сессию
        # --- Лимит: не более одной ноги на биржу ---
        self._ex_busy_lock = Lock()     # импорт Lock уже есть в проекте
        # Резервации на время входа (пока позиция ещё не попала в self.positions)
        # ключ словаря: "OKX" / "Gate" / "KuCoin" и т.п.
        # значение: кортеж-владелец (route, symbol)
        self._ex_reservations = {}


        # --- позиционный тикер (отдельный таймер + фоновые запросы цен) ---
        self.pos_refresh_ms = 1000  # период перерисовки позиций, мс (можешь менять)
        self._pos_prices: Dict[Tuple[str, str], Dict[str, float]] = {}  # {(route, symbol): {"spot": cS, "perp": cP}}
        self._pos_lock = Lock()
        self._pos_executor = cf.ThreadPoolExecutor(max_workers=8)  # фоновая загрузка цен
        self.after(self.pos_refresh_ms, self._positions_tick)

        # Сессионная статистика по закрытым сделкам
        self.session_pnl_usdt = 0.0
        self.session_wins = 0
        self.session_losses = 0
        self.session_capital_usdt = 0.0

        # балансы
        self.balances: Dict[str, Dict[str, float]] = {
            "OKX": {"spot": 0.0, "perp": 0.0},
            "Bybit": {"spot": 0.0, "perp": 0.0},
            "Gate": {"spot": 0.0, "perp": 0.0},
            "BitMart": {"spot": 0.0, "perp": 0.0},
            "MEXC": {"spot": 0.0, "perp": 0.0},
            "KuCoin": {"spot": 0.0, "perp": 0.0},
        }

        # логер
        self._init_logger()

        # UI
        self._build_ui()

        # сканер
        self.scan_q: "queue.Queue[Dict[str,Any]]" = queue.Queue(maxsize=1)
        self.scanner = ScanWorker(
            self.scan_q,
            min_spread_ref=lambda: float(self.min_spread.get() or 0),
            min_vol_ref=lambda: float(self.min_vol.get() or 0),
            creds_ref=lambda ex: self._creds_for(ex),
            show_transfers_getter=self.show_transfers.get,
            selected_exchanges_getter=lambda: {
                "OKX": self.chk_okx.get(),
                "Bybit": self.chk_byb.get(),
                "Gate": self.chk_gate.get(),
                "BitMart": self.chk_bm.get(),
                "MEXC": self.chk_mexc.get(),
                "KuCoin": self.chk_kucoin.get(),
            }
        )
        self.scanner.start()
        self.after(50, self._drain_queue)

        t_exit = threading.Thread(target=self._auto_exit_loop, daemon=True)
        t_exit.start()
        self._funding_updating = False
        self.after(5 * 60 * 1000, self._funding_update_loop)

        self.protocol("WM_DELETE_WINDOW", self._on_close)

    def _warm_http_sessions(self):
        """Лёгкий прогрев DNS/TLS и keep-alive в постоянных воркерах."""

        def _warm_job():
            try:
                # быстрые, дешёвые GET к тикерам (таймаути короткие)
                _ = http_json("GET", "https://api.bybit.com/v5/market/time", timeout=1.0)
            except Exception:
                pass
            try:
                _ = http_json("GET", "https://www.okx.com/api/v5/public/time", timeout=1.0)
            except Exception:
                pass
            try:
                _ = http_json("GET", "https://api.gateio.ws/api/v4/spot/currencies", timeout=1.0)
            except Exception:
                pass
            try:
                _ = http_json("GET", "https://api-cloud.bitmart.com/system/time", timeout=1.0)
            except Exception:
                pass
            try:
                _ = http_json("GET", "https://api.mexc.com/api/v3/time", timeout=1.0)
            except Exception:
                pass

        # прогреем обе очереди, чтобы у каждого воркера «проснулась» thread-local Session
        try:
            self._op_enter_pool.submit(_warm_job)
        except Exception:
            pass
        try:
            self._op_exit_pool.submit(_warm_job)
        except Exception:
            pass

    def _on_toggle_transfers(self):
        # моментально перерисуем: текущие строки уже содержат текст в поле "перевод",
        # но новые строки будут собираться с учётом флага
        try:
            self._repaint_tables()  # если есть свой метод перерисовки
        except Exception as e:
            print(e)
            pass

    def _collect_creds_for_save(self) -> dict:
        return {
            "OKX": {"key": self.okx_key.get().strip(), "secret": self.okx_sec.get().strip(),
                    "pass": self.okx_pass.get().strip()},
            "Bybit": {"key": self.by_key.get().strip(), "secret": self.by_sec.get().strip()},
            "Gate": {"key": self.gt_key.get().strip(), "secret": self.gt_sec.get().strip()},
            "BitMart": {"key": self.bm_key.get().strip(), "secret": self.bm_sec.get().strip(),
                        "memo": self.bm_memo.get().strip()},
            "MEXC": {"key": self.mx_key.get().strip(), "secret": self.mx_sec.get().strip()},
            "KuCoin": {"key": self.kc_key.get().strip(),
                       "secret": self.kc_sec.get().strip(),
                       "pass": self.kc_pass.get().strip()},
        }

    def _apply_creds_from_dict(self, d: dict) -> None:
        try:
            okx = d.get("OKX", {})
            self.okx_key.set(okx.get("key", "")); self.okx_sec.set(okx.get("secret", "")); self.okx_pass.set(okx.get("pass", ""))
            byb = d.get("Bybit", {})
            self.by_key.set(byb.get("key", "")); self.by_sec.set(byb.get("secret", ""))
            gt = d.get("Gate", {})
            self.gt_key.set(gt.get("key", "")); self.gt_sec.set(gt.get("secret", ""))
            bm = d.get("BitMart", {})
            self.bm_key.set(bm.get("key", "")); self.bm_sec.set(bm.get("secret", "")); self.bm_memo.set(bm.get("memo", ""))
            mx = d.get("MEXC", {})
            self.mx_key.set(mx.get("key", ""))
            self.mx_sec.set(mx.get("secret", ""))
            kc = d.get("KuCoin", {})
            self.kc_key.set(kc.get("key", ""))
            self.kc_sec.set(kc.get("secret", ""))
            self.kc_pass.set(kc.get("pass", ""))
        except Exception as e:
            print(e)
            print(f"Ошибка применения сохраненных ключей: {e}")

    def _save_creds_to_file(self) -> None:
        try:
            data = self._collect_creds_for_save()
            tmp = CREDS_JSON + ".tmp"
            with open(tmp, "w", encoding="utf-8") as f:
                json.dump(data, f, ensure_ascii=False, indent=2)
            os.replace(tmp, CREDS_JSON)
            print(f"Сохранено в {CREDS_JSON}")
        except Exception as e:
            print(e)
            print(f"Не удалось сохранить: {e}")

    def _load_creds_from_file(self) -> None:
        try:
            if os.path.exists(CREDS_JSON):
                with open(CREDS_JSON, "r", encoding="utf-8") as f:
                    data = json.load(f)
                self._apply_creds_from_dict(data)
        except Exception as e:
            print(e)
            print(f"Не удалось загрузить {CREDS_JSON}: {e}")

    # ----- logger -----
    def _init_logger(self):
        self.logger = logging.getLogger("arb")
        self.logger.setLevel(logging.INFO)
        fh = RotatingFileHandler("trades.jsonl", maxBytes=1_000_000, backupCount=3, encoding="utf-8")
        fh.setFormatter(logging.Formatter("%(message)s"))
        sh = logging.StreamHandler(); sh.setFormatter(logging.Formatter("%(message)s"))
        self.logger.addHandler(fh); self.logger.addHandler(sh)

    def log_json(self, payload: Dict[str,Any]):
        try: self.logger.info(json.dumps(payload, ensure_ascii=False))
        except Exception: self.logger.info(str(payload))

    def _open_transfer_center(self):
        # Балансы: сначала пробуем из движка, без диалогов
        def _balances_now():
            try:
                import unified_transfer as ut
                return ut.get_balances(interactive_fallback=False)  # словарь {"Bybit": 123.45, ...}
            except Exception:
                return {}

        # Что сделать после переводов (например, обновить твои виджеты с балансами)
        def _refresh():
            try:
                self._reload_balances()  # если у тебя есть такой метод – ок; если нет, можно оставить пусто
            except Exception:
                pass

        open_transfer_center(parent=self, balance_fetcher=_balances_now, refresh_cb=_refresh)

    # ----- UI -----
    def _open_keys_dialog(self):
        """Модальное окно с полями ключей (показывает введённые, пустые — как пустые)."""
        win = tk.Toplevel(self)
        win.title("API-ключи")
        win.transient(self)
        win.grab_set()
        win.geometry("760x1000")

        # --- ПРОКРУТКА (Canvas + Frame + Scrollbar) ---
        container = ttk.Frame(win);
        container.pack(fill=tk.BOTH, expand=True, padx=12, pady=12)

        canvas = tk.Canvas(container, highlightthickness=0)
        vsb = ttk.Scrollbar(container, orient="vertical", command=canvas.yview)
        canvas.configure(yscrollcommand=vsb.set)

        vsb.pack(side=tk.RIGHT, fill=tk.Y)
        canvas.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)

        frm = ttk.Frame(canvas)
        frm_id = canvas.create_window((0, 0), window=frm, anchor="nw")

        def _on_frame_config(event=None):
            # ширина области = ширине канваса
            canvas.itemconfig(frm_id, width=canvas.winfo_width())
            canvas.configure(scrollregion=canvas.bbox("all"))

        frm.bind("<Configure>", _on_frame_config)

        # прокрутка колесом мыши
        def _on_mousewheel(event):
            delta = -1 if event.delta > 0 else 1  # Windows/macOS
            canvas.yview_scroll(delta * 3, "units")

        # Windows/macOS
        win.bind_all("<MouseWheel>", _on_mousewheel)
        # Linux (X11)
        win.bind_all("<Button-4>", lambda e: canvas.yview_scroll(-3, "units"))
        win.bind_all("<Button-5>", lambda e: canvas.yview_scroll(+3, "units"))

        row = 0

        def _row(lbl, var, width=38, show=None):
            nonlocal row
            ttk.Label(frm, text=lbl).grid(row=row, column=0, sticky="w", pady=3)
            e = ttk.Entry(frm, textvariable=var, width=width, show=show)
            e.grid(row=row, column=1, sticky="we", padx=(8, 0))
            row += 1
            return e

        # OKX
        ttk.Label(frm, text="OKX").grid(row=row, column=0, sticky="w", pady=(6, 3));
        row += 1
        _row("key", self.okx_key);
        _row("secret", self.okx_sec, show="*");
        _row("passphrase", self.okx_pass, width=24, show="*")

        # Bybit
        ttk.Label(frm, text="Bybit").grid(row=row, column=0, sticky="w", pady=(10, 3));
        row += 1
        _row("key", self.by_key);
        _row("secret", self.by_sec, show="*")

        # Gate
        ttk.Label(frm, text="Gate").grid(row=row, column=0, sticky="w", pady=(10, 3));
        row += 1
        _row("key", self.gt_key);
        _row("secret", self.gt_sec, show="*")

        # BitMart
        ttk.Label(frm, text="BitMart").grid(row=row, column=0, sticky="w", pady=(10, 3));
        row += 1
        _row("key", self.bm_key);
        _row("secret", self.bm_sec, show="*");
        _row("memo", self.bm_memo, width=24, show="*")

        # MEXC
        ttk.Label(frm, text="MEXC").grid(row=row, column=0, sticky="w", pady=(10, 3));
        row += 1
        _row("key", self.mx_key);
        _row("secret", self.mx_sec, show="*")

        # KuCoin
        ttk.Label(frm, text="KuCoin").grid(row=row, column=0, sticky="w", pady=(10, 3));
        row += 1
        _row("key", self.kc_key);
        _row("secret", self.kc_sec, show="*");
        _row("passphrase", self.kc_pass, width=24, show="*")

        # Кнопки
        btns = ttk.Frame(win);
        btns.pack(fill=tk.X, padx=12, pady=(0, 12))

        def _save_and_close():
            self._save_creds_to_file()
            win.destroy()

        ttk.Button(btns, text="Сохранить ключи", command=_save_and_close).pack(side=tk.RIGHT, padx=6)
        ttk.Button(btns, text="Закрыть", command=win.destroy).pack(side=tk.RIGHT)
        btns.pack(fill=tk.X, padx=12, pady=(0, 12))



    def _build_ui(self):
        # Ключи

        keysf = ttk.LabelFrame(self, text="Ключи")
        keysf.pack(fill=tk.X, padx=8, pady=(6,6))
        ttk.Button(keysf, text="Ключи…", command=self._open_keys_dialog).pack(side=tk.LEFT, padx=6)
        ttk.Button(keysf, text="Переводы $…", command=self._open_transfer_center).pack(side=tk.LEFT, padx=6)


        # Параметры и действия
        ctrl=ttk.LabelFrame(self, text="Параметры и действия"); ctrl.pack(fill=tk.X,padx=8,pady=(0,6))
        row1 = ttk.Frame(ctrl)
        row1.pack(fill=tk.X)
        ttk.Label(row1,text="Мин. спред %").pack(side=tk.LEFT)
        ttk.Entry(row1,width=6,textvariable=self.min_spread).pack(side=tk.LEFT,padx=6)
        ttk.Label(row1,text="Мин. объём 24ч, USDT").pack(side=tk.LEFT)
        ttk.Entry(row1,width=10,textvariable=self.min_vol).pack(side=tk.LEFT,padx=6)
        ttk.Label(row1,text="Сумма на НОГУ (USDT)").pack(side=tk.LEFT)
        ttk.Entry(row1,width=8,textvariable=self.budget).pack(side=tk.LEFT,padx=6)
        ttk.Label(row1,text="Комиссии, б.п.").pack(side=tk.LEFT)
        ttk.Entry(row1,width=6,textvariable=self.fee_bps).pack(side=tk.LEFT,padx=6)
        ttk.Button(row1,text="Войти (из таблицы)",command=self._enter_from_table).pack(side=tk.LEFT,padx=6)
        ttk.Button(row1,text="Закрыть (из таблицы)",command=self._close_from_table).pack(side=tk.LEFT,padx=6)
        ttk.Button(row1,text="Закрыть (из позиций)",command=self._close_from_positions).pack(side=tk.LEFT,padx=6)


        # --- чекбокс "Показывать переводы" ---
        self.show_transfers = tk.BooleanVar(value=False)  # по умолчанию выкл
        ttk.Checkbutton(row1,
                        text="Показывать переводы",
                        variable=self.show_transfers,
                        command=getattr(self, "_on_toggle_transfers", lambda: None)
                        ).pack(side=tk.LEFT, padx=6)

        # --- строка чекбоксов под "Мин. спред" ---
        row2 = ttk.Frame(ctrl)
        row2.pack(side=tk.TOP, fill=tk.X, padx=0, pady=(4, 0), anchor="w")

        # ---- План входа для выбранного ряда (пер-тиковый слайс) ----
        planf = ttk.LabelFrame(self, text="План входа для выбранного ряда")
        planf.pack(fill=tk.X, padx=8, pady=(4, 6))
        self.plan_in = tk.DoubleVar(value=3.0)
        self.plan_sum = tk.DoubleVar(value=100.0)
        self.plan_slice = tk.DoubleVar(value=20.0)
        ttk.Label(planf, text="Вход ≥ %").pack(side=tk.LEFT, padx=(8,4))
        ttk.Entry(planf, width=6, textvariable=self.plan_in).pack(side=tk.LEFT)
        ttk.Label(planf, text="Сумма $ (на ногу)").pack(side=tk.LEFT, padx=(12,4))
        ttk.Entry(planf, width=8, textvariable=self.plan_sum).pack(side=tk.LEFT)
        ttk.Label(planf, text="Слайс $").pack(side=tk.LEFT, padx=(12,4))
        ttk.Entry(planf, width=6, textvariable=self.plan_slice).pack(side=tk.LEFT)
        ttk.Button(planf, text="Сохранить вход для выделенного", command=self._save_entry_plan_for_selected).pack(side=tk.LEFT, padx=(12,6))
        ttk.Button(planf, text="Очистить", command=self._clear_entry_plan_for_selected).pack(side=tk.LEFT, padx=6)

        # ---- Автовход (глобально) ----
        # --- переменные автоворхода (должны быть до виджетов) ---
        self.auto_enter_enabled = tk.BooleanVar(value=False)
        self.auto_enter_pct = tk.DoubleVar(value=8.0)
        self.auto_enter_sum = tk.DoubleVar(value=100.0)
        self.auto_enter_slice = tk.DoubleVar(value=20.0)
        self._ae_state = {}
        autoin = ttk.LabelFrame(self, text="Автовход (глобально)")
        autoin.pack(fill=tk.X, padx=8, pady=(0, 6))

        ttk.Checkbutton(
            autoin, text="Включить", variable=self.auto_enter_enabled
        ).pack(side=tk.LEFT, padx=(8, 6))

        ttk.Label(autoin, text="Вход ≥ %").pack(side=tk.LEFT, padx=(8, 4))
        ttk.Entry(autoin, width=6, textvariable=self.auto_enter_pct).pack(side=tk.LEFT)

        ttk.Label(autoin, text="Сумма $ (на ногу)").pack(side=tk.LEFT, padx=(12, 4))
        ttk.Entry(autoin, width=8, textvariable=self.auto_enter_sum).pack(side=tk.LEFT)

        ttk.Label(autoin, text="Слайс $").pack(side=tk.LEFT, padx=(12, 4))
        ttk.Entry(autoin, width=6, textvariable=self.auto_enter_slice).pack(side=tk.LEFT)

        # ---- Автовыход по слайсам для открытой позиции ----
        exitf = ttk.LabelFrame(self, text="Автовыход (для выбранной позиции)")
        exitf.pack(fill=tk.X, padx=8, pady=(0, 6))
        self.exit_pct = tk.DoubleVar(value=0.5)
        self.exit_slice = tk.DoubleVar(value=20.0)

        ttk.Checkbutton(exitf, text="Включить", variable=self._exit_loop_enabled).pack(side=tk.LEFT, padx=(8,6))
        ttk.Label(exitf, text="Выход ≤ %").pack(side=tk.LEFT, padx=(8,4))
        ttk.Entry(exitf, width=6, textvariable=self.exit_pct).pack(side=tk.LEFT)
        ttk.Label(exitf, text="Слайс $").pack(side=tk.LEFT, padx=(12,4))
        ttk.Entry(exitf, width=6, textvariable=self.exit_slice).pack(side=tk.LEFT)
        ttk.Button(exitf, text="Сохранить выход для выбранной позиции", command=self._save_exit_plan_for_selected).pack(side=tk.LEFT, padx=(12,6))
        ttk.Button(row1, text="Добавить в ЧС", command=self._blacklist_selected).pack(side=tk.LEFT, padx=6)

        # фильтрация спредов (по средней жизни и текущему возрасту)
        self.filter_by_life = tk.BooleanVar(value=True)
        ttk.Checkbutton(row2,
                        text="Фильтрация спредов",
                        variable=self.filter_by_life,
                        command=self._refresh_table).pack(side=tk.LEFT, padx=(0, 12))

        # антифантом: двойная перепроверка спреда перед входом/выходом
        ttk.Checkbutton(row2,
                        text="Антифантом",
                        variable=self.chk_antighost).pack(side=tk.LEFT)

        # === Автоторговля ===
        auto = ttk.LabelFrame(self, text="Автоторговля")
        auto.pack(fill=tk.X, padx=8, pady=(0, 6))

        # слева — индикатор состояния
        ttk.Label(auto, textvariable=self.auto_state, width=12).pack(side=tk.LEFT, padx=6)

        # кнопки управления
        ttk.Button(auto, text="Запустить", command=self._auto_start).pack(side=tk.LEFT, padx=6)
        ttk.Button(auto, text="Остановить", command=self._auto_stop).pack(side=tk.LEFT, padx=6)
        ttk.Button(auto, textvariable=self.pause_btn_txt, command=self._toggle_pause).pack(side=tk.LEFT, padx=(20, 6))
        ttk.Button(auto, text="Начать тестовую", command=self._auto_start_test).pack(side=tk.LEFT, padx=(20, 6))

        # ввод лимита тестовых сделок
        ttk.Label(auto, text="Количество тестовых сделок").pack(side=tk.LEFT, padx=(8, 4))
        ttk.Spinbox(auto, from_=1, to=999, width=5, textvariable=self.test_limit).pack(side=tk.LEFT)

        # ==== Балансы ====
        balf = ttk.LabelFrame(self, text="Балансы (USDT)")
        balf.pack(fill=tk.X, padx=8, pady=(0,6))
        self.bal_tree = ttk.Treeview(balf, columns=("ex","spot","perp"), show="headings", height=4)
        self.bal_tree.heading("ex", text="Биржа"); self.bal_tree.column("ex", width=140, anchor=tk.W)
        self.bal_tree.heading("spot", text="Spot USDT"); self.bal_tree.column("spot", width=140, anchor=tk.E)
        self.bal_tree.heading("perp", text="Perp USDT"); self.bal_tree.column("perp", width=140, anchor=tk.E)
        self.bal_tree.pack(side=tk.LEFT, fill=tk.X, expand=True)
        bscroll = ttk.Scrollbar(balf, orient="vertical", command=self.bal_tree.yview)
        self.bal_tree.configure(yscrollcommand=bscroll.set)
        bscroll.pack(side=tk.LEFT, fill=tk.Y, padx=(2, 0))
        ttk.Button(balf, text="Обновить балансы", command=self.refresh_balances).pack(side=tk.RIGHT, padx=8, pady=4)
        self._render_balances()

        # Подпись для общего итога
        self.total_lbl = tk.StringVar(value="Итого : —")
        ttk.Label(balf, textvariable=self.total_lbl).pack(side=tk.RIGHT, padx=8, pady=4)

        # Фильтр по биржам
        ex=ttk.LabelFrame(self, text="Биржи (показывать маршруты только между отмеченными)")
        ex.pack(fill=tk.X, padx=8, pady=(0,6))
        def on_toggle(): self._refresh_table()
        ttk.Checkbutton(ex,text="OKX",     variable=self.chk_okx,  command=on_toggle).pack(side=tk.LEFT,padx=6)
        ttk.Checkbutton(ex,text="Bybit",   variable=self.chk_byb,  command=on_toggle).pack(side=tk.LEFT,padx=6)
        ttk.Checkbutton(ex,text="Gate",    variable=self.chk_gate, command=on_toggle).pack(side=tk.LEFT,padx=6)
        ttk.Checkbutton(ex,text="BitMart", variable=self.chk_bm,   command=on_toggle).pack(side=tk.LEFT,padx=6)
        ttk.Checkbutton(ex, text="MEXC", variable=self.chk_mexc, command=on_toggle).pack(side=tk.LEFT, padx=6)
        ttk.Checkbutton(ex, text="KuCoin", variable=self.chk_kucoin, command=on_toggle).pack(side=tk.LEFT, padx=6)

        # Таблица спредов
        table_frame = ttk.Frame(self); table_frame.pack(fill=tk.BOTH, expand=True, padx=8, pady=(0,8))
        cols = ("symbol", "spot", "perp", "spread", "profit", "funding", "vol_spot", "vol_perp", "route", "transfer")
        self.tree = ttk.Treeview(table_frame, columns=cols, show="headings", height=9)
        names = {"symbol": "пара", "spot": "spot", "perp": "perp", "spread": "спред %", "profit": "медиан",
                 "funding": "фандинг",
                 "vol_spot": "Vol S(24h)", "vol_perp": "Vol P(24h)", "route": "маршрут", "transfer": "перевод"}
        widths = {"symbol": 150, "spot": 110, "perp": 110, "spread": 110, "profit": 110, "funding": 100,
                  "vol_spot": 120, "vol_perp": 120, "route": 240, "transfer": 160}
        for c in cols:
            self.tree.heading(c, text=names[c], command=(lambda col=c: self._on_header_click(col)))
            self.tree.column(c, width=widths.get(c,130), anchor=tk.CENTER)
        yscroll = ttk.Scrollbar(table_frame, orient="vertical", command=self.tree.yview)
        self.tree.configure(yscrollcommand=yscroll.set)
        self.tree.tag_configure("hot", background="#eaffea")  # подсветка активной hot-строки
        self.tree.pack(side=tk.LEFT, fill=tk.BOTH, expand=True); yscroll.pack(side=tk.RIGHT, fill=tk.Y)
        # Двойной клик по доступным сделкам — открыть
        self.tree.bind("<Double-1>", lambda _e: self._enter_from_table())

        # Панель позиций
        pos_frame=ttk.LabelFrame(self, text="Открытые позиции (двойной клик — закрыть выбранную)")
        pos_frame.pack(fill=tk.BOTH, expand=False, padx=8, pady=(0,8))
        pcols = ("opened", "route", "symbol", "funding", "eSpot", "ePerp", "cSpot", "cPerp", "spread", "pnl_pct", "pnl_usdt")
        self.pos_tree = ttk.Treeview(pos_frame, columns=pcols, show="headings", height=5)
        pnames = {
            "opened": "открыта", "route": "маршрут", "symbol": "пара", "funding": "фандинг",
            "eSpot": "вход spot", "ePerp": "вход perp", "cSpot": "текущий spot", "cPerp": "текущий perp",
            "spread": "спред", "pnl_pct": "PNL %", "pnl_usdt": "PNL $"
        }
        pwidth = {
            "opened": 140, "route": 220, "symbol": 120, "funding": 130,
            "eSpot": 110, "ePerp": 110, "cSpot": 110, "cPerp": 110, "spread": 100, "pnl_pct": 90, "pnl_usdt": 100
        }
        for c in pcols:
            self.pos_tree.heading(c, text=pnames[c])
            self.pos_tree.column(c, width=pwidth.get(c,120), anchor=tk.CENTER)
        pyscroll = ttk.Scrollbar(pos_frame, orient="vertical", command=self.pos_tree.yview)
        self.pos_tree.configure(yscrollcommand=pyscroll.set)
        self.pos_tree.pack(side=tk.LEFT, fill=tk.BOTH, expand=True); pyscroll.pack(side=tk.RIGHT, fill=tk.Y)
        self.pos_tree.bind("<Double-1>", lambda _e: self._close_from_positions())

        closed_frame = ttk.LabelFrame(self, text="Закрытые сделки (за сессию)")
        closed_frame.pack(fill=tk.BOTH, expand=False, padx=8, pady=(0, 8))

        ccols = ("opened", "route", "symbol", "funding", "eSpot", "ePerp", "xSpot", "xPerp", "spread", "pnl_pct", "pnl_usdt")
        cnames = {
            "opened": "открыта", "route": "маршрут", "symbol": "пара", "funding": "фандинг",
            "eSpot": "вход spot", "ePerp": "вход perp",
            "xSpot": "выход spot", "xPerp": "выход perp",
            "spread": "Spread", "pnl_pct": "PNL %", "pnl_usdt": "PNL $"
        }
        cwidth = {
            "opened": 140, "route": 220, "symbol": 120, "funding": 130,
            "eSpot": 110, "ePerp": 110, "xSpot": 110, "xPerp": 110, "spread": 90, "pnl_pct": 90, "pnl_usdt": 100
        }

        self.closed_tree = ttk.Treeview(closed_frame, columns=ccols, show="headings", height=5)
        for c in ccols:
            self.closed_tree.heading(c, text=cnames[c])
            self.closed_tree.column(c, width=cwidth.get(c, 120), anchor=tk.CENTER)

        cyscroll = ttk.Scrollbar(closed_frame, orient="vertical", command=self.closed_tree.yview)
        self.closed_tree.configure(yscrollcommand=cyscroll.set)
        self.closed_tree.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        cyscroll.pack(side=tk.RIGHT, fill=tk.Y)

        # статус
        bot=ttk.Frame(self); bot.pack(fill=tk.X,padx=8,pady=6)
        self.pos_lbl=tk.StringVar(value="Позиции: 0 активных"); ttk.Label(bot,textvariable=self.pos_lbl).pack(side=tk.LEFT)
        self.pnl_lbl=tk.StringVar(value="PNL: —"); ttk.Label(bot,textvariable=self.pnl_lbl).pack(side=tk.RIGHT)
        self.session_lbl = tk.StringVar(value="Сессия: win 0 / loss 0 | PNL 0.00 USDT")
        ttk.Label(bot, textvariable=self.session_lbl).pack(side=tk.RIGHT, padx=12)

    def _toggle_pause(self):
        now = bool(self.table_paused.get())
        self.table_paused.set(not now)
        self.pause_btn_txt.set('▶ Обновлять' if not now else '⏸ Пауза')
        # Если сняли паузу — разовая перерисовка сразу
        if not self.table_paused.get():
            try:
                self._refresh_table()
                self._refresh_positions_view()
            except Exception:
                pass

    # ----- lifecycle -----
    def _on_close(self):
        try:
            self.scanner.stop()
        except:
            pass
        try:
            self._pos_executor.shutdown(wait=False, cancel_futures=True)
        except:
            pass
        self.destroy()

    def _drain_queue(self):
        try:
            payload = self.scan_q.get_nowait()
        except queue.Empty:
            self.after(100, self._drain_queue)
            return

        self.all_rows = payload.get("rows", [])
        self.last_prices = payload.get("prices", {})
        self.last_ts = float(payload.get("ts") or time.time())
        self.last_seq = getattr(self, "last_seq", 0) + 1

        try:
            self._refresh_table()
        except Exception as e:
            print("[GUI] _refresh_table error:", e)

        try:
            self._refresh_positions_view(use_cache=True)
        except Exception as e:
            print("[GUI] _refresh_positions_view error:", e)

        try:
            self._update_hot_rows(self.all_rows or [])
        except Exception as e:
            print("[hot-update]", e)

        self.after(100, self._drain_queue)



    def _funding_eta_str(self, next_ts_ms: int | None = None) -> str:
        """Если next_ts_ms задан (мс OKX nextFundingTime) — считаем ETA до него, иначе до ближайшего 8-часового слота."""
        import datetime as _dt, time as _t

        # 1) Если пришёл точный next_ts — считаем по нему (здесь всё ок)
        if next_ts_ms:
            dt = (next_ts_ms / 1000.0) - _t.time()
            if dt <= 0:
                return "00:00"
            h = int(dt // 3600)
            m = int((dt % 3600) // 60)
            return f"{h:02d}:{m:02d}"

        # 2) Универсальный ближайший 8-часовой слот (делаем оба datetime "aware")
        now = _dt.datetime.now(_dt.UTC)  # aware
        block = (now.hour // 8) + 1
        next_hour = (block * 8) % 24
        day = now.date()
        if block * 8 >= 24:
            day = day + _dt.timedelta(days=1)

        # ВАЖНО: tzinfo=_dt.UTC, чтобы nxt тоже был aware
        nxt = _dt.datetime(day.year, day.month, day.day, next_hour, 0, 0, tzinfo=_dt.UTC)

        dt = (nxt - now).total_seconds()
        if dt < 0:
            return "00:00"
        h = int(dt // 3600)
        m = int((dt % 3600) // 60)
        return f"{h:02d}:{m:02d}"


    def _get_bid_ask(self, ex: str, kind: str, sym_std: str):
        """
        Возвращает «лучшую» цену с нужной стороны:
          kind == "spot" -> цена покупки (ask), потому что на входе покупаем спот;
          kind == "perp" -> цена продажи (bid), потому что открываем шорт на перпе.
        sym_std в виде "BASE/QUOTE".
        """
        try:
            base, quote = sym_std.split("/", 1)

            if ex == "OKX":
                inst = f"{base}-{quote}" + ("-SWAP" if kind == "perp" else "")
                j = http_json("GET", "https://www.okx.com/api/v5/market/ticker", params={"instId": inst}, timeout=2)
                bid = float(j['data'][0]['bidPx'])
                ask = float(j['data'][0]['askPx'])
                return ask if kind == "spot" else bid # spot->ask, perp->bid

            if ex == "Bybit":
                cat = "linear" if kind == "perp" else "spot"
                symbol = f"{base}{quote}"
                j = http_json("GET", "https://api.bybit.com/v5/market/tickers", params={"category": cat, "symbol": symbol}, timeout=2)
                bid = float(j['result']['list'][0]['bid1Price'])
                ask = float(j['result']['list'][0]['ask1Price'])
                return ask if kind == "spot" else bid


            if ex == "Gate":
                if kind == "spot":
                    pair = f"{base}_{quote}"
                    j = http_json("GET", "https://api.gateio.ws/api/v4/spot/tickers", params={"currency_pair": pair}, timeout=2)
                    ask = float(j[0].get('lowest_ask') or j[0]['last'])  # подстрахуемся, но ask на споте бывает в другом эндпоинте
                    return ask
                else:
                    c = f"{base}_{quote}"
                    j = http_json("GET", "https://api.gateio.ws/api/v4/futures/usdt/tickers", params={"contract": c}, timeout=2)
                    bid = float(j[0]['highest_bid'])
                    # для закрытия шорта на перпе смотрим, по чём сможем ПРОДАТЬ сейчас -> bid
                    return bid

            if ex == "BitMart":
                if kind == "spot":
                    pair = f"{base}_{quote}"
                    j = http_json("GET", "https://api-cloud.bitmart.com/spot/quotation/v3/ticker", params={"symbol": pair}, timeout=2)
                    bid = float(j['data']['bid_px'])
                    ask = float(j['data'].get('ask_px') or bid)
                    return ask
                else:
                    contract = f"{base}{quote}"
                    # у BitMart для перпа берём лучшую цену продажи (bid) из стакана
                    j = http_json("GET", "https://api-cloud-v2.bitmart.com/contract/public/depth", params={"symbol": contract}, timeout=2)
                    bid = float(j['data']['bids'][0][0])
                    return bid

            if ex == "MEXC":
                symbol = f"{base}{quote}"
                j = http_json("GET", "https://api.mexc.com/api/v3/ticker/bookTicker",
                              params={"symbol": symbol}, timeout=2)
                bid = float(j.get("bidPrice") or 0)
                ask = float(j.get("askPrice") or 0)
                return ask if kind == "spot" else bid

            if ex == "KuCoin":
                # spot: BTC-USDT, futures: BTCUSDTM
                if kind == "spot":
                    inst = sym_std.replace("/", "-")
                    j = http_json("GET", "https://api.kucoin.com/api/v1/market/orderbook/level1", params={"symbol": inst}, timeout=2)
                    bid = float(j["data"]["bestBid"])
                    ask = float(j["data"]["bestAsk"] or j["data"].get("price", 0))
                    return ask
                else:
                    inst = sym_std.replace("/", "") + "M"
                    j = http_json("GET", "https://api-futures.kucoin.com/api/v1/ticker", params={"symbol": inst}, timeout=2)
                    # у KuCoin futures часто есть bestBidPrice / bestAskPrice; fallback -> price
                    data = j.get("data") or {}
                    bid = float(data.get("bestBidPrice") or data.get("price") or 0.0)
                    return bid

        except Exception:
            return None

    def _current_spread_for_row(self, r: dict, mode: str = "open") -> float | None:
        try:
            sym = r.get("symbol")
            route = r.get("route", "")
            if not sym or not route:
                return None
            spot_ex, perp_ex = (
                self._parse_route(route) if hasattr(self, "_parse_route") else parse_route_exchanges(route))
            if not spot_ex or not perp_ex:
                return None

            if mode == "close":
                # Для выхода: SPOT продаём (исполняемая bid), PERP выкупаем шорт (исполняемая ask)
                s_bid = self._get_exec_price(spot_ex, "spot", sym) or self._get_price(spot_ex, "spot", sym)
                p_ask = self._get_exec_price(perp_ex, "perp", sym) or self._get_price(perp_ex, "perp", sym)
                if s_bid is None or p_ask is None:
                    return None
                print(f'Спред при проверке выхода {(p_ask / s_bid - 1.0) * 100.0}')
                return (float(p_ask) / float(s_bid) - 1.0) * 100.0
            else:
                # Для входа: SPOT покупаем (ask), PERP шортим (bid)
                s_ask = self._get_bid_ask(spot_ex, "spot", sym)
                p_bid = self._get_bid_ask(perp_ex, "perp", sym)
                if s_ask is None or p_bid is None:
                    return None
                print(f'Спред при проверке входа {(p_bid / s_ask - 1.0) * 100.0}')
                return (float(p_bid) / float(s_ask) - 1.0) * 100.0
        except Exception:
            return None

    def _verify_spread_real(self, r: dict, checks: int = 3, pause_s: float = 0.0, mode: str = "open",
                            tol_bps: float = 50.0, spread_open=None):
        """
        Делает checks измерений спреда с паузой/ожиданием нового скан-типа между ними.
        Отсекает дерганые кейсы (диапазон > tol_bps) и просадки ниже min_spread.
        Возвращает (ok: bool, last_spread: float|None).
        """
        spreads = []
        want_seq = getattr(self, "last_seq", None)
        for i in range(max(1, int(checks))):
            if i > 0:
                if want_seq is not None:
                    target = want_seq + 1
                    t_end = time.time() + pause_s
                    while time.time() < t_end:
                        if getattr(self, "last_seq", 0) >= target:
                            break
                        time.sleep(0.02)
                    want_seq = getattr(self, "last_seq", want_seq)
                else:
                    time.sleep(max(0.0, float(pause_s)))

            s = self._current_spread_for_row(r, mode=mode)
            if s is None or math.isnan(float(s)) or math.isinf(float(s)):
                return False, None
            spreads.append(float(s))

        if mode == 'open':
            try:
                min_sp = float(self.min_spread.get() or 0.0)
            except Exception:
                min_sp = 0.0

            s_open = float(spread_open) if (spread_open is not None) else float(min_sp)

            # Требуем только, чтобы ПОСЛЕДНЯЯ оценка была ≥ порога входа
            if spreads[-1] < s_open:
                print('Спред менее минимального (по последней оценке)')
                return False, spreads[-1]

            if any(abs(s) > 50.0 for s in spreads):
                print(f'Спред более 50%')
                return False, spreads[-1]

            # Проверку «наклона вниз» применяем только если текущий спред ниже порога
            try:
                key = (r.get("symbol"), r.get("route"))
                dq = self.scanner.spread_stats.get(key)
                if dq and len(dq) >= 3:
                    if (spreads[-1] < s_open) and (not (dq[-3] <= dq[-2] <= dq[-1])):
                        print('Наклон вниз — отказ')
                        return False, spreads[-1]
            except Exception:
                pass

            return True, spreads[-1]

            # --- защита по наклону: последние 3 точки для ключа не должны убывать ---
            try:
                key = (r.get("symbol"), r.get("route"))
                dq = self.scanner.spread_stats.get(key)
                if dq and len(dq) >= 3:
                    # «строгих пропусков нет», значит можно требовать неубывание без eps
                    if not (dq[-3] <= dq[-2] <= dq[-1]):
                        print('Наклон вниз — отказ')
                        return False, spreads[-1]
            except Exception:
                # при ошибке — не блокируем
                pass

            return True, spreads[-1]
        else:
            if any(s > spread_open for s in spreads):
                print(f'Текущий спред больше входного')
                return False, spreads[-1]

            return True, spreads[-1]


    # ===== Hot-rows: управление горячей перерисовкой отдельных строк =====
    def _hot_key(self, route: str, symbol: str) -> Tuple[str,str]:
        return (route, symbol)

    def _hot_is_active(self, route: str, symbol: str) -> bool:
        t = self._hot_threads.get(self._hot_key(route, symbol))
        return bool(t and t.is_alive())

    def _start_hot_if_needed(self, route: str, symbol: str):
        key = self._hot_key(route, symbol)
        if key in self._hot_threads and self._hot_threads[key].is_alive():
            return
        # лимит по числу активных потоков
        if sum(1 for t in self._hot_threads.values() if t.is_alive()) >= self.HOT_MAX:
            return
        try:
            spot_ex, perp_ex = parse_route_exchanges(route)
        except Exception:
            return
        t = HotRowThread(self, route, symbol, spot_ex=spot_ex, perp_ex=perp_ex,
                         threshold_pct=self.HOT_THR, period=self.HOT_PERIOD)
        self._hot_threads[key] = t
        t.start()

    def _stop_hot_if_exists(self, route: str, symbol: str):
        key = self._hot_key(route, symbol)
        t = self._hot_threads.get(key)
        if t and t.is_alive():
            t.stop()

    def _hot_stop(self, route: str, symbol: str):
        """Вызывается из потока по завершении: убираем подсветку."""
        try:
            iid, _vals = self._find_tree_item(route, symbol)
            if iid:
                self.tree.item(iid, tags=())
        except Exception:
            pass

    def _find_tree_item(self, route: str, symbol: str):
        for iid in self.tree.get_children():
            vals = self.tree.item(iid)["values"]
            if not vals:
                continue
            if str(vals[0]) == symbol and str(vals[8]) == route:
                return iid, vals
        return None, None

    def _apply_hot_update(self, route: str, symbol: str, spot: float, perp: float, spread: float):
        """Аккуратно обновить только одну строку в Treeview + синхронизировать кэш rows/all_rows."""
        # синхронизация в кешах
        for arr_name in ("rows", "all_rows"):
            arr = getattr(self, arr_name, None)
            if not arr:
                continue
            for r in arr:
                if r.get("route") == route and r.get("symbol") == symbol:
                    r["spot"] = float(spot)
                    r["perp"] = float(perp)
                    r["spread"] = float(spread)
                    break

        iid, vals = self._find_tree_item(route, symbol)
        if not iid or not vals:
            return
        new_vals = list(vals)
        new_vals[1] = f"{float(spot):.6f}"     # spot
        new_vals[2] = f"{float(perp):.6f}"     # perp
        new_vals[3] = f"{float(spread):.3f}"   # spread %
        # (опционально) логировать hot-тиковый спред в историю
        try:
            self.hist.on_tick(int(time.time()), symbol, route, float(spread), True)
        except Exception:
            pass

        tags = ("hot",) if float(spread) >= float(self.HOT_THR) else ()
        # триггер автовхода по hot-тику
        try:
            self._auto_enter_tick(route, symbol, float(spot), float(perp), float(spread))
        except Exception:
            pass
        self.tree.item(iid, values=new_vals, tags=tags)

    def _update_hot_rows(self, fresh_rows: List[Dict[str, Any]]):
        """Запуск/поддержка потоков для строк с большим спредом."""
        for r in fresh_rows:
            try:
                sp = float(r.get("spread") or 0.0)
            except Exception:
                continue
            if sp >= self.HOT_THR:
                self._start_hot_if_needed(r["route"], r["symbol"])

        # подчистить завершившиеся
        for key, t in list(self._hot_threads.items()):
            if not t.is_alive():
                self._hot_threads.pop(key, None)

    def _auto_enter_tick(self, route: str, symbol: str, spot: float, perp: float, spread: float):
        """Глобальный автовход: 3 подряд тика >= порога -> по одному слайсу на каждый следующий тик."""
        try:
            if not self.auto_enter_enabled.get():
                return

            thr = float(self.auto_enter_pct.get() or 0.0)
            if thr <= 0:
                return

            key = (route, symbol)
            # если уже дошли до целевой суммы по ноге — ничего не делаем
            pos = self.positions.get(key)
            entered_sum = float((pos or {}).get("usdt_perp", 0.0))  # контролим по перп-ноге
            target_sum = float(self.auto_enter_sum.get() or 0.0)
            if target_sum <= 0 or entered_sum >= target_sum:
                return

            st = self._ae_state.setdefault(key, {"cnt": 0, "last_fired": -1})

            if spread >= thr:
                st["cnt"] += 1
            else:
                st["cnt"] = 0
                return  # сброс серии, новый отсчёт начнётся с следующего подходящего тика

            # три подряд >= порога — можно входить (строго 1 слайс на ТЕКУЩИЙ тик)
            if st["cnt"] >= 3 and st["cnt"] != st.get("last_fired"):
                slice_usdt = float(self.auto_enter_slice.get() or 0.0)
                if slice_usdt <= 0:
                    return
                part = min(slice_usdt, max(0.0, target_sum - entered_sum))

                # подготовим минимальную "строку" r для воркера (он сам перепроверит спред и рассчитает ноги)
                r = {"route": route, "symbol": symbol, "spot": float(spot or 0.0), "perp": float(perp or 0.0),
                     "funding": None}

                # запустить один слайс
                self._enter_one_slice_worker(r, part)
                st["last_fired"] = st["cnt"]

                # Если включён «Автовыход» — сразу навешиваем план выхода на эту позицию
                if self._exit_loop_enabled.get():
                    self.exit_plans.setdefault(key, {
                        "out_pct": float(self.exit_pct.get() or 0.0),
                        "slice_usdt": float(self.exit_slice.get() or 20.0),
                        "enabled": True,
                    })
        except Exception as e:
            print("[AUTO_ENTER_TICK_ERROR]", e)

    # ----- таблица -----
    def _apply_filters(self, rows: List[Dict[str, Any]]) -> List[Dict[str, Any]]:
        enabled = {
            "OKX": self.chk_okx.get(),
            "Bybit": self.chk_byb.get(),
            "Gate": self.chk_gate.get(),
            "BitMart": self.chk_bm.get(),
            "MEXC": self.chk_mexc.get(),
            "KuCoin": self.chk_kucoin.get(),
        }
        use_life = getattr(self, "filter_by_life", None) and self.filter_by_life.get()
        bl = getattr(self, "blacklist", set())

        out = []
        for x in rows:
            # 1) Чёрный список
            if (x.get("route"), x.get("symbol")) in bl:
                continue

            # 2) Фильтр по биржам
            se, pe = parse_route_exchanges(x.get("route", ""))
            if not se or not pe:
                continue
            if not (enabled.get(se, False) and enabled.get(pe, False)):
                continue

            # 3) Фильтрация по "жизни" спреда (если включена)
            if use_life:
                avg = x.get("avg_life")
                if avg is None or float(avg) < DISPLAY_MIN_AVG_LIFE_SEC:
                    continue
                curr = float(x.get("curr_age") or 0.0)
                dwell = max(DISPLAY_MIN_CURR_AGE_SEC, DISPLAY_CURR_AGE_FRAC * float(avg))
                if curr < dwell:
                    continue
                if not x.get("profit_note"):
                    continue

            out.append(x)
        return out

    def _apply_sort(self, rows: List[Dict[str,Any]]) -> List[Dict[str,Any]]:
        col=self.sort_col; desc=self.sort_desc
        def k(v):
            if col in ("spot","perp","spread","profit","vol_spot","vol_perp"):
                try: return float(v.get(col,0) or 0)
                except: return -1e18
            if col=="funding":
                try: return float(v.get(col) or 0.0)
                except: return -1e18
            return str(v.get(col,""))
        return sorted(rows, key=k, reverse=desc)

    def _render_rows(self, rows: List[Dict[str,Any]]):
        for i in self.tree.get_children(): self.tree.delete(i)
        for r in rows:
            eta_val = self._funding_eta_str(r.get("funding_next_ts"))
            fund_cell = "" if r.get("funding") in (None, "") else f"{float(r['funding']):.4f}% · {eta_val}"

            # отображение медианы: если есть форматированная подпись — используем её
            profit_note = r.get("profit_note")
            if profit_note:
                median_cell = profit_note
            else:
                median_val = r.get("profit")
                median_cell = "" if (median_val in (None, "", "NaN")) else f"{float(median_val):.3f}"

            # если строка в hot-режиме и у потока есть свежие значения — берём их и подсвечиваем
            _key = (r["route"], r["symbol"])
            t = getattr(self, "_hot_threads", {}).get(_key)
            use_hot = bool(t and t.is_alive() and getattr(t, "last", None))

            if use_hot:
                hs, hp, hsp = t.last
                if float(hsp) >= float(self.HOT_THR):
                    spot_val = f"{float(hs):.6f}"
                    perp_val = f"{float(hp):.6f}"
                    spread_val = f"{float(hsp):.3f}"
                    _tags = ("hot",)
                else:
                    # ниже порога — показываем обычные значения из основного цикла и без подсветки
                    spot_val = f"{r['spot']:.6f}"
                    perp_val = f"{r['perp']:.6f}"
                    spread_val = f"{r['spread']:.3f}"
                    _tags = ()
            else:
                spot_val = f"{r['spot']:.6f}"
                perp_val = f"{r['perp']:.6f}"
                spread_val = f"{r['spread']:.3f}"
                _tags = ()

            self.tree.insert("", "end", values=(
                r["symbol"], spot_val, perp_val,
                spread_val, median_cell,
                fund_cell,
                f"{r['vol_spot']:.0f}", f"{r['vol_perp']:.0f}",
                r["route"], r.get("transfer", "—")
            ), tags=_tags)

        self.rows=rows

    def _refresh_table(self):
        if getattr(self, 'table_paused', None) and self.table_paused.get():
            return
        rows=self._apply_filters(self.all_rows)
        rows=self._apply_sort(rows)
        self._render_rows(rows)

    def _on_header_click(self, col: str):
        if self.sort_col==col: self.sort_desc=not self.sort_desc
        else: self.sort_col=col; self.sort_desc=True
        self._refresh_table()

    def _selected_row(self)->Optional[Dict[str,Any]]:
        sel=self.tree.selection()
        if not sel: return None
        vals=self.tree.item(sel[0])["values"]
        if not vals: return None
        sym = vals[0]
        route = vals[-2]  # предпоследняя колонка — это 'route'
        for r in self.rows:
            if r["symbol"]==sym and r["route"]==route: return r
        return None

    # ----- креды -----
    def _creds_for(self, ex: str) -> Dict[str,Any]:
        exl = ex.lower()
        if exl=="okx":
            return dict(api_key=self.okx_key.get().strip(), api_secret=self.okx_sec.get().strip(), passphrase=self.okx_pass.get().strip())
        if exl=="bybit":
            return dict(api_key=self.by_key.get().strip(), api_secret=self.by_sec.get().strip())
        if exl=="gate":
            return dict(api_key=self.gt_key.get().strip(), api_secret=self.gt_sec.get().strip())
        if exl=="bitmart":
            return dict(api_key=self.bm_key.get().strip(), api_secret=self.bm_sec.get().strip(), memo=self.bm_memo.get().strip())
        if exl == "mexc":
            return dict(api_key=self.mx_key.get().strip(), api_secret=self.mx_sec.get().strip())
        if exl == "kucoin":
            return dict(api_key=self.kc_key.get().strip(), api_secret=self.kc_sec.get().strip(), api_passphrase=self.kc_pass.get().strip())
        return {}


    # ===== Торговля =====

    # ===== Автоторговля (тест) =====
    def _auto_start(self):
        # Продакшн-режим ещё не активируем — по ТЗ требуется тест.
        print("Режим 'Запустить' пока не реализован. Используй 'Начать тестовую'.")

    def _auto_stop(self):
        self.auto_running = False
        try:
            self._auto_stop_ev.set()
        except Exception:
            pass
        self.auto_state.set("остановлено")
        print("[AUTO] Остановлено")

    def _auto_start_test(self):
        if getattr(self, "auto_running", False):
            print("[AUTO] Уже запущено")
            return
        self._auto_stop_ev.clear()
        self.auto_running = True
        self.auto_state.set("тест идёт")
        # базовое число закрытых на момент старта — чтобы корректно считать именно новые
        self._test_closed_base = len(self.closed_trades)
        self._test_closed_count = 0
        t = threading.Thread(target=self._auto_test_loop, daemon=True)
        self._auto_threads.add(t)
        t.start()
        print("[AUTO] Тестовая автоторговля запущена")

    def _auto_test_loop(self):
        """
        Главный цикл тест-режима:
        - держим не более одной активной позиции;
        - ищем кандидатов: есть медиана и среднее время жизни; текущий спред > 1.5×медианы;
        - входим по лучшему кандидату;
        - мониторим PnL и выходим при PnL ≥ 0.5%;
        - после N закрытых сделок — стоп.
        """
        try:
            TARGET_PNL_PCT = 0.5          # условие выхода
            MULT_MEDIAN = 1.5             # текущий спред должен быть больше 1.5×медианы
            SLEEP_IDLE = SCAN_PERIOD_SEC
            SLEEP_AFTER_ENTER = 0.5
            SLEEP_AFTER_CLOSE = 0.8

            while self.auto_running and not self._auto_stop_ev.is_set():
                # 0) Проверка лимита закрытых сделок
                limit = int(self.test_limit.get() or 0)
                current_closed = len(self.closed_trades) - int(getattr(self, "_test_closed_base", 0))
                if limit > 0 and current_closed >= limit:
                    print(f"[AUTO] Достигнут лимит закрытых сделок: {current_closed}/{limit}")
                    self._auto_stop_cleanup()
                    break

                # 1) Разрешаем только одну активную позицию
                if len(self.positions) > 0:
                    # пока открыта позиция — мониторим её на автозакрытие
                    self._auto_check_to_close_all(TARGET_PNL_PCT)
                    time.sleep(SLEEP_IDLE)
                    continue

                # 2) Подбор кандидатов на вход
                rows = list(self.all_rows or [])
                if not rows:
                    time.sleep(SLEEP_IDLE)
                    continue

                candidates = []
                for r in rows:
                    median_val = r.get("profit")
                    avg_life = r.get("avg_life")
                    if median_val in (None, "", "NaN"):
                        continue
                    if avg_life in (None, ""):
                        continue
                    try:
                        median_val = float(median_val)
                        avg_life = float(avg_life)
                    except Exception:
                        continue

                    # требуем наличие среднего времени жизни (оно у нас считается только при накопленных эпизодах)
                    if avg_life < DISPLAY_MIN_AVG_LIFE_SEC:
                        continue

                    # текущий live-спред (ask/bid) для входа (spot buy / perp short)
                    live_spread = self._current_spread_for_row(r, mode="open")
                    if live_spread is None:
                        continue

                    # правило: текущий спред > 1.5×медианы
                    if live_spread <= MULT_MEDIAN * median_val:
                        continue

                    # проверка на рост: прошлый спред < текущего
                    key = (r.get("symbol"), r.get("route"))
                    dq = self.scanner.spread_stats.get(key)
                    # Требуем как минимум две точки; если нет истории — пропускаем
                    if not dq or len(dq) < 2:
                        continue
                    prev_sp, curr_sp = float(dq[-2]), float(dq[-1])
                    if not (prev_sp < curr_sp):
                        # если спред уже снижается/плоский — не входим
                        continue

                    # чем больше превышение над порогом — тем привлекательнее
                    edge = live_spread - MULT_MEDIAN * median_val
                    candidates.append((edge, live_spread, r))

                if not candidates:
                    time.sleep(SLEEP_IDLE)
                    continue

                # 3) Берём лучшего кандидата и входим
                candidates.sort(key=lambda x: (x[0], x[1]), reverse=True)
                best_row = candidates[0][2]
                print(f"[AUTO] Вхожу в {best_row.get('route')} {best_row.get('symbol')} — "
                      f"спред сейчас {candidates[0][1]:.3f}% (> {MULT_MEDIAN}×медианы)")
                try:
                    self._enter_from_table(best_row)  # используем твою функцию с r_override
                except Exception as e:
                    print("[AUTO] Ошибка входа:", e)
                    time.sleep(SLEEP_IDLE)
                    continue

                # подождём, пока позиция отобразится
                t0 = time.time()
                while time.time() - t0 < 8.0 and len(self.positions) == 0:
                    time.sleep(0.1)

                # 4) Мониторим позицию до выхода по цели
                time.sleep(SLEEP_AFTER_ENTER)
                self._auto_check_to_close_all(TARGET_PNL_PCT)

                time.sleep(SLEEP_IDLE)

        finally:
            # страховка на случай выхода из цикла
            if self.auto_running and (len(self.closed_trades) - int(getattr(self, "_test_closed_base", 0))) >= int(self.test_limit.get() or 0):
                self._auto_stop_cleanup()

    def _auto_check_to_close_all(self, target_pct: float):
        """
        Проверить все позиции: если PnL% ≥ target_pct — закрыть позицию.
        """
        try:
            for key, pos in list(self.positions.items()):
                sym = key[1]
                # обновим кеш исполняемых цен (spot bid / perp ask)
                try:
                    self._fetch_and_store_pos_prices(key, pos)
                except Exception:
                    pass

                # возьмём из кэша то, что уже есть
                with self._pos_lock:
                    got = self._pos_prices.get(key, {})
                    cS = got.get("spot")
                    cP = got.get("perp")

                pnl_pct, _ = self._estimate_pnl_with_exit(pos, cS, cP)
                if pnl_pct is None:
                    continue

                if float(pnl_pct) >= float(target_pct):
                    print(f"[AUTO] Закрываю {key} по цели PnL {pnl_pct:.3f}% ≥ {target_pct:.3f}%")
                    self._close_position_by_key(key)
                    # дать времени закрытию и фиксации в таблицах
                    time.sleep(0.5)
        except Exception as e:
            print("[AUTO] Ошибка мониторинга выхода:", e)

    def _auto_stop_cleanup(self):
        self.auto_running = False
        try:
            self._auto_stop_ev.set()
        except Exception:
            pass
        self.auto_state.set("остановлено")
        print("[AUTO] Тестовая автоторговля завершена")


    def _print_resp(self, label: str, resp: Any):
        try: print(f"{label}: {json.dumps(resp, ensure_ascii=False)}")
        except Exception: print(f"{label}: {resp}")

    def _log_trade(self, side: str, leg: str, route: str, symbol: str, usdt: float, response: Any):
        self.log_json({
            "ts": int(time.time()),
            "event": "trade", "side": side, "leg": leg,
            "route": route, "symbol": symbol, "usdt": float(usdt),
            "response": response,
        })

    def _rollback_spot(self, spot_ex: str, spot_symbol: str, route: str, sym_std: str, usdt: float,
                       amount_base: float | None = None) -> bool:
        """
        Универсальный откат спот-ноги. Если amount_base задан — продаём ровно это кол-во базовой монеты.
        Возвращает True при успехе.
        """
        try:
            close_fn = {
                "OKX": okx_spot_sell_all,
                "Gate": gate_spot_sell_all,
                "Bybit": bybit_spot_market_sell_all,
                "BitMart": bitmart_spot_sell_all,
                "MEXC": mexc_spot_market_sell_all,
                "KuCoin": kucoin_spot_market_sell_all,
            }[spot_ex]

            creds = self._creds_for(spot_ex)
            if spot_ex == "BitMart":
                creds = {
                    "api_key": creds["api_key"],
                    "api_secret": creds["api_secret"],
                    "api_memo": creds.get("memo", "") or creds.get("api_memo", ""),
                }

            # передаём amount_base, если он есть
            if amount_base is not None:
                resp = close_fn(spot_symbol, **creds, amount_base=float(amount_base))
            else:
                resp = close_fn(spot_symbol, **creds)

            self._print_resp(f"[ROLLBACK_SPOT@{spot_ex}]", resp)
            self._log_trade("ROLLBACK", f"SPOT_SELL@{spot_ex}", route, sym_std, usdt, resp)
            return bool(resp and resp.get("ok"))
        except Exception as e:
            self._print_resp(f"[ROLLBACK_SPOT@{spot_ex}_ERROR]", {"error": str(e)})
            return False

    def _rollback_perp(self, perp_ex: str, perp_symbol: str, route: str, sym_std: str, usdt: float,
                       amount_base: float | None = None) -> bool:
        """
        Если противоположная нога не открылась — закрываем шорт на перпе.
        Если amount_base задан — закрываем ровно это кол-во базовой монеты.
        """
        try:
            perp_creds = self._creds_for(perp_ex)
            if perp_ex == "BitMart":
                perp_creds = {
                    "api_key": perp_creds["api_key"],
                    "api_secret": perp_creds["api_secret"],
                    "api_memo": perp_creds.get("memo", ""),
                }

            close_fn = {
                "Bybit": bybit_close_short_market,
                "Gate": gate_close_short_market,
                "OKX": okx_close_short_market,
                "BitMart": bitmart_close_short_market,
                "KuCoin": kucoin_futures_close_short,
            }[perp_ex]

            if amount_base is not None:
                resp = close_fn(perp_symbol, **perp_creds, amount_base=float(amount_base))
            else:
                resp = close_fn(perp_symbol, **perp_creds)

            self._print_resp(f"[ROLLBACK_PERP@{perp_ex}]", resp)
            self._log_trade("ROLLBACK", f"PERP_CLOSE@{perp_ex}", route, sym_std, usdt, resp)
            return bool(resp and resp.get("ok"))
        except Exception as e:
            self._print_resp(f"[ROLLBACK_PERP@{perp_ex}_ERROR]", {"error": str(e)})
            return False

    def _open_both_market_parallel(self,
                                   spot_ex: str, perp_ex: str,
                                   spot_symbol: str, perp_symbol: str,
                                   usdt_spot: float, usdt_perp: float,
                                   route: str, sym_std: str,
                                   live_spread: float):

        print(usdt_spot)
        print(usdt_perp)
        # маппинги функций (они уже используются в твоём коде; см. аналогичные места)
        spot_buy = {
            "OKX": okx_spot_buy_by_usdt,
            "Gate": gate_spot_buy_by_usdt,
            "Bybit": bybit_spot_market_buy_by_quote,
            "BitMart": bitmart_spot_buy_by_usdt,
            "MEXC": mexc_spot_market_buy,
            "KuCoin": kucoin_spot_market_buy,
        }[spot_ex]
        perp_open_short = {
            "Bybit": bybit_open_short_by_usdt,
            "Gate":  gate_open_short_by_usdt,
            "OKX":   okx_open_short_by_usdt,
            "BitMart": bitmart_open_short_by_usdt,
            "KuCoin": kucoin_futures_market_short_usdt,
        }[perp_ex]

        # креды (обрати внимание на BitMart api_memo)
        spot_creds = self._creds_for(spot_ex)
        if spot_ex == "BitMart":
            spot_creds = {"api_key": spot_creds["api_key"], "api_secret": spot_creds["api_secret"],
                          "api_memo": spot_creds.get("memo", "")}
        perp_creds = self._creds_for(perp_ex)
        if perp_ex == "BitMart":
            perp_creds = {"api_key": perp_creds["api_key"], "api_secret": perp_creds["api_secret"],
                          "api_memo": perp_creds.get("memo", "")}

        results = {"spot": None, "perp": None}

        def _do_spot():
            try:
                resp = spot_buy(spot_symbol, float(usdt_spot), **spot_creds)
                results["spot"] = resp
                self._print_resp(f"[SPOT_BUY@{spot_ex}]", resp)
                self._log_trade("OPEN", f"SPOT_BUY@{spot_ex}", route, sym_std, float(usdt_spot),
                                {"resp": resp, "live_spread": live_spread})
            except Exception as e:
                results["spot"] = {"ok": False, "error": str(e)}
                self._print_resp(f"[SPOT_BUY@{spot_ex}_ERROR]", {"error": str(e)})

        def _do_perp():
            try:
                resp = perp_open_short(perp_symbol, float(usdt_perp), **perp_creds)
                results["perp"] = resp
                self._print_resp(f"[PERP_OPEN_SHORT@{perp_ex}]", resp)
                self._log_trade("OPEN", f"PERP_OPEN_SHORT@{perp_ex}", route, sym_std, float(usdt_perp),
                                {"resp": resp, "live_spread": live_spread})
            except Exception as e:
                results["perp"] = {"ok": False, "error": str(e)}
                self._print_resp(f"[PERP_OPEN_SHORT@{perp_ex}_ERROR]", {"error": str(e)})

        t1 = threading.Thread(target=_do_spot, daemon=True)
        t2 = threading.Thread(target=_do_perp, daemon=True)
        t1.start(); t2.start(); t1.join(); t2.join()
        spot_ok = bool(results["spot"] and results["spot"].get("ok"))
        perp_ok = bool(results["perp"] and results["perp"].get("ok"))

        if spot_ok and perp_ok:
            return True, results["spot"], results["perp"]

        partial = bool(getattr(self, "_rollback_partial_for_slice", False))

        if spot_ok and not perp_ok:
            try:
                if partial:
                    # оценим базовый объём купленного спота в этом слайсе
                    px = self._get_exec_price(spot_ex, "spot", sym_std) or self._get_price(spot_ex, "spot", sym_std)
                    px = float(px or 0.0)
                    amt_base = (float(usdt_spot) / px) if px > 0 else None
                    self._rollback_spot(spot_ex, spot_symbol, route, sym_std, usdt_spot, amount_base=amt_base)
                else:
                    self._rollback_spot(spot_ex, spot_symbol, route, sym_std, usdt_spot)
            finally:
                print(f"Ошибка PERP:\n{results['perp']}")
            return False, results["spot"], results["perp"]

        if not spot_ok and perp_ok:
            try:
                if partial:
                    px = self._get_exec_price(perp_ex, "perp", sym_std) or self._get_price(perp_ex, "perp", sym_std)
                    px = float(px or 0.0)
                    amt_base = (float(usdt_perp) / px) if px > 0 else None
                    self._rollback_perp(perp_ex, perp_symbol, route, sym_std, usdt_perp, amount_base=amt_base)
                else:
                    self._rollback_perp(perp_ex, perp_symbol, route, sym_std, usdt_perp)
            finally:
                print(f"Ошибка SPOT:\n{results['spot']}")
            return False, results["spot"], results["perp"]

    def _exit_slice_collect(self, key, amount_base: float | None = None):
        """
        Закрывает ровно amount_base базовой монеты на обеих ногах параллельно и
        собирает фактические цены закрытия в pos["_exit_slices"].
        Возвращает (ok: bool, slice_row: dict | None).
        """
        if amount_base is not None and float(amount_base) <= 0:
            return False, None

        pos = self.positions.get(key)
        if not pos:
            print("Позиция не найдена для слайса")
            return False, None

        route, sym_std = key
        spot_ex, perp_ex = pos["spot_ex"], pos["perp_ex"]
        base, quote = sym_std.split("/", 1)

        if spot_ex in ("OKX", "KuCoin"):
            spot_symbol = sym_std.replace("/", "-")
        elif spot_ex in ("Gate", "BitMart"):
            spot_symbol = sym_std.replace("/", "_")
        else:
            spot_symbol = sym_std.replace("/", "")

        if perp_ex == "Bybit":
            perp_symbol = sym_std.replace("/", "")
        elif perp_ex == "Gate":
            perp_symbol = sym_std.replace("/", "_")
        elif perp_ex in ("OKX", "BitMart"):
            perp_symbol = sym_std.replace("/", "-")
        elif perp_ex == "KuCoin":
            perp_symbol = sym_std.replace("/", "") + "M"
        else:
            perp_symbol = sym_std.replace("/", "")

        usdt_total = float(pos.get("usdt_spot", 0.0)) + float(pos.get("usdt_perp", 0.0))

        if amount_base is None:
            return False, None

        ok, spot_resp, perp_resp = self._close_both_market_parallel(
            spot_ex, perp_ex, spot_symbol, perp_symbol, usdt_total, route, sym_std,
            amount_base=float(amount_base)
        )
        if not ok:
            print("[EXIT SLICE] частичное закрытие не удалось")
            return False, None

        oid_spot = (spot_resp or {}).get("order_id")
        oid_perp = (perp_resp or {}).get("order_id")

        exit_spot = None
        if spot_ex == "Gate":
            raws = (spot_resp or {}).get("raw") or {}
            exit_spot = float((raws.get("avg_deal_price") or raws.get("fill_price") or raws.get("price") or 0.0))
        else:
            crs = self._creds_for(spot_ex)
            if spot_ex == "OKX":
                sym_api_s, pass_s = sym_std.replace("/", "-"), (crs.get("passphrase", ""))
            elif spot_ex == "Bybit":
                sym_api_s, pass_s = sym_std.replace("/", ""), ""
            elif spot_ex == "MEXC":
                sym_api_s, pass_s = sym_std.replace("/", ""), ""
            elif spot_ex == "KuCoin":
                sym_api_s, pass_s = sym_std.replace("/", "-"), crs.get("api_passphrase", "")
            else:  # BitMart SPOT
                sym_api_s, pass_s = f"{base}_{quote}", (crs.get("memo") or crs.get("api_memo") or "")
            if oid_spot:
                rets = get_avg_price_and_fee_except_gate(
                    spot_ex, str(oid_spot), sym_api_s, True,
                    crs.get("api_key") or crs.get("key"),
                    crs.get("api_secret") or crs.get("secret"),
                    pass_s
                )
                if rets:
                    exit_spot = float(rets.get("avg_price") or 0.0)

        exit_perp = None
        if perp_ex == "Gate":
            rawp = (perp_resp or {}).get("raw") or {}
            exit_perp = float((rawp.get("fill_price") or rawp.get("price") or 0.0))
        else:
            crp = self._creds_for(perp_ex)
            if perp_ex == "OKX":
                sym_api_p, pass_p = sym_std.replace("/", "-"), crp.get("passphrase", "")
            elif perp_ex == "Bybit":
                sym_api_p, pass_p = sym_std.replace("/", ""), ""
            elif perp_ex == "KuCoin":
                sym_api_p, pass_p = sym_std.replace("/", "") + "M", crp.get("api_passphrase", "")
            else:  # BitMart PERP v2
                sym_api_p, pass_p = f"{base}{quote}", ""
            if oid_perp:
                retp = get_avg_price_and_fee_except_gate(
                    perp_ex, str(oid_perp), sym_api_p, False,
                    crp.get("api_key") or crp.get("key"),
                    crp.get("api_secret") or crp.get("secret"),
                    pass_p
                )
                if retp:
                    exit_perp = float(retp.get("avg_price") or 0.0)

        if exit_spot is None:
            exit_spot = self._get_exec_price(spot_ex, "spot", sym_std) or self._get_price(spot_ex, "spot", sym_std)
        if exit_perp is None:
            exit_perp = self._get_exec_price(perp_ex, "perp", sym_std) or self._get_price(perp_ex, "perp", sym_std)

        spread_slice = (exit_perp / exit_spot - 1.0) * 100.0 if exit_spot and exit_spot > 0 else 0.0
        slice_row = {"amount_base": float(amount_base),
                     "exit_spot": float(exit_spot),
                     "exit_perp": float(exit_perp),
                     "spread": float(spread_slice)}

        pos.setdefault("_exit_slices", []).append(slice_row)
        try:
            self.log_json({
                "ev": "EXIT_SLICE", "route": route, "symbol": sym_std,
                "amount_base": slice_row["amount_base"],
                "exit_spot": slice_row["exit_spot"],
                "exit_perp": slice_row["exit_perp"],
                "spread": slice_row["spread"],
                "ts": time.time(),
            })
        except Exception:
            pass

        return True, slice_row

    def _try_partial_close_by_usdt(self, key, usdt_slice: float) -> bool:
        pos = self.positions.get(key)
        if not pos: return False
        # берём текущий «исполняемый» ask фьюча для перевода USDT->base
        sym_std = key[1]
        perp_ex = pos["perp_ex"]
        px = self._get_exec_price(perp_ex, "perp", sym_std) or self._get_price(perp_ex, "perp", sym_std) \
             or float(pos.get("entry_perp", 0.0) or 0.0)
        if not px or px <= 0: return False
        amount_base = float(usdt_slice) / float(px)
        ok, _row = self._exit_slice_collect(key, amount_base=float(amount_base))
        return bool(ok)

    def _force_close_all_remaining(self, key) -> bool:
        """
        Разовая финальная зачистка: закрыть ВСЁ, что ещё осталось на обеих ногах.
        Не требует тиков/порогов. Возвращает True при успехе.
        """
        pos = self.positions.get(key)
        if not pos:
            return False

        route, sym_std = key
        spot_ex, perp_ex = pos["spot_ex"], pos["perp_ex"]
        base, quote = sym_std.split("/", 1)

        # Символы под биржи (точно как в других местах)
        if spot_ex in ("OKX", "KuCoin"):
            spot_symbol = sym_std.replace("/", "-")
        elif spot_ex in ("Gate", "BitMart"):
            spot_symbol = sym_std.replace("/", "_")
        else:
            spot_symbol = sym_std.replace("/", "")

        if perp_ex == "Bybit":
            perp_symbol = sym_std.replace("/", "")
        elif perp_ex == "Gate":
            perp_symbol = sym_std.replace("/", "_")
        elif perp_ex in ("OKX", "BitMart"):
            perp_symbol = sym_std.replace("/", "-")
        elif perp_ex == "KuCoin":
            perp_symbol = sym_std.replace("/", "") + "M"
        else:
            perp_symbol = sym_std.replace("/", "")

        usdt_total = float(pos.get("usdt_spot", 0.0)) + float(pos.get("usdt_perp", 0.0))

        # Закрываем "всё что есть": amount_base=None -> функции sell_all/close_all внутри
        ok, _rs, _rp = self._close_both_market_parallel(
            spot_ex, perp_ex, spot_symbol, perp_symbol,
            usdt_total, route, sym_std, amount_base=None
        )
        if ok:
            print(f"[FINAL SWEEP] {key} — остатки проданы")
            # убираем позицию из таблицы (минимальная зачистка)
            try:
                self.positions.pop(key, None)
                self.pos_lbl.set(f"Позиции: {len(self.positions)} активных")
                self._refresh_positions_view()
            except Exception:
                pass
        else:
            print(f"[FINAL SWEEP] {key} — не удалось продать остатки")

        return bool(ok)

    def _close_both_market_parallel(self,
                                    spot_ex: str, perp_ex: str,
                                    spot_symbol: str, perp_symbol: str,
                                    usdt: float, route: str, sym_std: str,
                                    amount_base: float | None = None):
        spot_sell = {
            "OKX": okx_spot_sell_all,
            "Gate": gate_spot_sell_all,
            "Bybit": bybit_spot_market_sell_all,
            "BitMart": bitmart_spot_sell_all,
            "MEXC": mexc_spot_market_sell_all,
            "KuCoin": kucoin_spot_market_sell_all,
        }[spot_ex]
        perp_close_short = {
            "Bybit": bybit_close_short_market,
            "Gate": gate_close_short_market,
            "OKX": okx_close_short_market,
            "BitMart": bitmart_close_short_market,
            "KuCoin": kucoin_futures_close_short,
        }[perp_ex]

        sc = self._creds_for(spot_ex)
        if spot_ex == "BitMart":
            sc = {"api_key": sc["api_key"], "api_secret": sc["api_secret"], "api_memo": sc.get("memo", "")}
        pc = self._creds_for(perp_ex)
        if perp_ex == "BitMart":
            pc = {"api_key": pc["api_key"], "api_secret": pc["api_secret"], "api_memo": pc.get("memo", "")}

        results = {"spot": None, "perp": None}

        def _do_spot():
            try:
                if amount_base is not None:
                    resp = spot_sell(spot_symbol, **sc, amount_base=float(amount_base))
                else:
                    resp = spot_sell(spot_symbol, **sc)
                results["spot"] = resp
                self._print_resp(f"[SPOT_SELL@{spot_ex}]", resp)
                self._log_trade("CLOSE", f"SPOT_SELL@{spot_ex}", route, sym_std, usdt, resp)
            except Exception as e:
                results["spot"] = {"ok": False, "error": str(e)}
                self._print_resp(f"[SPOT_SELL@{spot_ex}_ERROR]", {"error": str(e)})

        def _do_perp():
            try:
                if amount_base is not None:
                    resp = perp_close_short(perp_symbol, **pc, amount_base=float(amount_base))
                else:
                    resp = perp_close_short(perp_symbol, **pc)
                results["perp"] = resp
                self._print_resp(f"[PERP_CLOSE@{perp_ex}]", resp)
                self._log_trade("CLOSE", f"PERP_CLOSE@{perp_ex}", route, sym_std, usdt, resp)
            except Exception as e:
                results["perp"] = {"ok": False, "error": str(e)}
                self._print_resp(f"[PERP_CLOSE@{perp_ex}_ERROR]", {"error": str(e)})

        t1 = threading.Thread(target=_do_spot, daemon=True)
        t2 = threading.Thread(target=_do_perp, daemon=True)
        t1.start();
        t2.start();
        t1.join();
        t2.join()

        spot_ok = bool(results["spot"] and results["spot"].get("ok"))
        perp_ok = bool(results["perp"] and results["perp"].get("ok"))

        if spot_ok and perp_ok:
            return True, results["spot"], results["perp"]

        # если что-то не закрылось — покажем ошибки и вернём ответы наверх
        if not spot_ok:
            print(f"Ошибка SPOT:\n{results['spot']}")
        if not perp_ok:
            print(f"Ошибка PERP:\n{results['perp']}")
        return False, results["spot"], results["perp"]

    def _get_price(self, ex: str, kind: str, symbol: str) -> float | None:
        try:
            v = self.last_prices.get(ex, {}).get(kind, {}).get(symbol)
            p = float(v)
            return p if p > 0 else None
        except Exception:
            return None

    def _get_exec_price(self, ex: str, kind: str, sym_std: str) -> float | None:
        """
        Исполняемая цена прямо сейчас:
          - для SPOT (закрытие лонга = продать) -> Highest Bid
          - для PERP (закрытие шорта = купить) -> Lowest Ask
        Если котировки не пришли, вернёт None.
        """
        base, quote = sym_std.split("/", 1)


        try:
            if ex == "OKX":
                inst = f"{base}-{quote}" + ("-SWAP" if kind == "perp" else "")
                j = http_json("GET", "https://www.okx.com/api/v5/market/ticker", params={"instId": inst}, timeout=2)
                bid = float(j['data'][0]['bidPx'])
                ask = float(j['data'][0]['askPx'])
                return bid if kind == "spot" else ask

            if ex == "Bybit":
                cat = "linear" if kind == "perp" else "spot"
                symbol = f"{base}{quote}"
                j = http_json("GET", "https://api.bybit.com/v5/market/tickers", params={"category": cat, "symbol": symbol}, timeout=2)
                bid = float(j['result']['list'][0]['bid1Price'])
                ask = float(j['result']['list'][0]['ask1Price'])
                return bid if kind == "spot" else ask

            if ex == "Gate":
                if kind == "spot":
                    pair = f"{base}_{quote}"
                    j = http_json("GET", "https://api.gateio.ws/api/v4/spot/tickers", params={"currency_pair": pair}, timeout=2)
                    bid = float(j[0]['highest_bid'])
                    return bid  # spot -> sell -> highest bid
                else:
                    c = f"{base}_{quote}"
                    j = http_json("GET", "https://api.gateio.ws/api/v4/futures/usdt/tickers", params={"contract": c}, timeout=2)
                    ask = float(j[0]['lowest_ask'])
                    return ask  # perp -> buy to close)= -> lowest ask

            if ex == "BitMart":
                if kind == "spot":
                    pair = f"{base}_{quote}"
                    j = http_json("GET", "https://api-cloud.bitmart.com/spot/quotation/v3/ticker", params={"symbol": pair}, timeout=2)
                    bid = float(j['data']['bid_px'])
                    return bid
                else:
                    contract = f"{base}{quote}"
                    j = http_json("GET", "https://api-cloud-v2.bitmart.com/contract/public/depth", params={"symbol": contract}, timeout=2)
                    ask = float(j['data']['asks'][0][0])
                    return ask

            if ex == "MEXC":
                symbol = f"{base}{quote}"
                j = http_json("GET", "https://api.mexc.com/api/v3/ticker/bookTicker",
                              params={"symbol": symbol}, timeout=2)
                bid = float(j.get("bidPrice") or 0)
                ask = float(j.get("askPrice") or 0)
                return bid if kind == "spot" else ask

            if ex == "KuCoin":
                if kind == "spot":
                    inst = sym_std.replace("/", "-")
                    j = http_json("GET", "https://api.kucoin.com/api/v1/market/orderbook/level1",
                                  params={"symbol": inst}, timeout=2)
                    bid = float(j["data"]["bestBid"])
                    return bid
                else:
                    inst = sym_std.replace("/", "") + "M"
                    j = http_json("GET", "https://api-futures.kucoin.com/api/v1/ticker",
                                  params={"symbol": inst}, timeout=2)
                    data = j.get("data") or {}
                    ask = float(data.get("bestAskPrice") or data.get("price") or 0.0)
                    return ask

        except Exception:
            return None

    def _get_funding(self, ex, sym_std):

        base, quote = sym_std.split("/", 1)

        try:
            if ex == "Bybit":
                cat = "linear"
                symbol = f"{base}{quote}"
                j = http_json("GET", "https://api.bybit.com/v5/market/tickers", params={"category": cat, "symbol": symbol}, timeout=2)

                nextfundingtime = int(j['result']['list'][0]['nextFundingTime'])
                fundingrate = float(j['result']['list'][0]['fundingRate']) * 100

                return {'fundingRate': fundingrate, 'nextFundingTime': nextfundingtime}

            if ex == "Gate":
                c = f"{base}_{quote}"
                j = http_json("GET", "https://api.gateio.ws/api/v4/futures/usdt/tickers", params={"contract": c}, timeout=2)

                funding = float(j[0]['funding_rate']) * 100
                return {'fundingRate': funding}

            if ex == "BitMart":
                contract = f"{base}{quote}"
                j = http_json("GET", "https://api-cloud-v2.bitmart.com/contract/public/details", params={"symbol": contract}, timeout=2)

                nextfundingtime = int(float(j['data']['symbols'][0]['funding_time'] or 0))
                # в мс, если похоже на секунды
                if 0 < nextfundingtime < 10 ** 12:
                    nextfundingtime *= 1000
                fundingrate = float(j['data']['symbols'][0].get('expected_funding_rate', j['data']['symbols'][0].get('funding_rate', 0)) or 0) * 100
                return {'fundingRate': fundingrate, 'nextFundingTime': nextfundingtime}
            if ex == "KuCoin":
                base, quote = sym_std.split("/", 1)
                j = http_json("GET", "https://api-futures.kucoin.com/api/v1/contracts/active", timeout=3)
                data = j.get("data") or []
                info = next((c for c in data
                             if (c.get("baseCurrency") or "").upper() == base.upper()
                             and (c.get("settleCurrency") or "").upper() == "USDT"), None)
                if not info:
                    return None
                pf = info.get("predictedFundingFeeRate")
                fr = info.get("fundingFeeRate")
                if pf is not None:
                    fr_val = float(pf) * 100.0
                elif fr is not None:
                    fr_val = float(fr) * 100.0
                else:
                    fr_val = None

                now_ms = int(time.time() * 1000)
                nft_raw = info.get("nextFundingRateTime")
                nxt = None
                if nft_raw is not None:
                    try:
                        v = int(float(nft_raw))
                        if 0 < v < 7 * 24 * 3600 * 1000:
                            nxt = now_ms + v
                        elif v < 10 ** 12:
                            nxt = v * 1000
                        else:
                            nxt = v
                    except Exception:
                        nxt = None

                return {'fundingRate': fr_val, 'nextFundingTime': nxt}

            return None
        except Exception:
            return None

    def _parse_route(self, route: str) -> tuple[str | None, str | None]:
        try:
            left, right = route.split("→")
            return left.strip().split()[0], right.strip().split()[0]
        except Exception:
            return None, None
    def _merge_position_slice(self, key, route, symbol, entry_spot, entry_perp, usdt_leg_spot, usdt_leg_perp, fees):
        """Merge a newly executed slice into self.positions[key] computing weighted average prices."""
        # вычисляем количества базового актива по ногам
        try:
            qty_spot = float(usdt_leg_spot) / float(entry_spot) if entry_spot else 0.0
            qty_perp = float(usdt_leg_perp) / float(entry_perp) if entry_perp else 0.0
        except Exception:
            qty_spot = qty_perp = 0.0

        # извлекаем биржи из маршрута (нужно сохранить их в позицию для GUI/PnL)
        spot_ex, perp_ex = parse_route_exchanges(route)
        now = float(time.time())

        with self._pos_lock:
            pos = self.positions.get(key)
            if pos is None:
                # новая позиция
                self.positions[key] = {
                    "route": route,
                    "symbol": symbol,

                    # входные цены
                    "entry_spot": float(entry_spot),
                    "entry_perp": float(entry_perp),

                    # количества базовой монеты по ногам
                    "base_qty_spot": float(qty_spot),
                    "base_qty_perp": float(qty_perp),

                    # учёт по USDT
                    "usdt_spot": float(usdt_leg_spot),
                    "usdt_perp": float(usdt_leg_perp),
                    "usdt": float(usdt_leg_perp),  # для совместимости со старым кодом

                    # поля для GUI/расчётов
                    "spot_ex": spot_ex,
                    "perp_ex": perp_ex,
                    "entry_ts": now,
                    "opened": int(now),
                    "opened_str": format_ts(now),

                    # фандинг
                    "funding": None,
                    "funding_next_ts": None,
                    "funding_realized_usdt": 0.0,

                    # комиссии (агрегаторы)
                    "fees_spot_usdt": float(fees.get("spot_fee_usdt", 0.0) or 0.0),
                    "fees_perp_usdt": float(fees.get("perp_fee_usdt", 0.0) or 0.0),
                }
                pos = self.positions[key]
            else:
                # добираем критичные поля
                if not pos.get("spot_ex") and spot_ex:
                    pos["spot_ex"] = spot_ex
                if not pos.get("perp_ex") and perp_ex:
                    pos["perp_ex"] = perp_ex
                if "opened" not in pos:
                    pos["opened"] = int(pos.get("entry_ts") or now)
                if "opened_str" not in pos:
                    pos["opened_str"] = format_ts(pos.get("entry_ts") or now)

                # усредняем цены по количествам
                old_sp = float(pos.get("entry_spot") or 0.0)
                old_pp = float(pos.get("entry_perp") or 0.0)
                old_qs = float(pos.get("base_qty_spot") or 0.0)
                old_qp = float(pos.get("base_qty_perp") or 0.0)

                new_qs = float(qty_spot or 0.0)
                new_qp = float(qty_perp or 0.0)

                tot_qs = old_qs + new_qs
                tot_qp = old_qp + new_qp

                if tot_qs > 0:
                    pos["entry_spot"] = (old_sp * old_qs + float(entry_spot) * new_qs) / tot_qs
                if tot_qp > 0:
                    pos["entry_perp"] = (old_pp * old_qp + float(entry_perp) * new_qp) / tot_qp

                pos["base_qty_spot"] = tot_qs
                pos["base_qty_perp"] = tot_qp

                pos["usdt_spot"] = float(pos.get("usdt_spot", 0.0) or 0.0) + float(usdt_leg_spot)
                pos["usdt_perp"] = float(pos.get("usdt_perp", 0.0) or 0.0) + float(usdt_leg_perp)
                pos["usdt"] = pos["usdt_perp"]

                pos["fees_spot_usdt"] = float(pos.get("fees_spot_usdt", 0.0) or 0.0) + float(fees.get("spot_fee_usdt", 0.0) or 0.0)
                pos["fees_perp_usdt"] = float(pos.get("fees_perp_usdt", 0.0) or 0.0) + float(fees.get("perp_fee_usdt", 0.0) or 0.0)

        # аккуратно подтягиваем цены и перерисовываем GUI (из главного потока)
        try:
            self._pos_executor.submit(self._fetch_and_store_pos_prices, key, self.positions[key])
        except Exception:
            pass
        try:
            self.after(0, lambda: self._refresh_positions_view(use_cache=True))
        except Exception:
            try:
                self._refresh_positions_view(use_cache=True)
            except Exception:
                pass

    # ====== EX-LOCKS: помощники «не более одной ноги на биржу» ======
    def _ex_owner_map(self):
        """
        Возвращает словарь: биржа -> (route, symbol), кто её сейчас использует.
        Учитывает и открытые позиции, и временные резервации на вход.
        """
        owners = {}
        try:
            with self._pos_lock:
                for (route, sym), pos in self.positions.items():
                    se = str(pos.get("spot_ex") or "").strip()
                    pe = str(pos.get("perp_ex") or "").strip()
                    if se: owners.setdefault(se, (route, sym))
                    if pe: owners.setdefault(pe, (route, sym))
        except Exception:
            pass
        # добавим текущие резервации на вход
        try:
            with self._ex_busy_lock:
                for ex, owner in self._ex_reservations.items():
                    owners.setdefault(ex, owner)
        except Exception:
            pass
        return owners

    def _reserve_exchanges_for_entry(self, route: str, symbol: str) -> bool:
        """
        Пытается зарезервировать обе биржи маршрута для входа.
        Разрешаем, если биржи свободны ИЛИ заняты именно этой же позицией.
        Эта версия собирает карту владельцев в фиксированном порядке захвата замков
        (сначала _pos_lock, затем _ex_busy_lock) чтобы избежать дедлоков.
        """
        try:
            se, pe = parse_route_exchanges(route)
            if not se or not pe:
                return False
            owner_key = (route, symbol)
            # 1) Сначала прочитаем текущие владельцы из positions под pos_lock
            owners = {}
            with self._pos_lock:
                for (r0, sym0), pos in self.positions.items():
                    se0 = str(pos.get("spot_ex") or "").strip()
                    pe0 = str(pos.get("perp_ex") or "").strip()
                    if se0:
                        owners.setdefault(se0, (r0, sym0))
                    if pe0:
                        owners.setdefault(pe0, (r0, sym0))
            # 2) Затем дополним текущими резервациями под ex_busy_lock и проверим конфликты
            with self._ex_busy_lock:
                for ex, own in list(self._ex_reservations.items()):
                    owners.setdefault(ex, own)
                cur_se = owners.get(se)
                cur_pe = owners.get(pe)
                # если биржа уже занята другой позицией/входом — отклонить
                if (cur_se is not None and cur_se != owner_key) or (cur_pe is not None and cur_pe != owner_key):
                    print(f"[EX-BUSY] {se if (cur_se and cur_se!=owner_key) else ''} {pe if (cur_pe and cur_pe!=owner_key) else ''} занята")
                    return False
                # idempotent: своя резервация поверх своей же — ок
                self._ex_reservations[se] = owner_key
                self._ex_reservations[pe] = owner_key
                return True
        except Exception as e:
            print("[_reserve_exchanges_for_entry ERROR]", e)
            return False

    def _release_ex_reservation(self, route: str, symbol: str) -> None:
        """Снять резервации по owner=(route, symbol)."""
        owner_key = (route, symbol)
        with self._ex_busy_lock:
            to_del = [ex for ex, own in self._ex_reservations.items() if own == owner_key]
            for ex in to_del:
                self._ex_reservations.pop(ex, None)
    # ====== /EX-LOCKS ======

    def _enter_one_slice_worker(self, r_param: dict, usdt_param: float):
        def _worker():
            r = r_param
            usdt = float(usdt_param)
            try:
                # --- парсер маршрута ---
                spot_ex, perp_ex = parse_route_exchanges(r["route"])
                if not spot_ex or not perp_ex:
                    print(f"Не распознан маршрут: {r['route']}")
                    return

                sym_std = r["symbol"]

                # Форматы символов для API
                if spot_ex in ("OKX", "KuCoin"):
                    spot_symbol = sym_std.replace("/", "-")
                elif spot_ex in ("Gate", "BitMart"):
                    spot_symbol = sym_std.replace("/", "_")
                else:  # Bybit, MEXC
                    spot_symbol = sym_std.replace("/", "")

                if perp_ex == "Bybit":
                    perp_symbol = sym_std.replace("/", "")
                elif perp_ex == "Gate":
                    perp_symbol = sym_std.replace("/", "_")
                elif perp_ex in ("OKX", "BitMart"):
                    perp_symbol = sym_std.replace("/", "-")
                elif perp_ex == "KuCoin":
                    perp_symbol = sym_std.replace("/", "") + "M"
                else:
                    perp_symbol = sym_std.replace("/", "")

                bybit_symbol_std = sym_std.replace("/", "")
                okx_inst_id_base = sym_std.replace("/", "-")

                # --- Блокировка “не более одной ноги на биржу” (уважает уже удерживаемую серией) ---
                route = r["route"]
                owner_key = (route, sym_std)
                owners = self._ex_owner_map()
                already_held = (owners.get(spot_ex) == owner_key) and (owners.get(perp_ex) == owner_key)

                acquired_here = False
                if not already_held:
                    if not self._reserve_exchanges_for_entry(route, sym_std):
                        # занято другим маршрутом/позицией
                        return
                    acquired_here = True

                try:
                    # --- ключи обеих ног ---
                    for ex in (spot_ex, perp_ex):
                        cr = self._creds_for(ex)
                        if not all(cr.values()):
                            print(f"Заполни ключи для {ex}")
                            return

                    # --- анти-фантом по одному тику (если включен) ---
                    live_spread = None
                    if self.chk_antighost.get():
                        try:
                            e_key = (route, sym_std)
                            try:
                                in_pct = float(getattr(self, 'entry_overrides', {}).get(
                                    e_key, {}).get('in_pct', self.min_spread.get() or 0.0))
                            except Exception:
                                in_pct = float(self.min_spread.get() or 0.0)

                            ok, live_spread = self._verify_spread_real(
                                r, checks=1, pause_s=0.0, mode="open", spread_open=in_pct
                            )
                            if not ok:
                                print(f"Спред нестабилен/исчез — вход отменён. Спред: {live_spread}")
                                return
                        except Exception as e:
                            print("anti-ghost error:", e)
                            return

                    # --- расчёт usdt_spot под такое же кол-во базовой монеты, как на перпе ---
                    try:
                        spot_px = (self.last_prices.get(spot_ex, {}).get("spot", {}) or {}).get(sym_std) or float(r.get("spot"))
                        perp_px = (self.last_prices.get(perp_ex, {}).get("perp", {}) or {}).get(sym_std) or float(r.get("perp"))
                        if spot_px <= 0 or perp_px <= 0:
                            print("Нет валидных цен для расчёта количества. Вход отменён.")
                            return

                        qty_perp_est = float(usdt) / float(perp_px)
                        taker_sp = TAKER_FEE_SPOT.get(spot_ex.lower(), 0.0010)
                        fee_buf = taker_sp + 0.0005
                        usdt_spot = max(0.0, qty_perp_est * float(spot_px) * (1.0 + fee_buf))
                        usdt_spot = usdt_spot - (usdt_spot % 0.01)

                        _prev = getattr(self, "_rollback_partial_for_slice", False)
                        self._rollback_partial_for_slice = True
                        try:
                            ok, spot_resp, perp_resp = self._open_both_market_parallel(
                                spot_ex, perp_ex, spot_symbol, perp_symbol,
                                usdt_spot, usdt, route, sym_std, live_spread
                            )
                        finally:
                            self._rollback_partial_for_slice = _prev
                    except Exception as e:
                        print("Ошибка расчёта сумм для ног:", e)
                        return

                    if not ok:
                        return

                    # --- фактические avg-цены входа и комиссии ---
                    spot_fill = None; perp_fill = None
                    fee_in_spot = 0.0; fee_in_perp = 0.0

                    base, quote = sym_std.split("/", 1)
                    bm_symbol_spot = f"{base}_{quote}"
                    bm_symbol_perp_v2 = f"{base}{quote}"

                    # SPOT
                    try:
                        if spot_ex == "Gate":
                            raw = spot_resp.get("raw") if isinstance(spot_resp, dict) else {}
                            spot_fill = float((raw.get("avg_deal_price") or raw.get("fill_price") or raw.get("price")))
                            fee_in_spot = get_gate_fee(True, spot_resp)
                        else:
                            oid_spot = spot_resp.get("order_id")
                            cr = self._creds_for(spot_ex)
                            if spot_ex == "OKX":
                                sym_api = okx_inst_id_base; pass_th = cr.get("passphrase", "")
                            elif spot_ex == "Bybit":
                                sym_api = bybit_symbol_std; pass_th = ""
                            elif spot_ex == "MEXC":
                                sym_api = bybit_symbol_std; pass_th = ""
                            elif spot_ex == "KuCoin":
                                sym_api = sym_std.replace("/", "-"); pass_th = cr.get("api_passphrase", "")
                            else:  # BitMart
                                sym_api = bm_symbol_spot; pass_th = cr.get("memo") or cr.get("api_memo") or ""
                            rez = get_avg_price_and_fee_except_gate(
                                spot_ex, str(oid_spot), sym_api, True,
                                cr.get("api_key") or cr.get("key"),
                                cr.get("api_secret") or cr.get("secret"),
                                pass_th
                            )
                            if rez:
                                spot_fill = rez['avg_price']; fee_in_spot = rez['fee_usdt']
                    except Exception as e:
                        self._print_resp("[SPOT_FILL_FEE_ERROR]", {"ex": spot_ex, "error": str(e)})

                    # PERP
                    try:
                        if perp_ex == "Gate":
                            raw = perp_resp.get("raw") if isinstance(perp_resp, dict) else {}
                            perp_fill = float((raw.get("fill_price") or raw.get("price")))
                            creds_gate = self._creds_for("Gate")
                            fee_in_perp = gate_fee_from_order_perp_usdt(
                                creds_gate["api_key"], creds_gate["api_secret"], str(perp_resp.get("order_id"))
                            )
                        else:
                            oid_perp = perp_resp.get("order_id")
                            cr = self._creds_for(perp_ex)
                            if perp_ex == "OKX":
                                sym_api = okx_inst_id_base; pass_th = cr.get("passphrase", "")
                            elif perp_ex == "Bybit":
                                sym_api = bybit_symbol_std; pass_th = ""
                            elif perp_ex == "KuCoin":
                                sym_api = sym_std.replace("/", "") + "M"; pass_th = cr.get("api_passphrase", "")
                            else:  # BitMart perp
                                sym_api = bm_symbol_perp_v2; pass_th = ""
                            rez = get_avg_price_and_fee_except_gate(
                                perp_ex, str(oid_perp), sym_api, False,
                                cr.get("api_key") or cr.get("key"),
                                cr.get("api_secret") or cr.get("secret"),
                                pass_th
                            )
                            if rez:
                                perp_fill = rez['avg_price']; fee_in_perp = rez['fee_usdt']
                    except Exception as e:
                        self._print_resp("[PERP_FILL_FEE_ERROR]", {"ex": perp_ex, "error": str(e)})

                    if (spot_fill is None) or (perp_fill is None):
                        print("Не удалось получить средние цены ВХОДА от биржи.")
                        return

                    fees_planned_usdt = (float(fee_in_spot) + float(fee_in_perp)) * 2.0
                    self._print_resp("[ENTRY_PRICES_AND_FEES_FINAL]", {
                        "spot_ex": spot_ex, "perp_ex": perp_ex, "symbol": sym_std,
                        "spot_fill": spot_fill, "perp_fill": perp_fill,
                        "fee_in_spot": fee_in_spot, "fee_in_perp": fee_in_perp,
                        "fees_planned_usdt": fees_planned_usdt
                    })

                    # слить слайс в позицию
                    key_pos = (route, sym_std)
                    self._merge_position_slice(
                        key_pos, route, sym_std,
                        entry_spot=float(spot_fill),
                        entry_perp=float(perp_fill),
                        usdt_leg_spot=float(usdt_spot),
                        usdt_leg_perp=float(usdt),
                        fees={"spot_fee_usdt": float(fee_in_spot), "perp_fee_usdt": float(fee_in_perp)},
                    )
                    self.pos_lbl.set(f"Позиции: {len(self.positions)} активных")
                finally:
                    if acquired_here:
                        self._release_ex_reservation(route, sym_std)
            except Exception as e:
                print(e)
                print(str(e))
        self._op_enter_pool.submit(_worker)

    def _enter_sliced(self, r, total_leg_usdt: float, slice_usdt: float, key=None):
        route = r.get("route")
        symbol = r.get("symbol")
        if key is None:
            key = (route, symbol)

        # --- резерв бирж на всё время серии слайсов ---
        if not self._reserve_exchanges_for_entry(route, symbol):
            print(f"[EX-BUSY] Биржа занята другим маршрутом, вход отклонён: {route} {symbol}")
            return

        try:
            self.active_entries.add(key)  # пометка «идёт набор»
            remaining = max(0.0, float(total_leg_usdt or 0.0))
            sl = max(1.0, float(slice_usdt or 0.0))
            if remaining <= 0 or sl <= 0:
                return

            def _find_current_row():
                rows = list(self.all_rows or [])
                for rr in rows:
                    if rr.get("route") == route and rr.get("symbol") == symbol:
                        return rr
                return None

            next_ping = 0.0
            while remaining > 0:
                rr = _find_current_row()
                sp_now = float((rr or {}).get("spread") or 0.0)
                try:
                    in_pct = float(getattr(self, 'entry_overrides', {}).get(key, {}).get('in_pct', self.min_spread.get() or 0.0))
                except Exception:
                    in_pct = float(self.min_spread.get() or 0.0)

                if sp_now < in_pct:
                    now = time.time()
                    if now >= next_ping:
                        print(f"[SLICES] wait {key}: sp={sp_now:.3f}% < {in_pct:.3f}% (осталось {remaining:.2f} USDT)")
                        next_ping = now + 2.0
                    time.sleep(0.20)
                    continue

                part = min(sl, remaining)
                try:
                    self._enter_one_slice_worker(rr or r, part)
                    print(f"[SLICES] queue {key}: +{part} USDT (sp={sp_now:.3f}% ≥ {in_pct:.3f}%)")
                except Exception as e:
                    print(f"[SLICES] worker error for {key}: {e}")
                    break

                remaining -= part
                time.sleep(0.15)
        finally:
            try:
                self.active_entries.discard(key)
            except Exception:
                pass
            # — важно — освобождаем резерв, который держала серия
            try:
                self._release_ex_reservation(route, symbol)
            except Exception:
                pass

    def _selected_row_key(self):
        # берём выбранный ряд или фокус
        try:
            iid = self.tree.selection()[0]
        except Exception:
            iid = self.tree.focus()
        if not iid:
            return None

        vals = self.tree.item(iid, "values") or ()
        # мапа индексов по идентификаторам колонок
        cols = tuple(self.tree["columns"])
        idx = {name: i for i, name in enumerate(cols)}

        try:
            symbol = vals[idx["symbol"]]
            route = vals[idx["route"]]
        except Exception:
            return None

        # минимальная проверка корректности
        if not isinstance(route, str) or "→" not in route:
            return None
        if not isinstance(symbol, str) or "/" not in symbol:
            return None

        return (route, symbol)

    def _load_blacklist(self) -> None:
        """Загрузить чёрный список из blacklist.json."""
        try:
            if os.path.exists(BLACKLIST_JSON):
                with open(BLACKLIST_JSON, "r", encoding="utf-8") as f:
                    data = json.load(f) or []
                bl = set()
                for item in data:
                    try:
                        route, symbol = item
                        bl.add((str(route), str(symbol)))
                    except Exception:
                        pass
                self.blacklist = bl
            else:
                self.blacklist = set()
        except Exception as e:
            print(f"[ЧС] Не удалось загрузить {BLACKLIST_JSON}: {e}")
            self.blacklist = set()

    def _save_blacklist(self) -> None:
        """Сохранить чёрный список в blacklist.json."""
        try:
            tmp = BLACKLIST_JSON + ".tmp"
            payload = sorted(list(self.blacklist))
            with open(tmp, "w", encoding="utf-8") as f:
                json.dump(payload, f, ensure_ascii=False, indent=2)
            os.replace(tmp, BLACKLIST_JSON)
            print(f"[ЧС] Сохранено {len(self.blacklist)} записей в {BLACKLIST_JSON}")
        except Exception as e:
            print(f"[ЧС] Не удалось сохранить {BLACKLIST_JSON}: {e}")

    def _blacklist_selected(self) -> None:
        """Добавить выделенную пару в чёрный список и скрыть из таблицы."""
        key = self._selected_row_key()  # (route, symbol)
        if not key:
            print("[ЧС] Выдели строку в таблице")
            return
        if key in self.blacklist:
            print(f"[ЧС] Уже в списке: {key}")
            return
        self.blacklist.add(key)
        self._save_blacklist()
        try:
            self._refresh_table()
        except Exception:
            pass
        print(f"[ЧС] Добавлено: {key}")

    def _selected_pos_key(self):
        try:
            iid = self.pos_tree.selection()[0]
            v = self.pos_tree.item(iid, "values")
            symbol = v[2]; route = v[1]
            return (route, symbol)
        except Exception:
            return None

    def _save_entry_plan_for_selected(self):
        key = self._selected_row_key()
        if not key:
            print("[PLAN] Не выбран ряд таблицы"); return
        self.entry_overrides[key] = {
            "in_pct": float(self.plan_in.get() or 0.0),
            "sum_usdt": float(self.plan_sum.get() or 0.0),
            "slice_usdt": float(self.plan_slice.get() or self.slice_usdt.get() or 20.0),
        }
        print(f"[PLAN] Entry saved for {key}: {self.entry_overrides[key]}")

    def _clear_entry_plan_for_selected(self):
        key = self._selected_row_key()
        if key and key in self.entry_overrides:
            self.entry_overrides.pop(key, None)
            print(f"[PLAN] Entry cleared for {key}")

    def _save_exit_plan_for_selected(self):
        key = self._selected_pos_key()
        if not key:
            print("[EXIT] Не выбрана позиция"); return
        self.exit_plans[key] = {
            "out_pct": float(self.exit_pct.get() or 0.0),
            "slice_usdt": float(self.exit_slice.get() or 20.0),
            "enabled": True,
        }
        print(f"[EXIT] Plan saved for {key}: {self.exit_plans[key]}")

    
    def _enter_from_table(self, r_override=None, usdt_override=None):
        r = r_override or self._selected_row()
        if not r:
            print("Выбери строку со спредом");
            return

        # читаем план (если есть) и бюджет/слайс
        key = (r.get("route"), r.get("symbol"))
        plan = getattr(self, 'entry_overrides', {}).get(key, {})

        try:
            total_leg = float(
                plan.get("sum_usdt", usdt_override if usdt_override is not None else (self.budget.get() or 0.0)))
        except Exception:
            total_leg = 0.0
        if total_leg <= 0:
            print("Укажи сумму на ногу > 0")
            return

        try:
            sl = float(plan.get("slice_usdt",
                                getattr(self, 'slice_usdt', None).get() if hasattr(self, 'slice_usdt') else 20.0))
            if sl <= 0:
                sl = 20.0
        except Exception:
            sl = 20.0

        # запускаем слайс-набор для выбранной пары
        t = threading.Thread(target=self._enter_sliced, args=(r, total_leg, sl), daemon=True)
        t.start()
        return

    def _update_session_label(self):
        try:
            pct = 0.0
            if self.session_capital_usdt > 0:
                pct = (self.session_pnl_usdt / self.session_capital_usdt) * 100.0
            txt = f"Сессия: win {self.session_wins} / loss {self.session_losses} | " \
                  f"PNL {self.session_pnl_usdt:+.2f} USDT"
            if self.session_capital_usdt > 0:
                txt += f" ({pct:+.2f}%)"
            self.session_lbl.set(txt)
        except Exception:
            self.session_lbl.set("Сессия: win 0 / loss 0 | PNL 0.00 USDT")

    def _close_position_by_key(self, key):
        """
        Закрывает позицию и пишет ФАКТИЧЕСКИЕ цены закрытия (spot/perp) по order_id,
        пересчитывает PnL по факту и пишет подробный лог entry/exit по каждой ноге.
        key = (route, symbol_std)
        """

        def _worker():
            try:
                pos = self.positions.get(key)
                if not pos:
                    print("Позиция не найдена или уже закрыта")
                    return

                route, sym_std = key
                spot_ex, perp_ex = pos["spot_ex"], pos["perp_ex"]

                usdt_spot = float(pos.get("usdt_spot", pos.get("usdt", 0.0)))
                usdt_perp = float(pos.get("usdt_perp", pos.get("usdt", 0.0)))
                usdt_total = usdt_spot + usdt_perp

                entry_spot = float(pos["entry_spot"])
                entry_perp = float(pos["entry_perp"])
                fee_spot = float(pos.get("fee_spot", pos.get("fee_spot_taker", 0.001)))
                fee_perp = float(pos.get("fee_perp", pos.get("fee_perp_taker", 0.0006)))

                # --- Проверка спреда перед закрытием (по чекбоксу) ---
                r_stub = {"symbol": sym_std, "route": route}
                spread_open = (float(entry_perp) / float(entry_spot) - 1.0) * 100.0

                if self.chk_antighost.get():
                    ok_exit, close_spread = self._verify_spread_real(r_stub, mode="close", spread_open=spread_open)
                    if (not ok_exit) or (close_spread is None):
                        val = "—" if close_spread is None else f"{close_spread:.3f}%"
                        print(f"Спред закрытия {val} не лучше входного {spread_open:.3f}% — не закрываем")
                        return
                else:
                    pass

                # --- символы в формате бирж ---
                base, quote = sym_std.split("/", 1)
                # --- символы в формате бирж ---
                # SPOT
                if spot_ex in ("OKX", "KuCoin"):
                    spot_symbol = sym_std.replace("/", "-")
                elif spot_ex in ("Gate", "BitMart"):
                    spot_symbol = sym_std.replace("/", "_")
                else:
                    spot_symbol = sym_std.replace("/", "")

                # PERP
                if perp_ex == "Bybit":
                    perp_symbol = sym_std.replace("/", "")
                elif perp_ex == "Gate":
                    perp_symbol = sym_std.replace("/", "_")
                elif perp_ex in ("OKX", "BitMart"):
                    perp_symbol = sym_std.replace("/", "-")
                elif perp_ex == "KuCoin":
                    perp_symbol = sym_std.replace("/", "") + "M"
                else:
                    perp_symbol = sym_std.replace("/", "")

                # --- 1) Закрыть перп-ногу (выкупаем шорт) ---
                spot_resp = None
                perp_resp = None

                ok, spot_resp, perp_resp = self._close_both_market_parallel(
                    spot_ex, perp_ex, spot_symbol, perp_symbol, usdt_total, route, sym_std
                )
                if not ok:
                    return

                # --- 3) ФАКТИЧЕСКИЕ avg-цены закрытия по order_id (и комиссии)
                base, quote = sym_std.split("/", 1)
                bybit_symbol_std = sym_std.replace("/", "")
                okx_inst_id_base = sym_std.replace("/", "-")
                bm_symbol_perp_v2 = f"{base}{quote}"
                bm_symbol_spot = f"{base}_{quote}"

                oid_perp = perp_resp.get("order_id")
                oid_spot = spot_resp.get("order_id")

                exit_fee_spot = 0.0
                exit_fee_perp = 0.0
                # SPOT exit
                if spot_ex == "Gate":
                    raws = spot_resp.get("raw") if isinstance(spot_resp, dict) else {}
                    exit_spot = float((raws.get("avg_deal_price") or raws.get("fill_price") or raws.get("price")))
                    exit_fee_spot = get_gate_fee(True, spot_resp)
                else:
                    crs = self._creds_for(spot_ex)
                    if spot_ex == "OKX":
                        sym_api_s = okx_inst_id_base
                        pass_th_s = crs.get("passphrase", "")
                    elif spot_ex == "Bybit":
                        sym_api_s = bybit_symbol_std
                        pass_th_s = ""
                    elif spot_ex == "MEXC":
                        sym_api_s = bybit_symbol_std  # "BASEQUOTE" для MEXC
                        pass_th_s = ""
                    elif spot_ex == "KuCoin":
                        sym_api_s = sym_std.replace("/", "-")  # BASE-USDT
                        pass_th_s = crs.get("api_passphrase", "")
                    else:  # BitMart spot
                        sym_api_s = bm_symbol_spot
                        pass_th_s = crs.get("memo") or crs.get("api_memo") or ""
                    rets = get_avg_price_and_fee_except_gate(
                        spot_ex, str(oid_spot), sym_api_s, True,
                        crs.get("api_key") or crs.get("key"),
                        crs.get("api_secret") or crs.get("secret"),
                        pass_th_s
                    )

                    if rets is None:
                        exit_spot = None
                    else:
                        exit_spot = rets['avg_price']
                        exit_fee_spot = float(rets.get('fee_usdt') or 0.0)


                # PERP exit
                if perp_ex == "Gate":
                    rawp = perp_resp.get("raw") if isinstance(perp_resp, dict) else {}
                    exit_perp = float((rawp.get("fill_price") or rawp.get("price")))
                    cr = self._creds_for("Gate")  # или self._creds_for(perp_ex) — эквивалентно тут
                    exit_fee_perp = gate_fee_from_order_perp_usdt(cr["api_key"], cr["api_secret"], str(perp_resp.get("order_id")))
                else:
                    crp = self._creds_for(perp_ex)
                    if perp_ex == "OKX":
                        pass_th_p = crp.get("passphrase", "")
                        sym_api_p = okx_inst_id_base
                    elif perp_ex == "Bybit":
                        pass_th_p = ""
                        sym_api_p = bybit_symbol_std
                    elif perp_ex == "KuCoin":
                        pass_th_p = crp.get("api_passphrase", "")
                        sym_api_p = sym_std.replace("/", "") + "M"
                    else:
                        pass_th_p = ""
                        sym_api_p = bm_symbol_perp_v2
                    retp = get_avg_price_and_fee_except_gate(
                        perp_ex, str(oid_perp), sym_api_p, False,
                        crp.get("api_key") or crp.get("key"),
                        crp.get("api_secret") or crp.get("secret"),
                        pass_th_p
                    )
                    if retp is None:
                        exit_perp = None
                    else:
                        exit_perp = retp['avg_price']
                        exit_fee_perp = float(retp.get('fee_usdt') or 0.0)


                if (exit_spot is None) or (exit_perp is None):
                    print("Не удалось получить средние цены ЗАКРЫТИЯ от биржи.")
                    return

                # --- 4) Точный перерасчёт PnL (USDT и %) ---
                # размер спот-количества, купленного на входе, без учёта buy-fee (упрощённый допуск)

                qty_spot = float(pos.get('usdt_spot', 0)) / entry_spot
                # PnL по ногам (USDT)
                spot_pnl = qty_spot * (exit_spot - entry_spot)

                perp_pnl = (entry_perp - exit_perp) / entry_perp * float(pos.get('usdt_perp', 0))

                # берём агрегированные комиссии, если есть (после слияния слайсов), иначе — старые поля одной сделки
                fee_in_spot = float((pos.get("fees_spot_usdt") if pos.get("fees_spot_usdt") is not None else pos.get(
                    "fee_in_spot", 0.0)) or 0.0)
                fee_in_perp = float((pos.get("fees_perp_usdt") if pos.get("fees_perp_usdt") is not None else pos.get(
                    "fee_in_perp", 0.0)) or 0.0)
                total_fees_exact = fee_in_spot + fee_in_perp + float(exit_fee_spot) + float(exit_fee_perp)

                if total_fees_exact > 0:
                    total_fees = total_fees_exact
                else:
                    # fallback 1: если не удалось собрать раздельно — используем заранее спланированную сумму
                    fees_planned = float(pos.get("fees_planned_usdt", 0.0))
                    if fees_planned > 0:
                        total_fees = fees_planned
                    else:
                        # fallback 2: старый приближённый путь по ставкам
                        fee_spot_open = usdt_spot * fee_spot
                        fee_spot_close = qty_spot * exit_spot * fee_spot
                        fee_perp_open = usdt_perp * fee_perp
                        fee_perp_close = usdt_perp * fee_perp
                        total_fees = fee_spot_open + fee_spot_close + fee_perp_open + fee_perp_close

                pnl_usdt = spot_pnl + perp_pnl - total_fees

                # + начисленный фандинг, если был
                funding_usdt = float(pos.get("funding_realized_usdt", 0.0) or 0.0)
                pnl_usdt += funding_usdt

                # если далее есть расчёт pnl_pct — пересчитать, чтобы % соответствовал $


                # Относительный PnL к сумме капитала на обе ноги (= usdt_spot + usdt_perp)
                usdt_spot = float(pos.get("usdt_spot", pos.get("usdt", 0.0)))
                usdt_perp = float(pos.get("usdt_perp", pos.get("usdt", 0.0)))
                denom = max(1e-12, usdt_spot + usdt_perp)
                pnl_pct = (pnl_usdt / denom) * 100.0

                # --- 5) Лог: входные/выходные цены по ногам + биржи ---
                self._print_resp("[POSITION_CLOSE_FACT]", {
                    "symbol": sym_std,
                    "spot_ex": spot_ex, "perp_ex": perp_ex,
                    "entry_spot": entry_spot, "exit_spot": exit_spot,
                    "entry_perp": entry_perp, "exit_perp": exit_perp,
                    "spot_pnl_usdt": spot_pnl, "perp_pnl_usdt": perp_pnl,
                    "fees_total": total_fees, "pnl_usdt": pnl_usdt, "pnl_pct": pnl_pct,
                    'open_fee_spot': fee_in_spot, 'open_fee_perp': fee_in_perp,
                    'exit_fee_spot': exit_fee_spot, 'exit_fee_perp': exit_fee_perp
                })
                self._log_trade("CLOSE_FACT", f"ENTRY/EXIT PRICES [{spot_ex} spot / {perp_ex} perp]",
                                route, sym_std, usdt_total, {
                                    "usdt_spot": usdt_spot, "usdt_perp": usdt_perp,
                                    "entry_spot": entry_spot, "exit_spot": exit_spot, "ex_spot": spot_ex,
                                    "entry_perp": entry_perp, "exit_perp": exit_perp, "ex_perp": perp_ex,
                                    "spot_pnl_usdt": spot_pnl, "perp_pnl_usdt": perp_pnl,
                                    "fees_total": total_fees, "pnl_usdt": pnl_usdt, "pnl_pct": pnl_pct,
                                })

                # --- 6.1) Добавить закрытую сделку и обновить таблицу закрытых ---
                try:
                    self.closed_trades.append({
                        "opened_str": format_ts(int(pos.get("opened") or pos.get("entry_ts") or time.time())),
                        "route": route,
                        "symbol": sym_std,
                        "funding": pos.get("funding"),
                        "entry_spot": float(entry_spot),
                        "entry_perp": float(entry_perp),
                        "exit_spot": float(exit_spot),
                        "exit_perp": float(exit_perp),
                        "spread": (float(exit_perp) / max(1e-12, float(exit_spot)) - 1.0) * 100.0,
                        "pnl_usdt": float(pnl_usdt),
                        "pnl_pct": float(pnl_pct),
                        "funding_next_ts": pos.get("funding_next_ts"),
                    })

                    try:
                        self._refresh_closed_view()
                    except Exception as e:
                        print("[GUI] _refresh_closed_view error:", e)

                except Exception as e:
                    self._print_resp("[CLOSED_TABLE_APPEND_ERROR]", {"error": str(e)})


                # --- 6) Убрать позицию из списка и обновить UI ---
                self.positions.pop(key, None)
                self.pos_lbl.set(f"Позиции: {len(self.positions)} активных")
                self._refresh_positions_view()
                try:
                    route, sym_std = key
                    self._release_ex_reservation(route, sym_std)
                except Exception:
                    pass

                # --- ОБНОВИТЬ СЕССИОННУЮ СТАТИСТИКУ ---
                try:
                    # где-то выше уже есть: usdt = float(pos["usdt"])
                    self.session_capital_usdt += (usdt_spot + usdt_perp)
                    self.session_pnl_usdt += float(pnl_usdt)

                    eps = 1e-9
                    if pnl_usdt > eps:
                        self.session_wins += 1
                    elif pnl_usdt < -eps:
                        self.session_losses += 1

                    self._update_session_label()
                except Exception as e:
                    print(e)
                    self._print_resp("[SESSION_STATS_ERROR]", {"error": str(e)})
            except Exception as e:
                print(e)
                print(str(e))

        self._op_exit_pool.submit(_worker)
    def _auto_exit_loop(self):
        while True:
            try:
                if not bool(self._exit_loop_enabled.get()):
                    time.sleep(0.25); continue
                rows = list(self.all_rows or []); rmap = { (r.get("route"), r.get("symbol")): r for r in rows }
                with self._pos_lock:
                    keys = list(self.positions.keys())
                for key in keys:
                    plan = self.exit_plans.get(key)
                    if not plan or not plan.get("enabled"):
                        continue
                    route, symbol = key
                    r = rmap.get(key)
                    if not r:
                        continue
                    spread_now = float(r.get("spread") or 0.0)
                    if spread_now <= float(plan.get("out_pct") or 0.0):
                        # Try to close by slice ($)
                        ok_partial = False
                        try:
                            ok_partial = self._try_partial_close_by_usdt(key, float(plan.get("slice_usdt") or 20.0))
                            # --- Финальная зачистка после всех слайсов (ровно один раз) ---
                            try:
                                pos = self.positions.get(key) or {}
                                sl_usdt = float(plan.get("slice_usdt") or 20.0)
                                # сколько слайсов "планировалось" исходя из стартовой перп-ноги
                                planned = int(
                                    math.ceil(float(pos.get("usdt_perp", 0.0)) / sl_usdt)) if sl_usdt > 0 else 0
                                done = len(pos.get("_exit_slices", []))
                                if planned > 0 and done >= planned and not pos.get("_exit_final_swept"):
                                    # разовая зачистка остатков на обеих ногах
                                    self._force_close_all_remaining(key)
                                    pos["_exit_final_swept"] = True
                            except Exception as _:
                                pass

                        except Exception as e:
                            print("[EXIT] partial error:", e)
                        if not ok_partial:
                            # Fallback: full close
                            try:
                                self._close_position_by_key(key)
                            except Exception as e:
                                print("[EXIT] full-close error:", e)
            except Exception as e:
                print("[EXIT_LOOP]", e)
            time.sleep(0.15)

    def _close_from_table(self):
        r=self._selected_row()
        if not r:
            print("Выбери строку в таблице"); return
        key=(r["route"], r["symbol"])
        if key not in self.positions:
            print("По этой строке нет сохранённой позиции"); return
        self._close_position_by_key(key)

    def _close_from_positions(self):
        sel=self.pos_tree.selection()
        if not sel:
            print("Выбери позицию в списке ниже"); return
        vals=self.pos_tree.item(sel[0])["values"]
        if not vals or len(vals)<3:
            print("Ошибка выбора позиции"); return
        route, symbol = vals[1], vals[2]
        self._close_position_by_key((route, symbol))

    # ----- позиции (PnL) -----
    def _estimate_pnl_with_exit(self, pos, cspot, cperp):
        """
        Теоретический PnL по текущим ценам (SPOT long + PERP short).
        Учитываем комиссии симметрично: вход+выход на обеих ногах.
        Возвращаем (pnl_pct, pnl_usdt).
        """
        try:
            if not cspot or not cperp:
                return (None, None)
            eS = float(pos["entry_spot"])
            eP = float(pos["entry_perp"])
            if eS <= 0 or eP <= 0:
                return (None, None)

            # Корректный знак для шорта на перпах:
            gross_pct = (cspot / eS - cperp / eP) * 100.0

            # Комиссии: берём твои fee_* и умножаем на 2 (вход+выход)
            usdt_spot = float(pos.get("usdt_spot", pos.get("usdt", 0.0)))
            usdt_perp = float(pos.get("usdt_perp", pos.get("usdt", 0.0)))
            base_usdt = max(1e-12, usdt_spot + usdt_perp)

            fees_planned = float(pos.get("fees_planned_usdt", 0.0))

            if fees_planned > 0:
                # переводим абсолютные USDT-комиссии в проценты к нашей «базе» (как и раньше — на одну ногу)
                fees_pct = (fees_planned / base_usdt) * 100.0
            else:
                # старый путь по константам (если вдруг fees_planned_usdt нет)
                fee_sp = float(pos.get("fee_spot", 0.001))
                fee_pp = float(pos.get("fee_perp", 0.0006))
                fees_pct = (fee_sp + fee_pp) * 2 * 100.0

            net_pct = gross_pct - fees_pct

            # уже есть usdt_spot, usdt_perp, base_usdt
            net_usdt = base_usdt * net_pct / 100.0

            # + начисленный фандинг (если уже есть)
            funding_usdt = float(pos.get("funding_realized_usdt", 0.0) or 0.0)
            net_usdt += funding_usdt

            denom = base_usdt
            net_pct = (net_usdt / denom) * 100.0
            return (net_pct, net_usdt)
        except Exception:
            return (None, None)

    def _positions_tick(self):
        """
        Каждые self.pos_refresh_ms:
          1) запускаем фоновые задачи на получение исполняемых цен для каждой позиции;
          2) обновляем таблицу позиций из кэша (без сетевых вызовов);
          3) пере-планируем себя.
        """
        try:
            # 1) стягиваем цены по всем открытым позициям в фоне
            for (route, sym), pos in list(self.positions.items()):
                key = (route, sym)
                # Запустим фоном, пусть обновит кэш, UI возьмёт готовые значения
                self._pos_executor.submit(self._fetch_and_store_pos_prices, key, pos)
            # 2) перерисовка позиций (чтение кэша)
            self._refresh_positions_view(use_cache=True)
            # Глобальный автовход по данным основного скана (для пар без активного hot-потока)
            try:
                if self.auto_enter_enabled.get():
                    thr = float(self.auto_enter_pct.get() or 0.0)
                    for r in (self.rows or self.all_rows or []):
                        try:
                            sp = float(r.get("spread") or 0.0)
                        except Exception:
                            continue
                        if sp >= thr:
                            rt, sm = r["route"], r["symbol"]
                            # если по паре уже есть горячий поток — тики нам и так прилетают из _apply_hot_update
                            if not self._hot_is_active(rt, sm):
                                self._auto_enter_tick(rt, sm, float(r.get("spot") or 0.0), float(r.get("perp") or 0.0),
                                                      sp)
            except Exception:
                pass

        except Exception:
            pass
        finally:
            self.after(self.pos_refresh_ms, self._positions_tick)

    def _fetch_and_store_pos_prices(self, key: Tuple[str, str], pos: Dict[str, Any]):
        """
        Фоновая функция: тянет исполняемые цены (spot bid / perp ask) и кладёт их в кэш.
        НИКАКИХ операций с UI! Только сеть + словарь под замком.
        """
        try:
            sym = key[1]
            cS = self._get_exec_price(pos["spot_ex"], "spot", sym) or self._get_price(pos["spot_ex"], "spot", sym)
            cP = self._get_exec_price(pos["perp_ex"], "perp", sym) or self._get_price(pos["perp_ex"], "perp", sym)
            with self._pos_lock:
                self._pos_prices[key] = {"spot": (float(cS) if cS else None),
                                         "perp": (float(cP) if cP else None)}
        except Exception:
            # можно логировать, но не мешаем UI
            pass

    def _refresh_closed_view(self):
        """Перерисовать таблицу закрытых сделок."""
        if not hasattr(self, "closed_tree"):
            return
        for i in self.closed_tree.get_children():
            self.closed_tree.delete(i)

        for row in self.closed_trades:
            fr = row.get("funding")
            if fr in (None, ""):
                fund_cell = ""
            else:
                eta = self._funding_eta_str(row.get("funding_next_ts"))
                fund_cell = f"{float(fr):.4f}% · {eta}"

            # ⬇️ считаем спреды
            try:
                e_spot = float(row.get("entry_spot", 0.0))
                e_perp = float(row.get("entry_perp", 0.0))
                x_spot = float(row.get("exit_spot", 0.0))
                x_perp = float(row.get("exit_perp", 0.0))
                spread_entry = (e_perp / max(1e-12, e_spot) - 1.0) * 100.0
                spread_close = (x_perp / max(1e-12, x_spot) - 1.0) * 100.0
                spread_cell = f"{spread_close:+.3f} ({spread_entry:+.3f})"
            except Exception:
                spread_cell = ""

            self.closed_tree.insert("", "end", values=(
                row.get("opened_str", ""), row.get("route", ""), row.get("symbol", ""), fund_cell,
                f"{row.get('entry_spot', 0.0):.6f}", f"{row.get('entry_perp', 0.0):.6f}",
                f"{row.get('exit_spot', 0.0):.6f}", f"{row.get('exit_perp', 0.0):.6f}",
                spread_cell,
                f"{row.get('pnl_pct', 0.0):+.3f}%", f"{row.get('pnl_usdt', 0.0):+.2f}",
            ))

    def _refresh_positions_view(self, use_cache: bool = False):
        try:
            for i in self.pos_tree.get_children():
                self.pos_tree.delete(i)

            with self._pos_lock:
                items = list(self.positions.items())

            for (route, sym), pos in items:
                # текущие исполняемые/рыночные цены
                if use_cache:
                    with self._pos_lock:
                        got = self._pos_prices.get((route, sym), {})
                        cS = got.get("spot"); cP = got.get("perp")
                else:
                    try:
                        cS = self._get_exec_price(pos.get("spot_ex"), "spot", sym) or self._get_price(pos.get("spot_ex"), "spot", sym)
                    except Exception:
                        cS = None
                    try:
                        cP = self._get_exec_price(pos.get("perp_ex"), "perp", sym) or self._get_price(pos.get("perp_ex"), "perp", sym)
                    except Exception:
                        cP = None

                try:
                    pnl_pct, pnl_usdt = self._estimate_pnl_with_exit(pos, cS, cP)
                except Exception:
                    pnl_pct, pnl_usdt = 0.0, 0.0

                # funding ячейка
                fr = pos.get("funding")
                if fr in (None, ""):
                    fund_cell = ""
                else:
                    eta = self._funding_eta_str(pos.get("funding_next_ts"))
                    fund_cell = f"{float(fr):.4f}% · {eta}" if eta else f"{float(fr):.4f}%"
                    f_real = float(pos.get("funding_realized_usdt", 0.0) or 0.0)
                    if abs(f_real) > 1e-8:
                        fund_cell = (fund_cell + " · " if fund_cell else "") + f"{f_real:+.2f}$"

                entry_spot = float(pos.get("entry_spot") or 0.0)
                entry_perp = float(pos.get("entry_perp") or 0.0)
                entry_spread = (entry_perp / entry_spot - 1.0) * 100.0 if entry_spot > 0 else 0.0
                cur_spread = ((float(cP) / float(cS) - 1.0) * 100.0) if (cS not in (None, 0) and cP not in (None, 0)) else None
                spread_cell = "" if cur_spread is None else f"{cur_spread:+.3f} ({entry_spread:+.3f})"

                opened_ts = int(pos.get("opened") or pos.get("entry_ts") or 0)
                opened_str = format_ts(opened_ts) if opened_ts else ""

                self.pos_tree.insert("", "end", values=(
                    opened_str, route, sym, fund_cell,
                    f"{entry_spot:.6f}", f"{entry_perp:.6f}",
                    "" if cS is None else f"{float(cS):.6f}",
                    "" if cP is None else f"{float(cP):.6f}",
                    spread_cell,
                    f"{pnl_pct:+.3f}%", f"{pnl_usdt:+.2f}"
                ))
        except Exception as e:
            print("[GUI] _refresh_positions_view error:", e)


    def _funding_update_loop(self):
        """Раз в 5 минут обновляет funding и next ts по всем открытым позициям."""
        if getattr(self, "_funding_updating", False):
            self.after(5 * 60 * 1000, self._funding_update_loop)
            return
        self._funding_updating = True
        try:
            changed = False
            now = time.time()
            for (route, sym), pos in list(self.positions.items()):
                try:
                    ex = pos.get("perp_ex")
                    if not ex or not sym:
                        continue

                    # 1) получить актуальные данные
                    info = self._get_funding(ex, sym) or {}
                    # Gate часто не отдаёт next — считаем сами
                    if ("nextFundingTime" not in info or not info.get("nextFundingTime")) and ex == "Gate":
                        nft = _gate_next_funding_ts(sym)
                    else:
                        nft = info.get("nextFundingTime")

                    # 2) если прошлый слот уже прошёл — желательно получить новый nft
                    old_nft = pos.get("funding_next_ts")
                    if old_nft and (old_nft / 1000.0 - now) <= 0:
                        # --- Bybit: если слот прошёл — подтянуть последнее начисление и зачесть в PnL один раз ---
                        try:
                            if ex == "Bybit":
                                old_nft = pos.get("funding_next_ts")
                                # слот завершился и мы ещё не фиксировали именно этот слот?
                                if old_nft and (old_nft / 1000.0) <= now and pos.get("funding_captured_ts") != int(
                                        old_nft):
                                    # учёт по базовой монете
                                    base_coin = (sym.split("/", 1)[0]).upper()
                                    creds = self._creds_for("Bybit")
                                    add_usdt = float(bybit_latest_funding_per_symbol_24h(
                                        api_key=creds.get("api_key") or creds.get("key"),
                                        api_secret=creds.get("api_secret") or creds.get("secret"),
                                        category="linear",
                                        base_coin=base_coin,
                                        testnet=False,
                                    ) or 0.0)

                                    # аккумулируем и помечаем слот, чтобы не задвоить
                                    pos["funding_realized_usdt"] = float(
                                        pos.get("funding_realized_usdt", 0.0) or 0.0) + add_usdt
                                    pos["funding_captured_ts"] = int(old_nft)
                                    changed = True
                            elif ex in ("Gate", "BitMart", "KuCoin"):
                                old_nft = pos.get("funding_next_ts")
                                # слот завершился и мы ещё не фиксировали именно этот слот?
                                if old_nft and (old_nft / 1000.0) <= now and pos.get("funding_captured_ts") != int(old_nft):
                                    try:
                                        fr = float(pos.get("funding") or 0.0)  # ставка фандинга, % (уже подгружается каждые 5 минут)
                                        usdt_leg = float(pos.get("usdt_perp", pos.get("usdt", 0.0)))
                                        add_usdt = usdt_leg * (fr / 100.0)

                                        pos["funding_realized_usdt"] = float(pos.get("funding_realized_usdt", 0.0) or 0.0) + add_usdt
                                        pos["funding_captured_ts"] = int(old_nft)  # пометили, чтобы не задвоить
                                        changed = True
                                    except Exception:
                                        pass
                        except Exception:
                            pass

                        if not nft and ex == "Gate":
                            nft = _gate_next_funding_ts(sym)

                    # 3) применить изменения
                    if "fundingRate" in info and info["fundingRate"] not in (None, ""):
                        new_fr = float(info["fundingRate"])
                        if pos.get("funding") != new_fr:
                            pos["funding"] = new_fr
                            changed = True

                    if nft and int(nft) != int(pos.get("funding_next_ts") or 0):
                        pos["funding_next_ts"] = int(nft)
                        changed = True

                except Exception:
                    pass

            if changed:
                self._refresh_positions_view()
        finally:
            self._funding_updating = False
            self.after(5 * 60 * 1000, self._funding_update_loop)

    # ----- балансы -----
    def _render_balances(self):
        if not hasattr(self, "total_lbl"):
            self.total_lbl = tk.StringVar(value="Итого : —")

        for i in self.bal_tree.get_children(): self.bal_tree.delete(i)
        total = 0.0
        for ex in ("OKX", "Bybit", "Gate", "BitMart", "MEXC", "KuCoin"):
            sp = self.balances.get(ex, {}).get("spot", 0.0) or 0.0
            pp = self.balances.get(ex, {}).get("perp", 0.0) or 0.0

            # В таблицу выводим как есть…
            self.bal_tree.insert("", "end", values=(ex, f"{sp:.2f}", f"{pp:.2f}"))

            # …а в общий итог считаем по-разному:
            if COMMON_WALLET.get(ex, False):
                # унифицированный кошелёк — считаем один раз
                total += max(sp, pp)
            else:
                total += sp + pp

        self.total_lbl.set(f"Итого : {total:.2f} USDT")

    def refresh_balances(self):
        try:
            okx = self._creds_for("OKX"); byb = self._creds_for("Bybit")
            gt = self._creds_for("Gate"); bm = self._creds_for("BitMart")
            mx = self._creds_for("MEXC")
            if all(okx.values()):
                sp, pp = okx_balances_usdt(**okx)
                self.balances["OKX"]["spot"]=sp; self.balances["OKX"]["perp"]=pp
            if all(byb.values()):
                sp, pp = bybit_balances_usdt(**byb)
                self.balances["Bybit"]["spot"]=sp; self.balances["Bybit"]["perp"]=pp
            if all(gt.values()):
                sp, pp = gate_balances_usdt(**gt)
                self.balances["Gate"]["spot"]=sp; self.balances["Gate"]["perp"]=pp
            if all(bm.values()):
                sp, pp = bitmart_balances_usdt(**bm)
                self.balances["BitMart"]["spot"]=sp; self.balances["BitMart"]["perp"]=pp
            if all(mx.values()):
                sp, _ = mexc_balances_usdt(**mx)
                self.balances["MEXC"]["spot"] = sp
                self.balances["MEXC"]["perp"] = 0.0
            kc = self._creds_for("KuCoin")
            if all(kc.values()):
                sp, pp = kucoin_balances_usdt(kc["api_key"], kc["api_secret"], kc["api_passphrase"])
                self.balances["KuCoin"]["spot"] = sp
                self.balances["KuCoin"]["perp"] = pp
        except Exception as e:
            print(e)
            print( str(e))

        # --- унификация для общих кошельков (как было) ---
        for ex in ("OKX", "Bybit"):
            if COMMON_WALLET.get(ex, False):
                sp = self.balances[ex].get("spot", 0.0)
                pp = self.balances[ex].get("perp", 0.0)
                uni = max(sp or 0.0, pp or 0.0)
                self.balances[ex]["spot"] = uni
                self.balances[ex]["perp"] = uni

        self._render_balances()

if __name__ == "__main__":
    App().mainloop()
