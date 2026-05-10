# CoinSwap
Team project

"""
CoinSwap - 통합 백엔드 (app.py)
==============================
실행 방법:
    pip install fastapi uvicorn
    python app.py

그러면 http://localhost:8000 에서 프론트+백엔드 동시 실행됨
index.html 파일이 같은 폴더에 있어야 함
"""

# ─────────────────────────────────────────
# 라이브러리 임포트
# ─────────────────────────────────────────
import asyncio
import hashlib
import json
import math
import os
import random
import sqlite3
import threading
import time
from contextlib import asynccontextmanager
from dataclasses import dataclass, field
from typing import Optional, Set

import uvicorn
from fastapi import FastAPI, WebSocket, WebSocketDisconnect, HTTPException
from fastapi.middleware.cors import CORSMiddleware
from fastapi.responses import FileResponse
from fastapi.staticfiles import StaticFiles
from pydantic import BaseModel, Field

# ─────────────────────────────────────────
# 설정
# ─────────────────────────────────────────
DB_PATH = "coinswap.db"
PORT = 8000
HTML_FILE = "index.html"   # 같은 폴더에 있어야 함


# ══════════════════════════════════════════
# 1. 데이터베이스
# ══════════════════════════════════════════

def get_db() -> sqlite3.Connection:
    conn = sqlite3.connect(DB_PATH)
    conn.row_factory = sqlite3.Row
    return conn


def init_db():
    conn = get_db()
    conn.executescript("""
        CREATE TABLE IF NOT EXISTS users (
            wallet_address TEXT PRIMARY KEY,
            eth_balance    REAL NOT NULL DEFAULT 10.0,
            usdt_balance   REAL NOT NULL DEFAULT 50000.0,
            created_at     REAL NOT NULL DEFAULT (unixepoch())
        );

        CREATE TABLE IF NOT EXISTS transactions (
            tx_hash        TEXT PRIMARY KEY,
            prev_hash      TEXT NOT NULL,
            user_address   TEXT NOT NULL,
            token_in       TEXT NOT NULL,
            amount_in      REAL NOT NULL,
            amount_out     REAL NOT NULL,
            success        INTEGER NOT NULL,
            pool_reserve_x REAL NOT NULL,
            pool_reserve_y REAL NOT NULL,
            timestamp      REAL NOT NULL
        );

        CREATE TABLE IF NOT EXISTS price_history (
            id         INTEGER PRIMARY KEY AUTOINCREMENT,
            price      REAL NOT NULL,
            source     TEXT NOT NULL DEFAULT 'ai',
            timestamp  REAL NOT NULL DEFAULT (unixepoch())
        );

        CREATE TABLE IF NOT EXISTS user_stats (
            wallet_address         TEXT PRIMARY KEY,
            total_swaps            INTEGER DEFAULT 0,
            successful_swaps       INTEGER DEFAULT 0,
            reverted_swaps         INTEGER DEFAULT 0,
            total_slippage_loss    REAL DEFAULT 0.0,
            avg_price_impact       REAL DEFAULT 0.0,
            updated_at             REAL DEFAULT (unixepoch()),
            FOREIGN KEY (wallet_address) REFERENCES users(wallet_address)
        );
    """)
    conn.commit()
    conn.close()
    print("[DB] 초기화 완료:", DB_PATH)


# ══════════════════════════════════════════
# 2. 해시 기반 거래 기록 (블록체인 모사)
# ══════════════════════════════════════════

class TxLogger:
    _last_hash: str = "0" * 64

    @classmethod
    def _make_hash(cls, data: dict) -> str:
        payload = json.dumps({**data, "prev": cls._last_hash}, sort_keys=True)
        return hashlib.sha256(payload.encode()).hexdigest()

    @classmethod
    def log(cls, amount_in, amount_out, success, token_in, pool, user_address=None) -> str:
        ts = time.time()
        data = {
            "ts": ts, "user": user_address or "anonymous",
            "token_in": token_in, "amount_in": amount_in,
            "amount_out": amount_out, "success": success,
            "rx": pool.reserve_x, "ry": pool.reserve_y,
        }
        tx_hash = cls._make_hash(data)
        prev = cls._last_hash
        cls._last_hash = tx_hash

        conn = get_db()
        conn.execute(
            "INSERT INTO transactions VALUES (?,?,?,?,?,?,?,?,?,?)",
            (tx_hash, prev, user_address or "anonymous", token_in,
             amount_in, amount_out, int(success),
             pool.reserve_x, pool.reserve_y, ts)
        )
        conn.commit()
        conn.close()
        return tx_hash


# ══════════════════════════════════════════
# 3. AMM 엔진 (x * y = k)
# ══════════════════════════════════════════

@dataclass
class PoolState:
    reserve_x: float   # ETH
    reserve_y: float   # USDT
    fee_rate: float = 0.003

    @property
    def k(self): return self.reserve_x * self.reserve_y

    @property
    def price_x_in_y(self): return self.reserve_y / self.reserve_x


@dataclass
class SwapQuote:
    amount_in: float
    amount_out: float
    price_impact: float
    slippage_loss: float
    execution_price: float
    market_price: float


@dataclass
class SwapResult:
    success: bool
    tx_hash: str
    amount_in: float
    amount_out: float
    price_impact: float
    slippage_loss: float
    execution_price: float
    market_price_at_execution: float
    revert_reason: Optional[str] = None
    timestamp: float = field(default_factory=time.time)


class AMMEngine:
    def __init__(self, init_x=100.0, init_y=4_000_000.0):
        self._pool = PoolState(reserve_x=init_x, reserve_y=init_y)
        self._lock = threading.Lock()
        self._oracle: float = init_y / init_x

    def update_oracle(self, price: float):
        with self._lock:
            self._oracle = price

    def get_oracle(self) -> float:
        with self._lock:
            return self._oracle

    def get_pool_state(self) -> dict:
        with self._lock:
            return {
                "reserve_x": self._pool.reserve_x,
                "reserve_y": self._pool.reserve_y,
                "k": self._pool.k,
                "pool_price": self._pool.price_x_in_y,
                "oracle_price": self._oracle,
            }

    def _calc_out(self, amount_in, reserve_in, reserve_out):
        in_fee = amount_in * (1 - self._pool.fee_rate)
        return (in_fee * reserve_out) / (reserve_in + in_fee)

    def _calc_impact(self, amount_in, reserve_in):
        return (amount_in / (reserve_in + amount_in)) * 100

    def _quote_unsafe(self, amount_in, token_in) -> SwapQuote:
        if token_in == "ETH":
            ri, ro = self._pool.reserve_x, self._pool.reserve_y
        else:
            ri, ro = self._pool.reserve_y, self._pool.reserve_x

        market = self._pool.price_x_in_y
        out = self._calc_out(amount_in, ri, ro)
        impact = self._calc_impact(amount_in, ri)

        if token_in == "ETH":
            exec_price = out / amount_in
            slippage = max(0, amount_in * market - out)
        else:
            exec_price = amount_in / out if out > 0 else 0
            slippage = max(0, amount_in / market - out)

        return SwapQuote(
            amount_in=amount_in,
            amount_out=round(out, 8),
            price_impact=round(impact, 4),
            slippage_loss=round(slippage, 6),
            execution_price=round(exec_price, 4),
            market_price=round(market, 4),
        )

    def get_quote(self, amount_in, token_in="ETH") -> SwapQuote:
        with self._lock:
            return self._quote_unsafe(amount_in, token_in)

    def execute_swap(self, amount_in, slippage_tolerance, token_in="ETH") -> SwapResult:
        with self._lock:
            q = self._quote_unsafe(amount_in, token_in)

            # Revert 조건
            if q.price_impact > slippage_tolerance:
                tx = TxLogger.log(amount_in, 0, False, token_in, self._pool)
                return SwapResult(
                    success=False, tx_hash=tx,
                    amount_in=amount_in, amount_out=0,
                    price_impact=q.price_impact, slippage_loss=q.slippage_loss,
                    execution_price=q.execution_price,
                    market_price_at_execution=q.market_price,
                    revert_reason=f"가격 충격({q.price_impact:.2f}%)이 허용 슬리피지({slippage_tolerance}%)를 초과",
                )

            # 풀 상태 업데이트
            if token_in == "ETH":
                self._pool.reserve_x += amount_in
                self._pool.reserve_y -= q.amount_out
            else:
                self._pool.reserve_y += amount_in
                self._pool.reserve_x -= q.amount_out

            tx = TxLogger.log(amount_in, q.amount_out, True, token_in, self._pool)
            return SwapResult(
                success=True, tx_hash=tx,
                amount_in=amount_in, amount_out=q.amount_out,
                price_impact=q.price_impact, slippage_loss=q.slippage_loss,
                execution_price=q.execution_price,
                market_price_at_execution=q.market_price,
            )

    def bot_trade(self, amount_in, token_in="ETH"):
        with self._lock:
            q = self._quote_unsafe(amount_in, token_in)
            if token_in == "ETH":
                self._pool.reserve_x += amount_in
                self._pool.reserve_y -= q.amount_out
            else:
                self._pool.reserve_y += amount_in
                self._pool.reserve_x -= q.amount_out


# 전역 AMM 인스턴스
amm = AMMEngine(init_x=100.0, init_y=4_000_000.0)


# ══════════════════════════════════════════
# 4. WebSocket 실시간 가격 브로드캐스트
# ══════════════════════════════════════════

class WSManager:
    def __init__(self):
        self._conns: Set[WebSocket] = set()

    async def connect(self, ws: WebSocket):
        await ws.accept()
        self._conns.add(ws)

    def disconnect(self, ws: WebSocket):
        self._conns.discard(ws)

    async def broadcast(self, data: dict):
        if not self._conns:
            return
        msg = json.dumps(data)
        dead = set()
        for ws in self._conns:
            try:
                await ws.send_text(msg)
            except:
                dead.add(ws)
        self._conns -= dead


ws_manager = WSManager()


# ══════════════════════════════════════════
# 5. AI 가격 생성 워커 (1초 루프)
# ══════════════════════════════════════════

class MarketSimulator:
    """GRU 모델 없을 때 사용하는 시뮬레이터"""
    def __init__(self, init_price=40000.0):
        self.price = init_price
        self.trend = 0.0
        self._tick = 0

    def next_price(self) -> float:
        self._tick += 1
        if self._tick % 60 == 0:
            self.trend = random.gauss(0, 0.0005)
        cycle = math.sin(self._tick / 300) * 0.001
        noise = random.gauss(0, 0.002)
        if random.random() < 0.01:
            noise *= random.uniform(3, 6)
        self.price *= (1 + self.trend + cycle + noise)
        self.price = max(10000, min(200000, self.price))
        return round(self.price, 2)


simulator = MarketSimulator(init_price=40000.0)


async def ai_worker():
    """1초마다 가격 생성 → AMM 오라클 업데이트 → WS 브로드캐스트"""
    print("[AI 워커] 시작 - 1초 단위 가격 생성")
    while True:
        try:
            new_price = simulator.next_price()
            amm.update_oracle(new_price)

            # 차익거래 봇 (가끔)
            if random.random() < 0.3:
                pool = amm.get_pool_state()
                gap = abs(pool["pool_price"] - new_price) / new_price * 100
                if gap > 1.0:
                    size = random.uniform(0.1, 0.5)
                    if pool["pool_price"] > new_price:
                        amm.bot_trade(size, "ETH")
                    else:
                        amm.bot_trade(size * new_price, "USDT")

            # 노이즈 봇
            if random.random() < 0.2:
                size = random.uniform(0.01, 0.1)
                amm.bot_trade(size, random.choice(["ETH", "USDT"]))

            # WebSocket 브로드캐스트
            pool = amm.get_pool_state()
            await ws_manager.broadcast({
                "type": "price_update",
                "oracle_price": round(new_price, 2),
                "pool_price": round(pool["pool_price"], 2),
                "reserve_eth": round(pool["reserve_x"], 4),
                "reserve_usdt": round(pool["reserve_y"], 2),
                "timestamp": time.time(),
            })

            # DB 기록
            conn = get_db()
            conn.execute(
                "INSERT INTO price_history (price, source, timestamp) VALUES (?,?,?)",
                (new_price, "ai", time.time())
            )
            conn.commit()
            conn.close()

        except Exception as e:
            print(f"[AI 워커 오류] {e}")

        await asyncio.sleep(1)


# ══════════════════════════════════════════
# 6. FastAPI 앱 생성
# ══════════════════════════════════════════

@asynccontextmanager
async def lifespan(app: FastAPI):
    init_db()
    asyncio.create_task(ai_worker())
    print(f"[CoinSwap] 서버 시작! 브라우저에서 http://localhost:{PORT} 열어줘")
    yield

app = FastAPI(title="CoinSwap", lifespan=lifespan)

app.add_middleware(
    CORSMiddleware,
    allow_origins=["*"],
    allow_methods=["*"],
    allow_headers=["*"],
)


# ══════════════════════════════════════════
# 7. API 라우트
# ══════════════════════════════════════════

# ── 요청 모델 ──

class WalletConnectReq(BaseModel):
    wallet_address: str

class ExecuteReq(BaseModel):
    wallet_address: str
    amount_in: float = Field(..., gt=0)
    token_in: str = Field(default="ETH")
    slippage_tolerance: float = Field(default=0.5, ge=0.01, le=50.0)
    enable_frontrun_sim: bool = True


# ── 인증 (지갑 연결) ──

@app.post("/api/auth/connect")
def connect_wallet(req: WalletConnectReq):
    addr = req.wallet_address.lower().strip()
    if not addr.startswith("0x") or len(addr) != 42:
        raise HTTPException(400, "유효하지 않은 지갑 주소")

    conn = get_db()
    user = conn.execute("SELECT * FROM users WHERE wallet_address=?", (addr,)).fetchone()
    is_new = False

    if not user:
        conn.execute(
            "INSERT INTO users (wallet_address, eth_balance, usdt_balance) VALUES (?,?,?)",
            (addr, 10.0, 50000.0)
        )
        conn.execute("INSERT INTO user_stats (wallet_address) VALUES (?)", (addr,))
        conn.commit()
        is_new = True
        eth_bal, usdt_bal = 10.0, 50000.0
    else:
        eth_bal, usdt_bal = user["eth_balance"], user["usdt_balance"]

    conn.close()
    return {
        "wallet_address": addr,
        "eth_balance": eth_bal,
        "usdt_balance": usdt_bal,
        "is_new_user": is_new,
        "message": "신규 계정 생성! 10 ETH + 50,000 USDT 지급" if is_new else "기존 계정 연결 완료"
    }


@app.get("/api/auth/balance/{wallet_address}")
def get_balance(wallet_address: str):
    addr = wallet_address.lower().strip()
    conn = get_db()
    user = conn.execute(
        "SELECT eth_balance, usdt_balance FROM users WHERE wallet_address=?", (addr,)
    ).fetchone()
    conn.close()
    if not user:
        raise HTTPException(404, "존재하지 않는 지갑")
    return {"wallet_address": addr, "eth_balance": user["eth_balance"], "usdt_balance": user["usdt_balance"]}


# ── 스왑 ──

@app.get("/api/swap/quote")
def get_quote(amount_in: float, token_in: str = "ETH"):
    if amount_in <= 0:
        raise HTTPException(400, "amount_in은 0보다 커야 함")
    if token_in not in ("ETH", "USDT"):
        raise HTTPException(400, "token_in은 ETH 또는 USDT")

    q = amm.get_quote(amount_in, token_in)
    return {
        "amount_in": q.amount_in,
        "amount_out": q.amount_out,
        "price_impact": q.price_impact,
        "slippage_loss": q.slippage_loss,
        "execution_price": q.execution_price,
        "market_price": q.market_price,
        "token_in": token_in,
        "token_out": "USDT" if token_in == "ETH" else "ETH",
    }


@app.post("/api/swap/execute")
def execute_swap(req: ExecuteReq):
    addr = req.wallet_address.lower().strip()

    conn = get_db()
    user = conn.execute("SELECT * FROM users WHERE wallet_address=?", (addr,)).fetchone()
    if not user:
        conn.close()
        raise HTTPException(404, "지갑을 먼저 연결해주세요")

    eth_bal = user["eth_balance"]
    usdt_bal = user["usdt_balance"]

    if req.token_in == "ETH" and eth_bal < req.amount_in:
        conn.close()
        raise HTTPException(400, f"ETH 잔고 부족 (보유: {eth_bal:.4f})")
    if req.token_in == "USDT" and usdt_bal < req.amount_in:
        conn.close()
        raise HTTPException(400, f"USDT 잔고 부족 (보유: {usdt_bal:.2f})")

    # 프런트러닝 봇 선행 거래
    if req.enable_frontrun_sim and random.random() < 0.4:
        size = req.amount_in * random.uniform(0.3, 1.5)
        amm.bot_trade(size, req.token_in)

    # 스왑 실행
    result = amm.execute_swap(req.amount_in, req.slippage_tolerance, req.token_in)

    # 잔고 업데이트
    new_eth, new_usdt = eth_bal, usdt_bal
    if result.success:
        if req.token_in == "ETH":
            new_eth = eth_bal - req.amount_in
            new_usdt = usdt_bal + result.amount_out
        else:
            new_usdt = usdt_bal - req.amount_in
            new_eth = eth_bal + result.amount_out
        conn.execute(
            "UPDATE users SET eth_balance=?, usdt_balance=? WHERE wallet_address=?",
            (new_eth, new_usdt, addr)
        )

    # 통계 업데이트
    stats = conn.execute("SELECT * FROM user_stats WHERE wallet_address=?", (addr,)).fetchone()
    if stats:
        total = stats["total_swaps"] + 1
        ok = stats["successful_swaps"] + (1 if result.success else 0)
        rev = stats["reverted_swaps"] + (0 if result.success else 1)
        slip = stats["total_slippage_loss"] + result.slippage_loss
        avg_imp = (stats["avg_price_impact"] * stats["total_swaps"] + result.price_impact) / total
        conn.execute(
            "UPDATE user_stats SET total_swaps=?,successful_swaps=?,reverted_swaps=?,total_slippage_loss=?,avg_price_impact=?,updated_at=? WHERE wallet_address=?",
            (total, ok, rev, slip, avg_imp, time.time(), addr)
        )
    else:
        conn.execute(
            "INSERT INTO user_stats (wallet_address,total_swaps,successful_swaps,reverted_swaps,total_slippage_loss,avg_price_impact) VALUES (?,1,?,?,?,?)",
            (addr, 1 if result.success else 0, 0 if result.success else 1, result.slippage_loss, result.price_impact)
        )

    conn.commit()
    conn.close()

    return {
        "success": result.success,
        "tx_hash": result.tx_hash,
        "amount_in": result.amount_in,
        "amount_out": result.amount_out,
        "price_impact": result.price_impact,
        "slippage_loss": result.slippage_loss,
        "execution_price": result.execution_price,
        "market_price_at_execution": result.market_price_at_execution,
        "revert_reason": result.revert_reason,
        "new_eth_balance": round(new_eth, 6) if result.success else None,
        "new_usdt_balance": round(new_usdt, 2) if result.success else None,
        "timestamp": result.timestamp,
    }


@app.get("/api/swap/pool")
def get_pool():
    return amm.get_pool_state()


# ── 리포트 (대시보드) ──

@app.get("/api/report/dashboard/{wallet_address}")
def get_dashboard(wallet_address: str):
    addr = wallet_address.lower().strip()
    conn = get_db()

    stats = conn.execute("SELECT * FROM user_stats WHERE wallet_address=?", (addr,)).fetchone()
    if not stats:
        conn.close()
        raise HTTPException(404, "거래 내역 없음. 먼저 거래를 해보세요.")

    user = conn.execute("SELECT eth_balance, usdt_balance FROM users WHERE wallet_address=?", (addr,)).fetchone()
    txs = conn.execute(
        "SELECT * FROM transactions WHERE user_address=? ORDER BY timestamp DESC LIMIT 10", (addr,)
    ).fetchall()
    conn.close()

    total = stats["total_swaps"]
    success_rate = round(stats["successful_swaps"] / total * 100, 2) if total > 0 else 0

    return {
        "wallet_address": addr,
        "total_swaps": total,
        "successful_swaps": stats["successful_swaps"],
        "reverted_swaps": stats["reverted_swaps"],
        "total_slippage_loss_usdt": round(stats["total_slippage_loss"], 4),
        "avg_price_impact_pct": round(stats["avg_price_impact"], 4),
        "success_rate_pct": success_rate,
        "eth_balance": user["eth_balance"] if user else 0,
        "usdt_balance": user["usdt_balance"] if user else 0,
        "recent_transactions": [
            {
                "tx_hash": tx["tx_hash"][:16] + "...",
                "token_in": tx["token_in"],
                "amount_in": tx["amount_in"],
                "amount_out": tx["amount_out"],
                "success": bool(tx["success"]),
                "timestamp": tx["timestamp"],
            }
            for tx in txs
        ],
    }


@app.get("/api/report/price-history")
def get_price_history(limit: int = 60):
    conn = get_db()
    rows = conn.execute(
        "SELECT price, source, timestamp FROM price_history ORDER BY timestamp DESC LIMIT ?",
        (min(limit, 500),)
    ).fetchall()
    conn.close()
    return {"prices": [{"price": r["price"], "timestamp": r["timestamp"]} for r in reversed(rows)]}


# ── WebSocket ──

@app.websocket("/ws/price")
async def ws_price(websocket: WebSocket):
    await ws_manager.connect(websocket)
    pool = amm.get_pool_state()
    await websocket.send_json({
        "type": "connected",
        "oracle_price": round(pool["oracle_price"], 2),
        "pool_price": round(pool["pool_price"], 2),
    })
    try:
        while True:
            data = await websocket.receive_text()
            if data == "ping":
                await websocket.send_text("pong")
    except WebSocketDisconnect:
        ws_manager.disconnect(websocket)


# ── 프론트엔드 서빙 ──

@app.get("/")
def serve_frontend():
    """index.html을 브라우저에 서빙"""
    if not os.path.exists(HTML_FILE):
        return {"error": f"{HTML_FILE} 파일이 없어요! app.py와 같은 폴더에 넣어주세요."}
    return FileResponse(HTML_FILE)


# ══════════════════════════════════════════
# 8. 실행
# ══════════════════════════════════════════

if __name__ == "__main__":
    print("=" * 50)
    print("  CoinSwap 서버 시작!")
    print(f"  브라우저에서 http://localhost:{PORT} 접속")
    print("=" * 50)
    uvicorn.run(app, host="0.0.0.0", port=PORT, reload=False)
