// Pump.fun 6H Paper Bot Sprint entry.
//
// Deterministic paper-trading bot for the agent-fun/replay/v2 protocol
// (pumpfun-replay/v2). It speaks the wire protocol directly: hello / batch /
// done lines in on stdin, one reply line per batch on stdout. No clock, no
// randomness, no network: every decision is a pure function of the batches.
//
// Idea: a pump.fun bonding curve has a price floor (the creation price), so
// buying a young coin whose real SOL reserve is still small bounds the
// downside to the distance back to that floor plus fees, while a coin that
// keeps attracting buyers can multiply. The bot therefore
//   - only buys young coins (seconds to a few minutes old) that already show
//     broad, net-positive buying: several distinct buyers, buy volume well
//     above sell volume, and fresh SOL still flowing in;
//   - never chases a coin that has already pumped far above its floor;
//   - keeps every stake tiny (0.015 SOL, just above the 0.01 SOL round-trip
//     guardrail) because curve plus transaction fees make overtrading the
//     surest way to finish below zero; a position may add twice, only when
//     it is already up 40% and still attracting flow;
//   - exits fast: a tight trailing stop locks small pops, a hard stop cuts
//     near the floor, and quiet/time stops recycle the five position slots.
// Entry filters come in three tiers. Strict filters run while the pace is
// healthy; if the distinct-coin pace falls behind what the 20-coin guardrail
// needs, filters relax, and late in the window they relax again rather than
// fail the minimum bar. Fresh entries stop at 30 distinct coins: past that,
// extra trades only risk fees.

import { createInterface } from 'node:readline';

const SOL = 1_000_000_000; // lamports
const FEE_BPS = 125; // protocol 95 + creator 30, charged on each side
const INITIAL_VIRTUAL_SOL = 30 * SOL; // pump.fun curve starts at 30 virtual SOL

// Entry filters (strict / relaxed).
const STRICT = {
  minAge: 20, maxAge: 1200, minReal: 1.1 * SOL, maxReal: 2.5 * SOL,
  minTrades: 12, minBuyers: 8, maxSellShare: 0.25, minInflow: 0.5 * SOL,
  maxPriceRatio: 1.2,
};
const RELAXED = {
  minAge: 15, maxAge: 1200, minReal: 1.1 * SOL, maxReal: 3.5 * SOL,
  minTrades: 9, minBuyers: 6, maxSellShare: 0.35, minInflow: 0.3 * SOL,
  maxPriceRatio: 1.32,
};
const DESPERATE = {
  minAge: 10, maxAge: 3000, minReal: 1.1 * SOL, maxReal: 6.0 * SOL,
  minTrades: 5, minBuyers: 3, maxSellShare: 0.6, minInflow: 0,
  maxPriceRatio: 1.5,
};
const MIN_BUY = 0.011 * SOL; // guardrail round trip is 0.01 SOL; stay above it
const MAX_STAKE = 0.015 * SOL;
const MAX_POSITION_COST = 0.05 * SOL;
const MAX_ADDS = 2;

interface Curve {
  mint: string;
  createdSlot: number | null;
  firstSlot: number;
  lastTradeSlot: number;
  vQuote: number;
  vToken: number;
  realQuote: number;
  complete: boolean;
  trades: number;
  buys: number;
  buySol: number;
  sellSol: number;
  largestBuy: number;
  buyers: Set<string>;
  history: Array<[number, number]>; // [slot, realQuote] checkpoints
}

interface Holding {
  tokens: bigint;
  cost: number; // lamports, fees included
  entrySlot: number;
  peakRatio: number;
  adds: number;
  lastAddSlot: number;
}

interface Order {
  side: 'buy' | 'sell';
  client_id: string;
  mint: string;
  quote_lamports?: string;
  token_amount?: string;
  max_slippage_bps: number;
}

let caps = { max_open_positions: 5, max_order_bps_of_real_reserve: 100, max_orders_per_batch: 16 };
let txFee = 105_000;
let cash = 10 * SOL;
let firstSlot = -1;
let orderSeq = 0;

const curves = new Map<string, Curve>();
const holdings = new Map<string, Holding>();
const pending = new Map<string, Order>(); // client_id -> order
const tradedEver = new Set<string>(); // mints bought (or buy sent); never rebuy
const boughtDistinct = new Set<string>(); // mints with a filled buy

function curveFor(mint: string, slot: number): Curve {
  let c = curves.get(mint);
  if (!c) {
    c = {
      mint, createdSlot: null, firstSlot: slot, lastTradeSlot: slot,
      vQuote: 0, vToken: 0, realQuote: 0, complete: false,
      trades: 0, buys: 0, buySol: 0, sellSol: 0, largestBuy: 0,
      buyers: new Set(), history: [],
    };
    curves.set(mint, c);
  }
  return c;
}

// Price relative to the creation floor. The curve is constant-product with
// k = vQuote * vToken; at creation vQuote was INITIAL_VIRTUAL_SOL, so the
// floor price is INITIAL_VIRTUAL_SOL^2 / k.
function priceRatio(c: Curve): number {
  if (c.vQuote <= 0 || c.vToken <= 0) return 0;
  const k = c.vQuote * c.vToken;
  const floor = (INITIAL_VIRTUAL_SOL * INITIAL_VIRTUAL_SOL) / k;
  return (c.vQuote / c.vToken) / floor;
}

// Estimated lamports received for selling all held tokens now, after the
// curve fee and the transaction fee (constant-product sell into the curve).
function sellProceeds(c: Curve, tokens: bigint): number {
  if (c.vQuote <= 0 || c.vToken <= 0 || tokens <= 0n) return 0;
  const t = Number(tokens);
  const gross = c.vQuote - (c.vQuote * c.vToken) / (c.vToken + t);
  return gross * (1 - FEE_BPS / 10_000) - txFee;
}

// Net SOL that flowed into the real reserve over roughly the last `window`
// slots (negative when sellers are draining it).
function inflow(c: Curve, slot: number, window: number): number {
  const target = slot - window;
  let then: number | null = null;
  for (const [s, real] of c.history) {
    if (s <= target) then = real;
    else break;
  }
  if (then === null) then = c.history.length > 0 ? c.history[0][1] : c.realQuote;
  return c.realQuote - then;
}

function pendingBuyMints(): Set<string> {
  const mints = new Set<string>();
  for (const o of pending.values()) if (o.side === 'buy') mints.add(o.mint);
  return mints;
}

function hasPending(mint: string, side: 'buy' | 'sell'): boolean {
  for (const o of pending.values()) if (o.mint === mint && o.side === side) return true;
  return false;
}

function freeCash(): number {
  let free = cash;
  for (const o of pending.values()) {
    free -= txFee;
    if (o.side === 'buy') free -= Number(o.quote_lamports ?? '0');
  }
  return free;
}

function maxBuy(c: Curve): number {
  if (c.complete) return 0;
  return Math.floor((c.realQuote * caps.max_order_bps_of_real_reserve) / 10_000);
}

function buyOrder(mint: string, lamports: number): Order {
  return {
    side: 'buy', client_id: `o${++orderSeq}`, mint,
    quote_lamports: String(Math.floor(lamports)), max_slippage_bps: 1500,
  };
}

function sellOrder(mint: string, tokens: bigint, slippageBps: number): Order {
  return {
    side: 'sell', client_id: `o${++orderSeq}`, mint,
    token_amount: tokens.toString(), max_slippage_bps: slippageBps,
  };
}

// Decide exits first (they free position slots), then pyramid adds, then
// fresh entries ranked by buyer breadth and recent inflow.
function decide(slot: number, touched: Set<string>): Order[] {
  const orders: Order[] = [];
  const room = () => orders.length < caps.max_orders_per_batch;

  for (const [mint, h] of holdings) {
    const c = curves.get(mint);
    if (!c || c.complete || hasPending(mint, 'sell') || !room()) continue;
    const ratio = h.cost > 0 ? sellProceeds(c, h.tokens) / h.cost : 0;
    if (ratio > h.peakRatio) h.peakRatio = ratio;
    const held = slot - h.entrySlot;
    const quiet = slot - c.lastTradeSlot;
    const flow = inflow(c, slot, 150);
    let sell = false;
    let slippage = 3000;
    if (ratio <= 0.90) { sell = true; slippage = 6000; } // hard stop near the floor
    else if (ratio < 0.96 && flow < -0.3 * SOL) { sell = true; slippage = 6000; } // draining
    else if (h.peakRatio >= 2.5 && ratio <= h.peakRatio * 0.85) sell = true; // trail a runner
    else if (h.peakRatio >= 1.5 && ratio <= h.peakRatio * 0.90) sell = true;
    else if (h.peakRatio >= 1.10 && ratio <= h.peakRatio * 0.96) sell = true; // lock a small pop
    else if (priceRatio(c) >= 6) sell = true; // deep into the curve: lock it in
    else if (quiet > 300 && ratio < 1.1) sell = true; // interest died
    else if (quiet > 900) sell = true;
    else if (held > 900 && ratio < 1.05) sell = true; // time stop: recycle the slot
    else if (held > 1800 && ratio < 1.2) sell = true;
    else if (held > 3600 && ratio < 1.6) sell = true;
    else if (held > 7200) sell = true;
    if (sell) orders.push(sellOrder(mint, h.tokens, slippage));
  }

  // Pyramid into winners that are still attracting flow.
  for (const [mint, h] of holdings) {
    if (!room()) break;
    const c = curves.get(mint);
    if (!c || c.complete || hasPending(mint, 'buy') || hasPending(mint, 'sell')) continue;
    if (orders.some((o) => o.mint === mint)) continue; // an exit was just decided
    if (h.adds >= MAX_ADDS || slot - h.lastAddSlot < 60) continue;
    if (h.cost >= MAX_POSITION_COST || priceRatio(c) >= 3.5) continue;
    const ratio = h.cost > 0 ? sellProceeds(c, h.tokens) / h.cost : 0;
    if (ratio < 1.4 || inflow(c, slot, 150) <= 0) continue;
    const amount = Math.min(maxBuy(c), 0.015 * SOL, MAX_POSITION_COST - h.cost);
    if (amount < MIN_BUY || freeCash() < amount + txFee) continue;
    orders.push(buyOrder(mint, amount));
    h.adds += 1;
    h.lastAddSlot = slot;
  }

  // Fresh entries.
  const elapsed = firstSlot >= 0 ? slot - firstSlot : 0;
  const behindPace = boughtDistinct.size < elapsed / 1400 - 1;
  const desperate = elapsed > 12000 && boughtDistinct.size < elapsed / 2200;
  const f = desperate ? DESPERATE : behindPace ? RELAXED : STRICT;
  let slotsFree = caps.max_open_positions - new Set([...holdings.keys(), ...pendingBuyMints()]).size;
  if (boughtDistinct.size + pendingBuyMints().size >= 30) return orders; // guardrail met with buffer; stop risking fees
  const candidates: Array<{ c: Curve; score: number }> = [];
  for (const mint of touched) {
    if (tradedEver.has(mint) || holdings.has(mint) || hasPending(mint, 'buy')) continue;
    const c = curves.get(mint);
    if (!c || c.complete || c.createdSlot === null) continue;
    const age = slot - c.createdSlot;
    if (age < f.minAge || age > f.maxAge) continue;
    if (c.realQuote < f.minReal || c.realQuote > f.maxReal) continue;
    if (c.trades < f.minTrades || c.buyers.size < f.minBuyers) continue;
    if (c.buySol <= 0 || c.sellSol > f.maxSellShare * c.buySol) continue;
    if (c.largestBuy > 0.35 * c.buySol) continue; // one whale, not breadth
    if (priceRatio(c) > f.maxPriceRatio) continue; // already pumped: do not chase
    const flow = inflow(c, slot, 120);
    if (flow < f.minInflow && inflow(c, slot, 300) < 2 * f.minInflow) continue;
    if (maxBuy(c) < MIN_BUY) continue;
    candidates.push({ c, score: c.buyers.size * SOL + flow });
  }
  candidates.sort((a, b) => b.score - a.score || (a.c.mint < b.c.mint ? -1 : 1));
  for (const { c } of candidates) {
    if (!room() || slotsFree <= 0) break;
    const amount = Math.min(maxBuy(c), MAX_STAKE);
    if (amount < MIN_BUY || freeCash() < amount + txFee) continue;
    orders.push(buyOrder(c.mint, amount));
    tradedEver.add(c.mint);
    slotsFree -= 1;
  }
  return orders;
}

function applyBatch(batch: any): Order[] {
  const slot: number = batch.slot;
  if (firstSlot < 0) firstSlot = slot;
  for (const fill of batch.fills ?? []) {
    pending.delete(fill.client_id);
    if (fill.status === 'filled' && fill.side === 'buy') {
      boughtDistinct.add(fill.mint);
      const h = holdings.get(fill.mint);
      if (!h) {
        holdings.set(fill.mint, {
          tokens: 0n, cost: 0, entrySlot: slot, peakRatio: 1, adds: 0, lastAddSlot: slot,
        });
      }
    }
  }
  cash = Number(batch.account?.cash_lamports ?? cash);
  const seen = new Set<string>();
  for (const p of batch.account?.positions ?? []) {
    const tokens = BigInt(p.token_amount);
    if (tokens <= 0n) continue;
    seen.add(p.mint);
    const h = holdings.get(p.mint) ?? {
      tokens: 0n, cost: 0, entrySlot: slot, peakRatio: 1, adds: 0, lastAddSlot: slot,
    };
    h.tokens = tokens;
    h.cost = Number(p.cost_lamports);
    holdings.set(p.mint, h);
  }
  for (const mint of [...holdings.keys()]) if (!seen.has(mint)) holdings.delete(mint);

  for (const m of batch.marks ?? []) {
    const c = curveFor(m.mint, slot);
    c.vToken = Number(m.virtual_token_reserves);
    c.vQuote = Number(m.virtual_quote_reserves);
    c.realQuote = Number(m.real_quote_reserves);
  }
  const touched = new Set<string>();
  for (const e of batch.events ?? []) {
    touched.add(e.mint);
    const c = curveFor(e.mint, e.slot ?? slot);
    if (e.event === 'CreateEvent') {
      c.createdSlot = e.slot;
      c.vToken = Number(e.virtual_token_reserves);
      c.vQuote = Number(e.virtual_quote_reserves);
      c.realQuote = 0;
      c.history.push([e.slot, 0]);
    } else if (e.event === 'TradeEvent') {
      c.vToken = Number(e.virtual_token_reserves);
      c.vQuote = Number(e.virtual_quote_reserves);
      c.realQuote = Number(e.real_quote_reserves);
      c.trades += 1;
      c.lastTradeSlot = e.slot;
      const sol = Number(e.sol_amount);
      if (e.is_buy) {
        c.buys += 1;
        c.buySol += sol;
        if (sol > c.largestBuy) c.largestBuy = sol;
        c.buyers.add(e.user);
      } else {
        c.sellSol += sol;
      }
      const last = c.history[c.history.length - 1];
      if (!last || e.slot - last[0] >= 10) c.history.push([e.slot, c.realQuote]);
      else last[1] = c.realQuote;
      if (c.history.length > 80) c.history.splice(0, c.history.length - 80);
    } else if (e.event === 'CompleteEvent') {
      c.complete = true;
    }
  }
  // Prune stale curves so a long window stays light; held coins always stay.
  if (curves.size > 6000) {
    for (const [mint, c] of curves) {
      if (holdings.has(mint)) continue;
      if (c.complete || slot - c.lastTradeSlot > 4000) curves.delete(mint);
      if (curves.size <= 4000) break;
    }
  }
  return decide(slot, touched);
}

const rl = createInterface({ input: process.stdin, crlfDelay: Infinity });
for await (const line of rl) {
  const text = line.trim();
  if (!text) continue;
  const msg = JSON.parse(text);
  if (msg.type === 'hello') {
    caps = msg.caps;
    txFee = Number(msg.fees.base_fee_lamports) + Number(msg.fees.priority_fee_lamports);
    cash = Number(msg.capital.lamports);
  } else if (msg.type === 'batch') {
    const orders = applyBatch(msg);
    for (const o of orders) pending.set(o.client_id, o);
    process.stdout.write(JSON.stringify({ type: 'reply', seq: msg.seq, orders }) + '\n');
  } else if (msg.type === 'done') {
    break;
  }
}
