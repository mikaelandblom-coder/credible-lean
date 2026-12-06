// S131. Chain ladder, Bornhuetter-Ferguson and Benktander on the CAS Schedule P workers' compensation triangle (studies/data/cas-wkcomp-lags.csv),
// with the BF prior fitted (Buhlmann-Straub on the company's earlier developed accident years), not hand-set.
// Design: reserving backtest at the end of calendar year 1997 (cutoff c = 9): AY 1988+s is seen at lags 1..10-s (s = 0..9). Target: the lag-10 incurred
// loss ratio of each open AY s = 1..9 (seen at lag a = 10-s), which the file holds (full square). Everything below uses only cells with s'+lag-1 <= 9.
//   CL   = X_a * F_a, F_a = product of pooled (premium-weighted) link ratios f_b, b = a..9 (pooled over companies and AYs known at cutoff).
//   BF   = X_a + (1 - 1/F_a) * prior;   GB (Benktander, one iteration) = X_a + (1 - 1/F_a) * BF.
//   prior A = company BS estimate (E.fitBS) on the CL-developed ultimates of the company's EARLIER AYs 0..s-1 (leak-free in time, n >= 2);
//   prior B = portfolio premium-weighted mean of the same ultimates (no company credibility, the classical 'market loss ratio');
//   prior C = company BS on the ultimates of all OTHER AYs (younger ones included; more data, not a plan made in advance).
// Held out: premium-weighted squared error of the lag-10 ratio, by seen lag a; delta vs CL in % of CL MSE (SE optimistic: the same company recurs across AYs).
// Argument 'paid' uses the paid triangle instead of incurred (incurred barely develops here: pooled F_a 0.94-1.0, so BF's unreported share is about 0).
// Run: node studies/runs/cas-bf.js [paid]
'use strict';
const fs = require('fs'), path = require('path');
const E = require('../../app/engine.js');
const sum = (a) => a.reduce((s, x) => s + x, 0);
const FLOOR = 0.1, T0 = 1988, TT = 10, COL = process.argv[2] === 'paid' ? 5 : 4;
const rows = fs.readFileSync(path.join(__dirname, '../data/cas-wkcomp-lags.csv'), 'utf8').split('\n')
  .filter((l) => l && !l.startsWith('#') && !l.startsWith('GR')).map((l) => l.split(',').map(Number));
const cos = [...new Set(rows.map((r) => r[0]))], idx = new Map(cos.map((g, j) => [g, j]));
const J = cos.length;
const X = Array.from({ length: TT + 1 }, () => cos.map(() => Array(TT).fill(0))), W = Array.from({ length: TT + 1 }, () => cos.map(() => Array(TT).fill(0)));
for (const r of rows) { const [g, ay, lag, pr] = r, inc = r[COL]; if (pr / 1000 >= FLOOR && inc >= 0) { const j = idx.get(g); W[lag][j][ay - T0] = pr / 1000; X[lag][j][ay - T0] = inc / pr; } }
const lagOf = (s) => TT - s; // lag seen at cutoff 1997 for AY index s
const seen = (j, s) => W[lagOf(s)][j][s] > 0;
function deltaSE(a, b, ww) {
  const Wt = sum(ww), dm = sum(a.map((x, i) => (x - b[i]) * ww[i])) / Wt, mb = sum(b.map((x, i) => x * ww[i])) / Wt;
  return [100 * dm / mb, 100 * Math.sqrt(sum(a.map((x, i) => (ww[i] * ((x - b[i]) - dm)) ** 2))) / Wt / mb];
}

// ---- 1. link ratios at the cutoff, pooled
const f = Array(TT + 1).fill(1), F = Array(TT + 2).fill(1);
console.log("--- 1. pooled link ratios f_b (lag b+1 / lag b, AYs with lag b+1 seen at the end of 1997: s <= 9-b), F_a = product f_b, b = a..9, p_a = 1/F_a");
for (let b = 1; b <= 9; b++) {
  let n = 0, d = 0, cnt = 0;
  for (let j = 0; j < J; j++) for (let s = 0; s <= TT - 1 - b; s++) if (W[b][j][s] > 0 && W[b + 1][j][s] > 0) { n += W[b][j][s] * X[b + 1][j][s]; d += W[b][j][s] * X[b][j][s]; cnt++; }
  f[b] = n / d; console.log(`  f_${b} = ${f[b].toFixed(4)}  (${cnt} cells)`);
}
for (let a = 9; a >= 1; a--) F[a] = F[a + 1] * f[a];
console.log('  a:   ' + [1, 2, 3, 4, 5, 6, 7, 8, 9].map((a) => String(a).padStart(7)).join(''));
console.log('  F_a: ' + [1, 2, 3, 4, 5, 6, 7, 8, 9].map((a) => F[a].toFixed(3).padStart(7)).join(''));
console.log('  p_a: ' + [1, 2, 3, 4, 5, 6, 7, 8, 9].map((a) => (1 / F[a]).toFixed(3).padStart(7)).join(''));

// ---- 2. CL ultimates of every company-AY seen at the cutoff (AY 0 is known: lag 10)
const U = cos.map((_, j) => Array.from({ length: TT }, (_, s) => (seen(j, s) ? X[lagOf(s)][j][s] * F[lagOf(s)] : null)));
const wP = (j, s) => W[lagOf(s)][j][s];

function priorBS(hist) { // company BS rates on ultimates of AYs in hist; null for companies with < 2 valid AYs
  const n = cos.map((_, j) => hist.filter((s) => U[j][s] !== null).length), ids = cos.map((_, j) => j).filter((j) => n[j] >= 2);
  const d = { X: ids.map((j) => hist.map((s) => (U[j][s] === null ? 0 : U[j][s]))), w: ids.map((j) => hist.map((s) => (U[j][s] === null ? 0 : wP(j, s)))) };
  let rates;
  try { rates = E.fitBS(d).rates; } catch (e) { rates = null; }
  const out = cos.map(() => null); if (rates) ids.forEach((j, i) => { out[j] = rates[i]; });
  return out;
}
function priorMarket(hist) {
  let nu = 0, de = 0;
  for (let j = 0; j < J; j++) for (const s of hist) if (U[j][s] !== null) { nu += wP(j, s) * U[j][s]; de += wP(j, s); }
  return cos.map((_, j) => (hist.filter((s) => U[j][s] !== null).length >= 2 ? nu / de : null));
}

const M = ['CL', 'BF (A: company BS, earlier AYs)', 'BF (B: market mean)', 'BF (C: company BS, all other AYs)', 'GB (A)', 'GB (C)', '50/50 CL, BF(A)'];
const bucket = (a) => (a === 1 ? 'a=1' : a <= 3 ? 'a=2-3' : a <= 6 ? 'a=4-6' : 'a=7-9');
const R = {}; // R[bucket][method] = {e:[], w:[]}, 'all'
const add = (b, nm, e, w) => { R[b] = R[b] || {}; R[b][nm] = R[b][nm] || { e: [], w: [] }; R[b][nm].e.push(e); R[b][nm].w.push(w); };
const perAY = {}, zs = {};
let nEval = 0;
for (let s = 3; s <= 9; s++) { // s >= 3: three earlier AYs for prior A
  const a = lagOf(s), pa = 1 / F[a];
  const A = priorBS([...Array(s).keys()]), B = priorMarket([...Array(s).keys()]), C = priorBS([...Array(TT).keys()].filter((t) => t !== s));
  perAY[s] = { n: 0 };
  for (let j = 0; j < J; j++) {
    if (!(W[a][j][s] > 0 && W[10][j][s] > 0) || A[j] === null || B[j] === null || C[j] === null) continue;
    const x = X[a][j][s], y = X[10][j][s], w = W[10][j][s];
    const cl = x * F[a], bfA = x + (1 - pa) * A[j], bfB = x + (1 - pa) * B[j], bfC = x + (1 - pa) * C[j];
    const p = { 'CL': cl, 'BF (A: company BS, earlier AYs)': bfA, 'BF (B: market mean)': bfB, 'BF (C: company BS, all other AYs)': bfC,
      'GB (A)': x + (1 - pa) * bfA, 'GB (C)': x + (1 - pa) * bfC, '50/50 CL, BF(A)': 0.5 * cl + 0.5 * bfA };
    for (const nm of M) { const e = (p[nm] - y) ** 2; add(bucket(a), nm, e, w); add('all', nm, e, w); (perAY[s][nm] = perAY[s][nm] || { e: [], w: [] }); perAY[s][nm].e.push(e); perAY[s][nm].w.push(w); }
    (zs[a] = zs[a] || []).push([cl, bfA, y, w]);
    perAY[s].n++; nEval++;
  }
}
console.log(`\n--- 2. held out: lag-10 loss ratio of AY s = 3..9 (seen at lag a = 10-s), ${nEval} company-AYs; MSE x 1e4 for CL and Δ vs CL in % of CL MSE ± SE`);
for (const b of ['a=1', 'a=2-3', 'a=4-6', 'a=7-9', 'all']) {
  const ww = R[b].CL.w, mse = sum(R[b].CL.e.map((e, i) => e * ww[i])) / sum(ww);
  console.log(`  ${b}  (n = ${ww.length}; CL MSE ${(mse * 1e4).toFixed(1)})`);
  for (const nm of M.slice(1)) { const [d, se] = deltaSE(R[b][nm].e, R[b].CL.e, ww); console.log(`      ${nm.padEnd(36)} ${(d >= 0 ? '+' : '') + d.toFixed(1)} ± ${se.toFixed(1)}`); }
}
console.log('\nby AY (seen lag a = 10-s), all companies, Δ vs CL in %:');
console.log('method'.padEnd(38) + [3, 4, 5, 6, 7, 8, 9].map((s) => (T0 + s + '/' + lagOf(s)).padStart(10)).join(''));
for (const nm of M.slice(1)) console.log(nm.padEnd(38) + [3, 4, 5, 6, 7, 8, 9].map((s) => { const d = deltaSE(perAY[s][nm].e, perAY[s].CL.e, perAY[s].CL.w)[0]; return ((d >= 0 ? '+' : '') + d.toFixed(1)).padStart(10); }).join(''));

// ex post (not leak-free) weight Z_a on CL in Z*CL + (1-Z)*BF(A) that minimises the premium-weighted squared error at each seen lag a: where CL and BF each earn their keep
console.log('\nex post best Z_a on CL in Z*CL + (1-Z)*BF(A), by seen lag (descriptive, not a forecast; p_a = share developed):');
for (let a = 1; a <= 9; a++) if (zs[a]) {
  // minimise sum w (y - bf - Z (cl - bf))^2
  const num = sum(zs[a].map(([c, b, y, w]) => w * (y - b) * (c - b))), den = sum(zs[a].map(([c, b, y, w]) => w * (c - b) ** 2));
  console.log(`  a = ${a}: p_a ${(1 / F[a]).toFixed(3)}  Z* ${(num / den).toFixed(2)}  (n = ${zs[a].length})`);
}
