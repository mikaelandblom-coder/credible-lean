// S174: per-region Z for short, zero-heavy loss-cost series that does not read level differences as noise
// (Uzbek cotton and grain, theta = 0.9; data and L recipe as S171-S173).
// Why S173 failed: for a nonnegative series with k nonzero years of n, n*Lbar^2/s^2 <= k(n-1)/(n-k) (equality iff
// the k losses are equal), so a region judged by its own variance is never more than ~sqrt(k) own-sd above zero; with
// k = 1-4 of 15 every region "fits" the collective mean, and tau^2 -> 0. Printed per region below ("t2", "bound").
// The estimator (distribution-free, moments only; literature §10al, §10ap, §10by):
//   1. level index s_j = sd of the detrended yield ratio R_jt = y_jt/yhat_jt (all n years, uncensored);
//   2. prior level m_j = c*s_j^a, fitted across regions by the log-link moment equations
//      sum_j (Lbar_j - c s_j^a)(1, log s_j) = 0 (quasi-Poisson score; no family assumed, zeros allowed);
//   3. variance power p: OLS of log s2_j on log m_j over regions (clipped to [1, 2]); the variance function is
//      evaluated at the prior level m_j, never at the region's own mean (Ohlsson-Johansson 2006: Var(L|U) = phi (mU)^p);
//   4. ratio units Y_jt = L_jt/m_j with volumes w_j = m_j^(2-p) (RatioUnits, §10al), corrBS with one pooled variance
//      (E.fitVC pooled: S106 rho, MINQUE tau^2, GLS), rate_j = m_j * rateY_j; Z_j from the engine (eq. (26)).
// Compared: pooled (S173 'pooled', one Z), own (S173 'own'), synthetic m_j alone, raw mean, grand mean.
// Checks: leave-one-year-out prediction of L_jt (everything refitted on 14 years, MSE x 1e4, all regions) and a
// year bootstrap of Z_j (years resampled, s_j, m_j, p refitted in each draw).
// Run: node studies/runs/uzb-levelz.js [nBoot=1000]
'use strict';
const fs = require('fs'), path = require('path');
const E = require('../../app/engine.js');
const sum = (a) => a.reduce((s, x) => s + x, 0), mean = (a) => sum(a) / a.length;
const vr = (a) => { const m = mean(a); return sum(a.map((x) => (x - m) ** 2)) / (a.length - 1); };
const q = (a, p) => { const s = [...a].filter((x) => !isNaN(x)).sort((x, y) => x - y); return s[Math.min(s.length - 1, Math.floor(p * s.length))]; };
const theta = 0.9, NB = +(process.argv[2] || 1000);
// detrended ratio and loss cost, trend fitted on the years given (t = calendar index)
function ratios(y, ts) {
  const tb = mean(ts), yb = mean(ts.map((t) => y[t]));
  const b = sum(ts.map((t) => (t - tb) * (y[t] - yb))) / sum(ts.map((t) => (t - tb) ** 2)), a = yb - b * tb;
  return y.map((v, t) => v / (a + b * t));
}
// log-link moment fit of Lbar_j = c s_j^a (Newton on the quasi-Poisson score)
function levelFit(Lb, s) {
  const x = s.map(Math.log); let a = 1, lc = Math.log(Math.max(mean(Lb), 1e-12)) - mean(x);
  for (let it = 0; it < 100; it++) {
    const mu = x.map((xi) => Math.exp(lc + a * xi)), r = Lb.map((l, j) => l - mu[j]);
    const g0 = sum(r), g1 = sum(r.map((v, j) => v * x[j]));
    const h00 = sum(mu), h01 = sum(mu.map((v, j) => v * x[j])), h11 = sum(mu.map((v, j) => v * x[j] * x[j]));
    const det = h00 * h11 - h01 * h01, da = (h00 * g1 - h01 * g0) / det, dc = (h11 * g0 - h01 * g1) / det;
    lc += dc; a += da; if (Math.abs(da) + Math.abs(dc) < 1e-12) break;
  }
  return { a, m: x.map((xi) => Math.exp(lc + a * xi)) };
}
function powerP(s2, m) {
  const ix = s2.map((v, j) => j).filter((j) => s2[j] > 0), x = ix.map((j) => Math.log(m[j])), y = ix.map((j) => Math.log(s2[j]));
  const xb = mean(x), yb = mean(y), p = sum(x.map((v, i) => (v - xb) * (y[i] - yb))) / sum(x.map((v) => (v - xb) ** 2));
  return { raw: p, p: Math.min(2, Math.max(1, p)) };
}
// all estimators on the years `ts` (indices into the 15 years); returns per-region rates and Z
function fitAll(Y, ts, fixP) {
  const R = Y.map((y) => ratios(y, ts)), L = R.map((r) => ts.map((t) => Math.max(0, theta - r[t]) / theta));
  const n = ts.length, Lb = L.map(mean), s = R.map((r) => Math.sqrt(vr(ts.map((t) => r[t])))), s2 = L.map(vr);
  const one = (w) => L.map((r, j) => r.map(() => w[j]));
  const pl = E.fitVC({ X: L, w: one(L.map(() => 1)) }, { pooled: true });
  const lv = levelFit(Lb, s), m = lv.m, pp = powerP(s2, m), p = fixP == null ? pp.p : fixP;
  const wj = m.map((x) => x ** (2 - p)), wn = wj.map((x) => x / mean(wj));
  const rt = E.fitVC({ X: L.map((r, j) => r.map((v) => v / m[j])), w: one(wn) }, { pooled: true });
  const own = fitOwn(L);
  const grand = mean(Lb);
  return { n, Lb, s, s2, m, a: lv.a, p, pRaw: pp.raw, pl, rt, own,
    rate: { grand: Lb.map(() => grand), own: Lb, pooled: pl.rates, synth: m, level: rt.rates.map((r, j) => r * m[j]), ownvar: own.rates } };
}
function solve(A, b) {
  const n = b.length, M = A.map((r, i) => [...r, b[i]]);
  for (let c = 0; c < n; c++) {
    let p = c; for (let r = c + 1; r < n; r++) if (Math.abs(M[r][c]) > Math.abs(M[p][c])) p = r;
    [M[c], M[p]] = [M[p], M[c]];
    for (let r = c + 1; r < n; r++) { const f = M[r][c] / M[c][c]; for (let k = c; k <= n; k++) M[r][k] -= f * M[c][k]; }
  }
  const x = new Array(n).fill(0);
  for (let r = n - 1; r >= 0; r--) x[r] = (M[r][n] - sum(M[r].slice(r + 1, n).map((v, k) => v * x[r + 1 + k]))) / M[r][r];
  return x;
}
// S173 'own': raw sigma_j^2 (floored at 0.1 % of pooled), S106 rho, MINQUE tau^2, GLS
function fitOwn(L) {
  const J = L.length, n = L[0].length, m = L.map(mean), own = L.map(vr), pooled = mean(own);
  const s2 = own.map((x) => Math.max(x, 1e-3 * pooled)), sd = s2.map(Math.sqrt);
  let qn = 0, qa = 0;
  for (let i = 0; i < J; i++) for (let j = i + 1; j < J; j++) {
    let qq = 0; for (let t = 0; t < n; t++) qq += (L[i][t] - m[i]) * (L[j][t] - m[j]);
    qn += qq; qa += sd[i] * sd[j] * (n - 1);
  }
  const rho = Math.min(Math.max(qn / qa, 0), 1 - 1e-9), wt = new Array(J).fill(n);
  const Sig = s2.map((x, i) => s2.map((_, j) => (i === j ? x / n : rho * sd[i] * sd[j] / n)));
  const t0 = Math.max(E.thesisTau(m, wt, Sig).tau2, 0), tau2 = Math.max(E.minqueTau(m, Sig, t0), 0);
  const K = Sig.map((r, i) => r.map((x, j) => x + (i === j ? tau2 : 0)));
  const u = solve(K, new Array(J).fill(1)), tot = sum(u), b = u.map((x) => x / tot), s = 1 / tot, mu = sum(b.map((bj, j) => bj * m[j]));
  const z = tau2 > 0 ? b.map((bj, j) => (1 - bj) * tau2 / (K[j][j] - s)) : b.map(() => 0);
  return { z, tau2, rates: m.map((x, j) => z[j] * x + (1 - z[j]) * mu) };
}
const KEYS = ['grand', 'own', 'pooled', 'ownvar', 'synth', 'level'];
for (const crop of ['cotton', 'grain']) {
  const lines = fs.readFileSync(path.join(__dirname, `../data/uzb/${crop}-region.csv`), 'utf8').trim().split('\n').filter((l) => !l.startsWith('#'));
  const T = 15, names = [], Y = [];
  for (const l of lines.slice(1)) { const c = l.split(','); names.push(c[0].replace(' region', '').replace('Republic of ', '')); Y.push(c.slice(1, 1 + T).map(Number)); }
  const J = names.length, all = Array.from({ length: T }, (_, t) => t), f = fitAll(Y, all);
  const L = Y.map((y) => { const r = ratios(y, all); return r.map((x) => Math.max(0, theta - x) / theta); });
  console.log(`\n=== ${crop}: J = ${J}, n = ${T}, theta = ${theta} ===`);
  console.log(`level fit Lbar = c s^a: a = ${f.a.toFixed(2)}; variance power p^ = ${f.pRaw.toFixed(2)} (used ${f.p.toFixed(2)}); rank corr s_j ~ Lbar_j ${rankCor(f.s, f.Lb).toFixed(2)}`);
  console.log(`pooled: rho ${f.pl.rho.toFixed(3)} tau2 ${f.pl.tau2.toExponential(2)} Z ${f.pl.z[0].toFixed(3)} | own var: tau2 ${f.own.tau2.toExponential(2)} | ratio units: rho ${f.rt.rho.toFixed(3)} tau2 (Var U) ${f.rt.tau2.toExponential(2)}`);
  console.log('region        k  t2   bound | Lbar%  s_R   m%    | Z pooled  Z level | rate% pooled  level');
  for (let j = 0; j < J; j++) {
    const k = L[j].filter((x) => x > 0).length, t2 = f.s2[j] > 0 ? T * f.Lb[j] ** 2 / f.s2[j] : NaN;
    console.log(`${names[j].padEnd(13)} ${k}  ${t2.toFixed(2)} ${(k * (T - 1) / (T - k)).toFixed(2)}  | ${(100 * f.Lb[j]).toFixed(2)}  ${f.s[j].toFixed(3)} ${(100 * f.m[j]).toFixed(2)} | ${f.pl.z[j].toFixed(2)}      ${f.rt.z[j].toFixed(2)}    | ${(100 * f.rate.pooled[j]).toFixed(2)}  ${(100 * f.rate.level[j]).toFixed(2)}`);
  }
  // leave-one-year-out prediction of the held-out year's L_jt
  const se = Object.fromEntries(KEYS.map((k) => [k, 0])), seP = { p1: 0, p2: 0 };
  for (let h = 0; h < T; h++) {
    const ts = all.filter((t) => t !== h), g = fitAll(Y, ts), g1 = fitAll(Y, ts, 1), g2 = fitAll(Y, ts, 2);
    const Lh = Y.map((y) => Math.max(0, theta - ratios(y, ts)[h]) / theta);
    for (const k of KEYS) se[k] += sum(Lh.map((l, j) => (l - g.rate[k][j]) ** 2));
    seP.p1 += sum(Lh.map((l, j) => (l - g1.rate.level[j]) ** 2)); seP.p2 += sum(Lh.map((l, j) => (l - g2.rate.level[j]) ** 2));
  }
  const sc = (x) => (1e4 * x / (T * J)).toFixed(3);
  console.log('leave-one-year-out MSE x 1e4: ' + KEYS.map((k) => `${k} ${sc(se[k])}`).join(', ') + `; level with p = 1: ${sc(seP.p1)}, p = 2: ${sc(seP.p2)}`);
  console.log('  relative to pooled = 100: ' + KEYS.map((k) => `${k} ${(100 * se[k] / se.pooled).toFixed(1)}`).join(', '));
  // year bootstrap: everything refitted
  const u = E.rng(174), B = { zl: [], zp: [], tl: 0, tp: 0, a: [], p: [] }, mse = Object.fromEntries(KEYS.map((k) => [k, 0]));
  for (let b = 0; b < NB; b++) {
    const ix = Array.from({ length: T }, () => Math.floor(u() * T)); // resampled years keep their calendar index (trend)
    const g = fitBoot(Y, ix);
    for (const k of KEYS) mse[k] += sum(g.rate[k].map((r, j) => (r - f.Lb[j]) ** 2));
    B.zl.push(g.rt.z); B.zp.push(g.pl.z); B.tl += g.rt.tau2 > 0; B.tp += g.pl.tau2 > 0; B.a.push(g.a); B.p.push(g.pRaw);
  }
  const ci = (arr, j) => [0.05, 0.5, 0.95].map((p) => q(arr.map((z) => z[j]), p).toFixed(2)).join('/');
  console.log(`year bootstrap (${NB}): tau2 > 0 in ${(100 * B.tp / NB).toFixed(0)}% (pooled), ${(100 * B.tl / NB).toFixed(0)}% (ratio units); a 5/50/95 ${[0.05, 0.5, 0.95].map((p) => q(B.a, p).toFixed(2)).join('/')}; p^ raw 5/50/95 ${[0.05, 0.5, 0.95].map((p) => q(B.p, p).toFixed(2)).join('/')}`);
  console.log(`resampling world (truth = the full-data region means Lbar_j, histories = the bootstrap draws): rate MSE x 1e4 ` + KEYS.map((k) => `${k} ${(1e4 * mse[k] / (NB * J)).toFixed(3)}`).join(', ') + '; pooled = 100: ' + KEYS.map((k) => `${k} ${(100 * mse[k] / mse.pooled).toFixed(0)}`).join(', '));
  console.log('region        Z pooled 5/50/95   Z level 5/50/95');
  for (let j = 0; j < J; j++) console.log(`${names[j].padEnd(13)} ${ci(B.zp, j)}    ${ci(B.zl, j)}`);
}
// bootstrap fit: years resampled with replacement; the trend and all moments use the drawn (t, y) pairs
function fitBoot(Y, ix) {
  const n = ix.length, tb = mean(ix);
  const R = Y.map((y) => {
    const yb = mean(ix.map((t) => y[t])), den = sum(ix.map((t) => (t - tb) ** 2));
    const b = den > 0 ? sum(ix.map((t) => (t - tb) * (y[t] - yb))) / den : 0, a = yb - b * tb;
    return ix.map((t) => y[t] / (a + b * t));
  });
  const L = R.map((r) => r.map((x) => Math.max(0, theta - x) / theta)), Lb = L.map(mean), s = R.map((r) => Math.sqrt(vr(r))), s2 = L.map(vr);
  const one = (w) => L.map((r, j) => r.map(() => w[j]));
  const pl = E.fitVC({ X: L, w: one(L.map(() => 1)) }, { pooled: true });
  const lv = levelFit(Lb, s), m = lv.m.map((x) => Math.max(x, 1e-6)), pp = powerP(s2, m);
  const wj = m.map((x) => x ** (2 - pp.p)), wn = wj.map((x) => x / mean(wj));
  const rt = E.fitVC({ X: L.map((r, j) => r.map((v) => v / m[j])), w: one(wn) }, { pooled: true });
  const own = fitOwn(L), grand = mean(Lb);
  const rate = { grand: Lb.map(() => grand), own: Lb, pooled: pl.rates, synth: m, level: rt.rates.map((r, j) => r * m[j]), ownvar: own.rates };
  return { pl, rt, a: lv.a, pRaw: pp.raw, n, rate };
}
function rankCor(a, b) {
  const rk = (x) => x.map((v) => x.filter((y) => y < v).length + (x.filter((y) => y === v).length - 1) / 2);
  const ra = rk(a), rb = rk(b), ma = mean(ra), mb = mean(rb);
  return sum(ra.map((x, i) => (x - ma) * (rb[i] - mb))) / Math.sqrt(sum(ra.map((x) => (x - ma) ** 2)) * sum(rb.map((x) => (x - mb) ** 2)));
}
