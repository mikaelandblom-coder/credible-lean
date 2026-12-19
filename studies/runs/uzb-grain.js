// S172 (grain analogue of S171/uzb-cotton.js): cross-region correlation of annual cotton loss costs, 13 Uzbek regions x 15 years (2010-2024), and the
// correlated Z against the plain Buhlmann Z of Nosurullaev (2026) (studies/literature.md §10ai-2).
// Data: studies/data/uzb/grain-region.csv (siat.stat.uz indicator 1.03.03.0009, grain crops, t).
// Recipe (paper): per-region OLS linear trend of production, L_t = max(0, theta - y_t/yhat_t)/theta, T0 = mean L,
//   EPV = mean within-region variance of L, VHM = var_i(Lbar_i) - EPV/n (0 if <= 0), Z = n/(n + EPV/VHM).
// Pair estimator (S106, rma-corn.js corrBins with all weights 1): rho_jk = Q_jk/(s_j s_k ((T-2) + S^2/(w_j w_k))),
//   which with w = 1 is the sample correlation of the two regions' L series.
// Correlated Z: L_it = mu_i + c_t + e_it, r = gamma/EPV -> v0 = (1-r) EPV, a = VHM + r EPV/n, Z = n/(n + v0/a).
// Run: node studies/runs/uzb-grain.js [nBoot=4000]
'use strict';
const fs = require('fs'), path = require('path');
const E = require('../../app/engine.js');
const sum = (a) => a.reduce((s, x) => s + x, 0), mean = (a) => sum(a) / a.length;
const lines = fs.readFileSync(path.join(__dirname, '../data/uzb/grain-region.csv'), 'utf8').trim().split('\n').filter((l) => !l.startsWith('#'));
const years = lines[0].split(',').slice(1).map(Number);
const T = 15, J = lines.length - 1;
const names = [], Y = [];
for (const l of lines.slice(1)) { const c = l.split(','); names.push(c[0]); Y.push(c.slice(1, 1 + T).map(Number)); }

function lossCost(y, theta) {
  const t = y.map((_, i) => i), tb = mean(t), yb = mean(y);
  const b = sum(t.map((x, i) => (x - tb) * (y[i] - yb))) / sum(t.map((x) => (x - tb) ** 2)), a = yb - b * tb;
  return y.map((v, i) => Math.max(0, theta - v / (a + b * i)) / theta);
}
const vr = (a) => { const m = mean(a); return sum(a.map((x) => (x - m) ** 2)) / (a.length - 1); };
const cor = (a, b) => { const ma = mean(a), mb = mean(b); let q = 0, sa = 0, sb = 0; for (let t = 0; t < a.length; t++) { q += (a[t] - ma) * (b[t] - mb); sa += (a[t] - ma) ** 2; sb += (b[t] - mb) ** 2; } return sa > 0 && sb > 0 ? q / Math.sqrt(sa * sb) : NaN; };
// mean pair correlation (S106 estimator, w = 1) and mean pair covariance, over rows of L (J x n)
function pairs(L) {
  const n = L[0].length, rs = [], cs = []; let skipped = 0;
  for (let j = 0; j < J; j++) for (let k = j + 1; k < J; k++) {
    const r = cor(L[j], L[k]); if (isNaN(r)) { skipped++; continue; }
    rs.push(r);
    const mj = mean(L[j]), mk = mean(L[k]); cs.push(sum(L[j].map((x, t) => (x - mj) * (L[k][t] - mk))) / (n - 1));
  }
  return { r: mean(rs), cov: mean(cs), np: rs.length, skipped };
}
function zs(L, rho) {
  const n = L[0].length, m = L.map(mean), EPV = mean(L.map(vr)), V = vr(m) - EPV / n;
  const plain = V > 0 ? n / (n + EPV / V) : 0;
  const r = rho.r, v0 = (1 - r) * EPV, a = V + r * EPV / n;
  const corr = a > 0 && v0 > 0 ? n / (n + v0 / a) : (a > 0 ? 1 : 0);
  const covr = Math.max(0, rho.cov / EPV); const a2 = V + covr * EPV / n, v02 = (1 - covr) * EPV;
  const corr2 = a2 > 0 && v02 > 0 ? n / (n + v02 / a2) : 0;
  return { EPV, VHM: V, plain, r, a, v0, corr, corr2, T0: m };
}
const q = (a, p) => { const s = [...a].filter((x) => !isNaN(x)).sort((x, y) => x - y); return s[Math.min(s.length - 1, Math.floor(p * s.length))]; };
const NB = +(process.argv[2] || 4000);

console.log(`Uzbek grain, J = ${J} regions, years ${years[0]}-${years[T - 1]} (n = ${T})`);
for (const theta of [0.9, 0.85, 0.8]) {
  const L = Y.map((y) => lossCost(y, theta));
  const p = pairs(L), z = zs(L, p);
  const zeroShare = sum(L.map((r) => r.filter((x) => x === 0).length)) / (J * T);
  console.log(`\ntheta = ${theta}: share of region-years with no loss ${(100 * zeroShare).toFixed(0)}%, regions with a constant-zero series ${L.filter((r) => r.every((x) => x === 0)).length}`);
  console.log(`  EPV ${z.EPV.toFixed(5)}  VHM ${z.VHM.toExponential(3)}  k ${(z.EPV / z.VHM).toFixed(1)}  plain Z ${z.plain.toFixed(3)}  mean T0 ${(100 * mean(z.T0)).toFixed(2)}%`);
  console.log(`  pair estimator: mean rho ${z.r.toFixed(3)} over ${p.np} pairs (${p.skipped} skipped); mean cov / EPV ${(p.cov / z.EPV).toFixed(3)}`);
  console.log(`  correlated Z: a = ${z.a.toExponential(3)}, v0 = ${z.v0.toFixed(5)}, Z = ${z.corr.toFixed(3)} (with gamma = mean cov: ${z.corr2.toFixed(3)})`);
  if (theta === 0.9) {
    console.log('  T0 by region (%): ' + names.map((n, i) => `${n.replace(' region', '')} ${(100 * z.T0[i]).toFixed(2)}`).join(', '));
    console.log('  years with a loss at 90%, regions per year: ' + years.slice(0, T).map((y, t) => `${String(y).slice(2)}:${L.filter((r) => r[t] > 0).length}`).join(' '));
  }
  // year bootstrap (years as replicates, as S106) and permutation null (each region's years permuted independently)
  const u = E.rng(172 + Math.round(theta * 100)), bs = { r: [], plain: [], corr: [] };
  for (let b = 0; b < NB; b++) {
    const ix = Array.from({ length: T }, () => Math.floor(u() * T)), Lb = L.map((r) => ix.map((t) => r[t]));
    const pb = pairs(Lb), zb = zs(Lb, pb); bs.r.push(pb.r); bs.plain.push(zb.plain); bs.corr.push(zb.corr);
  }
  const nl = [];
  for (let b = 0; b < 1000; b++) { const Lp = L.map((r) => { const ix = Array.from({ length: T }, (_, t) => t); for (let i = T - 1; i > 0; i--) { const k = Math.floor(u() * (i + 1)); [ix[i], ix[k]] = [ix[k], ix[i]]; } return ix.map((t) => r[t]); }); nl.push(pairs(Lp).r); }
  const sd = (a) => Math.sqrt(vr(a));
  console.log(`  year bootstrap (${NB}): rho 5/50/95% ${[0.05, 0.5, 0.95].map((x) => q(bs.r, x).toFixed(2)).join(' / ')}; correlated Z 5/50/95% ${[0.05, 0.5, 0.95].map((x) => q(bs.corr, x).toFixed(2)).join(' / ')}; plain Z 5/50/95% ${[0.05, 0.5, 0.95].map((x) => q(bs.plain, x).toFixed(2)).join(' / ')}`);
  console.log(`  permutation null of the mean rho: mean ${mean(nl).toFixed(3)}, sd ${sd(nl).toFixed(3)} (observed ${z.r.toFixed(3)} = ${((z.r - mean(nl)) / sd(nl)).toFixed(1)} sd)`);
}

// Common-shock diagnostics (S172): is the paper's VHM < 0 / Z = 0 for grain a common year shock?
console.log('\n--- common-shock diagnostics ---');
{
  // uncensored relative deviations d_it = y_t/yhat_t - 1 (no max(0,.) censoring): cross-region mean pair correlation
  const D = Y.map((y) => { const t = y.slice(0, T).map((_, i) => i), tb = mean(t), yb = mean(y.slice(0, T));
    const b = sum(t.map((x, i) => (x - tb) * (y[i] - yb))) / sum(t.map((x) => (x - tb) ** 2)), a = yb - b * tb;
    return t.map((x, i) => y[i] / (a + b * x) - 1); });
  const pd = pairs(D);
  console.log(`uncensored relative deviation y/yhat - 1: mean pair rho ${pd.r.toFixed(3)} (${pd.np} pairs); share of variance in the year mean: ${(vr(years.slice(0, T).map((_, t) => mean(D.map((r) => r[t])))) / mean(D.map(vr))).toFixed(3)}`);
  console.log('mean deviation by year (%): ' + years.slice(0, T).map((y, t) => `${String(y).slice(2)}:${(100 * mean(D.map((r) => r[t]))).toFixed(1)}`).join(' '));
  console.log('sd of deviation by region (%): ' + names.map((n, i) => `${n.replace(' region', '').replace('Republic of ', '')} ${(100 * Math.sqrt(vr(D[i]))).toFixed(1)}`).join(', '));
  for (const theta of [0.9, 0.85, 0.8]) {
    const L = Y.map((y) => lossCost(y, theta)), p = pairs(L), z = zs(L, p), n = T;
    const Ly = years.slice(0, T).map((_, t) => mean(L.map((r) => r[t])));
    // region means with the yearly cross-region mean removed: VHM is then free of c_bar
    const yc = L.map((r) => r.map((x, t) => x - Ly[t])), mc = yc.map(mean);
    const epvc = mean(yc.map(vr)) * J / (J - 1); // within variance after removing year mean (df-adjusted)
    console.log(`theta ${theta}: share of region-years with loss ${(100 * (1 - sum(L.map((r) => r.filter((x) => x === 0).length)) / (J * T))).toFixed(0)}%; VHM ${z.VHM.toExponential(2)} (EPV/n ${(z.EPV / n).toExponential(2)}, var_i(Lbar) ${(z.VHM + z.EPV / n).toExponential(2)}); year-mean variance share of EPV ${(vr(Ly) / z.EPV).toFixed(3)}; year-demeaned EPV ${epvc.toFixed(5)}, var_i(Lbar_i) ${vr(mc).toExponential(2)}, VHM after year removal ${(vr(mc) - epvc / n).toExponential(2)}; years with a loss: ` + Ly.map((x, t) => `${String(years[t]).slice(2)}:${L.filter((r) => r[t] > 0).length}`).join(' '));
  }
}
