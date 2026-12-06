// S129. Real-time version of S128's "BS plus η" on CAS Schedule P workers' compensation (all development lags,
// studies/data/cas-wkcomp-lags.csv, built by cas-schedulep-data.py ... wkcomp lags).
// S128 took η = premium-weighted mean residual of AY k-1 at development lag 10 (fully developed). When AY k is priced, at the end of
// calendar year k-1, AY s ≤ k-1 has been seen only at lag (k-1-s)+1: AY k-1 at lag 1, AY k-2 at lag 2, ...
// Real-time η: the same residual computed on what the actuary saw, i.e. the lag-a column of the triangle for AYs 0..k-a (lag a of AY s is
// known when s ≤ k-a, and at the age-a diagonal of calendar year s+a-1): ρ = (loss ratio of AY k-a at lag a) − (company's premium-weighted mean
// of its lag-a ratios over AYs ≤ k-a), averaged over companies by premium. a = 1 is the newest information (AY k-1 at lag 1); a = 2, 3 are older but more mature.
// Scaling to lag-10 units: raw (×1), ×f_a (pooled ratio of lag-10 to lag-a loss ratios) and ×b_a (through-origin regression of the lag-10
// portfolio residual on the lag-a one over the training AYs).
// Baseline BS stays S128's (company mean from the lag-10 loss ratios of AYs 0..k-1: this is the long-history reading, where the company means
// come from AYs old enough to be mature; here AYs k-9..k-1 are not, so BS itself is optimistic in this file). Only η is restricted.
// Run: node studies/runs/cas-realtime.js
'use strict';
const fs = require('fs'), path = require('path');
const E = require('../../app/engine.js');
const sum = (a) => a.reduce((s, x) => s + x, 0);
const FLOOR = 0.1, MINY = 4, T0 = 1988, TT = 10;
const rows = fs.readFileSync(path.join(__dirname, '../data/cas-wkcomp-lags.csv'), 'utf8').split('\n')
  .filter((l) => l && !l.startsWith('#') && !l.startsWith('GR')).map((l) => l.split(',').map(Number));
const cos = [...new Set(rows.map((r) => r[0]))], idx = new Map(cos.map((g, j) => [g, j]));
// X[l][j][s], W[l][j][s]: loss ratio and premium ($M) at development lag l (1..10); 0 if invalid (premium < $0.1M or negative loss)
const X = Array.from({ length: TT + 1 }, () => cos.map(() => Array(TT).fill(0))), W = Array.from({ length: TT + 1 }, () => cos.map(() => Array(TT).fill(0)));
for (const [g, ay, lag, pr, inc] of rows) if (pr / 1000 >= FLOOR && inc >= 0) { const j = idx.get(g); W[lag][j][ay - T0] = pr / 1000; X[lag][j][ay - T0] = inc / pr; }
const XF = X[10], WF = W[10];
const q = (a, p) => { const s = [...a].sort((x, y) => x - y); return s[Math.min(s.length - 1, Math.floor(p * s.length))]; };
function fold(k) {
  const ids = cos.map((_, j) => j).filter((j) => WF[j].slice(0, k).filter((x) => x > 0).length >= MINY && (k >= TT || WF[j][k] > 0));
  return { ids, d: { X: ids.map((j) => XF[j].slice(0, k)), w: ids.map((j) => WF[j].slice(0, k)) } };
}
function deltaSE(a, b, ww) {
  const Wt = sum(ww), dm = sum(a.map((x, i) => (x - b[i]) * ww[i])) / Wt, mb = sum(b.map((x, i) => x * ww[i])) / Wt;
  return [100 * dm / mb, 100 * Math.sqrt(sum(a.map((x, i) => (ww[i] * ((x - b[i]) - dm)) ** 2))) / Wt / mb];
}
// portfolio residual of AY s in column l, companies ids, company mean over valid AYs 0..last (premium weighted); null if no company
function resid(l, ids, s, last) {
  let nu = 0, de = 0;
  for (const j of ids) {
    if (!(W[l][j][s] > 0)) continue;
    let sw = 0, sx = 0, n = 0;
    for (let t = 0; t <= last; t++) if (W[l][j][t] > 0) { sw += W[l][j][t]; sx += W[l][j][t] * X[l][j][t]; n++; }
    if (n < 2) continue;
    nu += W[l][j][s] * (X[l][j][s] - sx / sw); de += W[l][j][s];
  }
  return de > 0 ? nu / de : null;
}
// pooled level ratio lag 10 / lag a over AYs 0..last (companies in ids, cells valid at both lags)
function levelRatio(a, ids, last) {
  let n10 = 0, na = 0;
  for (const j of ids) for (let s = 0; s <= last; s++) if (W[a][j][s] > 0 && W[10][j][s] > 0) { n10 += W[10][j][s] * X[10][j][s]; na += W[a][j][s] * X[a][j][s]; }
  return n10 / na;
}

// ================================================================ 1. descriptive: how well does the lag-a portfolio residual track the lag-10 one?
console.log('--- 1. portfolio-premium-weighted residual by AY, all years 1988-97 (company means over all ten AYs), lag a against lag 10 (companies valid in all ten lag-10 years)');
{
  const ids = cos.map((_, j) => j).filter((j) => WF[j].every((x) => x > 0) && X[1][j].every((_, s) => W[1][j][s] > 0));
  console.log('companies with all ten AYs valid at lags 1 and 10:', ids.length);
  const r10 = Array.from({ length: TT }, (_, s) => resid(10, ids, s, TT - 1));
  console.log('AY       ' + r10.map((_, s) => String(T0 + s).padStart(8)).join(''));
  console.log('lag 10   ' + r10.map((x) => x.toFixed(3).padStart(8)).join(''));
  for (const a of [1, 2, 3, 4, 5]) {
    const ra = Array.from({ length: TT }, (_, s) => (s + a <= TT ? resid(a, ids, s, TT - a) : null));
    const pr = [];
    for (let s = 0; s < TT; s++) if (ra[s] !== null) pr.push([ra[s], r10[s]]);
    const mx = sum(pr.map((p) => p[0])) / pr.length, my = sum(pr.map((p) => p[1])) / pr.length;
    const cxy = sum(pr.map((p) => (p[0] - mx) * (p[1] - my))), cxx = sum(pr.map((p) => (p[0] - mx) ** 2)), cyy = sum(pr.map((p) => (p[1] - my) ** 2));
    console.log(`lag ${String(a).padEnd(3)}  ` + ra.map((x) => (x === null ? '' : x.toFixed(3)).padStart(8)).join('') + `   corr with lag 10 ${(cxy / Math.sqrt(cxx * cyy)).toFixed(2)}, slope ${(sum(pr.map((p) => p[0] * p[1])) / sum(pr.map((p) => p[0] ** 2))).toFixed(2)} (through origin), level ratio 10/${a} ${levelRatio(a, ids, TT - a).toFixed(2)}`);
  }
}

// ================================================================ 2. held out
const N = ['BS+η10 (S128)', 'BS+η10 of AY k-2', 'BS+η10 of AY k-3', 'BS+η1 raw', 'BS+η1 ×f', 'BS+η1 ×b', 'BS+η2 raw', 'BS+η2 ×f', 'BS+η2 ×b', 'BS+η3 raw', 'BS+η3 ×f', 'BS+η3 ×b'];
const R = {}, LAB = ['premium-weighted, all', 'premium-weighted, small half', 'unweighted, all', 'premium-weighted, small third', 'premium-weighted, middle third', 'premium-weighted, large third'];
console.log('\n--- 2. held out: BS from lag-10 AYs 0..k-1 (as S128), η from what is known at the end of AY k-1; predict AY k lag-10 loss ratio; Δ vs BS in % of BS MSE');
console.log('η_a = premium-weighted mean residual of AY k-a at lag a (lag-a column, AYs ≤ k-a); raw = as is, ×f = times pooled lag-10/lag-a level ratio, ×b = times through-origin slope of lag-10 residual on lag-a residual over AYs 1..k-a');
const per = {};
for (const k of [5, 6, 7, 8, 9]) {
  const { ids, d } = fold(k), y = ids.map((j) => XF[j][k]), w = ids.map((j) => WF[j][k]), wt = d.w.map(sum);
  const bs = E.fitBS(d).rates, m = E.cohortMeans(d).m;
  const eta10 = (s) => { let nu = 0, de = 0; d.w.forEach((r, j) => { if (r[s] > 0) { nu += r[s] * (d.X[j][s] - m[j]); de += r[s]; } }); return nu / de; };
  const eta = { 'BS+η10 (S128)': eta10(k - 1), 'BS+η10 of AY k-2': eta10(k - 2), 'BS+η10 of AY k-3': eta10(k - 3) };
  const info = [];
  for (const a of [1, 2, 3]) {
    const ids_ = ids, rho = resid(a, ids_, k - a, k - a), f = levelRatio(a, ids_, k - a);
    // slope: AYs s = 1..k-a, lag-a residual (company means over AYs ≤ k-a) against lag-10 residual (company means over AYs ≤ k-1)
    const xs = [], ys = [];
    for (let s = 1; s <= k - a; s++) { const xa = resid(a, ids_, s, k - a), x10 = resid(10, ids_, s, k - 1); if (xa !== null && x10 !== null) { xs.push(xa); ys.push(x10); } }
    const b = sum(xs.map((x, i) => x * ys[i])) / sum(xs.map((x) => x * x));
    eta[`BS+η${a} raw`] = rho; eta[`BS+η${a} ×f`] = rho * f; eta[`BS+η${a} ×b`] = rho * b;
    info.push(`a=${a}: ρ ${rho.toFixed(3)} f ${f.toFixed(2)} b ${b.toFixed(2)}`);
  }
  const res = { BS: bs }; for (const nm of N) res[nm] = bs.map((x) => x + eta[nm]);
  console.log(`\nk = ${k} (AY ${T0 + k}): J = ${ids.length}; η10 ${eta['BS+η10 (S128)'].toFixed(3)} (AY k-2 ${eta['BS+η10 of AY k-2'].toFixed(3)}); ${info.join(' | ')}`);
  const ind = bs.map((_, i) => i), med = q(wt, 0.5), small = ind.filter((i) => wt[i] < med), ord = ind.slice().sort((x, z) => wt[x] - wt[z]), n3 = Math.floor(ord.length / 3);
  const tert = [ord.slice(0, n3), ord.slice(n3, 2 * n3), ord.slice(2 * n3)];
  const sets = [['premium-weighted, all', ind, w], ['premium-weighted, small half', small, w], ['unweighted, all', ind, w.map(() => 1)], ['premium-weighted, small third', tert[0], w], ['premium-weighted, middle third', tert[1], w], ['premium-weighted, large third', tert[2], w]];
  for (const [lab, set, ww] of sets) {
    const E2 = { BS: set.map((i) => (bs[i] - y[i]) ** 2) }; for (const nm of N) E2[nm] = set.map((i) => (res[nm][i] - y[i]) ** 2);
    const wsub = set.map((i) => ww[i]);
    R[lab] = R[lab] || {}; for (const nm of ['BS', ...N]) { R[lab][nm] = R[lab][nm] || { a: [], w: [] }; R[lab][nm].a.push(...E2[nm]); R[lab][nm].w.push(...wsub); }
    if (lab === 'premium-weighted, all') { per[k] = {}; for (const nm of N) per[k][nm] = deltaSE(E2[nm], E2.BS, wsub)[0]; }
  }
}
console.log('\nstacked over k = 5..9 (SE optimistic: the same company recurs across folds): Δ vs BS in % of BS MSE ± SE');
for (const lab of LAB) {
  console.log(`  ${lab}`);
  for (const nm of N) { const [dl, se] = deltaSE(R[lab][nm].a, R[lab].BS.a, R[lab].BS.w); console.log(`      ${nm.padEnd(20)} ${(dl >= 0 ? '+' : '') + dl.toFixed(1)} ± ${se.toFixed(1)}`); }
}
console.log('\nby AY, premium-weighted all companies, Δ vs BS in %:');
console.log('predictor'.padEnd(22) + [5, 6, 7, 8, 9].map((k) => String(T0 + k).padStart(8)).join(''));
for (const nm of N) console.log(nm.padEnd(22) + [5, 6, 7, 8, 9].map((k) => ((per[k][nm] >= 0 ? '+' : '') + per[k][nm].toFixed(1)).padStart(8)).join(''));

// ================================================================ 3. S130: a leak-free scale
// b_m = through-origin slope of the lag-m portfolio residual on the lag-1 residual over AYs s = 1..k-m (both known at the end of AY k-1:
// lag m of AY s is seen when s ≤ k-m), company means over AYs ≤ k-m in both columns. It is the amplitude of the year effect at lag m relative to lag 1,
// no lag-10 value needed. Used as the scale of η₁ (raw η₁ × b_m), as if the lag-m amplitude were the lag-10 one (a lower bound for it).
// 'latest' = the most mature lag with ≥ 3 points, m = k-3.  'oracle b' = S129's, fitted on lag-10 residuals of AYs up to k-1 (not available).
const N3 = ['η1 raw', 'η1 ×b2', 'η1 ×b3', 'η1 ×b latest (m=k-3)', 'η1 ×oracle b'];
const R3 = {}, per3 = {}, bs3 = {};
console.log('\n--- 3. S130: leak-free scale. b_m = slope of lag-m residual on lag-1 residual over AYs 1..k-m; Δ vs BS in % of BS MSE (BS, η as in section 2)');
for (const k of [5, 6, 7, 8, 9]) {
  const { ids, d } = fold(k), y = ids.map((j) => XF[j][k]), w = ids.map((j) => WF[j][k]), wt = d.w.map(sum);
  const bs = E.fitBS(d).rates;
  const slope = (m) => { // lag-m residual on lag-1 residual
    const xs = [], ys = [];
    for (let s = 1; s <= k - m; s++) { const x1 = resid(1, ids, s, k - m), xm = resid(m, ids, s, k - m); if (x1 !== null && xm !== null) { xs.push(x1); ys.push(xm); } }
    return xs.length >= 2 ? sum(xs.map((x, i) => x * ys[i])) / sum(xs.map((x) => x * x)) : 1;
  };
  const rho = resid(1, ids, k - 1, k - 1), s2 = slope(2), s3 = slope(3), sl = slope(k - 3);
  const xs = [], ys = [];
  for (let s = 1; s <= k - 1; s++) { const xa = resid(1, ids, s, k - 1), x10 = resid(10, ids, s, k - 1); if (xa !== null && x10 !== null) { xs.push(xa); ys.push(x10); } }
  const ob = sum(xs.map((x, i) => x * ys[i])) / sum(xs.map((x) => x * x));
  const eta = { 'η1 raw': rho, 'η1 ×b2': rho * s2, 'η1 ×b3': rho * s3, 'η1 ×b latest (m=k-3)': rho * sl, 'η1 ×oracle b': rho * ob };
  console.log(`k = ${k} (AY ${T0 + k}): ρ₁ ${rho.toFixed(3)}; b₂ ${s2.toFixed(2)} b₃ ${s3.toFixed(2)} b(k-3 = ${k - 3}) ${sl.toFixed(2)} oracle b ${ob.toFixed(2)}`);
  const ind = bs.map((_, i) => i), med = q(wt, 0.5), ord = ind.slice().sort((x, z) => wt[x] - wt[z]), n3 = Math.floor(ord.length / 3);
  const sets = [['premium-weighted, all', ind, w], ['premium-weighted, small half', ind.filter((i) => wt[i] < med), w], ['premium-weighted, large third', ord.slice(2 * n3), w]];
  for (const [lab, set, ww] of sets) {
    const wsub = set.map((i) => ww[i]), eB = set.map((i) => (bs[i] - y[i]) ** 2);
    R3[lab] = R3[lab] || { BS: { a: [], w: [] } }; R3[lab].BS.a.push(...eB); R3[lab].BS.w.push(...wsub);
    for (const nm of N3) { const e = set.map((i) => (bs[i] + eta[nm] - y[i]) ** 2); R3[lab][nm] = R3[lab][nm] || { a: [], w: [] }; R3[lab][nm].a.push(...e); R3[lab][nm].w.push(...wsub);
      if (lab === 'premium-weighted, all') { per3[nm] = per3[nm] || {}; per3[nm][k] = deltaSE(e, eB, wsub)[0]; } }
  }
}
console.log('\nstacked: Δ vs BS in % of BS MSE ± SE');
for (const lab of Object.keys(R3)) console.log(`  ${lab.padEnd(32)} ` + N3.map((nm) => { const [dl, se] = deltaSE(R3[lab][nm].a, R3[lab].BS.a, R3[lab].BS.w); return `${nm} ${dl >= 0 ? '+' : ''}${dl.toFixed(1)}±${se.toFixed(1)}`; }).join('  '));
console.log('by AY, all companies:'); for (const nm of N3) console.log(nm.padEnd(24) + [5, 6, 7, 8, 9].map((k) => ((per3[nm][k] >= 0 ? '+' : '') + per3[nm][k].toFixed(1)).padStart(8)).join(''));
