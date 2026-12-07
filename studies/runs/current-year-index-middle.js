// S141. The current year's ultimate, two more predictors against S140's (derivation notes/current-year-ultimate.md §6):
//   index  — the BLUP on the estimated data (volume w·p̂, Σ̂) with φ̂ from the external index (Monthly.fit phiMethod 'index'; the index
//            has 5 years before the data and ends with the last full data year, noise variance γ);
//   middle — unearned months at the earlier years' season mean, earned months by a BLUP that sees only the earned calendar months under a
//            working covariance without autocorrelation (needs Â + Ĉ, ŝ², p̂, Σ̂; no φ in its weights; the tables still come from the fit).
// Same grid as S140 (k = 1, 4, 8, 11; pattern θ = 3, 6, 12 months), at Y = 2 and Y = 3; the world has the index (indexYears = 5), so its draws
// are not S140's (the index uses random numbers before the triangles). Columns "profile" and "uncond" are S140's estimated and unconditional
// predictors on these same draws; "φ given" is the estimated BLUP with the true φ (oracle), "mid φ" the middle predictor with tables fitted at
// the true φ (does the middle one depend on φ̂ through the tables?). Entries: MSE × 10⁴ (cohort average); gap = unconditional − predictor
// (positive: better than unconditional), paired s.e. over draws.
// Run: node studies/runs/current-year-index-middle.js [Y=2] [draws=200]
'use strict';
const M = require('../../app/monthly.js');
const MU = require('../../app/monthly-ultimates.js');

const Y = Number(process.argv[2]) || 2, N = Number(process.argv[3]) || 200, w = M.makeWorld({ Y, indexYears: 5 }), J = w.J, T0 = 12 * Y;
const f4 = (x) => (1e4 * x).toFixed(1).padStart(6);
const ms = (a) => { const mu = a.reduce((s, x) => s + x, 0) / a.length, v = a.reduce((s, x) => s + (x - mu) ** 2, 0) / (a.length - 1); return [mu, Math.sqrt(v / a.length)]; };
const med = (a) => a.slice().sort((x, y) => x - y)[Math.floor(a.length / 2)];
console.log(`S141 current-year ultimate, Monthly world Y = ${Y} (index 5 years), ${N} draws per row, MSE × 1e4 (cohort average)`);
console.log('theta  k  pEarn | exact full: BLUP mid uncond | known pattern: BLUP mid uncond | CL: profile index φgiven | mid midφ uncond | gap profile (se)   gap index (se)   gap φgiven (se)  gap mid (se)   gap midφ (se) | φ̂ profile/index median | fallbacks idx/mid');
for (const theta of [3, 6, 12]) for (const k of [1, 4, 8, 11]) {
  const Tn = T0 + k, pat = MU.monthlyPattern(theta, Tn), r = M.rng(1), ex = MU.currentYearExact(w, k, theta);
  const se = {}, g = { profile: [], index: [], given: [], mid: [], midPhi: [] }, ph = { profile: [], index: [] };
  ['profile', 'index', 'given', 'mid', 'midPhi', 'uncond'].forEach((key) => { se[key] = 0; });
  let pE = 0, wE = 0, fbI = 0, fbM = 0;
  for (let i = 0; i < N; i++) {
    const d = MU.drawCurrentYear(w, pat, r, k), est = MU.estimatedData(w, d), f = MU.fitCurrentYear(w, d, est), e = {};
    const wp = d.data.w.map((row, j) => row.map((v, t) => v * est.p[j][t])), spec = { start: d.start, b: d.b, wTarget: w.wFuture }, dU = MU.unconditionalWeights(J, d.T, spec);
    const err = (pred) => pred.reduce((s, p, j) => s + (p - d.target[j]) ** 2, 0) / J;
    e.profile = err(f.estimated.pred); e.index = err(f.estimatedIndex.pred); e.mid = err(f.middle.pred); e.uncond = err(f.uncond.pred);
    e.given = err(MU.predictYear({ J, Y, w: wp, X: est.X }, est.Sigma, spec, dU, w.truth.phi).pred);
    e.midPhi = err(MU.predictMiddle({ J, Y, w: wp, X: est.X }, est.Sigma, spec, dU, w.truth.phi).pred);
    for (const key of Object.keys(se)) se[key] += e[key];
    for (const key of Object.keys(g)) g[key].push(e.uncond - e[key]);
    ph.profile.push(f.estimated.phi); ph.index.push(f.estimatedIndex.phi);
    if (f.estimatedIndex.fallback) fbI++; if (f.middle.fallback) fbM++;
    for (let j = 0; j < J; j++) for (let t = T0; t < Tn; t++) { wE += d.data.w[j][t]; pE += d.data.w[j][t] * est.p[j][t]; }
  }
  const gs = (key) => { const [a, b] = ms(g[key]); return `${f4(a)} (${(1e4 * b).toFixed(1)})`; };
  console.log(`${String(theta).padStart(5)} ${String(k).padStart(2)}  ${(pE / wE).toFixed(2)} | ${f4(ex.full.blupMean)} ${f4(ex.full.middleMean)} ${f4(ex.full.uncondMean)} | ${f4(ex.knownPattern.blupMean)} ${f4(ex.knownPattern.middleMean)} ${f4(ex.knownPattern.uncondMean)} | ${f4(se.profile / N)} ${f4(se.index / N)} ${f4(se.given / N)} | ${f4(se.mid / N)} ${f4(se.midPhi / N)} ${f4(se.uncond / N)} | ${gs('profile')} ${gs('index')} ${gs('given')} ${gs('mid')} ${gs('midPhi')} | ${med(ph.profile).toFixed(2)}/${med(ph.index).toFixed(2)} | ${fbI}/${fbM}`);
}
