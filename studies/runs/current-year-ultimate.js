// S140. The current year's ultimate in the Monthly world (PLAN-ultimates U5, Monthly; derivation notes/current-year-ultimate.md).
// The data end k months into the year. Target of cohort j: the year's volume-weighted loss ratio Σᵤ bᵤ X_{j,T+u} (bᵤ = next year's
// volume shares, world.wFuture), i.e. the k earned months' ultimates plus the 12 − k unearned months. Two predictors:
//   BLUP (conditional): every observed cell, fitted tables and φ̂ (Monthly.fit, profile, valid tables), target weights b;
//   unconditional: earned months at their own chain-ladder ratio, unearned months at the plain mean of the same calendar month in the
//     earlier years (no table, no φ).
// Data treatments as in app/monthly-ultimates.js: ideal (fully developed ratios), as exact (CL ratios, volume w), estimated (CL ratios,
// volume w·p̂, pattern covariance Σ̂ subtracted in MINQUE and added to K). Exact references (no simulation): both predictors under the
// true tables on fully developed data and on CL data with the pattern known (volume w·P). Oracle column "est φ": the estimated
// treatment with φ given its true value (A, C, s² still fitted), to separate the cost of φ̂ from the rest of the fit.
// Default Monthly world (J = 4, Y = 2, φ = 0.6, skewed draws). Common random numbers across k and θ (seed 1). Entries: MSE × 10⁴;
// gap = unconditional − BLUP (positive: the BLUP is better), with its paired standard error over draws.
// Run: node studies/runs/current-year-ultimate.js [draws=200]
'use strict';
const M = require('../../app/monthly.js');
const MU = require('../../app/monthly-ultimates.js');

const N = Number(process.argv[2]) || 200, w = M.makeWorld({}), J = w.J;
const f4 = (x) => (1e4 * x).toFixed(1).padStart(6);
console.log(`S140 current-year ultimate, default Monthly world, ${N} draws per row, MSE × 1e4 (cohort average)`);
console.log('theta  k  pEarn | exact full: BLUP uncond | known pattern: BLUP uncond | ideal: BLUP uncond | CL: asExact estimated est-φ uncond | gap asExact (se)   gap estimated (se)  | fallbacks');
for (const theta of [3, 6, 12]) for (const k of [1, 4, 8, 11]) {
  const Tn = 24 + k, pat = MU.monthlyPattern(theta, Tn), r = M.rng(1), ex = MU.currentYearExact(w, k, theta);
  const se = {}, g = { asExact: [], estimated: [], ideal: [] }, fb = {};
  MU.CY_KEYS.forEach((key) => { se[key] = 0; fb[key] = 0; });
  let pE = 0, wE = 0, eo = 0, fbo = 0;
  for (let i = 0; i < N; i++) {
    const d = MU.drawCurrentYear(w, pat, r, k), est = MU.estimatedData(w, d), f = MU.fitCurrentYear(w, d, est), e = {};
    for (const key of MU.CY_KEYS) { e[key] = f[key].pred.reduce((s, p, j) => s + (p - d.target[j]) ** 2, 0) / J; se[key] += e[key]; if (f[key].fallback) fb[key]++; }
    const wp = d.data.w.map((row, j) => row.map((v, t) => v * est.p[j][t])), spec = { start: d.start, b: d.b, wTarget: w.wFuture };
    const fo = MU.predictYear({ J, Y: w.Y, w: wp, X: est.X }, est.Sigma, spec, MU.unconditionalWeights(J, d.T, spec), w.truth.phi);
    eo += fo.pred.reduce((s, p, j) => s + (p - d.target[j]) ** 2, 0) / J; if (fo.fallback) fbo++;
    g.asExact.push(e.uncond - e.asExact); g.estimated.push(e.uncond - e.estimated); g.ideal.push(e.uncondIdeal - e.ideal);
    for (let j = 0; j < J; j++) for (let t = 24; t < Tn; t++) { wE += d.data.w[j][t]; pE += d.data.w[j][t] * est.p[j][t]; }
  }
  const m = (key) => se[key] / N, ms = (a) => { const mu = a.reduce((s, x) => s + x, 0) / a.length, v = a.reduce((s, x) => s + (x - mu) ** 2, 0) / (a.length - 1); return [mu, Math.sqrt(v / a.length)]; };
  const [ga, gas] = ms(g.asExact), [ge, ges] = ms(g.estimated);
  console.log(`${String(theta).padStart(5)} ${String(k).padStart(2)}  ${(pE / wE).toFixed(2)} | ${f4(ex.full.blupMean)} ${f4(ex.full.uncondMean)} | ${f4(ex.knownPattern.blupMean)} ${f4(ex.knownPattern.uncondMean)} | ${f4(m('ideal'))} ${f4(m('uncondIdeal'))} | ${f4(m('asExact'))} ${f4(m('estimated'))} ${f4(eo / N)} ${f4(m('uncond'))} | ${f4(ga)} (${(1e4 * gas).toFixed(1)}) ${f4(ge)} (${(1e4 * ges).toFixed(1)}) | ${fb.ideal}/${fb.asExact}/${fb.estimated}/${fbo}`);
}
