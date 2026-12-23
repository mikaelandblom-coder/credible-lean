// S215: Bühlmann–Straub against correlated-cohort fits on Florida flood insurance (NFIP), county × year 2010–2025,
// held out by year. Data: studies/data/nfip/florida-county-year.csv (studies/runs/nfip-prep.py, literature §10cx).
//
// PROTOCOL, written and committed before any fit was run (2026-12-23).
//   Cohorts: the 67 counties. Volume w_ct: policy-years. Ratio: paid loss per policy-year.
//   Inflation: primary scores are relative within a year, so no statewide price index can change them. For the dollar
//     arm, losses are divided by I_t = the state's mean insured coverage per policy-year in year t over its 2010–2025
//     mean (from the data itself; it rose 18 %, less than consumer prices, so it is a partial index), and the
//     prediction for held-out year h is multiplied by I_h (exposure information, known without the losses).
//   Large storm years: no cap, no year and no county dropped, no hand-set threshold.
//     PRIMARY ("relative"): in the fit years each county's ratio is divided by that year's statewide ratio (times the
//     mean of those over the fit years); in the held-out year h the predicted rates are scaled to the year's actual
//     state total, the error is measured in units of the state's ratio in h, and every held-out year counts once.
//     SECONDARY ("dollar"): no year index, coverage-index dollars, predictions not rescaled, squared dollar errors
//     summed over years (the storm years decide this by construction).
//   Held out: leave one year out (primary; fit on the other 15), and fit on the 10 or 5 years before.
//   Scores: policy-year-weighted squared error (primary) and Poisson deviance, pool = 100, SE of the difference to
//     BS with held-out years as replicates.
//   Fits, none with a hand-set parameter: pool; BS; cBS (own variances, ρ = 0); corr (the app's fitVC, one common ρ);
//     corr pooled (fitVC with one noise variance); dist and dist BLUP (ρ = r∞ + r₀·exp(−d/R), S107).
//   The comparison that answers the question: corr and dist against BS, relative, leave one year out.
// Run: node studies/runs/nfip-county.js [WIN=0]
'use strict';
const fs = require('fs'), path = require('path');
const E = require('../../app/engine.js');
const sum = (a) => a.reduce((s, x) => s + x, 0);
// distFit and rhoZero are S107's (runs/rma-corn-dist.js, which cannot be required without the RMA data).
const RGRID = Array.from({ length: 31 }, (_, i) => 10 * Math.pow(200, i / 30));
function distFit(data, dist) {
  const vc = E.fitVC(data), { m, wt } = E.cohortMeans(data), J = m.length, n = data.w[0].length;
  const sg = vc.sigma2.map(Math.sqrt);
  // pair estimates ρ̂ᵢⱼ = Qᵢⱼ / (σ̃ᵢσ̃ⱼ((T − 2) + Sᵢⱼ²/(wᵢ*wⱼ*)))
  const S = [], P = [];
  for (let i = 0; i < J; i++) { S.push([]); for (let k = 0; k < J; k++) { let s = 0; for (let t = 0; t < n; t++) s += Math.sqrt(data.w[i][t] * data.w[k][t]); S[i].push(s); } }
  for (let i = 0; i < J; i++) for (let k = i + 1; k < J; k++) {
    let q = 0; for (let t = 0; t < n; t++) q += Math.sqrt(data.w[i][t] * data.w[k][t]) * (data.X[i][t] - m[i]) * (data.X[k][t] - m[k]);
    P.push([dist[i][k], q / (sg[i] * sg[k] * ((n - 2) + S[i][k] ** 2 / (wt[i] * wt[k])))]);
  }
  // least squares in (r∞, r₀) for each R, under r∞, r₀ ≥ 0, r∞ + r₀ ≤ 1 (checked on the vertices and edges)
  let best = null;
  for (const R of RGRID) {
    const e = P.map(([d]) => Math.exp(-d / R)), y = P.map((p) => p[1]);
    const N = P.length, se = sum(e), see = sum(e.map((x) => x * x)), sy = sum(y), sey = sum(e.map((x, i) => x * y[i])), syy = sum(y.map((x) => x * x));
    const loss = (a, b) => syy - 2 * a * sy - 2 * b * sey + a * a * N + 2 * a * b * se + b * b * see;
    const cl = (x) => Math.min(1, Math.max(0, x));
    const det = N * see - se * se;
    const cands = [[0, 0], [cl(sy / N), 0], [0, cl(sey / see)]];
    if (det > 0) cands.push([(see * sy - se * sey) / det, (N * sey - se * sy) / det]);
    // edge r∞ + r₀ = 1: a = 1 − b
    const f0 = loss(1, 0), f5 = loss(0.5, 0.5), f1 = loss(0, 1), A2 = 2 * (f0 - 2 * f5 + f1), B1 = -3 * f0 + 4 * f5 - f1;
    const bb = A2 > 0 ? cl(-B1 / (2 * A2)) : 0; cands.push([1 - bb, bb]);
    for (const [a, b] of cands) {
      if (a < 0 || b < 0 || a + b > 1 + 1e-12) continue;
      const L = loss(a, b); if (!best || L < best.L) best = { L, a, b, R };
    }
  }
  const rho = (i, k) => (i === k ? 1 : best.a + best.b * Math.exp(-dist[i][k] / best.R));
  const Sig = m.map((_, i) => m.map((_, k) => sg[i] * sg[k] * rho(i, k) * S[i][k] / (wt[i] * wt[k])));
  const t2 = Math.max(E.thesisTau(m, wt, Sig).tau2, 0);
  const K = Sig.map((r, i) => r.map((x, k) => (i === k ? x + t2 : x)));
  const { b, z } = E.bestBlendWeights(K, t2);
  const blend = E.blend(m, z, b).rates;
  const blup = m.map((_, j) => { const d = E.blupWeight(K, t2, j); return sum(d.map((x, i) => x * m[i])); });
  return { blend, blup, par: best, t2, K, wt, sigma2: vc.sigma2 };
}
function rhoZero(data) {   // corrBS with ρ = 0 (as S86, S106)
  const vc = E.fitVC(data), { m, wt } = E.cohortMeans(data);
  const Sig = wt.map((x, i) => wt.map((_, j) => (i === j ? vc.sigma2[i] / x : 0)));
  const t2 = Math.max(E.thesisTau(m, wt, Sig).tau2, 0);
  const K = Sig.map((r, i) => r.map((x, j) => (i === j ? x + t2 : x)));
  const { b, z } = E.bestBlendWeights(K, t2);
  return E.blend(m, z, b).rates;
}
