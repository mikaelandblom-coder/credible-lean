/*
 * Estimated ultimates as pricing data in the Monthly world (PLAN-ultimates U5, app step, Monthly part; the Regions part is app/ultimates.js,
 * Finding 89, derivation in notes/ultimates-pricing.md §3 and §5).
 *
 * The monthly cohorts' loss ratios X_jt of the latest months are not final. Each cohort j has a development triangle by accident month
 * (24 accident months × 24 development months for Y = 2), the young months' ratios are CHAIN-LADDER ultimates from it, and the fit is told
 * what they are, as in Regions but with the Monthly fit (φ by profiling, valid tables, the BLUP of the next 12 months):
 *   asExact   — Monthly.fit and the BLUP on the chain-ladder ratios with the months' own volumes w;
 *   estimated — the same ratios with volume w·p̂ (p̂ the fitted maturity of the month: the ratio's noise is s²/(w p̂)) and the known extra
 *               covariance Σ between months of one cohort (the shared pattern error, `Ultimates.estimatedData`), which MINQUE subtracts
 *               (θ̂ = H⁻¹(q − h), `Monthly.minque` with `extra`) and the BLUP adds to K (`Monthly.targetMoments`);
 *   ideal     — what the fit would do if every month were fully developed (the same random numbers), for scale.
 * Everything is fitted from the data: pattern, tables, φ. The world's own numbers are used only to draw (and for the floor, a reference).
 * Score: squared error of each cohort's predicted next-12-month mean against the realised one (the realised mean includes the target months'
 * own noise, the same for every treatment: only differences count; the floor is the exact MSE of the BLUP with the true tables).
 * One file, run by the page and by Node (app/monthly-ultimates.test.js). Moments only; the noise shape is the world's own (skewed).
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) module.exports = factory(require('./monthly.js'), require('./ultimates.js'));
  else root.MonthlyUltimates = factory(root.Monthly, root.Ultimates);
})(typeof self !== 'undefined' ? self : this, function (M, U) {
  'use strict';
  const sum = (a) => a.reduce((s, x) => s + x, 0);
  const KEYS = ['ideal', 'asExact', 'estimated'];

  /** Monthly pattern: share developed after k + 1 months, 1 − exp(−(k + 1)/θ) (θ in months), scaled to end at 1. Returns { P, y }. */
  const monthlyPattern = (theta, T) => U.annualPattern(12 * theta, T);

  /**
   * One data set and its triangles. The world's cells come from `Monthly.drawCells` (so X, the season, the factor, shocks and the future
   * months are exactly the world's); cohort j's accident month t then gets a triangle of cumulative amounts (null beyond the diagonal),
   * increment k with mean w·ℓ·yₖ, ℓ the cell's level (X minus its process noise), and development noise that sums to the cell's process noise
   * w·ε (ε the s²/w part of X): increments uₖ + yₖ(w ε − Σu) with Var uₖ = w s² yₖ (a bridge), so each increment has variance w s² yₖ,
   * different development months are uncorrelated and the fully developed ratio is X exactly (the additive model of the Development tab).
   * Returns { data, future, target, tris, full, level, T } (full: the fully developed ratios, = data.X; target: the realised next-12-month mean of each cohort; level: X minus its process noise).
   */
  function drawMonthlyTriangles(world, pattern, r) {
    const { J, Y, truth } = world, T = 12 * Y, { y } = pattern, k = world.skew;
    const { data, future, proc } = M.drawCells(world, r, 12), tris = [], full = [], level = data.X.map((row, j) => row.map((x, t) => x - proc[j][t]));
    for (let j = 0; j < J; j++) {
      const tri = [], tot = [];
      for (let t = 0; t < T; t++) {
        const W = data.w[j][t], lev = data.X[j][t] - proc[j][t], u = y.map((yk) => Math.sqrt(W * truth.s2[j] * yk) * r.skewed(k));
        const adj = W * proc[j][t] - sum(u), cum = [];
        let c = 0;
        for (let q = 0; q < T; q++) { c += W * lev * y[q] + u[q] + y[q] * adj; cum.push(q <= T - 1 - t ? c : null); }
        tri.push(cum); tot.push(c / W);
      }
      tris.push(tri); full.push(tot);
    }
    return { data, future, target: future.map((row) => sum(row) / 12), tris, full, level, T };
  }

  /** `Ultimates.estimatedData` on the monthly triangles, and each cohort's pattern covariance as a T × T block (month 0 is complete: zero row and column). */
  function estimatedData(world, d) {
    const T = d.T, est = U.estimatedData({ J: world.J, T, w: d.data.w }, d);
    est.Sigma = est.Pat.map((C) => {
      const S = Array.from({ length: T }, () => new Array(T).fill(0));
      C.forEach((row, a) => row.forEach((v, b) => { S[a + 1][b + 1] = v; }));
      return S;
    });
    return est;
  }

  /**
   * The next-12-month prediction of every cohort from `sub = { J, Y, w, X }` with the Monthly fit (φ by profiling by default, valid tables) and
   * the BLUP; `extra` (J blocks of T × T) is the known covariance of the observations. Falls back to the last-12-month mean, flagged, when
   * the fit is singular, a ŝⱼ² is clipped to zero with a singular table, or K̂ is not positive definite (as `Monthly.rollPredict`).
   */
  function predict(sub, extra, phiMethod) {
    const last = () => ({ pred: M.lastYear(sub), fallback: true });
    const f = M.fit(sub, { phiMethod: phiMethod || 'profile', psd: true, extra: extra || undefined });
    if (f.singular || !Number.isFinite(f.phi)) return last();
    const tab = { phi: f.phi, A: f.A, C: f.C, s2: f.s2, extra: extra || undefined };
    if (M.degenerateTable(tab)) return last();
    const P = M.predictor(sub.J, sub.Y, sub.w, tab);
    return P ? { pred: P.predict(sub.X), fallback: false, phi: f.phi } : last();
  }

  /** The three treatments on one draw: { ideal, asExact, estimated } = { pred, fallback, phi } each. */
  function fitTreatments(world, d, est, phiMethod) {
    const { J, Y } = world, w = d.data.w, wp = w.map((row, j) => row.map((v, t) => v * est.p[j][t]));
    return {
      ideal: predict({ J, Y, w, X: d.data.X }, null, phiMethod),
      asExact: predict({ J, Y, w, X: est.X }, null, phiMethod),
      estimated: predict({ J, Y, w: wp, X: est.X }, est.Sigma, phiMethod),
    };
  }

  /** Raw sums over `n` draws (chunks of one run merge with `merge`): squared errors of the three predictions, fallbacks, maturity of the latest 12 months. */
  function collect(world, opts) {
    const o = Object.assign({ n: 10, seed: 1, theta: 6, phiMethod: 'profile' }, opts || {}), { J, Y } = world, T = 12 * Y;
    const r = M.rng(o.seed), pat = monthlyPattern(o.theta, T), Wt = world.wFuture.map(sum), WS = sum(Wt);
    const out = { n: 0, theta: o.theta, se: {}, seW: {}, fallback: {}, volYoung: 0, vol: 0, volLast: 0, pLast: 0 };
    KEYS.forEach((k) => { out.se[k] = 0; out.seW[k] = 0; out.fallback[k] = 0; });
    for (let i = 0; i < o.n; i++) {
      const d = drawMonthlyTriangles(world, pat, r), est = estimatedData(world, d), f = fitTreatments(world, d, est, o.phiMethod);
      for (const k of KEYS) {
        f[k].pred.forEach((p, j) => { const e = (p - d.target[j]) ** 2; out.se[k] += e; out.seW[k] += e * Wt[j] / WS; });
        if (f[k].fallback) out.fallback[k]++;
      }
      for (let j = 0; j < J; j++) for (let t = 0; t < T; t++) {
        const v = d.data.w[j][t]; out.vol += v; if (est.p[j][t] < 0.95) out.volYoung += v;
        if (t >= T - 12) { out.volLast += v; out.pLast += v * est.p[j][t]; }
      }
      out.n++;
    }
    return out;
  }

  const merge = (parts) => parts.reduce((a, b) => {
    const out = { n: a.n + b.n, theta: a.theta, se: {}, seW: {}, fallback: {}, volYoung: a.volYoung + b.volYoung, vol: a.vol + b.vol, volLast: a.volLast + b.volLast, pLast: a.pLast + b.pLast };
    KEYS.forEach((k) => { out.se[k] = a.se[k] + b.se[k]; out.seW[k] = a.seW[k] + b.seW[k]; out.fallback[k] = a.fallback[k] + b.fallback[k]; });
    return out;
  });

  /** Mean squared error per treatment (cohort-average, and weighted by next year's volume), the floor, and what share of the volume is young. */
  function summarize(world, acc) {
    const J = world.J, floorP = M.predictor(J, world.Y, world.w, { phi: world.truth.phi, A: world.truth.A, C: world.truth.C, s2: world.truth.s2 }, world.wFuture);
    const Wt = world.wFuture.map(sum), WS = sum(Wt), floor = sum(floorP.mse) / J, floorW = sum(floorP.mse.map((x, j) => x * Wt[j])) / WS;
    const out = { n: acc.n, theta: acc.theta, floor, floorW, young: acc.volYoung / acc.vol, maturityLast12: acc.pLast / acc.volLast, fallback: acc.fallback };
    for (const k of KEYS) out[k] = { mse: acc.se[k] / (J * acc.n), mseW: acc.seW[k] / acc.n };
    for (const k of ['asExact', 'estimated']) { out[k].excess = out[k].mse / out.ideal.mse - 1; out[k].excessW = out[k].mseW / out.ideal.mseW - 1; }
    return out;
  }

  /** Many draws: `summarize(world, collect(world, opts))`. */
  function compare(world, opts) { return summarize(world, collect(world, opts)); }

  return { monthlyPattern, drawMonthlyTriangles, estimatedData, predict, fitTreatments, collect, merge, summarize, compare, KEYS };
});
