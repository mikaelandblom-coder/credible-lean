/*
 * Estimated ultimates as pricing data in the Regions world (PLAN-ultimates U5, app step; Finding 89, studies S137–S139,
 * derivation in notes/ultimates-pricing.md §3 and §5).
 *
 * Without the switch the pricing step sees each region's yearly loss ratio X_jt as exact. With it, each region has a development
 * triangle (annual, the Development tab's additive model), the young years' loss ratios are CHAIN-LADDER ultimates from it, and the
 * step is told what they are:
 *   asExact   — the Bühlmann–Straub fit (Engine.fitBS) on the chain-ladder ratios with the years' own volumes w;
 *   estimated — the same ratios with volume w·p̂ (p̂ the fitted maturity of the year: noise σ²/(w p̂), Finding 89 item 1), plus the
 *               pattern-error covariance between years (the shared p̂), from Development.ultimateSE(…, 'level'): the delta covariance of
 *               the error against the LEVEL, less its own diagonal noise (already in w·p̂). τ̂² is corrected for it (eq. (39)'s
 *               expectation with the extra variance Pⱼ of region j's mean);
 *   ideal     — what the fit would do if every year were fully developed (the same random numbers), for scale.
 * Everything is fitted from the data: pattern, σ², τ², Pⱼ. The world's own parameters are used only to draw.
 * Regions are independent here (each fits its own pattern, so the pattern errors are independent across regions), the world's ρ is not
 * used and group levels are not drawn. Moments only: the noise shape is the world's own (Engine.rng().unit).
 * One file, run by the page and by Node (app/ultimates.test.js).
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) module.exports = factory(require('./engine.js'), require('./development.js'));
  else root.Ultimates = factory(root.Engine, root.Development);
})(typeof self !== 'undefined' ? self : this, function (E, D) {
  'use strict';
  const sum = (a) => a.reduce((s, x) => s + x, 0);

  /** Annual pattern: share developed after k + 1 years, 1 − exp(−12(k+1)/θ) (θ in months, as in the Development tab), scaled to end at 1. Returns { P, y } (cumulative, increments). */
  function annualPattern(theta, T) {
    const F = Array.from({ length: T }, (_, k) => 1 - Math.exp(-12 * (k + 1) / theta)), P = F.map((v) => v / F[T - 1]);
    return { P, y: P.map((v, k) => v - (k ? P[k - 1] : 0)) };
  }

  /**
   * One data set: levels μⱼ, each region's triangle (cumulative, null beyond the diagonal) and the fully developed loss ratios.
   * Cell (t, k) of region j: increment mean w μⱼ yₖ, variance w σⱼ² yₖ, so the year's full loss ratio has mean μⱼ and variance σⱼ²/w (the Regions world).
   * Year t has been developed k = 0..T−1−t (the last year one column).
   */
  function drawTriangles(world, pattern, r) {
    const { J, T, w, truth, params } = world, nz = params.normal, tau = Math.sqrt(truth.tau2), { y } = pattern;
    const levels = [], tris = [], full = [];
    for (let j = 0; j < J; j++) {
      const mu = truth.mu + tau * r.unit(params.levelShape, nz), sd = Math.sqrt(truth.sigmaj2[j]), tri = [], row = [];
      for (let t = 0; t < T; t++) {
        const cum = []; let c = 0, tot = 0;
        for (let k = 0; k < T; k++) {
          c += w[j][t] * mu * y[k] + Math.sqrt(w[j][t] * y[k]) * sd * r.unit(params.noiseShape, nz);
          if (k <= T - 1 - t) cum.push(c); else cum.push(null);
          tot = c;
        }
        tri.push(cum); row.push(tot / w[j][t]);
      }
      levels.push(mu); tris.push(tri); full.push(row);
    }
    return { levels, tris, full };
  }

  /**
   * The estimated ultimates of a draw as pricing data. Per region: ratios L̂ₜ (year 0 is complete), maturity p̂ₜ, and Pat, the pattern-error
   * covariance of the ratios across years 1..T−1 (delta covariance against the level, ratio units, its own noise diagonal removed).
   */
  function estimatedData(world, d) {
    const { J, T, w } = world, X = [], p = [], Pat = [], se = [];
    for (let j = 0; j < J; j++) {
      const R = D.ultimateSE(d.tris[j], w[j], 'level'), rows = R.est.rows, y = R.fit.y, s2 = R.fit.s2;
      const x = [d.tris[j][0][T - 1] / w[j][0]], pp = [1];
      for (const r of rows) { x.push(r.cl / w[j][r.s]); pp.push(r.p); }
      const C = rows.map((ri, a) => rows.map((rk, b) => R.cov.cl[a][b] / (w[j][ri.s] * w[j][rk.s])));
      rows.forEach((r, a) => { let sk = 0; for (let k = 0; k <= T - 1 - r.s; k++) sk += s2[k]; C[a][a] = Math.max(0, C[a][a] - sk / (w[j][r.s] * r.p * r.p)); });
      X.push(x); p.push(pp); Pat.push(C); se.push(Math.sqrt(Math.max(0, sum(C.map((row) => sum(row))))));
    }
    return { X, p, Pat, se, w: w.map((row) => row.slice()) };
  }

  /** Variance added to region j's mean by the pattern error: aᵀ P a, aₜ = w'ₜ / w'* over years 1..T−1. */
  function meanExtra(wp, Pat) {
    const tot = sum(wp), a = wp.slice(1).map((x) => x / tot);
    return sum(a.map((ai, i) => ai * sum(Pat.map((_, k) => Pat[i][k] * a[k]))));
  }

  /** The three treatments on one draw: { asExact, estimated, ideal } = { rates, z, tau2 } each. */
  function fitTreatments(world, d, est) {
    const { J, T, w } = world, wp = w.map((row, j) => row.map((v, t) => v * est.p[j][t]));
    const asExact = E.fitBS({ w, X: est.X }), ideal = E.fitBS({ w, X: d.full });
    const base = E.fitBS({ w: wp, X: est.X }), wt = wp.map(sum), wall = sum(wt);
    const P = wp.map((row, j) => meanExtra(row, est.Pat[j]));
    const corr = sum(wt.map((x, j) => x * (1 - x / wall) * P[j])) / (wall - sum(wt.map((x) => x * x)) / wall);
    const tau2 = Math.max(0, base.tau2 - corr);
    let rates, z;
    if (tau2 > 0) {
      const K = wt.map((x, i) => wt.map((_, j) => (i === j ? base.sigma2 / x + P[j] + tau2 : 0)));
      const bw = E.bestBlendWeights(K, tau2); z = bw.z; rates = E.blend(base.means, z, bw.b).rates;
    } else { z = base.z.map(() => 0); rates = base.means.map(() => sum(base.means.map((m, j) => wt[j] * m)) / wall); }
    return { asExact: { rates: asExact.rates, z: asExact.z, tau2: asExact.tau2 }, estimated: { rates, z, tau2 }, ideal: { rates: ideal.rates, z: ideal.z, tau2: ideal.tau2 } };
  }

  /**
   * Many draws: error of the rates against the true levels, per treatment (root mean square over regions and draws; volume-weighted mean
   * too), and what share of each region's volume is "young" (maturity below 0.95).
   */
  function compare(world, opts) {
    const o = Object.assign({ n: 200, seed: 1, theta: 18 }, opts || {}), r = E.rng(o.seed), pat = annualPattern(o.theta, world.T), { J, w } = world;
    const acc = { asExact: 0, estimated: 0, ideal: 0 }, accW = { asExact: 0, estimated: 0, ideal: 0 }, zs = { asExact: 0, estimated: 0, ideal: 0 };
    let young = 0, pBar = 0, vol = 0;
    const wsum = sum(w.map(sum));
    for (let i = 0; i < o.n; i++) {
      const d = drawTriangles(world, pat, r), est = estimatedData(world, d), f = fitTreatments(world, d, est);
      for (const k of Object.keys(acc)) {
        for (let j = 0; j < J; j++) { const e = (f[k].rates[j] - d.levels[j]) ** 2; acc[k] += e / (J * o.n); accW[k] += e * sum(w[j]) / (wsum * o.n); zs[k] += f[k].z[j] / (J * o.n); }
      }
      for (let j = 0; j < J; j++) for (let t = 0; t < world.T; t++) { vol += w[j][t]; pBar += w[j][t] * est.p[j][t]; if (est.p[j][t] < 0.95) young += w[j][t]; }
    }
    const out = { n: o.n, theta: o.theta, young: young / vol, maturity: pBar / vol, pattern: pat.P };
    for (const k of Object.keys(acc)) out[k] = { rms: Math.sqrt(acc[k]), rmsW: Math.sqrt(accW[k]), z: zs[k] };
    out.costExact = out.asExact.rms / out.ideal.rms - 1; out.costEstimated = out.estimated.rms / out.ideal.rms - 1;
    return out;
  }

  /** One draw for display: the true levels, each treatment's rates and credibilities, region volume shares. */
  function one(world, opts) {
    const o = Object.assign({ seed: 1, theta: 18 }, opts || {}), pat = annualPattern(o.theta, world.T), d = drawTriangles(world, pat, E.rng(o.seed));
    const est = estimatedData(world, d), f = fitTreatments(world, d, est);
    return { levels: d.levels, f, p: est.p, se: est.se, X: est.X, full: d.full };
  }

  return { annualPattern, drawTriangles, estimatedData, meanExtra, fitTreatments, compare, one };
});
