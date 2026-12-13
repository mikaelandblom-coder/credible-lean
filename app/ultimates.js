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
 *
 * Second part (the "Smoothed ultimates" card; S162, Finding 104, `Models/KalmanMean`): when a region's level DRIFTS from year to year (random
 * walk, step variance q), the chain-ladder ultimate of a young year is a noisy reading of that year's level, with noise v/p̂ that is large for the
 * young years. `smoothSeries` is the BLUP of every year's level from the whole series of CL ultimates (unknown mean, true moments K = q·min(i,j) + R,
 * R = the noise σ̂²/(w p̂) plus the shared pattern error); `estimateDrift` gives q̂ and a noise-scale correction ĉ from the lagged differences of the series (moments only). Nothing is
 * hand-set: R comes from the triangle (its fitted column variances and the delta covariance), (q̂, ĉ) from the differences, pooled over regions.
 * The world draws the drift only when asked (`opts.drift`, the SD of a yearly step in loss-ratio units); with 0 the stream is the old one.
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
   * Year t has been developed k = 0..T−1−t (the last year one column). `opts.drift`: see the header (`path[j][t]` is year t's level; = μⱼ without drift).
   */
  function drawTriangles(world, pattern, r, opts) {
    const { J, T, w, truth, params } = world, nz = params.normal, tau = Math.sqrt(truth.tau2), { y } = pattern, drift = (opts && opts.drift) || 0;
    const levels = [], tris = [], full = [], path = [];
    for (let j = 0; j < J; j++) {
      const mu = truth.mu + tau * r.unit(params.levelShape, nz), sd = Math.sqrt(truth.sigmaj2[j]), tri = [], row = [];
      // drift > 0: year t's level is μⱼ + η₀ + … + η_t (steps of SD `drift`, S162's convention: Var = q·(t + 1)); drawn only then, so drift 0 keeps the old stream
      const lv = []; let walk = 0;
      for (let t = 0; t < T; t++) { if (drift > 0) walk += drift * r.unit(params.levelShape, nz); lv.push(mu + walk); }
      path.push(lv);
      for (let t = 0; t < T; t++) {
        const cum = []; let c = 0, tot = 0;
        for (let k = 0; k < T; k++) {
          c += w[j][t] * lv[t] * y[k] + Math.sqrt(w[j][t] * y[k]) * sd * r.unit(params.noiseShape, nz);
          if (k <= T - 1 - t) cum.push(c); else cum.push(null);
          tot = c;
        }
        tri.push(cum); row.push(tot / w[j][t]);
      }
      levels.push(mu); tris.push(tri); full.push(row);
    }
    return { levels, tris, full, path };
  }

  /**
   * The estimated ultimates of a draw as pricing data. Per region: ratios L̂ₜ (year 0 is complete), maturity p̂ₜ, and Pat, the pattern-error
   * covariance of the ratios across years 1..T−1 (delta covariance against the level, ratio units, its own noise diagonal removed), and
   * `noise[j][t]`, the noise variance of year t's ratio (the diagonal removed from `Pat`, ≈ σ̂²/(w p̂)) read from the triangle's own fitted column variances (year 0: all columns / w).
   */
  function estimatedData(world, d) {
    const { J, T, w } = world, X = [], p = [], Pat = [], se = [], noise = [];
    for (let j = 0; j < J; j++) {
      const R = D.ultimateSE(d.tris[j], w[j], 'level'), rows = R.est.rows, y = R.fit.y, s2 = R.fit.s2;
      const x = [d.tris[j][0][T - 1] / w[j][0]], pp = [1], nz = [sum(s2.slice(0, T)) / w[j][0]];
      for (const r of rows) { x.push(r.cl / w[j][r.s]); pp.push(r.p); }
      const C = rows.map((ri, a) => rows.map((rk, b) => R.cov.cl[a][b] / (w[j][ri.s] * w[j][rk.s])));
      rows.forEach((r, a) => { let sk = 0; for (let k = 0; k <= T - 1 - r.s; k++) sk += s2[k]; nz.push(sk / (w[j][r.s] * r.p * r.p)); C[a][a] = Math.max(0, C[a][a] - sk / (w[j][r.s] * r.p * r.p)); });
      X.push(x); p.push(pp); Pat.push(C); noise.push(nz); se.push(Math.sqrt(Math.max(0, sum(C.map((row) => sum(row))))));
    }
    return { X, p, Pat, se, noise, w: w.map((row) => row.slice()) };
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

  // ------------------------------------------------------------------------------------------------ smoothing the series (S162)
  /** Covariance of one region's chain-ladder ratios around their levels, years 0..T−1: the triangle's own noise on the diagonal plus the shared pattern error `Pat` (years 1..T−1). */
  function seriesCov(est, j) {
    const T = est.X[j].length, R = Array.from({ length: T }, () => new Array(T).fill(0));
    for (let t = 0; t < T; t++) R[t][t] = est.noise[j][t];
    est.Pat[j].forEach((row, a) => row.forEach((v, b) => { R[a + 1][b + 1] += v; }));
    return R;
  }

  /**
   * (q̂, ĉ) pooled over regions, by moments on the lagged differences of the series (a variogram): whatever the unknown mean,
   * E(yₜ − yᵤ)² = (t − u)·q + c·(Rₜₜ + Rᵤᵤ − 2Rₜᵤ), q the variance of a yearly step of the level and c a correction of the noise scale R read from the
   * triangle (1 if its first-order delta method is right; the fitted σ̂² is too small for fast patterns and the delta method is rough at low volume, S137).
   * The drift grows with the lag and the noise does not, which is what tells q from c. Weighted least squares (weights 1/mean², three passes), q ≥ 0 and
   * c > 0. No distribution is used. `series` = [{ y, R }] per region. Returns { q, c }.
   */
  function estimateDrift(series) {
    const rows = [];
    for (const { y, R } of series) for (let t = 1; t < y.length; t++) for (let u = 0; u < t; u++) rows.push({ d2: (y[t] - y[u]) ** 2, h: t - u, v: R[t][t] + R[u][u] - 2 * R[t][u] });
    if (!rows.length) return { q: 0, c: 1 };
    let q = 0, c = 1;
    for (let pass = 0; pass < 3; pass++) {
      let a = 0, b = 0, e = 0, f = 0, g = 0;
      for (const r of rows) { const m = Math.max(r.h * q + c * r.v, 1e-12), wt = 1 / (m * m); a += wt * r.h * r.h; b += wt * r.h * r.v; e += wt * r.v * r.v; f += wt * r.h * r.d2; g += wt * r.v * r.d2; }
      const det = a * e - b * b;
      let nq = det > 0 ? (f * e - g * b) / det : 0, nc = det > 0 ? (a * g - b * f) / det : 1;
      if (nq < 0) { nq = 0; nc = g / e; }
      if (!(nc > 0)) { nc = 0.05; nq = Math.max(0, (f - b * nc) / a); }
      q = nq; c = nc;
    }
    return { q, c };
  }

  /**
   * The BLUP of every year's level Lₖ from the series y (unknown common mean, Lᵢ = μ + η₀ + … + ηᵢ so Cov(Lᵢ, Lⱼ) = q·(min(i, j) + 1), noise R independent):
   * weights d* = K⁻¹l + K⁻¹1(1 − 1ᵀK⁻¹l)/(1ᵀK⁻¹1), K = q·(min + 1) + R, l = Cov(y, Lₖ) (Models/KalmanMean, Finding 104); error variance d*ᵀKd* − 2d*ᵀl + q(k + 1)
   * (the pattern error is taken as independent of the level, first order). Returns { est, se } per year; weights too (`W[k]`). q = 0 gives the GLS mean.
   */
  function smoothSeries(y, R, q) {
    const T = y.length, K = R.map((row, i) => row.map((v, j) => v + q * (Math.min(i, j) + 1)));
    const one = E.solve(K, new Array(T).fill(1)), s1 = sum(one), est = [], se = [], W = [];
    for (let k = 0; k < T; k++) {
      const l = Array.from({ length: T }, (_, i) => q * (Math.min(i, k) + 1)), a = E.solve(K, l), g = (1 - sum(a)) / s1, d = a.map((v, i) => v + g * one[i]);
      const Kd = K.map((row) => sum(row.map((v, j) => v * d[j])));
      est.push(sum(d.map((v, i) => v * y[i]))); se.push(Math.sqrt(Math.max(0, sum(d.map((v, i) => v * Kd[i])) - 2 * sum(d.map((v, i) => v * l[i])) + q * (k + 1)))); W.push(d);
    }
    return { est, se, W };
  }

  /** One draw's smoothed series for every region: (q̂, ĉ) pooled, then each region smoothed with them (and, as a reference, with the world's own q and the triangle's R uncorrected). */
  function smoothDraw(world, d, est, qTrue) {
    const series = est.X.map((y, j) => ({ y, R: seriesCov(est, j) })), { q, c } = estimateDrift(series);
    return { q, c, fitted: series.map((s) => smoothSeries(s.y, s.R.map((row) => row.map((v) => v * c)), q)), known: series.map((s) => smoothSeries(s.y, s.R, qTrue)) };
  }

  /** Many draws: rms error of the raw chain-ladder ratio, the smoother with q̂ fitted and the smoother with the true q (reference) against the true level, for the current year and the two before. */
  function smoothCompare(world, opts) {
    const o = Object.assign({ n: 100, seed: 1, theta: 18, drift: 0.05 }, opts || {}), r = E.rng(o.seed), pat = annualPattern(o.theta, world.T), { J, T } = world;
    const lags = [0, 1, 2], keys = ['raw', 'fitted', 'known'], acc = {}; for (const k of keys) acc[k] = lags.map(() => 0);
    let qSum = 0, cSum = 0, pSum = lags.map(() => 0), cnt = 0;
    for (let i = 0; i < o.n; i++) {
      const d = drawTriangles(world, pat, r, { drift: o.drift }), est = estimatedData(world, d), S = smoothDraw(world, d, est, o.drift * o.drift);
      qSum += S.q; cSum += S.c;
      for (let j = 0; j < J; j++) lags.forEach((g, a) => {
        const t = T - 1 - g, L = d.path[j][t];
        acc.raw[a] += (est.X[j][t] - L) ** 2; acc.fitted[a] += (S.fitted[j].est[t] - L) ** 2; acc.known[a] += (S.known[j].est[t] - L) ** 2; pSum[a] += est.p[j][t];
      });
      cnt += J;
    }
    const out = { n: o.n, theta: o.theta, drift: o.drift, qHat: qSum / o.n, cHat: cSum / o.n, q: o.drift * o.drift, lags, p: pSum.map((x) => x / cnt) };
    for (const k of keys) out[k] = acc[k].map((x) => Math.sqrt(x / cnt));
    return out;
  }

  /** One draw for display: region j's years with maturity, raw ratio, smoothed level ± SE, true level. */
  function smoothOne(world, opts) {
    const o = Object.assign({ seed: 1, theta: 18, drift: 0.05, region: 0 }, opts || {}), pat = annualPattern(o.theta, world.T), d = drawTriangles(world, pat, E.rng(o.seed), { drift: o.drift });
    const est = estimatedData(world, d), S = smoothDraw(world, d, est, o.drift * o.drift), j = Math.min(o.region, world.J - 1), f = S.fitted[j];
    return { q: S.q, c: S.c, rows: est.X[j].map((x, t) => ({ year: t + 1, p: est.p[j][t], raw: x, smooth: f.est[t], se: f.se[t], truth: d.path[j][t] })) };
  }

  return { annualPattern, drawTriangles, estimatedData, meanExtra, fitTreatments, compare, one, seriesCov, estimateDrift, smoothSeries, smoothDraw, smoothCompare, smoothOne };
});
