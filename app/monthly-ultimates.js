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

  /**
   * Finding 113 (exact, true tables, pattern known, volume w·p on the earned months): the current-year BLUP as "reported + (1 − P)·level",
   * and plain Bornhuetter–Ferguson beside it. Per cohort j, with bᵤ the year's volume shares and pᵤ the maturity of earned month u (0 for the
   * unearned): reported weights bᵤpᵤ on the earned months' ratios (volume w·p: pᵤ·X̂ᵤ = reported/w); `level` = the BLUP weights of
   * Σ bᵤ(1 − pᵤ)·levelᵤ from all cells (the target without its unseen noise: wTarget = ∞), so `blup` = rep + level exactly
   * (`Core.blup_known_add`). Plain BF: the same reported part plus a prior from the earlier years' cells only (`prior`). Returns per cohort
   * { P (developed share Σ bᵤpᵤ), blup (MSE), bf (MSE), excess = bf − blup ≥ 0, rep, level, prior (weights over the J·(12Y+k) cells) }, and the cohort means.
   */
  function currentYearBF(world, k, theta) {
    const { J, Y, truth } = world, T0 = 12 * Y, Tn = T0 + k, pat = monthlyPattern(theta, Tn), b = yearWeights(world.wFuture);
    const tab = { phi: truth.phi, A: truth.A, C: truth.C, s2: truth.s2 }, pOf = (u) => (u < k ? pat.P[Tn - 1 - (T0 + u)] : 0);
    const wObs = world.w.map((row, j) => row.concat(world.wFuture[j].slice(0, k)).map((x, t) => (t >= T0 ? x * pat.P[Tn - 1 - t] : x)));
    const bl = b.map((row) => row.map((x, u) => x * (1 - pOf(u)))), inf = world.wFuture.map((r) => r.map(() => Infinity));
    const mom = yearMoments(J, wObs, tab, { start: T0, b, wTarget: world.wFuture });
    const lvl = yearBlup(yearMoments(J, wObs, tab, { start: T0, b: bl, wTarget: inf }));
    const pri = yearBlup(yearMoments(J, world.w, tab, { start: T0, b: bl, wTarget: inf }));
    const rows = Array.from({ length: J }, (_, j) => {
      const rep = new Array(J * Tn).fill(0), prior = new Array(J * Tn).fill(0);
      for (let u = 0; u < k; u++) rep[j * Tn + T0 + u] = b[j][u] * pOf(u);
      pri.weights[j].forEach((x, p) => { prior[Math.floor(p / T0) * Tn + (p % T0)] = x; });
      const bf = rep.map((x, p) => x + prior[p]), blup = rep.map((x, p) => x + lvl.weights[j][p]);
      const mB = M.predMse(mom, j, blup), mF = M.predMse(mom, j, bf);
      return { P: sum(b[j].map((x, u) => x * pOf(u))), blup: mB, bf: mF, excess: mF - mB, rep, level: lvl.weights[j], prior };
    });
    const mean = (key) => sum(rows.map((r) => r[key])) / J;
    return { rows, P: mean('P'), blup: mean('blup'), bf: mean('bf'), excess: mean('excess') };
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

  // ---------------------------------------------------------------- the current year's ultimate (notes/current-year-ultimate.md)
  //
  // The data end k months into the year (k = 1..11): Y developed-or-developing years plus the k earned months of the current year, all of
  // them still in their triangles. Target of cohort j: the current year's loss ratio Y_j = Σᵤ b_{j,u} X_{j,T+u} (u = 0..11, T = 12Y),
  // bᵤ = wᵤ / Σ w the year's volume shares (world.wFuture): the earned months' ultimates plus the unearned months, as one ratio.
  // Two predictors, both unbiased under the cohort season:
  //   BLUP (conditional)        — from every observed cell, the fitted tables and φ (`yearMoments`, `yearBlup`);
  //   unconditional (restricted) — earned months at their own estimate X̂, unearned months at the season mean of the earlier years
  //                                 (plain average of the same calendar month before the current year), whatever the tables (`unconditionalWeights`).

  const CY_KEYS = ['ideal', 'asExact', 'estimated', 'uncondIdeal', 'uncond'];
  // S141 (notes/current-year-ultimate.md §6): two more predictors on the estimated data, added to the five without changing them.
  const CY_EXTRA = ['estimatedIndex', 'middle'];
  const CY_ALL = CY_KEYS.concat(CY_EXTRA);

  /** The year's volume shares b_{j,u} = w_{j,u} / Σᵤ w_{j,u} (one row of 12 per cohort). */
  const yearWeights = (wTarget) => wTarget.map((row) => { const S = sum(row); return row.map((x) => x / S); });

  /**
   * One data set ending k months into the year, with its triangles (a new stream: `drawMonthlyTriangles` is untouched). The cells are
   * `Monthly.drawCells(world, r, 12)` (data years plus the whole current year); the first T + k months are observed, each with a triangle as
   * in `drawMonthlyTriangles` (bridge development noise, the fully developed ratio is X exactly); `pattern` must have T + k months.
   * Returns { data, tris, full, level, T: T + k, start: T, k, b, target, Xyear } (data.index only in a world with an index; Xyear: the true current-year ratios, 12 per cohort).
   */
  function drawCurrentYear(world, pattern, r, k) {
    const { J, Y, truth } = world, T0 = 12 * Y, Tn = T0 + k, { y } = pattern, sk = world.skew;
    if (!(k >= 1 && k <= 11)) throw new Error('k must be 1..11');
    if (y.length !== Tn) throw new Error('pattern must have T + k months');
    const cells = M.drawCells(world, r, 12);
    const Xall = cells.data.X.map((row, j) => row.concat(cells.future[j])), wAll = world.w.map((row, j) => row.concat(world.wFuture[j]));
    const w = wAll.map((row) => row.slice(0, Tn)), X = Xall.map((row) => row.slice(0, Tn)), level = [], tris = [], full = [];
    for (let j = 0; j < J; j++) {
      const tri = [], tot = [], lv = [];
      for (let t = 0; t < Tn; t++) {
        const W = w[j][t], pn = cells.proc[j][t], lev = X[j][t] - pn, u = y.map((yk) => Math.sqrt(W * truth.s2[j] * yk) * r.skewed(sk));
        const adj = W * pn - sum(u), cum = [];
        let c = 0;
        for (let q = 0; q < Tn; q++) { c += W * lev * y[q] + u[q] + y[q] * adj; cum.push(q <= Tn - 1 - t ? c : null); }
        tri.push(cum); tot.push(c / W); lv.push(lev);
      }
      tris.push(tri); full.push(tot); level.push(lv);
    }
    const b = yearWeights(world.wFuture), Xyear = Xall.map((row) => row.slice(T0, T0 + 12));
    const data = { J, Y, w, X };
    if (cells.data.index) data.index = cells.data.index; // the world's external index (ends with the last full data year), if it has one
    return { data, tris, full, level, T: Tn, start: T0, k, b, Xyear, target: Xyear.map((row, j) => sum(row.map((x, u) => b[j][u] * x))) };
  }

  /**
   * The second moments of the current-year problem for tables { phi, A, C, s2, extra }: K over the observed cells (volumes `w`, w·p̂ for
   * estimated ratios, plus Σ), as `Monthly.targetMoments`; ℓ(j0) = cov(observations, Y_j0) and v(j0) = Var Y_j0 with the target's own
   * volumes `spec.wTarget` (an estimate's error is uncorrelated with every true ratio, so an observed month adds b(C + s²/w) to ℓ, w the
   * month's true volume, not w·p̂); x0(j0): the target's season row (bᵤ on cohort j0's calendar month of u). τ² left out (it cancels).
   * spec = { start, b, wTarget }: first month of the year (= 12Y), the weights and volumes of its 12 months.
   */
  function yearMoments(J, w, tab, spec) {
    const T = w[0].length, n = J * T, { phi, A, C, s2 } = tab, { start, b, wTarget } = spec, { K } = M.targetMoments(J, w, tab);
    const pw = Array.from({ length: start + 12 + T }, (_, h) => Math.pow(phi, h));
    const ell = (j0) => Array.from({ length: n }, (_, p) => {
      const i = Math.floor(p / T), s = p % T;
      let x = 0;
      for (let u = 0; u < 12; u++) x += b[j0][u] * A[i][j0] * pw[Math.abs(s - start - u)];
      if (s >= start && s < start + 12) x += b[j0][s - start] * (C[i][j0] + (i === j0 ? s2[j0] / wTarget[j0][s - start] : 0));
      return x;
    });
    const v = (j0) => {
      let x = 0;
      for (let u = 0; u < 12; u++) {
        for (let u2 = 0; u2 < 12; u2++) x += b[j0][u] * b[j0][u2] * A[j0][j0] * pw[Math.abs(u - u2)];
        x += b[j0][u] * b[j0][u] * (C[j0][j0] + s2[j0] / wTarget[j0][u]);
      }
      return x;
    };
    const x0 = (j0) => { const out = new Array(12 * J).fill(0); for (let u = 0; u < 12; u++) out[j0 * 12 + (start + u) % 12] += b[j0][u]; return out; };
    const cl = (p) => Math.floor(p / T) * 12 + (p % T) % 12;
    return { J, T, n, K, ell, v, x0, cl };
  }

  /** The BLUP weights d* = K⁻¹(ℓ + Xg), XᵀK⁻¹X g = x0 − XᵀK⁻¹ℓ (`Blup.blup`), and their exact MSE, per cohort; null if K is not positive definite. */
  function yearBlup(mom) {
    const { J, n, K } = mom, q = 12 * J, L = M.cholesky(K);
    if (!L) return null;
    const sol = (rhs) => {
      const z = rhs.slice();
      for (let i = 0; i < n; i++) { let x = z[i]; for (let k = 0; k < i; k++) x -= L[i][k] * z[k]; z[i] = x / L[i][i]; }
      for (let i = n - 1; i >= 0; i--) { let x = z[i]; for (let k = i + 1; k < n; k++) x -= L[k][i] * z[k]; z[i] = x / L[i][i]; }
      return z;
    };
    const cls = Array.from({ length: n }, (_, p) => mom.cl(p));
    const Xt = (v) => { const out = new Array(q).fill(0); for (let p = 0; p < n; p++) out[cls[p]] += v[p]; return out; };
    const KiX = Array.from({ length: q }, (_, c) => sol(cls.map((x) => (x === c ? 1 : 0)))), G = KiX.map(Xt);
    const weights = [], mse = [];
    for (let j0 = 0; j0 < J; j0++) {
      const l = mom.ell(j0), Kl = sol(l), x0 = mom.x0(j0), g = M.solve(G, Xt(Kl).map((x, c) => x0[c] - x));
      const d = Kl.map((x, p) => x + KiX.reduce((s, a, c) => s + a[p] * g[c], 0));
      weights.push(d); mse.push(M.predMse(mom, j0, d, l));
    }
    return { weights, mse };
  }

  /**
   * The unconditional predictor's weights: earned month u (start + u < T) at its own observation, bᵤ; unearned month u at the plain mean
   * of the same calendar month over the months before `start`, bᵤ / (their count) each. Fixed weights: no table, no φ.
   */
  function unconditionalWeights(J, T, spec) {
    const { start, b } = spec;
    return Array.from({ length: J }, (_, j0) => {
      const d = new Array(J * T).fill(0);
      for (let u = 0; u < 12; u++) {
        const t = start + u;
        if (t < T) { d[j0 * T + t] += b[j0][u]; continue; }
        const prev = [];
        for (let s = t % 12; s < start; s += 12) prev.push(s);
        prev.forEach((s) => { d[j0 * T + s] += b[j0][u] / prev.length; });
      }
      return d;
    });
  }

  /**
   * The **middle** predictor's weights (S141, notes/current-year-ultimate.md §6): the unearned months at the plain season mean (the
   * unconditional weights `dU` of the unearned calendar months), the earned months by a BLUP that uses no autocorrelation: it sees only
   * the cells of the earned calendar months (the earned cells and the earlier years' same months, all cohorts) under the working covariance
   * "months uncorrelated": cov(X_{is}, X_{i's}) = B_{ii'} + δ_{ii'} s²_i/w_{is} (B = A + C, the same-month covariance) plus `extra`
   * (the pattern error Σ); volumes `wObs` (w·p̂ for chain-ladder ratios). It shrinks each young earned ratio towards its season mean by
   * volume and takes the same month of the other cohorts, but never moves a month by where the factor is now. Any working covariance
   * gives an unbiased predictor (the season columns are constrained, Xᵀd = x₀), so its exact MSE is `M.predMse` under the true tables.
   * tab = { A, C, s2 }; spec as `yearMoments`; k = T − start. Returns the J weight vectors over the J·T cells, or null if K_w is not
   * positive definite.
   */
  function middleWeights(J, T, spec, tab, wObs, extra, dU) {
    const { start, b, wTarget } = spec, k = T - start, { A, C, s2 } = tab;
    const B = A.map((row, i) => row.map((a, j) => a + C[i][j])), cells = [];
    for (let i = 0; i < J; i++) for (let t = 0; t < T; t++) if (t % 12 < k) cells.push([i, t]);
    const m = cells.length, col = cells.map(([i, t]) => i * k + (t % 12)), q = J * k;
    const K = cells.map(([i, t]) => cells.map(([i2, t2]) => {
      let v = t === t2 ? B[i][i2] + (i === i2 ? s2[i] / wObs[i][t] : 0) : 0;
      if (extra && i === i2) v += extra[i][t][t2];
      return v;
    }));
    const L = M.cholesky(K);
    if (!L) return null;
    const sol = (rhs) => {
      const z = rhs.slice();
      for (let i = 0; i < m; i++) { let x = z[i]; for (let r = 0; r < i; r++) x -= L[i][r] * z[r]; z[i] = x / L[i][i]; }
      for (let i = m - 1; i >= 0; i--) { let x = z[i]; for (let r = i + 1; r < m; r++) x -= L[r][i] * z[r]; z[i] = x / L[i][i]; }
      return z;
    };
    const Xt = (v) => { const out = new Array(q).fill(0); for (let p = 0; p < m; p++) out[col[p]] += v[p]; return out; };
    const KiX = Array.from({ length: q }, (_, c) => sol(col.map((x) => (x === c ? 1 : 0)))), G = KiX.map(Xt);
    return Array.from({ length: J }, (_, j0) => {
      const l = cells.map(([i, t]) => (t >= start ? b[j0][t - start] * (B[i][j0] + (i === j0 ? s2[j0] / wTarget[j0][t - start] : 0)) : 0));
      const Kl = sol(l), x0 = new Array(q).fill(0);
      for (let u = 0; u < k; u++) x0[j0 * k + u] = b[j0][u];
      const g = M.solve(G, Xt(Kl).map((x, c) => x0[c] - x)), d = dU[j0].map((x, p) => (p % T % 12 < k ? 0 : x));
      cells.forEach(([i, t], p) => { d[i * T + t] += Kl[p] + KiX.reduce((s, a, c) => s + a[p] * g[c], 0); });
      return d;
    });
  }

  /** dᵀX over the observed cells (X: J rows of T). */
  const applyWeights = (d, X) => { const T = X[0].length; let s = 0; for (let p = 0; p < d.length; p++) if (d[p]) s += d[p] * X[Math.floor(p / T)][p % T]; return s; };

  /**
   * The current-year BLUP from `sub` with the Monthly fit; falls back to the unconditional predictor (flagged) when the fit or K̂ fails.
   * `phiMethod`: a `Monthly.fit` method name (default 'profile'), or a number: φ given (the oracle, for comparison only).
   */
  function predictYear(sub, extra, spec, dU, phiMethod) {
    const unc = () => ({ pred: dU.map((d) => applyWeights(d, sub.X)), fallback: true });
    const fo = typeof phiMethod === 'number' ? { phi: phiMethod } : { phiMethod: phiMethod || 'profile' };
    const f = M.fit(sub, Object.assign(fo, { psd: true, extra: extra || undefined }));
    if (f.singular || !Number.isFinite(f.phi)) return unc();
    const tab = { phi: f.phi, A: f.A, C: f.C, s2: f.s2, extra: extra || undefined };
    if (M.degenerateTable(tab)) return unc();
    const B = yearBlup(yearMoments(sub.J, sub.w, tab, spec));
    return B ? { pred: B.weights.map((d) => applyWeights(d, sub.X)), fallback: false, phi: f.phi } : unc();
  }

  /** The middle predictor from `sub` (tables from the Monthly fit as `predictYear`, only A + C and s² used); falls back to the unconditional one (flagged). */
  function predictMiddle(sub, extra, spec, dU, phiMethod) {
    const unc = () => ({ pred: dU.map((d) => applyWeights(d, sub.X)), fallback: true });
    const fo = typeof phiMethod === 'number' ? { phi: phiMethod } : { phiMethod: phiMethod || 'profile' };
    const f = M.fit(sub, Object.assign(fo, { psd: true, extra: extra || undefined }));
    if (f.singular || !Number.isFinite(f.phi)) return unc();
    const tab = { A: f.A, C: f.C, s2: f.s2 };
    if (M.degenerateTable(tab)) return unc();
    const W = middleWeights(sub.J, sub.X[0].length, spec, tab, sub.w, extra, dU);
    return W ? { pred: W.map((d) => applyWeights(d, sub.X)), fallback: false } : unc();
  }

  /**
   * All five predictions on one draw: BLUP on ideal / as-exact / estimated data, and the unconditional predictor on ideal and CL data,
   * plus (S141, keys `CY_EXTRA`) on the estimated data: `estimatedIndex`, the BLUP with φ̂ from the world's external index (`Monthly.fit`
   * phiMethod 'index'; without an index in `d.data` it is the `estimated` prediction, flagged `noIndex`), and `middle` (`middleWeights`). */
  function fitCurrentYear(world, d, est, phiMethod) {
    const { J, Y } = world, w = d.data.w, wp = w.map((row, j) => row.map((v, t) => v * est.p[j][t]));
    const spec = { start: d.start, b: d.b, wTarget: world.wFuture }, dU = unconditionalWeights(J, d.T, spec);
    const estimated = predictYear({ J, Y, w: wp, X: est.X }, est.Sigma, spec, dU, phiMethod), ix = d.data.index;
    return {
      ideal: predictYear({ J, Y, w, X: d.full }, null, spec, dU, phiMethod),
      asExact: predictYear({ J, Y, w, X: est.X }, null, spec, dU, phiMethod),
      estimated,
      uncondIdeal: { pred: dU.map((x) => applyWeights(x, d.full)), fallback: false },
      uncond: { pred: dU.map((x) => applyWeights(x, est.X)), fallback: false },
      estimatedIndex: ix ? predictYear({ J, Y, w: wp, X: est.X, index: ix }, est.Sigma, spec, dU, 'index') : Object.assign({ noIndex: true }, estimated),
      middle: predictMiddle({ J, Y, w: wp, X: est.X }, est.Sigma, spec, dU, phiMethod),
    };
  }

  /**
   * Exact MSEs under the true tables (no simulation): BLUP and unconditional on fully developed data (the floor) and on CL ratios with the
   * pattern known (volume w·P of each month's maturity, Σ = 0). Per cohort, and their mean. The middle predictor
   * (`middleWeights`, true B = A + C and s², no φ in its weights) is evaluated under the true K: `middle`, `middleMean` (≥ BLUP, exactly).
   */
  function currentYearExact(world, k, theta) {
    const { J, Y, truth } = world, T0 = 12 * Y, Tn = T0 + k, pat = monthlyPattern(theta, Tn);
    const w = world.w.map((row, j) => row.concat(world.wFuture[j].slice(0, k)));
    const spec = { start: T0, b: yearWeights(world.wFuture), wTarget: world.wFuture }, dU = unconditionalWeights(J, Tn, spec);
    const tab = { phi: truth.phi, A: truth.A, C: truth.C, s2: truth.s2 };
    const one = (wObs) => {
      const mom = yearMoments(J, wObs, tab, spec), B = yearBlup(mom), U = dU.map((d, j) => M.predMse(mom, j, d));
      const dM = middleWeights(J, Tn, spec, tab, wObs, null, dU), Md = dM.map((d, j) => M.predMse(mom, j, d));
      return { blup: B.mse, uncond: U, middle: Md, blupMean: sum(B.mse) / J, uncondMean: sum(U) / J, middleMean: sum(Md) / J };
    };
    return { full: one(w), knownPattern: one(w.map((row) => row.map((x, t) => x * pat.P[Tn - 1 - t]))) };
  }

  /** Raw sums over `n` draws of the current-year squared errors (cohort sums), fallbacks, maturity of the earned months. Merge chunks with `mergeYear`. */
  function collectYear(world, opts) {
    const o = Object.assign({ n: 10, seed: 1, theta: 6, k: 4, phiMethod: 'profile' }, opts || {}), { J, Y } = world, Tn = 12 * Y + o.k;
    const r = M.rng(o.seed), pat = monthlyPattern(o.theta, Tn);
    const out = { n: 0, theta: o.theta, k: o.k, se: {}, fallback: {}, pEarned: 0, wEarned: 0 };
    CY_ALL.forEach((key) => { out.se[key] = 0; out.fallback[key] = 0; });
    for (let i = 0; i < o.n; i++) {
      const d = drawCurrentYear(world, pat, r, o.k), est = estimatedData(world, d), f = fitCurrentYear(world, d, est, o.phiMethod);
      for (const key of CY_ALL) {
        f[key].pred.forEach((p, j) => { out.se[key] += (p - d.target[j]) ** 2; });
        if (f[key].fallback) out.fallback[key]++;
      }
      for (let j = 0; j < J; j++) for (let t = 12 * Y; t < Tn; t++) { out.wEarned += d.data.w[j][t]; out.pEarned += d.data.w[j][t] * est.p[j][t]; }
      out.n++;
    }
    return out;
  }

  const mergeYear = (parts) => parts.reduce((a, b) => {
    const out = { n: a.n + b.n, theta: a.theta, k: a.k, se: {}, fallback: {}, pEarned: a.pEarned + b.pEarned, wEarned: a.wEarned + b.wEarned };
    CY_ALL.forEach((key) => { out.se[key] = a.se[key] + b.se[key]; out.fallback[key] = a.fallback[key] + b.fallback[key]; });
    return out;
  });

  /**
   * Mean squared error per predictor (cohort average), the gaps unconditional − BLUP, and the exact references (`currentYearExact`).
   * The realised target includes the unearned months' own noise, the same for every predictor: only differences count.
   */
  function summarizeYear(world, acc) {
    const J = world.J, ex = currentYearExact(world, acc.k, acc.theta), out = { n: acc.n, theta: acc.theta, k: acc.k, fallback: acc.fallback, maturityEarned: acc.pEarned / acc.wEarned, exact: ex };
    for (const key of CY_ALL) out[key] = acc.se[key] / (J * acc.n);
    out.gap = { ideal: out.uncondIdeal - out.ideal, asExact: out.uncond - out.asExact, estimated: out.uncond - out.estimated,
      estimatedIndex: out.uncond - out.estimatedIndex, middle: out.uncond - out.middle,
      exactFull: ex.full.uncondMean - ex.full.blupMean, exactKnownPattern: ex.knownPattern.uncondMean - ex.knownPattern.blupMean,
      exactMiddleFull: ex.full.uncondMean - ex.full.middleMean, exactMiddleKnownPattern: ex.knownPattern.uncondMean - ex.knownPattern.middleMean };
    return out;
  }

  /** Many draws: `summarizeYear(world, collectYear(world, opts))`. */
  function compareYear(world, opts) { return summarizeYear(world, collectYear(world, opts)); }

  return { monthlyPattern, drawMonthlyTriangles, estimatedData, predict, fitTreatments, collect, merge, summarize, compare, KEYS,
    CY_KEYS, CY_EXTRA, CY_ALL, yearWeights, drawCurrentYear, yearMoments, yearBlup, unconditionalWeights, applyWeights, middleWeights, predictYear, predictMiddle, fitCurrentYear, currentYearExact, currentYearBF,
    collectYear, mergeYear, summarizeYear, compareYear };
});
