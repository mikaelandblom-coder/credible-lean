/*
 * Cohort trend lines: a level and a slope per cohort (handbook res:lineResid, res:vecSpread, res:vecForecast;
 * studies S65–S67, studies/runs/vector-lambda-shocks.js is the reference).
 *
 * One file, run by the page and by the tests under Node (app/lines.test.js). Uses engine.js for the random
 * generator. Kept apart as in engine.js (PLAN.md §1, principle 1):
 *   world — makeWorld(params), draw(world, r): the truth and one data set;
 *   fit   — fit(data, kind): gets { w, X } (volumes and loss rates per cohort and year) and nothing else;
 *   floor — oracle(world, data): the joint best predictor with the true moments.
 *
 * A cohort j has a line βⱼ = (aⱼ, bⱼ): level aⱼ at the portfolio's mean time t̄ (exposure-weighted) and slope bⱼ
 * per year, drawn with mean (mA, mB) and covariance Λ = [[τa², r τa τb], [r τa τb, τb²]]. Its cell in year t has
 * loss rate Xⱼₜ = aⱼ + bⱼuₜ + εⱼₜ, uₜ = t − t̄, Var εⱼₜ = σ²/wⱼₜ, and one year's noises correlate across cohorts:
 * cov(εⱼₜ, εᵢₜ) = ρσ²/√(wⱼₜwᵢₜ) (a year shock; the covariance of LineResiduals.lineCov). The world draws normal
 * levels and noise; the fits use first and second moments only. The target is next year's line level
 * cᵀβⱼ, c = (1, u_{T+1}), the rate a premium for next year needs.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) module.exports = factory(require('./engine.js'));
  else root.Lines = factory(root.Engine);
})(typeof self !== 'undefined' ? self : this, function (E) {
  'use strict';

  const sum = (a) => a.reduce((s, x) => s + x, 0);
  const zeros = (n, m = n) => Array.from({ length: n }, () => new Array(m).fill(0));
  const mv = (A, v) => A.map((r) => sum(r.map((x, i) => x * v[i])));
  /** A⁻¹ by Gauss–Jordan with partial pivoting (the joint K̂ is 2J × 2J). */
  function inv(A) {
    const n = A.length, M = A.map((r, i) => r.concat(r.map((_, k) => (i === k ? 1 : 0))));
    for (let c = 0; c < n; c++) {
      let p = c;
      for (let i = c + 1; i < n; i++) if (Math.abs(M[i][c]) > Math.abs(M[p][c])) p = i;
      [M[c], M[p]] = [M[p], M[c]];
      const d = M[c][c];
      for (let k = 0; k < 2 * n; k++) M[c][k] /= d;
      for (let i = 0; i < n; i++) if (i !== c && M[i][c] !== 0) { const f = M[i][c]; for (let k = 0; k < 2 * n; k++) M[i][k] -= f * M[c][k]; }
    }
    return M.map((r) => r.slice(n));
  }
  const inv2 = (A) => { const d = A[0][0] * A[1][1] - A[0][1] * A[1][0]; return [[A[1][1] / d, -A[0][1] / d], [-A[1][0] / d, A[0][0] / d]]; };
  /** The 2 × 2 symmetric A projected onto the positive semidefinite cone (negative eigenvalue set to 0). */
  function psd2(A) {
    const a = A[0][0], b = A[0][1], d = A[1][1], m = (a + d) / 2, h = Math.hypot((a - d) / 2, b);
    const l1 = m + h, l2 = m - h;
    if (l2 >= 0) return [[a, b], [b, d]];
    if (l1 <= 0) return [[0, 0], [0, 0]];
    const v = Math.abs(b) > 1e-300 ? [b, l1 - a] : a >= d ? [1, 0] : [0, 1], n = Math.hypot(v[0], v[1]);
    const e = [v[0] / n, v[1] / n];
    return [[l1 * e[0] * e[0], l1 * e[0] * e[1]], [l1 * e[0] * e[1], l1 * e[1] * e[1]]];
  }

  /** Lean declarations the card links to (a Node test checks that each is proved). */
  const LEAN = {
    s2Pool: 'LineResiduals.unbiasedMean_s2Pool', rhoPool: 'LineResiduals.unbiasedMean_rhoS2Pool',
    lambda: 'LineResiduals.integral_correctedLambda_pooled', spread: 'CoreVector.integral_spread',
    forecast: 'CoreVector.VecEstimates.forecast_mse_optimal', forecastMse: 'CoreVector.VecEstimates.mse_forecast_blup',
    damping: 'Damping.bestTheta_optimal',
  };

  const DEFAULTS = {
    J: 20,           // cohorts
    T: 6,            // years observed
    volume: 100,     // volume per year of the middle cohort
    spread: 1.0,     // how unequal the cohorts' volumes are: sizes volume·exp(spread·q), q evenly in [−1, 1]
    growth: 0.05,    // volume growth per year (every cohort: one exposure shape)
    volNoise: 0,     // log-SD of each cohort-year's volume around that (fixed seed): unequal shapes
    mA: 0.7,         // mean level (loss rate at t̄)
    mB: 0.01,        // mean slope (the portfolio trend, per year)
    tauA: 0.1,       // SD of the cohorts' levels
    tauB: 0.02,      // SD of the cohorts' slopes, per year
    rAB: 0,          // correlation of level and slope
    sigma2: 1,       // noise: Var Xⱼₜ = σ²/wⱼₜ
    rho: 0,          // year shock: correlation of one year's noises across cohorts
    volSeed: 7,
  };

  function makeWorld(params) {
    const p = Object.assign({}, DEFAULTS, params || {}), { J, T } = p, r = E.rng(p.volSeed);
    const w = Array.from({ length: J }, (_, j) => {
      const q = J > 1 ? 2 * j / (J - 1) - 1 : 0, s = p.volume * Math.exp(p.spread * q);
      return Array.from({ length: T }, (_, t) => s * (1 + p.growth) ** t * Math.exp(p.volNoise * r.normal() - p.volNoise * p.volNoise / 2));
    });
    const cab = p.rAB * p.tauA * p.tauB;
    return { params: p, J, T, w, Lam: [[p.tauA * p.tauA, cab], [cab, p.tauB * p.tauB]], m: [p.mA, p.mB], sigma2: p.sigma2, rho: p.rho };
  }

  /** The time axis uₜ = t − t̄ (t = 1..T, t̄ the portfolio's exposure-weighted mean year) and the horizon u_{T+1}. */
  function timeAxis(w) {
    const T = w[0].length, wt = Array.from({ length: T }, (_, t) => sum(w.map((r) => r[t])));
    const tbar = sum(wt.map((x, t) => x * (t + 1))) / sum(wt);
    return { u: Array.from({ length: T }, (_, t) => t + 1 - tbar), uNext: T + 1 - tbar, tbar };
  }

  function draw(world, r) {
    const { J, T, w, m, Lam, sigma2, rho } = world, { u, uNext } = timeAxis(w);
    const la = Math.sqrt(Lam[0][0]), lb = Math.sqrt(Lam[1][1]), rab = la > 0 && lb > 0 ? Lam[0][1] / (la * lb) : 0;
    const beta = Array.from({ length: J }, () => {
      const z1 = r.normal(), z2 = r.normal();
      return [m[0] + la * z1, m[1] + lb * (rab * z1 + Math.sqrt(1 - rab * rab) * z2)];
    });
    const f = Array.from({ length: T }, () => r.normal());
    const X = beta.map((b, j) => u.map((ut, t) => b[0] + b[1] * ut + Math.sqrt(sigma2 / w[j][t]) * (Math.sqrt(1 - rho) * r.normal() + Math.sqrt(rho) * f[t])));
    return { beta, target: beta.map((b) => b[0] + b[1] * uNext), data: { w: w.map((x) => x.slice()), X } };
  }

  /**
   * Each cohort's weighted least-squares line: Aⱼ = UᵀWⱼU, Gⱼ = Aⱼ⁻¹UᵀWⱼ (2 × T), β̂ⱼ = GⱼXⱼ; the whitened residuals
   * ẽⱼₜ = √wⱼₜ(Xⱼₜ − β̂ⱼ₀ − β̂ⱼ₁uₜ) and the hat matrix Pⱼ = Wⱼ^½UAⱼ⁻¹UᵀWⱼ^½ (LineResiduals.resid, hat).
   */
  function lines(data) {
    const { w, X } = data, J = X.length, T = X[0].length, { u, uNext } = timeAxis(w);
    return X.map((x, j) => {
      const wj = w[j], A = [[sum(wj), sum(wj.map((v, t) => v * u[t]))], [0, sum(wj.map((v, t) => v * u[t] * u[t]))]];
      A[1][0] = A[0][1];
      const Ai = inv2(A), G = [0, 1].map((k) => wj.map((v, t) => v * (Ai[k][0] + Ai[k][1] * u[t])));
      const bh = G.map((g) => sum(g.map((gt, t) => gt * x[t])));
      const e = x.map((xt, t) => Math.sqrt(wj[t]) * (xt - bh[0] - bh[1] * u[t]));
      const P = u.map((us, s) => u.map((ut, t) => Math.sqrt(wj[s] * wj[t]) * (Ai[0][0] + Ai[0][1] * (us + ut) + Ai[1][1] * us * ut)));
      return { bh, G, e, P, wt: sum(wj) };
    }).map((l) => Object.assign(l, { J, T, u, uNext }));
  }

  /**
   * The noise moments from the residuals (handbook res:lineResid): ŝ² = (1/J) Σⱼ Σₜ ẽⱼₜ²/(T − 2) (s2Pool) and
   * ρ̂ŝ² = (1/(J(J − 1))) Σᵢ≠ⱼ Σₜ ẽᵢₜẽⱼₜ / tr((I − Pᵢ)(I − Pⱼ)) (rhoS2Pool, the SUR divisors), both unbiased for
   * any volumes; ρ̂ = ρ̂ŝ²/ŝ² (shown; not clipped).
   */
  function noiseMoments(L) {
    const J = L.length, T = L[0].T, s2 = sum(L.map((l) => sum(l.e.map((x) => x * x)) / (T - 2))) / J;
    let rs = 0;
    if (J > 1) {
      for (let i = 0; i < J; i++) for (let j = 0; j < J; j++) if (i !== j) {
        let tr = 0;
        for (let s = 0; s < T; s++) for (let t = 0; t < T; t++) tr += ((s === t ? 1 : 0) - L[i].P[s][t]) * ((s === t ? 1 : 0) - L[j].P[t][s]);
        rs += sum(L[i].e.map((x, t) => x * L[j].e[t])) / tr;
      }
      rs /= J * (J - 1);
    }
    return { s2, rhoS2: rs, rho: s2 > 0 ? rs / s2 : 0 };
  }

  /** N̂ⱼᵢ = ŝ²ⱼᵢ Σₜ Gⱼ[·, t]Gᵢ[·, t]ᵀ/√(wⱼₜwᵢₜ), ŝ²ⱼⱼ = ŝ², ŝ²ⱼᵢ = ρ̂ŝ² (LineResiduals.noiseHat); `shocks` false: N̂ⱼᵢ = 0. */
  function noiseN(L, w, s2, rhoS2, shocks) {
    const J = L.length, T = L[0].T;
    return L.map((lj, j) => L.map((li, i) => {
      if (i !== j && !shocks) return [[0, 0], [0, 0]];
      const c = i === j ? s2 : rhoS2;
      return [0, 1].map((k) => [0, 1].map((l) => { let v = 0; for (let t = 0; t < T; t++) v += lj.G[k][t] * li.G[l][t] / Math.sqrt(w[j][t] * w[i][t]); return c * v; }));
    }));
  }

  /**
   * The corrected moment Λ̂ (CoreVector.integral_spread, LineResiduals.integral_correctedLambda_pooled), exposure
   * weights ωⱼ = wⱼ* / w**: Λ̂ = (Σⱼ ωⱼeⱼeⱼᵀ − Σⱼ ωⱼN̂ⱼⱼ + Σᵢ Σₖ ωᵢωₖN̂ᵢₖ)/(1 − Σω²), eⱼ = β̂ⱼ − Σωβ̂; with N̂ block
   * diagonal it is S66's estimator. Cs = Σⱼ ωⱼeⱼeⱼᵀ/(1 − Σω²), the spread of the fitted lines.
   */
  function lambdaHat(L, N) {
    const J = L.length, W = sum(L.map((l) => l.wt)), om = L.map((l) => l.wt / W), s2om = sum(om.map((x) => x * x));
    const bbar = [0, 1].map((k) => sum(L.map((l, j) => om[j] * l.bh[k])));
    const C = zeros(2), Nc = zeros(2);
    L.forEach((l, j) => { const e = [l.bh[0] - bbar[0], l.bh[1] - bbar[1]]; for (let k = 0; k < 2; k++) for (let m = 0; m < 2; m++) C[k][m] += om[j] * e[k] * e[m]; });
    for (let j = 0; j < J; j++) for (let k = 0; k < 2; k++) for (let m = 0; m < 2; m++) {
      Nc[k][m] += om[j] * N[j][j][k][m];
      for (let i = 0; i < J; i++) Nc[k][m] -= om[j] * om[i] * N[j][i][k][m];
    }
    const Lh = C.map((r, k) => r.map((x, m) => (x - Nc[k][m]) / (1 - s2om)));
    return { Lh, Cs: C.map((r) => r.map((x) => x / (1 - s2om))), bbar };
  }

  /**
   * Damp the off-diagonal of Λ̂ (S66): θ̂ = max(0, 1 − V̂/r̂²), r̂ = Λ̂₀₁/√(Cs₀₀Cs₁₁), V̂ = (1 + r̂c²)/(J − 1) with
   * r̂c = Cs₀₁/√(Cs₀₀Cs₁₁) (the plug-in θ* of Damping.bestTheta on the correlation scale); diagonal clipped at 0,
   * then the PSD projection. θ̂ = 0 is the diagonal fit.
   */
  function damp(Lh, Cs, J) {
    const den = Math.sqrt(Cs[0][0] * Cs[1][1]);
    let th = 0;
    if (den > 0 && J > 1) { const r = Lh[0][1] / den, rc = Cs[0][1] / den; th = r * r > 0 ? Math.max(0, 1 - (1 + rc * rc) / (J - 1) / (r * r)) : 0; }
    return { L: psd2([[Math.max(Lh[0][0], 0), th * Lh[0][1]], [th * Lh[0][1], Math.max(Lh[1][1], 0)]]), theta: th };
  }

  /**
   * The joint best predictor of every cohort's line (CoreVector.blupW) on K = I ⊗ Λ + N (2J × 2J, index 2j + k):
   * per cohort the weights Aⱼ (2 × 2J), Aⱼ = ΛEⱼᵀK⁻¹(I − 𝟙H⁻¹𝟙ᵀK⁻¹) + H⁻¹𝟙ᵀK⁻¹, H = 𝟙ᵀK⁻¹𝟙, 𝟙 = 1_J ⊗ I₂
   * (so Aⱼ𝟙 = I: unbiased); lines Aⱼβ̂, and the MSE matrix Mⱼ = AⱼKAⱼᵀ − AⱼEⱼΛ − ΛEⱼᵀAⱼᵀ + Λ (linMse), the forecast
   * error c ᵀMⱼc (mse_forecast_blup).
   */
  function jointBlup(L, Lam, N) {
    const J = L.length, n = 2 * J, K = zeros(n);
    for (let j = 0; j < J; j++) for (let i = 0; i < J; i++) for (let k = 0; k < 2; k++) for (let l = 0; l < 2; l++)
      K[2 * j + k][2 * i + l] = N[j][i][k][l] + (i === j ? Lam[k][l] : 0);
    const Ki = inv(K), x = L.flatMap((l) => l.bh);
    const OK = [0, 1].map((k) => Array.from({ length: n }, (_, b) => { let s = 0; for (let a = k; a < n; a += 2) s += Ki[a][b]; return s; })); // 𝟙ᵀK⁻¹ (2 × n)
    const H = [0, 1].map((k) => [0, 1].map((l) => { let s = 0; for (let b = l; b < n; b += 2) s += OK[k][b]; return s; }));
    const Hi = inv2(H), Q = [0, 1].map((k) => OK[0].map((_, b) => Hi[k][0] * OK[0][b] + Hi[k][1] * OK[1][b])); // H⁻¹𝟙ᵀK⁻¹
    const c = [1, L[0].uNext], out = [];
    for (let j = 0; j < J; j++) {
      // R = EⱼᵀK⁻¹(I − 𝟙Q): rows 2j, 2j + 1 of K⁻¹, minus (Σ over cohorts of those rows' 2 × 2 blocks)·Q.
      const Rk = [0, 1].map((k) => Ki[2 * j + k]), B = [0, 1].map((k) => [0, 1].map((l) => { let s = 0; for (let a = l; a < n; a += 2) s += Rk[k][a]; return s; }));
      const R = [0, 1].map((k) => Rk[k].map((v, b) => v - B[k][0] * Q[0][b] - B[k][1] * Q[1][b]));
      const A = [0, 1].map((k) => R[0].map((_, b) => Lam[k][0] * R[0][b] + Lam[k][1] * R[1][b] + Q[k][b]));
      const line = A.map((a) => sum(a.map((v, b) => v * x[b])));
      const AK = A.map((a) => mv(K, a)), M = [0, 1].map((k) => [0, 1].map((l) => sum(AK[k].map((v, b) => v * A[l][b])) - A[k][2 * j] * Lam[0][l] - A[k][2 * j + 1] * Lam[1][l] - Lam[k][0] * A[l][2 * j] - Lam[k][1] * A[l][2 * j + 1] + Lam[k][l]));
      out.push({ A, line, M, forecast: c[0] * line[0] + c[1] * line[1], mse: c[0] * (M[0][0] * c[0] + M[0][1] * c[1]) + c[1] * (M[1][0] * c[0] + M[1][1] * c[1]) });
    }
    return out;
  }

  const FITS = ['own', 'common', 'indep', 'joint'];
  /**
   * The fits, from { w, X } only:
   *   own    — each cohort's own line (Z = I);
   *   common — the portfolio trend for every cohort: level by credibility, Λ̂ = diag(λ̂a⁺, 0), cohorts independent;
   *   indep  — S66's default: Λ̂ exposure-weighted, off-diagonal damped, cohorts independent (shocks ignored);
   *   joint  — S67 (the recommended): ρ̂ from same-year residual pairs, Λ̂ corrected for N̂, damped, joint K̂.
   */
  function fit(data, kind) {
    const L = lines(data), J = L.length, nm = noiseMoments(L), shocks = kind === 'joint';
    const N = noiseN(L, data.w, nm.s2, nm.rhoS2, shocks), lh = lambdaHat(L, N);
    const base = { lines: L, noise: nm, lambdaRaw: lh.Lh, portfolio: lh.bbar, c: [1, L[0].uNext] };
    if (kind === 'own') return Object.assign(base, { Lam: null, theta: null, pred: L.map((l) => ({ line: l.bh, forecast: l.bh[0] + l.bh[1] * l.uNext, mse: null })) });
    const d = kind === 'common' ? { L: [[Math.max(lh.Lh[0][0], 0), 0], [0, 0]], theta: 0 } : damp(lh.Lh, lh.Cs, J);
    // A zero Λ̂ entry makes K̂'s blocks singular only through Λ; N̂ ≻ 0 keeps K̂ invertible.
    return Object.assign(base, { Lam: d.L, theta: d.theta, N, pred: jointBlup(L, d.L, N) });
  }

  /** The floor: the joint best predictor with the true Λ, σ², ρ (on the same data). */
  function oracle(world, data) {
    const L = lines(data), N = noiseN(L, data.w, world.sigma2, world.rho * world.sigma2, true);
    return { pred: jointBlup(L, world.Lam, N), Lam: world.Lam };
  }

  /**
   * Many draws: `collect` draws n data sets and records per draw the volume-weighted (next year's volume) squared
   * forecast error of next year's level for each fit and the floor, the joint fit's plug-in error bar, θ̂ and ρ̂;
   * `summarize` (of one or several concatenated collections) gives per fit the mean error and its paired excess
   * over the floor (± 2 SE), and the joint fit's mean error bar against its actual error. simulate = both.
   */
  function collect(world, n, seed) {
    const r = E.rng(seed), wt = world.w.map((x) => x[x.length - 1] * (1 + world.params.growth)), W = sum(wt), names = ['oracle'].concat(FITS);
    const out = Object.fromEntries(names.map((f) => [f, []]));
    out.bar = []; out.theta = []; out.rho = [];
    for (let k = 0; k < n; k++) {
      const { target, data } = draw(world, r), P = { oracle: oracle(world, data) };
      for (const f of FITS) P[f] = fit(data, f);
      for (const f of names) out[f].push(sum(P[f].pred.map((p, j) => wt[j] * (p.forecast - target[j]) ** 2)) / W);
      out.bar.push(sum(P.joint.pred.map((p, j) => wt[j] * p.mse)) / W); out.theta.push(P.joint.theta); out.rho.push(P.joint.noise.rho);
    }
    return out;
  }
  function summarize(c) {
    const mean = (a) => sum(a) / a.length, n = c.oracle.length, fl = mean(c.oracle);
    const res = { floor: fl, n, barRatio: mean(c.bar) / mean(c.joint), theta: mean(c.theta), rho: mean(c.rho) };
    for (const f of FITS) {
      const d = c[f].map((x, k) => x - c.oracle[k]), m = mean(d), sd = Math.sqrt(sum(d.map((x) => (x - m) ** 2)) / (n - 1));
      res[f] = { mse: mean(c[f]), excess: m / fl, se2: 2 * sd / Math.sqrt(n) / fl };
    }
    return res;
  }
  const simulate = (world, n, seed) => summarize(collect(world, n, seed));

  function toCSV(data) {
    const rows = ['cohort,year,volume,loss_rate'];
    data.X.forEach((x, j) => x.forEach((v, t) => rows.push(`${j + 1},${t + 1},${data.w[j][t]},${v}`)));
    return rows.join('\n') + '\n';
  }

  return { DEFAULTS, LEAN, FITS, makeWorld, timeAxis, draw, lines, noiseMoments, noiseN, lambdaHat, damp, psd2, jointBlup, fit, oracle, collect, summarize, simulate, toCSV, inv };
});
