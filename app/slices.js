/*
 * Fit each slice alone, or jointly? The Development world's 9 cover × layer slices (Finding 83).
 *
 * The chain-ladder ultimate of a slice is a Bühlmann–Straub cohort mean whose "years" are development months:
 * increment t of accident month j, divided by wⱼ·Δpₜ (volume times the pattern's increment), estimates the
 * month's ultimate per unit of volume θⱼₖ, with noise σₖ²/(wⱼΔpₜ); the weighted mean of these over the months seen
 * is x/(wⱼ pⱼ), the chain ladder. So per accident month (cohort) the 9 chain-ladder ultimates per volume yⱼ have
 *   E[yⱼ | θⱼ] = θⱼ,  Cov(yⱼ | θⱼ) = S̄ⱼ = diag(σₖ²/(wⱼ pⱼₖ)),  Cov θⱼ = Λ,
 * the multivariate Bühlmann–Straub model with per-cohort noise (multivariate Fay–Herriot with known sampling
 * covariances). When a cover's layers share noise (a claim hits several layers; params.noiseRho), S̄ⱼ gets cross
 * terms σₖₗΣₜ√(ΔpₜₖΔpₜₗ)/(wⱼpⱼₖpⱼₗ), estimated with Finding 59's per-pair count (Finding 84; see `fit`, `sigmaCov`). The noise is pooled within cohorts (σ̂ₖ² over Σⱼ(nⱼ − 1) degrees of freedom), Λ across cohorts:
 *   Λ̂ = [Σπⱼ(yⱼ − ȳ)(yⱼ − ȳ)ᵀ − Σπⱼ(1 − πⱼ)S̄ⱼ] / Σπⱼ(1 − πⱼ),  ȳ = Σπⱼyⱼ,  Σπⱼ = 1,
 * unbiased for any weights π given the pattern (πⱼ ∝ wⱼ·mean pⱼ here; with S̄ⱼ = S/Wⱼ and π ∝ W it is mbs's B&G (4.26)).
 * Blend: ûⱼ = m̂ + Zⱼ(yⱼ − m̂), m̂ the Cape-Cod rate per slice; Zⱼ = Λ̂(Λ̂ + S̄ⱼ)⁻¹ jointly (9 × 9), in 3 × 3 blocks per
 * cover, or one z per slice (split); each block of Λ̂ projected to PSD.
 *
 * The price of fitting (Kackar–Harville / Prasad–Rao g₃, first order, normal fourth moments; Finding 63's
 * derivation with heterogeneous S̄ⱼ): see `risk`. The target is the accident month's ultimate given its level
 * shock, θⱼₖ = levelⱼ,c · E[ultimate per volume]: the credibility target, not the unconditional mean the
 * Development tab's other panels score against.
 *
 * Noise that persists across a month's development months (incurred built from reported claims): `persistence` tests for it,
 * `acrossNoise` fits the noise scale from the spread across accident months; fit(data, { noise: 'auto' }) (Finding 85), with a noise shape fitted over maturity by { shape: 'power' } (Finding 87).
 *
 * One file, run by the page and by the tests under Node (app/slices.test.js). Uses engine.js, development.js, layers.js.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) module.exports = factory(require('./engine.js'), require('./development.js'), require('./layers.js'));
  else root.Slices = factory(root.Engine, root.Development, root.Layers);
})(typeof self !== 'undefined' ? self : this, function (E, DV, LY) {
  'use strict';

  const NC = DV.COVERS.length, NL = DV.LAYERS.length, P = NC * NL;
  const sum = (a) => a.reduce((s, x) => s + x, 0);
  const zeros = (n, m = n) => Array.from({ length: n }, () => new Array(m).fill(0));
  const mul = (A, B) => A.map((r) => B[0].map((_, k) => r.reduce((s, x, i) => s + x * B[i][k], 0)));
  const mv = (A, v) => A.map((r) => r.reduce((s, x, i) => s + x * v[i], 0));
  const tp = (A) => A[0].map((_, k) => A.map((r) => r[k]));
  const dot = (a, b) => a.reduce((s, x, i) => s + x * b[i], 0);
  const inv = (A) => tp(A.map((_, k) => E.solve(A, A.map((__, i) => (i === k ? 1 : 0)))));
  const diagM = (v) => v.map((x, i) => v.map((_, k) => (i === k ? x : 0)));

  /** The three fits, as block structures on the slices (slice k = cover·3 + layer, the order of DV.aggregate). */
  const FITS = [
    { id: 'split', name: 'Each slice alone (one z per slice)' },
    { id: 'cover', name: 'Per cover (3 × 3 blocks)' },
    { id: 'joint', name: 'Jointly (one 9 × 9 Z)' },
  ];
  const BLOCKS = {
    split: Array.from({ length: P }, (_, k) => [k]),
    cover: Array.from({ length: NC }, (_, c) => Array.from({ length: NL }, (__, l) => c * NL + l)),
    joint: [Array.from({ length: P }, (_, k) => k)],
  };
  const sub = (A, ix) => ix.map((i) => ix.map((k) => A[i][k]));

  /** Weights of the Λ̂ estimator: πⱼ ∝ wⱼ · mean over slices of pⱼₖ (the earned volume). */
  const cohortWeights = (w, p) => { const r = w.map((x, j) => x * sum(p[j]) / p[j].length), t = sum(r); return r.map((x) => x / t); };

  const coverOf = (k) => Math.floor(k / NL);
  /** The noise entries a fit estimates: the variances, and with cross = 'cover' (default) the covariances of a cover's layers. */
  const pairList = (cross) => {
    const q = [];
    for (let a = 0; a < P; a++) for (let b = a; b < P; b++) if (a === b || (cross !== 'none' && coverOf(a) === coverOf(b))) q.push([a, b]);
    return q;
  };

  /**
   * Noise geometry of a cohort with pattern increments dp[t][k] (share of the final-month cumulative, t < nⱼ):
   * the per-volume increment uₜₖ = Δxₜₖ/(wΔpₜₖ) has Cov(uₜₖ, uₜₗ) = σₖₗ/(w√(ΔpₜₖΔpₜₗ)) (eq. (39)'s convention, volume
   * vₜₖ = wΔpₜₖ per slice), so the chain-ladder yₖ = Σₜvₜₖuₜₖ/Vₖ has Cov(yₖ, yₗ) = σₖₗ·Σₜ√(ΔpₜₖΔpₜₗ)/(w pₖpₗ):
   * S̄ = σ ∘ sfac with sfac[k][l] = Σₜ√(ΔpₜₖΔpₜₗ)/(w pₖpₗ) (1/(w pₖ) on the diagonal).
   */
  function sfacOf(dp, wj, pj) {
    return pj.map((pk, k) => pj.map((pl, l) => (k === l ? 1 / (wj * pk) : sum(dp.map((r) => Math.sqrt(Math.max(r[k], 0) * Math.max(r[l], 0)))) / (wj * pk * pl))));
  }

  /**
   * Exact covariance of the pooled noise estimates σ̂ₐᵦ = ΣⱼQⱼₐᵦ / ΣⱼNⱼₐᵦ given the pattern, normal noise (see `fit`):
   * Qₐᵦ = Σₜ cₜₐᵦ eₜₐeₜᵦ, cₜₐᵦ = √(vₜₐvₜᵦ), eₜₖ = uₜₖ − ȳₖ, Cov(eₜₐ, eₜ'c) = σₐc γₐc(t, t') with
   *   γₐc(t, t') = δₜₜ'/√(vₜₐvₜc) − √vₜc/(Vc√vₜₐ) − √vₜ'ₐ/(Vₐ√vₜ'c) + Rₐc/(VₐVc),  Rₐc = Σₜ√(vₜₐvₜc),
   * and by Isserlis Cov(Qₐᵦ, Q_cd) = Σₜₜ' cₜₐᵦcₜ'cd [Γ(ta, t'c)Γ(tb, t'd) + Γ(ta, t'd)Γ(tb, t'c)]. On the diagonal it is
   * 2σ⁴/n_S (a weighted residual sum of squares is σ²χ²(n − 1)). The per-pair count Nⱼₐᵦ = nⱼ − 2 + Rₐᵦ²/(VₐVᵦ) is Finding
   * 59's (Tⱼ − 2 + R²/(v⁽ᵖ⁾v⁽ʳ⁾)) with the cohort's development months as the years. Returns { pairs, N, C }.
   */
  function sigmaCov(Sig, dp, w, pairs) {
    const nq = pairs.length, C = zeros(nq), N = new Array(nq).fill(0);
    dp.forEach((D, j) => {
      const n = D.length, v = D.map((r) => r.map((x) => w[j] * Math.max(x, 1e-12)));
      const V = v[0].map((_, k) => sum(v.map((r) => r[k])));
      const R = (a, c) => sum(v.map((r) => Math.sqrt(r[a] * r[c])));
      const gam = {};
      const Gm = (a, c) => {
        const key = a * P + c;
        if (!gam[key]) {
          const rac = R(a, c) / (V[a] * V[c]);
          gam[key] = Array.from({ length: n }, (_, t) => Array.from({ length: n }, (__, t2) => Sig[a][c] * ((t === t2 ? 1 / Math.sqrt(v[t][a] * v[t][c]) : 0)
            - Math.sqrt(v[t][c]) / (V[c] * Math.sqrt(v[t][a])) - Math.sqrt(v[t2][a]) / (V[a] * Math.sqrt(v[t2][c])) + rac)));
        }
        return gam[key];
      };
      pairs.forEach(([a, b], q) => { N[q] += n - 2 + R(a, b) ** 2 / (V[a] * V[b]); });
      for (let q = 0; q < nq; q++) for (let q2 = q; q2 < nq; q2++) {
        const [a, b] = pairs[q], [c, d] = pairs[q2];
        if (coverOf(a) !== coverOf(c)) continue;  // Σ is zero across covers, so are all four Γs
        const ac = Gm(a, c), bd = Gm(b, d), ad = Gm(a, d), bc = Gm(b, c);
        let t0 = 0;
        for (let t = 0; t < n; t++) {
          const cab = Math.sqrt(v[t][a] * v[t][b]);
          for (let t2 = 0; t2 < n; t2++) t0 += cab * Math.sqrt(v[t2][c] * v[t2][d]) * (ac[t][t2] * bd[t][t2] + ad[t][t2] * bc[t][t2]);
        }
        C[q][q2] += t0;
      }
    });
    for (let q = 0; q < nq; q++) for (let q2 = q; q2 < nq; q2++) { C[q][q2] /= N[q] * N[q2]; C[q2][q] = C[q][q2]; }
    return { pairs, N, C };
  }

  /**
   * The true moments per unit of volume. Collective m (expected ultimate per volume per slice), Λ (a cover's layers
   * share its level shock: Λ = (e^{levelSd²} − 1)·m_c m_cᵀ in the cover's block, 0 across covers), σₖ² = noise²·mₖ
   * (an increment's variance is noise²·rate·volume·ΔF), σₖₗ = ρσₖσₗ within a cover (params.noiseRho), true pattern pⱼₖ,
   * S̄ⱼ = σ ∘ sfacⱼ (diag(σₖ²/(wⱼpⱼₖ)) when ρ = 0), n_S = S(S − 1)/2, and the covariance of the σ̂ entries the fit
   * estimates (opts.cross: 'cover', the default, or 'none'). opts.noise = 'across': `risk` prices the across fit instead.
   */
  function trueMoments(world, opts) {
    const { S, w, params } = world, m = [], p = w.map(() => []), dp = w.map((_, j) => Array.from({ length: S - j }, () => []));
    for (let c = 0; c < NC; c++) for (let l = 0; l < NL; l++) {
      m.push(DV.expected(world, 0, S - 1, c, l) / w[0]);
      for (let j = 0; j < S; j++) {
        const fin = DV.expected(world, j, S - 1, c, l);
        p[j].push(DV.expected(world, j, S - 1 - j, c, l) / fin);
        for (let t = 0; t < S - j; t++) dp[j][t].push((DV.expected(world, j, t, c, l) - (t ? DV.expected(world, j, t - 1, c, l) : 0)) / fin);
      }
    }
    const v = Math.exp(params.levelSd * params.levelSd) - 1, rho = params.noiseRho || 0;
    const Lam = m.map((x, i) => m.map((y, k) => (coverOf(i) === coverOf(k) ? v * x * y : 0)));
    const sigma2 = m.map((x) => params.noise * params.noise * x);
    const Sig = sigma2.map((x, i) => sigma2.map((y, k) => (i === k ? x : coverOf(i) === coverOf(k) ? rho * Math.sqrt(x * y) : 0)));
    const sfac = w.map((x, j) => sfacOf(dp[j], x, p[j]));
    const Sbar = sfac.map((F) => F.map((r, i) => r.map((f, k) => f * Sig[i][k])));
    const cross = (opts && opts.cross) || 'cover', noiseFit = (opts && opts.noise) === 'across' ? 'across' : 'within';
    return { m, Lam, sigma2, Sig, p, dp, w, sfac, Sbar, pi: cohortWeights(w, p), nS: S * (S - 1) / 2, sigCov: sigmaCov(Sig, dp, w, pairList(cross)), pairs: pairList(cross), noiseFit };
  }

  /** Λ̂ = [Σπⱼ(yⱼ − ȳ)(yⱼ − ȳ)ᵀ − Σπⱼ(1 − πⱼ)S̄ⱼ] / Σπⱼ(1 − πⱼ): unbiased given the S̄ⱼ, for any weights π (Σπ = 1). */
  function lamHat(y, Sbar, pi) {
    const ybar = y[0].map((_, k) => sum(y.map((r, j) => pi[j] * r[k]))), c = sum(pi.map((x) => x * (1 - x)));
    const L = zeros(P);
    y.forEach((r, j) => {
      const d = r.map((x, k) => x - ybar[k]);
      for (let a = 0; a < P; a++) for (let b = 0; b < P; b++) L[a][b] += pi[j] * d[a] * d[b] - pi[j] * (1 - pi[j]) * Sbar[j][a][b];
    });
    return L.map((r) => r.map((x) => x / c));
  }

  /** Z for one cohort under a block structure: blockdiag(Λ_b(Λ_b + S̄_b)⁻¹); with `project`, each Λ_b projected to PSD first. */
  function blockZ(Lam, Sb, blocks, project, metric) {
    const Z = zeros(P);
    for (const ix of blocks) {
      let L = sub(Lam, ix);
      if (project) L = ix.length === 1 ? [[Math.max(0, L[0][0])]] : metric === 'noise' ? E.projectPSDNoise(L, sub(Sb, ix)).P : E.projectPSD(L).P;
      const G = L.map((r, a) => r.map((x, b) => x + Sb[ix[a]][ix[b]])), big = Math.max(...G.map((r, a) => r[a]));
      if (!(big > 0)) continue;  // nothing to blend on (a slice without data or noise): Z = 0
      G.forEach((r, a) => { r[a] += 1e-12 * big; });  // a ridge for a block that is only positive semidefinite
      const Zb = mul(L, inv(G));
      ix.forEach((i, a) => ix.forEach((k, b) => { Z[i][k] = Zb[a][b]; }));
    }
    return Z;
  }

  /**
   * Does the noise persist across a month's development months? Per slice, the lag-one correlation of the within-month
   * residuals zₜ = √vₜ(uₜ − ūⱼ) (vₜ = wⱼΔpₜ, ūⱼ the month's volume-weighted mean), pooled over months:
   *   r̂ = ΣⱼΣₜ zₜzₜ₊₁ / ΣⱼΣₜ zₜ²,  and its null mean r₀ and SE from independent increments (eq. (39)'s convention):
   * Cov(zₜ, zₜ') = σ²(δₜₜ' − √(vₜvₜ')/V), so E[Σzₜzₜ₊₁] = −σ²Σ√(vₜvₜ₊₁)/V and E[Σzₜ²] = σ²(n − 1); SE ≈ √(1/#pairs).
   * Returns per slice { r, r0, se, zscore }.
   */
  function persistence(u, dp, w) {
    return Array.from({ length: P }, (_, k) => {
      let num = 0, den = 0, e0 = 0, df = 0, np = 0;
      u.forEach((U, j) => {
        const v = dp[j].map((r) => w[j] * Math.max(r[k], 0)), V = sum(v);
        if (!(V > 0)) return;
        const ub = sum(v.map((x, t) => x * U[t][k])) / V, z = v.map((x, t) => (x > 0 ? Math.sqrt(x) * (U[t][k] - ub) : 0));
        df += v.filter((x) => x > 0).length - 1;
        for (let t = 0; t < z.length; t++) {
          den += z[t] * z[t];
          if (t + 1 < z.length && v[t] > 0 && v[t + 1] > 0) { num += z[t] * z[t + 1]; e0 -= Math.sqrt(v[t] * v[t + 1]) / V; np++; }
        }
      });
      const r = den > 0 ? num / den : 0, r0 = df > 0 ? e0 / df : 0, se = np > 0 ? 1 / Math.sqrt(np) : Infinity;
      return { r, r0, se, zscore: (r - r0) / se };
    });
  }

  /**
   * Noise from the spread across accident months (Finding 85): S̄ⱼ = Σ ∘ sfacⱼ with Σ unknown, the shape sfacⱼ (1/(wⱼpⱼₖ) on the
   * diagonal) kept, the scale fitted with Λ. This is Fay–Herriot with sampling variances known up to a scale (a generalized
   * variance function ψⱼ = s/(wⱼpⱼ)). With eⱼ = yⱼ − ȳ, ȳ = Σπⱼyⱼ, independent cohorts and Gⱼ = Λ + S̄ⱼ:
   *   E[eⱼₐeⱼᵦ] = Λₐᵦ·cⱼ + Σₐᵦ·gⱼ,  cⱼ = 1 − 2πⱼ + Σπₗ²,  gⱼ = (1 − 2πⱼ)sfacⱼₐᵦ + Σπₗ²sfacₗₐᵦ,
   * so per entry a weighted least-squares regression of the cross-products on (cⱼ, gⱼ) is unbiased for (Λₐᵦ, Σₐᵦ) for any fixed
   * weights; the mix of maturities (sfacⱼ from 1/wⱼ to 1/(wⱼpⱼ) with pⱼ small) separates the two. Weights 1/(VⱼₐVⱼᵦ), Vⱼₖ = Λ̃ₖₖcⱼ + Σ̃ₖₖgⱼ
   * (normal fourth moments), refitted twice from Σ̃ = the within estimate, Λ̃ = 0. A variance below the within estimate is
   * raised to it (the within-month noise is a part of the total). Overwrites Sig's entries in `pairs`; Λ̂ follows from `lamHat`.
   * Weakly identified when the noise is small next to Λ and most months are nearly complete (sfacⱼ nearly constant): there the
   * slope's SE reaches 30σ², so use it where the noise persists (`persistence`), not by default.
   * opts.shape = 'power' (with opts.p, the pattern pⱼₖ): the shape gets one parameter per slice, S̄ⱼₖₖ = Σₖₖ·sfacⱼₖₖ·pⱼₖ^γₖ
   * (cross terms pⱼₐ^{γₐ/2}pⱼᵦ^{γᵦ/2}), a log-linear generalized variance function in the maturity (Maples, Bell & Huang 2009
   * use one in the sample size). γₖ is profiled: for each γ the same WLS on (c, g(γ)), γ minimizing the weighted residual sum
   * of squares (grid on [−1, 2], then halving steps), within each reweighting pass. On incurred built from claims the actual
   * noise·wp is a power of p to 1.5% (γ 0.3–0.8; Finding 87); where the default shape is right (γ = 0) and the noise small
   * next to Λ the extra parameter is poorly identified, so use it behind the persistence pretest.
   * Returns { raw, se, within, gamma, sfac } (sfac the fitted shape, sfac0 itself without 'power').
   */
  function acrossNoise(Sig, y, sfac0, pi, pairs, opts) {
    const o = opts || {}, power = o.shape === 'power' && o.p, gam = new Array(P).fill(0);
    let sfac = sfac0;
    const J = y.length, p2 = sum(pi.map((x) => x * x)), cj = pi.map((x) => 1 - 2 * x + p2);
    const gOf = (F, a, b) => { const m = sum(pi.map((x, l) => x * x * F[l][a][b])); return pi.map((x, j) => (1 - 2 * x) * F[j][a][b] + m); };
    const gj = (a, b) => gOf(sfac, a, b);
    const ybar = y[0].map((_, k) => sum(y.map((r, j) => pi[j] * r[k]))), e = y.map((r) => r.map((x, k) => x - ybar[k]));
    const within = Sig.map((r) => r.slice()), lam = new Array(P).fill(0), sig = Sig.map((r, k) => r[k]), raw = sig.slice(), se = new Array(P).fill(Infinity);
    // WLS of the cross-products on (c, g); with weights 1/Var(d) (Var(eₐ²) ≈ 2V², Var(eₐeᵦ) ≈ VₐVᵦ) the slope's SE is √(k·s₁₁/det).
    const reg = (a, b, wt, k, gv) => {
      const g = gv || gj(a, b);
      let s11 = 0, s12 = 0, s22 = 0, t1 = 0, t2 = 0;
      for (let j = 0; j < J; j++) { const d = e[j][a] * e[j][b], o = wt[j]; s11 += o * cj[j] ** 2; s12 += o * cj[j] * g[j]; s22 += o * g[j] ** 2; t1 += o * cj[j] * d; t2 += o * g[j] * d; }
      const det = s11 * s22 - s12 * s12;
      return det > 1e-12 * s11 * s22 ? { L: (s22 * t1 - s12 * t2) / det, S: (s11 * t2 - s12 * t1) / det, se: Math.sqrt(k * s11 / det) } : { L: 0, S: within[a][b], se: Infinity };
    };
    const V = (k) => { const g = gj(k, k); return cj.map((c, j) => Math.max(lam[k], 0) * c + sig[k] * g[j]); };
    // opts.shape = 'power': per slice one more parameter, S̄ⱼₖ = Σₖₖ·sfacⱼₖₖ·pⱼₖ^γₖ (a log-linear GVF in the maturity), γₖ profiled
    // by the weighted residual sum of squares of the cross-products (weights fixed within a pass), on a grid then refined.
    const gamDiag = (k, gk) => sfac0.map((F, j) => F[k][k] * Math.pow(o.p[j][k], gk));
    const regPow = (k, wt, gk) => {
      const Fk = gamDiag(k, gk), m = sum(pi.map((x, l) => x * x * Fk[l])), g = pi.map((x, j) => (1 - 2 * x) * Fk[j] + m), r = reg(k, k, wt, 2, g);
      let rss = 0;
      for (let j = 0; j < J; j++) rss += wt[j] * (e[j][k] * e[j][k] - r.L * cj[j] - r.S * g[j]) ** 2;
      return Object.assign(r, { rss: r.S > 0 && Number.isFinite(r.se) ? rss : Infinity, g });
    };
    const gridG = Array.from({ length: 41 }, (_, i) => -1 + i * 0.075);  // γ ∈ [−1, 2]
        for (let it = 0; it < 3; it++) for (let k = 0; k < P; k++) {
      if (!(within[k][k] > 0)) continue;
      const wt = V(k).map((x) => 1 / (x * x));
      let r;
      if (power) {
        let best = gridG.reduce((bg, gk) => { const t = regPow(k, wt, gk); return t.rss < bg.rss ? Object.assign(t, { gk }) : bg; }, { rss: Infinity, gk: 0 });
        if (Number.isFinite(best.rss)) for (let h = 0.0375; h > 1e-3; h /= 2) for (const gk of [best.gk - h, best.gk + h]) { const t = regPow(k, wt, gk); if (t.rss < best.rss) best = Object.assign(t, { gk }); }
        else best = Object.assign(regPow(k, wt, 0), { gk: 0 });
        gam[k] = best.gk; r = best;
        sfac = sfac0.map((F, j) => F.map((row, a) => row.map((f, b) => f * Math.pow(o.p[j][a], gam[a] / 2) * Math.pow(o.p[j][b], gam[b] / 2))));
      } else r = reg(k, k, wt, 2);
      lam[k] = r.L; raw[k] = r.S; se[k] = r.se; sig[k] = Math.max(r.S, within[k][k]);  // weights need a positive variance
    }
    const final = raw.map((x, k) => (within[k][k] > 0 ? Math.max(x, within[k][k]) : x));
    const Vk = Array.from({ length: P }, (_, k) => V(k));
    for (const [a, b] of pairs) {
      if (a === b) { Sig[a][a] = final[a]; continue; }
      if (!(within[a][a] > 0 && within[b][b] > 0)) continue;
      const r = reg(a, b, Vk[a].map((x, j) => 1 / (x * Vk[b][j])), 1);
      Sig[a][b] = Sig[b][a] = r.S;
    }
    return { raw, se, within: within.map((r, k) => r[k]), gamma: gam, sfac };
  }

  /**
   * The across fit as a linear map of the cross-products (first order: weights fixed at the moments' values, no floor, no PSD
   * projection): σ̂_q = Σⱼ α_qj eⱼₐeⱼᵦ for q = (a, b), α_qj = oⱼ(s₁₁gⱼ − s₁₂cⱼ)/det, the Σ row of `acrossNoise`'s WLS solve, so
   * Σⱼα_qjcⱼ = 0 and Σⱼα_qjgⱼ = 1 (unbiased). Weights oⱼ = 1/(VⱼₐVⱼᵦ), Vⱼₖ = Λₖₖ⁺cⱼ + Σₖₖgⱼₖₖ, from mom's Λ, Σ, sfac, π.
   * Returns α as an array over pairs of arrays over cohorts.
   */
  function acrossAlpha(mom, pairs) {
    const pi = mom.pi, p2 = sum(pi.map((x) => x * x)), cj = pi.map((x) => 1 - 2 * x + p2);
    const gj = (a, b) => { const m = sum(pi.map((x, l) => x * x * mom.sfac[l][a][b])); return pi.map((x, j) => (1 - 2 * x) * mom.sfac[j][a][b] + m); };
    const Vk = Array.from({ length: P }, (_, k) => { const g = gj(k, k); return cj.map((c, j) => Math.max(mom.Lam[k][k], 0) * c + mom.Sig[k][k] * g[j]); });
    return pairs.map(([a, b]) => {
      const g = gj(a, b), o = Vk[a].map((x, j) => 1 / (x * Vk[b][j]));
      let s11 = 0, s12 = 0, s22 = 0;
      cj.forEach((c, j) => { s11 += o[j] * c * c; s12 += o[j] * c * g[j]; s22 += o[j] * g[j] * g[j]; });
      const det = s11 * s22 - s12 * s12;
      return cj.map((c, j) => (det > 0 ? o[j] * (s11 * g[j] - s12 * c) / det : 0));
    });
  }

  /**
   * Second moments of the across fit (normal fourth moments): with Γⱼₖ = Cov(eⱼ, eₖ) = δⱼₖGⱼ − πⱼGⱼ − πₖGₖ + Σπₗ²Gₗ (G the
   * actual Cov yⱼ) and Cov(eⱼₐeⱼᵦ, eₖceₖd) = Γⱼₖ,ₐcΓⱼₖ,ᵦd + Γⱼₖ,ₐdΓⱼₖ,ᵦc,
   *   C_qq' = Cov(σ̂_q, σ̂_q') = Σⱼₖ α_qjα_q'k(…),   κ_q[r][s] = Cov(Aᵣₛ, σ̂_q), A = Σⱼπⱼeⱼeⱼᵀ (the cross-products Λ̂ is built from).
   * κ ≠ 0 is new: the within σ̂ comes from the increments and is independent of A (normal noise), the across σ̂ from the same
   * cohort means as Λ̂. O(J²); fine for a triangle's J.
   */
  function acrossCov(G, pi, pairs, alpha) {
    const J = G.length, nq = pairs.length, C = zeros(nq), kap = pairs.map(() => zeros(P));
    const Gbar = zeros(P);
    G.forEach((Gl, l) => { for (let r = 0; r < P; r++) for (let s = 0; s < P; s++) Gbar[r][s] += pi[l] * pi[l] * Gl[r][s]; });
    const Gm = zeros(P);
    for (let j = 0; j < J; j++) for (let k = 0; k < J; k++) {
      for (let r = 0; r < P; r++) for (let s = 0; s < P; s++) Gm[r][s] = (j === k ? G[j][r][s] : 0) - pi[j] * G[j][r][s] - pi[k] * G[k][r][s] + Gbar[r][s];
      for (let q = 0; q < nq; q++) {
        const [a, b] = pairs[q], aqk = alpha[q][k], aqj = alpha[q][j];
        for (let q2 = 0; q2 < nq; q2++) { const [c, d] = pairs[q2]; C[q][q2] += aqj * alpha[q2][k] * (Gm[a][c] * Gm[b][d] + Gm[a][d] * Gm[b][c]); }
        const w = pi[j] * aqk, K = kap[q];
        if (w !== 0) for (let r = 0; r < P; r++) for (let s = 0; s < P; s++) K[r][s] += w * (Gm[r][a] * Gm[s][b] + Gm[r][b] * Gm[s][a]);
      }
    }
    return { C, kap };
  }

  /**
   * The coupled draw's moments (DV.draw(world, rng, { coupled: true }); Finding 85). Truth: θⱼ = levelⱼ·ψⱼ·m per cover, so
   * Λ = (e^{levelSd² + sevSd²} − 1)·m_c m_cᵀ in a cover's block; the actual noise of the chain-ladder yⱼₖ (true pattern) is
   *   Var(yⱼₖ − θⱼₖ) = e^{sevSd²}(1 + σ²)·FREQ·SEV²·Σ_{d≤n} ΔG_d c_dn² / (wⱼpⱼₖ²),  c_dn = Σ_{b=d..n} ΔF_b/G_b,
   * diagonal (the layers' claims are separate). The across fit converges to the WLS projection of E[eⱼeⱼᵀ] on (cⱼ, gⱼ) with the
   * model's shape sfacⱼ (Σ* = Σⱼα_qjΓⱼⱼ, refitted with its own weights; Λ* = lamHat's limit), which misses the actual shape by
   * the 2–3× trend over maturity. Returns moments for `risk`/`verdict` with the fit's limit (Λ*, Σ*, S̄* = Σ*∘sfac),
   * noiseFit 'across', and `truth` (Λ, actual S̄): `risk` then scores the limit's blend against the truth (err includes the
   * shape bias) and prices the fit around it; `oracle`, the truth as known moments (its joint err is the floor).
   * opts.shape = 'power': the limit of `acrossNoise`'s power shape (γ profiled on the expected cross-products; returns gamma).
   * Its err is the floor to 10% (Finding 87); `risk`'s first-order price is then far too high (γ's estimation not in it, and
   * c and g(γ) nearly collinear).
   */
  function coupledMoments(world, opts) {
    const o = opts || {}, base = trueMoments(world), { S, w, params } = world;
    const sigma = o.sigma === undefined ? 1 : o.sigma, sevSd = o.sevSd === undefined ? params.levelSd : o.sevSd;
    const v = Math.exp(params.levelSd ** 2 + sevSd ** 2) - 1, m = base.m;
    const Lam = m.map((x, i) => m.map((y, k) => (coverOf(i) === coverOf(k) ? v * x * y : 0)));
    const Sbar = w.map((wj, j) => {
      const n = S - 1 - j, d = new Array(P).fill(0);
      for (let k = 0; k < P; k++) {
        const c = coverOf(k), l = k % NL, F = (a) => (a < 0 ? 0 : 1 - Math.exp(-(a + 1) / DV.THETA[c][l])), Gc = (a) => (a < 0 ? 0 : 1 - Math.exp(-(a + 1) / DV.THETA_N[c][l]));
        let s = 0;
        for (let dd = 0; dd <= n; dd++) { let cdn = 0; for (let b = dd; b <= n; b++) cdn += (F(b) - F(b - 1)) / Gc(b); s += (Gc(dd) - Gc(dd - 1)) * cdn * cdn; }
        d[k] = Math.exp(sevSd * sevSd) * (1 + sigma * sigma) * DV.FREQ[c][l] * DV.SEV[c][l] ** 2 * s / (wj * base.p[j][k] ** 2);
      }
      return diagM(d);
    });
    const G = Sbar.map((Sb) => Lam.map((r, a) => r.map((x, b) => x + Sb[a][b])));
    const pi = base.pi, cc = sum(pi.map((x) => x * (1 - x))), pairs = pairList('cover');
    const EA = zeros(P), Ee = G.map((Gj, j) => Gj.map((r, a) => r.map((x, b) => (1 - 2 * pi[j]) * x + sum(G.map((Gl, l) => pi[l] * pi[l] * Gl[a][b])))));
    Ee.forEach((Ej, j) => { for (let a = 0; a < P; a++) for (let b = 0; b < P; b++) EA[a][b] += pi[j] * Ej[a][b]; });
    // The limit: start from the actual noise's mean scale, refit the weights from the limit itself.
    // opts.shape = 'power' (`acrossNoise`'s log-linear GVF): γₖ minimizes the weighted residual sum of squares of E[eⱼₖ²] on
    // (cⱼ, gⱼ(γ)), the population version of the profile.
    const power = o.shape === 'power', gam = new Array(P).fill(0), p2 = sum(pi.map((x) => x * x)), cj = pi.map((x) => 1 - 2 * x + p2);
    const gOfF = (F, k, j) => (1 - 2 * pi[j]) * F[j][k][k] + sum(pi.map((x, l) => x * x * F[l][k][k]));  // acrossNoise's gⱼ, diagonal
    const shaped = () => base.sfac.map((F, j) => F.map((r, a) => r.map((f, b) => f * Math.pow(base.p[j][a], gam[a] / 2) * Math.pow(base.p[j][b], gam[b] / 2))));
    let lim = { Lam, Sig: diagM(Array.from({ length: P }, (_, k) => sum(Sbar.map((Sb, j) => Sb[k][k] / base.sfac[j][k][k])) / Sbar.length)), sfac: base.sfac, pi };
    for (let it = 0; it < 4; it++) {
      if (power) for (let k = 0; k < P; k++) {
        const g0 = gam[k], Vk = cj.map((c, j) => Math.max(lim.Lam[k][k], 0) * c + lim.Sig[k][k] * gOfF(lim.sfac, k, j)), o2 = Vk.map((x) => 1 / (x * x));
        const rss = (gk) => {
          const Fk = base.sfac.map((F, j) => F[k][k] * Math.pow(base.p[j][k], gk)), m2 = sum(pi.map((x, l) => x * x * Fk[l])), g = pi.map((x, j) => (1 - 2 * x) * Fk[j] + m2);
          let s11 = 0, s12 = 0, s22 = 0, t1 = 0, t2 = 0;
          cj.forEach((c, j) => { const d = Ee[j][k][k]; s11 += o2[j] * c * c; s12 += o2[j] * c * g[j]; s22 += o2[j] * g[j] * g[j]; t1 += o2[j] * c * d; t2 += o2[j] * g[j] * d; });
          const det = s11 * s22 - s12 * s12, L = (s22 * t1 - s12 * t2) / det, Sv = (s11 * t2 - s12 * t1) / det;
          return sum(cj.map((c, j) => o2[j] * (Ee[j][k][k] - L * c - Sv * g[j]) ** 2));
        };
        let best = g0, bv = rss(g0);
        for (let i = 0; i <= 40; i++) { const gk = -1 + 0.075 * i, v2 = rss(gk); if (v2 < bv) { bv = v2; best = gk; } }
        for (let h = 0.0375; h > 1e-4; h /= 2) for (const gk of [best - h, best + h]) { const v2 = rss(gk); if (v2 < bv) { bv = v2; best = gk; } }
        gam[k] = best;
      }
      const sf = power ? shaped() : base.sfac;
      const alpha = acrossAlpha(Object.assign({}, lim, { sfac: sf }), pairs), Sig = zeros(P);
      pairs.forEach(([a, b], q) => { Sig[a][b] = Sig[b][a] = sum(alpha[q].map((x, j) => x * Ee[j][a][b])); });
      const Sb = sf.map((F) => F.map((r, a) => r.map((f, b) => f * Sig[a][b])));
      const L = EA.map((r, a) => r.map((x, b) => (x - sum(pi.map((p, j) => p * (1 - p) * Sb[j][a][b]))) / cc));
      lim = { Lam: L, Sig, Sbar: Sb, sfac: sf, pi };
    }
    return Object.assign({}, base, { Lam: E.projectPSD(lim.Lam).P, LamRaw: lim.Lam, Sig: lim.Sig, Sbar: lim.Sbar, sfac: lim.sfac, sigma2: lim.Sig.map((r, k) => r[k]), sigCov: undefined,
      noiseFit: 'across', pairs, gamma: gam, truth: { Lam, Sbar },
      oracle: Object.assign({}, base, { Lam, Sbar, sigma2: Sbar[0].map(() => 0), sigCov: { pairs: [], C: [] }, pairs: [], noiseFit: 'within' }) });
  }

  /**
   * The fit, from the data alone: per slice the chain-ladder pattern (DV.fitPattern; opts.p gives a pattern instead,
   * for tests), yⱼₖ = xⱼₖ/(wⱼpⱼₖ), the Cape-Cod collective m̂ₖ = Σⱼxⱼₖ/Σⱼwⱼpⱼₖ, the noise σ̂ from the increments
   * (cells with Δp > 0, volume vₜₖ = wⱼΔpₜₖ, per-volume increment uₜₖ, own mean ūₖ over the slice's cells):
   *   σ̂ₖₗ = Σⱼ Σₜ √(vₜₖvₜₗ)(uₜₖ − ūₖ)(uₜₗ − ūₗ) / ΣⱼNⱼₖₗ,  Nⱼₖₗ = |C| − Σ_C vₜₗ/Vₗ − Σ_C vₜₖ/Vₖ + R_C²/(VₖVₗ)
   * over the cells C both slices use (Finding 59's per-pair count; nⱼ − 1 on the diagonal, nⱼ − 2 + R²/(VₖVₗ) when all
   * cells are used): unbiased given the pattern. With opts.cross = 'none' only the variances; by default also the
   * covariances of a cover's layers (claims hit several layers at once), each cover's 3 × 3 σ̂ projected to PSD.
   * opts.noise: 'within' (default, the above); 'across', the noise fitted from the spread across accident months (`acrossNoise`),
   * which also sees noise that persists across a month's development months (the coupled draw); 'auto', 'across' when the pooled
   * lag-one persistence of the within-month residuals (`persistence`) has z > 2, else 'within' (Finding 85).
   * opts.shape = 'power': the across noise with a fitted shape over maturity (`acrossNoise`; Finding 87); sfac is then the fitted one.
   * opts.project = 'noise' (opt-in, Finding 200, S250): each block of Λ̂ is projected in units of that cohort's noise. Not the
   * default: better on independent increments, much worse on coupled draws with a fitted noise shape.
   * Then S̄ⱼ = σ̂ ∘ sfacⱼ, π, Λ̂ (raw), and each fit's blended ultimates per volume `est[id][j]`.
   */
  function fit(data, opts) {
    const o = opts || {}, S = data.S, w = data.w, slices = DV.aggregate(data, 'coverLayer', false), cross = o.cross || 'cover';
    const y = w.map(() => []), p = w.map(() => []), m = [], dp = w.map((_, j) => Array.from({ length: S - j }, () => []));
    const u = w.map((_, j) => Array.from({ length: S - j }, () => []));
    slices.forEach((sl, k) => {
      const Pk = o.p ? Array.from({ length: S }, (_, a) => o.p[S - 1 - a][k]) : DV.fitPattern(sl.tri).P;
      let num = 0, den = 0;
      for (let j = 0; j < S; j++) {
        const n = S - j, x = sl.tri[j][n - 1], pj = Pk[n - 1];
        p[j].push(pj); y[j].push(x / (w[j] * pj)); num += x; den += w[j] * pj;
        for (let t = 0; t < n; t++) {
          const d = Pk[t] - (t ? Pk[t - 1] : 0);
          dp[j][t].push(d); u[j][t].push(d > 0 ? (sl.tri[j][t] - (t ? sl.tri[j][t - 1] : 0)) / (w[j] * d) : 0);
        }
      }
      m.push(num / den);
    });
    const persist = persistence(u, dp, w);
    const pairs = pairList(cross), Sig = zeros(P);
    for (const [a, b] of pairs) {
      let q = 0, nn = 0;
      for (let j = 0; j < S; j++) {
        const v = dp[j].map((r) => [w[j] * r[a], w[j] * r[b]]), A = v.map((x) => x[0] > 0), B = v.map((x) => x[1] > 0);
        const Va = sum(v.map((x, t) => (A[t] ? x[0] : 0))), Vb = sum(v.map((x, t) => (B[t] ? x[1] : 0)));
        if (!(Va > 0 && Vb > 0)) continue;
        const ua = sum(v.map((x, t) => (A[t] ? x[0] * u[j][t][a] : 0))) / Va, ub = sum(v.map((x, t) => (B[t] ? x[1] * u[j][t][b] : 0))) / Vb;
        let cnt = 0, sa = 0, sb = 0, R = 0;
        v.forEach((x, t) => {
          if (!(A[t] && B[t])) return;
          const c = Math.sqrt(x[0] * x[1]);
          q += c * (u[j][t][a] - ua) * (u[j][t][b] - ub); cnt++; sa += x[0] / Va; sb += x[1] / Vb; R += c;
        });
        nn += cnt - sa - sb + R * R / (Va * Vb);
      }
      Sig[a][b] = Sig[b][a] = nn > 1e-9 ? q / nn : 0;
    }
    const sigWithin = Sig.map((r) => r.slice()), noise = o.noise || 'within';
    let sfac = w.map((x, j) => sfacOf(dp[j], x, p[j])), pi = cohortWeights(w, p);
    // Pooled persistence: z = Σₖzₖ/√(Σₖₗ ρ̂ₖₗ²) over the slices (ρ̂ the within noise correlations; under independent increments
    // Corr(r̂ₖ, r̂ₗ) ≈ ρₖₗ², products of normals), ≈ N(0, 1) when the noise does not persist.
    const ok = persist.map((x) => Number.isFinite(x.zscore));
    let zsum = 0, zvar = 0;
    for (let a = 0; a < P; a++) {
      if (!ok[a]) continue;
      zsum += persist[a].zscore;
      for (let b = 0; b < P; b++) if (ok[b]) zvar += a === b ? 1 : Sig[a][a] > 0 && Sig[b][b] > 0 ? Sig[a][b] ** 2 / (Sig[a][a] * Sig[b][b]) : 0;
    }
    const persistZ = zvar > 0 ? zsum / Math.sqrt(zvar) : 0;
    const useAcross = noise === 'across' || (noise === 'auto' && persistZ > 2);
    const across = useAcross ? acrossNoise(Sig, y, sfac, pi, pairs, { shape: o.shape, p }) : null;
    if (across) sfac = across.sfac;
    let sigClipped = 0;
    if (cross !== 'none') for (let c = 0; c < NC; c++) {
      const ix = Array.from({ length: NL }, (_, l) => c * NL + l), pr = E.projectPSD(sub(Sig, ix));
      if (pr.clipped) { sigClipped += pr.clipped; ix.forEach((i, a) => ix.forEach((k, b) => { Sig[i][k] = pr.P[a][b]; })); }
    }
    const sigma2 = Sig.map((r, k) => r[k]);
    const Sbar = sfac.map((F) => F.map((r, i) => r.map((f, k) => f * Sig[i][k])));
    const LamRaw = lamHat(y, Sbar, pi), est = {};
    for (const f of FITS) est[f.id] = y.map((yj, j) => { const Z = blockZ(LamRaw, Sbar[j], BLOCKS[f.id], true, o.project); return m.map((x, k) => x + dot(Z[k], yj.map((v, i) => v - m[i]))); });
    est.own = y.map((r) => r.slice()); est.pool = y.map(() => m.slice());
    return { y, p, dp, m, sigma2, Sig, sigWithin, noise, across, persist, persistZ, useAcross, sfac, Sbar, pi, LamRaw, est, cross, nS: S * (S - 1) / 2, clipped: E.projectPSD(LamRaw).clipped, sigClipped };
  }

  /** The fitted moments as `risk` and `verdict` take them (Λ̂ projected to PSD; σ̂'s covariance from the fitted σ̂ and pattern; the across price when the fit used the across noise). */
  function fittedMoments(f, w) {
    const pairs = pairList(f.cross), m = { Lam: E.projectPSD(f.LamRaw).P, Sig: f.Sig, Sbar: f.Sbar, sfac: f.sfac, p: f.p, w, pi: f.pi, sigma2: f.sigma2, nS: f.nS,
      pairs, noiseFit: f.useAcross ? 'across' : 'within' };
    if (!f.useAcross) m.sigCov = sigmaCov(f.Sig, f.dp, w, pairs);
    return m;
  }

  /**
   * Error of the premium aᵀθⱼ (a = 1: the accident month's total ultimate per volume) for one block structure, from
   * moments (true or fitted), volume-weighted over the cohorts. Per cohort i, Gᵢ = Λ + S̄ᵢ, H = blockdiag(G_b⁻¹),
   * Z = blockdiag(Λ_b)H:
   *   err   = aᵀ[(I − Z)Λ(I − Z)ᵀ + ZS̄ᵢZᵀ]a, the error with known moments (joint: the floor; else floor + bias β);
   *   price = E[ωᵀMω], M = HGᵢH, ω = ΔΛ_b u − ΔS̄ᵢ z, u = H S̄ᵢ a, z = H Λ_b a (first order in the estimation errors).
   * ΔΛ = [ΣC_lm d_l d_mᵀ − E] / c with C_lm = π_lδ_lm − π_lπ_m, c = Σπ(1 − π), d_l = y_l − θ̄ (Cov G_l): by Isserlis
   *   between = Σ_lm C_lm² Σ_rr' M_rr' [G_l,rr' · u⁽ʳ⁾ᵀG_m u⁽ʳ'⁾ + (G_l u⁽ʳ'⁾)_r (G_m u⁽ʳ⁾)_r'] / c²,  u⁽ʳ⁾ = u on r's block;
   * with one block and equal G_l, π = 1/J this is Finding 63's (P + 1)q/(J − 1). Noise: S̄ⱼ = σ̂ ∘ sfacⱼ, so an error Δσₐᵦ
   * in an estimated entry moves ΔS̄ᵢ by Δσₐᵦ·sfacᵢₐᵦ and ΔΛ by −Δσₐᵦ·hₐᵦ, hₐᵦ = Σⱼπⱼ(1 − πⱼ)sfacⱼₐᵦ/c; within a block,
   *   ω = −Σ_q Δσ_q φ_q,  φ_q[a] = hₐᵦuᵦ + sfacᵢₐᵦzᵦ (and symmetrically φ_q[b] when a ≠ b),  noise = Σ_qq' Cov(σ̂_q, σ̂_q') φ_qᵀMφ_q',
   * Cov(σ̂) exact given the pattern (`sigmaCov`). With only variances and independent σ̂ₖ²: Σₖ (2σₖ⁴/n_S) gₖ² Mₖₖ,
   * gₖ = hₖuₖ + zₖ/(wᵢpᵢₖ) (moments without `sigCov` use that). Not included: the covariance between σ̂ₐᵦ (a ≠ b) and the
   * cohort means, zero for normal noise unless two correlated slices have non-proportional patterns.
   * Across fit (mom.noiseFit = 'across'; `acrossNoise`): σ̂_q = Σⱼα_qj eⱼₐeⱼᵦ (`acrossAlpha`), so Cov(σ̂) comes from the cohort
   * means (`acrossCov`), and Δσ is correlated with ΔΛ's cross-products: ω = (ΔA)_b u/c − Σ_q Δσ_q φ_q gives
   *   cross = −(2/c) Σ_q v_qᵀMφ_q,  v_q[r] = Σ_{s in r's block} Cov(Aᵣₛ, σ̂_q) u_s  (A = Σπⱼeⱼeⱼᵀ),
   * and price = between + noise + cross (floor at the within σ̂ and the PSD projections not included). With mom.truth
   * ({ Lam, Sbar }, the actual moments; `coupledMoments`) Z comes from mom's (the fit's limit) and err, M = HGH and the
   * Isserlis terms from the truth: a misspecified noise shape shows in err, the price is taken around the limit.
   */
  function risk(mom, fitId, a) {
    const av = a || new Array(P).fill(1), blocks = BLOCKS[fitId], J = mom.w.length, pi = mom.pi, Wall = sum(mom.w);
    const c = sum(pi.map((x) => x * (1 - x))), blockOf = new Array(P);
    blocks.forEach((ix, b) => ix.forEach((k) => { blockOf[k] = b; }));
    const same = (i, k) => blockOf[i] === blockOf[k];
    // The fit's moments (or its limit) give Z; the truth (mom.truth, else the same) gives the actual Cov yⱼ = G.
    const T0 = mom.truth || mom;
    const Gf = mom.Sbar.map((Sb) => mom.Lam.map((r, i) => r.map((x, k) => x + Sb[i][k])));
    const G = T0.Sbar.map((Sb) => T0.Lam.map((r, i) => r.map((x, k) => x + Sb[i][k])));
    const sf = (j, a, b) => (mom.sfac ? mom.sfac[j][a][b] : a === b ? 1 / (mom.w[j] * mom.p[j][a]) : 0);
    const across = mom.noiseFit === 'across';
    const pairs = mom.pairs || (mom.sigCov && mom.sigCov.pairs) || mom.sigma2.map((_, k) => [k, k]);
    let sc, kap = null;
    if (across) { const ac = acrossCov(G, pi, pairs, acrossAlpha(mom, pairs)); sc = { pairs, C: ac.C }; kap = ac.kap; }
    else sc = mom.sigCov || { pairs, C: diagM(mom.sigma2.map((s) => 2 * s * s / mom.nS)) };
    const hq = sc.pairs.map(([a, b]) => sum(pi.map((x, j) => x * (1 - x) * sf(j, a, b))) / c);
    const Lb = mom.Lam.map((r, i) => r.map((x, k) => (same(i, k) ? x : 0)));
    let err = 0, price = 0, between = 0, noise = 0, cross = 0;
    const per = [];
    for (let i = 0; i < J; i++) {
      const Sb = mom.Sbar[i], H = zeros(P);
      for (const ix of blocks) { const Hb = inv(sub(Gf[i], ix)); ix.forEach((r, x) => ix.forEach((k, y) => { H[r][k] = Hb[x][y]; })); }
      // Gf[i] on a block equals Λ_b + S̄_b, so H is blockdiag(G_b⁻¹) whether or not G has cross-block terms.
      const Z = mul(Lb, H), IZ = Z.map((r, x) => r.map((v, y) => (x === y ? 1 : 0) - v));
      const e = mv(tp(IZ), av), f = mv(tp(Z), av);
      const ei = dot(e, mv(T0.Lam, e)) + dot(f, mv(T0.Sbar[i], f));
      const M = mul(mul(H, G[i]), H), Sbd = Sb.map((r, x) => r.map((v, y) => (same(x, y) ? v : 0)));
      const u = mv(H, mv(Sbd, av)), z = mv(H, mv(Lb, av));
      const ub = blocks.map((ix) => u.map((v, k) => (ix.includes(k) ? v : 0)));
      const GU = G.map((Gl) => ub.map((v) => mv(Gl, v)));               // GU[l][b] = G_l u⁽ᵇ⁾
      const SU = GU.map((g) => ub.map((v) => g.map((x) => dot(v, x))));  // SU[m][b][b'] = u⁽ᵇ⁾ᵀG_m u⁽ᵇ'⁾
      // T(l, m) = Σ_rs M_rs [G_l,rs SU_m(b_r, b_s) + GU_l(b_s)_r GU_m(b_r)_s] is bilinear in (l, m), and C_lm² = π_l²π_m²
      // off the diagonal, so Σ_lm C_lm² T(l, m) = T(Ḡ, Ḡ) + Σ_l [π_l²(1 − π_l)² − π_l⁴] T(l, l), Ḡ = Σπ_l²G_l: O(J), not O(J²).
      const T = (Ga, SUb, GUa, GUb) => {
        let t = 0;
        for (let r = 0; r < P; r++) for (let s = 0; s < P; s++) if (M[r][s] !== 0) t += M[r][s] * (Ga[r][s] * SUb[blockOf[r]][blockOf[s]] + GUa[blockOf[s]][r] * GUb[blockOf[r]][s]);
        return t;
      };
      const p2 = pi.map((x) => x * x), wsum = (F) => F[0].map((row, a) => (Array.isArray(row) ? row.map((_, b) => sum(F.map((Fl, l) => p2[l] * Fl[a][b]))) : sum(F.map((Fl, l) => p2[l] * Fl[a]))));
      const Gbar = wsum(G), SUbar = wsum(SU), GUbar = wsum(GU);
      let bi = T(Gbar, SUbar, GUbar, GUbar);
      for (let l = 0; l < J; l++) bi += (p2[l] * (1 - pi[l]) ** 2 - p2[l] * p2[l]) * T(G[l], SU[l], GU[l], GU[l]);
      bi /= c * c;
      let ni = 0, xi = 0;
      const MPhi = sc.pairs.map(([a, b], q) => {
        const phi = new Array(P).fill(0);
        if (!same(a, b)) return null;
        phi[a] += hq[q] * u[b] + sf(i, a, b) * z[b];
        if (a !== b) phi[b] += hq[q] * u[a] + sf(i, a, b) * z[a];
        return [phi, mv(M, phi)];
      });
      for (let q = 0; q < MPhi.length; q++) for (let q2 = 0; q2 < MPhi.length; q2++) if (MPhi[q] && MPhi[q2] && sc.C[q][q2] !== 0) ni += sc.C[q][q2] * dot(MPhi[q][0], MPhi[q2][1]);
      // Across fit: ω = (ΔA)_b u/c − Σ_q Δσ_q φ_q with Δσ built from the same eⱼ as ΔA, so E[ωᵀMω] gains −(2/c)Σ_q v_qᵀMφ_q,
      // v_q[r] = Σ_{s in r's block} κ_q[r][s]u_s.
      if (kap) MPhi.forEach((x, q) => {
        if (!x) return;
        const vq = u.map((_, r) => sum(u.map((us, s) => (same(r, s) ? kap[q][r][s] * us : 0))));
        xi -= 2 / c * dot(vq, x[1]);
      });
      const wt = mom.w[i] / Wall;
      err += wt * ei; between += wt * bi; noise += wt * ni; cross += wt * xi; price += wt * (bi + ni + xi);
      per.push({ err: ei, between: bi, noise: ni, cross: xi });
    }
    return { err, between, noise, cross, price, risk: err + price, per };
  }

  /**
   * The three fits from moments: each fit's risk = err + price, the best, and the break-even counts against split:
   * the price falls like 1/(J − 1) (κ = (J − 1)·price) while the bias β_b = err_split − err_b does not, so fit b beats
   * split once J − 1 > (κ_b − κ_split)/β_b, J*_b = 1 + (κ_b − κ_split)/β_b (Finding 63's rule with split's own price and
   * per-cohort noise; at this triangle's mix of maturities, first order). Infinity when β_b ≤ 0, 1 when κ_b ≤ κ_split.
   */
  function verdict(mom, a) {
    const J = mom.w.length, r = {};
    for (const f of FITS) r[f.id] = risk(mom, f.id, a);
    const best = FITS.map((f) => f.id).reduce((x, y) => (r[y].risk < r[x].risk ? y : x));
    const jstar = (id) => {
      const beta = r.split.err - r[id].err, dk = (J - 1) * (r[id].price - r.split.price);
      if (!(beta > 1e-12 * r.split.err)) return Infinity;
      return dk <= 0 ? 1 : 1 + dk / beta;
    };
    return { J, fits: r, best, Jstar: { joint: jstar('joint'), cover: jstar('cover') }, beta: { joint: r.split.err - r.joint.err, cover: r.split.err - r.cover.err } };
  }

  /** Finding 63's rule (Layers.breakEvenMoments) with per-cohort noise S̄ⱼ: the joint fit against split, Λ and S̄ⱼ given. */
  const quickRule = (mom, a) => LY.breakEvenMoments(mom.Lam, mom.Sbar, mom.w, mom.w.length, null, a, { nS: mom.nS });

  /** The true θⱼ per volume of a draw: the accident month's level shock (per cover) times the collective. */
  const theta = (data, m) => data.level.map((lv) => m.map((x, k) => lv[Math.floor(k / NL)] * x));

  /**
   * n draws: per fit the volume-weighted mean squared error of aᵀ(ûⱼ − θⱼ) per volume, and its SE; `own` = chain ladder,
   * `pool` = Cape Cod. opts.draw goes to DV.draw (e.g. { coupled: true }: θ is then the frequency × severity shock times
   * the collective), opts.fit to `fit` (e.g. { cross: 'none' }).
   */
  function simulate(world, n, seed, a, opts) {
    const o = opts || {}, dopt = Object.assign({ counts: false }, o.draw || {});
    const r = E.rng(seed), mom = trueMoments(world), av = a || new Array(P).fill(1), Wall = sum(world.w), ids = FITS.map((f) => f.id).concat(['own', 'pool']);
    const acc = {}; ids.forEach((id) => { acc[id] = { s: 0, ss: 0 }; });
    let clipped = 0;
    for (let d = 0; d < n; d++) {
      const data = DV.draw(world, r, dopt), f = fit(data, o.fit), th = theta(data, mom.m);
      clipped += f.clipped / n;
      for (const id of ids) {
        const e = sum(f.est[id].map((u, j) => world.w[j] * dot(av, u.map((x, k) => x - th[j][k])) ** 2)) / Wall;
        acc[id].s += e; acc[id].ss += e * e;
      }
    }
    const out = { clipped };
    for (const id of ids) { const mm = acc[id].s / n; out[id] = { mse: mm, se: Math.sqrt(Math.max(acc[id].ss / n - mm * mm, 0) / n) }; }
    return out;
  }

  /** The verdict across level spreads (all else as in `params`): where the best fit changes. */
  function sweep(params, sds, a, cross) {
    return sds.map((sd) => {
      const v = verdict(trueMoments(DV.makeWorld(Object.assign({}, params, { levelSd: sd })), cross ? { cross } : undefined), a);
      return { levelSd: sd, best: v.best, Jstar: v.Jstar, risk: Object.fromEntries(FITS.map((f) => [f.id, v.fits[f.id].risk])), floor: v.fits.joint.err };
    });
  }

  return { P, FITS, BLOCKS, pairList, sfacOf, sigmaCov, persistence, acrossNoise, acrossAlpha, acrossCov, coupledMoments, trueMoments, cohortWeights, lamHat, blockZ, fit, fittedMoments, risk, verdict, quickRule, theta, simulate, sweep };
});
