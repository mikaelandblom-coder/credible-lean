/*
 * Fit each slice alone, or jointly? The Development world's 9 cover × layer slices (Finding 83).
 *
 * The chain-ladder ultimate of a slice is a Bühlmann–Straub cohort mean whose "years" are development months:
 * increment t of accident month j, divided by wⱼ·Δpₜ (volume times the pattern's increment), estimates the
 * month's ultimate per unit of volume θⱼₖ, with noise σₖ²/(wⱼΔpₜ); the weighted mean of these over the months seen
 * is x/(wⱼ pⱼ), the chain ladder. So per accident month (cohort) the 9 chain-ladder ultimates per volume yⱼ have
 *   E[yⱼ | θⱼ] = θⱼ,  Cov(yⱼ | θⱼ) = S̄ⱼ = diag(σₖ²/(wⱼ pⱼₖ)),  Cov θⱼ = Λ,
 * the multivariate Bühlmann–Straub model with per-cohort noise (multivariate Fay–Herriot with known sampling
 * covariances). The noise is pooled within cohorts (σ̂ₖ² over Σⱼ(nⱼ − 1) degrees of freedom), Λ across cohorts:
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

  /**
   * The true moments per unit of volume. Collective m (expected ultimate per volume per slice), Λ (a cover's layers
   * share its level shock: Λ = (e^{levelSd²} − 1)·m_c m_cᵀ in the cover's block, 0 across covers), σₖ² = noise²·mₖ
   * (an increment's variance is noise²·rate·volume·ΔF), true pattern pⱼₖ, S̄ⱼ = diag(σₖ²/(wⱼpⱼₖ)), n_S = S(S − 1)/2.
   */
  function trueMoments(world) {
    const { S, w, params } = world, m = [], p = w.map(() => []);
    for (let c = 0; c < NC; c++) for (let l = 0; l < NL; l++) {
      m.push(DV.expected(world, 0, S - 1, c, l) / w[0]);
      for (let j = 0; j < S; j++) p[j].push(DV.expected(world, j, S - 1 - j, c, l) / DV.expected(world, j, S - 1, c, l));
    }
    const v = Math.exp(params.levelSd * params.levelSd) - 1, cov = (k) => Math.floor(k / NL);
    const Lam = m.map((x, i) => m.map((y, k) => (cov(i) === cov(k) ? v * x * y : 0)));
    const sigma2 = m.map((x) => params.noise * params.noise * x);
    const Sbar = w.map((x, j) => diagM(sigma2.map((s, k) => s / (x * p[j][k]))));
    return { m, Lam, sigma2, p, w, Sbar, pi: cohortWeights(w, p), nS: S * (S - 1) / 2 };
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
  function blockZ(Lam, Sb, blocks, project) {
    const Z = zeros(P);
    for (const ix of blocks) {
      let L = sub(Lam, ix);
      if (project) L = ix.length === 1 ? [[Math.max(0, L[0][0])]] : E.projectPSD(L).P;
      const G = L.map((r, a) => r.map((x, b) => x + Sb[ix[a]][ix[b]]));
      const Zb = mul(L, inv(G));
      ix.forEach((i, a) => ix.forEach((k, b) => { Z[i][k] = Zb[a][b]; }));
    }
    return Z;
  }

  /**
   * The fit, from the data alone: per slice the chain-ladder pattern (DV.fitPattern; opts.p gives a pattern instead,
   * for tests), yⱼₖ = xⱼₖ/(wⱼpⱼₖ), the Cape-Cod collective m̂ₖ = Σⱼxⱼₖ/Σⱼwⱼpⱼₖ, σ̂ₖ² from the increments
   * (cells with Δp > 0, weight wⱼΔpₜ), S̄ⱼ, π, Λ̂ (raw), and each fit's blended ultimates per volume `est[id][j]`.
   */
  function fit(data, opts) {
    const o = opts || {}, S = data.S, w = data.w, slices = DV.aggregate(data, 'coverLayer', false);
    const y = w.map(() => []), p = w.map(() => []), m = [], sigma2 = [];
    slices.forEach((sl, k) => {
      const Pk = o.p ? Array.from({ length: S }, (_, a) => o.p[S - 1 - a][k]) : DV.fitPattern(sl.tri).P;
      let num = 0, den = 0, ss = 0, df = 0;
      for (let j = 0; j < S; j++) {
        const n = S - j, x = sl.tri[j][n - 1], pj = Pk[n - 1];
        p[j].push(pj); y[j].push(x / (w[j] * pj)); num += x; den += w[j] * pj;
        const cells = [];
        for (let t = 0; t < n; t++) { const dp = Pk[t] - (t ? Pk[t - 1] : 0); if (dp > 0) cells.push([w[j] * dp, (sl.tri[j][t] - (t ? sl.tri[j][t - 1] : 0)) / (w[j] * dp)]); }
        if (cells.length < 2) continue;
        const V = sum(cells.map((q) => q[0])), mean = sum(cells.map((q) => q[0] * q[1])) / V;
        ss += sum(cells.map(([v, u]) => v * (u - mean) ** 2)); df += cells.length - 1;
      }
      m.push(num / den); sigma2.push(df > 0 ? ss / df : 0);
    });
    const Sbar = w.map((x, j) => diagM(sigma2.map((s, k) => s / (x * p[j][k])))), pi = cohortWeights(w, p);
    const LamRaw = lamHat(y, Sbar, pi), est = {};
    for (const f of FITS) est[f.id] = y.map((yj, j) => { const Z = blockZ(LamRaw, Sbar[j], BLOCKS[f.id], true); return m.map((x, k) => x + dot(Z[k], yj.map((u, i) => u - m[i]))); });
    est.own = y.map((r) => r.slice()); est.pool = y.map(() => m.slice());
    return { y, p, m, sigma2, Sbar, pi, LamRaw, est, nS: S * (S - 1) / 2, clipped: E.projectPSD(LamRaw).clipped };
  }

  /**
   * Error of the premium aᵀθⱼ (a = 1: the accident month's total ultimate per volume) for one block structure, from
   * moments (true or fitted), volume-weighted over the cohorts. Per cohort i, Gᵢ = Λ + S̄ᵢ, H = blockdiag(G_b⁻¹),
   * Z = blockdiag(Λ_b)H:
   *   err   = aᵀ[(I − Z)Λ(I − Z)ᵀ + ZS̄ᵢZᵀ]a, the error with known moments (joint: the floor; else floor + bias β);
   *   price = E[ωᵀMω], M = HGᵢH, ω = ΔΛ_b u − ΔS̄ᵢ z, u = H S̄ᵢ a, z = H Λ_b a (first order in the estimation errors).
   * ΔΛ = [ΣC_lm d_l d_mᵀ − E] / c with C_lm = π_lδ_lm − π_lπ_m, c = Σπ(1 − π), d_l = y_l − θ̄ (Cov G_l): by Isserlis
   *   between = Σ_lm C_lm² Σ_rr' M_rr' [G_l,rr' · u⁽ʳ⁾ᵀG_m u⁽ʳ'⁾ + (G_l u⁽ʳ'⁾)_r (G_m u⁽ʳ⁾)_r'] / c²,  u⁽ʳ⁾ = u on r's block;
   * with one block and equal G_l, π = 1/J this is Finding 63's (P + 1)q/(J − 1). Noise: σ̂ₖ² independent, Var 2σₖ⁴/n_S;
   *   noise = Σₖ (2σₖ⁴/n_S) gₖ² Mₖₖ,  gₖ = hₖuₖ + zₖ/(wᵢpᵢₖ),  hₖ = Σⱼπⱼ(1 − πⱼ)/(c wⱼpⱼₖ).
   */
  function risk(mom, fitId, a) {
    const av = a || new Array(P).fill(1), blocks = BLOCKS[fitId], J = mom.w.length, pi = mom.pi, Wall = sum(mom.w);
    const c = sum(pi.map((x) => x * (1 - x))), blockOf = new Array(P);
    blocks.forEach((ix, b) => ix.forEach((k) => { blockOf[k] = b; }));
    const same = (i, k) => blockOf[i] === blockOf[k];
    const G = mom.Sbar.map((Sb) => mom.Lam.map((r, i) => r.map((x, k) => x + Sb[i][k])));
    const h = mom.sigma2.map((_, k) => sum(pi.map((x, j) => x * (1 - x) / (c * mom.w[j] * mom.p[j][k]))));
    const Lb = mom.Lam.map((r, i) => r.map((x, k) => (same(i, k) ? x : 0)));
    let err = 0, price = 0, between = 0, noise = 0;
    const per = [];
    for (let i = 0; i < J; i++) {
      const Sb = mom.Sbar[i], H = zeros(P);
      for (const ix of blocks) { const Hb = inv(sub(G[i], ix)); ix.forEach((r, x) => ix.forEach((k, y) => { H[r][k] = Hb[x][y]; })); }
      // G[i] on a block equals Λ_b + S̄_b, so H is blockdiag(G_b⁻¹) whether or not G has cross-block terms.
      const Z = mul(Lb, H), IZ = Z.map((r, x) => r.map((v, y) => (x === y ? 1 : 0) - v));
      const e = mv(tp(IZ), av), f = mv(tp(Z), av);
      const ei = dot(e, mv(mom.Lam, e)) + dot(f, mv(Sb, f));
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
      let ni = 0;
      for (let k = 0; k < P; k++) { const g = h[k] * u[k] + z[k] / (mom.w[i] * mom.p[i][k]); ni += 2 * mom.sigma2[k] ** 2 / mom.nS * g * g * M[k][k]; }
      const wt = mom.w[i] / Wall;
      err += wt * ei; between += wt * bi; noise += wt * ni; price += wt * (bi + ni);
      per.push({ err: ei, between: bi, noise: ni });
    }
    return { err, between, noise, price, risk: err + price, per };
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

  /** n draws: per fit the volume-weighted mean squared error of aᵀ(ûⱼ − θⱼ) per volume, and its SE; `own` = chain ladder, `pool` = Cape Cod. */
  function simulate(world, n, seed, a) {
    const r = E.rng(seed), mom = trueMoments(world), av = a || new Array(P).fill(1), Wall = sum(world.w), ids = FITS.map((f) => f.id).concat(['own', 'pool']);
    const acc = {}; ids.forEach((id) => { acc[id] = { s: 0, ss: 0 }; });
    let clipped = 0;
    for (let d = 0; d < n; d++) {
      const data = DV.draw(world, r, { counts: false }), f = fit(data), th = theta(data, mom.m);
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
  function sweep(params, sds, a) {
    return sds.map((sd) => {
      const v = verdict(trueMoments(DV.makeWorld(Object.assign({}, params, { levelSd: sd }))), a);
      return { levelSd: sd, best: v.best, Jstar: v.Jstar, risk: Object.fromEntries(FITS.map((f) => [f.id, v.fits[f.id].risk])), floor: v.fits.joint.err };
    });
  }

  return { P, FITS, BLOCKS, trueMoments, cohortWeights, lamHat, blockZ, fit, risk, verdict, quickRule, theta, simulate, sweep };
});
