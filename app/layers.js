/*
 * Claim-size layers and bands (Findings 52–54; studies/runs/lgpif-layers.js is the real-data reference, S93).
 *
 * One file, run by the page and by the tests under Node (app/layers.test.js). Uses engine.js for the
 * random generator and small linear algebra. Kept apart as in engine.js (PLAN.md §1, principle 1):
 *   world — makeWorld(params), exact(world), draw(world, r): the truth and one data set;
 *   fit   — fit(data): gets { cuts, w, N, L } (volumes, claim counts and losses per size band) and nothing else;
 *   floor — floors(world): the four blends with the true moments (known collective), exact.
 *
 * A cohort j (an entity, a risk) has a frequency level Aⱼ and a severity level Bⱼ (gamma, mean 1, CVs cvF and
 * cvS). In a cell of volume w its claims of size band b = [c_b, c_{b+1}) number N_b ~ Poisson(λAⱼ w p_b G_b),
 * p_b = P(Y ∈ band b) for a Lomax claim with scale θBⱼ and tail index α, sizes drawn in the band. The count
 * shock G (mean 1) is: none (Poisson counts, equidispersed); shared by the bands (one G per cell, Var G =
 * d/(λAw): one claim stream with dispersion 1 + d, Finding 53); or one per band (Var G_b = d/(λAw p_b): each
 * band's count has dispersion 1 + d, independent across bands, Finding 54). Layers are cut at the same bounds:
 * layer a of a claim y is min((y − c_a)⁺, c_{a+1} − c_a). The target is a cohort's total pure premium λAⱼE[Y].
 *
 * Zero-inflated policies (pi > 0; Finding 72's fix, S119): the volume is a number of policies (rounded), each claim-free
 * for good with probability π, else with Poisson(λAⱼ/(1 − π)) claims of independent Lomax sizes (the count shock is
 * ignored). The rate per policy stays λAⱼ, its variance per policy is λAⱼ + (λAⱼ)²π/(1 − π) (a shared shock with
 * d = λAⱼπ/(1 − π)), and the table gains Z, the claim-free policies per cell: the second frequency statistic.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) module.exports = factory(require('./engine.js'));
  else root.Layers = factory(root.Engine);
})(typeof self !== 'undefined' ? self : this, function (E) {
  'use strict';

  const sum = (a) => a.reduce((s, x) => s + x, 0);
  const zeros = (n, m = n) => Array.from({ length: n }, () => new Array(m).fill(0));
  const eye = (n) => zeros(n).map((r, i) => r.map((_, k) => (i === k ? 1 : 0)));
  const add = (A, B, s = 1) => A.map((r, i) => r.map((x, k) => x + s * B[i][k]));
  const scale = (A, s) => A.map((r) => r.map((x) => x * s));
  const mul = (A, B) => A.map((r) => B[0].map((_, k) => sum(r.map((x, i) => x * B[i][k]))));
  const mv = (A, v) => A.map((r) => sum(r.map((x, i) => x * v[i])));
  const tr = (A) => A[0].map((_, k) => A.map((r) => r[k]));
  const outer = (a, b) => a.map((x) => b.map((y) => x * y));
  const q1 = (A) => sum(A.map(sum)); // 1ᵀA1
  /** A⁻¹ column by column (E.solve; the matrices here are 3 × 3). */
  const inv = (A) => tr(A.map((_, k) => E.solve(A, A.map((__, i) => (i === k ? 1 : 0)))));

  /** Lean declarations the page links to (a Node test checks that each is proved). */
  const LEAN = {
    matrixSplit: 'Layers.matrix_le_split', matrixUnsplit: 'Layers.matrix_le_unsplit',
    splitEx: 'Layers.split_lt_unsplit_example', unsplitEx: 'Layers.unsplit_lt_split_example', diagonal: 'Layers.bestZ_diagonal',
    csum: 'LayerMoments.covariance_csum', disjoint: 'LayerMoments.covariance_csum_disjoint',
    equi: 'LayerMoments.bestZ_bands_of_equidispersed', streams: 'LayerMoments.covariance_csum_streams',
    price: 'Layers.integral_plugInPrice_closed', excess: 'Layers.diagonal_excess_pos',
    purePremium: 'FreqSev.mse_purePremium', splitTotals: 'FreqSev.split_le_affine_of_condExp_affine',
  };

  const DEFAULTS = {
    J: 30,           // cohorts (entities)
    T: 5,            // years
    volume: 100,     // volume per year, middle cohort (e.g. $M of coverage)
    spread: 1.0,     // how unequal the volumes are (log scale)
    lambda: 0.2,     // claims per unit of volume, at A = 1
    alpha: 2.5,      // Lomax tail index (> 2: finite variance)
    theta: 10,       // Lomax scale at B = 1 (mean claim θ/(α − 1))
    cuts: [20, 100], // band and layer bounds, given (choosing them from the data is open: PLAN)
    cvF: 0.3,        // spread of the cohorts' frequency levels A
    cvS: 0.3,        // spread of the cohorts' severity levels B
    shock: 'none',   // count shock: 'none' (Poisson), 'shared' (one per cell), 'band' (one per band and cell)
    disp: 1.5,       // d: the shock's overdispersion, Var N = (1 + d) E N for the stream it acts on
    nLevels: 20000,  // cohorts drawn (fixed seed) to compute the true moments Λ, S̄
    pi: 0,           // zero inflation: > 0 draws per policy (volume = policies) with this share claim-free for good
  };

  /** A preset world where the second frequency statistic pays (S119's region: π 0.9, rate 2 per claiming policy, CV 3). */
  const ZI_WORLD = { pi: 0.9, lambda: 0.2, cvF: 3, cvS: 1, volume: 8, spread: 0, J: 200 };

  /** Effective shared-shock overdispersion d of a cohort with frequency level A (zero inflation, or the shock). */
  const dShared = (p, A) => (p.pi > 0 ? p.lambda * A * p.pi / (1 - p.pi) : p.shock === 'shared' ? p.disp : 0);

  /** Inverse normal CDF by bisection on erf (the volumes only). */
  function qnorm(p) {
    const erf = (x) => { const t = 1 / (1 + 0.3275911 * Math.abs(x)), y = 1 - t * (0.254829592 + t * (-0.284496736 + t * (1.421413741 + t * (-1.453152027 + t * 1.061405429)))) * Math.exp(-x * x); return x >= 0 ? y : -y; };
    let lo = -8, hi = 8;
    for (let i = 0; i < 80; i++) { const m = (lo + hi) / 2; if (0.5 * (1 + erf(m / Math.SQRT2)) < p) lo = m; else hi = m; }
    return (lo + hi) / 2;
  }

  /** Gamma multiplier with mean 1 and coefficient of variation cv (1 when cv = 0). */
  const gammaMean1 = (r, cv) => (cv > 0 ? r.gamma(1 / (cv * cv)) * cv * cv : 1);

  /**
   * Per band b of a Lomax claim with scale s and tail α: p_b = P(Y ∈ b), m1_b = E[Y; b], m2_b = E[Y²; b]
   * (closed forms: E[Yᵏ; Y ≤ u] by E.lomaxTruncated, the top band as the full moment minus the rest).
   */
  function bandStats(alpha, s, cuts) {
    const b = [0, ...cuts], full = E.lomaxMoments(alpha);
    const cdf = (u) => 1 - Math.pow(1 + u / s, -alpha);
    const T = (u) => { const t = E.lomaxTruncated(alpha, u / s); return [s * t.a1, s * s * t.a2]; };
    const out = [];
    for (let k = 0; k < b.length; k++) {
      const lo = b[k], hi = k + 1 < b.length ? b[k + 1] : Infinity, tl = lo > 0 ? T(lo) : [0, 0];
      const th = hi < Infinity ? T(hi) : [s * full.m1, s * s * full.m2];
      out.push({ lo, hi, p: (hi < Infinity ? cdf(hi) : 1) - cdf(lo), m1: th[0] - tl[0], m2: th[1] - tl[1] });
    }
    return out;
  }

  /**
   * The coordinates as affine maps on each band: a claim y in band b gives the vector α_b + β_b·y.
   * Bands: α = 0, β = e_b (the claim's size in its own band). Layers: full width hₐ in every layer below b,
   * y − c_b in layer b, 0 above.
   */
  function affine(cuts, coords) {
    const P = cuts.length + 1, b = [0, ...cuts];
    return Array.from({ length: P }, (_, k) => {
      const al = new Array(P).fill(0), be = new Array(P).fill(0);
      be[k] = 1;
      if (coords === 'layers') { for (let a = 0; a < k; a++) al[a] = b[a + 1] - b[a]; al[k] = -b[k]; }
      return { al, be };
    });
  }

  /**
   * A cohort's moments per unit of volume, given its levels (A, B), in coordinates 'layers' or 'bands':
   * m = λA Σ_b E[g; b] (the level vector) and the within-cell noise S with Var(X̄) = S/w:
   *   S = λA (E[ggᵀ] + d·C),  C = 0 (no shock), E g E gᵀ (shared: LayerMoments.covariance_csum),
   *   Σ_b E[g; b]E[g; b]ᵀ/p_b (one per band: LayerMoments.covariance_csum_streams, a sum of independent streams).
   */
  function cohortMoments(p, A, B, coords, stats) {
    const st = stats || bandStats(p.alpha, p.theta * B, p.cuts), af = affine(p.cuts, coords), P = st.length;
    const Eg = new Array(P).fill(0), Egg = zeros(P), C = zeros(P), parts = [];
    st.forEach((s, k) => {
      const { al, be } = af[k];
      const e = al.map((x, i) => x * s.p + be[i] * s.m1);
      const m = add(add(scale(outer(al, al), s.p), scale(add(outer(al, be), outer(be, al)), s.m1)), scale(outer(be, be), s.m2));
      e.forEach((x, i) => { Eg[i] += x; });
      for (let i = 0; i < P; i++) for (let j = 0; j < P; j++) Egg[i][j] += m[i][j];
      parts.push({ e, p: s.p });
    });
    const zi = p.pi > 0, la = p.lambda * A, d = zi || p.shock === 'shared' ? dShared(p, A) : p.shock === 'band' ? p.disp : 0;
    if (zi || p.shock === 'shared') { const o = outer(Eg, Eg); for (let i = 0; i < P; i++) for (let j = 0; j < P; j++) C[i][j] = o[i][j]; }
    else if (p.shock === 'band') parts.forEach(({ e, p: pb }) => { if (pb > 0) { const o = outer(e, e); for (let i = 0; i < P; i++) for (let j = 0; j < P; j++) C[i][j] += o[i][j] / pb; } });
    return { m: Eg.map((x) => la * x), S: add(Egg, C, d).map((r) => r.map((x) => la * x)), st };
  }

  /** Band claim counts per unit of volume: mean λA p_b and within covariance (dispersion and cross terms). */
  function countMoments(p, A, B, stats) {
    const st = stats || bandStats(p.alpha, p.theta * B, p.cuts), la = p.lambda * A, zi = p.pi > 0;
    const sh = zi || p.shock === 'shared' ? dShared(p, A) : 0, bd = !zi && p.shock === 'band' ? p.disp : 0;
    const f = st.map((s) => la * s.p);
    const S = f.map((fa, a) => f.map((fb, b) => (a === b ? fa : 0) + sh * la * st[a].p * st[b].p + (a === b ? bd * fa : 0)));
    return { f, S };
  }

  function makeWorld(params) {
    const p = Object.assign({}, DEFAULTS, params || {});
    p.cuts = p.cuts.slice();
    const size = Array.from({ length: p.J }, (_, j) => {
      const x = p.volume * Math.exp(p.spread * qnorm((j + 0.5) / p.J));
      return p.pi > 0 ? Math.max(1, Math.round(x)) : x; // zero inflation: the volume counts policies
    });
    const w = size.map((x) => new Array(p.T).fill(x));
    return { params: p, J: p.J, T: p.T, w, P: p.cuts.length + 1 };
  }

  /**
   * The true moments, per coordinates: collective μ, level covariance Λ = Cov(m(A, B)), mean noise S̄ = E S(A, B),
   * and the same for the band counts. Expectations over the levels by nLevels draws with a fixed seed (the only
   * numerical step; the within-cohort moments are closed forms). Reads the truth: the floor's input, never a fit's.
   */
  function exact(world) {
    const p = world.params, r = E.rng(987654), P = world.P, n = p.nLevels;
    const acc = {};
    for (const c of ['layers', 'bands', 'counts']) acc[c] = { m: new Array(P).fill(0), mm: zeros(P), S: zeros(P) };
    for (let i = 0; i < n; i++) {
      const A = gammaMean1(r, p.cvF), B = gammaMean1(r, p.cvS), st = bandStats(p.alpha, p.theta * B, p.cuts);
      for (const c of ['layers', 'bands']) {
        const cm = cohortMoments(p, A, B, c, st), a = acc[c];
        cm.m.forEach((x, k) => { a.m[k] += x / n; cm.m.forEach((y, l) => { a.mm[k][l] += x * y / n; a.S[k][l] += cm.S[k][l] / n; }); });
      }
      const ct = countMoments(p, A, B, st), a = acc.counts;
      ct.f.forEach((x, k) => { a.m[k] += x / n; ct.f.forEach((y, l) => { a.mm[k][l] += x * y / n; a.S[k][l] += ct.S[k][l] / n; }); });
    }
    const out = {};
    for (const c in acc) { const a = acc[c]; out[c] = { mu: a.m, Lam: add(a.mm, outer(a.m, a.m), -1), S: a.S }; }
    return out;
  }

  /** Lomax claim with scale s drawn in [lo, hi) by its inverse distribution function. */
  function drawInBand(r, alpha, s, lo, hi) {
    const F = (u) => 1 - Math.pow(1 + u / s, -alpha);
    const a = F(lo), b = hi < Infinity ? F(hi) : 1, u = a + (b - a) * r();
    return s * (Math.pow(1 - u, -1 / alpha) - 1);
  }

  /** One cell: claim counts and losses per band (and Z, the claim-free policies, under zero inflation). */
  function drawCell(p, A, B, w, r) {
    if (p.pi > 0) return drawPolicies(p, A, B, w, r);
    const st = bandStats(p.alpha, p.theta * B, p.cuts), la = p.lambda * A * w, d = p.disp;
    const shared = p.shock === 'shared' ? r.gamma(la / d) * d / la : 1;
    const N = [], L = [];
    st.forEach((s) => {
      const mean = la * s.p, G = p.shock === 'band' ? (mean > 0 ? r.gamma(mean / d) * d / mean : 1) : shared;
      const n = mean > 0 ? r.poisson(mean * G) : 0;
      let x = 0;
      for (let i = 0; i < n; i++) x += drawInBand(r, p.alpha, p.theta * B, s.lo, s.hi);
      N.push(n); L.push(x);
    });
    return { N, L };
  }

  /** One cell of w zero-inflated policies: claims sorted into bands by size; Z counts the claim-free policies. */
  function drawPolicies(p, A, B, w, r) {
    const P = p.cuts.length + 1, N = new Array(P).fill(0), L = new Array(P).fill(0), rate = p.lambda * A / (1 - p.pi);
    let Z = 0;
    for (let i = 0; i < w; i++) {
      const n = r() < p.pi ? 0 : r.poisson(rate);
      if (n === 0) { Z++; continue; }
      for (let c = 0; c < n; c++) {
        const y = drawInBand(r, p.alpha, p.theta * B, 0, Infinity);
        let b = 0; while (b < p.cuts.length && y >= p.cuts[b]) b++;
        N[b]++; L[b] += y;
      }
    }
    return { N, L, Z };
  }

  /** One data set: levels (A, B), the true total pure premium per cohort, and the table { cuts, w, N, L }. */
  function draw(world, r) {
    const p = world.params, A = [], B = [], level = [], N = [], L = [], Z = [];
    for (let j = 0; j < world.J; j++) {
      A.push(gammaMean1(r, p.cvF)); B.push(gammaMean1(r, p.cvS));
      level.push(p.lambda * A[j] * p.theta * B[j] * E.lomaxMoments(p.alpha).m1);
      const nj = [], lj = [], zj = [];
      for (let t = 0; t < world.T; t++) { const c = drawCell(p, A[j], B[j], world.w[j][t], r); nj.push(c.N); lj.push(c.L); zj.push(c.Z); }
      N.push(nj); L.push(lj); Z.push(zj);
    }
    const data = { cuts: p.cuts.slice(), w: world.w.map((x) => x.slice()), N, L };
    if (p.pi > 0) data.Z = Z;
    return { A, B, level, data: Object.freeze(data) };
  }

  /** A cell's layer losses from its band counts and losses: layer a = Σ_{b>a} N_b hₐ + (L_a − N_a c_a). */
  function layerLosses(cuts, N, L) {
    const b = [0, ...cuts], P = N.length;
    return Array.from({ length: P }, (_, a) => {
      let x = L[a] - N[a] * b[a];
      for (let k = a + 1; k < P; k++) x += N[k] * (b[a + 1] - b[a]);
      return x;
    });
  }

  // ---------------------------------------------------------------- the fit (data only)

  /**
   * Multidimensional Bühlmann–Straub (B&G 2005 ch. 7), as in studies/runs/lgpif-layers.js: Ŝ the within-cohort
   * covariance pooled by degrees of freedom, Λ̂ the between-cohort moment estimator (raw, and projected to PSD),
   * collective = the volume-weighted mean. X[j][t] are vectors per unit of volume, v[j][t] the volumes.
   */
  function mbs(X, v, o) {
    const P = X[0][0].length, Jn = X.length, wt = v.map(sum), W = sum(wt);
    const mean = X.map((r, j) => r[0].map((_, k) => sum(r.map((x, t) => v[j][t] * x[k])) / wt[j]));
    let S = zeros(P), df = 0;
    X.forEach((r, j) => { df += r.length - 1; r.forEach((x, t) => { const d = x.map((y, k) => y - mean[j][k]);
      for (let a = 0; a < P; a++) for (let b = 0; b < P; b++) S[a][b] += v[j][t] * d[a] * d[b]; }); });
    S = scale(S, 1 / df);
    const mu = new Array(P).fill(0);
    mean.forEach((m, j) => m.forEach((x, k) => { mu[k] += wt[j] * x / W; }));
    let Bm = zeros(P);
    mean.forEach((m, j) => { const d = m.map((x, k) => x - mu[k]);
      for (let a = 0; a < P; a++) for (let b = 0; b < P; b++) Bm[a][b] += wt[j] / W * d[a] * d[b]; });
    const c = (Jn - 1) / Jn / sum(wt.map((x) => x / W * (1 - x / W)));
    const LamRaw = scale(add(scale(Bm, Jn / (Jn - 1)), scale(S, Jn / W), -1), c);
    // opts.project 'noise' (opt-in): in units of the noise S instead of the Frobenius norm (Finding 200)
    const pr = o && o.project === 'noise' ? E.projectPSDNoise(LamRaw, S) : E.projectPSD(LamRaw);
    return { mean, mu, wt, S, LamRaw, Lam: pr.P, clipped: pr.clipped, dfT: df / Jn + 1 };
  }

  /** Scalar BS z from a raw between-variance and a noise variance (truncated at 0, eq. (40)). */
  const zBS = (lam, s, w) => (lam > 0 ? lam / (lam + s / w) : 0);

  /**
   * Frequency × severity (Findings 71–72). Frequency: BS on Nⱼₜ/wⱼₜ, volumes wⱼₜ. Severity: BS on the cell's mean claim
   * Ȳⱼₜ = Lⱼₜ/Nⱼₜ with the claim counts as volumes (cells without claims carry no weight), per-claim noise σ̂² from
   * Σ Nⱼₜ(Ȳⱼₜ − Ȳⱼ)² over Σⱼ(cells with claims − 1) degrees of freedom, between-cohort variance from the claim-weighted
   * spread of the cohort means (the same moment estimator as mbs, truncated at 0). A cohort without claims gets the
   * collective severity. Returns the rates φ̂ⱼψ̂ⱼ and the two factors.
   */
  function freqSevFit(data) {
    const v = data.w;
    const MN = mbs(data.N.map((r, j) => r.map((N, t) => [sum(N) / v[j][t]])), v);
    const zF = MN.wt.map((x) => zBS(MN.LamRaw[0][0], MN.S[0][0], x));
    const phi = MN.mean.map((m, j) => MN.mu[0] + zF[j] * (m[0] - MN.mu[0]));
    const n = data.N.map((r) => r.map(sum)), l = data.L.map((r) => r.map(sum));
    const nj = n.map(sum), Nall = sum(nj), m = Nall > 0 ? sum(l.map(sum)) / Nall : 0;
    const Yj = nj.map((x, j) => (x > 0 ? sum(l[j]) / x : m));
    let ss = 0, cells = 0;
    n.forEach((r, j) => r.forEach((x, t) => { if (x > 0) { ss += x * (l[j][t] / x - Yj[j]) ** 2; cells++; } }));
    const K = nj.filter((x) => x > 0).length, df = cells - K;
    const s2 = df > 0 ? ss / df : 0;
    const Bm = sum(nj.map((x, j) => x / Nall * (Yj[j] - m) ** 2));
    const c = K > 1 ? (K - 1) / K / sum(nj.map((x) => x / Nall * (1 - x / Nall))) : 0;
    const tau2 = K > 1 ? Math.max(c * (Bm * K / (K - 1) - s2 * K / Nall), 0) : 0;
    const zY = nj.map((x) => (tau2 > 0 && x > 0 ? tau2 / (tau2 + s2 / x) : 0));
    const psi = Yj.map((y, j) => m + zY[j] * (y - m));
    return { rates: phi.map((f, j) => f * psi[j]), phi, psi, zF, zY, mY: m, tauY2: tau2, sigma2: s2 };
  }

  /** BS on the totals (one z, the same as `unsplit`: 1ᵀ of the layer moment estimator is the scalar one). */
  function totalsFit(data) {
    const v = data.w, M = mbs(data.L.map((r, j) => r.map((L, t) => [sum(L) / v[j][t]])), v);
    return M.mean.map((m, j) => M.mu[0] + zBS(M.LamRaw[0][0], M.S[0][0], M.wt[j]) * (m[0] - M.mu[0]));
  }

  /**
   * Regressors of the span pricer for each cohort: 1, BS on the totals, the product φ̂ψ̂ and, when the table has the
   * claim-free policies Z, z_F,j(ζ̂ⱼ − ζ̄)ψ̂ⱼ (ζ̂ⱼ = Zⱼ/Wⱼ the cohort's claim-free share, ζ̄ the portfolio's). With equal
   * volumes span{1, totals, product} = span{1, T, ψ̂} (BS severity: (N + k)ψ̂ = k m + T, so Nψ̂ is in it) and the Z column
   * adds Zψ̂: S119's span {1, T, ψ̂, Zψ̂}. With unequal volumes the pricers carry their own credibility factors.
   */
  function spanRegressors(data) {
    const tot = totalsFit(data), fs = freqSevFit(data);
    if (!data.Z) return { names: ['1', 'totals', 'product'], X: tot.map((x, j) => [1, x, fs.rates[j]]) };
    const zj = data.Z.map(sum), wj = data.w.map(sum), zbar = sum(zj) / sum(wj);
    return { names: ['1', 'totals', 'product', 'Zψ̂'], X: tot.map((x, j) => [1, x, fs.rates[j], fs.zF[j] * (zj[j] / wj[j] - zbar) * fs.psi[j]]) };
  }

  /**
   * The span pricer from the data alone (Finding 72's fix, S119; Lean FreqSev.span_le_split_and_totals): totals +
   * α(product − totals) [+ β·Z column]. With the best coefficients it never loses to the product or the totals (both are
   * in the span: a projection, no distribution). Coefficients by cross-fit regression (stacking: Wolpert 1992, Breiman
   * 1996; Granger & Ramanathan 1984; literature §10u): for each year t the pricers are fitted on the other years and the
   * target is year t's pure premium Lⱼₜ/wⱼₜ, weight wⱼₜ; given the cohort, year t is independent of the other years, so
   * the target's noise is uncorrelated with the regressors (CrossFit, PlugInMix proxy). The rows of all T held-out years
   * are stacked; the coefficients are applied to the pricers from all years. The intercept and the free coefficient on
   * the totals are left out (S120: with five free coefficients the fit is worse).
   * **Not in FITS (S120, Finding 72):** fitted this way it ties the product in ordinary worlds but loses to it by 10–40%
   * in the skewed zero-inflated worlds where the span pays with known coefficients: there the coefficients cannot be
   * estimated (a few extreme cohorts drive them; even 30 000 cohorts do not settle them out of sample).
   */
  function spanFit(data) {
    const T = data.w[0].length, sub = (A, t) => A.map((r) => r.filter((_, u) => u !== t));
    const lean = (R) => ({ names: R.names, X: R.X.map((x) => [x[2] - x[1], ...x.slice(3)]), off: R.X.map((x) => x[1]) });
    const full = lean(spanRegressors(data)), K = full.X[0].length;
    const G = zeros(K), h = new Array(K).fill(0);
    for (let t = 0; t < T; t++) {
      const d = { cuts: data.cuts, w: sub(data.w, t), N: sub(data.N, t), L: sub(data.L, t) };
      if (data.Z) d.Z = sub(data.Z, t);
      const { X, off } = lean(spanRegressors(d));
      X.forEach((x, j) => {
        const v = data.w[j][t], y = sum(data.L[j][t]) / v - off[j];
        for (let a = 0; a < K; a++) { h[a] += v * x[a] * y; for (let b = 0; b < K; b++) G[a][b] += v * x[a] * x[b]; }
      });
    }
    // equilibrated, with a tiny ridge: a column can vanish (z_F = 0) or two can coincide (product = totals at k = α)
    const D = G.map((r, a) => Math.sqrt(r[a]) || 1), Gs = G.map((r, a) => r.map((x, b) => x / (D[a] * D[b]) + (a === b ? 1e-9 : 0)));
    const cs = E.solve(Gs, h.map((x, a) => x / D[a])), coef = cs.map((x, a) => x / D[a]);
    return { names: full.names, coef, rates: full.X.map((x, j) => full.off[j] + sum(x.map((y, a) => y * coef[a]))) };
  }

  /**
   * The fits of the total pure premium from the data alone:
   *   pool (z = 0), own (z = 1);
   *   unsplit — one z on the total (BS on the totals);
   *   split — one z per layer (BS on each layer, the primary/excess plan);
   *   matrix — the joint blend Z = Λ̂(Λ̂ + Ŝ/wⱼ)⁻¹ on the layer vector (Λ̂ projected to PSD);
   *   bandSplit — one z per size band (BS on each band's pure premium);
   *   freqSev — the product φ̂ψ̂ (Findings 71–72): BS on the claim count per unit of volume times BS on the claim
   *             size, whose volumes are the claim counts (freqSevFit);
   *   (spanFit, the span of product and totals with coefficients from held-out years, is computed but not listed: S120).
   * Also the band-count check: within-cohort covariance of the band claim counts per unit of volume,
   * dispersion Ŝ_bb/f̂_b and correlations (Finding 54: band noise is uncorrelated iff the band counts are).
   */
  function fit(data, opts) {
    const J = data.w.length, T = data.w[0].length;
    const v = data.w;
    const XL = data.N.map((r, j) => r.map((N, t) => layerLosses(data.cuts, N, data.L[j][t]).map((x) => x / v[j][t])));
    const XB = data.L.map((r, j) => r.map((L, t) => L.map((x) => x / v[j][t])));
    const XC = data.N.map((r, j) => r.map((N, t) => N.map((x) => x / v[j][t])));
    const ML = mbs(XL, v, opts), MB = mbs(XB, v), MC = mbs(XC, v);
    const P = ML.mu.length, tot = (m) => sum(m), wt = ML.wt;
    const own = ML.mean.map(tot), pool = tot(ML.mu);
    const lamT = q1(ML.LamRaw), sT = q1(ML.S);
    const zU = wt.map((x) => zBS(lamT, sT, x));
    const unsplit = own.map((x, j) => pool + zU[j] * (x - pool));
    const zS = wt.map((x) => ML.LamRaw.map((r, k) => zBS(r[k], ML.S[k][k], x)));
    const split = ML.mean.map((m, j) => sum(m.map((x, k) => ML.mu[k] + zS[j][k] * (x - ML.mu[k]))));
    const ridge = 1e-12 * Math.max(1e-300, ...ML.S.map((r, k) => r[k])); // keeps Λ̂ + Ŝ/w invertible when a band saw no claim
    const Z = wt.map((x) => mul(ML.Lam, inv(add(add(ML.Lam, ML.S, 1 / x), eye(P), ridge))));
    const matrix = ML.mean.map((m, j) => tot(ML.mu) + sum(mv(Z[j], m.map((x, k) => x - ML.mu[k]))));
    const zB = wt.map((x) => MB.LamRaw.map((r, k) => zBS(r[k], MB.S[k][k], x)));
    const bandSplit = MB.mean.map((m, j) => sum(m.map((x, k) => MB.mu[k] + zB[j][k] * (x - MB.mu[k]))));
    const corr = (A, a, b) => (A[a][a] > 0 && A[b][b] > 0 ? A[a][b] / Math.sqrt(A[a][a] * A[b][b]) : NaN);
    const pairs = [];
    for (let a = 0; a < P; a++) for (let b = a + 1; b < P; b++) pairs.push({ a, b, r: corr(MC.S, a, b), lossR: corr(MB.S, a, b), levelR: corr(MB.LamRaw, a, b) });
    const df = J * (T - 1), se = 1 / Math.sqrt(df);
    const counts = { f: MC.mu, S: MC.S, disp: MC.mu.map((f, k) => MC.S[k][k] / f), pairs, se,
      uncorrelated: pairs.every((q) => !(Math.abs(q.r) > 2 * se)) };
    const fs = freqSevFit(data);
    return { rates: { pool: own.map(() => pool), own, unsplit, split, matrix, bandSplit, freqSev: fs.rates }, freqSev: fs,
      layers: ML, bands: MB, counts, z: { unsplit: zU, split: zS, matrix: Z, bandSplit: zB } };
  }

  const FITS = [
    { id: 'unsplit', name: 'One z on the total (unsplit)' },
    { id: 'split', name: 'One z per layer (split)' },
    { id: 'matrix', name: 'Joint blend of the layers (matrix Z)' },
    { id: 'bandSplit', name: 'One z per size band (band split)' },
    { id: 'freqSev', name: 'Frequency × severity (product)' },
    { id: 'pool', name: 'Collective only (z = 0)' },
    { id: 'own', name: 'Own experience only (z = 1)' },
  ];

  // ---------------------------------------------------------------- the floor (true moments)

  /** MSE of the total for one cohort of volume W under the matrix Z, collective known: 1ᵀ[(I − Z)Λ(I − Z)ᵀ + Z(S/W)Zᵀ]1. */
  function mseTotal(Lam, S, W, Z) {
    const P = Lam.length, IZ = add(eye(P), Z, -1);
    return q1(add(mul(mul(IZ, Lam), tr(IZ)), scale(mul(mul(Z, S), tr(Z)), 1 / W)));
  }
  const diag = (v) => v.map((x, i) => v.map((_, k) => (i === k ? x : 0)));

  /**
   * The four blends with the true moments and the known collective, per cohort and volume-weighted: exact given
   * Λ, S̄ (Layers.matrix_le_split, matrix_le_unsplit: the matrix blend is never worse, in every world).
   */
  function floors(world, ex) {
    const W = world.w.map(sum), Wall = sum(W), P = world.P, out = {};
    const { Lam, S } = ex.layers, B = ex.bands;
    const Zs = {
      unsplit: (x) => scale(eye(P), zBS(q1(Lam), q1(S), x)),
      split: (x) => diag(Lam.map((r, k) => zBS(r[k], S[k][k], x))),
      matrix: (x) => mul(Lam, inv(add(Lam, S, 1 / x))),
      pool: () => zeros(P), own: () => eye(P),
    };
    for (const id in Zs) { const per = W.map((x) => mseTotal(Lam, S, x, Zs[id](x))); out[id] = { per, mean: sum(per.map((m, j) => W[j] * m)) / Wall }; }
    const perB = W.map((x) => mseTotal(B.Lam, B.S, x, diag(B.Lam.map((r, k) => zBS(r[k], B.S[k][k], x)))));
    out.bandSplit = { per: perB, mean: sum(perB.map((m, j) => W[j] * m)) / Wall };
    const perBM = W.map((x) => mseTotal(B.Lam, B.S, x, mul(B.Lam, inv(add(B.Lam, B.S, 1 / x)))));
    out.bandMatrix = { per: perBM, mean: sum(perBM.map((m, j) => W[j] * m)) / Wall };
    return out;
  }

  // ---------------------------------------------------------------- the product's exact error (Findings 71–72)

  /**
   * Known-collective error of one cohort of volume W, in units where the mean claim is 1, for two pricers of the pure
   * premium φψ. World: claims N ~ Poisson(φW) with φ ~ Gamma (mean lambda, CV cvF), claim sizes with mean ψ (mean 1,
   * CV cvY across cohorts) and per-claim standard deviation sigma (a constant), independent of φ. The product φ̂ψ̂ is
   * BS on the rate times BS on the size (z_Y(n) = n/(n + k), k = σ²/τ_Y²); given N = n,
   *   E[(φ̂ψ̂ − φψ)² | n] = φ̂ₙ² τ_Y²(1 − z_Y(n)) + μ₂ Var(φ | n),  φ̂ₙ = (α + n)/(β + W) = E[φ | n],  μ₂ = 1 + τ_Y²
   * (Finding 71's formula; Poisson–gamma conjugacy is Finding 72's hypothesis), summed over the negative binomial law of n.
   * Totals: BS on T/W with level φψ, τ_P² = (τ_F² + λ²)μ₂ − λ², noise s = λ(σ² + μ₂)/W; error τ_P²s/(τ_P² + s).
   * Returns both errors, their ratio (≤ 1: FreqSev.split_le_affine_of_condExp_affine), the gap, and the equality point:
   * the product equals the totals iff k = α, i.e. cvY = cvF·σ.
   */
  function productMse(q) {
    const { lambda, cvF, W, cvY, sigma } = q;
    const al = 1 / (cvF * cvF), be = al / lambda, tau2 = cvY * cvY, s2 = sigma * sigma, mu2 = 1 + tau2;
    const k = s2 / tau2, mean = W * lambda, sd = Math.sqrt(mean + mean * mean * cvF * cvF);
    const nmax = Math.min(Math.ceil(mean + 14 * sd + 50), 400000);
    let lp = al * Math.log(be / (be + W)), prod = 0, mass = 0;
    const lr = Math.log(W / (be + W));
    for (let n = 0; n <= nmax; n++) {
      const pn = Math.exp(lp), ph = (al + n) / (be + W), zY = n / (n + k);
      prod += pn * (ph * ph * tau2 * (1 - zY) + mu2 * (al + n) / ((be + W) * (be + W)));
      mass += pn;
      lp += Math.log((al + n) / (n + 1)) + lr;
    }
    const tauF2 = al / (be * be), tauP2 = (tauF2 + lambda * lambda) * mu2 - lambda * lambda, sN = lambda * (s2 + mu2) / W;
    const totals = tauP2 * sN / (tauP2 + sN);
    return { product: prod / mass, totals, ratio: prod / mass / totals, gap: totals - prod / mass, k, alpha: al, cvEqual: cvF * sigma };
  }

  // ---------------------------------------------------------------- matrix blend or split? (Finding 63)

  /**
   * The break-even of the fitted matrix blend against split for the premium aᵀμⱼ (a = 1: the total), from given
   * moments: Λ (levels), S (cell noise per unit of volume, so a cohort mean of volume Wⱼ has noise S̄ⱼ = S/Wⱼ),
   * volumes W, J cohorts, T years. Per cohort, G = Λ + S̄ⱼ, Z* = ΛG⁻¹:
   *   β  = vᵀGv, v = (Z_split − Z*)ᵀa  — split's bias with known moments (Layers.diagonal_excess_pos), not falling with J;
   *   q  = (S̄a)ᵀG⁻¹(S̄a);
   *   price = (P + 1)q/(J − 1) + (q + tr(G⁻¹S̄)aᵀS̄a)/(J(T − 1)) — the matrix blend's first-order price under
   *           sample-covariance moments, fourth-cumulant part left out (Layers.integral_plugInPrice_closed).
   * floor = aᵀ(Λ − Z*Λ)a, the matrix blend's error with known moments (the scale the app reports in).
   * Each is volume-weighted over the cohorts (the app's error measure; with equal volumes, the balanced formula).
   * Rule: the matrix blend once J − 1 > (P + 1)q/β, i.e. J > J* = 1 + (P + 1)q/β. First order and conservative
   * (split also pays to fit its diagonals; S105: Monte Carlo crossings at 25 and 15 where J* = 63 and 20). Unequal volumes are
   * outside the proof (there n_B is an effective count, Finding 63); J − 1 is used as given.
   * Per-cohort noise (Finding 83): S may instead be a list of the cohorts' own S̄ⱼ (e.g. a chain-ladder ultimate's
   * diag(σₖ²/(wⱼpⱼₖ)), not S/Wⱼ); W then only weights the cohorts, and opts.nS replaces J(T − 1) (T unused).
   */
  function breakEvenMoments(Lam, S, W, J, T, a, opts) {
    const P = Lam.length, av = a || new Array(P).fill(1), Wall = sum(W), perCohort = Array.isArray(S[0][0]);
    const nS = opts && opts.nS != null ? opts.nS : J * (T - 1);
    const Sj = (x, j) => (perCohort ? S[j] : scale(S, 1 / x));
    const ridge = 1e-12 * Math.max(1e-300, ...(perCohort ? S.flatMap((M) => M.map((r, k) => r[k])) : S.map((r, k) => r[k])));
    let beta = 0, q = 0, price = 0, floor = 0;
    W.forEach((x, j) => {
      const Sb = Sj(x, j), G = add(add(Lam, Sb), eye(P), ridge), Gi = inv(G), Zs = mul(Lam, Gi);
      const Zd = diag(Lam.map((r, k) => zBS(r[k], Sb[k][k], 1)));
      const v = mv(tr(add(Zd, Zs, -1)), av), Sa = mv(Sb, av);
      const bj = sum(v.map((y, i) => y * mv(G, v)[i])), qj = sum(Sa.map((y, i) => y * mv(Gi, Sa)[i]));
      const trGS = sum(mul(Gi, Sb).map((r, i) => r[i])), aSa = sum(av.map((y, i) => y * Sa[i]));
      const pj = (P + 1) * qj / (J - 1) + (qj + trGS * aSa) / nS;
      const fj = sum(av.map((y, i) => y * mv(add(Lam, mul(Zs, Lam), -1), av)[i])); // aᵀ(Λ − Z*Λ)a, the floor
      beta += x / Wall * bj; q += x / Wall * qj; price += x / Wall * pj; floor += x / Wall * fj;
    });
    const biased = beta > 1e-10 * q; // β = 0 (up to rounding): split is the best blend already (a diagonal Z*)
    const ratio = biased ? (P + 1) * q / beta : Infinity, Jstar = 1 + ratio;
    return { P, J, T, beta, q, price, floor, Jstar, margin: biased ? (J - 1) / ratio : 0, choice: J > Jstar ? 'matrix' : 'split' };
  }

  /** The same from a data set's fit alone: Λ̂ (moment estimator B − Ŝ, projected to PSD) and Ŝ of the layers. */
  function breakEven(f, a) {
    const ML = f.layers, J = ML.wt.length, T = ML.dfT;
    return Object.assign(breakEvenMoments(ML.Lam, ML.S, ML.wt, J, T, a), { clipped: ML.clipped });
  }

  // ---------------------------------------------------------------- many draws

  /** n draws: per fit the mean volume-weighted squared error of the total against the true level, and its SE. */
  function simulate(world, n, seed) {
    const r = E.rng(seed), W = world.w.map(sum), Wall = sum(W), acc = {}, cnt = { r: [], disp: [] };
    for (const f of FITS) acc[f.id] = { s: 0, ss: 0 };
    for (let k = 0; k < n; k++) {
      const { level, data } = draw(world, r), f = fit(data);
      for (const g of FITS) { const e = sum(f.rates[g.id].map((x, j) => W[j] * (x - level[j]) ** 2)) / Wall; acc[g.id].s += e; acc[g.id].ss += e * e; }
      cnt.r.push(f.counts.pairs.map((q) => q.r)); cnt.disp.push(f.counts.disp);
    }
    const out = {};
    for (const id in acc) { const m = acc[id].s / n; out[id] = { mse: m, se: Math.sqrt(Math.max(acc[id].ss / n - m * m, 0) / n) }; }
    const avg = (rows) => rows[0].map((_, i) => sum(rows.map((x) => x[i])) / rows.length);
    out.counts = { r: avg(cnt.r), disp: avg(cnt.disp) };
    return out;
  }

  /** The data the fit sees, one row per cohort, year and band. */
  function toCSV(data) {
    const lines = ['cohort,year,volume,band_lower,claims,losses'], b = [0, ...data.cuts];
    data.N.forEach((r, j) => r.forEach((N, t) => N.forEach((n, k) => lines.push(`${j + 1},${t + 1},${+data.w[j][t].toPrecision(10)},${b[k]},${n},${+data.L[j][t][k].toPrecision(10)}`))));
    return lines.join('\n') + '\n';
  }

  return { DEFAULTS, ZI_WORLD, LEAN, FITS, totalsFit, freqSevFit, spanRegressors, spanFit, drawPolicies, bandStats, affine, cohortMoments, countMoments, makeWorld, exact, drawCell, draw, layerLosses, mbs, fit, mseTotal, floors, breakEvenMoments, breakEven, productMse, simulate, toCSV };
});
