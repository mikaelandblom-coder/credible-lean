/*
 * Credibility app engine (studies/PLAN.md, steps 1–3, the premium step of G6, and Findings 17–20).
 *
 * One file, run by the page (app/index.html) and by the tests under Node
 * (app/engine.test.js). No dependencies.
 *
 * Three parts, kept apart on purpose (PLAN.md §1, principle 1):
 *   world  — makeWorld(params) and draw(world, rng): the truth and one data set.
 *   fits   — MODELS[id].fit(data): get the data table { w, X } and nothing else.
 *   floor  — floorBlend(world): the best blend if the parameters were known.
 *            A benchmark, never a fit; it alone reads world.truth.
 *
 * Notation follows the thesis: cohorts j (regions), periods t (years),
 * volumes w[j][t] (vehicle-years), key ratios X[j][t] (claim cost per
 * vehicle-year relative to the tariff), levels μⱼ, portfolio level μ = 1.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) module.exports = factory();
  else root.Engine = factory();
})(typeof self !== 'undefined' ? self : this, function () {
  'use strict';

  // ---------------------------------------------------------------- random

  /** Seeded generator (mulberry32): the same seed gives the same draws. */
  function rng(seed) {
    let a = seed >>> 0;
    const u = function () {
      a = (a + 0x6d2b79f5) >>> 0;
      let t = a;
      t = Math.imul(t ^ (t >>> 15), t | 1);
      t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
      return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
    };
    let spare = null;
    u.normal = function () {
      if (spare !== null) { const s = spare; spare = null; return s; }
      let x, y, r;
      do { x = 2 * u() - 1; y = 2 * u() - 1; r = x * x + y * y; } while (r >= 1 || r === 0);
      const f = Math.sqrt(-2 * Math.log(r) / r);
      spare = y * f;
      return x * f;
    };
    u.gamma = function (k) { // Marsaglia–Tsang, k ≥ 1; for k < 1, Γ(k + 1)·U^(1/k) (the shrink world's small cells)
      if (k < 1) { const g = u.gamma(k + 1); return g * Math.pow(u(), 1 / k); }
      const d = k - 1 / 3, c = 1 / Math.sqrt(9 * d);
      for (;;) {
        let x, v;
        do { x = u.normal(); v = 1 + c * x; } while (v <= 0);
        v = v * v * v;
        const U = u();
        if (U < 1 - 0.0331 * x * x * x * x) return d * v;
        if (Math.log(U) < 0.5 * x * x + d * (1 - v + Math.log(v))) return d * v;
      }
    };
    /** Mean 0, variance 1, skewness 2/√k: the model only fixes two moments. */
    u.skewed = function (k) { return (u.gamma(k) - k) / Math.sqrt(k); };
    /** The world's standardized draw: normal when `normal`, else skewed with shape k. */
    u.unit = function (k, normal) { return normal ? u.normal() : u.skewed(k); };
    /** Poisson(m): Knuth's product method, in pieces of mean ≤ 30 (a sum of Poissons is Poisson). */
    u.poisson = function (m) {
      let n = 0;
      while (m > 0) {
        const c = Math.min(m, 30), L = Math.exp(-c);
        let p = u();
        while (p > L) { n++; p *= u(); }
        m -= c;
      }
      return n;
    };
    /** Lomax (Pareto II) claim with scale 1 and tail index α: P(Y > y) = (1 + y)^(−α). */
    u.lomax = function (alpha) { return Math.pow(1 - u(), -1 / alpha) - 1; };
    return u;
  }

  // ---------------------------------------------------------------- linear algebra (small, dense)

  /**
   * Solve A X = B for the right-hand sides bs (a list of vectors) by one Gaussian elimination with partial pivoting; returns the
   * list of solutions. The pivots depend on A alone, so every solution is bit for bit the one solve(A, b) gives.
   */
  function solveMany(A, bs) {
    const n = A.length, w = n + bs.length, M = new Float64Array(n * w), at = new Array(n);   // one block; at[r]: where row r starts
    for (let i = 0; i < n; i++) {
      const o = at[i] = i * w, row = A[i];
      for (let k = 0; k < n; k++) M[o + k] = row[k];
      for (let k = n; k < w; k++) M[o + k] = bs[k - n][i];
    }
    for (let c = 0; c < n; c++) {
      let p = c;
      for (let r = c + 1; r < n; r++) if (Math.abs(M[at[r] + c]) > Math.abs(M[at[p] + c])) p = r;
      const oc = at[p]; at[p] = at[c]; at[c] = oc;
      const piv = M[oc + c];
      if (Math.abs(piv) < 1e-300) throw new Error('singular matrix');
      for (let r = c + 1; r < n; r++) {
        const o = at[r], f = M[o + c] / piv;
        if (f !== 0) for (let k = c; k < w; k++) M[o + k] -= f * M[oc + k];
      }
    }
    const out = new Array(bs.length);
    for (let q = 0; q < bs.length; q++) {
      const x = out[q] = new Array(n).fill(0);
      for (let r = n - 1; r >= 0; r--) {
        const o = at[r];
        let s = M[o + n + q];
        for (let k = r + 1; k < n; k++) s -= M[o + k] * x[k];
        x[r] = s / M[o + r];
      }
    }
    return out;
  }
  /** Solve A x = b. */
  const solve = (A, b) => solveMany(A, [b])[0];

  /** Cholesky factor (lower); null if A is not positive definite. */
  function cholesky(A) {
    const n = A.length, L = A.map(() => new Array(n).fill(0));
    for (let i = 0; i < n; i++) {
      for (let j = 0; j <= i; j++) {
        let s = A[i][j];
        for (let k = 0; k < j; k++) s -= L[i][k] * L[j][k];
        if (i === j) { if (!(s > 0)) return null; L[i][i] = Math.sqrt(s); }
        else L[i][j] = s / L[j][j];
      }
    }
    return L;
  }

  const sum = (a) => { let s = 0; for (let i = 0; i < a.length; i++) s += a[i]; return s; };

  /** Eigen-decomposition of a symmetric matrix (cyclic Jacobi; the matrices here are at most 20 × 20):
   * values ascending, vectors[k] the unit eigenvector of values[k]. */
  function eigenSym(A) {
    const n = A.length, M = A.map((row) => row.slice());
    const V = A.map((_, i) => A.map((__, j) => (i === j ? 1 : 0)));
    for (let sweep = 0; sweep < 100; sweep++) {
      let off = 0;
      for (let p = 0; p < n; p++) for (let q = p + 1; q < n; q++) off += M[p][q] * M[p][q];
      if (off < 1e-30) break;
      for (let p = 0; p < n; p++) for (let q = p + 1; q < n; q++) {
        if (Math.abs(M[p][q]) < 1e-300) continue;
        const th = (M[q][q] - M[p][p]) / (2 * M[p][q]);
        const t = Math.sign(th || 1) / (Math.abs(th) + Math.sqrt(th * th + 1)), c = 1 / Math.sqrt(t * t + 1), sn = t * c;
        for (let k = 0; k < n; k++) { const a = M[k][p], b = M[k][q]; M[k][p] = c * a - sn * b; M[k][q] = sn * a + c * b; }
        for (let k = 0; k < n; k++) { const a = M[p][k], b = M[q][k]; M[p][k] = c * a - sn * b; M[q][k] = sn * a + c * b; }
        for (let k = 0; k < n; k++) { const a = V[k][p], b = V[k][q]; V[k][p] = c * a - sn * b; V[k][q] = sn * a + c * b; }
      }
    }
    const order = M.map((_, i) => i).sort((a, b) => M[a][a] - M[b][b]);
    return { values: order.map((i) => M[i][i]), vectors: order.map((i) => V.map((row) => row[i])) };
  }
  /** Eigenvalues of a symmetric matrix, ascending. */
  const eigSym = (A) => eigenSym(A).values;

  /**
   * The nearest positive semidefinite table in the Frobenius norm: negative eigenvalues set to 0
   * (Higham 1988). The Frobenius norm is the H-norm of ConeProjection on the table's distinct
   * entries (weight 1 on the diagonal, 2 off it), and the PSD tables are a closed convex set that
   * contains the true covariance table, so the projection is never further from it, for every draw
   * (ConeProjection.existsUnique_proj_posSemidef). Nearer to the true table does NOT by itself mean better
   * rates (Finding 200): that depends on which table is projected and in which metric (see projectPSDNoise).
   * Returns the table, the number of eigenvalues clipped and the Frobenius distance moved.
   */
  function projectPSD(A) {
    const { values, vectors } = eigenSym(A), n = A.length;
    const tol = 1e-12 * Math.max(1e-300, ...values.map(Math.abs));
    const clipped = values.filter((x) => x < -tol).length;
    if (!clipped) return { P: A.map((row) => row.slice()), clipped: 0, moved: 0 };
    const P = A.map(() => new Array(n).fill(0));
    values.forEach((lam, k) => {
      if (lam <= 0) return;
      const u = vectors[k];
      for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) P[i][j] += lam * u[i] * u[j];
    });
    for (let i = 0; i < n; i++) for (let j = 0; j < i; j++) { const x = (P[i][j] + P[j][i]) / 2; P[i][j] = x; P[j][i] = x; }
    let d = 0;
    for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) d += (P[i][j] - A[i][j]) ** 2;
    return { P, clipped, moved: Math.sqrt(d) };
  }

  /**
   * The projection in units of the noise table S (Finding 200; Amemiya 1985): R·(R⁻¹AR⁻¹)₊·R with R the symmetric
   * square root of S. For BLUPs with known means and noise S/w it never does worse, summed in noise units, than the
   * raw table where the raw table's rates are defined (by hand; estimated means are not covered). If A is already PSD
   * it is returned unchanged; if S is not clearly positive definite, the Frobenius projection (projectPSD). Opt-in.
   */
  function projectPSDNoise(A, S) {
    const e = eigenSym(S), n = A.length, top = Math.max(...e.values.map(Math.abs));
    if (!(e.values[0] > 1e-10 * top)) return projectPSD(A);
    const power = (s) => A.map((_, i) => A.map((__, j) => e.values.reduce((t, lam, k) => t + Math.pow(lam, s) * e.vectors[k][i] * e.vectors[k][j], 0)));
    const R = power(0.5), Ri = power(-0.5), mul = (X, Y) => X.map((r) => Y[0].map((_, k) => r.reduce((t, x, i) => t + x * Y[i][k], 0)));
    const sym = (X) => X.map((r, i) => r.map((x, j) => (x + X[j][i]) / 2));
    const pr = projectPSD(sym(mul(mul(Ri, A), Ri)));
    if (!pr.clipped) return { P: A.map((row) => row.slice()), clipped: 0, moved: 0 };
    const P = sym(mul(mul(R, pr.P), R));
    let d = 0;
    for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) d += (P[i][j] - A[i][j]) ** 2;
    return { P, clipped: pr.clipped, moved: Math.sqrt(d) };
  }

  // ---------------------------------------------------------------- the world

  /**
   * World parameters (the truth). Defaults are the motor-by-region story:
   * 8 regions, 10 years, levels around the tariff with spread τ, noise σ²/w.
   */
  const DEFAULTS = {
    J: 8,            // regions (cohorts)
    T: 10,           // years
    tau: 0.10,       // spread of the region levels μⱼ around μ = 1
    sigma: 6.0,      // noise of one vehicle-year: Var(Xⱼₜ | μⱼ) = σ²/wⱼₜ
    rho: 0,          // correlation between regions within a year (common winters)
    ordered: false,  // regions in an order (age bands, neighbours): corr ρ^|i−j| instead of one common ρ
    volume: 500,     // vehicle-years per region and year, middle region
    spread: 1.0,     // how unequal the volumes are (log scale)
    growth: 0.03,    // yearly growth of every region's volume
    volNoise: 0,     // 0: off; > 0: log-SD of each region-year's volume around its region's trend (volumes of different shapes)
    volTrend: 0,     // 0: off; > 0: SD of each region's own yearly growth around `growth`
    volSeed: 1,      // seed of the volume pattern: fixed per world, so every draw of a world sees the same volumes
    levelShape: 4,   // gamma shape of the level draws (skewness 2/√k)
    noiseShape: 2,   // gamma shape of the noise draws
    normal: false,   // normal levels and noise instead of gamma (the plug-in cross term vanishes for the best rule on all the data the fit reads: plugIn_mse_of_normal)
    lomax: 0,        // 0: off; α > 2: the region part of the noise is a sum of Lomax claims with tail index α (literature §10l)
    shrink: false,   // the gamma region part of a cell's noise has shape k·w/500 (a sum of claims; SHRINK_W0): skewness ∝ 1/√w, excess kurtosis ∝ 1/w; the year shock keeps shape k
    noiseSpread: 0,  // region-specific σⱼ = σ·4^(s((j mod 4)/3 − ½)): 0 equal, 1 = ×0.5–2 (studies' spread worlds)
    groups: 0,       // 0: off; G ≥ 2: regions in G groups (countries), region j in group j mod G, which share a level
    phi: 0.5,        // with groups: the shared share φ of the level variance, cov(μᵢ, μⱼ) = φτ² within a group (Hierarchical.lean)
    groupSizes: null, // with groups: null = region j in group j mod G; or sizes like [5, 2, 1] (sum J): consecutive blocks of those sizes (G = their number)
    minT: 0,         // 0: every region has all T years; 3…T−1: histories of unequal length, from minT to T years, the earliest years missing (w = 0)
  };

  /**
   * Raw moments of the Lomax claim (scale 1, tail index α > 2): E Y = 1/(α−1),
   * E Y² = 2/((α−1)(α−2)), E Y³ = 6/((α−1)(α−2)(α−3)) (∞ for α ≤ 3); in general
   * E Yⁿ⁺¹ / E Yⁿ = (n+1)/(α−n−1) for n + 1 < α (literature §10l).
   */
  function lomaxMoments(alpha) {
    const m1 = 1 / (alpha - 1), m2 = 2 / ((alpha - 1) * (alpha - 2));
    const m3 = alpha > 3 ? 6 / ((alpha - 1) * (alpha - 2) * (alpha - 3)) : Infinity;
    const m4 = alpha > 4 ? 24 / ((alpha - 1) * (alpha - 2) * (alpha - 3) * (alpha - 4)) : Infinity;
    return { m1, m2, m3, m4 };
  }

  /** E[Yᵏ; Y ≤ u] for the Lomax claim, k = 1, 2 (substitute x = 1 + y). */
  function lomaxTruncated(alpha, uTop) {
    const x = 1 + uTop, I = (e) => (Math.pow(x, e) - 1) / e; // ∫₁ˣ tᵉ⁻¹ dt
    const a1 = alpha * (I(1 - alpha) - I(-alpha));
    const a2 = alpha * (I(2 - alpha) - 2 * I(1 - alpha) + I(-alpha));
    return { a1, a2 };
  }

  /**
   * The standardized noise of one cell in the Lomax claims world (literature §10l): the total
   * S of N ~ Poisson(n) Lomax claims with tail index α, as (S − n E Y)/√(n E Y²), so mean 0 and
   * variance 1 exactly, skewness E Y³/(√n (E Y²)^(3/2)) (∞ for α ≤ 3), excess kurtosis
   * E Y⁴/(n (E Y²)²) (∞ for α ≤ 4). Exact for n ≤ 200 expected claims. Above, claims beyond the
   * level u that n·P(Y > u) = 50 expected claims exceed are drawn exactly (Y | Y > u is
   * (1 + u)·Pareto(α) − 1), and the claims below u are summed as a gamma with their exact mean
   * n E[Y; Y ≤ u] and variance n E[Y²; Y ≤ u]: the first two moments stay exact and the tail
   * is exact, only the small claims' shape is approximate.
   */
  function claimNoise(r, n, alpha) {
    const M = lomaxMoments(alpha);
    let S = 0;
    if (n <= 200) {
      const N = r.poisson(n);
      for (let i = 0; i < N; i++) S += r.lomax(alpha);
    } else {
      const big = 50, uTop = Math.pow(n / big, 1 / alpha) - 1;
      const N = r.poisson(big);
      for (let i = 0; i < N; i++) S += (1 + uTop) * Math.pow(1 - r(), -1 / alpha) - 1;
      const t = lomaxTruncated(alpha, uTop), mean = n * t.a1, v = n * t.a2;
      S += r.gamma(mean * mean / v) * v / mean;
    }
    return (S - n * M.m1) / Math.sqrt(n * M.m2);
  }

  /**
   * Claims per vehicle-year in region j of the Lomax world: λⱼ = μ²(E Y²/(E Y)²)/σⱼ², with mean
   * claim σⱼ²(E Y/E Y²)/μ, so that at the tariff μ = 1 a vehicle-year has mean μ and variance
   * σⱼ² (λ E Y = μ, λ E Y² = σⱼ²), as in the other worlds. σ = 6, α = 3: λ ≈ 0.11, mean claim ≈ 9.
   */
  function claimRate(world, j) {
    const M = lomaxMoments(world.params.lomax), mu = world.truth.mu;
    return mu * mu * (M.m2 / (M.m1 * M.m1)) / world.truth.sigmaj2[j];
  }

  /** Reference volume of the shrinking noise shape (params.shrink): a cell of w₀ vehicle-years has shape k. */
  const SHRINK_W0 = 500;

  /** Factor of region j's noise: σⱼ = σ·noiseFactor(j, s); cycles over 4 regions, so not tied to volume. */
  const noiseFactor = (j, s) => Math.pow(4, s * ((j % 4) / 3 - 0.5));

  /** Inverse normal CDF (Acklam), for evenly spread volumes. */
  function qnorm(p) {
    const a = [-39.69683028665376, 220.9460984245205, -275.9285104469687, 138.357751867269, -30.66479806614716, 2.506628277459239];
    const b = [-54.47609879822406, 161.5858368580409, -155.6989798598866, 66.80131188771972, -13.28068155288572];
    const c = [-0.007784894002430293, -0.3223964580411365, -2.400758277161838, -2.549732539343734, 4.374664141464968, 2.938163982698783];
    const d = [0.007784695709041462, 0.3224671290700398, 2.445134137142996, 3.754408661907416];
    const q = p < 0.5 ? p : 1 - p;
    let x;
    if (q < 0.02425) {
      const r = Math.sqrt(-2 * Math.log(q));
      x = (((((c[0] * r + c[1]) * r + c[2]) * r + c[3]) * r + c[4]) * r + c[5]) / ((((d[0] * r + d[1]) * r + d[2]) * r + d[3]) * r + 1);
    } else {
      const r = q - 0.5, s = r * r;
      x = (((((a[0] * s + a[1]) * s + a[2]) * s + a[3]) * s + a[4]) * s + a[5]) * r / (((((b[0] * s + b[1]) * s + b[2]) * s + b[3]) * s + b[4]) * s + 1);
      return p < 0.5 ? x : -x;
    }
    return p < 0.5 ? -x : x;
  }

  /**
   * Build a world: the fixed volumes and the true second moments. Volumes are
   * deterministic (known to the insurer); levels and noise are drawn per data set.
   */
  function makeWorld(params) {
    const p = Object.assign({}, DEFAULTS, params || {});
    const { J, T } = p;
    const w = [];
    // Volumes: the size of region j by its quantile, times a yearly trend. With volNoise or volTrend each
    // region gets its own trend and year-to-year noise (fixed by volSeed), so the regions' volumes no longer
    // share one shape over the years (wⱼₜ ≠ aⱼgₜ): the case of real portfolios (S79).
    const vr = p.volNoise > 0 || p.volTrend > 0 ? rng(p.volSeed) : null;
    // Unequal histories (Unequal.lean: obs j ⊆ T): region j starts late by start[j] years, its first cells have volume 0
    // (unobserved; every estimator reads "observed" as w > 0). Lags cycle over 4 regions, 0, d, 2d/3, d/3 with d = T − minT,
    // so the history length is not tied to the volume (regions j and j + 4 have equal lengths).
    const minT = p.minT > 0 ? Math.min(Math.max(Math.round(p.minT), 3), T) : T;
    const start = Array.from({ length: J }, (_, j) => Math.round((T - minT) * ((3 * j) % 4) / 3));
    for (let j = 0; j < J; j++) {
      const size = p.volume * Math.exp(p.spread * qnorm((j + 0.5) / J));
      const g = p.growth + (vr ? p.volTrend * vr.normal() : 0);
      const row = [];
      for (let t = 0; t < T; t++) row.push(size * Math.pow(Math.max(1 + g, 0.5), t - (T - 1) / 2) * (vr ? Math.exp(p.volNoise * vr.normal() - p.volNoise * p.volNoise / 2) : 1));
      for (let t = 0; t < start[j]; t++) row[t] = 0;
      w.push(row);
    }
    // ρᵢⱼ: one common coefficient, or ρ^|i−j| for ordered regions (a country structure comes with group levels).
    const rho = [], r0 = Math.max(p.rho, 0);
    for (let i = 0; i < J; i++) { rho.push([]); for (let j = 0; j < J; j++) rho[i].push(i === j ? 1 : p.ordered ? Math.pow(r0, Math.abs(i - j)) : p.rho); }
    // σⱼ²: region-specific noise; σ² stays the base (σⱼ = σ when noiseSpread = 0).
    const sigmaj2 = Array.from({ length: J }, (_, j) => (p.sigma * noiseFactor(j, p.noiseSpread)) ** 2);
    // Group levels (Hierarchical.lean, Bridge 4): L = τ²[(1 − φ)I + φ·same group], else τ²I.
    // Group sizes (countries of unequal size): `groupSizes` [n₁, …, n_G] with Σ n_g = J gives consecutive blocks, else region j in group j mod G.
    const sizes = p.groups >= 2 && Array.isArray(p.groupSizes) ? p.groupSizes : null;
    if (sizes && (sizes.length < 2 || sizes.some((x) => !(x >= 1) || x !== Math.round(x)) || sum(sizes) !== J)) throw new Error(`groupSizes must be at least two positive integers summing to J = ${J}`);
    const G = sizes ? sizes.length : p.groups >= 2 ? Math.min(p.groups, J) : 0, phi = G ? Math.min(Math.max(p.phi, 0), 0.999) : 0;
    const grp = sizes ? sizes.flatMap((n, g) => new Array(n).fill(g)) : G ? Array.from({ length: J }, (_, j) => j % G) : null, tau2 = p.tau * p.tau;
    const L = Array.from({ length: J }, (_, i) => Array.from({ length: J }, (_, j) =>
      i === j ? tau2 : grp && grp[i] === grp[j] ? phi * tau2 : 0));
    const truth = { mu: 1, tau2, sigma2: p.sigma * p.sigma, sigmaj2, rho, L, grp, phi, start };
    return { params: p, J, T, w, truth };
  }

  /** The level covariance K of the cohort means (thesis eq. (21), σⱼₜ² = σⱼ²/wⱼₜ). */
  function trueK(world) {
    const { J, T, w, truth } = world;
    const wt = w.map(sum), K = [];
    for (let i = 0; i < J; i++) {
      K.push([]);
      for (let j = 0; j < J; j++) {
        let r = 0;
        for (let t = 0; t < T; t++) r += Math.sqrt(w[i][t] * w[j][t]);
        K[i].push(Math.sqrt(truth.sigmaj2[i] * truth.sigmaj2[j]) * truth.rho[i][j] * r / (wt[i] * wt[j]) + truth.L[i][j]);
      }
    }
    return K;
  }

  /**
   * One year's noise vector ε over the J regions, unit variances, for ordered regions:
   * ε₀ = ξ₀, εⱼ = ρεⱼ₋₁ + √(1−ρ²)ξⱼ (an AR(1) along the order), so corr(εᵢ, εⱼ) = ρ^|i−j|.
   */
  function orderedNoise(J, rho, r, ns, nz, xi) {
    const x = xi || (() => r.unit(ns, nz));
    const c = Math.sqrt(1 - rho * rho), e = [x(0)];
    for (let j = 1; j < J; j++) e.push(rho * e[j - 1] + c * x(j));
    return e;
  }

  /**
   * The region part ξ of region j's noise in a cell of volume w: a standardized sum of Lomax
   * claims when `params.lomax` (expected claims λⱼw), else the world's gamma or normal draw. With
   * `params.shrink` the gamma shape is k·w/w₀ (w₀ = SHRINK_W0 = 500 vehicle-years, the default middle
   * volume), as for a sum of claims in proportion to w: the cell's cumulants then scale as
   * κₙ ∝ w^−(n−1) (skewness 2/√(kw/w₀), excess kurtosis 6/(kw/w₀)), so the noise turns normal as the
   * volume grows (the central limit theorem in cumulant form; literature §10m).
   */
  function regionDraw(world, r, j, w) {
    const p = world.params;
    if (p.lomax) return claimNoise(r, claimRate(world, j) * w, p.lomax);
    return r.unit(p.shrink ? p.noiseShape * w / SHRINK_W0 : p.noiseShape, p.normal);
  }

  /**
   * One data set from the world: the levels μⱼ (truth) and the table { w, X }.
   * Xⱼₜ = μⱼ + σⱼ/√wⱼₜ · εⱼₜ with εⱼₜ = √ρ·ηₜ + √(1-ρ)·ξⱼₜ, so corr(εᵢₜ, εⱼₜ) = ρ; with
   * `params.ordered` εₜ = orderedNoise (corr ρ^|i−j|). All draws skewed (gamma), or normal with
   * `params.normal`. With `params.shrink` the region part's gamma shape grows with the volume
   * (regionDraw). With `params.lomax` the region part ξⱼₜ (the AR(1) innovations when
   * ordered) is a standardized sum of Lomax claims (claimNoise); the year shock ηₜ is not.
   */
  function draw(world, r) {
    const { J, T, w, truth, params } = world;
    const rho = params.rho, a = Math.sqrt(Math.max(rho, 0)), b = Math.sqrt(1 - Math.max(rho, 0));
    const tau = Math.sqrt(truth.tau2), sig = truth.sigmaj2.map(Math.sqrt);
    const levels = [], X = [];
    let groupEff = null;
    const nz = params.normal, ns = params.noiseShape;
    if (truth.grp) {
      // μⱼ = μ + τ(√φ γ_g + √(1 − φ) ηⱼ): group effects γ_g and region effects ηⱼ, unit variance (HierarchicalMoments.lean).
      const G = Math.max(...truth.grp) + 1, gam = Array.from({ length: G }, () => r.unit(params.levelShape, nz));
      for (let j = 0; j < J; j++) levels.push(truth.mu + tau * (Math.sqrt(truth.phi) * gam[truth.grp[j]] + Math.sqrt(1 - truth.phi) * r.unit(params.levelShape, nz)));
      groupEff = gam.map((x) => tau * Math.sqrt(truth.phi) * x);
    } else for (let j = 0; j < J; j++) levels.push(truth.mu + tau * r.unit(params.levelShape, nz));
    const withGrp = (d) => (truth.grp ? Object.assign(d, { grp: Object.freeze(truth.grp.slice()) }) : d);
    if (params.ordered) {
      const E = [];
      for (let t = 0; t < T; t++) E.push(orderedNoise(J, Math.max(rho, 0), r, ns, nz, (j) => regionDraw(world, r, j, w[j][t] > 0 ? w[j][t] : 1)));
      for (let j = 0; j < J; j++) X.push(E.map((e, t) => (w[j][t] > 0 ? levels[j] + sig[j] / Math.sqrt(w[j][t]) * e[j] : 0)));
      return { levels, groupEffects: groupEff, data: Object.freeze(withGrp({ w: w.map((row) => Object.freeze(row.slice())), X })) };
    }
    const eta = [];
    for (let t = 0; t < T; t++) eta.push(r.unit(ns, nz));
    for (let j = 0; j < J; j++) {
      const row = [];
      for (let t = 0; t < T; t++) {
        // an unobserved cell (w = 0, before the region's start) still consumes its draw, so the other cells keep their stream
        const eps = a * eta[t] + b * regionDraw(world, r, j, w[j][t] > 0 ? w[j][t] : 1);
        row.push(w[j][t] > 0 ? levels[j] + sig[j] / Math.sqrt(w[j][t]) * eps : 0);
      }
      X.push(row);
    }
    const data = Object.freeze(withGrp({ w: w.map((row) => Object.freeze(row.slice())), X }));
    return { levels, groupEffects: groupEff, data };
  }

  // ---------------------------------------------------------------- shared building blocks

  /**
   * The observed history of each region: Tⱼ = #{t: wⱼₜ > 0} (unobserved cells have volume 0, unequal histories:
   * Unequal.lean's obs j), their average Teff (= T for equal histories; the T in the variance rules of the plug-in
   * thresholds θ̂, ρ̂-taper, which are approximate for ragged data), and whether the histories differ.
   */
  function histLen(data) {
    const n = data.w.map((row) => { let k = 0; for (let t = 0; t < row.length; t++) if (row[t] > 0) k++; return k; }), T = data.w[0].length;
    return { n, Teff: sum(n) / n.length, ragged: n.some((x) => x !== T) };
  }

  /**
   * Short histories, one rule for every fit. A region with a single observed year has a mean but no spread of its own:
   * its noise variance is the pooled σ̂² (fitVC: ζⱼ = 0; sigmaHat: σ̂²/wⱼ* on the diagonal and 0 for its pairs, whose
   * eq. (39) denominator is 0 = the Lean estimator's convention), and the regions with Tⱼ ≥ 2 alone estimate the
   * variances. A region with no observed year cannot enter a fit: the fits refuse it (requireYears), and `onObserved`
   * (used by fitWith) fits the others and gives it their portfolio level μ̂.
   */
  function requireYears(data) {
    const n = histLen(data).n, empty = n.reduce((a, x, j) => (x < 1 ? a.concat(j + 1) : a), []);
    if (empty.length) throw new Error(`region ${empty.join(', ')} has no observed year: leave it out of the fit (fitWith does, and gives it the portfolio level)`);
    if (n.length < 2) throw new Error('only one region has observed years: the level variance needs at least two');
    if (!n.some((x) => x > 1)) throw new Error('no region has two observed years, so the noise variance cannot be estimated');
    return n;
  }

  /** The regions with at least one observed year: their indices and their data (the same object when that is every region). */
  function observedPart(data) {
    const n = histLen(data).n, keep = n.map((_, j) => j).filter((j) => n[j] > 0);
    if (keep.length === n.length) return { keep, data };
    const part = { w: keep.map((j) => data.w[j]), X: keep.map((j) => data.X[j]) };
    if (data.grp) part.grp = keep.map((j) => data.grp[j]);
    return { keep, data: part };
  }

  /**
   * fit(data) when some regions have no observed year: the fit of the others, with the left-out regions at its portfolio
   * level (z = 0, no weight; mean NaN). K and the steps stay those of the fitted regions (`fitted`: their indices).
   */
  function onObserved(data, fit) {
    const part = observedPart(data), J = data.w.length;
    if (part.data === data) return fit(data);
    const f = fit(part.data), at = new Map(part.keep.map((j, k) => [j, k]));
    const mu = f.mu != null ? f.mu + (f.shift || 0) : fitPool(part.data).mu;
    const full = (a, fill) => (Array.isArray(a) ? Array.from({ length: J }, (_, j) => (at.has(j) ? a[at.get(j)] : fill)) : a);
    return derive(f, {
      rates: full(f.rates, mu), means: full(f.means, NaN), z: full(f.z, 0), b: full(f.b, 0), c: full(f.c, 0), fitted: part.keep, weights: null,
      warnings: (f.warnings || []).concat([`${J - part.keep.length} region(s) without an observed year: left out of the fit, rate = the portfolio level`]),
    });
  }

  /** Estimators that read the full table (gain against price, θ covariance) are not yet defined for unequal histories. */
  function requireFull(data, what) {
    if (histLen(data).ragged) throw new Error(`${what} is not defined for unequal history lengths yet`);
  }

  /**
   * Per-pair count nᵢⱼ = |Tᵢⱼ| − Σ_{Tᵢⱼ} wᵢₜ/wᵢ* − Σ_{Tᵢⱼ} wⱼₜ/wⱼ* of eq. (39) for unequal histories (Unequal.count),
   * which replaces T − 2 (equal histories: exactly T − 2; i = j: Tⱼ − 2).
   */
  function pairCounts(data, wt) {
    const J = data.w.length, T = data.w[0].length, N = [];
    let full = true;
    for (let i = 0; i < J && full; i++) { const wi = data.w[i]; for (let t = 0; t < wi.length; t++) if (!(wi[t] > 0)) { full = false; break; } }
    if (full) return data.w.map(() => new Array(J).fill(T - 2));   // aᵢ = wᵢ*, aⱼ = wⱼ*
    for (let i = 0; i < J; i++) {
      N.push([]);
      for (let j = 0; j < J; j++) {
        let n = 0, ai = 0, aj = 0;
        for (let t = 0; t < T; t++) if (data.w[i][t] > 0 && data.w[j][t] > 0) { n++; ai += data.w[i][t]; aj += data.w[j][t]; }
        N[i].push(n - ai / wt[i] - aj / wt[j]);
      }
    }
    return N;
  }

  /**
   * The explanation of a fit (`steps`: names, formulas, values, notes, Lean links) is built when it is first read, not when the
   * fit is computed: studies fit thousands of times and never read it. `build` must only use values that do not change later.
   */
  function withSteps(fit, build) {
    let made;
    return Object.defineProperty(fit, 'steps', { enumerable: true, configurable: true, get: () => made || (made = build()), set: (v) => { made = v; } });
  }
  /** A copy of a fit with other properties, its steps still unread; `build` gives the copy's steps (default: the fit's). */
  function derive(f, props, build) {
    const out = {};
    for (const k in f) if (k !== 'steps') out[k] = f[k];
    return withSteps(Object.assign(out, props), build || (() => f.steps));
  }

  /** Cohort means μ̂ⱼ = Σₜ wⱼₜXⱼₜ / wⱼ* (eq. (29): a = w/w*). */
  function cohortMeans(data) {
    const wt = data.w.map(sum);
    const m = data.X.map((row, j) => { const w = data.w[j]; let s = 0; for (let t = 0; t < row.length; t++) s += w[t] * row[t]; return s / wt[j]; });
    return { wt, m };
  }

  /** The blend μ̂ⱼᵇ = zⱼ μ̂ⱼ + (1 - zⱼ) μ̂ with μ̂ = Σ bⱼ μ̂ⱼ. */
  function blend(m, z, b) {
    const mu = sum(m.map((x, j) => b[j] * x));
    return { mu, rates: m.map((x, j) => z[j] * x + (1 - z[j]) * mu) };
  }

  /**
   * The Core recipe for a known K and τ² (eq. (26)): GLS weights b = K⁻¹1 / 1ᵀK⁻¹1,
   * s² = 1/1ᵀK⁻¹1, zⱼ = (1 - bⱼ)τ² / (Kⱼⱼ - s²).
   */
  function bestBlendWeights(K, tau2) {
    const J = K.length, u = solve(K, new Array(J).fill(1)), tot = sum(u);
    const b = u.map((x) => x / tot), s2 = 1 / tot;
    const z = b.map((bj, j) => (1 - bj) * tau2 / (K[j][j] - s2));
    return { b, z, s2 };
  }

  /**
   * True MSE of the blend of cohort j for a given z and GLS weights b, when the
   * level covariance is τ²I (thesis model): E[(zμ̂ⱼ + (1-z)μ̂ - μⱼ)²].
   */
  function blendMSE(K, tau2, b, s2, j, z) {
    const A = K[j][j] - tau2;                 // Var(μ̂ⱼ - μⱼ)
    const B = s2 - 2 * b[j] * tau2 + tau2;    // Var(μ̂ - μⱼ)
    const C = s2 - b[j] * tau2;               // cov(μ̂ⱼ - μⱼ, μ̂ - μⱼ), using Kb = s²1
    return z * z * A + (1 - z) * (1 - z) * B + 2 * z * (1 - z) * C;
  }

  // ---------------------------------------------------------------- the best linear predictor (Findings 18–20)

  /** The blend as weights on the cohort estimates: z eⱼ + (1 − z) b (Core.linMse_blendWeight). */
  function blendWeight(z, b, j) {
    return b.map((bi, i) => (i === j ? z : 0) + (1 - z) * bi);
  }

  /**
   * Best linear unbiased predictor of μⱼ from all cohort estimates, levels L = τ²I (Finding 18,
   * Core.blupWeight): d* = K⁻¹ℓ + (1 − 1ᵀK⁻¹ℓ) b with ℓ = τ²eⱼ and the GLS weights b.
   */
  const blupWeight = (K, tau2, j) => blupRows(K, tau2, [j])[0];
  /** blupWeight for the cohorts js (default all of them), on one elimination of K. */
  function blupRows(K, tau2, js) {
    const J = K.length, [u, ...ls] = solveMany(K, [new Array(J).fill(1)].concat((js || K.map((_, j) => j)).map((j) => K.map((_, i) => (i === j ? tau2 : 0)))));
    const tot = sum(u), b = u.map((x) => x / tot);
    return ls.map((l) => { const s = sum(l); return l.map((x, i) => x + (1 - s) * b[i]); });
  }

  /** True MSE of Σᵢ dᵢμ̂ᵢ for μⱼ when cov(μ̂) = K and L = τ²I (Core.linMse): dᵀKd − 2τ²dⱼ + τ². */
  function linMse(K, tau2, j, d) {
    let q = 0;
    for (let i = 0; i < d.length; i++) { const di = d[i], Ki = K[i]; for (let k = 0; k < d.length; k++) q += di * Ki[k] * d[k]; }
    return q - 2 * tau2 * d[j] + tau2;
  }

  /**
   * The same with a general level covariance L (group levels): the best z for the GLS weights b,
   * zⱼ = (Bⱼ − Cⱼ)/(Aⱼ + Bⱼ − 2Cⱼ) with Aⱼ = Var(μ̂ⱼ − μⱼ) = Kⱼⱼ − Lⱼⱼ, Bⱼ = Var(μ̂ − μⱼ) = bᵀKb − 2(Lb)ⱼ + Lⱼⱼ,
   * Cⱼ = cov(μ̂ⱼ − μⱼ, μ̂ − μⱼ) = (Kb)ⱼ − (Lb)ⱼ (eq. (7) on these moments; Hierarchical.bestZ_G_eq).
   */
  function blendMomentsL(K, L, b, j) {
    const J = K.length, Kb = K.map((row) => sum(row.map((x, i) => x * b[i]))), Lb = L.map((row) => sum(row.map((x, i) => x * b[i])));
    const bKb = sum(b.map((x, i) => x * Kb[i]));
    return { A: K[j][j] - L[j][j], B: bKb - 2 * Lb[j] + L[j][j], C: Kb[j] - Lb[j], J };
  }
  function bestBlendWeightsL(K, L) {
    const J = K.length, u = solve(K, new Array(J).fill(1)), tot = sum(u), b = u.map((x) => x / tot);
    const z = b.map((_, j) => { const { A, B, C } = blendMomentsL(K, L, b, j), g = A + B - 2 * C; return g > 0 ? (B - C) / g : 0; });
    return { b, z, s2: 1 / tot };
  }
  function blendMSEL(K, L, b, j, z) {
    const { A, B, C } = blendMomentsL(K, L, b, j);
    return z * z * A + (1 - z) * (1 - z) * B + 2 * z * (1 - z) * C;
  }
  /** BLUP of μⱼ with level covariance L (universal kriging, Core.blup_optimal): d* = K⁻¹ℓ + (1 − 1ᵀK⁻¹ℓ)b, ℓ = L eⱼ. */
  function blupWeightL(K, L, j) {
    const J = K.length, u = solve(K, new Array(J).fill(1)), tot = sum(u), b = u.map((x) => x / tot);
    const l = solve(K, L.map((row) => row[j])), s = sum(l);
    return l.map((x, i) => x + (1 - s) * b[i]);
  }
  /** True MSE of Σᵢ dᵢμ̂ᵢ for μⱼ with level covariance L: dᵀKd − 2dᵀLeⱼ + Lⱼⱼ. */
  function linMseL(K, L, j, d) {
    let q = 0;
    for (let i = 0; i < d.length; i++) for (let k = 0; k < d.length; k++) q += d[i] * K[i][k] * d[k];
    return q - 2 * sum(d.map((x, i) => x * L[i][j])) + L[j][j];
  }
  const hasGroups = (world) => !!world.truth.grp;

  /**
   * The noise correlation's spread around I (Finding 20): with R = D^(−½)VD^(−½) the correlation
   * matrix of the noise V = K − τ²I, δ₋ = 1 − λmin(R) and δ₊ = λmax(R) − 1, so that
   * −δ₋ Σvᵢyᵢ² ≤ yᵀVy − Σvᵢyᵢ² ≤ δ₊ Σvᵢyᵢ² (the hypothesis of Core.linMse_damped_le).
   */
  function noiseDeltas(V) {
    const R = V.map((row, i) => row.map((x, k) => (i === k ? 1 : x / Math.sqrt(V[i][i] * V[k][k]))));
    const ev = eigSym(R);
    return { dm: Math.max(0, 1 - ev[0]), dp: Math.max(0, ev[ev.length - 1] - 1) };
  }

  /**
   * Worst-case MSE ratio of a working model that damps the noise correlations by θ, against the
   * best predictor (Core.linMse_damped_le, Kantorovich): (a + A)²/(4aA) with
   * a = (1 − δ₋)/(1 − θδ₋), A = (1 + δ₊)/(1 + θδ₊). θ = 0 ignores the correlation
   * (Core.linMse_ignoreCorr_le_two_sided), θ = 1 is the true model (ratio 1). Infinite if δ₋ ≥ 1.
   */
  function dampedBound(dm, dp, theta) {
    if (!(dm < 1)) return Infinity;
    const a = (1 - dm) / (1 - theta * dm), A = (1 + dp) / (1 + theta * dp);
    return (a + A) * (a + A) / (4 * a * A);
  }

  /**
   * The prices in a world with known parameters (Findings 18–19), per region j, in true MSE:
   *   best   — the best linear unbiased predictor d* (Core.blupWeight_optimal);
   *   blend  — the best blend, eq. (26) (the floor): pays (w − d*)ᵀK(w − d*) (Core.errVar_eq_blupWeight_add);
   *   ignore — Bühlmann–Straub with the true variances, i.e. the predictor of K̃ = diag(τ² + vᵢ)
   *            (Core.blupWeight_diag_eq_blendWeight), at most `bound` × best (Core.linMse_ignoreCorr_le_two_sided).
   * Weighted: Σ wⱼ* MSEⱼ / w**, as the app's error. Reads the truth.
   */
  function correlationPrice(K, tau2, wt, L) {
    // With group levels L (optional): the same prices with ℓ = L eⱼ; "ignore" drops the noise correlation only.
    const J = K.length, Lm = L || K.map((row, i) => row.map((_, k) => (i === k ? tau2 : 0)));
    const V = K.map((row, i) => row.map((x, k) => x - Lm[i][k]));
    const Kd = K.map((row, i) => row.map((x, k) => (i === k ? V[i][i] : 0) + Lm[i][k]));
    const { b, z } = L ? bestBlendWeightsL(K, L) : bestBlendWeights(K, tau2);
    const best = [], blendM = [], ignore = [];
    for (let j = 0; j < J; j++) {
      best.push(linMseL(K, Lm, j, blupWeightL(K, Lm, j)));
      blendM.push(linMseL(K, Lm, j, blendWeight(z[j], b, j)));
      ignore.push(linMseL(K, Lm, j, blupWeightL(Kd, Lm, j)));
    }
    const { dm, dp } = noiseDeltas(V);
    const wall = sum(wt), agg = (a) => sum(a.map((x, j) => wt[j] * x)) / wall;
    return { best, blend: blendM, ignore, dm, dp, bound: dampedBound(dm, dp, 0), weighted: { best: agg(best), blend: agg(blendM), ignore: agg(ignore) } };
  }

  /** correlationPrice of a world: the true K. Reads the truth. */
  function worldPrice(world) {
    return correlationPrice(trueK(world), world.truth.tau2, world.w.map(sum), hasGroups(world) ? world.truth.L : undefined);
  }

  /**
   * What a fitted Bühlmann–Straub τ̂² (eq. (13)) estimates in this world (Finding 49, S94). Exact:
   *   E τ̂² = (Σⱼ wⱼKⱼⱼ − Σᵢⱼ wᵢwⱼKᵢⱼ/w − (J − 1)/J·Σⱼ σⱼ²)/D,  D = w − Σⱼ wⱼ²/w,
   * with K = trueK and E σ̂ⱼ² = σⱼ² (independent years). Split: −c̄, c̄ = Σᵢ≠ⱼ wᵢwⱼCᵢⱼ / Σᵢ≠ⱼ wᵢwⱼ the
   * volume-weighted noise covariance of the cohort means (Model.tauHatBS_unbiased_corr); the same channel
   * for shared group levels (`groups`, Lᵢⱼ in place of Cᵢⱼ); the rest from unequal σⱼ (`spread`,
   * Model.tauHatBS_unbiased_general). Reads the truth.
   */
  function bsTauBias(world) {
    const K = trueK(world), wt = world.w.map(sum), W = sum(wt), J = wt.length, { tau2, sigmaj2, L } = world.truth;
    const D = W - sum(wt.map((x) => x * x)) / W;
    let quad = 0, c = 0, g = 0;
    for (let i = 0; i < J; i++) for (let j = 0; j < J; j++) {
      quad += wt[i] * wt[j] * K[i][j];
      if (i !== j) { c += wt[i] * wt[j] * (K[i][j] - L[i][j]); g += wt[i] * wt[j] * L[i][j]; }
    }
    const Et = (sum(wt.map((x, j) => x * K[j][j])) - quad / W - (J - 1) / J * sum(sigmaj2)) / D;
    const cbar = c / (W * D), groups = -g / (W * D); // Σᵢ≠ⱼ wᵢwⱼ = wD
    return { tau2, Et, cbar, groups, spread: Et - tau2 + cbar - groups };
  }

  /**
   * "Is correlation worth modelling?" from data only (Findings 19–20): δ̂₋, δ̂₊ of corrBS's noise
   * table Σ̂ (one ρ̂, credibility-weighted σ̃ⱼ), and the bounds for ignoring it (θ = 0) and for a
   * fit that keeps a share θ of it (θ = 1: none).
   */
  function correlationIndicator(data, theta) {
    const p = vcEstimate(data), { dm, dp } = noiseDeltas(p.Sig);
    return { rho: p.rho, dm, dp, ignore: dampedBound(dm, dp, 0), damped: theta == null ? null : dampedBound(dm, dp, theta) };
  }

  /**
   * Why held-out comparisons rarely decide (Finding 65; CrossFit.heldOut_gain_div_le, any distribution): a held-out
   * year's mean score is the fit's level MSE M plus the year's noise price N = Σⱼ (wⱼ/W) σⱼ²/wⱼ = Σⱼ σⱼ²/W, the same
   * for every fit. So a fit whose level MSE is at most κ times better gains held out at most (1 − 1/κ)·M/(M + N) of
   * the other's score, and no fit gains more than the level share M/(M + N). Plug-in on corrBS's K̂: M = the blend's
   * level MSE Σⱼ (wⱼ/W) MSEⱼ (eq. (26) on K̂), σ̃ⱼ² for σⱼ², κ̂ = Finding 19's bound for ignoring the correlation
   * (correlationIndicator). `wNext`: the held-out year's volumes (default nextVolumes).
   */
  function levelShare(data, wNext) {
    // regions without an observed year are left out (observedPart); a cell with no volume next year is not scored, so it has no noise price
    const { keep, data: seen } = observedPart(data), f = fitVC(seen), next = wNext ? keep.map((j) => wNext[j]) : nextVolumes(seen), wn = next.map((x) => Math.max(x, 0)), W = sum(wn), { s2 } = bestBlendWeights(f.K, f.tau2);
    const M = sum(f.z.map((z, j) => wn[j] / W * blendMSE(f.K, f.tau2, f.b, s2, j, z)));
    const N = sum(f.sigma2.filter((_, j) => wn[j] > 0)) / W, share = M / (M + N), kappa = correlationIndicator(seen, null).ignore;
    return { M, N, share, kappa, cap: Number.isFinite(kappa) ? (1 - 1 / kappa) * share : share };
  }

  // ---------------------------------------------------------------- next year (G6)

  /** Next year's volumes: the region's mean observed yearly volume wⱼ* / Tⱼ, times a factor (default 1). */
  function nextVolumes(data, factor) {
    const n = histLen(data).n, f = factor == null ? 1 : factor;
    return data.w.map((row, j) => f * sum(row) / n[j]);
  }

  /**
   * Next year's outcome from the world: Yⱼ = μⱼ + σⱼ/√wⱼ,next · εⱼ, the same levels μⱼ and
   * fresh noise of one new year (corr ρ between regions, as in draw), so uncorrelated with
   * this data set and with the levels (the assumptions of Core.Estimates.mse_forecast).
   */
  function drawNext(world, levels, wNext, r) {
    const { params, truth } = world, a = Math.sqrt(Math.max(params.rho, 0)), b = Math.sqrt(1 - Math.max(params.rho, 0));
    if (params.ordered) {
      const e = orderedNoise(levels.length, Math.max(params.rho, 0), r, params.noiseShape, params.normal, (j) => regionDraw(world, r, j, wNext[j]));
      return levels.map((mu, j) => mu + Math.sqrt(truth.sigmaj2[j] / wNext[j]) * e[j]);
    }
    const eta = r.unit(params.noiseShape, params.normal);
    return levels.map((mu, j) => mu + Math.sqrt(truth.sigmaj2[j] / wNext[j]) * (a * eta + b * regionDraw(world, r, j, wNext[j])));
  }

  /**
   * The formulas, written once: the fits' steps (this draw) and RECIPES (the page's Recipe
   * section) both read them, so the recipe is always what the fit computes.
   */
  const F = {
    means: 'μ̂ⱼ = Σₜ wⱼₜ Xⱼₜ / wⱼ*',
    bsSigma: 'σ̂² = (1/J) Σⱼ Σₜ wⱼₜ (Xⱼₜ − μ̂ⱼ)² / (T−1)',
    bsTau: 'τ̂² = (Σⱼ wⱼ*(μ̂ⱼ − μ̄)² − (J−1)σ̂²) / (w** − Σⱼ wⱼ*²/w**)',
    bsZ: 'zⱼ = wⱼ* / (wⱼ* + σ̂²/τ̂²)',
    bOfZ: 'bⱼ = zⱼ / z*',
    rates: 'μ̂ⱼᵇ = zⱼ μ̂ⱼ + (1 − zⱼ) μ̂,  μ̂ = Σⱼ bⱼ μ̂ⱼ',
    sigDiag: 'σ²ⱼⱼ^ = σ̂ⱼ²/wⱼ*,  σ̂ⱼ² = Σₜ wⱼₜ(Xⱼₜ − μ̂ⱼ)²/(T−1)  (eq. (41))',
    sigOff: 'σ²ᵢⱼρᵢⱼ^ = Qᵢⱼ / (Sᵢⱼ + (T−2)wᵢ*wⱼ*/Sᵢⱼ)  (eq. (39))',
    common: 'ĉ = average of σ²ᵢⱼρᵢⱼ^ over the pairs i ≠ j',
    cj: 'ĉⱼ = Σᵢ (δᵢⱼ − wᵢ*/w**) Σ̂ᵢⱼ',
    tau: 'τ̂² = Σⱼ wⱼ*((μ̂ⱼ − μ̄)² − ĉⱼ) / (w** − Σᵢ wᵢ*²/w**)  (eq. (39))',
    damped: 'K̂ = Σ̂ with off-diagonal × θ, + τ̂²⁺ I',
    dampedP: 'K̂ = Σ̂⁺ with off-diagonal × θ, + τ̂²⁺ I',
    psdProj: 'Σ̂⁺ = Σₖ max(λₖ, 0) uₖuₖᵀ  (λₖ, uₖ the eigenvalues and eigenvectors of Σ̂)',
    dampRule: 'θ̂ = r̄²/(r̄² + (1 − r̄²)²/(T−1)), r̄ the average estimated correlation Σ̂ᵢⱼ/√(Σ̂ᵢᵢΣ̂ⱼⱼ) over the pairs',
    taper: 'K̂ᵢⱼ = ρ^|i−j| (Σ̂ + τ̂²⁺ I)ᵢⱼ  (regions in their order)',
    taperP: 'K̂ᵢⱼ = ρ^|i−j| (Σ̂⁺ + τ̂²⁺ I)ᵢⱼ  (regions in their order)',
    taperRule: 'ρ̂ minimises Σ_d n_d [ρ^2d (r̄_d² + (1 − r̄_d²)²/(T−1)) − 2ρ^d r̄_d²], r̄_d the average estimated correlation of the n_d pairs at distance d',
    zEq: 'zⱼ = τ̂² / (τ̂² + v̂ⱼ − θĉ)',
    gls: 'b = K̂⁻¹1 / 1ᵀK̂⁻¹1  (GLS, eq. (25))',
    z26: 'zⱼ = (1 − bⱼ)τ̂² / (K̂ⱼⱼ − s²),  s² = 1/1ᵀK̂⁻¹1  (eq. (26))',
    vcSigma: 'σ̂ⱼ² = Σₜ wⱼₜ(Xⱼₜ − μ̂ⱼ)²/(T−1),  σ̂² = (1/J) Σⱼ σ̂ⱼ²',
    vcW: 'Wⱼ = Aⱼ(σ̂⁴ + β²) + Cⱼκ̄,  Aⱼ = 2Σₛᵣ Gₛᵣ²/(wⱼₛwⱼᵣ), Cⱼ = Σₜ Gₜₜ²/wⱼₜ³ (G the form of σ̂ⱼ²; equal volumes 2/(T−1), 1/(Tw));  (β², κ̄) ≥ 0 from (σ̂ⱼ² − σ̂²)² ≈ β²(1 + Aⱼ) + Aⱼσ̂⁴ + Cⱼκ̄, weights 1/(β² + Wⱼ)²',
    vcTilde: 'σ̃ⱼ² = ζⱼσ̂ⱼ² + (1 − ζⱼ)σ̂²,  ζⱼ = β²/(β² + Wⱼ)',
    vcRho: 'ρ̂ = Σᵢ<ⱼ Qᵢⱼ / Σᵢ<ⱼ σ̃ᵢσ̃ⱼ((T−2) + Sᵢⱼ²/(wᵢ*wⱼ*))',
    vcTau: 'τ̂² = (μ̂ᵀR²μ̂ − tr(R²Σ̂)) / tr(R²),  R = K₀⁻¹ − K₀⁻¹11ᵀK₀⁻¹/(1ᵀK₀⁻¹1),  K₀ = Σ̂ + τ₀²I,  τ₀² = eq. (39)\'s τ̂² (below)  (one-step MINQUE)',
    vcTau39: 'τ̂² = Σⱼ wⱼ*((μ̂ⱼ − μ̄)² − ĉⱼ) / (w** − Σᵢ wᵢ*²/w**),  ĉⱼ = Σᵢ (δᵢⱼ − wᵢ*/w**) Σ̂ᵢⱼ  (eq. (39))',
    vcK: 'K̂ᵢⱼ = ρ̂σ̃ᵢσ̃ⱼSᵢⱼ/(wᵢ*wⱼ*) (i ≠ j),  σ̃ⱼ²/wⱼ* + τ̂² (i = j)',
    blupD: 'd̂ = K̂⁻¹ℓ + (1 − 1ᵀK̂⁻¹ℓ) b,  ℓ = τ̂² eⱼ;  shown: own-data weight d̂ⱼⱼ',
    blupRates: 'rateⱼ = Σᵢ d̂ᵢ μ̂ᵢ',
    vcPooled: 'σ̃ⱼ² = σ̂² for every region (pooled)',
    taperSignal: 'taper when Σ_d n_d [R²(r̄_d² + V_d) − 2R r̄_d² + r̄_d²] < Σ_d n_d [(r̄ − r̄_d)² − V_d/n_d]⁺, R = ρ̂^d, V_d = (1 − r̄_d²)²/(T − 1)',
    blupPrice: 'weight price ≈ rᵀQr per region, r = ΔL̂ⱼ − ΔK̂ d̂*, Qr = K̂⁻¹r − (1ᵀK̂⁻¹r) b̂, against the blend\'s Δz²·gap − 2Δz(1 − z)(eⱼ − b)ᵀΔK b + (1 − z)²(ΔK b)ᵀQ(ΔK b): no sign in general; the cross term 2E[AB] unknown, so not computed',
    blupSpread: 'S = Σⱼ wⱼ*(rateⱼᴮᴸᵁᴾ − rateⱼᵇ)² / w**  (same K̂);  the mix (1 − θ)·blend + θ·BLUP is no worse than the blend iff M₁ − M₀ ≤ (1 − θ)S',
    gainPrice: 'region variances when (MSE on K̂ with one pooled σ̂² − MSE on K̂) / MSE on K̂ > Σⱼ wⱼ* ẑⱼ(1 − ẑⱼ)·2/(T − 1)·MSEⱼ / Σⱼ wⱼ* MSEⱼ',
    balance: 'rateⱼ + D,  D = Σᵢ wᵢ*(μ̂ᵢ − rateᵢ)/w**, the same D for every region',
    balanceAuto: 'balance iff cost̂ = m(g_cf) − m(g_r̄) < 0 on the yearly cells:  m(g) = (G − u)ᵀL̂(G − u) + Σₛ gₛᵀD̂ₛgₛ,  Gᵢ = Σₛ gₛᵢ,  g_cf,ₛ = πₛc̄⁽ˢ⁾ (the cross-fit\'s weights),  g_r̄,ₛᵢ = cᵢwᵢₛ/wᵢ*,  c = Σⱼ uⱼ d̂⁽ʲ⁾,  D̂ₛᵢₖ = (K̂ − L̂)ᵢₖwᵢ*wₖ*/(Sᵢₖ√(wᵢₛwₖₛ)),  uⱼ = wⱼ*/w** (on one volume shape: mse(c̄) − mse(c) on K̂);  bias readout D = L̂cf − Σⱼ uⱼ rateⱼ ± 2·SD on the cells',
    balanceCf: 'rateⱼ + D,  D = L̂cf − Σᵢ wᵢ* rateᵢ/w**,  L̂cf = Σₛ πₛ Σᵢ c̄ᵢ⁽ˢ⁾ Xᵢₛ,  c̄⁽ˢ⁾ = Σⱼ (wⱼ*/w**) d̂⁽ʲ⁾ from the pooled BLUP fitted without year s',
    premium: 'premium = μ̂ⱼᵇ;  forecast error² = MSEⱼ + σ̂ⱼ²/wⱼ,next',
    grpPairs: 'P̂ᵢⱼ = (μ̂ᵢ − μ̂ⱼ)² − (σ²ᵢᵢρᵢᵢ^ + σ²ⱼⱼρⱼⱼ^ − 2σ²ᵢⱼρᵢⱼ^) for i < j (eq. (39) estimates), E P̂ᵢⱼ = 2λ + 2φτ²·[different groups], λ = (1 − φ)τ²',
    grpFirst: 'first pass: W̄, Ā = the averages of P̂ᵢⱼ within and across groups with weights wᵢ*wⱼ*;  λ̂₀ = W̄/2, φτ²₀ = (Ā − W̄)/2',
    grpGLS: '(λ̂, φτ²^) = (XᵀV̂⁻¹X)⁻¹XᵀV̂⁻¹P̂,  rows of X: (2, 2·[different groups]),  V̂ₚq = 2 ĉ(Dₚ, D_q)² + N̂ₚN̂_q·2/(J(T−1))',
    grpK: 'K̂ = Σ̂ + L̂,  L̂ᵢⱼ = λ̂⁺δᵢⱼ + φτ²^⁺·[same group]  (⁺: negative set to 0)',
    grpBlupD: 'd̂ = K̂⁻¹ℓⱼ + (1 − 1ᵀK̂⁻¹ℓⱼ) b,  ℓⱼ = L̂eⱼ (column j of L̂);  shown: own-data weight d̂ⱼⱼ',
    grpChoice: 'groups when Σₛ Σⱼ wⱼₛ(rateⱼ⁽⁻ˢ⁾ − Xⱼₛ)² is smaller with groups than without, rateⱼ⁽⁻ˢ⁾ fitted without year s',
  };

  /**
   * The premium step (PLAN G6, Core.Estimates.mse_forecast): premium = μ̂ⱼᵇ (z unchanged),
   * forecast error = level MSE + σ̂ⱼ²/wⱼ,next. The level MSE is the plug-in g₁₂ⱼ on the fit's
   * K̂, τ̂² (or `levelMSE`, e.g. the jackknife MSEP); σ̂ⱼ² = (K̂ⱼⱼ − τ̂²)·wⱼ*. Null for a fit
   * without parameters (own, pool).
   */
  function premium(fit, data, wNext, levelMSE) {
    if (!fit.K) return null;
    if (fit.K.length !== data.w.length) throw new Error('premium: a region without an observed year has no K̂; give the fit and the data of the fitted regions (fit.fitted)');
    const wt = data.w.map(sum), J = wt.length, tau2 = fit.tau2;
    const { b, s2 } = bestBlendWeights(fit.K, tau2);
    const level = levelMSE || fit.levelMSE || Array.from({ length: J }, (_, j) => blendMSE(fit.K, tau2, b, s2, j, fit.z[j]));
    const noise = wt.map((x, j) => (fit.K[j][j] - tau2) * x / wNext[j]);
    const mse = level.map((g, j) => g + noise[j]);
    const step = {
      name: 'premium', formula: F.premium, values: mse.map(Math.sqrt),
      badge: 'proved', lean: 'Credibility.Core.Estimates.mse_forecast',
      note: `values: forecast error (root) for next year; the same z is optimal for next year (bestZ_forecast_optimal); MSEⱼ ${levelMSE ? 'by the jackknife' : 'plug-in, on K̂ and τ̂² (usually too low)'}`,
    };
    return { premium: fit.rates.slice(), level, noise, mse, typical: mse.map(Math.sqrt), step };
  }

  // ---------------------------------------------------------------- fitted models (data only)

  /**
   * Bühlmann–Straub from data (thesis eq. (13), with the 1/J fix of
   * FINDINGS.md: σ̂² averages the J cohort estimates).
   */
  function fitBS(data) {
    const J = data.X.length, n = requireYears(data);
    const { wt, m } = cohortMeans(data);
    // unobserved cells have w = 0, so they add nothing; σ̂² pools the regions by degrees of freedom Tⱼ − 1 (= the plain mean of σ̂ⱼ² for equal histories)
    const df = sum(n) - J;
    const sigma2 = sum(m.map((mj, j) => sum(data.X[j].map((x, t) => data.w[j][t] * (x - mj) * (x - mj))))) / df;
    const wall = sum(wt), mw = sum(m.map((x, j) => wt[j] * x)) / wall;
    const tauRaw = (sum(m.map((x, j) => wt[j] * (x - mw) * (x - mw))) - (J - 1) * sigma2) /
      (wall - sum(wt.map((x) => x * x)) / wall);
    const warnings = [];
    let tau2 = tauRaw;
    if (tauRaw <= 0) { tau2 = 0; warnings.push('τ̂² ≤ 0, set to 0 (Bühlmann’s truncation): no credibility, every region gets the portfolio level'); }
    const z = wt.map((x) => tau2 > 0 ? x / (x + sigma2 / tau2) : 0);
    const zs = sum(z);
    const b = zs > 0 ? z.map((x) => x / zs) : wt.map((x) => x / wall);
    const res = blend(m, z, b);
    return withSteps({
      means: m, z, b, mu: res.mu, rates: res.rates, warnings, flags: { tauNeg: tauRaw <= 0 }, theta: 0,
      sigma2, tau2, K: wt.map((x, i) => wt.map((_, j) => (i === j ? sigma2 / x + tau2 : 0))),
    }, () => [
      { name: 'region means', formula: F.means, values: m, badge: 'proved', lean: 'Credibility.bs_a' },
      { name: 'σ̂²', formula: F.bsSigma, values: [sigma2], badge: 'proved', lean: 'Credibility.Model.sigRhoHat_self' },
      { name: 'τ̂²', formula: F.bsTau, values: [tauRaw], badge: 'proved', hyp: 'G0', lean: 'Credibility.Model.tauHatBS_unbiased', note: 'classical eq. (13): unbiased when the regions are uncorrelated with a common σ (G0). Under noise correlation it estimates τ² − c̄, c̄ the volume-weighted noise covariance of the region means (Model.tauHatBS_unbiased_corr): in the app\'s simulations c̄ is 13% of τ² at ρ = 0.3, 26% at ρ = 0.6 and half at T = 5, so z comes out too low' },
      { name: 'z', formula: F.bsZ, values: z, badge: 'proved', lean: 'Credibility.bs_z' },
      { name: 'b', formula: F.bOfZ, values: b, badge: 'proved', lean: 'Credibility.bs_b' },
      { name: 'rates', formula: F.rates, values: res.rates, badge: 'proved', lean: 'Credibility.bs_balance' },
    ]);
  }

  /**
   * The residual sum of squares of the weighted two-way fit Xⱼₜ = aⱼ + eₜ (weights wⱼₜ, observed cells only) and its
   * degrees of freedom: cells − cohorts − observed years + the number of parts the cohort–year table falls into (a
   * part shares no year with another). Adding any year effect to the data leaves it unchanged, for any volumes. With
   * wⱼₜ = vⱼuₜ and no empty cell it is (J − 1)(T − 1) times Finding 143's σ̂²_c (YearShift.contrastVar_eq_centred).
   */
  function twoWayResidual(data) {
    const { wt, m } = cohortMeans(data), J = data.X.length, T = data.X[0].length;
    const years = data.w[0].map((_, t) => t).filter((t) => data.w.some((row) => row[t] > 0)), Y = years.length;
    // parts of the table: union-find over the years a cohort links
    const root = years.map((_, a) => a), find = (a) => { while (root[a] !== a) a = root[a] = root[root[a]]; return a; };
    let cells = 0;
    for (let j = 0; j < J; j++) {
      let first = -1;
      years.forEach((t, a) => { if (!(data.w[j][t] > 0)) return; cells++; if (first < 0) first = a; else root[find(a)] = find(first); });
    }
    // normal equations of the year effects after the cohort effects are solved out; one year of each part is 0
    const free = years.map((_, a) => a).filter((a) => find(a) !== a), parts = Y - free.length;
    const M = free.map((a) => free.map((c) => (a === c ? sum(data.w.map((row) => row[years[a]])) : 0) - sum(data.w.map((row, j) => row[years[a]] * row[years[c]] / wt[j]))));
    const rhs = free.map((a) => sum(data.w.map((row, j) => (row[years[a]] > 0 ? row[years[a]] * (data.X[j][years[a]] - m[j]) : 0))));
    const sol = free.length ? solve(M, rhs) : [], e = new Array(T).fill(0);
    free.forEach((a, i) => { e[years[a]] = sol[i]; });
    let rss = 0;
    for (let j = 0; j < J; j++) {
      const w = data.w[j], ebar = sum(w.map((x, t) => x * e[t])) / wt[j];
      for (let t = 0; t < T; t++) if (w[t] > 0) rss += w[t] * (data.X[j][t] - m[j] - e[t] + ebar) ** 2;
    }
    return { rss, df: cells - J - Y + parts, parts, years };
  }

  /**
   * How far the volumes are from wⱼₜ = vⱼuₜ: the largest share of a cohort's volume that would have to move to another
   * year to give it the portfolio's year profile (0 exactly in proportion; a year a cohort lacks counts).
   */
  function profileGap(data) {
    const wt = data.w.map(sum), wall = sum(wt), u = data.w[0].map((_, t) => sum(data.w.map((row) => row[t])) / wall);
    return Math.max(...data.w.map((row, j) => sum(row.map((x, t) => Math.abs(x / wt[j] - u[t]))) / 2));
  }

  /**
   * Bühlmann–Straub with a year-centred noise variance (Finding 143; opt-in, named fit BSy/1): σ̂² is the residual
   * variance after a cohort effect and a year effect, so a common year effect is not booked as noise. Means, τ̂²
   * (eq. (13), cut at 0), z, b and rates as in fitBS. Proved only for complete data with volumes vⱼuₜ; elsewhere the
   * fit still runs and its `notes` say what is not proved.
   */
  function fitBSYear(data) {
    const J = data.X.length;
    requireYears(data);
    const { wt, m } = cohortMeans(data), r = twoWayResidual(data);
    if (!(r.df > 0)) throw new Error('BS with a year-centred noise variance needs a degree of freedom left after one effect per cohort and per year: at least two cohorts that share at least two years');
    const sigma2 = r.rss / r.df;
    const wall = sum(wt), mw = sum(m.map((x, j) => wt[j] * x)) / wall;
    const tauRaw = (sum(m.map((x, j) => wt[j] * (x - mw) * (x - mw))) - (J - 1) * sigma2) /
      (wall - sum(wt.map((x) => x * x)) / wall);
    const warnings = [], gap = profileGap(data), proportional = gap <= 1e-9;
    let tau2 = tauRaw;
    if (tauRaw <= 0) { tau2 = 0; warnings.push('τ̂² ≤ 0, set to 0 (Bühlmann’s truncation): no credibility, every region gets the portfolio level'); }
    const z = wt.map((x) => tau2 > 0 ? x / (x + sigma2 / tau2) : 0);
    const zs = sum(z);
    const b = zs > 0 ? z.map((x) => x / zs) : wt.map((x) => x / wall);
    const res = blend(m, z, b);
    const notes = ['σ̂² leaves out the swings from year to year that all cohorts share: a stated error of next year’s result lacks them, and the rates are on the average level of the years fitted on.'];
    if (!proportional) notes.push(`A year effect is not proved harmless here: the volumes are not in proportion (a cohort’s share of volume by year differs from the portfolio’s by up to ${(100 * gap).toFixed(1)}%, or a year is missing). σ̂² still does not see a year effect, but the cohort means take different amounts of it, so τ̂², z and the differences between rates can move with it (Finding 143 (g)).`);
    if (r.parts > 1) warnings.push(`the cohorts fall into ${r.parts} groups with no year in common: their means are on different years, so a year effect goes straight into the differences between the groups`);
    return {
      means: m, z, b, mu: res.mu, rates: res.rates, warnings, notes, flags: { tauNeg: tauRaw <= 0, proportional }, theta: 0,
      sigma2, tau2, tauRaw, df: r.df, profileGap: gap, K: wt.map((x, i) => wt.map((_, j) => (i === j ? sigma2 / x + tau2 : 0))), steps: [],
    };
  }

  /** Each region on its own: z = 1. */
  function fitOwn(data) {
    const { m } = cohortMeans(data);
    return { means: m, z: m.map(() => 1), b: null, mu: null, rates: m.slice(), warnings: [], flags: {}, steps: [] };
  }

  /** One tariff for all: z = 0, the volume-weighted portfolio mean. */
  function fitPool(data) {
    const { wt, m } = cohortMeans(data);
    const wall = sum(wt), mu = sum(m.map((x, j) => wt[j] * x)) / wall;
    return { means: m, z: m.map(() => 0), b: wt.map((x) => x / wall), mu, rates: m.map(() => mu), warnings: [], flags: {}, steps: [] };
  }

  /**
   * The thesis estimators from data, eq. (39) (the display summarising §2.8):
   * Σ̂ᵢⱼ = σ²ᵢⱼρᵢⱼ^ = Σₜ √(wᵢₜwⱼₜ)(Xᵢₜ − μ̂ᵢ)(Xⱼₜ − μ̂ⱼ) / (Sᵢⱼ + (T−2)wᵢ* wⱼ* / Sᵢⱼ),
   * Sᵢⱼ = Σₜ √(wᵢₜwⱼₜ). On the diagonal this is σ̂ⱼ²/wⱼ* (eq. (41)).
   */
  function sigmaHat(data) {
    const nj = requireYears(data), J = data.X.length, T = data.X[0].length, { wt, m } = cohortMeans(data), N = pairCounts(data, wt);
    const S = [], Sig = [];
    let q0 = 0;   // the pooled residual sum of squares, for regions with one observed year
    for (let i = 0; i < J; i++) {
      S.push([]); Sig.push([]);
      for (let j = 0; j < J; j++) {
        let s = 0, q = 0;
        for (let t = 0; t < T; t++) {
          const r = Math.sqrt(data.w[i][t] * data.w[j][t]);
          s += r; q += r * (data.X[i][t] - m[i]) * (data.X[j][t] - m[j]);
        }
        if (i === j && nj[j] > 1) q0 += q;
        // no common year (s = 0) or a region with one year (its residual is 0): nothing is known about the pair's covariance, the entry is 0 (as in the Lean estimator, den = 0)
        S[i].push(s); Sig[i].push(s > 0 && nj[i] > 1 && nj[j] > 1 ? q / (s + N[i][j] * wt[i] * wt[j] / s) : 0);
      }
    }
    const df = sum(nj) - J;
    for (let j = 0; j < J; j++) if (nj[j] < 2) Sig[j][j] = q0 / df / wt[j];
    return { wt, m, S, Sig };
  }

  /**
   * ĉⱼ = Σᵢ (δᵢⱼ − wᵢ* / w**) Σ̂ᵢⱼ and τ̂² = Σⱼ wⱼ*((μ̂ⱼ − μ̄)² − ĉⱼ) / (w** − Σᵢ wᵢ*² / w**),
   * eq. (39), for any table Σ̂ (the full one, or the common-covariance one).
   */
  function thesisTau(m, wt, Sig) {
    const J = m.length, wall = sum(wt), mw = sum(m.map((x, i) => wt[i] * x)) / wall;
    const c = [];
    for (let j = 0; j < J; j++) {
      let s = 0;
      for (let i = 0; i < J; i++) s += ((i === j ? 1 : 0) - wt[i] / wall) * Sig[i][j];
      c.push(s);
    }
    const num = sum(m.map((x, j) => wt[j] * ((x - mw) * (x - mw) - c[j])));
    return { c, tau2: num / (wall - sum(wt.map((x) => x * x)) / wall) };
  }

  /**
   * The precision-weighted moment equation for τ² (Fay–Herriot / Paule–Mandel, literature §10o), with the
   * noise table Σ̂ (correlations included): Q(τ²) = rᵀK(τ²)⁻¹r = J − 1, K(τ²) = Σ̂ + τ²I, r = m − 1μ̂_GLS(τ²).
   * With the true Σ, E Q(τ²) = J − 1 exactly for any distribution (first and second moments only). Q falls in
   * τ² (dQ/dτ² = −rᵀK⁻²r, the μ̂ term vanishing at the GLS optimum), so the root is found by bisection;
   * 0 when Q(0) ≤ J − 1 (no root: truncated as eq. (40)).
   */
  function fhTau(m, Sig) {
    const J = m.length;
    const Q = (t2) => {
      const K = addDiag(Sig, t2), one = m.map(() => 1), Ki1 = solve(K, one), Kim = solve(K, m);
      const mu = sum(Kim) / sum(Ki1);
      return sum(m.map((x, j) => (x - mu) * (Kim[j] - mu * Ki1[j])));
    };
    const target = J - 1, q0 = Q(0);
    if (!(q0 > target)) return 0;
    const mbar = sum(m) / J;
    let lo = 0, hi = sum(m.map((x) => (x - mbar) ** 2)) / target + Math.max(...Sig.map((row, j) => row[j]));
    while (Q(hi) > target) hi *= 2;
    for (let it = 0; it < 100 && hi - lo > 1e-14 * hi; it++) { const mid = (lo + hi) / 2; if (Q(mid) > target) lo = mid; else hi = mid; }
    return (lo + hi) / 2;
  }

  /**
   * One-step MINQUE of τ² (Rao; Finding 111; studies/LOG.md S167) in the model m ~ (μ1, Σ̂ + τ²I) with the noise table Σ̂ taken
   * as given, started at the prior τ₀²: with K₀ = Σ̂ + τ₀²I and R = K₀⁻¹ − K₀⁻¹11ᵀK₀⁻¹/(1ᵀK₀⁻¹1) (so Rm = K₀⁻¹r, r the GLS residuals),
   *   τ̂² = (mᵀR²m − tr(R²Σ̂)) / tr(R²).
   * Unbiased for τ² for any prior τ₀² when Σ̂ is unbiased; with τ₀² = the true τ² it is the minimum-variance (zero fourth
   * cumulant) invariant unbiased quadratic fit. Not truncated (the caller truncates at 0, as eq. (40)). Distribution-free.
   */
  function minqueTau(m, Sig, tau0) {
    const J = m.length, K = addDiag(Sig, tau0);
    const [Ki1, ...Ki] = solveMany(K, [m.map(() => 1)].concat(m.map((_, j) => m.map((_, i) => (i === j ? 1 : 0))))), d = sum(Ki1);   // Ki: columns of K₀⁻¹ (symmetric)
    const R = Ki.map((row, i) => row.map((x, j) => x - Ki1[i] * Ki1[j] / d));
    const Rm = R.map((row) => sum(row.map((x, j) => x * m[j])));
    let trR2 = 0, trR2S = 0;
    for (let i = 0; i < J; i++) for (let j = 0; j < J; j++) { let a = 0; for (let k = 0; k < J; k++) a += R[i][k] * R[k][j]; trR2 += i === j ? a : 0; trR2S += a * Sig[j][i]; }
    return (sum(Rm.map((x) => x * x)) - trR2S) / trR2;
  }

  /** A with its off-diagonal entries multiplied by θ (Lean: shrinkOffDiag). */
  function shrinkOffDiag(theta, A) {
    return A.map((row, i) => row.map((x, j) => (i === j ? x : theta * x)));
  }
  const addDiag = (A, d) => A.map((row, i) => row.map((x, j) => (i === j ? x + d : x)));
  /** Positive semidefinite, numerically: Cholesky of A + ε·tr(A)/n·I. */
  function isPSD(A) {
    const n = A.length, tr = A.reduce((s, row, i) => s + row[i], 0);
    return cholesky(addDiag(A, 1e-12 * Math.abs(tr) / n + 1e-300)) !== null;
  }

  /** The distance taper ρ^|tᵢ − tⱼ| for cohorts at positions t (Lean: distTaper); t = 0…J−1 by default. */
  function distTaper(rho, J, t) {
    const pos = t || Array.from({ length: J }, (_, j) => j);
    return pos.map((ti) => pos.map((tj) => Math.pow(rho, Math.abs(ti - tj))));
  }
  const hadamard = (R, A) => A.map((row, i) => row.map((x, j) => R[i][j] * x));

  /**
   * The taper's ρ by the plug-in criterion of the damping study (studies/LOG.md S3 and
   * "What a distribution-free theorem can say"): on the correlation scale, a taper Rᵢⱼ = ρ^dᵢⱼ
   * turns the estimate r̂ᵢⱼ into Rᵢⱼr̂ᵢⱼ, with expected loss Σᵢ<ⱼ E(Rᵢⱼr̂ᵢⱼ − rᵢⱼ)²
   *   = Σᵢ<ⱼ [Rᵢⱼ²(rᵢⱼ² + Vᵢⱼ) − 2Rᵢⱼ rᵢⱼ²] + const.
   * Plug-ins: rᵢⱼ² by r̄_d², the average estimated correlation over the pairs at distance d (as S3
   * uses ρ̄ over all pairs), and Vᵢⱼ by (1 − r̄_d²)²/(T − 1). Minimised over ρ ∈ [0, 1] on a grid
   * of 0.001. With every pair at distance 1 (the damping taper) the minimiser is S3's
   * θ̂ = r̄²/(r̄² + (1 − r̄²)²/(T − 1)). Data only, nothing to tune.
   * Returns { rho, lags: [{ d, n, r }] }.
   */
  function taperRho(Sig, T, dist) {
    const J = Sig.length, by = new Map();
    for (let i = 0; i < J; i++) for (let j = i + 1; j < J; j++) {
      const d = dist(i, j), r = Sig[i][j] / Math.sqrt(Sig[i][i] * Sig[j][j]);
      if (!by.has(d)) by.set(d, { d, n: 0, s: 0 });
      const g = by.get(d); g.n++; g.s += r;
    }
    const lags = [...by.values()].sort((a, b) => a.d - b.d).map((g) => ({ d: g.d, n: g.n, r: Math.max(-1, Math.min(1, g.s / g.n)) }));
    const terms = lags.map((g) => { const S = g.r * g.r; return { d: g.d, n: g.n, S, V: (1 - S) ** 2 / (T - 1) }; });
    const loss = (rho) => sum(terms.map((g) => { const R = Math.pow(rho, g.d); return g.n * (R * R * (g.S + g.V) - 2 * R * g.S); }));
    let best = 0, bl = loss(0);
    for (let k = 1; k <= 1000; k++) { const x = k / 1000, l = loss(x); if (l < bl - 1e-15) { bl = l; best = x; } }
    return { rho: best, lags };
  }

  /**
   * Data-side signal for the BLUP taper (studies/runs/taper-signal.js): does the estimated correlation
   * fall with distance? Both candidate tables are judged by S3's plug-in loss per pair of the
   * correlation table, with the same two parameters per lag (r̄_d, V_d = (1 − r̄_d²)²/(T − 1)):
   *   taper  (each r̂ᵢⱼ times ρ̂^d, ρ̂ = taperRho):  Σ_d n_d [R²(r̄_d² + V_d) − 2R r̄_d² + r̄_d²], R = ρ̂^d;
   *   common (each r̂ᵢⱼ replaced by r̄, as corrBS):  Σ_d n_d [(r̄ − r̄_d)² − V_d/n_d]₊,
   * r̄ the mean over all pairs (the noise of r̄_d removed from the squared gap, pairs taken as
   * independent). Prefers the taper when its loss is smaller. No tuning constant.
   */
  function taperSignal(data) {
    const est = sigmaHat(data), Sig = est.Sig, T = histLen(data).Teff;
    const tr = taperRho(Sig, T, (i, j) => Math.abs(i - j)), lags = tr.lags;
    const np = sum(lags.map((g) => g.n)), rbar = sum(lags.map((g) => g.n * g.r)) / np;
    const V = (r) => (1 - r * r) ** 2 / (T - 1);
    const lossTaper = sum(lags.map((g) => { const R = Math.pow(tr.rho, g.d), S = g.r * g.r; return g.n * (R * R * (S + V(g.r)) - 2 * R * S + S); }));
    const lossCommon = sum(lags.map((g) => g.n * Math.max((rbar - g.r) ** 2 - V(g.r) / g.n, 0)));
    return { rho: tr.rho, rbar, lags, lossTaper, lossCommon, preferTaper: lossTaper < lossCommon };
  }

  /**
   * Law (a), the first-order price of fitting Bühlmann–Straub's z, relative to (1 − z)τ², exact in the
   * balanced world with fourth cumulants (Cumulants.bsPrice_of_balanced_cumulants):
   *   (1 − 1/J)(1 − z)/z · [2/(J(T − 1)) + 2/(J − 1) + γL z²/J + γN z²/(JT)],
   * γN = κN/σ⁴ the excess kurtosis of the noise, γL = κL/τ⁴ that of the levels (κL/(Js²) = γL z²/J,
   * s = τ² + σ²/(wT) = τ²/z). With γL = γN = 0 it is (2/J)(1 + (J − 1)/(J(T − 1)))(1 − z)/z
   * (bsPrice_of_balanced), below the old bound (2/J)·T/(T − 1)·(1 − z)/z (bsPrice_le_of_balanced).
   */
  function bsPriceLaw(z, J, T, gammaL, gammaN) {
    return (1 - 1 / J) * (1 - z) / z * (2 / (J * (T - 1)) + 2 / (J - 1) + (gammaL || 0) * z * z / J + (gammaN || 0) * z * z / (J * T));
  }

  /**
   * The first-order cross term 2E[AB] of the Bühlmann–Straub plug-in for region j, any volumes
   * (Cumulants.crossTerm_bs_of_cumulants, Finding 38): one noise variance σ², level variance τ², fourth
   * cumulants κL of a level and κN/wᵢₜ² of a cell's noise (κN = γN σ⁴, κL = γL τ⁴), D = σ² estimated.
   * With Wᵢ = Σₜwᵢₜ, k = σ²/τ², zᵢ = Wᵢ/(Wᵢ + k), bᵢ = zᵢ/Σz, S = Σz(1 − z), hᵢ = Σₜ(wᵢₜ/Wᵢ)², c = W − ΣWᵢ²/W:
   *   αᵢ = zⱼδᵢⱼ + (1 − zⱼ)bᵢ,  λᵢ = −(zⱼ(1 − zⱼ)(δᵢⱼ − bᵢ) + (1 − zⱼ)(zᵢ(1 − zᵢ) − Sbᵢ)/Σz),
   *   T_P = κN/(J(T − 1)) Σᵢ αᵢλᵢ(1 − hᵢ)/Wᵢ,  T_B = Σᵢ λᵢ(1 − Wᵢ/W)(κL Wᵢ(αᵢ − δᵢⱼ) + κN hᵢαᵢ/Wᵢ),
   *   2E[AB] = 2((1/σ² + (J − 1)/(cτ²)) T_P − T_B/(cτ²)).
   * Returns { level, noise } per unit κL and κN (the term is linear in both): 2E[AB] = κL·level + κN·noise.
   */
  function crossTermBS(w, sigma2, tau2, j) {
    const J = w.length, T = w[0].length, W = w.map(sum), Wt = sum(W), k = sigma2 / tau2;
    const z = W.map((x) => x / (x + k)), Z = sum(z), b = z.map((x) => x / Z), S = sum(z.map((x) => x * (1 - x)));
    const h = w.map((row, i) => sum(row.map((x) => (x / W[i]) ** 2)));
    const c = Wt - sum(W.map((x) => x * x)) / Wt, d = (i) => (i === j ? 1 : 0);
    const al = b.map((bi, i) => z[j] * d(i) + (1 - z[j]) * bi);
    const la = b.map((bi, i) => -(z[j] * (1 - z[j]) * (d(i) - bi) + (1 - z[j]) * (z[i] * (1 - z[i]) - S * bi) / Z));
    const tP = sum(al.map((a, i) => a * la[i] * (1 - h[i]) / W[i])) / (J * (T - 1)); // per unit κN
    const tBL = sum(la.map((l, i) => l * (1 - W[i] / Wt) * W[i] * (al[i] - d(i))));     // per unit κL
    const tBN = sum(la.map((l, i) => l * (1 - W[i] / Wt) * h[i] * al[i] / W[i]));       // per unit κN
    const f = 1 / sigma2 + (J - 1) / (c * tau2);
    return { level: -2 * tBL / (c * tau2), noise: 2 * (f * tP - tBN / (c * tau2)) };
  }

  /**
   * Standard errors of the BS fit's variance components (Finding 108, Cumulants.covariance_henderson): σ̂² = P and τ̂² = (B − (J − 1)P)/c are
   * Henderson-type quadratic forms Q = Σₘ cₘ(uₘ·X)² in the independent primitives (levels with variance τ², cells with σ²/wⱼₜ), so
   * Cov(Q, Q') = Σₘₘ' cₘcₘ' [2(uₘᵀC uₘ')² + Σₚ κₚ uₘₚ²u'ₘ'ₚ²] (fourth cumulants κ: γLτ⁴ for a level, γNσ⁴/wⱼₜ² for a cell; no third
   * cumulants, no fixed effects). Any volumes, before τ̂²'s truncation at 0. Returns { sigma2, tau2 } (standard deviations) and `gaussian`
   * (the same with γL = γN = 0, the usual normal-theory error that skewed or heavy-tailed claims push up).
   */
  function bsSE(w, sigma2, tau2, gammaL, gammaN) {
    const J = w.length, T = w[0].length, W = w.map(sum), Wall = sum(W), n = J + J * T, cell = (i, t) => J + i * T + t, c = Wall - sum(W.map((x) => x * x)) / Wall;
    const a = w.map((r, i) => r.map((x) => x / W[i])), Cd = new Float64Array(n);
    for (let i = 0; i < J; i++) { Cd[i] = tau2; for (let t = 0; t < T; t++) Cd[cell(i, t)] = sigma2 / w[i][t]; }
    const forms = [[], []];
    for (let i = 0; i < J; i++) for (let t = 0; t < T; t++) { const u = new Float64Array(n); for (let s = 0; s < T; s++) u[cell(i, s)] = (s === t ? 1 : 0) - a[i][s]; forms[0].push({ c: w[i][t] / (J * (T - 1)), u }); }
    for (let i = 0; i < J; i++) {
      const u = new Float64Array(n), beta = W.map((x, l) => (l === i ? 1 : 0) - x / Wall);
      for (let l = 0; l < J; l++) { u[l] = beta[l]; for (let t = 0; t < T; t++) u[cell(l, t)] = beta[l] * a[l][t]; }
      forms[1].push({ c: W[i], u });
    }
    const cov = (A, B, gL, gN) => {
      let tot = 0;
      for (const f of A) for (const g of B) {
        let cr = 0, k4 = 0;
        for (let p = 0; p < n; p++) {
          const x = f.u[p], y = g.u[p];
          if (!x || !y) continue;
          cr += x * Cd[p] * y;
          const kp = p < J ? gL * tau2 * tau2 : gN * Cd[p] * Cd[p];
          k4 += kp * x * x * y * y;
        }
        tot += f.c * g.c * (2 * cr * cr + k4);
      }
      return tot;
    };
    const se = (gL, gN) => {
      const v00 = cov(forms[0], forms[0], gL, gN), v01 = cov(forms[0], forms[1], gL, gN), v11 = cov(forms[1], forms[1], gL, gN);
      return { sigma2: Math.sqrt(Math.max(v00, 0)), tau2: Math.sqrt(Math.max(v11 - 2 * (J - 1) * v01 + (J - 1) ** 2 * v00, 0)) / c };
    };
    return Object.assign(se(gammaL || 0, gammaN || 0), { gaussian: se(0, 0) });
  }

  /**
   * Noise shape from the pooled within-region residuals scaled by √w: rⱼₜ = √wⱼₜ(Xⱼₜ − μ̂ⱼ) = (Mε)ₜ with
   * εₜ = √wⱼₜ·noise (variance σⱼ², third and fourth cumulants κ₃ⱼ, κ₄ⱼ) and M = I − vvᵀ, vₜ = √aₜ,
   * aₜ = wⱼₜ/wⱼ*. For independent years (Cumulants: moments of quadratic forms)
   *   E Σₜ rₜ⁴ = 3σ⁴ Σₜ Mₜₜ² + κ₄ Σₜₛ Mₜₛ⁴,  E (Σₜ rₜ²)² = σ⁴((Tⱼ − 1)² + 2(Tⱼ − 1)) + κ₄ Σₜ Mₜₜ²,
   *   E Σₜ rₜ³ = κ₃ Σₜₛ Mₜₛ³,
   * all sums over region j's Tⱼ observed years (wⱼₜ > 0; unequal histories: M is Tⱼ × Tⱼ, idempotent with
   * trace Tⱼ − 1, so the same identities hold with T → Tⱼ), solved per region for unbiased σ⁴ⱼ, κ₄ⱼ (and κ₃ⱼ,
   * σ̂ⱼ² = Σrₜ²/(Tⱼ − 1)); the third moments use regions with Tⱼ ≥ 3, the fourth Tⱼ ≥ 4 (at Tⱼ = 3 σ⁴ and κ₄
   * cannot be told apart: noiseCumulants); pooled as ratios of sums:
   *   skew = Σⱼ κ̂₃ⱼ / Σⱼ σ̂ⱼ³,  kurt (excess, γ̂N) = Σⱼ κ̂₄ⱼ / Σⱼ σ̂⁴ⱼ
   * (`regions`: noiseCumulants, per region).
   * Standard errors of the normal case √(6/N), √(24/N₄), N (N₄) = Σⱼ Tⱼ residuals of the regions used: under skewed noise one draw's
   * γ̂N spreads far wider (gamma noise with kurtosis 3, J = 8, T = 10: mean 2.8, median 1.5, SD ≈ 4.5;
   * T = 5: mean 5.3), and the skewness reads about 20% low (σ̂ⱼ rises with a skewed draw). Year shocks shared across
   * regions are part of each region's noise here (they make the residuals of different regions
   * dependent, so the SEs are then too small). Null when no region has Tⱼ ≥ 4 or the pooled σ⁴ is not positive.
   */
  function noiseShape(data) {
    const regions = noiseCumulants(data), U = regions.filter(Boolean), U4 = U.filter((x) => x.n > 3);
    const k3 = sum(U.map((x) => x.k3)), s3 = sum(U.map((x) => Math.pow(x.s2, 1.5))), N = sum(U.map((x) => x.n));
    const k4 = sum(U4.map((x) => x.k4)), s4 = sum(U4.map((x) => x.s4)), N4 = sum(U4.map((x) => x.n));
    if (!(s4 > 0) || !(s3 > 0)) return null;
    return { N, N4, skew: k3 / s3, skewSE: Math.sqrt(6 / N), kurt: k4 / s4, kurtSE: Math.sqrt(24 / N4), regions };
  }

  /**
   * noiseShape's per-region estimates { n = Tⱼ, s2, s4, k4, k3 }, each unbiased; always defined (null where Tⱼ < 3).
   * s4, k4 are NaN where Tⱼ = 3: the 2 × 2 system is singular (det = 3(Σ Mₜₜ²)² − (Tⱼ² − 1)Σ Mₜₛ⁴ = 0 for equal
   * volumes, since three residuals with Σ rₜ = 0 have Σ rₜ⁴ = (Σ rₜ²)²/2) and near-singular otherwise.
   */
  function noiseCumulants(data) {
    const J = data.X.length, regions = [];
    for (let j = 0; j < J; j++) {
      // Observed cells only (wⱼₜ > 0): M is Tⱼ × Tⱼ with trace Tⱼ − 1 (an unobserved cell would add Mₜₜ = 1).
      const ts = obsYears(data, j), n = ts.length;
      if (n < 3) { regions.push(null); continue; }
      const wj = ts.map((t) => data.w[j][t]), ws = sum(wj), a = wj.map((x) => x / ws);
      const mu = sum(ts.map((t, k) => a[k] * data.X[j][t])), r = ts.map((t, k) => Math.sqrt(wj[k]) * (data.X[j][t] - mu));
      const M = (t, s) => (t === s ? 1 : 0) - Math.sqrt(a[t] * a[s]);
      let mm = 0, c4 = 0, c3 = 0;
      for (let t = 0; t < n; t++) { mm += M(t, t) ** 2; for (let s = 0; s < n; s++) { c4 += M(t, s) ** 4; c3 += M(t, s) ** 3; } }
      const A = sum(r.map((x) => x ** 4)), R2 = sum(r.map((x) => x * x)), B = R2 * R2, n2 = (n - 1) * (n - 1) + 2 * (n - 1);
      const det = 3 * mm * mm - c4 * n2;
      const f4 = n > 3;
      regions.push({ n, s2: R2 / (n - 1), s4: f4 ? (A * mm - c4 * B) / det : NaN, k4: f4 ? (3 * mm * B - n2 * A) / det : NaN, k3: sum(r.map((x) => x ** 3)) / c3 });
    }
    return regions;
  }

  /** Region j's observed years {t: wⱼₜ > 0} (Unequal.lean's obs j), in order. */
  function obsYears(data, j) {
    return data.w[j].reduce((acc, x, t) => (x > 0 && acc.push(t), acc), []);
  }

  /**
   * Gain against price (studies/PLAN.md Pending; studies/LOG.md S53–S56), from the data only. On
   * corrBS's fitted table K̂, τ̂² (taken as the truth), the exact oracle gains in MSE, as fractions of the
   * best blend's MSE (`floor`):
   *   corrBS over BS (BS's weights at its limiting σ², τ² under K̂), BLUP over the blend, and region
   *   variances σ̃ⱼ² over one pooled σ̄² (the same K̂ with σ̄² in every region);
   * and the first-order prices of S56 (relative to the floor, per region, floor-weighted):
   *   fitting BS at all: law (a) in its exact balanced form, bsPriceLaw (with the noise kurtosis γ̂N of
   *   noiseShape and the level kurtosis `opts.gammaL`, a sensitivity, default 0); `fitBSNormal` without
   *   the kurtosis terms;  own variances ≈ zⱼ(1 − zⱼ)·2/(T − 1) (law (b): the proved upper bound,
   *   Cumulants.ownPrice_sub_pooled_le_of_balanced; the exact balanced form is (1 − 1/J)² times it,
   *   Cumulants.ownPrice_sub_pooled_of_balanced, `opts.lawB = 'exact'`; S57 kept the bound: same mean
   *   regret, worst case 3.3 against 4.9, the slack offsetting the law's understatement at low z;
   *   that was corrBS/1: with corrBS/3 the exact form does better and neither beats corrBS, S58 and S228).
   * Estimating one ρ is nearly free (S54). The BLUP uses the same K̂ as the blend but reads its errors
   * differently: its extra weight price has no sign (Finding 45, BlupPrice.lean, F.blupPrice) and the cross
   * term is unknown, so it gets no verdict here (S74: the BLUP wins unbalanced). The trade-off decided is the
   * variances: verdict 'region' when their gain exceeds their price, else 'pooled'.
   * `valid`: share of the volume in regions with ẑⱼ ≥ 0.5, where the price laws hold (S56).
   * Returns null when τ̂² = 0 (no credibility to trade).
   */
  function gainPrice(data, opts) {
    requireFull(data, 'gainPrice (corrBS g/p)');
    const gammaL = (opts && opts.gammaL) || 0;
    const f = fitVC(data), J = f.means.length, T = data.X[0].length, wt = data.w.map(sum), wall = sum(wt);
    const K = f.K, t2 = f.tau2;
    if (!(t2 > 0)) return null;
    const blendRows = (Kx) => { const { b, z } = bestBlendWeights(Kx, t2); return z.map((zj, j) => b.map((bi, i) => (i === j ? zj : 0) + (1 - zj) * bi)); };
    const avg = (D) => sum(D.map((d, j) => wt[j] * linMse(K, t2, j, d))) / wall;
    const floorJ = blendRows(K).map((d, j) => linMse(K, t2, j, d)), floor = sum(floorJ.map((x, j) => wt[j] * x)) / wall;
    const blup = avg(blupRows(K, t2));
    // BS at its limits under K̂: σ²_BS = mean σ̃ⱼ² (within-region residuals are unbiased for each σⱼ²),
    // τ²_BS = (E B − (J − 1)σ²_BS)/c₀ with E B = Σ wⱼ* Kⱼⱼ − wᵀKw/w**.
    const s2BS = sum(f.sigma2) / J, c0 = wall - sum(wt.map((x) => x * x)) / wall;
    const EB = sum(wt.map((x, j) => x * K[j][j])) - sum(wt.map((x, i) => sum(wt.map((y, j) => x * y * K[i][j])))) / wall;
    const t2BS = (EB - (J - 1) * s2BS) / c0;
    const zBS = wt.map((x) => (t2BS > 0 ? x / (x + s2BS / t2BS) : 0)), zs = sum(zBS);
    const bBS = zs > 0 ? zBS.map((x) => x / zs) : wt.map((x) => x / wall);
    const bs = avg(zBS.map((zj, j) => bBS.map((bi, i) => (i === j ? zj : 0) + (1 - zj) * bi)));
    // One pooled variance in the same table: diagonal σ̄²/wⱼ* + τ̂², off-diagonal scaled by σ̄²/(σ̃ᵢσ̃ⱼ).
    const sd = f.sigma2.map(Math.sqrt), sbar = sum(f.sigma2) / J;
    const Kp = K.map((row, i) => row.map((x, j) => (i === j ? sbar / wt[i] + t2 : x * sbar / (sd[i] * sd[j]))));
    const pooled = avg(blendRows(Kp));
    const z = f.z.map((x) => Math.min(Math.max(x, 1e-6), 1 - 1e-6));
    const pf = (g) => sum(z.map((zj, j) => wt[j] * g(zj) * floorJ[j])) / wall / floor;
    const shape = noiseShape(data), gN = shape ? shape.kurt : 0;
    const priceFit = pf((zj) => bsPriceLaw(zj, J, T, gammaL, gN)), lawB = opts && opts.lawB === 'exact' ? (1 - 1 / J) ** 2 : 1,
      priceVar = pf((zj) => lawB * zj * (1 - zj) * 2 / (T - 1));
    const priceNormal = pf((zj) => bsPriceLaw(zj, J, T, 0, 0));
    // The kurtosis terms are linear in γL and γN: their parts, and the price per unit of γL.
    const perGammaL = pf((zj) => bsPriceLaw(zj, J, T, 1, 0)) - priceNormal;
    const gainVar = (pooled - floor) / floor;
    // The cross term 2E[AB] of BS (Finding 38: law (a) alone has the noise kurtosis with the wrong sign), at BS's
    // limits under K̂, floor-weighted; per unit γN (κN = γN σ⁴) and γL (κL = γL τ⁴). Null when τ²_BS ≤ 0.
    let cross = null;
    if (t2BS > 0) {
      const ct = wt.map((_, j) => crossTermBS(data.w, s2BS, t2BS, j));
      const agg = (key, scale) => sum(ct.map((x, j) => wt[j] * x[key] * scale)) / wall / floor;
      const perGN = agg('noise', s2BS * s2BS), perGL = agg('level', t2BS * t2BS);
      cross = { perGammaN: perGN, perGammaL: perGL, noise: gN * perGN, total: gN * perGN + gammaL * perGL };
    }
    // Standard errors of BS's σ̂² and τ̂² at those limits (Finding 108): from γ̂N and the sensitivity γL, against the normal-theory ones.
    const se = t2BS > 0 ? Object.assign(bsSE(data.w, s2BS, t2BS, gammaL, gN), { s2: s2BS, t2: t2BS }) : null;
    return {
      cross, se,
      floor, gain: { corrBSoverBS: (bs - floor) / floor, blupOverBlend: (floor - blup) / floor, regionVariances: gainVar },
      price: { fitBS: priceFit, fitBSNormal: priceNormal, fitBSNoiseKurt: priceFit - priceNormal - gammaL * perGammaL, fitBSPerGammaL: perGammaL, gammaL, regionVariances: priceVar },
      noiseShape: shape,
      valid: sum(f.z.map((zj, j) => (zj >= 0.5 ? wt[j] : 0))) / wall,
      verdict: gainVar > priceVar ? 'region' : 'pooled',
    };
  }

  /**
   * The spread between the fitted blend and the plug-in BLUP on corrBS's K̂ (PlugInMix.lean): per region
   * Δⱼ = rateⱼᴮᴸᵁᴾ − rateⱼᵇ, d̂* = blupWeight(K̂, τ̂², j); S = Σⱼ wⱼ*Δⱼ²/w**, the draw's (volume-weighted) value
   * of the spread E(e₁ − e₀)², which needs no truth. By mixLoss_le_zero_iff the mix (1 − θ)·blend + θ·BLUP
   * is no worse than the blend iff M₁ − M₀ ≤ (1 − θ)S: `safe(θ)` is that tolerated loss of the BLUP. No θ̂
   * is fitted (S64: θ̂ costs 1–15 points against θ = 1). `floor` is the blend's MSE on K̂ (as in gainPrice),
   * `gainOnK` the BLUP's gain M₀ − M₁ if K̂ were the truth. Null when τ̂² = 0.
   */
  function blupBlendSpread(data) {
    const f = fitVC(data), K = f.K, t2 = f.tau2, wt = data.w.map(sum), wall = sum(wt);
    if (!(t2 > 0)) return null;
    const D = blupRows(K, t2), blupRates = D.map((d) => sum(d.map((di, i) => di * f.means[i])));
    const diff = blupRates.map((x, j) => x - f.rates[j]);
    const S = sum(diff.map((x, j) => wt[j] * x * x)) / wall;
    const avg = (D) => sum(D.map((d, j) => wt[j] * linMse(K, t2, j, d))) / wall;
    const floor = avg(f.z.map((zj, j) => blendWeight(zj, f.b, j))), blup = avg(D);
    return { blendRates: f.rates, blupRates, diff, S, floor, gainOnK: floor - blup, safe: (theta) => (1 - theta) * S };
  }

  /**
   * corrBS with the variance step chosen by gain against price (study S57; no longer better than corrBS, S228): corrBS up to K̂, then
   * Engine.gainPrice on that K̂; if its verdict is 'pooled', σ̃ⱼ², ρ̂, τ̂² and K̂ are redone with one pooled
   * σ̂² (fitVC pooled). b, z and the rates come from the chosen table.
   */
  function fitVCGP(data) {
    const full = fitVC(data), g = gainPrice(data), branch = g && g.verdict === 'pooled' ? 'pooled' : 'region';
    const f = branch === 'pooled' ? fitVC(data, { pooled: true }) : full;
    const choice = { name: 'variances: gain against price', formula: F.gainPrice, values: g ? [g.gain.regionVariances, g.price.regionVariances] : [0, 0], badge: 'not proved yet', gap: 'G1',
      note: `the gain is exact on K̂ (mse_blend_eq_blup_add form), the price a first-order law, proved in the balanced world as an upper bound (Cumulants.ownPrice_sub_pooled_le_of_balanced; holds for ẑ ≥ 0.6)${g ? `; ${branch === 'pooled' ? 'gain below price: one pooled σ̂²' : 'gain above price: region variances'}` : '; τ̂² = 0: nothing to trade, region variances kept'}` };
    const explain = () => {
      const upto = full.steps.findIndex((x) => x.name === 'K̂') + 1;
      const redo = branch === 'pooled'
        ? f.steps.filter((x) => ['σ̃ⱼ²', 'ρ̂', 'τ̂²', 'K̂'].includes(x.name)).map((x) => Object.assign({}, x, { name: `${x.name} (pooled)`, branch }))
        : [];
      return full.steps.slice(0, upto).concat([choice], redo, f.steps.filter((x) => ['b', 'z', 'rates'].includes(x.name)));
    };
    return derive(f, { branch, gainPrice: g }, explain);
  }

  /**
   * Leave-one-year-out loss of a fit (studies/runs/taper-signal.js, S49): for each year s, refit on the
   * other T − 1 years and score the rates against the held-out cell rates, volume-weighted:
   *   L = Σₛ Σⱼ wⱼₛ (rateⱼ⁽⁻ˢ⁾ − Xⱼₛ)² / Σₛⱼ wⱼₛ.
   * Years are independent, so E L = (MSE of the rates from T − 1 years) + (noise of the held-out
   * cell), the second term the same for every fit: the difference of two fits' L estimates the
   * difference of their MSEs, with no tuning. A refit that throws counts as the pooled mean; NaN when no year leaves
   * a region with two observed years (T = 2): then nothing was refitted and there is no score.
   */
  function loyoLoss(data, fitFn) {
    const T = data.X[0].length, J = data.X.length;
    let num = 0, den = 0, scored = false;
    for (let s = 0; s < T; s++) {
      const sub = { w: data.w.map((row) => row.filter((_, t) => t !== s)), X: data.X.map((row) => row.filter((_, t) => t !== s)) };
      if (data.grp) sub.grp = data.grp;
      let rates;
      try { rates = onObserved(sub, fitFn).rates; scored = true; } catch (e) { scored = scored || Math.max(...histLen(sub).n) > 1; const m = cohortMeans(observedPart(sub).data).m; rates = data.w.map(() => sum(m) / m.length); }
      for (let j = 0; j < J; j++) { num += data.w[j][s] * (rates[j] - data.X[j][s]) ** 2; den += data.w[j][s]; }
    }
    return scored ? num / den : NaN;
  }

  /** The BLUP chosen by leave-one-year-out loss between BLUP taper and BLUP on corrBS's K̂ (S49). */
  function fitBLUPLoyo(data) {
    const lt = loyoLoss(data, fitBLUPTaper), lb = loyoLoss(data, fitBLUP), taper = lt < lb;
    const f = taper ? fitBLUPTaper(data) : fitBLUP(data);
    f.notes = (f.notes || []).concat([`Leave-one-year-out loss: taper ${lt.toPrecision(3)}, corrBS ${lb.toPrecision(3)}: ${taper ? 'BLUP taper' : 'BLUP on corrBS’s K̂'}.`]);
    return Object.assign(f, { loyo: { taper: lt, corrBS: lb, preferTaper: taper } });
  }

  /**
   * BLUP with group levels (PLAN G4, S69): corrBS's noise table Σ̂, the pair estimators P̂ᵢⱼ with
   * mean 2λ + 2φτ²[across] (Model.pairHat_unbiasedG), a volume-weighted first pass
   * (Model.phiTauPooled_unbiasedG), then Gauss–Markov on the pair table V̂ from that pass under the
   * normal formulas (Model.phiTauPool_blue_optimal: best for the true V; here V̂ is plugged in, so
   * only nearly unbiased). Then the BLUP of each μⱼ with L̂ (Core.blup_optimal with ℓⱼ = L̂eⱼ).
   * Null when the groups are missing or a class of pairs is empty (φτ² not identified).
   */
  function fitGroupLevels(data) {
    const grp = data.grp, J = data.X.length, T = histLen(data).Teff;
    if (!grp) return null;
    const p = vcEstimate(data), { m, wt, Sig } = p;
    const pairs = [];
    for (let i = 0; i < J; i++) for (let j = i + 1; j < J; j++) pairs.push([i, j, grp[i] === grp[j] ? 0 : 1]);
    if (!pairs.some((x) => x[2] === 0) || !pairs.some((x) => x[2] === 1)) return null;
    // P̂ᵢⱼ with the thesis's pairwise noise estimates, eq. (39) (unbiased: Model.pairHat_unbiasedG);
    // corrBS's smoother table Σ̂ (clipped ρ̂, shrunk σ̃ⱼ²) only builds V̂ and K̂.
    const Sh = sigmaHat(data).Sig;
    const N = pairs.map(([i, j]) => Sig[i][i] + Sig[j][j] - 2 * Sig[i][j]);
    const P = pairs.map(([i, j]) => (m[i] - m[j]) ** 2 - (Sh[i][i] + Sh[j][j] - 2 * Sh[i][j]));
    const sw = [0, 0], sp = [0, 0];
    pairs.forEach(([i, j, x], k) => { sw[x] += wt[i] * wt[j]; sp[x] += wt[i] * wt[j] * P[k]; });
    const Wb = sp[0] / sw[0], Ab = sp[1] / sw[1], lam0 = Wb / 2, th0 = (Ab - Wb) / 2;
    const Lmat = (l, t) => Array.from({ length: J }, (_, i) => Array.from({ length: J }, (_, j) => (i === j ? l + t : grp[i] === grp[j] ? t : 0)));
    const K0 = Sig.map((row, i) => row.map((x, j) => x + Lmat(Math.max(lam0, 1e-12), Math.max(th0, 0))[i][j]));
    const cD = (a, b, c, d) => K0[a][c] - K0[a][d] - K0[b][c] + K0[b][d], rel = 2 / (J * (T - 1));
    const V = pairs.map(([a, b], k) => pairs.map(([c, d], q) => 2 * cD(a, b, c, d) ** 2 + N[k] * N[q] * rel));
    const X = pairs.map(([, , x]) => [2, 2 * x]);
    let lamRaw = lam0, thRaw = th0;
    try {
      const VX0 = solve(V, X.map((x) => x[0])), VX1 = solve(V, X.map((x) => x[1])), VP = solve(V, P);
      const A00 = sum(X.map((x, k) => x[0] * VX0[k])), A01 = sum(X.map((x, k) => x[0] * VX1[k])), A11 = sum(X.map((x, k) => x[1] * VX1[k]));
      const r0 = sum(X.map((x, k) => x[0] * VP[k])), r1 = sum(X.map((x, k) => x[1] * VP[k])), det = A00 * A11 - A01 * A01;
      if (Math.abs(det) > 0) { lamRaw = (A11 * r0 - A01 * r1) / det; thRaw = (A00 * r1 - A01 * r0) / det; }
    } catch (e) { /* V̂ singular: keep the first pass */ }
    const lam = Math.max(lamRaw, 0), th = Math.max(thRaw, 0), L = Lmat(lam, th);
    const K = Sig.map((row, i) => row.map((x, j) => x + L[i][j]));
    const u = solve(K, new Array(J).fill(1)), tot = sum(u), b = u.map((x) => x / tot);
    const D = m.map((_, j) => blupWeightL(K, L, j));
    const rates = D.map((d) => sum(d.map((x, i) => x * m[i]))), c = D.map((d, j) => d[j]);
    const levelMSE = D.map((d, j) => linMseL(K, L, j, d)), mu = sum(b.map((x, i) => x * m[i]));
    const warnings = lam + th <= 0 ? ['λ̂ and φτ²^ ≤ 0, set to 0: every region gets the portfolio level'] : [];
    const notes = [`λ̂ = ${lamRaw.toPrecision(3)}, φτ²^ = ${thRaw.toPrecision(3)}${thRaw <= 0 ? ' (≤ 0: no shared level, set to 0)' : ''}; φ̂ = ${lam + th > 0 ? (th / (lam + th)).toFixed(2) : '—'}.`];
    const base = fitVC(data);   // fitted now, so that the steps read later belong to these data
    const explain = () => base.steps.filter((x) => !['τ̂²', 'K̂', 'b', 'z', 'rates'].includes(x.name)).concat([
      { name: 'pairs P̂ᵢⱼ', formula: F.grpPairs, values: [P.length], badge: 'proved', lean: 'Credibility.Model.pairHat_unbiasedG', note: `${pairs.filter((x) => !x[2]).length} pairs within groups, ${pairs.filter((x) => x[2]).length} across; the noise estimates of eq. (39), unbiased for any correlation` },
      { name: 'first pass', formula: F.grpFirst, values: [lam0, th0], badge: 'proved', lean: 'Credibility.Model.phiTauPooled_unbiasedG', note: 'unbiased for any weights summing to one on each side' },
      { name: 'λ̂, φτ²^', formula: F.grpGLS, values: [lamRaw, thRaw], badge: 'proved', lean: 'Credibility.Model.phiTauPool_blue_optimal', note: 'least variance among unbiased pools for the true V; V̂ from the first pass under normal formulas, Dₚ = μ̂ᵢ − μ̂ⱼ, N̂ₚ the pair’s noise on Σ̂. With V̂ from the same data it is not exactly unbiased: λ̂ runs 20–40% high in 12-region worlds, the first pass does not (still the slightly better blend in simulation)' },
      { name: 'K̂ (groups)', formula: F.grpK, values: [lam, th], badge: 'proved', lean: 'Credibility.Unequal.KG_posDef' },
      { name: 'b (groups)', formula: F.gls, values: b, badge: 'proved', lean: 'Credibility.glsWeight_optimal' },
      { name: 'BLUP weights (groups)', formula: F.grpBlupD, values: c, badge: 'proved', lean: 'Credibility.Core.blup_optimal', note: 'for each region j a weight vector over all regions, summing to 1; regions of j’s group get more weight' },
      { name: 'rates (groups)', formula: F.blupRates, values: rates, badge: 'proved', lean: 'Credibility.Core.blup_optimal', note: 'the parameters are plugged in: optimal among unbiased linear predictors for the true K and L' },
    ]);
    return withSteps({ means: m, z: null, b, c, weights: D, mu, rates, warnings, notes, flags: { tauNeg: lam + th <= 0 }, K, L, tau2: lam + th, lam, phiTau: th, groupEffects: groupEffects(K, grp, th, m), lamRaw, phiTauRaw: thRaw, rho: p.rho, theta: 1, levelMSE }, explain);
  }

  /**
   * The best linear unbiased predictor of each group effect b_g (variance φτ², covariance φτ² with the
   * cohort means of its group): d = K⁻¹ℓ − (1ᵀK⁻¹ℓ)b (Unequal.groupEffect_eq_blup: Henderson's b̂_g), and its
   * exact MSE φτ² − ℓᵀK⁻¹ℓ + (1ᵀK⁻¹ℓ)²/1ᵀK⁻¹1 (NoiseG.mse_groupEffect_blup), for the K, φτ² given.
   * m: cohort means, or null for the MSE only.
   */
  function groupEffects(K, grp, phiTau, m) {
    const J = K.length, G = Math.max(...grp) + 1, u = solve(K, new Array(J).fill(1)), s = sum(u);
    return Array.from({ length: G }, (_, g) => {
      const ell = grp.map((x) => (x === g ? phiTau : 0)), k = solve(K, ell), c = sum(k);
      const d = k.map((x, i) => x - c * u[i] / s);
      return { g, est: m ? sum(d.map((x, i) => x * m[i])) : null, mse: Math.max(phiTau - sum(ell.map((x, i) => x * k[i])) + c * c / s, 0), d };
    });
  }

  /**
   * Group levels or none, chosen on held-out years (CrossFit.integral_heldOutScore_sub: the difference
   * of the two held-out scores is unbiased for the difference of their true errors, for the rules fitted
   * on the other years, any distribution). Without groups in the data: the BLUP on corrBS's K̂.
   */
  function fitGroups(data) {
    const g = fitGroupLevels(data);
    let useG = false, lg = null, ln = null;
    if (g) {
      lg = loyoLoss(data, (d) => fitGroupLevels(d) || fitBLUP(d)); ln = loyoLoss(data, fitBLUP); useG = lg < ln;
    }
    const f = useG ? g : fitBLUP(data), branch = useG ? 'groups' : 'none';
    const choice = { name: 'groups or none', formula: F.grpChoice, values: g ? [lg, ln] : [], badge: 'proved', lean: 'Credibility.CrossFit.integral_heldOutScore_sub',
      note: g ? `leave-one-year-out score: groups ${lg.toPrecision(3)}, none ${ln.toPrecision(3)}: ${useG ? 'group levels' : 'no groups'}; the winner’s score is optimistic (CrossFit.integral_min_score_le)` : 'no groups in the data, or a kind of pair missing: no groups' };
    const notes = (f.notes || []).concat([g ? `Held-out score with groups ${lg.toPrecision(3)}, without ${ln.toPrecision(3)}: ${useG ? 'group levels' : 'no groups'}.` : 'No groups in the data: BLUP on corrBS’s K̂.']);
    return derive(f, { branch, notes, loyoGroups: g ? { groups: lg, none: ln, useGroups: useG } : null, groupFit: g }, () => f.steps.concat([choice]));
  }

  /** The BLUP on the table the signal prefers: fitBLUPTaper or fitBLUP (studies/runs/taper-signal.js). */
  function fitBLUPAuto(data) {
    const sig = taperSignal(data), branch = sig.preferTaper ? 'taper' : 'corrBS', f = sig.preferTaper ? fitBLUPTaper(data) : fitBLUP(data);
    const choice = { name: 'taper signal', formula: F.taperSignal, values: [sig.lossTaper, sig.lossCommon], badge: 'not proved yet', gap: 'G2',
      note: `r̄_d: the average estimated correlation (thesis Σ̂) of the pairs at distance d, n_d of them, r̄ over all pairs; ${sig.preferTaper ? 'falls with distance: BLUP taper' : 'no clear fall: BLUP on corrBS’s K̂'}` };
    const tail = new Set(['b', 'BLUP weights', 'rates']);
    const explain = () => [f.steps[0], choice].concat(f.steps.slice(1).map((x) => (tail.has(x.name) ? x : Object.assign({}, x, { branch }))));
    const notes = (f.notes || []).concat([sig.preferTaper
      ? `The estimated correlation falls with distance (taper loss ${sig.lossTaper.toFixed(2)} < common ${sig.lossCommon.toFixed(2)}): BLUP taper, ρ̂ = ${sig.rho.toFixed(2)}.`
      : `No clear fall of the correlation with distance (taper loss ${sig.lossTaper.toFixed(2)} ≥ common ${sig.lossCommon.toFixed(2)}): BLUP on corrBS’s K̂.`]);
    return derive(f, { branch, notes, signal: sig }, explain);
  }

  /**
   * Exact variance of the off-diagonal Σ̂ᵢⱼ of eq. (39) (sigmaHat) when the years are independent,
   * from given second and fourth moments (Cumulants.variance_sum_mul_lin with the residual
   * coefficients uᵢₜ(s) = cᵢₜ(δₜₛ − aᵢₛ), cᵢₜ = √wᵢₜ, aᵢₛ = wᵢₛ/wᵢ*; with every cᵢₜ = 1 it is
   * Cumulants.variance_crossResid, the numerator of Shock.crossHat). Inputs, per vehicle-year:
   * cov the J×J noise covariance (cell covariance in year s: covᵢⱼ/√(wᵢₛwⱼₛ)), and kappa the
   * excess kurtosis of the common year shock, so that the within-year fourth cumulant of the pair
   * is kₛᵢⱼᵢⱼ = κ·covᵢⱼ²/(wᵢₛwⱼₛ) (one shock ηₜ shared by all regions, the region parts independent
   * across regions: their own kurtosis, e.g. the Lomax claims, does not enter for i ≠ j).
   *   Var Σ̂ᵢⱼ = (Σₜₜ' [GⁱⁱGʲʲ + GⁱʲGʲⁱ]ₜₜ' + Σₛ (Σₜ uᵢₜ(s)uⱼₜ(s))² kₛᵢⱼᵢⱼ) / Dᵢⱼ²,
   *   Gᵇᶜₜₜ' = Σₛ uᵦₜ(s) u꜀ₜ'(s) covᵦ꜀/√(wᵦₛw꜀ₛ),  Dᵢⱼ = Sᵢⱼ + (T−2)wᵢ* wⱼ* / Sᵢⱼ.
   * Returns the J×J table (diagonal left 0).
   */
  function sigmaHatVar(w, cov, kappa, unit) {
    const J = w.length, T = w[0].length, wt = w.map(sum);
    const c = (i, t) => (unit ? 1 : Math.sqrt(w[i][t]));
    const u = (i, t, s) => c(i, t) * ((t === s ? 1 : 0) - w[i][s] / wt[i]);
    const G = (b, d) => {
      const g = [];
      for (let t = 0; t < T; t++) {
        g.push([]);
        for (let t2 = 0; t2 < T; t2++) {
          let x = 0;
          for (let s = 0; s < T; s++) x += u(b, t, s) * u(d, t2, s) * cov[b][d] / Math.sqrt(w[b][s] * w[d][s]);
          g[t].push(x);
        }
      }
      return g;
    };
    const Gd = w.map((_, i) => G(i, i)), V = w.map(() => new Array(J).fill(0));
    for (let i = 0; i < J; i++) for (let j = i + 1; j < J; j++) {
      const Gij = G(i, j);
      let q = 0;
      for (let t = 0; t < T; t++) for (let t2 = 0; t2 < T; t2++) q += Gd[i][t][t2] * Gd[j][t][t2] + Gij[t][t2] * Gij[t2][t];
      if (kappa) for (let s = 0; s < T; s++) {
        let m = 0;
        for (let t = 0; t < T; t++) m += u(i, t, s) * u(j, t, s);
        q += m * m * kappa * cov[i][j] ** 2 / (w[i][s] * w[j][s]);
      }
      let S = 0;
      for (let t = 0; t < T; t++) S += unit ? 1 : Math.sqrt(w[i][t] * w[j][t]);
      const D = unit ? 1 : S + (T - 2) * wt[i] * wt[j] / S;
      V[i][j] = V[j][i] = q / (D * D);
    }
    return V;
  }

  /**
   * θ̂ in covariance form (PLAN G2, Damping.bestTheta): θ̂ = Σᵢ<ⱼ sᵢⱼ² / Σᵢ<ⱼ (sᵢⱼ² + Vᵢⱼ), with sᵢⱼ the
   * mean of Σ̂ᵢⱼ and Vᵢⱼ its exact variance (sigmaHatVar). Plug-ins as in S3: one common correlation
   * r̄ (the average estimated one), so covᵢⱼ = r̄σ̂ᵢσ̂ⱼ (σ̂ⱼ² = wⱼ*Σ̂ⱼⱼ) and sᵢⱼ = covᵢⱼSᵢⱼ/(wᵢ*wⱼ*);
   * kappa the shock's excess kurtosis (0: normal theory). opts.cov, opts.s: force the tables (tests,
   * the oracle). Returns { theta, rbar }.
   */
  function covTheta(data, kappa, opts) {
    requireFull(data, 'covTheta');
    const o = opts || {}, { wt, S, Sig } = sigmaHat(data), J = Sig.length;
    let s = 0, n = 0;
    for (let i = 0; i < J; i++) for (let j = i + 1; j < J; j++) { s += Sig[i][j] / Math.sqrt(Sig[i][i] * Sig[j][j]); n++; }
    const rbar = Math.max(-1, Math.min(1, s / n)), sd = Sig.map((row, j) => Math.sqrt(row[j] * wt[j]));
    const cov = o.cov || sd.map((a, i) => sd.map((b, j) => (i === j ? a * a : rbar * a * b)));
    const V = sigmaHatVar(data.w, cov, kappa || 0);
    let num = 0, den = 0;
    for (let i = 0; i < J; i++) for (let j = i + 1; j < J; j++) {
      const m = cov[i][j] * S[i][j] / (wt[i] * wt[j]);
      num += m * m; den += m * m + V[i][j];
    }
    return { theta: den > 0 ? num / den : 0, rbar };
  }

  /**
   * Exact covariances of the entries of Σ̂ (eq. (39)) over independent years, for a noise with one
   * common correlation r: eₐₛ = σₐ/√wₐₛ (√r ηₛ + √(1−r) ξₐₛ), shock ηₛ shared, region parts ξ
   * independent. Fourth cumulants: kShock (excess kurtosis of η) and kRegion(a, s) (of ξₐₛ; may
   * depend on the cell, e.g. the Lomax claims, ∞ for α ≤ 4). Cumulants.variance_sum_mul_lin in its
   * covariance form: cov(Σₜ UᵃUᵇ, Σₜ UᶜUᵈ) = Σₜₜ' [GᵃᶜGᵇᵈ + GᵃᵈGᵇᶜ]ₜₜ' + Σₛ mₐᵦ(s) m꜀ᵈ(s) kₛ(a, b, c, d),
   * mₐᵦ(s) = Σₜ uₐₜ(s)uᵦₜ(s), divided by DₐᵦD꜀ᵈ. Returns { cv(a, b, c, d), mean(a, b) }.
   */
  function sigmaHatMoments(w, sd, r, kShock, kRegion) {
    const J = w.length, T = w[0].length, wt = w.map(sum);
    const cov = (a, b) => sd[a] * sd[b] * (a === b ? 1 : r);
    const u = (i, t, s) => Math.sqrt(w[i][t]) * ((t === s ? 1 : 0) - w[i][s] / wt[i]);
    const key = (a, b) => a * J + b, Gs = new Map(), Ms = new Map();
    const G = (a, b) => {
      if (!Gs.has(key(a, b))) {
        const g = [];
        for (let t = 0; t < T; t++) {
          g.push(new Float64Array(T));
          for (let t2 = 0; t2 < T; t2++) {
            let x = 0;
            for (let s = 0; s < T; s++) x += u(a, t, s) * u(b, t2, s) / Math.sqrt(w[a][s] * w[b][s]);
            g[t][t2] = x * cov(a, b);
          }
        }
        Gs.set(key(a, b), g);
      }
      return Gs.get(key(a, b));
    };
    const m = (a, b) => {
      if (!Ms.has(key(a, b))) Ms.set(key(a, b), Array.from({ length: T }, (_, s) => { let x = 0; for (let t = 0; t < T; t++) x += u(a, t, s) * u(b, t, s); return x; }));
      return Ms.get(key(a, b));
    };
    const S = (a, b) => { let x = 0; for (let t = 0; t < T; t++) x += Math.sqrt(w[a][t] * w[b][t]); return x; };
    const D = (a, b) => { const x = S(a, b); return x + (T - 2) * wt[a] * wt[b] / x; };
    const k4 = (s, a, b, c, d) => {
      let k = kShock ? kShock * r * r * sd[a] * sd[b] * sd[c] * sd[d] / Math.sqrt(w[a][s] * w[b][s] * w[c][s] * w[d][s]) : 0;
      if (kRegion && a === b && b === c && c === d) k += kRegion(a, s) * (1 - r) ** 2 * sd[a] ** 4 / (w[a][s] ** 2);
      return k;
    };
    const cv = (a, b, c, d) => {
      const Gac = G(a, c), Gbd = G(b, d), Gad = G(a, d), Gbc = G(b, c);
      let q = 0;
      for (let t = 0; t < T; t++) for (let t2 = 0; t2 < T; t2++) q += Gac[t][t2] * Gbd[t][t2] + Gad[t][t2] * Gbc[t][t2];
      if (kShock || kRegion) { const mab = m(a, b), mcd = m(c, d); for (let s = 0; s < T; s++) q += mab[s] * mcd[s] * k4(s, a, b, c, d); }
      return q / (D(a, b) * D(c, d));
    };
    const mean = (a, b) => cov(a, b) * S(a, b) / (wt[a] * wt[b]);
    return { cv, mean };
  }

  /**
   * Var r̂ᵢⱼ of the estimated correlation r̂ = Σ̂ᵢⱼ/√(Σ̂ᵢᵢΣ̂ⱼⱼ) by the delta method from the exact
   * covariances of (Σ̂ᵢⱼ, Σ̂ᵢᵢ, Σ̂ⱼⱼ) (sigmaHatMoments): gᵀCg with g = (1, −x/2y, −x/2z)/√(yz) at the
   * means. Balanced, normal: (1 − r²)²/(T − 1) to first order, S3's variance.
   */
  function corrVar(M, i, j) {
    const x = M.mean(i, j), y = M.mean(i, i), z = M.mean(j, j), q = 1 / Math.sqrt(y * z);
    const g = [q, -x * q / (2 * y), -x * q / (2 * z)], P = [[i, j], [i, i], [j, j]];
    let v = 0;
    for (let a = 0; a < 3; a++) for (let b = 0; b < 3; b++) v += g[a] * g[b] * M.cv(P[a][0], P[a][1], P[b][0], P[b][1]);
    return v;
  }

  /**
   * S3 with the exact variance: θ̂ = r̄²/(r̄² + V̄), V̄ the average of corrVar over the pairs at the
   * plug-ins r̄, σ̂ⱼ (or opts.r, opts.sd: the truth, for the studies); opts.kShock, opts.kRegion the
   * fourth cumulants (default 0: normal theory). Returns { theta, rbar, V }.
   */
  function corrTheta(data, opts) {
    requireFull(data, 'corrTheta');
    const o = opts || {}, { wt, Sig } = sigmaHat(data), J = Sig.length;
    let s = 0, n = 0;
    for (let i = 0; i < J; i++) for (let j = i + 1; j < J; j++) { s += Sig[i][j] / Math.sqrt(Sig[i][i] * Sig[j][j]); n++; }
    const rbar = Math.max(-1, Math.min(1, s / n));
    const r = o.r != null ? o.r : Math.max(0, rbar), sd = o.sd || Sig.map((row, j) => Math.sqrt(row[j] * wt[j]));
    const M = sigmaHatMoments(data.w, sd, r, o.kShock || 0, o.kRegion || null);
    let V = 0;
    for (let i = 0; i < J; i++) for (let j = i + 1; j < J; j++) V += corrVar(M, i, j);
    V /= n;
    const r2 = rbar * rbar;
    return { theta: r2 + V > 0 && isFinite(V) ? r2 / (r2 + V) : 0, rbar, V };
  }

  /** The old grid rule (opts.thetaRule = 'grid', kept for the studies): the largest of these with K̂ ≻ 0. */
  const THETAS = [0.95, 0.9, 0.8, 0.7, 0.6, 0.5, 0.4, 0.3, 0.2, 0.1, 0];

  /**
   * The thesis model with correlation, fitted from data (eqs. (37)–(41), §2.8).
   * opts.common: replace the off-diagonal Σ̂ᵢⱼ by their average c̄ (one common
   *   covariance; then zⱼ = τ²/(τ² + vⱼ − c), Core.bestZ_of_equalCov).
   * opts.theta: force a damping factor (tests). Otherwise θ̂ by the damping study's rule S3,
   *   θ̂ = r̄²/(r̄² + (1 − r̄²)²/(T − 1)) with r̄ the average estimated correlation over the pairs
   *   (taperRho with every pair at distance 1; studies/runs/taper.js: up to 12 points better than the
   *   old fixed θ = 0.95), lowered in steps of 0.05 only if K̂ is not positive definite.
   *   opts.thetaRule = 'grid': the old rule, the largest of THETAS with K̂ ≻ 0.
   *   opts.thetaRule = 'cov': θ̂ in covariance form with the exact variance (covTheta), opts.kappa the
   *   shock's excess kurtosis (default 0; studies only, the app does not estimate it yet).
   *   opts.thetaRule = 'corr': S3 with the exact delta-method Var r̂ᵢⱼ (corrTheta; opts.kShock,
   *   opts.kRegion; studies only).
   * opts.taper = 'distance': instead of damping, taper by ρ^|i−j| over the region order
   *   (K̂ = R ⊙ (Σ̂ + τ̂²I), Lean: posDef_distTaper_hadamard), ρ̂ by taperRho (opts.rho forces it);
   *   lowered in steps of 0.05 only if K̂ is not positive definite.
   */
  function fitCorr(data, opts) {
    const o = opts || {};
    const J = data.X.length;
    const est = sigmaHat(data), { wt, m } = est;
    let Sig = est.Sig, cbar = null;
    if (o.common) {
      let s = 0, n = 0;
      for (let i = 0; i < J; i++) for (let j = 0; j < J; j++) if (i !== j) { s += Sig[i][j]; n++; }
      cbar = s / n;
      Sig = Sig.map((row, i) => row.map((x, j) => (i === j ? x : cbar)));
    }
    const { c, tau2: tauRaw } = thesisTau(m, wt, Sig);
    const tau2 = Math.max(tauRaw, 0);
    // G2a: K̂ is built on the nearest PSD Σ̂ (ConeProjection), so the K̂ ≻ 0 theorems apply to every
    // draw. τ̂², ĉⱼ and the plug-in rules for θ̂, ρ̂ keep the raw (unbiased) Σ̂. Not for one common
    // covariance, whose closed form z needs the common structure; opts.project = false is the old fit.
    const project = !o.common && o.project !== false;
    const proj = project ? projectPSD(Sig) : null, SigK = proj ? proj.P : Sig;
    const psd = isPSD(SigK), diagPos = SigK.every((row, j) => row[j] > 0);
    const T = histLen(data).Teff, dist = o.taper === 'distance';   // Teff: the variance rules of θ̂, ρ̂-taper use the average history (approximate if ragged)
    let theta = null, thetaFit = null, K = null, rhoT = null, rhoFit = null, lags = null;
    if (dist) {
      const tr = o.rho != null ? { rho: o.rho, lags: null } : taperRho(Sig, T, (i, j) => Math.abs(i - j));
      rhoFit = tr.rho; lags = tr.lags;
      const Kraw = addDiag(SigK, tau2);
      for (let x = rhoFit; ; x = Math.max(0, Math.round((x - 0.05) * 1000) / 1000)) {
        const Kt = hadamard(distTaper(x, J), Kraw);
        if (cholesky(Kt)) { rhoT = x; K = Kt; break; }
        if (x === 0) break;
      }
    } else if (o.theta != null || o.thetaRule === 'grid') {
      for (const th of (o.theta != null ? [o.theta] : THETAS)) {
        const Kt = addDiag(shrinkOffDiag(th, SigK), tau2);
        if (cholesky(Kt)) { theta = th; K = Kt; break; }
      }
      thetaFit = o.theta != null ? o.theta : THETAS[0];
    } else {
      thetaFit = Math.min(o.thetaRule === 'cov' ? Math.round(covTheta(data, o.kappa || 0).theta * 1000) / 1000 : o.thetaRule === 'corr' ? Math.round(corrTheta(data, o).theta * 1000) / 1000 : taperRho(Sig, T, () => 1).rho, 0.999);   // below 1 so posDef_shrinkOffDiag applies (θ̂ = 1 iff r̄ = ±1, e.g. T = 2)
      for (let x = thetaFit; ; x = Math.max(0, Math.round((x - 0.05) * 1000) / 1000)) {
        const Kt = addDiag(shrinkOffDiag(x, SigK), tau2);
        if (cholesky(Kt)) { theta = x; K = Kt; break; }
        if (x === 0) break;
      }
    }
    if (!K) throw new Error(`K̂ not positive definite even at ${dist ? 'ρ' : 'θ'} = 0`);
    const v = Sig.map((row, j) => row[j]);
    let { b, z, s2 } = bestBlendWeights(K, tau2);
    const cDamped = o.common ? theta * cbar : null;
    if (o.common && tau2 > 0) {   // the proved closed form (equals the GLS route above)
      z = v.map((vj) => tau2 / (tau2 + vj - cDamped));
      const zs = sum(z);
      b = z.map((x) => x / zs);
    }
    const res = blend(m, z, b);
    const offBal = sum(wt.map((x, j) => x * (m[j] - res.rates[j]))) / sum(wt.map((x, j) => x * m[j]));
    const flags = {
      tauNeg: tauRaw <= 0, zOver1: z.some((x) => x > 1), zNeg: z.some((x) => x < 0), bNeg: b.some((x) => x < 0),
      thetaLow: dist ? rhoT < rhoFit : theta < thetaFit, offBalance: Math.abs(offBal) > 0.01,
    };
    const warnings = [];
    if (flags.tauNeg) warnings.push('τ̂² ≤ 0, set to 0 (eq. (40)): no credibility, every region gets the portfolio level μ̂');
    if (flags.zOver1) warnings.push(`z > 1 for ${z.filter((x) => x > 1).length} region(s): the rate moves past the region's own mean, away from μ̂ (thesis eq. (34) would clip it, but the true z is unknown and the costs are lopsided: keeping a noisy ẑ > 1 costs little (≤ 0.2 points of the floor in simulation), while clipping a true z > 1 can cost a lot (+30% in a two-cohort example), so it is kept; a true z > 1 needs correlation and a quiet region beside noisier correlated ones)`);
    if (flags.zNeg) warnings.push(`z < 0 for ${z.filter((x) => x < 0).length} region(s): with the true parameters a negative z can be the best blend (past a singularity the gap μ̂ⱼ − μ̂ flips sign together with z, and the own-data weight cⱼ = bⱼ + zⱼ(1 − bⱼ) stays bounded), so clipping z to 0 is not the fix; in a fit it more likely means K̂ is nearly singular: look at ρ̂ and τ̂²`);
    if (flags.bNeg) warnings.push(`negative portfolio weight b for ${b.filter((x) => x < 0).length} region(s): GLS uses it as a hedge against correlated noise`);
    if (flags.thetaLow) warnings.push(dist ? `K̂ was not positive definite at the fitted ρ̂ = ${rhoFit}; taper lowered to ρ = ${rhoT}` : `K̂ was not positive definite at θ̂ = ${thetaFit}; damping lowered to θ = ${theta}`);
    if (flags.offBalance) warnings.push(`off-balance: Σ wⱼ*(μ̂ⱼ − μ̂ⱼᵇ) is ${(100 * offBal).toFixed(1)}% of the premium volume`);
    if (!o.common && !dist) {
      // Finding 132: dampRule averages the correlations with their sign, so mixed signs cancel and θ̂ ≈ 0.
      const cancel = signCancel(est.Sig, T);
      flags.signCancel = cancel.flag;
      if (cancel.flag) warnings.push(`the pairs' correlations mostly cancel in sign (average ${cancel.mean.toFixed(2)}, root mean square net of sampling noise ${Math.sqrt(cancel.net).toFixed(2)}): the damping rule averages them with their sign and so drops nearly all of them, here θ = ${theta}. Read the fit as one with little correlation (Finding 132).`);
      // Finding 131: the whole table, undamped, overshoots unless the periods far outnumber the cohorts.
      flags.undamped = theta >= 0.99 && T - 1 < 3.4 * J;
      if (flags.undamped) warnings.push(`the estimated table is used nearly undamped (θ = ${theta}) with ${J} cohorts and ${Number(T.toFixed(1))} years: below about 3.4 years per cohort the fitted rate overshoots and more cohorts do not help (Finding 131, normal data).`);
    }
    const offs = [];
    for (let i = 0; i < J; i++) for (let j = i + 1; j < J; j++) offs.push(Sig[i][j]);
    const explain = () => {
      const steps = [
        { name: 'region means', formula: F.means, values: m, badge: 'proved', lean: 'Credibility.Model.a_special', note: 'aⱼₜ = wⱼₜ/wⱼ* (eq. (29))' },
        { name: 'Σ̂ diagonal', formula: F.sigDiag, values: v, badge: 'proved', lean: 'Credibility.Model.sigRhoHat_self' },
        { name: 'Σ̂ off-diagonal', formula: F.sigOff, values: offs, summary: true, badge: 'proved', lean: 'Credibility.Unequal.sigRhoHat_unbiasedMean', note: 'unbiased; J(J−1)/2 pairs' },
      ];
      if (o.common) {
        steps.push({ name: 'common covariance', formula: F.common, values: [cbar], badge: 'proved', hyp: 'commonCov', lean: 'Credibility.Unequal.commonCovHat_unbiasedMean_of', note: 'unbiased when every off-diagonal covariance is the same c' });
      }
      steps.push(
        { name: 'ĉⱼ', formula: F.cj, values: c, badge: 'proved', hyp: o.common ? 'commonCov' : null, lean: o.common ? 'Credibility.Unequal.cHatCommon_unbiasedMean' : 'Credibility.Unequal.cHat_unbiasedMean', note: o.common ? 'with the common ĉ: unbiased under a common covariance' : null },
        { name: 'τ̂²', formula: F.tau, values: [tauRaw], badge: 'proved', hyp: o.common ? 'commonCov' : null, lean: o.common ? 'Credibility.Unequal.tauHatCommon_unbiasedMean' : 'Credibility.Unequal.tauHat_unbiasedMean', note: tauRaw <= 0 ? 'negative: truncated to 0 (eq. (40))' : null },
      );
      if (proj) steps.push(projStep(proj));
      const dampProved = psd && diagPos && theta < 1, sigK = proj ? 'Σ̂⁺' : 'Σ̂';
      steps.push(
        dist ? taperStep(rhoT, lags, psd && tau2 > 0, !!proj)
          : { name: 'damped K̂', formula: `${proj ? F.dampedP : F.damped};  θ = ${theta}`, values: [theta], badge: dampProved ? 'proved' : 'not proved yet', lean: dampProved ? 'Credibility.posDef_shrinkOffDiag' : null, gap: 'G2', note: (dampProved ? `${sigK} ⪰ 0 with a positive diagonal, so K̂ ≻ 0 for any θ < 1` : `${sigK} is not positive semidefinite with a positive diagonal: K̂ ≻ 0 checked numerically at θ = ${theta}, not by a theorem`) + `; θ̂ = ${thetaFit} by the plug-in rule S3 (${F.dampRule}): the plug-in of the table-optimal θ* = s²/(s² + V) (Damping.bestTheta_optimal); optimal for the rates not proved (G2)` },
      );
      if (o.common && tau2 > 0) {
        steps.push(
          { name: 'z', formula: F.zEq, values: z, badge: 'proved', lean: 'Credibility.Core.bestZ_of_equalCov' },
          { name: 'b', formula: F.bOfZ, values: b, badge: 'proved', lean: 'Credibility.Core.b_eq_of_equalCov' },
        );
      } else {
        steps.push(
          { name: 'b', formula: F.gls, values: b, badge: 'proved', lean: 'Credibility.glsWeight_optimal' },
          { name: 'z', formula: F.z26, values: z, badge: 'proved', lean: 'Credibility.Core.bestZ_eq' },
        );
      }
      steps.push({ name: 'rates', formula: F.rates, values: res.rates, badge: 'proved', lean: 'Credibility.BlendMoments.bestZ_optimal', note: `the parameters are plugged in: the formulas are optimal for the true K, τ²; off-balance ${(100 * offBal).toFixed(2)}%` });
      return steps;
    };
    return withSteps({ means: m, z, b, mu: res.mu, rates: res.rates, warnings, flags, K, theta, thetaFit, tauRaw, tau2, cbar, rhoTaper: rhoT, rhoFit, lags }, explain);
  }

  /**
   * Do a table's correlations cancel in sign (Finding 132)? `mean` = their average r̄, `net` = their mean square less its
   * sampling noise (1 − r̄²)²/(T − 1). Flagged when net is above 2r̄² and above r̄² by two standard errors.
   */
  function signCancel(Sig, T) {
    const r = [];
    for (let i = 0; i < Sig.length; i++) for (let j = i + 1; j < Sig.length; j++) {
      const d = Sig[i][i] * Sig[j][j];
      if (d > 0) r.push(Math.max(-1, Math.min(1, Sig[i][j] / Math.sqrt(d))));
    }
    if (r.length < 2 || !(T > 1)) return { flag: false, mean: 0, net: 0 };
    const mean = sum(r) / r.length, noise = (1 - mean * mean) ** 2 / (T - 1);
    const net = Math.max(sum(r.map((x) => x * x)) / r.length - noise, 0);
    return { flag: net > 2 * mean * mean && net - mean * mean > 2 * noise * Math.sqrt(2 / r.length), mean, net };
  }

  /** The projection step of fitCorr (this draw): Σ̂⁺, the nearest PSD table (G2a). */
  function projStep(proj) {
    return {
      name: 'Σ̂⁺ (nearest PSD)', formula: F.psdProj, values: [proj.clipped, proj.moved], badge: 'proved',
      lean: 'Credibility.ConeProjection.existsUnique_proj_posSemidef',
      note: (proj.clipped ? `Σ̂ was not positive semidefinite: ${proj.clipped} eigenvalue(s) set to 0, Frobenius distance moved ${proj.moved.toPrecision(3)}` : 'Σ̂ is positive semidefinite: Σ̂⁺ = Σ̂') +
        '; never further from the true Σ than Σ̂ (Frobenius norm, every draw); biased, unlike Σ̂, so τ̂² and ĉⱼ use Σ̂',
    };
  }

  /** The taper step of fitCorr (this draw). `proved`: Σ̂(⁺) ⪰ 0 and τ̂² > 0, so Σ̂(⁺) + τ̂²I ≻ 0. */
  function taperStep(rho, lags, proved, projected) {
    const lagText = lags ? '; r̄_d by distance: ' + lags.slice(0, 4).map((g) => `d=${g.d}: ${g.r.toFixed(2)}`).join(', ') + (lags.length > 4 ? ', …' : '') : '';
    return {
      name: 'tapered K̂', formula: `${projected ? F.taperP : F.taper};  ρ̂ = ${rho}`, values: [rho], badge: proved ? 'proved' : 'not proved yet',
      lean: proved ? 'Credibility.posDef_distTaper_hadamard' : null, gap: 'G2',
      note: (proved ? `${projected ? 'Σ̂⁺' : 'Σ̂'} ⪰ 0 and τ̂² > 0, so K̂ ≻ 0 for every ρ ∈ [0, 1]` : `${projected ? 'Σ̂⁺' : 'Σ̂'} + τ̂²I is not positive definite: K̂ ≻ 0 checked numerically at ρ = ${rho}, not by a theorem`) +
        `; ρ̂ by the plug-in criterion (${F.taperRule}), the damping study’s rule S3 (studies/LOG.md)${lagText}`,
    };
  }

  /**
   * Coefficients (λ, μ) of the corrected Wⱼ = λ·W + μ·σ̂ⱼ⁴ for one region's volumes w (Finding 47,
   * VcW.integral_vcWCorr): E W, E σ̂⁴ and Var σ̂² are exact sums over the forms of uₜ − σ̂² and σ̂²,
   * linear in σ⁴ and in the fourth cumulant k when Var ξₜ = σ²/wₜ and κ₄(ξₜ) = k/wₜ² (noise of a
   * fixed shape); (λ, μ) match both parts, so λW + μσ̂⁴ is unbiased for Var σ̂² for every σ², k.
   * Equal volumes: λ = (T−1)³/(T(T−2)(T−3)), μ = −2/(T(T−3)) (VcW.integral_vcWCorr_equal). T ≤ 3
   * (no solution): λ matches the σ⁴ part only, μ = 0 (unbiased under normal noise, low under skew).
   */
  function vcWCoef(wAll) {
    const w = wAll.filter((v) => v > 0), T = w.length, ws = sum(w), a = w.map((x) => x / ws), c = T / (T - 1);
    const D = (t, s) => (t === s ? 1 : 0) - a[s];
    const v1 = w.map((x) => 1 / x), k1 = w.map((x) => 1 / (x * x));
    const Ab = [];
    for (let s = 0; s < T; s++) { Ab.push([]); for (let r = 0; r < T; r++) { let z = 0; for (let t = 0; t < T; t++) z += w[t] * D(t, s) * D(t, r); Ab[s].push(z / (T - 1)); } }
    const parts = (G) => { // [σ⁴ part with the mean, its mean² part, k part]
      let m1 = 0, q = 0, kk = 0;
      for (let s = 0; s < T; s++) { m1 += G(s, s) * v1[s]; kk += k1[s] * G(s, s) ** 2; for (let r = 0; r < T; r++) q += G(s, r) ** 2 * v1[s] * v1[r]; }
      return { m2: m1 * m1, g: m1 * m1 + 2 * q, k: kk };
    };
    let EWs = 0, EWk = 0;
    for (let t = 0; t < T; t++) {
      const p = parts((s, r) => c * w[t] * D(t, s) * D(t, r) - Ab[s][r]);
      EWs += p.g / (T * (T - 1)); EWk += p.k / (T * (T - 1));
    }
    const sp = parts((s, r) => Ab[s][r]), Vs = sp.g - sp.m2, Vk = sp.k;
    const det = EWs * sp.k - EWk * sp.g;
    if (T >= 4 && Math.abs(det) > 1e-12 * Math.abs(EWs * sp.k)) return { lam: (Vs * sp.k - Vk * sp.g) / det, mu: (EWs * Vk - EWk * Vs) / det };
    return { lam: Vs / EWs, mu: 0 };
  }

  /**
   * Correlated Bühlmann–Straub with credibility-weighted variances
   * (studies/LOG.md, findings S15–S17 and the Ansatz; studies/runs/variance-credibility.js,
   * mode 'kappa' since S92, 'cred' before). Every parameter by a moment equation, nothing to tune, no damping:
   *   σ̂ⱼ² = Qⱼⱼ/(T−1), σ̂² = mean of the σ̂ⱼ²,
   *   Wⱼ = Aⱼ(σ̂⁴ + β²) + Cⱼκ̄, the noise of σ̂ⱼ² with a volume term (S89, VcKappa), β² = between-region
   *   variance of the σⱼ², κ̄ the mean fourth cumulant per unit volume (opts.vcW = 'own': Wⱼ from the yearly terms),
   *   σ̃ⱼ² = ζⱼσ̂ⱼ² + (1 − ζⱼ)σ̂², ζⱼ = β²/(β² + Wⱼ)   (Bühlmann–Straub one level up),
   *   ρ̂ = Σᵢ<ⱼ Qᵢⱼ / Σᵢ<ⱼ σ̃ᵢσ̃ⱼ((T − 2) + Sᵢⱼ²/(wᵢ*wⱼ*)), clipped to [0, 1),
   *   Σ̂ᵢⱼ = ρ̂σ̃ᵢσ̃ⱼSᵢⱼ/(wᵢ*wⱼ*) (i ≠ j), σ̃ⱼ²/wⱼ* (i = j); τ̂² by eq. (39) on Σ̂, truncated at 0.
   * K̂ = Σ̂ + τ̂²I ≻ 0 by Model.K_posDef (the ρ-table 1 / ρ̂ is PSD for ρ̂ ∈ [0, 1)).
   */
  function vcEstimate(data, opts) {
    const J = data.X.length, T = data.X[0].length, nj = requireYears(data), { wt, m } = cohortMeans(data), N = pairCounts(data, wt);
    const S = data.X.map(() => new Array(J)), Q = data.X.map(() => new Array(J));   // Sᵢⱼ symmetric; Qᵢⱼ only for i ≤ j
    for (let i = 0; i < J; i++) {
      const wi = data.w[i], xi = data.X[i], mi = m[i];
      for (let j = i; j < J; j++) {
        const wj = data.w[j], xj = data.X[j], mj = m[j];
        let s = 0, q = 0;
        for (let t = 0; t < T; t++) { const c = Math.sqrt(wi[t] * wj[t]); s += c; q += c * (xi[t] - mi) * (xj[t] - mj); }
        S[i][j] = S[j][i] = s; Q[i][j] = q;
      }
    }
    // one observed year: no own variance (NaN), ζⱼ = 0 below, so σ̃ⱼ² = σ̂²; `var2` the regions that do have one
    const own = Q.map((row, j) => (nj[j] > 1 ? row[j] / (nj[j] - 1) : NaN));   // Tⱼ − 1: each region's own history
    const var2 = own.map((_, j) => j).filter((j) => nj[j] > 1), J2 = var2.length, of2 = (a) => (J2 === J ? a : var2.map((j) => a[j]));
    // opts.vcW: 'kappa' (default, the volume-aware Wⱼ below) or 'own' (Wⱼ from the region's own yearly terms,
    // the default until 2026-11-29: 1.3–3.3× BS's error in claim worlds with eq. (39)'s τ̂², S89, 1.2–1.9× with MINQUE; ζⱼ = 1 for a loss-free region).
    const ownW = !!(opts && (opts.vcW === 'own' || opts.corrW || opts.pooled));   // pooled: ζⱼ = 0, the plain mean as before
    const W = !ownW ? new Array(J) : own.map((sj, j) => {   // the default's Wⱼ are filled in below
      const k = nj[j], u = [];
      if (k < 2) return NaN;
      for (let t = 0; t < T; t++) if (data.w[j][t] > 0) u.push(data.w[j][t] * (data.X[j][t] - m[j]) ** 2 * k / (k - 1));
      const raw = sum(u.map((x) => (x - sj) ** 2)) / (k * (k - 1));
      // opts.corrW: the corrected Wⱼ, unbiased (Finding 47); off by default: it worsens the rates against the raw Wⱼ (S80, S227).
      if (!(opts && opts.corrW)) return raw;
      const { lam, mu } = vcWCoef(data.w[j]);
      return Math.max(lam * raw + mu * sj * sj, 0);
    });
    // opts.perturb (skewBias, derivatives only): { own: [k, f] } scales σ̂ₖ² by f (and Wₖ by f², as scaling
    // region k's residuals would) without touching the cross-products; { q: x } shifts ρ̂'s numerator by x·(its denominator);
    // { tau: x } adds x to τ̂².
    const P = opts && opts.perturb;
    if (P && P.own) { own[P.own[0]] *= P.own[1]; W[P.own[0]] *= P.own[1] ** 2; }
    // the pooled σ̂²: regions weighted by their degrees of freedom Tⱼ − 1, as BS (the plain mean for equal histories)
    let pooled = sum(own.map((x, j) => (nj[j] > 1 ? (nj[j] - 1) * x : 0))) / (sum(nj) - J), betweenRaw, kappa = null;
    if (ownW) betweenRaw = J2 > 1 ? sum(of2(own).map((x) => (x - pooled) ** 2)) / (J2 - 1) - sum(of2(W)) / J2 : 0;
    else if (opts && PULL_RULES.includes(opts.vcW)) {   // corrBS/4, corrBS/5 and their variants (S268, S270), not the default
      const g = pullSteady(data, own, pooled, nj, var2, opts.vcW);
      betweenRaw = g.betweenRaw; kappa = g.kappa;
      for (let j = 0; j < J; j++) W[j] = g.W[j];
    } else {
      // Default (S89, S91 follow-up): Wⱼ = Aⱼ(σ̄⁴ + β²) + Cⱼκ̄, the exact noise of σ̂ⱼ² for cells with
      // Var = σⱼ²/w and fourth cumulant κⱼ/w³ (VcKappa.variance_sigHat_kappa), Aⱼ, Cⱼ from the volumes alone;
      // σ̄² = σ̂² (the plain mean, as BS: with β² = 0 corrBS is BS), then (β², κ̄) from E(σ̂ⱼ² − σ̄²)² =
      // β²(1 + Aⱼ) + Aⱼσ̄⁴ + Cⱼκ̄, a weighted regression across regions (weights 1/(β² + Wⱼ)²), iterated,
      // β², κ̄ truncated at 0 (as eq. (40)).
      const AC = data.w.map(vcKappaCoef);
      let b = 0, k = 0, c = pooled, nbRaw = 0;
      const Wv = AC.map((x) => x.A * c * c), pi = new Array(J);
      for (let it = 0; it < 50; it++) {
        for (let j = 0; j < J; j++) pi[j] = 1 / Math.max(b + Wv[j], 1e-300);
        let s11 = 0, s12 = 0, s22 = 0, t1 = 0, t2 = 0;
        for (const j of var2) {
          const w2 = pi[j] * pi[j], d = (own[j] - c) ** 2 - AC[j].A * c * c, x1 = 1 + AC[j].A, x2 = AC[j].C;
          s11 += w2 * x1 * x1; s12 += w2 * x1 * x2; s22 += w2 * x2 * x2; t1 += w2 * x1 * d; t2 += w2 * x2 * d;
        }
        const det = s11 * s22 - s12 * s12;
        let nb = Math.abs(det) > 1e-300 ? (s22 * t1 - s12 * t2) / det : t1 / s11, nk = Math.abs(det) > 1e-300 ? (s11 * t2 - s12 * t1) / det : 0;
        nbRaw = nb;
        if (nk < 0) { nk = 0; nb = t1 / s11; nbRaw = nb; }
        if (nb < 0) { nb = 0; nk = Math.max(0, t2 / s22); }
        const done = Math.abs(nb - b) <= 1e-10 * (1 + nb) && Math.abs(nk - k) <= 1e-10 * (1 + nk);
        b = nb; k = nk;
        for (let j = 0; j < J; j++) Wv[j] = AC[j].A * (c * c + b) + AC[j].C * k;
        if (done) break;
      }
      betweenRaw = nbRaw; kappa = k;
      for (let j = 0; j < J; j++) W[j] = Wv[j];
    }
    const between = Math.max(0, betweenRaw);
    // opts.pooled: one noise variance for all regions (ζⱼ = 0), the Finding 35 remedy.
    const zeta = W.map((Wj, j) => (nj[j] > 1 && between > 0 && !(opts && opts.pooled) ? between / (between + Wj) : 0));
    const s2mix = own.map((x, j) => (nj[j] > 1 ? zeta[j] * x + (1 - zeta[j]) * pooled : pooled));
    // opts.pull (Finding 155; not a default, protocol studies/runs/pull-cap.js): σ̃ⱼ² may differ from the region's own σ̂ⱼ² by at most
    // the factor Hⱼ = 1 + the relative standard error of σ̂ⱼ² as the fit states it at the pooled variance, √(Aⱼ + Cⱼκ̄/σ̂⁴) (√(2/(T − 1))
    // without a volume term). No bound for a region without claims variation (σ̂ⱼ² = 0): its own estimate is no benchmark.
    // opts.oneWeight = τ² (Finding 163; not a default, S232, studies/runs/one-weight.js: small gain over corrBS/3): one weight for all regions instead of the ζⱼ,
    // ω̂ = (1 − N̂/S)⁺, S = Σqⱼ(σ̂ⱼ² − σ̂²)², N̂ = Σqⱼ(1 − aⱼ)·(Aⱼσ̂ⱼ⁴ + Cⱼκ̄)/(1 + Aⱼ) the noise in S (aⱼ the region's share of the pool);
    // qⱼ ∝ τ⁴/(wⱼ*(τ² + σ̂²/wⱼ*)³): what a small error in σ̃ⱼ² costs the volume-weighted rates, at the pooled variance.
    if (opts && opts.oneWeight !== undefined && !ownW && pooled > 0) {
      const t2 = Math.max(opts.oneWeight, 0), df = sum(nj) - J;
      let Sq = 0, Nq = 0;
      for (const j of var2) {
        const { A, C } = vcKappaCoef(data.w[j]), q = t2 > 0 ? t2 * t2 / (wt[j] * (t2 + pooled / wt[j]) ** 3) : wt[j] ** 2;   // the limit τ² → 0
        Sq += q * (own[j] - pooled) ** 2; Nq += q * (1 - (nj[j] - 1) / df) * (A * own[j] ** 2 + C * kappa) / (1 + A);
      }
      const om = Sq > 0 ? Math.max(0, 1 - Nq / Sq) : 0;
      for (let j = 0; j < J; j++) if (nj[j] > 1) { zeta[j] = om; s2mix[j] = om * own[j] + (1 - om) * pooled; }
    }
    const s2raw = !(opts && opts.pull) || ownW ? s2mix : s2mix.map((x, j) => {
      if (!(nj[j] > 1) || !(own[j] > 0) || !(pooled > 0)) return x;
      const { A, C } = vcKappaCoef(data.w[j]), H = 1 + Math.sqrt(A + C * kappa / (pooled * pooled));
      return Math.min(Math.max(x, own[j] / H), own[j] * H);
    });
    // opts.sigLevel (G1c, Finding 48, S81: not a default): rescale the σ̃ⱼ² to the σ̂ⱼ²'s average (VcW.sum_shrink_le_iff: it is low).
    const lev = opts && opts.sigLevel ? pooled / (sum(s2raw) / J) : 1;
    const s2 = s2raw.map((x) => x * lev);
    const sd = s2.map(Math.sqrt);
    // opts.rhoOwn (G1c, Finding 48, S81: not a default): ρ̂'s denominator from the own σ̂ⱼ instead of the σ̃ⱼ.
    const sdr = opts && opts.rhoOwn ? own.map((x, j) => (nj[j] > 1 ? Math.sqrt(x) : sd[j])) : sd;
    // a pair with a one-year region has Qᵢⱼ and its denominator exactly 0: skipped, so that rounding cannot stand in for ρ̂;
    // no informative pair at all: ρ̂ = 0
    let qn = 0, qa = 0;
    for (let i = 0; i < J; i++) for (let j = i + 1; j < J; j++) if (nj[i] > 1 && nj[j] > 1) { qn += Q[i][j]; qa += sdr[i] * sdr[j] * (N[i][j] + S[i][j] ** 2 / (wt[i] * wt[j])); }
    if (P && P.q) qn += P.q * qa;
    const rhoRaw = qa === 0 && qn === 0 ? 0 : qn / qa, rho = Math.min(Math.max(rhoRaw, 0), 1 - 1e-9);
    const Sig = S.map((row, i) => row.map((x, j) => (i === j ? s2[i] / wt[i] : rho * sd[i] * sd[j] * x / (wt[i] * wt[j]))));
    const tt = thesisTau(m, wt, Sig);
    // τ̂² (default: one-step MINQUE, studies/LOG.md S167, Finding 111; no hand-set prior):
    // opts.tau = 'minque' names the default; opts.tau = 'thesis': eq. (39)'s moment estimator instead (thesisTau);
    // opts.tau = 'fh' (literature §10o, studies/LOG.md S100): the precision-weighted moment equation;
    // opts.tau = a number: that τ² (a control for studies, reads the truth).
    // The MINQUE step starts at eq. (39)'s own τ̂² truncated at 0 and takes Σ̂ as given.
    const tauBase = opts && opts.tau === 'thesis' ? tt.tau2 : opts && opts.tau === 'fh' ? fhTau(m, Sig)
      : opts && typeof opts.tau === 'number' ? opts.tau : minqueTau(m, Sig, Math.max(tt.tau2, 0));
    const tauRaw = tauBase + (P && P.tau ? P.tau : 0);
    // opts.tilt (Finding 95, S149; not a default): the blend's diagonal v = σ̃ⱼ²/wⱼ* is replaced by the v' whose z is the mean
    // of z at σ̃ⱼ²e^{±eⱼ}, eⱼ = √(ζⱼWⱼ)/σ̃ⱼ² (the fit's own relative sd of σⱼ², BS one level up, no free number): z = τ²/(τ² + v) is
    // a sigmoid in log v, so this raises σ̃ⱼ² where z > 1/2 and lowers it where z < 1/2. tilt = −1: the opposite shift (a control).
    // ρ̂, the off-diagonals and τ̂² keep the untilted σ̃ⱼ² (Finding 48: only the diagonal moves).
    let s2d = s2;
    if (opts && opts.tilt && Math.max(tauRaw, 0) > 0) {
      // tilt 'down' / 'up': only the cohorts with z < 1/2 (σ̃ⱼ² down) / z > 1/2 (σ̃ⱼ² up), a diagnostic for S149
      const t2 = Math.max(tauRaw, 0), sg = opts.tilt < 0 ? -1 : 1, side = opts.tilt === 'down' ? -1 : opts.tilt === 'up' ? 1 : 0;
      s2d = s2.map((x, j) => {
        const e = x > 0 ? Math.min(Math.sqrt(zeta[j] * W[j]) / x, 1) : 0;
        if (!(e > 0)) return x;
        const v = x / wt[j], z0 = t2 / (t2 + v);
        if (side && (z0 > 0.5 ? 1 : -1) !== side) return x;
        const zb = z0 + sg * ((t2 / (t2 + v * Math.exp(e)) + t2 / (t2 + v * Math.exp(-e))) / 2 - z0);
        return t2 * (1 - zb) / zb * wt[j];
      });
    }
    return { m, wt, S, own, pooled, W, betweenRaw, between, kappa, zeta, s2, s2d, qa, rhoRaw, rho, Sig, c: tt.c, tauRaw, t2: Math.max(tauRaw, 0) };
  }

  /**
   * The exact coefficients of Var(σ̂ⱼ²) = Aσⱼ⁴ + Cκⱼ for one region with volumes w (VcKappa.variance_sigHat_kappa):
   * σ̂ⱼ² = rᵀGr with G = MᵀDM/(T − 1), M = I − 1aᵀ, aₜ = wₜ/w*, D = diag w; A = 2Σₛᵣ Gₛᵣ²/(wₛwᵣ), C = Σₜ Gₜₜ²/wₜ³
   * (equal volumes: 2/(T − 1) and 1/(Tw), VcKappa.coefA_const, coefC_const).
   */
  function vcKappaCoef(wAll) {
    // a function of the volumes alone, which most draws of a study share: the last ones are kept, found by their sum and compared in full
    if (!Array.isArray(wAll)) return kappaCoef(wAll);   // a typed array rounds differently: never share its result with a plain one
    const key = sum(wAll), hit = KAPPA_COEF.get(key);
    if (hit && hit.w.length === wAll.length && hit.w.every((v, t) => v === wAll[t])) return hit.AC;
    const AC = Object.freeze(kappaCoef(wAll));
    if (KAPPA_COEF.size >= 1000) KAPPA_COEF.clear();
    KAPPA_COEF.set(key, { w: wAll.slice(), AC });
    return AC;
  }
  const KAPPA_COEF = new Map();
  function kappaCoef(wAll) {
    const w = wAll.filter((v) => v > 0), n = w.length, W = sum(w), a = w.map((v) => v / W);   // years with no volume drop out
    const G = (s, r) => (w[s] * (s === r ? 1 : 0) - w[s] * a[r] - w[r] * a[s] + W * a[s] * a[r]) / (n - 1);
    let A = 0, C = 0;
    for (let s = 0; s < n; s++) { C += G(s, s) ** 2 / w[s] ** 3; for (let r = 0; r < n; r++) A += 2 * G(s, r) ** 2 / (w[s] * w[r]); }
    return { A, C };
  }

  /**
   * The coefficients that tell κ from σ⁴ inside one region (T ≥ 4 observed years; cells with variance σ²/w and fourth cumulant κ/w³, as
   * kappaCoef). With uₜ = wₜ(Xₜ − X̄)²·T/(T − 1) and R = Σ(uₜ − σ̂²)²/(T(T − 1)): E R = e₁σ⁴ + e₂κ and E σ̂⁴ = (1 + A)σ⁴ + Cκ, so
   * N = (1 + A)R − e₁σ̂⁴ has mean det·κ, det = (1 + A)e₂ − e₁C, whatever σ² is. At T = 3 and equal volumes det = 0 (R is then a multiple of σ̂⁴).
   */
  function withinCoef(wAll) {
    const w = wAll.filter((v) => v > 0), T = w.length, ws = sum(w), D = (t, s) => (t === s ? 1 : 0) - w[s] / ws, { A, C } = kappaCoef(w);
    const G = w.map((_, s) => w.map((__, r) => { let z = 0; for (let t = 0; t < T; t++) z += w[t] * D(t, s) * D(t, r); return z / (T - 1); }));
    let e1 = 0, e2 = 0;
    for (let t = 0; t < T; t++) {
      let m1 = 0, q = 0;
      for (let s = 0; s < T; s++) for (let r = 0; r < T; r++) {
        const h = T / (T - 1) * w[t] * D(t, s) * D(t, r) - G[s][r];
        q += h * h / (w[s] * w[r]); if (s === r) { m1 += h / w[s]; e2 += h * h / w[s] ** 3; }
      }
      e1 += m1 * m1 + 2 * q;
    }
    e1 /= T * (T - 1); e2 /= T * (T - 1);
    return { A, C, e1, det: (1 + A) * e2 - e1 * C };
  }

  const PULL_RULES = ['within', 'volumes', 'within-true', 'within-skew'];

  /**
   * The spread β² of the regions' variances and the kurtosis κ̄ for ζⱼ, without the default's fault with equal volumes (S267, S268): there the
   * regression on the columns 1 + Aⱼ and Cⱼ has two parallel columns, and round-off or tiny volume differences decide. Here all is computed in
   * units of σ̂² and of the mean Cⱼ, so the units of the data drop out, and both rules are continuous in the volumes, equal ones included.
   *   'within'   κ̄ from the yearly terms inside each region (withinCoef; needs a region with 4 observed years, else 'volumes'), cut at 0; then
   *              β² = the rest of the excess spread, one equation. Regions are weighed by the variance of Nⱼ under normal noise and equal volumes.
   *   'volumes'  the default's regression, with β̂² multiplied by M²/(M² + V): V = 2/(its information after κ̄), the variance of β̂²; M the
   *              excess spread if all of it were true. Volumes that do not tell give V → ∞, so β² = 0 (all kurtosis: the pooled variance).
   * Two more rules (S270) are 'within' when a region has 4 observed years and otherwise go the other way when the volumes do not tell:
   *   'within-true'  f·β̂² + (1 − f)M with the same f = M²/(M² + V): what the volumes do not explain is called true spread (κ̄ = 0).
   *   'within-skew'  the same with M less the kurtosis that the skewness implies, κ ≥ κ₃²/σ² (thirdSquared; Cauchy–Schwarz for compound Poisson
   *                  claims, an assumption on the claims; needs 3 observed years, with 2 it is 'within-true').
   */
  function pullSteady(data, own, c, nj, var2, rule) {
    const J = own.length, AC = data.w.map(vcKappaCoef), zero = { betweenRaw: 0, kappa: 0, W: AC.map((x) => x.A * c * c) };
    if (!(c > 0) || var2.length < 2) return zero;
    const cbar = sum(var2.map((j) => AC[j].C)) / var2.length, y = own.map((x) => x / c), four = rule !== 'volumes' ? var2.filter((j) => nj[j] >= 4) : [];
    let kw = null;
    if (four.length) {
      let num = 0, den = 0;
      const even = new Map();   // equal volumes, by the number of years
      for (const j of four) {
        const n = nj[j], f = withinCoef(data.w[j]), u = [];
        if (!even.has(n)) even.set(n, withinCoef(new Array(n).fill(1)));
        const q = even.get(n);
        let mean = 0; const ws = sum(data.w[j]);
        for (let t = 0; t < data.w[j].length; t++) mean += data.w[j][t] * data.X[j][t] / ws;
        for (let t = 0; t < data.w[j].length; t++) if (data.w[j][t] > 0) u.push(data.w[j][t] * (data.X[j][t] - mean) ** 2 * n / ((n - 1) * c));
        const R = sum(u.map((x) => (x - y[j]) ** 2)) / (n * (n - 1)), N = (1 + f.A) * R - f.e1 * y[j] * y[j];
        // Var N at normal noise and n equal volumes (k-statistics): (det/C)²·24(n + 1)/(n(n − 1)(n − 2)(n − 3))
        const h = f.det * cbar / ((q.det / q.C) ** 2 * 24 * (n + 1) / (n * (n - 1) * (n - 2) * (n - 3)));
        num += h * N; den += h * f.det / cbar;
      }
      kw = Math.max(num / den, 0);
    }
    const rest = kw === null && (rule === 'within-true' || rule === 'within-skew'), kS = rest && rule === 'within-skew' ? Math.max(thirdSquared(data, c), 0) * cbar : 0;
    let b = 0, k = kw === null ? 0 : kw, raw = 0;
    for (let it = 0; it < 200; it++) {
      let s11 = 0, s12 = 0, s22 = 0, t1 = 0, t2 = 0;
      for (const j of var2) {
        const A = AC[j].A, x1 = 1 + A, x2 = AC[j].C / cbar, w2 = 1 / (b + A * (1 + b) + x2 * k) ** 2, d = (y[j] - 1) ** 2 - A;
        s11 += w2 * x1 * x1; s12 += w2 * x1 * x2; s22 += w2 * x2 * x2; t1 += w2 * x1 * d; t2 += w2 * x2 * d;
      }
      let nb, nk;
      if (kw !== null) { nk = kw; raw = (t1 - s12 * kw) / s11; nb = Math.max(raw, 0); }
      else if (rest) {
        const info = Math.max(s11 - s12 * s12 / s22, 0), top = (t1 - s12 * kS) / s11, M = Math.max(top, 0);
        const free = info > 0 ? Math.max((t1 - s12 * t2 / s22) / info, 0) : 0, f = M > 0 ? M * M * info / (M * M * info + 2) : 0;
        raw = M > 0 ? M - f * (M - Math.min(free, M)) : top; nb = Math.max(raw, 0); nk = Math.max((t2 - s12 * nb) / s22, 0);
      } else {
        const info = Math.max(s11 - s12 * s12 / s22, 0), M = Math.max(t1 / s11, 0);
        // β̂² of the regression with κ ≥ 0, β² ≥ 0: between 0 and M; without information any value in between fits as well, and f = 0
        const free = info > 0 ? (t1 - s12 * t2 / s22) / info : 0, f = M > 0 ? M * M * info / (M * M * info + 2) : 0;
        raw = M > 0 ? f * Math.min(free, M) : t1 / s11; nb = Math.max(raw, 0); nk = Math.max((t2 - s12 * nb) / s22, 0);
      }
      const done = Math.abs(nb - b) <= 1e-13 * (1 + nb) && Math.abs(nk - k) <= 1e-13 * (1 + nk);
      b = nb; k = nk;
      if (done) break;
    }
    return { betweenRaw: raw * c * c, kappa: k * c * c / cbar, W: AC.map((x) => (x.A * (1 + b) + x.C / cbar * k) * c * c) };
  }

  /**
   * κ₃² per σ⁶ (cells with third cumulant κ₃/w²), from products of different regions only, so it is unbiased for one κ₃ and may be negative.
   * Nⱼ = Σₜ wₜ²(Xₜ − X̄)³ has mean gⱼκ₃, gⱼ = Σₜₛ wₜ²(δₜₛ − wₛ/w*)³/wₛ²; regions are weighed by the variance of Nⱼ under normal noise and n equal
   * volumes. Regions with 2 observed years say nothing (gⱼ = 0 at equal volumes) and are left out; fewer than two others: 0. c = σ̂².
   */
  function thirdSquared(data, c) {
    let s = 0, ss = 0, d = 0, dd = 0;
    for (let j = 0; j < data.w.length; j++) {
      const at = data.w[j].map((v, t) => t).filter((t) => data.w[j][t] > 0), n = at.length;
      if (n < 3) continue;
      const w = at.map((t) => data.w[j][t]), x = at.map((t) => data.X[j][t]), W = sum(w), m = sum(x.map((v, t) => w[t] * v)) / W;
      let N = 0, g = 0;
      for (let t = 0; t < n; t++) { N += w[t] ** 2 * ((x[t] - m) / Math.sqrt(c)) ** 3; for (let r = 0; r < n; r++) g += (w[t] / w[r]) ** 2 * ((t === r ? 1 : 0) - w[r] / W) ** 3; }
      const g0 = (n - 1) * (n - 2) / n, V = g0 * g0 * (W / n) * 6 * n / ((n - 1) * (n - 2)), a = g * N / V, h = g * g / V;
      s += a; ss += a * a; d += h; dd += h * h;
    }
    const den = d * d - dd;
    return den > 1e-12 * d * d ? (s * s - ss) / den : 0;
  }

  /** vcEstimate for a refit without some years: a region left with no observed year is out of it and gets the pooled σ̂². */
  function vcEstimateLess(data, opts) {
    const part = observedPart(data), p = vcEstimate(part.data, opts);
    if (part.data === data) return p;
    const fill = (a) => { const r = data.w.map(() => p.pooled); part.keep.forEach((j, k) => { r[j] = a[k]; }); return r; };
    return Object.assign({}, p, { s2: fill(p.s2), s2d: fill(p.s2d) });
  }

  /** K̂, the GLS blend and its known-parameter MSE g₁₂ⱼ for parameters p, on the design (wt, S) and means m. */
  function vcBlend(p, wt, S, m) {
    const J = m.length, sd = p.s2.map(Math.sqrt);
    const K = S.map((row, i) => row.map((x, j) => (i === j ? (p.s2d || p.s2)[i] / wt[i] + p.t2 : p.rho * sd[i] * sd[j] * x / (wt[i] * wt[j]))));
    const { b, z: z0, s2 } = bestBlendWeights(K, p.t2);
    const z = p.t2 > 0 ? z0 : z0.map(() => 0);
    const res = blend(m, z, b);
    const g = Array.from({ length: J }, (_, j) => blendMSE(K, p.t2, b, s2, j, z[j]));
    return { K, b, z, s2, mu: res.mu, rates: res.rates, g };
  }

  /** Spearman rank correlation of the region variances σ̂ⱼ² with the region means (average ranks for ties). */
  function levelNoiseLink(ownAll, mAll) {
    const has = ownAll.map((x) => !Number.isNaN(x)), own = ownAll.filter((_, j) => has[j]), m = mAll.filter((_, j) => has[j]);   // regions with one year have no σ̂ⱼ²
    const J = m.length;
    if (J < 8 || own.some((x) => !Number.isFinite(x))) return null;
    const rank = (a) => { const o = a.map((v, i) => [v, i]).sort((x, y) => x[0] - y[0]), r = []; for (let i = 0, k; i < o.length; i = k + 1) { k = i; while (k + 1 < o.length && o[k + 1][0] === o[i][0]) k++; for (let q = i; q <= k; q++) r[o[q][1]] = (i + k) / 2; } return r; };
    const a = rank(own), b = rank(m), ma = sum(a) / J, mb = sum(b) / J;
    let c = 0, da = 0, db = 0;
    for (let i = 0; i < J; i++) { c += (a[i] - ma) * (b[i] - mb); da += (a[i] - ma) ** 2; db += (b[i] - mb) ** 2; }
    const r = da > 0 && db > 0 ? c / Math.sqrt(da * db) : 0;
    return { r, flag: r >= 0.6 };
  }

  function fitVC(data, opts) {
    const pooled = !!(opts && opts.pooled), p = vcEstimate(data, opts), { m, wt, S } = p, J = m.length;
    const tauKind = opts && opts.tau === 'thesis' ? 'thesis' : opts && (opts.tau === 'fh' || typeof opts.tau === 'number') ? 'other' : 'minque';
    const { K, b, z, mu, rates } = vcBlend(p, wt, S, m);
    const offBal = sum(wt.map((x, j) => x * (m[j] - rates[j]))) / sum(wt.map((x, j) => x * m[j]));
    const flags = { tauNeg: p.tauRaw <= 0, zOver1: z.some((x) => x > 1), zNeg: z.some((x) => x < 0), bNeg: b.some((x) => x < 0), offBalance: Math.abs(offBal) > 0.01 };
    // Flags the optimum itself shows (studies/runs/vc-balance.js, studies/LOG.md findings S27–S29): with ρ̂ > 0
    // the true-K blend has negative b and z near 1 (so ẑ > 1 by noise); with ρ̂ > 0 or unequal σ̃ⱼ it is
    // balanced for the weights bⱼ/(1 − zⱼ), not for the exposures. These go to `notes`, not `warnings`.
    const expected = { zOver1: p.rho > 0, zNeg: false, bNeg: p.rho > 0, offBalance: p.rho > 0 || (!pooled && p.between > 0) };
    const why = p.rho > 0 ? 'expected under correlation' : 'expected with region-specific σⱼ';
    const msg = {   // each text is built only when its flag is set
      tauNeg: () => 'τ̂² ≤ 0, set to 0 (eq. (40)): no credibility, every region gets the portfolio level μ̂',
      zOver1: () => `z > 1 for ${z.filter((x) => x > 1).length} region(s): the rate moves past the region's own mean, away from μ̂` +
        (expected.zOver1 ? '; the best z of a large region is close to 1 here, so the estimate can land above 1 (capping it at 1 changes nothing measurable)' : ''),
      zNeg: () => `z < 0 for ${z.filter((x) => x < 0).length} region(s): with the true parameters a negative z can be the best blend (past a singularity the gap μ̂ⱼ − μ̂ flips sign together with z, and the own-data weight cⱼ = bⱼ + zⱼ(1 − bⱼ) stays bounded), so clipping z to 0 is not the fix; in a fit it more likely means K̂ is nearly singular: look at ρ̂ and τ̂²`,
      bNeg: () => `negative portfolio weight b for ${b.filter((x) => x < 0).length} region(s): GLS uses it as a hedge against correlated noise` +
        (expected.bNeg ? '; the best weights for the true K have negative entries too' : ''),
      // No fitted correlation: Finding 198 (a) gives the gap exactly, and one constant on every rate gives it back (balanced_rate_eq).
      offBalance: () => (p.rho === 0 && !pooled) ? `off-balance: the rates' total is ${Math.abs(100 * offBal).toFixed(1)}% ${offBal > 0 ? 'below' : 'above'} own experience's, because the regions with the larger fitted noise variances have the ${offBal > 0 ? 'higher' : 'lower'} means${offBal > 0 ? ' (usual when claims arrive one by one)' : ''} (Finding 198). To keep the total, add the same constant to every rate: E.keepTotal, or exposure balance` :
        `off-balance: Σ wⱼ*(μ̂ⱼ − μ̂ⱼᵇ) is ${(100 * offBal).toFixed(1)}% of the premium volume` +
        (expected.offBalance ? '; the best blend balances the weights bⱼ/(1 − zⱼ), not the exposures, and forcing exposure balance costs up to about 40% more error' : ''),
    };
    const warnings = [], notes = [];
    for (const k in flags) if (flags[k]) {
      if (expected[k]) notes.push(`${why[0].toUpperCase()}${why.slice(1)}: ${msg[k]()}`); else warnings.push(msg[k]());
    }
    // Data check (Finding 117, S175): per-cohort variances that track the level pull the portfolio level low.
    // Spearman correlation of σ̂ⱼ² with μ̂ⱼ; a note, not a warning: skewed noise alone gives a median of about 0.36
    // (S175 worlds, J = 10), so ≥ 0.6 also shows in about 20% of the draws where the variance is flat.
    const levelNoise = !pooled ? levelNoiseLink(p.own, m) : null;
    if (levelNoise && levelNoise.flag) notes.push(`σ̂ⱼ² rises with μ̂ⱼ across the ${J} regions (rank correlation ${levelNoise.r.toFixed(2)}): region variances then give high-level regions less weight and the portfolio level μ̂ reads low (Finding 117, Core.Estimates.integral_randomLin_tilt_sub_nonpos; S175: 8–18% low when the variance grows like the level, about 2% when it is flat). One pooled σ̂² removes it (the pooled variants).`);
    const explain = () => [
      { name: 'region means', formula: F.means, values: m, badge: 'proved', lean: 'Credibility.Model.a_special', note: 'aⱼₜ = wⱼₜ/wⱼ* (eq. (29))' },
      { name: 'σ̂ⱼ²', formula: F.vcSigma, values: p.own, badge: 'proved', lean: 'Credibility.Model.sigRhoHat_self', note: `pooled σ̂² = ${p.pooled.toPrecision(4)}` },
      ...(pooled ? [
        { name: 'σ̃ⱼ²', formula: F.vcPooled, values: p.s2, badge: 'not proved yet', gap: 'G1', note: 'one noise variance for all regions: a region with high draws does not get less weight for its high σ̂ⱼ²' },
      ] : [
      { name: 'Wⱼ, β²', formula: F.vcW, values: [p.betweenRaw], badge: 'not proved yet', gap: 'G1', note: `β² (between-region variance of the σⱼ²)${p.betweenRaw <= 0 ? ': ≤ 0, set to 0, so every σ̃ⱼ² is the pooled σ̂²' : ''}; κ̄ = ${p.kappa == null ? '–' : p.kappa.toPrecision(3)} (fourth cumulant per unit volume${p.kappa === 0 ? ', truncated at 0' : ''}). Wⱼ is the exact Var(σ̂ⱼ²) for cells with variance σⱼ²/w and fourth cumulant κⱼ/w³ (compound Poisson), from the volumes: a small or few-year region gets a small ζⱼ whatever its own σ̂ⱼ², and ζⱼ ≤ (T − 1)/(T + 1) for any data`, lean: 'Credibility.VcKappa.variance_sigHat_kappa' },
      { name: 'σ̃ⱼ²', formula: F.vcTilde, values: p.s2, badge: 'not proved yet', gap: 'G1', note: 'credibility for the variances (Bühlmann one level up: VcKappa.zeta_eq, with estimated β², κ̄). Watch out: if the claim size grows with the level (σⱼ² rising with μⱼ), region variances tilt the weights against high-level regions and the level reads low, 8–18% in S175; the pooled variance is not tilted (Finding 117, proved: only a flat tilt is unbiased)' },
      ]),
      { name: 'ρ̂', formula: F.vcRho, values: [p.rhoRaw], badge: 'proved', hyp: 'commonRho', lean: 'Credibility.Unequal.rhoPooled_unbiasedMean', note: `one common correlation by a moment equation, E Qᵢⱼ = σᵢσⱼρ((T−2) + Sᵢⱼ²/(wᵢ*wⱼ*)); unbiased with the true σⱼ in the denominator, not with σ̃ⱼ plugged in (a ratio)${p.rhoRaw < 0 ? '; negative, set to 0' : p.rhoRaw >= 1 ? '; ≥ 1, set just below 1' : ''}` },
      { name: 'τ̂²', formula: tauKind === 'thesis' ? F.vcTau39 : tauKind === 'other' ? 'τ̂² set by the option tau (a control for studies)' : F.vcTau, values: [p.tauRaw], badge: 'not proved yet', gap: 'G1', note: `on the common-ρ Σ̂: unbiased if Σ̂ is${p.tauRaw <= 0 ? '; negative: truncated to 0 (eq. (40))' : ''}. ${tauKind === 'thesis' ? 'Eq. (39), selected with tau: \'thesis\'; the default is the one-step MINQUE (' + TAU_MINQUE_NOTE + ').' : tauKind === 'minque' ? TAU_MINQUE_NOTE + '.' : 'Not the default τ̂² (the default is the one-step MINQUE).'}` },
      { name: 'K̂', formula: F.vcK, values: [p.rho], badge: 'proved', lean: 'Credibility.Model.K_posDef', note: `K̂ ≻ 0 for any ρ̂ ∈ [0, 1): no damping, no θ; ρ̂ = ${p.rho.toFixed(3)}` },
      { name: 'b', formula: F.gls, values: b, badge: 'proved', lean: 'Credibility.glsWeight_optimal' },
      { name: 'z', formula: F.z26, values: z, badge: 'proved', lean: 'Credibility.Core.bestZ_eq' },
      { name: 'rates', formula: F.rates, values: rates, badge: 'proved', lean: 'Credibility.BlendMoments.bestZ_optimal', note: `the parameters are plugged in: the formulas are optimal for the true K, τ²; off-balance ${(100 * offBal).toFixed(2)}%` },
    ];
    return withSteps({ means: m, z, b, mu, rates, warnings, notes, flags, expected, levelNoise, K, tauRaw: p.tauRaw, tau2: p.t2, rho: p.rho, rhoRaw: p.rhoRaw, sigma2: p.s2, between: p.between, theta: 1 }, explain);
  }

  /**
   * Plug-in best linear unbiased predictor (Finding 18) on corrBS's K̂ and τ̂²: each region's rate
   * Σᵢ d̂ᵢμ̂ᵢ with d̂ = blupWeight(K̂, τ̂², j), using every other region individually rather than
   * through μ̂. Optimal for the true K (Core.blupWeight_optimal); whether it survives estimating
   * every K̂ᵢⱼ is what the app shows. `c` holds the own-data weights d̂ⱼⱼ; `levelMSE` the plug-in MSE.
   */
  function fitBLUP(data, opts) {
    return blupOn(fitVC(data, opts));
  }

  /**
   * The plug-in BLUP on the thesis's full K̂ tapered by ρ̂^|i−j| (fitCorr with taper 'distance'):
   * for ordered regions with many pairs (studies/runs/taper-blup.js, studies/LOG.md S36–S37).
   */
  function fitBLUPTaper(data) {
    const base = fitCorr(data, { taper: 'distance' });
    return Object.assign(blupOn(base), { rhoTaper: base.rhoTaper, rhoFit: base.rhoFit });
  }

  /** The BLUP's rates, weights and plug-in level MSE on a fitted base's K̂ and τ̂² (Core.blupWeight_optimal). */
  function blupOn(base) {
    const { K, tau2, means: m, b } = base, J = m.length;
    const D = blupRows(K, tau2);
    const rates = D.map((d) => sum(d.map((x, i) => x * m[i])));
    const c = D.map((d, j) => d[j]);
    const levelMSE = D.map((d, j) => linMse(K, tau2, j, d));
    const negOther = D.filter((d, j) => d.some((x, i) => i !== j && x < 0)).length;
    const warnings = base.flags.tauNeg ? [base.warnings.find((w) => w.startsWith('τ̂²')) || 'τ̂² ≤ 0, set to 0: every region gets the portfolio level'] : [];
    const explain = () => base.steps.filter((s) => !['b', 'z', 'rates'].includes(s.name)).concat([
      { name: 'b', formula: F.gls, values: b, badge: 'proved', lean: 'Credibility.glsWeight_optimal' },
      { name: 'BLUP weights', formula: F.blupD, values: c, badge: 'proved', lean: 'Credibility.Core.blupWeight_optimal', note: `the weights sum to 1 and use every region individually; ${negOther} region(s) give some other region a negative weight` },
      { name: 'rates', formula: F.blupRates, values: rates, badge: 'proved', lean: 'Credibility.Core.Estimates.blup_mse_optimal', note: 'the parameters are plugged in: optimal among all unbiased linear predictors for the true K, τ²' },
    ]);
    return withSteps({ means: m, z: null, b, c, weights: D, mu: base.mu, rates, warnings, notes: [], flags: { tauNeg: base.flags.tauNeg }, K, tau2, rho: base.rho, theta: base.rhoTaper == null ? 1 : null, levelMSE }, explain);
  }

  /**
   * The plug-in BLUP on corrBS's K̂ as three means (Handbook res:blup_equicorr; Core.blupWeight_equicorr,
   * Model.blupWeight_of_stable): with sⱼ = σ̃ⱼ/√wⱼ* (the noise sd of μ̂ⱼ), dⱼ = τ̂² + (1 − ρ̂)sⱼ²,
   * S = Σ sᵢ/dᵢ, Q = Σ sᵢ²/dᵢ, region j's rate is zⱼμ̂ⱼ + yⱼμ̂ˢ + (1 − zⱼ − yⱼ)μ̂_GLS with zⱼ = τ̂²/dⱼ,
   * yⱼ = −zⱼρ̂sⱼS/(1 + ρ̂Q), μ̂ˢ = Σ (sᵢ/dᵢ)μ̂ᵢ/S and the GLS weights of diag(d) + ρ̂ssᵀ by Sherman–Morrison:
   * no matrix inverse. corrBS's K̂ is exactly that matrix when every region's volume share is stable over
   * the years (wⱼₜ = vⱼuₜ, then Sᵢⱼ = √(wᵢ*wⱼ*)); otherwise it is the stable-share approximation with
   * K̂'s diagonal, and `gap` / `rateGap` are its distance from the exact blupWeight(K̂, τ̂², j).
   * `drift` = maxⱼₜ |wⱼₜ/wⱼ* − w·ₜ/w**|, 0 iff the shares are stable. `bsZ`: Bühlmann–Straub's z (fitBS).
   * Unequal histories (unobserved cells have w = 0): K̂'s Sᵢⱼ = Σₜ √(wᵢₜwⱼₜ) runs over the years both regions were
   * observed and is < √(wᵢ*wⱼ*) unless the two histories coincide with proportional volumes, so the three means are
   * the stable-share approximation (drift > 0, `ragged`); sⱼ² = σ̃ⱼ²/wⱼ* is still μ̂ⱼ's noise variance.
   */
  function blupThreeMeans(data, opts) {
    const f = fitVC(data, opts), m = f.means, J = m.length, wt = data.w.map(sum), wall = sum(wt), T = data.w[0].length;
    const r = f.rho, t2 = f.tau2, s = f.sigma2.map((x, i) => Math.sqrt(x / wt[i])), d = s.map((x) => t2 + (1 - r) * x * x);
    const S = sum(s.map((x, i) => x / d[i])), Q = sum(s.map((x, i) => x * x / d[i])), g = r * S / (1 + r * Q);
    const ws = s.map((x, i) => x / d[i] / S);
    const u = d.map((di, i) => 1 / di - g * s[i] / di), b = u.map((x) => x / sum(u));
    const z = d.map((di) => t2 / di), y = z.map((zj, j) => -zj * s[j] * g);
    const rest = z.map((zj, j) => 1 - zj - y[j]);
    const weights = z.map((zj, j) => ws.map((x, i) => (i === j ? zj : 0) + y[j] * x + rest[j] * b[i]));
    const exact = blupRows(f.K, t2);
    const gap = weights.map((w, j) => Math.max(...w.map((x, i) => Math.abs(x - exact[j][i]))));
    const dot = (w) => sum(w.map((x, i) => x * m[i]));
    const rates = weights.map(dot), rateGap = rates.map((x, j) => x - dot(exact[j]));
    const ut = Array.from({ length: T }, (_, t) => sum(data.w.map((row) => row[t])) / wall);
    const drift = Math.max(...data.w.map((row, j) => Math.max(...row.map((x, t) => Math.abs(x / wt[j] - ut[t])))));
    return { z, y, rest, s, d, ws, b, weights, exact, gap, rateGap, rates, drift, ragged: histLen(data).ragged, rho: r, tau2: t2, means: m, mus: dot(ws), muGls: dot(b), bsZ: fitBS(data).z, vcZ: f.z };
  }

  /**
   * The noise of the portfolio's total over regions on corrBS's K̂ (Finding 67; Handbook res:totalVar,
   * ProbabilityTheory.variance_sum_ge_of_correlation_ge, Model.Noise.variance_noiseTotal): Xⱼ = wⱼ*(μ̂ⱼ − μⱼ),
   * `full` = Σᵢₖ wᵢ*wₖ*Σ̂ᵢₖ with Σ̂ = K̂ − τ̂²I, `indep` = Σⱼ wⱼ*²Σ̂ⱼⱼ, `ratio` = full/indep and the equal-correlation
   * value `equi` = 1 + ρ̂(n_eff − 1), n_eff = (Σ sd)²/Σ Var. The pair correlations of K̂ are ρ̂Sᵢₖ/√(wᵢ*wₖ*) ≤ ρ̂
   * (Cauchy–Schwarz), so ratio ≤ equi, with equality for stable volume shares. Unequal histories: Sᵢₖ sums over the
   * years both regions were observed (0 when none), so the pair correlations are lower still and ratio < equi.
   */
  function totalNoise(data, opts) {
    const f = fitVC(data, opts), wt = data.w.map(sum), J = wt.length;
    const N = f.K.map((row, i) => row.map((x, k) => (i === k ? x - f.tau2 : x)));
    let full = 0;
    for (let i = 0; i < J; i++) for (let k = 0; k < J; k++) full += wt[i] * wt[k] * N[i][k];
    const v = wt.map((x, j) => x * x * N[j][j]), indep = sum(v), nEff = sum(v.map(Math.sqrt)) ** 2 / indep;
    return { full, indep, ratio: full / indep, nEff, rho: f.rho, equi: 1 + f.rho * (nEff - 1) };
  }

  /**
   * Balance a fit on exposures (the page's "Balance the total premium" switch, Finding 35): every
   * rate + D with D = Σᵢ wᵢ*(μ̂ᵢ − rateᵢ)/w**, so Σⱼ wⱼ* rateⱼ = Σⱼ wⱼ* μ̂ⱼ in every draw and the
   * portfolio level is unbiased in every world (Core.Estimates.integral_portfolio_sub_of_balanced).
   * For rates linear in μ̂ (weightsOf) the shifted weights d̂ⱼ' = d̂ⱼ + (w − Σₖ wₖ* d̂⁽ᵏ⁾)/w** still sum
   * to 1, so the plug-in MSE stays exact on K̂. The common shift is the best balanced correction when
   * cov(rateⱼ − μⱼ, D) is the same for every region (Core.commonShift_optimal); otherwise it loses at most
   * the fit's price against the BLUP (Core.commonShift_le_add_blendPrice, Finding 16): `shiftBound`, on K̂.
   */
  /**
   * The cross-fitted portfolio level (Finding 35, S63): for each year s, the pooled BLUP's weights from
   * corrBS's parameters fitted without year s (ρ̂, σ̂² from residuals, τ̂² from the other years' means),
   * on the full design; their exposure-weighted row c̄⁽ˢ⁾ applied to year s's cells, summed with the year
   * shares πₛ. With year shares common to the regions its bias is the level channel Σₛ πₛ Σᵢ cov(c̄ᵢ⁽ˢ⁾, μᵢ)
   * only, any distribution (Core.Estimates.integral_crossFit_sub), 0 when the weights are uncorrelated
   * with the levels (integral_crossFit_sub_eq_zero). The year shares πₛ are the portfolio's, common to the
   * regions, so this holds for any volumes (one shape is not needed); null when T < 3. `cbar` is Σₛ πₛ c̄⁽ˢ⁾
   * (sums to 1), for the first-order weights; `cs` the c̄⁽ˢ⁾, for the exact cell pricing (balanceAuto).
   */
  const cfCache = new WeakMap();
  function crossFitLevel(data) {
    if (cfCache.has(data)) return cfCache.get(data);
    const J = data.X.length, T = data.X[0].length, wt = data.w.map(sum), wall = sum(wt);
    const pi = Array.from({ length: T }, (_, t) => sum(data.w.map((row) => row[t])) / wall);
    let res = null;
    if (T >= 3) {
      const S = data.w.map((ri) => data.w.map((rj) => sum(ri.map((x, t) => Math.sqrt(x * rj[t])))));
      let level = 0; const cbar = new Array(J).fill(0), cs = [];
      for (let s = 0; s < T; s++) {
        const sub = { w: data.w.map((row) => row.filter((_, t) => t !== s)), X: data.X.map((row) => row.filter((_, t) => t !== s)) };
        if (!histLen(sub).n.some((x) => x > 1)) { cfCache.set(data, null); return null; }   // no variance without year s
        const p = vcEstimateLess(sub, { pooled: true }), sd = p.s2.map(Math.sqrt);
        const K = S.map((row, i) => row.map((x, j) => (i === j ? p.s2[i] / wt[i] + p.t2 : p.rho * sd[i] * sd[j] * x / (wt[i] * wt[j]))));
        const c = new Array(J).fill(0);
        blupRows(K, p.t2).forEach((d, j) => d.forEach((x, i) => { c[i] += wt[j] / wall * x; }));
        // Unequal histories: a region with no cell in year s (w = 0, X = 0) cannot carry weight, or the level reads low;
        // the weights go to the regions observed that year, renormalised to sum to 1 (they still depend only on the other years).
        if (data.w.some((row) => !(row[s] > 0))) {
          const tot = sum(c.map((x, i) => (data.w[i][s] > 0 ? x : 0)));
          if (!(tot > 1e-6)) { res = null; cfCache.set(data, null); return null; }
          for (let i = 0; i < J; i++) c[i] = data.w[i][s] > 0 ? c[i] / tot : 0;
        }
        level += pi[s] * sum(c.map((x, i) => x * data.X[i][s]));
        c.forEach((x, i) => { cbar[i] += pi[s] * x; });
        cs.push(c);
      }
      res = { level, cbar, pi, cs };
    }
    cfCache.set(data, res);
    return res;
  }

  /**
   * opts.target 'crossFit' (the page's switch since 2026-11-27, owner's decision on S63): shift to the
   * cross-fitted level L̂cf instead of the exposures; falls back to exposure balance when crossFitLevel is
   * null. Then the portfolio level is L̂cf in every draw, so its bias is the cross-fit's level channel
   * whatever the fit. The weights shown are first order (c̄ in place of the year-specific c̄⁽ˢ⁾).
   */
  function balanceFit(f, data, opts) {
    const { wt, m } = cohortMeans(data), wall = sum(wt);
    const cf = opts && opts.target === 'crossFit' ? crossFitLevel(data) : null;
    const D = cf ? cf.level - sum(wt.map((x, j) => x * f.rates[j])) / wall : sum(wt.map((x, j) => x * (m[j] - f.rates[j]))) / wall;
    const out = derive(f, { rates: f.rates.map((x) => x + D), shift: D, balanced: true, balanceTarget: cf ? 'crossFit' : 'exposure' });
    const W = weightsOf(f);
    if (W) {
      const g = wt.map((x, i) => ((cf ? cf.cbar[i] * wall : x) - sum(W.map((d, k) => wt[k] * d[i]))) / wall);
      out.weights = W.map((d) => d.map((x, i) => x + g[i]));
      out.c = out.weights.map((d, j) => d[j]);
      if (f.K) out.levelMSE = out.weights.map((d, j) => linMse(f.K, f.tau2, j, d));
    }
    const off = (t) => !/off-balance/.test(t);
    out.flags = Object.assign({}, f.flags, { offBalance: false });
    out.warnings = (f.warnings || []).filter(off);
    out.notes = (f.notes || []).filter(off);
    if (cf) out.weightsApprox = true;
    const st = cf ? BALANCE_CF_STEP : BALANCE_STEP, fb = opts && opts.target === 'crossFit' && !cf ? 'cross-fitted level not available (T < 3): exposure balance instead; ' : '';
    // Finding 16 bound (Core.commonShift_le_add_blendPrice): on K̂ (L = τ̂²I) the exposure shift loses against the
    // best balanced correction at most Σⱼ wⱼ*(dⱼ − d*ⱼ)ᵀK̂(dⱼ − d*ⱼ), the fit's price against the BLUP; 0 for the BLUP.
    let fb16 = '';
    if (!cf && W && f.K && !f.L && f.tau2 > 0) {
      let price = 0, mse = 0;
      const best = blupRows(f.K, f.tau2);
      W.forEach((dj, j) => {
        const e = best[j].map((x, i) => dj[i] - x);
        price += wt[j] * sum(e.map((x, i) => x * sum(f.K[i].map((k, l) => k * e[l]))));
        mse += wt[j] * linMse(f.K, f.tau2, j, dj);
      });
      out.shiftBound = price / mse;
      fb16 = `on K̂ this shift is at most ${(100 * out.shiftBound).toFixed(1)}% of the fit's MSE behind the best balanced correction (the fit's price against the BLUP; Core.commonShift_le_add_blendPrice, Finding 16); `;
    }
    return withSteps(out, () => (f.steps || []).concat([Object.assign({}, st, { values: [D], note: `D = ${D >= 0 ? '+' : '−'}${(100 * Math.abs(D)).toFixed(2)}% of the tariff; ` + fb + fb16 + st.note })]));
  }

  /**
   * Opt-in (Findings 173, 178, 179): the gain over own experience that the data show for one common k, any claims law, with a stated error.
   * Two questions. `atK`: what a FIXED k equal to the one used gains on average at these levels; any way of choosing k, any volumes.
   * `procedure`: what the whole method gains, the choice of k by the score included; needs equal year volumes within each cohort and cohort volumes within 5 to 1.
   * Assumes one σ² per unit of volume and own means that are uncorrelated (no year effect): remove a year effect first. It is not about the fitted
   * corrBS, whose rates use correlations and own variances. opts: k (default: the k of the smallest own score), error (0.05).
   * Lower limits are in the units of Σ wⱼ(rateⱼ − levelⱼ)², `share` is the limit over own experience's noise J·σ̂². Silent = no gain shown, not "no gain".
   */
  function gainShown(data, opts) {
    const o = opts || {}, err = o.error === undefined ? 0.05 : o.error, beta = err / 2;
    if (!(err > 0 && err < 1)) throw new Error('gainShown: error must lie between 0 and 1');
    const { wt, m } = cohortMeans(data), J = wt.length, W = sum(wt), w1 = Math.min(...wt), R = Math.max(...wt) / w1;
    if (J < 2 || !(w1 > 0)) throw new Error('gainShown: at least two cohorts, each with some volume');
    // own noise numbers: E tⱼ = σ² for any yearly volumes
    const n = data.w.map((w) => w.filter((x) => x > 0).length);
    const t = data.w.map((w, j) => (n[j] < 2 ? null : sum(w.map((x, s) => (x > 0 ? x * (data.X[j][s] - m[j]) ** 2 : 0))) / (n[j] - 1)));
    const seen = t.filter((x) => x !== null);
    if (!seen.length) throw new Error('gainShown: at least one cohort with two years');
    const s2 = sum(seen) / seen.length, eta = 0.2;
    // σ² is at least vL except with probability β (a bet on nonnegative numbers with mean σ²)
    let lo = 0, hi = s2 / beta + 1e-300;
    const bet = (x) => sum(seen.map((s) => Math.log1p(eta * (s / x - 1)))) - Math.log(1 / beta);
    for (let i = 0; i < 200; i++) { const mid = (lo + hi) / 2; if (mid > 0 && bet(mid) >= 0) lo = mid; else hi = mid; }
    const vL = lo;
    // D ≥ Σ (n + 1) maxⱼ x²(1 − x)ⁿ, x = w₁/wⱼ ∈ [1/R, 1]: the maximum over the whole range, then the tail in closed form
    let D = 1;
    if (R > 1 + 1e-9) {
      const x0 = 1 / R, q = 1 - x0, N = Math.ceil(2 * R);
      for (let i = 1; i < N; i++) { const x = Math.max(x0, 2 / (i + 2)); D += (i + 1) * x * x * (1 - x) ** i; }
      D += x0 * x0 * q ** N * ((N + 1) / x0 + q / (x0 * x0));
    }
    const T = Math.sqrt(D / (err / 2)), a = sum(wt.map((x, j) => x * m[j])) / W;
    const at = (k) => {
      let lin = 0, sq = 0, score = 0;
      wt.forEach((w, j) => {
        const c = k / (k + w), h = 1 - w / W, r = c * c * w * (m[j] - a) ** 2;
        lin += (2 * c - c * c) * h; sq += r; score += r - 2 * c * h * (t[j] === null ? s2 : t[j]);
      });
      return { score, limit: (C) => vL * (lin - C) - (Math.sqrt(sq) + T * (k / (k + w1)) * Math.sqrt(vL)) ** 2 };
    };
    const grid = [], mean = W / J;
    for (let i = 1; i < 400; i++) grid.push(mean * (i / (400 - i)) ** 2);
    let k = o.k, best = 0;
    if (k === undefined) { k = 0; for (const x of grid) { const s = at(x).score; if (s < best) { best = s; k = x; } } }
    if (!(k >= 0 && k < Infinity)) throw new Error('gainShown: k must be a finite number, 0 or more');
    const share = (x) => (s2 > 0 ? Math.max(0, x) / (J * s2) : 0);
    const l1 = k > 0 ? at(k).limit(0) : 0;
    const atK = { yes: l1 > 0, limit: Math.max(0, l1), share: share(l1), why: l1 > 0 ? '' : k === 0 ? 'the k used is 0: the rates are own experience' : 'silent: too few cohorts, or no gain at this k' };
    const Tn = n[0], equal = data.w.every((w, j) => { const v = w.filter((x) => x > 0); return n[j] === Tn && v.every((x) => Math.abs(x - v[0]) <= 1e-9 * v[0]); });
    const why = o.k !== undefined ? 'only for k chosen by the score' : Tn < 2 || !equal ? 'the proof needs the same number of years, of equal volume, in every cohort'
      : R > 5 * (1 + 1e-9) ? 'the proof needs cohort volumes within five to one' : '';
    let procedure = { available: !why, yes: false, limit: 0, share: 0, why };
    if (!why) {
      const root = Math.sqrt(2 * Tn / (Tn - 1)), C = R <= 1 + 1e-9 ? (4 + root) * Math.sqrt(J) + 2 : (2 * (1 + Math.SQRT2) * Math.sqrt(1.8 * Math.log(19)) + 4 * root) * Math.sqrt(J) + 6;
      const l = Math.max(...grid.map((x) => at(x).limit(C)));
      procedure = { available: true, yes: l > 0, limit: Math.max(0, l), share: share(l), why: l > 0 ? '' : 'silent: below about 1000 cohorts of equal volume, or 10,000 at volumes 1 to 5, this is the usual answer' };
    }
    const pct = (x) => `${(100 * x).toFixed(1)}% of own experience's error`;
    const conditions = 'if the noise variance per unit of volume is the same everywhere and no year effect is left';
    const text = [`One fixed k = ${k.toPrecision(3)}: ${atK.yes ? `a mean gain of at least ${pct(atK.share)} is shown` : `no gain shown (${atK.why})`}, error ${(100 * err).toFixed(0)}%, ${conditions}.`,
      `The whole method, choice of k included: ${!procedure.available ? `no statement (${why})` : procedure.yes ? `a mean gain of at least ${pct(procedure.share)} is shown` : `no gain shown (${procedure.why})`}.`,
      'It does not say which cohorts gain, nor anything about next year if levels drift away from the average.'];
    return { k, error: err, sigma2: s2, sigma2Low: vL, D, atK, procedure, text };
  }

  /**
   * Opt-in (Findings 178, 181, 184): the fit with one constant added to all rates, so that Σ wⱼ* rateⱼ = Σ wⱼ* μ̂ⱼ. It is the exposure balance
   * under the name the Findings use; the default does not do it. A constant added to every observation moves the default's rates by just that
   * constant, so the switch matters for shocks that differ in effect between cohorts, not for a common shift.
   */
  function keepTotal(f, data) { return balanceFit(f, data); }

  /**
   * Opt-in (Finding 204 (a); Lean: Credibility.TotalSpread): the squared error of the portfolio total's LEVEL from the spread of its yearly totals,
   * Ŝ = [Σ aₜ²(Rₜ − R̄)²/(1 − 2aₜ)] / [1 + Σ aₜ²/(1 − 2aₜ)] (equal years: s²/T, from two years on), aₜ year t's share of all volume, Rₜ the portfolio's
   * rate that year. It is for a fit `f` of `data` whose total is own experience's (BS/1, or E.keepTotal(fit, data)). It changes no rate.
   * No number (variance and se null) when the fit's total is something else, or when the years are unequal and one has half of the volume or more.
   * A number, marked outside the proof, when the cohorts' shares of the volume change between years (a cohort missing in a year is such a change).
   * Returns { total, variance, se, years, outside: [sentences on conditions that fail], text: [all sentences to print beside the number] }.
   * Years without any volume are left out. Uncorrelated years and constant levels are assumed and cannot be checked here.
   */
  function totalSpread(f, data) {
    const J = data.w.length, T = data.w[0].length, tol = 1e-9;
    if (!f.rates || f.rates.length !== J) throw new Error('totalSpread: the fit and the data have different numbers of cohorts');
    const { wt, m } = cohortMeans(data), wall = sum(wt), seen = wt.map((x, j) => j).filter((j) => wt[j] > 0);
    const total = sum(seen.map((j) => wt[j] * f.rates[j])) / wall, own = sum(seen.map((j) => wt[j] * m[j])) / wall;
    const vol = [], R = [], ts = [];
    for (let t = 0; t < T; t++) {
      const v = sum(data.w.map((row) => row[t]));
      if (!(v > 0)) continue;
      ts.push(t); vol.push(v); R.push(sum(seen.map((j) => (data.w[j][t] > 0 ? data.w[j][t] * data.X[j][t] : 0))) / v);
    }
    const n = ts.length, a = vol.map((v) => v / wall), outside = [];
    const equal = a.every((x) => Math.abs(x * n - 1) <= tol);
    let missing = 0, change = 0;
    for (const j of seen) {
      if (ts.some((t) => !(data.w[j][t] > 0))) missing++;
      ts.forEach((t, i) => { change = Math.max(change, Math.abs(data.w[j][t] / vol[i] - wt[j] / wall)); });
    }
    let why = '';
    const off = total - own;
    if (!(Math.abs(off) <= tol * sum(seen.map((j) => wt[j] * Math.abs(m[j]))) / wall)) why = `the fit’s total (${total.toPrecision(4)}) is not own experience’s (${own.toPrecision(4)}), and the spread estimates the error of own experience’s total only; pass E.keepTotal(fit, data)`;
    else if (n < 2) why = 'one year of data has no spread';
    else if (!equal && a.some((x) => x >= 0.5 - tol)) why = n === 2 ? 'two years of unequal volume have no such formula (two equal years do)' : `one year has ${(100 * Math.max(...a)).toFixed(0)}% of all volume, and every year must have less than half`;
    let variance = null;
    if (!why) {
      const mean = sum(R.map((r, i) => a[i] * r)), q = R.map((r) => (r - mean) * (r - mean));
      if (equal) variance = sum(q) / (n - 1) / n;
      else variance = sum(q.map((x, i) => a[i] * a[i] * x / (1 - 2 * a[i]))) / (1 + sum(a.map((x) => x * x / (1 - 2 * x))));
    }
    const se = variance === null ? null : Math.sqrt(variance);
    if (why) outside.push(`No error stated: ${why}.`);
    else {
      if (change > tol) outside.push(`Outside the proof: ${missing ? `${missing} cohort(s) are missing in some years, and ` : ''}cohorts’ shares of a year’s volume move by up to ${(100 * change).toFixed(1)} points from their share of all years. The yearly totals then also move with the mix, which makes the number too large on average (levels fixed, volumes set without regard to the results).`);
      if (variance === 0) outside.push('The yearly totals are all equal: the 0 does not mean that the total is certain.');
    }
    const text = why ? outside.slice() : [
      `Error of the total’s level: ±${se.toPrecision(3)} (standard error${total > 0 ? `, ${(100 * se / total).toFixed(1)}% of the total ${total.toPrecision(4)}` : ''}), from the spread of ${n} yearly totals. It is not the error of next year’s outcome.`,
      ...outside,
      `It rests on ${n} years: one estimate from so few is itself very uncertain, and more cohorts do not help.`,
      `${change > tol ? 'With constant shares its square would be right on average; either way it' : 'Its square is right on average; it'} gives no interval with a kept probability (a bad year that has not happened is not in it).`,
      'It assumes uncorrelated years and levels that do not change, neither checked here: too small when years move together (on real data, murder counts, S257, the error built on it was still too small), too large with a trend.',
    ];
    return { total, variance, se, years: n, outside, text };
  }

  /**
   * Opt-in (Findings 170, 186; owner 2026-12-25: an option, not the default): the fit with all adjustments from own experience multiplied by
   * g = min(1, √(B/G)), G = Σ wⱼ* (rateⱼ − μ̂ⱼ)², B = Σ sⱼ, sⱼ = Σₜ wⱼₜ(Xⱼₜ − μ̂ⱼ)²/(Tⱼ − 1) the cohort's own noise estimate, not shrunk (Lean: pullBack).
   * Then, for any fit and any claims law with a variance, the mean of Σ wⱼ* (rateⱼ − μⱼ)² is at most four times own experience's if B is on average at
   * most own experience's mean loss (integral_pullBack_le; true for uncorrelated years with variance inversely proportional to volume). A cap, not a
   * gain; it protects the total, not each cohort (Finding 171). A cohort with one observed year adds nothing to B (on the safe side); one with none
   * keeps its rate. The fit's stated errors are not those of the limited rates, so `levelMSE` is dropped. When it binds the fit's `notes` say so.
   */
  function budgetLimit(f, data) {
    const { wt, m } = cohortMeans(data);
    const s = data.X.map((row, j) => {
      const w = data.w[j], n = w.filter((x) => x > 0).length;
      return n < 2 ? 0 : sum(row.map((x, t) => (w[t] > 0 ? w[t] * (x - m[j]) ** 2 : 0))) / (n - 1);
    });
    const seen = wt.map((_, j) => j).filter((j) => wt[j] > 0);
    const G = sum(seen.map((j) => wt[j] * (f.rates[j] - m[j]) ** 2)), B = sum(seen.map((j) => s[j]));
    const binds = G > B, g = binds ? Math.sqrt(B / G) : 1, budget = { g, G, B, binds };
    if (!binds) return derive(f, { budget });
    const rates = f.rates.map((r, j) => (wt[j] > 0 ? m[j] + g * (r - m[j]) : r));
    const note = `The budget binds: every adjustment from own experience is multiplied by ${g.toFixed(2)}, because their weighted squares were ${(G / B).toPrecision(2)} times the sum of the cohorts' own noise estimates. This caps the total error (Finding 170); it shows no gain and protects no single cohort.`;
    const out = derive(f, {
      rates, budget, notes: (f.notes || []).concat([note]),
      // for a blend, rate = z μ̂ⱼ + (1 − z) μ̂ (+ shift), so the limited rate is the blend with z' = 1 − g(1 − z) and shift g·shift
      z: f.z && f.z.map((z, j) => (wt[j] > 0 ? 1 - g * (1 - z) : z)), shift: f.shift && g * f.shift,
    }, () => (f.steps || []).concat([Object.assign({}, BUDGET_STEP, { values: [g], note: note + ' ' + BUDGET_STEP.note })]));
    delete out.levelMSE;
    delete out.c;
    out.weights = null;
    out.weightsApprox = true;
    return out;
  }
  const BUDGET_STEP = { name: 'budget', formula: 'rateⱼ = μ̂ⱼ + min(1, √(B/G))·(rateⱼ − μ̂ⱼ), B = Σⱼ sⱼ, G = Σⱼ wⱼ*(rateⱼ − μ̂ⱼ)²', badge: 'proved', lean: 'Credibility.SpreadPrice.integral_pullBack_le', note: 'proved: mean total error at most four times own experience’s, if B is right on average or below' };

  /**
   * The balance switch by its plug-in cost (owner, 2026-11-27; Finding 46, studies S76): shift to the
   * cross-fitted level only when that level is the better estimate of the portfolio level on the fitted
   * moments. The cost of a common shift is exactly E(T − μ̄)² − E(r̄ − μ̄)² (BalanceCost.integral_sum_sq_shift);
   * for fixed weights it is m(g_T) − m(g_r̄) on the yearly cells (BalanceCost.balance_cost_cellLin, any volumes; on one
   * shape the fit's own term is mse(c) on K̂), on K̂ and L̂ (τ̂²I, or the fit's L for group levels), the cross-fit's
   * per-year weights c̄⁽ˢ⁾ held fixed (S82). S76 (rerun 2026-12-23 with corrBS/3): regret at most 8.4 points of the floor
   * (always on: 209.4); with volumes varying by year 9.2 (always on: 209.3; S84, balance-rule-vol.out.txt). `errTarget`, `errFit`: the plug-in typical errors √mse of the two estimates of the
   * portfolio level (on K̂ both read low, about ×0.7 in S76's app worlds, their difference much less). The readout: D = L̂cf − Σⱼ uⱼ rateⱼ, the raw fit's gap to the cross-fitted level
   * (which is unbiased when the weights are blind to the levels, Core.Estimates.integral_crossFit_sub_eq_zero),
   * so −D estimates the raw fit's portfolio bias; its SE from K̂, √((c̄ − c)ᵀK̂(c̄ − c)) (first order, fixed
   * weights). Falls back to balanceFit(…, crossFit) when the fit has no linear weights or K̂, or the
   * cross-fitted level is not available (then exposure balance, as balanceFit).
   */
  function balanceAuto(f, data) {
    const cf = crossFitLevel(data), W = weightsOf(f);
    if (!W || !f.K || !(f.tau2 >= 0)) {
      const b = balanceFit(f, data, { target: 'crossFit' });
      return Object.assign(b, { balanceAuto: { on: true, available: false } });
    }
    const { wt, m } = cohortMeans(data), wall = sum(wt), u = wt.map((x) => x / wall), J = u.length, K = f.K;
    // The target: the cross-fitted level (crossFitLevel, any volumes, T ≥ 3), priced on the yearly cells; else
    // the exposure-weighted level uᵀμ̂, priced on K̂ (balance_cost_portLin).
    const tgt = cf ? { a: cf.cbar, level: cf.level, name: 'cross-fitted level', opts: { target: 'crossFit' } }
      : { a: u, level: sum(m.map((x, j) => u[j] * x)), name: 'exposure-weighted level', opts: { target: 'exposure' } };
    const L = f.L || K.map((row, i) => row.map((_, k) => (i === k ? f.tau2 : 0)));
    const Ltu = u.map((_, i) => sum(u.map((x, j) => x * L[j][i]))), uLu = sum(u.map((x, i) => x * Ltu[i]));
    const quad = (d) => { let q = 0; for (let i = 0; i < J; i++) for (let k = 0; k < J; k++) q += d[i] * K[i][k] * d[k]; return q; };
    const mse = (d) => quad(d) - 2 * sum(d.map((x, i) => x * Ltu[i])) + uLu;
    const c = new Array(J).fill(0);
    W.forEach((d, j) => d.forEach((x, i) => { c[i] += u[j] * x; }));
    // With the cross-fitted level: price both estimates of μ̄ on the yearly cells (BalanceCost.balance_cost_cellLin,
    // any volumes): target gₛ = πₛc̄⁽ˢ⁾, the fit's r̄ gₛᵢ = cᵢaᵢₛ (aᵢₛ = wᵢₛ/wᵢ*); m(g) = (G − u)ᵀL̂(G − u) + Σₛ gₛᵀD̂ₛgₛ with the
    // cells' noise D̂ₛᵢₖ = Cᵢₖ/√(wᵢₛwₖₛ), Cᵢₖ = (K̂ − L̂)ᵢₖ wᵢ*wₖ*/Sᵢₖ (so Σₛ aᵢₛaₖₛD̂ₛᵢₖ = (K̂ − L̂)ᵢₖ: on one shape this is mse on K̂).
    let mc, cost, seD;
    if (cf) {
      const T = data.w[0].length, Sx = data.w.map((ri) => data.w.map((rj) => sum(ri.map((x, t) => Math.sqrt(x * rj[t])))));
      const C = K.map((row, i) => row.map((x, k) => (x - L[i][k]) * wt[i] * wt[k] / Sx[i][k]));
      const cellQuad = (G, g) => {   // GᵀL̂G + Σₛ gₛᵀD̂ₛgₛ
        let q = 0;
        for (let i = 0; i < J; i++) for (let k = 0; k < J; k++) q += G[i] * L[i][k] * G[k];
        for (let t = 0; t < T; t++) for (let i = 0; i < J; i++) for (let k = 0; k < J; k++) if (g[t][i] !== 0 && g[t][k] !== 0) q += g[t][i] * g[t][k] * C[i][k] / Math.sqrt(data.w[i][t] * data.w[k][t]);
        return q;
      };
      const tot = (g) => u.map((_, i) => sum(g.map((gs) => gs[i])));
      const gT = cf.cs.map((cs, t) => cs.map((x) => cf.pi[t] * x));
      const gR = Array.from({ length: T }, (_, t) => c.map((x, i) => x * data.w[i][t] / wt[i]));
      const mCell = (g) => cellQuad(tot(g).map((x, i) => x - u[i]), g);
      mc = mCell(gR); cost = mCell(gT) - mc;
      const gd = gT.map((gs, t) => gs.map((x, i) => x - gR[t][i]));
      seD = Math.sqrt(Math.max(cellQuad(tot(gd), gd), 0));
    } else {
      mc = mse(c); cost = mse(u) - mc; seD = Math.sqrt(Math.max(quad(u.map((x, i) => x - c[i])), 0));
    }
    const D = tgt.level - sum(f.rates.map((x, j) => u[j] * x));
    const fitMse = sum(W.map((d, j) => u[j] * linMseL(K, L, j, d)));
    const on = cost < -1e-9 * Math.max(mc, 1e-300), rel = fitMse > 0 ? cost / fitMse : 0;   // a tie (c = a, e.g. a blend balanced on exposures by construction) is left as fitted
    const info = { on, available: true, target: cf ? 'crossFit' : 'exposure', cost, rel, D, seD, portMse: mc };
    const pc = (x) => `${x >= 0 ? '+' : '−'}${(100 * Math.abs(x)).toFixed(2)}%`, rt = (x) => `${(100 * Math.sqrt(Math.max(x, 0))).toFixed(2)}%`;
    info.errTarget = Math.sqrt(Math.max(mc + cost, 0)); info.errFit = Math.sqrt(Math.max(mc, 0));
    const note = `typical error for the portfolio level on K̂: ${tgt.name} ${rt(mc + cost)}, the fit's own ${rt(mc)} of the tariff, so ${on ? `balanced (the ${tgt.name} is the better estimate)` : 'left unbalanced (its own level is the better estimate)'}; `
      + (cf ? '' : 'no cross-fitted level (fewer than 3 years); ')
      + `bias readout: the unbalanced rates sit ${(100 * Math.abs(D)).toFixed(2)}% ${D > 0 ? 'below' : 'above'} the ${tgt.name}, ± ${(200 * seD).toFixed(2)}% (2 SE), `
      + `an estimate of the raw portfolio's ${D > 0 ? 'under' : 'over'}-pricing${on ? ' (removed by the shift)' : ' (kept: removing it would add more error than it saves)'}. In simulation: regret at most 8.4 points of the floor against 209.4 for always balancing (9.2 against 209.3 with volumes varying by year)`;
    const base = on ? balanceFit(f, data, tgt.opts) : f;
    const step = Object.assign({}, BALANCE_AUTO_STEP, { values: [rel, D], note: note + '. ' + BALANCE_AUTO_STEP.note });
    return derive(base, { balanceAuto: info }, () => (on ? base.steps.slice(0, -1) : (f.steps || [])).concat([step]));
  }

  /** opts.balance: true (exposures), 'crossFit' or 'auto' (balanceAuto). */
  const applyBal = (f, data, opts) => (opts && opts.balance === 'auto' ? balanceAuto(f, data) : balanceFit(f, data, balOpts(opts)));
  /** opts.balance: true (exposures) or 'crossFit' → balanceFit's target. */
  const balOpts = (opts) => ({ target: opts && opts.balance === 'crossFit' ? 'crossFit' : 'exposure' });
  /**
   * A model's fit, balanced when opts.balance. Models already balanced on exposures (BS, own, pool) are
   * left alone under either target: their portfolio level is unbiased in every world already.
   */
  const needsBal = (id, opts) => !!(opts && opts.balance) && !MODELS[id].balanced;
  function fitWith(id, data, opts) {
    return onObserved(data, (d) => { const f = MODELS[id].fit(d); return needsBal(id, opts) ? applyBal(f, d, opts) : f; });
  }

  /**
   * The jackknife over years: `refit(d)` gives { rates, g } on the data without one year, `full` the same on all of it.
   * NaN when a deleted year leaves no region with two observed years (T = 2): then there is nothing to refit.
   */
  function jackknifeYears(data, full, refit) {
    const T = data.X[0].length, J = data.X.length, gDel = new Array(J).fill(0), rDel = new Array(J).fill(0);
    const years = data.w.map((r) => r.filter((x) => x > 0).length);
    for (let t = 0; t < T; t++) {
      const left = years.map((n, j) => n - (data.w[j][t] > 0 ? 1 : 0));
      const o = Math.max(...left) >= 2 ? refit({ w: data.w.map((r) => r.filter((_, u) => u !== t)), X: data.X.map((r) => r.filter((_, u) => u !== t)) }) : null;
      for (let j = 0; j < J; j++) { gDel[j] += o ? o.g[j] - full.g[j] : NaN; rDel[j] += o ? (o.rates[j] - full.rates[j]) ** 2 : NaN; }
    }
    const c = (T - 1) / T;
    const msep = full.g.map((g, j) => Math.max(g - c * gDel[j] + c * rDel[j], 0));
    return { rates: full.rates, naive: full.g, msep, g3: rDel.map((x) => c * x), typical: msep.map(Math.sqrt) };
  }

  /**
   * Jackknife MSEP of the variance-credibility fit (Jiang, Lahiri & Wan 2002, Ann. Stat. 30;
   * studies/runs/msep.js), deleting one year at a time (independent years), region means kept:
   *   MSEPⱼ = g₁₂ⱼ(θ̂) − (T−1)/T Σₜ (g₁₂ⱼ(θ̂₋ₜ) − g₁₂ⱼ(θ̂)) + (T−1)/T Σₜ (rateⱼ(θ̂₋ₜ) − rateⱼ(θ̂))².
   * An average-case error over data sets like this one, not an interval for this data set
   * (studies/LOG.md, findings S19 and S26). Data only, no tuning.
   */
  function jackknifeMSEP(data, opts) {
    const p = vcEstimate(data, opts), { m, wt, S } = p, full = vcBlend(p, wt, S, m);
    return jackknifeYears(data, full, (d) => vcBlend(vcEstimateLess(d, opts), wt, S, m));
  }

  /**
   * The same jackknife for the plug-in BLUP on corrBS's K̂ (fitBLUP): the naive part is the BLUP's MSE on K̂,
   * linMse(K̂, τ̂², j, d̂*) (Core.Estimates.blup_mse_optimal), each deleted year re-estimates the parameters
   * (K̂, τ̂²) and keeps the means, exactly as jackknifeMSEP does for the blend.
   */
  function jackknifeMSEPBlup(data) {
    const p = vcEstimate(data), { m, wt, S } = p;
    const on = (q) => {
      const K = vcBlend(q, wt, S, m).K, D = blupRows(K, q.t2);
      return { rates: D.map((d) => sum(d.map((x, i) => x * m[i]))), g: D.map((d, j) => linMse(K, q.t2, j, d)) };
    };
    return jackknifeYears(data, on(p), (d) => on(vcEstimateLess(d)));
  }

  /**
   * The registry the page is drawn from (PLAN.md §6). Every fit takes the data
   * table and nothing else. `ready: false` entries are listed but disabled.
   */
  const MODELS = {
    bs: { name: 'Bühlmann–Straub', short: 'BS', fit: fitBS, ready: true, balanced: true },
    vc: { name: 'Correlated BS, credibility-weighted variances', short: 'corrBS', fit: (data) => fitVC(data), ready: true, msep: jackknifeMSEP },
    blup: { name: 'Best linear predictor on corrBS’s K̂ (plug-in BLUP, recommended)', short: 'BLUP', fit: (data) => fitBLUP(data), ready: true, msep: jackknifeMSEPBlup },
    blupPool: { name: 'BLUP, one pooled noise variance (no under-pricing from own variances)', short: 'BLUP pooled', fit: (data) => fitBLUP(data, { pooled: true }), ready: true },
    blupT: { name: 'BLUP on the full K̂ tapered by ρ̂^|i−j| (ordered regions, many of them)', short: 'BLUP taper', fit: (data) => fitBLUPTaper(data), ready: true },
    blupA: { name: 'BLUP, tapered only when the data show the correlation falling with distance (ordered regions)', short: 'BLUP auto', fit: (data) => fitBLUPAuto(data), ready: true },
    vcGP: { name: 'Correlated BS, variances chosen by gain against price', short: 'corrBS g/p', fit: (data) => fitVCGP(data), ready: true },
    corr: { name: 'Thesis model with correlation (full K̂, damped)', short: 'corr', fit: (data) => fitCorr(data), ready: true },
    corrT: { name: 'Thesis model with correlation, distance taper ρ̂^|i−j| (ordered regions)', short: 'corr taper', fit: (data) => fitCorr(data, { taper: 'distance' }), ready: true },
    corrC: { name: 'One common covariance — not recommended (unequal volumes)', short: 'common', fit: (data) => fitCorr(data, { common: true }), ready: true, notRecommended: 'with a volume ratio above 1/ρ² the common covariance exceeds the largest region’s noise variance and its z can explode; a ratio up to 1/ρ is safe' },
    own: { name: 'Own mean only (z = 1)', short: 'own', fit: fitOwn, ready: true, balanced: true },
    pool: { name: 'One tariff for all (z = 0)', short: 'pool', fit: fitPool, ready: true, balanced: true },
    grp: { name: 'BLUP with group levels, groups or none chosen on held-out years', short: 'BLUP groups', fit: (data) => fitGroups(data), ready: true },
  };

  /**
   * Fits by a fixed name, for studies: a name always means the same estimator. When a default changes, the new one gets
   * the next number and the old entry stays, so an old call keeps its numbers (guard: studies/runs/reference.js in CI).
   * Regions without an observed year: onObserved. The page uses MODELS, whose `vc` and `blup` are corrBS/3 and BLUP/3.
   *   corrBS/1, BLUP/1  Wⱼ from the yearly terms, τ̂² by eq. (39): fitVC's default until 2026-11-29 (S92; for complete histories, the only ones it took then)
   *   corrBS/2, BLUP/2  Wⱼ from the volumes, τ̂² by eq. (39): until 2026-12-13 (S167)
   *   corrBS/3, BLUP/3  Wⱼ from the volumes, τ̂² by one-step MINQUE
   *   corrBS/4, BLUP/4  as /3, with Wⱼ and β² from pullSteady ('within'): the same with equal volumes, in any unit and order (S268); not on the page
   *   corrBS/5, BLUP/5  as /4 when a region has 4 observed years; with fewer, the excess spread that the volumes do not explain is called true (S270); not on the page
   *   thesis/1          the thesis's full K̂ with its damping (fitCorr)
   *   BSy/1             BS/1 with the noise variance left after cohort and year effects (fitBSYear, Finding 143); opt-in, not on the page
   */
  const FIT_OPTS = { 1: { vcW: 'own', tau: 'thesis' }, 2: { vcW: 'kappa', tau: 'thesis' }, 3: { vcW: 'kappa', tau: 'minque' }, 4: { vcW: 'within', tau: 'minque' }, 5: { vcW: 'within-true', tau: 'minque' } };
  const FITS = { 'own/1': fitOwn, 'pool/1': fitPool, 'BS/1': fitBS, 'BSy/1': fitBSYear, 'thesis/1': (d) => fitCorr(d) };
  for (const v in FIT_OPTS) { FITS[`corrBS/${v}`] = (d) => fitVC(d, FIT_OPTS[v]); FITS[`BLUP/${v}`] = (d) => fitBLUP(d, FIT_OPTS[v]); }
  for (const id in FITS) { const f = FITS[id]; FITS[id] = (d) => onObserved(d, f); }

  /**
   * Notation for the recipes. `match` decides whether a recipe needs the entry (it is listed
   * only if some step's formula or rule contains it); `always` entries are always listed.
   */
  const NOTATION = [
    { sym: 'Xⱼₜ, wⱼₜ', text: 'the data: observed ratio (claim cost per vehicle-year ÷ tariff) and volume (vehicle-years) of region j = 1…J in year t = 1…T', always: true },
    { sym: 'wⱼ*, w**', text: 'wⱼ* = Σₜ wⱼₜ, the region’s total volume; w** = Σⱼ wⱼ*, the portfolio’s', always: true },
    { sym: 'μ̄', text: 'μ̄ = Σⱼ wⱼ* μ̂ⱼ / w**, the volume-weighted mean of the region means', match: 'μ̄' },
    { sym: 'Sᵢⱼ', text: 'Sᵢⱼ = Σₜ √(wᵢₜwⱼₜ) (so Sⱼⱼ = wⱼ*)', match: 'Sᵢⱼ' },
    { sym: 'Qᵢⱼ', text: 'Qᵢⱼ = Σₜ √(wᵢₜwⱼₜ)(Xᵢₜ − μ̂ᵢ)(Xⱼₜ − μ̂ⱼ), the weighted cross-products of the deviations', match: 'Q' },
    { sym: 'Σ̂ᵢⱼ, v̂ⱼ', text: 'Σ̂ᵢⱼ: the estimated noise covariance of μ̂ᵢ and μ̂ⱼ (the table built in the steps above); v̂ⱼ = Σ̂ⱼⱼ', match: 'Σ̂' },
    { sym: 'δᵢⱼ', text: 'δᵢⱼ = 1 if i = j, else 0', match: 'δᵢⱼ' },
    { sym: '1, eⱼ, K̂⁻¹', text: '1: the vector of ones; eⱼ: the j-th unit vector; K̂⁻¹v: the solution x of K̂x = v (a linear solve, e.g. Cholesky)', match: 'K̂⁻¹' },
    { sym: 'z*', text: 'z* = Σⱼ zⱼ', match: 'z*' },
    { sym: 'τ̂²⁺', text: 'τ̂²⁺ = max(τ̂², 0)', match: 'τ̂²⁺' },
    { sym: 'wⱼ,next', text: 'next year’s volume of region j', match: 'wⱼ,next' },
  ];

  /** The plug-in level MSE of a blend, used by the premium step (blendMSE). */
  const BLEND_MSE = 'MSEⱼ = zⱼ²Aⱼ + (1 − zⱼ)²Bⱼ + 2zⱼ(1 − zⱼ)Cⱼ with Aⱼ = K̂ⱼⱼ − τ̂², Bⱼ = s² − 2bⱼτ̂² + τ̂², Cⱼ = s² − bⱼτ̂², s² = 1/1ᵀK̂⁻¹1';
  const premiumStep = (mse) => ({
    name: 'premium', formula: F.premium, badge: 'proved', lean: 'Credibility.Core.Estimates.mse_forecast',
    rule: `σ̂ⱼ² = (K̂ⱼⱼ − τ̂²)·wⱼ*, the noise of one vehicle-year; ${mse}`,
    note: 'the premium is the rate (the same z is optimal for next year); the error is an average over data sets like this one, not an interval',
  });
  // The default τ̂² of corrBS / BLUP (S167, Finding 111): what the step says it does, and what it costs.
  const TAU_MINQUE_NOTE = 'one-step MINQUE (Rao), started at eq. (39)\'s τ̂²: unbiased for τ² whenever Σ̂ is, whatever the start, no hand-set prior; in S167 it beat eq. (39) on the premium\'s MSE in 143 of 156 worlds and lost in none (mean −5.4 points of the floor: −9 with a σⱼ spread, −1.8 with equal σⱼ; the gain survives Lomax claims, short and ragged histories). Cohort by cohort, with equal σⱼ the smallest cohorts lose 3–4 points while the large ones gain (Finding 111)';
  const TAU_ZERO = 'if τ̂² ≤ 0, use τ̂² = 0 from here on (eq. (40)): then z = 0 and every region gets the portfolio level μ̂';

  /**
   * The recipe of each model (the page's Recipe section): the fit's steps with formulas and the
   * rules the code applies (truncations, the choice of θ), without numbers, so the model can be
   * applied outside the app. Names, formulas and badges must match MODELS[id].fit's steps (tested).
   */
  const RECIPES = {
    bs: {
      intro: 'Bühlmann–Straub: regions uncorrelated, one common noise variance σ².',
      steps: [
        { name: 'region means', formula: F.means, badge: 'proved', lean: 'Credibility.bs_a' },
        { name: 'σ̂²', formula: F.bsSigma, badge: 'proved', lean: 'Credibility.Model.sigRhoHat_self' },
        { name: 'τ̂²', formula: F.bsTau, badge: 'proved', lean: 'Credibility.Model.tauHatBS_unbiased', rule: 'if τ̂² ≤ 0, set τ̂² = 0: then z = 0 and b = wⱼ*/w**, every region gets μ̄', note: 'unbiased when the regions are uncorrelated with a common σ' },
        { name: 'z', formula: F.bsZ, badge: 'proved', lean: 'Credibility.bs_z' },
        { name: 'b', formula: F.bOfZ, badge: 'proved', lean: 'Credibility.bs_b' },
        { name: 'rates', formula: F.rates, badge: 'proved', lean: 'Credibility.bs_balance', note: 'balanced: Σⱼ wⱼ* μ̂ⱼᵇ = Σⱼ wⱼ* μ̂ⱼ' },
        premiumStep(`K̂ is diagonal with K̂ⱼⱼ = σ̂²/wⱼ* + τ̂²; ${BLEND_MSE}`),
      ],
    },
    vc: {
      intro: 'Correlated Bühlmann–Straub: one correlation ρ between regions within a year, region variances shrunk towards the pooled one by their own credibility. Nothing to tune.',
      steps: [
        { name: 'region means', formula: F.means, badge: 'proved', lean: 'Credibility.Model.a_special' },
        { name: 'σ̂ⱼ²', formula: F.vcSigma, badge: 'proved', lean: 'Credibility.Model.sigRhoHat_self' },
        { name: 'Wⱼ, β²', formula: F.vcW, badge: 'not proved yet', gap: 'G1', lean: 'Credibility.VcKappa.variance_sigHat_kappa', rule: 'if β² ≤ 0, set β² = 0 (then every σ̃ⱼ² below is the pooled σ̂²)', note: 'Wⱼ is the exact Var(σ̂ⱼ²) for cells with variance σⱼ²/w and fourth cumulant κⱼ/w³ (VcKappa.variance_sigHat_kappa), from the volumes, with β² (between-region variance of the σⱼ²) and κ̄ (mean fourth cumulant per unit volume) by a moment regression; it replaced Wⱼ from the region’s own yearly terms, which gave a loss-free or few-year region ζⱼ = 1' },
        { name: 'σ̃ⱼ²', formula: F.vcTilde, badge: 'not proved yet', gap: 'G1', rule: 'ζⱼ = 0 when β² = 0' },
        { name: 'ρ̂', formula: F.vcRho, badge: 'proved', lean: 'Credibility.Unequal.rhoPooled_unbiasedMean', rule: 'clip ρ̂ to [0, 1) (a value ≥ 1 is set just below 1)', note: 'unbiased for a common ρ with the true σⱼ in the denominator; with σ̃ⱼ plugged in it is biased up when the σⱼ differ, since the σ̃ⱼ² average below the σ̂ⱼ²; K̂’s off-diagonal does not see that level' },
        { name: 'τ̂²', formula: F.vcTau, badge: 'not proved yet', gap: 'G1', rule: `Σ̂ᵢⱼ = ρ̂σ̃ᵢσ̃ⱼSᵢⱼ/(wᵢ*wⱼ*) for i ≠ j and σ̃ⱼ²/wⱼ* for i = j; τ₀² = ${F.vcTau39}; ${TAU_ZERO}`, note: TAU_MINQUE_NOTE + '. Eq. (39) alone is the option tau: \'thesis\'' },
        { name: 'K̂', formula: F.vcK, badge: 'proved', lean: 'Credibility.Model.K_posDef', note: 'positive definite for any ρ̂ in [0, 1): no damping needed' },
        { name: 'b', formula: F.gls, badge: 'proved', lean: 'Credibility.glsWeight_optimal' },
        { name: 'z', formula: F.z26, badge: 'proved', lean: 'Credibility.Core.bestZ_eq' },
        { name: 'rates', formula: F.rates, badge: 'proved', lean: 'Credibility.BlendMoments.bestZ_optimal', note: 'optimal for the true K and τ²; with estimates plugged in, not exactly balanced' },
        premiumStep('MSEⱼ by the jackknife over years: MSEⱼ = gⱼ − (T−1)/T Σₜ (gⱼ,₋ₜ − gⱼ) + (T−1)/T Σₜ (rateⱼ,₋ₜ − rateⱼ)², where gⱼ = ' +
          BLEND_MSE.replace('MSEⱼ = ', '') + ', and “−t” means: redo steps 1–6 on the data without year t (its own region means included) to get σ̃ⱼ², ρ̂, τ̂²; then build K̂, b, z with the full-data wⱼ*, Sᵢⱼ and apply them to the full-data μ̂ⱼ; set MSEⱼ to 0 if negative'),
      ],
    },
    blup: {
      intro: 'Best linear unbiased predictor on corrBS’s K̂ and τ̂²: each region’s rate uses every other region individually, not only through μ̂.',
      steps: null,   // corrBS's steps up to K̂, then these (filled below)
      tail: [
        { name: 'b', formula: F.gls, badge: 'proved', lean: 'Credibility.glsWeight_optimal' },
        { name: 'BLUP weights', formula: F.blupD, badge: 'proved', lean: 'Credibility.Core.blupWeight_optimal', note: 'for each region j a weight vector d̂ over all regions, summing to 1' },
        { name: 'rates', formula: F.blupRates, badge: 'proved', lean: 'Credibility.Core.Estimates.blup_mse_optimal' },
        premiumStep('MSEⱼ = d̂ᵀK̂d̂ − 2τ̂²d̂ⱼ + τ̂², with d̂ region j’s BLUP weights'),
      ],
    },
    corr: {
      intro: 'The thesis model with correlation: the estimators (37)–(41) for every pair of regions, then a damped K̂.',
      steps: null,   // filled below (corrSteps)
    },
    corrT: {
      intro: 'The thesis model with correlation, for regions with an order (age bands, neighbours): the estimators (37)–(41) for every pair, then K̂ tapered by ρ̂^|i−j| instead of damped, so far-apart pairs are shrunk more than neighbours. ρ̂ from the data by the damping study’s plug-in criterion (rule S3).',
      steps: null,
    },
    corrC: {
      intro: 'One common covariance for all pairs of regions. Not recommended with unequal volumes (its z can explode).',
      steps: null,
    },
    own: {
      intro: 'Each region on its own data: z = 1.',
      steps: [{ name: 'rates', formula: 'rateⱼ = μ̂ⱼ = Σₜ wⱼₜ Xⱼₜ / wⱼ*', badge: 'proved', lean: 'Credibility.bs_a' }],
    },
    pool: {
      intro: 'One tariff for all: z = 0.',
      steps: [{ name: 'rates', formula: 'rateⱼ = μ̄ for every region, μ̂ⱼ = Σₜ wⱼₜ Xⱼₜ / wⱼ*', badge: 'proved', lean: 'Credibility.bs_a' }],
    },
  };
  RECIPES.blup.steps = RECIPES.vc.steps.filter((s) => !['b', 'z', 'rates', 'premium'].includes(s.name)).concat(RECIPES.blup.tail);
  const BLUP_TAIL = RECIPES.blup.tail;
  delete RECIPES.blup.tail;
  RECIPES.blupPool = {
    intro: 'The plug-in BLUP with one pooled noise variance σ̂² for all regions instead of corrBS’s credibility-weighted σ̃ⱼ². When claims arrive one by one, region-specific variances tend to make the premium too low on average (a quiet record gets more weight, and quiet records tend to be the cheap ones); one pooled variance takes nothing off that way.',
    steps: RECIPES.blup.steps.filter((s) => s.name !== 'Wⱼ, β²').map((s) => (s.name === 'σ̃ⱼ²'
      ? { name: 'σ̃ⱼ²', formula: F.vcPooled, badge: 'not proved yet', gap: 'G1', note: 'one noise variance: no region gets less weight for its own high σ̂ⱼ²' } : s)),
  };
  /** The balance step the switch appends (any model not already balanced). */
  const BALANCE_STEP = { name: 'balance', formula: F.balance, badge: 'proved', lean: 'Credibility.Core.Estimates.integral_portfolio_sub_of_balanced', note: 'balanced: Σⱼ wⱼ* rateⱼ = Σⱼ wⱼ* μ̂ⱼ in every draw, so the portfolio level is unbiased in every world; with frequency–severity claims the unbalanced rates tend to be too low on average. The best balanced correction when cov(rateⱼ − μⱼ, D) is equal for all regions (Core.commonShift_optimal), as for the BLUP or independent regions; otherwise it loses at most the fit’s price against the BLUP (Core.commonShift_le_add_blendPrice, Finding 16): in 2000 random worlds never more than 2.2%' };

  const BALANCE_AUTO_STEP = { name: 'balance (auto)', formula: F.balanceAuto, badge: 'proved', lean: 'Credibility.balance_cost_cellLin', note: 'a common shift trades the fit\'s portfolio level for the target\'s: it changes the exposure-weighted MSE by exactly E(T − μ̄)² − E(r̄ − μ̄)², any distribution (BalanceCost.integral_sum_sq_shift); for fixed weights in closed form on the yearly cells, any volumes (balance_cost_cellLin), applied on the fitted K̂ (plug-in, first order, the bias of the raw fit not counted). With unequal noise variances the cross-fitted level is usually the worse estimate' };

  /** The cross-fitted balance step (the switch's target since 2026-11-27). */
  const BALANCE_CF_STEP = { name: 'balance', formula: F.balanceCf, badge: 'proved', lean: 'Credibility.Core.Estimates.integral_crossFit_sub_eq_zero', note: 'one common shift to the cross-fitted portfolio level: each year priced with weights fitted without it, so its noise cannot steer its own weight. With year shares common to the regions the level\'s bias is only the levels\' channel, any distribution (Core.Estimates.integral_crossFit_sub), 0 when the weights are uncorrelated with the levels (ρ̂, σ̂² from residuals); τ̂² from the means keeps a small part. In simulation: unbiased in ten worlds, at most 1 MSE point dearer than exposure balance without correlation and 2–46 points cheaper under ρ = 0.6. Not balanced on exposures; plug-in MSE first order (year weights averaged)' };

  {
    const shared = RECIPES.vc.steps.filter((x) => ['region means', 'σ̂ⱼ²', 'Wⱼ, β²', 'σ̃ⱼ²', 'ρ̂'].includes(x.name));
    const none = RECIPES.blup.steps.filter((x) => ['τ̂²', 'K̂'].includes(x.name)).concat(BLUP_TAIL.filter((x) => x.name !== 'premium')).map((x) => Object.assign({}, x, { branch: 'none' }));
    const g = (name, formula, lean, note) => Object.assign({ name, formula, badge: 'proved', lean, branch: 'groups' }, note ? { note } : {});
    RECIPES.grp = {
      intro: 'Regions in groups (countries) share a level. The variance is split into the shared part φτ² and the regional part λ = (1 − φ)τ², from pairs of regions within and across groups, and every region is priced by the BLUP with that level table; whether groups pay is decided on held-out years (lowest regret of the rules tried, at most 4 points of the floor, though one portfolio’s score is noisy). Nothing to tune.',
      branches: { groups: 'the held-out score is smaller with groups', none: 'the held-out score is not smaller with groups' },
      steps: shared.concat([
        g('pairs P̂ᵢⱼ', F.grpPairs, 'Credibility.Model.pairHat_unbiasedG', 'the noise estimates of eq. (39), unbiased for any correlation; Σ̂ᵢⱼ = ρ̂σ̃ᵢσ̃ⱼSᵢⱼ/(wᵢ*wⱼ*) for i ≠ j and σ̃ⱼ²/wⱼ* for i = j (corrBS’s noise table) builds V̂ and K̂'),
        g('first pass', F.grpFirst, 'Credibility.Model.phiTauPooled_unbiasedG', 'unbiased for any weights summing to one on each side'),
        g('λ̂, φτ²^', F.grpGLS, 'Credibility.Model.phiTauPool_blue_optimal', 'least variance for the true V; V̂ from the first pass under normal formulas, Dₚ = μ̂ᵢ − μ̂ⱼ, N̂ₚ = Σ̂ᵢᵢ + Σ̂ⱼⱼ − 2Σ̂ᵢⱼ; ĉ the covariance on K̂₀ = Σ̂ + L̂₀'),
        g('K̂ (groups)', F.grpK, 'Credibility.Unequal.KG_posDef'),
        g('b (groups)', F.gls, 'Credibility.glsWeight_optimal'),
        g('BLUP weights (groups)', F.grpBlupD, 'Credibility.Core.blup_optimal'),
        g('rates (groups)', F.blupRates, 'Credibility.Core.blup_optimal'),
      ], none, [
        { name: 'groups or none', formula: F.grpChoice, badge: 'proved', lean: 'Credibility.CrossFit.integral_heldOutScore_sub', note: 'the difference of the held-out scores is unbiased for the difference of the true errors (rules fitted without year s), any distribution' },
        premiumStep('MSEⱼ = d̂ᵀK̂d̂ − 2d̂ᵀℓⱼ + L̂ⱼⱼ (groups) or d̂ᵀK̂d̂ − 2τ̂²d̂ⱼ + τ̂² (none), with d̂ region j’s BLUP weights'),
      ]),
    };
  }

  /** A recipe's steps, with the balance step before the premium when opts.balance. */
  function recipeSteps(id, opts) {
    const br = opts && opts.branch, st = br ? RECIPES[id].steps.filter((x) => !x.branch || x.branch === br) : RECIPES[id].steps;
    if (!needsBal(id, opts)) return st;
    const B = opts.balance === 'auto' ? BALANCE_AUTO_STEP : opts.balance === 'crossFit' ? BALANCE_CF_STEP : BALANCE_STEP;
    const k = st.findIndex((x) => x.name === 'premium');
    return k < 0 ? st.concat([B]) : st.slice(0, k).concat([B], st.slice(k));
  }
  function corrSteps(common, taper) {
    const steps = [
      { name: 'region means', formula: F.means, badge: 'proved', lean: 'Credibility.Model.a_special' },
      { name: 'Σ̂ diagonal', formula: F.sigDiag, badge: 'proved', lean: 'Credibility.Model.sigRhoHat_self' },
      { name: 'Σ̂ off-diagonal', formula: F.sigOff, badge: 'proved', lean: 'Credibility.Unequal.sigRhoHat_unbiasedMean', note: 'unbiased; one value per pair of regions' },
    ];
    if (common) steps.push({ name: 'common covariance', formula: F.common, badge: 'proved', lean: 'Credibility.Unequal.commonCovHat_unbiasedMean_of', rule: 'use ĉ in place of every off-diagonal Σ̂ᵢⱼ below' });
    steps.push(
      { name: 'ĉⱼ', formula: F.cj, badge: 'proved', lean: common ? 'Credibility.Unequal.cHatCommon_unbiasedMean' : 'Credibility.Unequal.cHat_unbiasedMean' },
      { name: 'τ̂²', formula: F.tau, badge: 'proved', lean: common ? 'Credibility.Unequal.tauHatCommon_unbiasedMean' : 'Credibility.Unequal.tauHat_unbiasedMean', rule: TAU_ZERO },
    );
    if (!common) steps.push({ name: 'Σ̂⁺ (nearest PSD)', formula: F.psdProj, badge: 'proved', lean: 'Credibility.ConeProjection.existsUnique_proj_posSemidef',
      rule: 'Σ̂⁺ = Σ̂ when Σ̂ is positive semidefinite; τ̂², ĉⱼ and the damping or taper rule keep Σ̂',
      note: 'the nearest positive semidefinite table in the Frobenius norm (Higham 1988): never further from the true Σ than Σ̂, for every draw; biased, unlike Σ̂' });
    steps.push(
      taper
        ? { name: 'tapered K̂', formula: F.taperP, badge: 'proved', lean: 'Credibility.posDef_distTaper_hadamard', gap: 'G2', varies: true,
          rule: `${F.taperRule}; lowered in steps of 0.05 only if K̂ is not positive definite (possible only when τ̂² = 0)`,
          note: 'K̂ ≻ 0 for every ρ ∈ [0, 1] when τ̂² > 0, since Σ̂⁺ ⪰ 0 (posDef_distTaper_hadamard, ties allowed); with τ̂² = 0 a numerical check; the criterion for ρ̂ is a plug-in (G2), with every pair at distance 1 it is the damping study’s rule S3 for the damping factor' }
        : { name: 'damped K̂', formula: common ? F.damped : F.dampedP, badge: common ? 'not proved yet' : 'proved', lean: common ? null : 'Credibility.posDef_shrinkOffDiag', gap: 'G2', varies: true,
          rule: `${F.dampRule}; at most 0.999; lowered in steps of 0.05 only if K̂ is not positive definite (a Cholesky factorisation fails)`,
          note: common
            ? 'K̂ ≻ 0 for every θ < 1 is proved when Σ̂ is positive semidefinite (posDef_shrinkOffDiag); θ̂ is a plug-in of the best shrinkage of the correlations, signal r̄² against their sampling variance (damping study S3), a heuristic for the rates (G2)'
            : 'K̂ ≻ 0 for every θ < 1, since Σ̂⁺ ⪰ 0 with a positive diagonal (posDef_shrinkOffDiag), so θ̂ is never lowered; θ̂ is a plug-in of the best shrinkage of the correlations, signal r̄² against their sampling variance (damping study S3), a heuristic for the rates (G2)' },
    );
    if (common) {
      steps.push(
        { name: 'z', formula: F.zEq, badge: 'proved', lean: 'Credibility.Core.bestZ_of_equalCov', rule: 'if τ̂² = 0: z = 0 and b by GLS, b = K̂⁻¹1 / 1ᵀK̂⁻¹1' },
        { name: 'b', formula: F.bOfZ, badge: 'proved', lean: 'Credibility.Core.b_eq_of_equalCov' },
      );
    } else {
      steps.push(
        { name: 'b', formula: F.gls, badge: 'proved', lean: 'Credibility.glsWeight_optimal' },
        { name: 'z', formula: F.z26, badge: 'proved', lean: 'Credibility.Core.bestZ_eq' },
      );
    }
    steps.push(
      { name: 'rates', formula: F.rates, badge: 'proved', lean: 'Credibility.BlendMoments.bestZ_optimal', note: 'optimal for the true K and τ²; with estimates plugged in, not exactly balanced' },
      premiumStep(BLEND_MSE),
    );
    return steps;
  }
  RECIPES.corr.steps = corrSteps(false);
  RECIPES.corrC.steps = corrSteps(true);
  RECIPES.corrT.steps = corrSteps(false, true);
  RECIPES.blupT = {
    intro: 'The best linear unbiased predictor on the thesis’s full K̂ (every pair estimated, eqs. (37)–(41)), tapered by ρ̂^|i−j| for regions in an order. Pays with many regions whose correlation fades with distance (J = 20, ordered: 9–28 points of the blend floor better than BLUP on corrBS’s one-ρ̂ K̂); with few regions or one common correlation, BLUP is better.',
    steps: RECIPES.corrT.steps.filter((x) => !['b', 'z', 'rates', 'premium'].includes(x.name)).concat(BLUP_TAIL),
  };

  RECIPES.blupA = {
    intro: 'The plug-in BLUP on a table chosen by the data: tapered by ρ̂^|i−j| when the estimated correlation falls with distance (BLUP taper), else corrBS’s one-ρ̂ K̂ (BLUP). The choice compares the two tables’ plug-in losses, no tuning (in simulation: never more than 4 points worse than BLUP, keeps part of the taper’s gain).',
    branches: { taper: 'the correlation falls with distance', corrBS: 'no clear fall with distance' },
    steps: [RECIPES.blupT.steps[0],
      { name: 'taper signal', formula: F.taperSignal, badge: 'not proved yet', gap: 'G2', note: 'r̄_d: the average estimated correlation (thesis Σ̂) of the pairs at distance d, n_d of them, r̄ over all pairs' }]
      .concat(RECIPES.blupT.steps.slice(1).filter((x) => !['b', 'BLUP weights', 'rates', 'premium'].includes(x.name)).map((x) => Object.assign({}, x, { branch: 'taper' })))
      .concat(RECIPES.blup.steps.slice(1).filter((x) => !['b', 'BLUP weights', 'rates', 'premium'].includes(x.name)).map((x) => Object.assign({}, x, { branch: 'corrBS' })))
      .concat(BLUP_TAIL),
  };
  {
    const upto = RECIPES.vc.steps.findIndex((x) => x.name === 'K̂') + 1;
    const pooledRedo = RECIPES.blupPool.steps.filter((x) => ['σ̃ⱼ²', 'ρ̂', 'τ̂²', 'K̂'].includes(x.name)).map((x) => Object.assign({}, x, { name: `${x.name} (pooled)`, branch: 'pooled' }));
    RECIPES.vcGP = {
      intro: 'Correlated Bühlmann–Straub, with the variance step decided by the data: region variances σ̃ⱼ² when their exact gain on K̂ exceeds their first-order price, else one pooled σ̂² (in simulation it does not beat corrBS, whose region variances are already shrunk: 3.4 points of the floor worse on average, up to 19 with a wide spread of region variances and 5 years). Nothing to tune.',
      branches: { pooled: 'the gain of region variances is below their price' },
      steps: RECIPES.vc.steps.slice(0, upto).concat(
        [{ name: 'variances: gain against price', formula: F.gainPrice, badge: 'not proved yet', gap: 'G1', note: 'the gain is exact for the fitted K̂ (CoreMoments.mse_blend_eq_blup_add); the price is a first-order law (holds for ẑ ≥ 0.6), proved in the balanced world as an upper bound (Cumulants.ownPrice_sub_pooled_le_of_balanced)' }],
        pooledRedo,
        RECIPES.vc.steps.filter((x) => ['b', 'z', 'rates'].includes(x.name)),
        [premiumStep(`K̂ from the chosen branch; ${BLEND_MSE}`)]),
    };
  }


  /**
   * Per step: the thesis equation it implements (eq: '(29)', or null when the step goes beyond the thesis; numbers
   * checked against thesis/original/main.tex) and one plain sentence on what it does (what). Beside, not instead
   * of, badge / lean / formula. Bühlmann–Straub's own steps cite its equations (12)–(13).
   */
  const STEP_INFO = {
    'region means': { eq: '(29)', what: 'Averages each region’s claim cost over the years, weighted by exposure.' },
    'σ̂²': { eq: '(13)', what: 'Estimates the year-to-year noise of one vehicle-year, pooled over all regions.' },
    'σ̂ⱼ²': { eq: '(41)', what: 'Estimates each region’s own year-to-year noise from how its yearly figures scatter around its mean.' },
    'Wⱼ, β²': { eq: null, what: 'Measures how uncertain each region’s noise estimate is, to decide how far to trust it.' },
    'σ̃ⱼ²': { eq: null, what: 'Pulls each region’s noise estimate towards the pooled one, more the less reliable it is.' },
    'ρ̂': { eq: null, what: 'Estimates the one correlation that links the regions’ noise within a year.' },
    'τ̂²': { eq: '(39)', what: 'Estimates how much the regions’ true levels really differ, after removing what noise explains.' },
    'Σ̂ diagonal': { eq: '(41)', what: 'Fills in each region’s own noise on the diagonal of the table of noise covariances.' },
    'Σ̂ off-diagonal': { eq: '(39)', what: 'Estimates how the noise of each pair of regions moves together.' },
    'common covariance': { eq: null, what: 'Replaces every pair’s covariance by their single average.' },
    'ĉⱼ': { eq: '(39)', what: 'Totals the noise covariance that sits in region j’s distance from the portfolio mean, so τ̂² can remove it.' },
    'Σ̂⁺ (nearest PSD)': { eq: null, what: 'Replaces the noise table by the closest valid (positive semidefinite) covariance table.' },
    'K̂': { eq: '(27)', what: 'Builds the covariance table of the region means: noise plus the level variance on the diagonal.' },
    'damped K̂': { eq: null, what: 'Shrinks the estimated correlations towards zero by the amount that suits their sampling error.' },
    'tapered K̂': { eq: null, what: 'Lets the estimated correlation fade with the distance between regions that have an order.' },
    'b': { eq: '(25)', what: 'Finds the portfolio mean as the weighted average of the region means that has least error.' },
    'z': { eq: '(26)', what: 'Sets how much each region’s own mean is trusted against the portfolio mean.' },
    'BLUP weights': { eq: null, what: 'Finds, for each region, the weights on all regions’ means that give the best linear forecast.' },
    'rates': { eq: '(1)', what: 'Blends each region’s own mean with the portfolio mean into the rate to charge.' },
    'premium': { eq: null, what: 'Turns the rate into next year’s premium and its expected error.' },
    'balance': { eq: null, what: 'Shifts every rate by one common amount so the portfolio level is right on average.' },
    'balance (auto)': { eq: null, what: 'Applies the balancing shift only when it lowers the expected error.' },
    'taper signal': { eq: null, what: 'Reads whether the estimated correlation falls with distance between regions.' },
    'variances: gain against price': { eq: null, what: 'Compares what region-specific noise variances gain with what estimating them costs, and keeps the better.' },
    'pairs P̂ᵢⱼ': { eq: null, what: 'Estimates, for every pair of regions, the part of the gap between them that noise does not explain.' },
    'first pass': { eq: null, what: 'Gets first estimates of the shared and regional level variances from the pairs.' },
    'λ̂, φτ²^': { eq: null, what: 'Re-estimates the regional and shared level variances with the weights that suit the pairs best.' },
    'K̂ (groups)': { eq: null, what: 'Builds the covariance table of the region means with a level shared inside each group.' },
    'b (groups)': { eq: '(25)', what: 'Finds the portfolio mean with the group table.' },
    'BLUP weights (groups)': { eq: null, what: 'Finds each region’s best linear weights, with group levels included.' },
    'rates (groups)': { eq: null, what: 'Gives each region its best linear rate, with group levels included.' },
    'groups or none': { eq: null, what: 'Uses the group table only if it scores better on held-out years.' },
  };
  const BS_INFO = {
    'region means': { eq: '(12)' }, 'τ̂²': { eq: '(13)' }, 'z': { eq: '(12)' }, 'b': { eq: '(12)' },
  };
  /** { eq, what } of a step of model `id` (a suffix like “ (pooled)” is ignored); null for an unknown name. */
  function stepMeta(id, name) {
    const base = STEP_INFO[name] || STEP_INFO[name.replace(/ \((pooled|groups)\)$/, '')] || (/^balance/.test(name) ? STEP_INFO.balance : null);
    return base ? Object.assign({}, base, id === 'bs' ? BS_INFO[name] : null) : null;
  }
  for (const id of Object.keys(RECIPES)) for (const s of RECIPES[id].steps) Object.assign(s, stepMeta(id, s.name));
  for (const s of [BALANCE_STEP, BALANCE_AUTO_STEP, BALANCE_CF_STEP]) Object.assign(s, stepMeta('', s.name));

  /** The notation a recipe needs: entries marked always, and those its text mentions. */
  function recipeNotation(id) {
    const text = RECIPES[id].steps.map((s) => [s.formula, s.rule || '', s.note || ''].join(' ')).join(' ');
    return NOTATION.filter((n) => n.always || text.includes(n.match));
  }

  /** The recipe as plain text, for copying. */
  function recipeText(id, opts) {
    const r = RECIPES[id], out = [MODELS[id].name, r.intro, '', 'Notation'];
    for (const n of recipeNotation(id)) out.push(`  ${n.sym}: ${n.text}`);
    out.push('', 'Steps');
    recipeSteps(id, opts).forEach((s, k) => {
      out.push(`${k + 1}. ${s.name}${s.branch && r.branches ? ` (only if ${r.branches[s.branch]})` : ''}: ${s.formula}`);
      if (s.what) out.push(`   what: ${s.what}`);
      out.push(`   thesis: ${s.eq ? 'eq. ' + s.eq : 'not in the thesis'}`);
      if (s.rule) out.push(`   rule: ${s.rule}`);
      if (s.note) out.push(`   note: ${s.note}`);
      out.push(`   ${s.badge === 'proved' ? 'proved: ' + s.lean.replace(/^Credibility\./, '') : 'not proved yet' + (s.gap ? ' (' + s.gap + ')' : '')}`);
    });
    return out.join('\n');
  }

  // ---------------------------------------------------------------- the floor (known parameters)

  /** The best blend if K and τ² were known: eq. (26) on the true K. Reads the truth. */
  function floorBlend(world) {
    const K = trueK(world);
    const { b, z, s2 } = hasGroups(world) ? bestBlendWeightsL(K, world.truth.L) : bestBlendWeights(K, world.truth.tau2);
    return { K, b, z, s2, apply: (data) => blend(cohortMeans(data).m, z, b) };
  }

  /** The floor's true forecast MSE (Core.Estimates.mse_forecast): level MSE + σⱼ²/wⱼ,next. Reads the truth. */
  function floorForecast(world, wNext) {
    const fl = floorBlend(world), { tau2, sigmaj2 } = world.truth;
    const level = fl.z.map((z, j) => (hasGroups(world) ? blendMSEL(fl.K, world.truth.L, fl.b, j, z) : blendMSE(fl.K, tau2, fl.b, fl.s2, j, z)));
    return { level, mse: level.map((g, j) => g + sigmaj2[j] / wNext[j]) };
  }

  // ---------------------------------------------------------------- how wrong is the fitted k? (Findings 128–137)

  /**
   * max cᵀNc / cᵀHc over c ≠ 0 (H ≻ 0): the largest factor by which the true noise N exceeds the working noise H in any
   * combination of the cohort means. null when H is not positive definite.
   */
  function maxRatio(N, H) {
    const C = cholesky(H);
    if (!C) return null;
    const n = N.length;
    const forward = (b) => { const x = b.slice(); for (let i = 0; i < n; i++) { for (let k = 0; k < i; k++) x[i] -= C[i][k] * x[k]; x[i] /= C[i][i]; } return x; };
    const half = N.map((_, j) => forward(N.map((row) => row[j])));       // columns of C⁻¹N
    const M = N.map((_, i) => forward(half.map((col) => col[i])));      // C⁻¹(C⁻¹N)ᵀ
    return eigSym(M.map((row, i) => row.map((x, j) => (x + M[j][i]) / 2)))[n - 1];
  }

  const isDiag = (A) => A.every((row, i) => row.every((x, j) => i === j || Math.abs(x) <= 1e-9 * Math.sqrt(A[i][i] * A[j][j])));
  const INSIDE = 1e-9;   // rounding only

  /**
   * Level variances true over working, for the tariff rule with several of them (Finding 137 (b)): safe for a factor fixed
   * beforehand when all the ratios lie in [σ, 2σ], the working noise is independent and the true noise is at most 2σ times
   * it in every direction. σ = the smallest ratio is the most lenient choice for the noise.
   */
  function levelCheck(parts, N, H) {
    const used = parts.filter((p) => p.truth > 0 || p.working > 0).map((p) => ({ name: p.name, truth: p.truth, working: p.working, ratio: p.working > 0 ? p.truth / p.working : Infinity }));
    const r = used.map((p) => p.ratio), lo = Math.min(...r), hi = Math.max(...r);
    const within = lo > 0 && isFinite(hi) && hi <= 2 * lo * (1 + INSIDE);
    const g = maxRatio(N, H), independent = isDiag(H);
    return { parts: used, spread: lo > 0 ? hi / lo : Infinity, within, noise: g, sigma: lo, independent, noiseOK: within && g != null && g <= 2 * lo * (1 + INSIDE) };
  }

  /**
   * World against fit: k̂ⱼ/kⱼ per cohort, k = noise variance of the cohort mean over τ² (Findings 133–136), and the ranges
   * a factor fixed beforehand is safe in. Reads the truth. `worst` = 1/(λ·max N/N̂), λ = τ̂²/τ², is the smallest ratio over
   * all combinations of cohorts: the tariff rule needs only the level pattern right and worst ≥ 1/2 (Finding 134 (a)).
   * `common`: every ratio the same and the noise pattern right (N̂ = νN), which the other benchmarks assume.
   * With group levels (in the world or in the fit) there is no single k: kind 'groups', see levelCheck.
   * null when the fit has no K̂ (own mean, one tariff) or the world no level spread.
   */
  function kCheck(fit, world) {
    const t = world.truth;
    if (!fit.K || fit.tau2 == null || !(t.tau2 > 0)) return null;
    const tau2 = fit.tau2, J = fit.K.length;
    const Lh = fit.L || fit.K.map((row, i) => row.map((_, j) => (i === j ? tau2 : 0)));
    const H = fit.K.map((row, i) => row.map((x, j) => x - Lh[i][j]));
    const K = trueK(world), N = K.map((row, i) => row.map((x, j) => x - t.L[i][j]));
    const shared = fit.L ? fit.phiTau : 0;
    if ((t.grp && t.phi > 0) || shared > 0) {
      const own = fit.L ? fit.lam : tau2;
      return { kind: 'groups', groups: levelCheck([{ name: 'own (region)', truth: (1 - (t.grp ? t.phi : 0)) * t.tau2, working: own }, { name: 'shared (group)', truth: (t.grp ? t.phi : 0) * t.tau2, working: shared }], N, H) };
    }
    const lambda = tau2 / t.tau2;
    const ratios = H.map((row, j) => (lambda > 0 ? row[j] / N[j][j] / lambda : Infinity));
    const min = Math.min(...ratios), max = Math.max(...ratios);
    const g = maxRatio(N, H), worst = !(lambda > 0) ? Infinity : g > 0 ? 1 / (lambda * g) : null;
    const nu = H[0][0] / N[0][0];
    const common = N.every((row, i) => row.every((x, j) => Math.abs(H[i][j] - nu * x) <= 1e-6 * nu * Math.sqrt(N[i][i] * N[j][j])));
    const independent = isDiag(N) && isDiag(H);
    const status = (ok, needsCommon, needsIndependent) => (needsIndependent && !independent ? 'correlated' : needsCommon && !common ? (ok ? 'pattern-in' : 'pattern-out') : ok ? 'in' : 'out');
    return {
      kind: 'one', ratios, min, max, worst, common, independent,
      tariff: status(worst != null && worst >= 0.5 - INSIDE, false, false),
      volume: status(min >= 0.5 - INSIDE, true, false),
      own: status(max <= 2 + INSIDE, true, false),
      model: status(min >= 0.75 - INSIDE, true, true),
    };
  }

  /** How often, over n draws of the world, the fit's k̂ lands inside each range (shares of the draws with a check). */
  function kShare(world, id, n, seed) {
    const r = rng(seed), c = { n: 0, groups: 0, tariff: 0, atLeast: 0, atLeast34: 0, atMost: 0, within: 0 };
    for (let k = 0; k < n; k++) {
      const q = kCheck(MODELS[id].fit(draw(world, r).data), world);
      if (!q) continue;
      c.n++;
      if (q.kind === 'groups') { c.groups++; if (q.groups.within) c.within++; continue; }
      if (q.worst != null && q.worst >= 0.5 - INSIDE) c.tariff++;
      if (q.min >= 0.5 - INSIDE) c.atLeast++;
      if (q.min >= 0.75 - INSIDE) c.atLeast34++;
      if (q.max <= 2 + INSIDE) c.atMost++;
    }
    return c;
  }

  /**
   * Opt-in (Finding 141): a resampled range for Bühlmann–Straub's k = σ̂²/τ̂² and what it would cost if the truth were at an end.
   * Cohorts are drawn with replacement `B` times; `lo`, `hi` are the percentiles of k̂ at `level` (∞ where τ̂² is cut at 0).
   * **The range is too narrow with few cohorts:** asked for 95 %, it held k in 87 % (normal levels) and 81 % (exponential) of
   * cases with 20 cohorts, missing with k below it (S225). Per cohort, if the true k is an end of the range and the fitted one
   * is used: `avg` = (1 − ẑ/z)², the share of the best rule's gain over the average that is lost, and `own` = (1 − (1 − ẑ)/(1 − z))²,
   * of its gain over own experience (one cohort, mean known; for a portfolio a weighted mean of such terms, Finding 141 (b)).
   * A share above 1 means the fitted rule is then worse than that simple rate; ∞ means that end leaves nothing to gain and the
   * fitted rule moves all the same.
   */
  function kRange(data, opts) {
    const o = opts || {}, B = o.B || 2000, level = o.level || 0.95, u = rng(o.seed === undefined ? 1 : o.seed), J = data.X.length;
    const kOf = (d) => { const f = fitBS(d); return f.tau2 > 0 ? f.sigma2 / f.tau2 : Infinity; };
    const k = kOf(data), ks = [];
    for (let b = 0; b < B; b++) {
      const ix = Array.from({ length: J }, () => Math.floor(u() * J));
      ks.push(kOf({ X: ix.map((j) => data.X[j]), w: ix.map((j) => data.w[j]) }));
    }
    ks.sort((a, b) => (a < b ? -1 : a > b ? 1 : 0));   // not a − b: ∞ − ∞
    const at = (q) => ks[Math.min(B - 1, Math.max(0, Math.round(q * (B - 1))))];
    const lo = at((1 - level) / 2), hi = at((1 + level) / 2);
    const zOf = (w, kk) => (kk === Infinity ? 0 : w / (w + kk));
    const cost = (zh, z) => ({ avg: z > 0 ? (1 - zh / z) ** 2 : zh === 0 ? 0 : Infinity, own: z < 1 ? (1 - (1 - zh) / (1 - z)) ** 2 : zh === 1 ? 0 : Infinity });
    const cohorts = data.w.map((row) => { const w = sum(row), z = zOf(w, k); return { z, ifLo: cost(z, zOf(w, lo)), ifHi: cost(z, zOf(w, hi)) }; });
    return { k, lo, hi, level, B, noSpread: ks.filter((x) => x === Infinity).length / B, cohorts };
  }

  /**
   * Is the fitted factor worth it at all (Findings 128, 129)? J cohorts, T years: the threshold `z` above which the fitted
   * rate beats the portfolio average (balanced, normal, untruncated τ̂²; sufficient for the truncated fit) and h = τ̂² in
   * standard errors (large-portfolio threshold on the true h: 0.84). Information, never a switch. null for J ≤ 3 or
   * unequal histories. `correlated` uses (J − 1)(T − 1) noise degrees of freedom.
   */
  function worthCheck(data, correlated) {
    const J = data.X.length, T = data.w[0].length;
    if (J <= 3 || data.w.some((row) => row.some((x) => !(x > 0)))) return null;
    const n = (correlated ? J - 1 : J) * (T - 1), c = 1 + (J - 1) / n;
    const bs = fitBS(data);
    const se = bsSE(data.w, bs.sigma2, bs.tau2, 0, 0).tau2;
    return { J, T, threshold: 1 / (1 + Math.sqrt((J - 3) / (2 * c))), h: se > 0 ? bs.tau2 / se : 0 };
  }

  /**
   * Why a factor or own-data weight leaves [0, 1] (Finding 130): per cohort, the noise it shares with the rest of the
   * portfolio, cov(εⱼ, R), against its own noise vⱼ, read from the fitted K̂. c = b + z(1 − b) > 1 iff shared > own;
   * c < 0 iff shared > E(R − μⱼ)² = τ² + Var R. null for fits without a blend on a one-τ² K̂.
   */
  function ownWeightWhy(fit) {
    const { K, b, z, tau2, L } = fit;
    if (!K || !b || !z || L) return null;
    const out = [];
    for (let j = 0; j < K.length; j++) {
      if (Math.abs(1 - b[j]) < 1e-9) continue;
      const c = b[j] + z[j] * (1 - b[j]);
      if (!(z[j] > 1 + INSIDE || z[j] < -INSIDE || c > 1 + INSIDE || c < -INSIDE)) continue;
      let shared = 0, varR = 0;
      for (let i = 0; i < K.length; i++) {
        if (i === j) continue;
        shared += b[i] * K[i][j] / (1 - b[j]);
        for (let k = 0; k < K.length; k++) if (k !== j) varR += b[i] * b[k] * K[i][k] / (1 - b[j]) ** 2;
      }
      out.push({ j, z: z[j], c, b: b[j], shared, own: K[j][j] - tau2, limit: tau2 + varR });
    }
    return out;
  }

  // ---------------------------------------------------------------- scoring

  /** Exposure-weighted squared error of the rates: Σⱼ wⱼ*(rateⱼ − μⱼ)² / w**. */
  function weightedSE(data, rates, levels) {
    const wt = data.w.map(sum), wall = sum(wt);
    return sum(rates.map((r, j) => wt[j] * (r - levels[j]) * (r - levels[j]))) / wall;
  }

  /**
   * Many draws of one world: mean and standard error of the weighted squared
   * error for each model id, and for the floor. Returns root-scale numbers too.
   * `flags[k]`: share of draws with flag k; `expected[k]`: share where it was raised and expected
   * (the fit's `notes`, e.g. negative b under correlation), so not a warning.
   * `fmse`, `fse`: the same for the premium against the world's next-year outcome Yⱼ (G6), with
   * next year's volumes wⱼ* / T × `nextFactor` (default 1); `floor.ftheory`: the floor's true
   * forecast MSE, weighted alike; `floor.rtheory`: its exact rate MSE (the level part). Next year is drawn from its own stream, so the rest is
   * unchanged draw for draw.
   * `split` (each fit): its excess over the oracle (the BLUP with true K, `floorBlup`) split as in
   * Core.Target.integral_sq_plugIn: with A = oracle rate − μⱼ and B = fit rate − oracle rate,
   * exposure-weighted, error = oracle error + E B² + 2E[AB] draw for draw. `b2`, `cross` (= 2E[AB])
   * and their standard errors; under normal noise and an even, translation-invariant fit (BLUP on
   * corrBS's K̂) the cross term is 0 when the cohorts are independent or their volumes keep the same proportions
   * every year; otherwise the fit reads more than the rule on cohort means (Finding 126; Core.Target.plugIn_mse_of_normal).
   * `bias` (each fit and the oracle): mean error of the rates, rateⱼ − μⱼ, exposure-weighted
   * (`mean`, `se`) and per region (`region`, `regionSe`). The oracle is unbiased in every world; a
   * plug-in fit that is even and translation invariant is unbiased under symmetric noise
   * (Core.Target.blup_plugIn_unbiased_of_symmetric), not necessarily under skewed noise.
   * `covDiag` (fits with weights, `weightsOf`): the sample covariances over the draws behind that
   * bias, Σᵢ cov(d̂ᵢ⁽ʲ⁾, μ̂ᵢ) (Core.Estimates.integral_randomLin_sub: it equals the bias in
   * expectation), split into the own-weight term cov(d̂ⱼ⁽ʲ⁾, μ̂ⱼ) and the other regions' terms, per
   * region and exposure-weighted (`own`, `other`, `ownW`, `otherW`).
   */
  function simulate(world, ids, n, seed, nextFactor, opts) {
    const bal = !!(opts && opts.balance), bo = balOpts(opts);
    const r = rng(seed), rn = rng((seed ^ 0x5bd1e995) >>> 0), fl = floorBlend(world);
    const Dstar = fl.K.map((_, j) => (hasGroups(world) ? blupWeightL(fl.K, world.truth.L, j) : blupWeight(fl.K, world.truth.tau2, j)));
    const wt = world.w.map(sum), wall = sum(wt);
    const nObs = histLen(world).n, wNext = wt.map((x, j) => (nextFactor == null ? 1 : nextFactor) * x / nObs[j]);
    const ffc = floorForecast(world, wNext), ftheory = sum(ffc.mse.map((m, j) => wt[j] * m)) / wall;
    const rtheory = sum(ffc.level.map((m, j) => wt[j] * m)) / wall;   // the floor's exact rate MSE (exposure-weighted level MSE)
    const acc = {};
    for (const id of ids.concat(['floor', 'floorBlup'])) acc[id] = { s: 0, ss: 0, f: 0, ff: 0, b: 0, bb: 0, c: 0, cc: 0, rs: 0, rss: 0, m: 0, mm: 0, rm: wt.map(() => 0), rmm: wt.map(() => 0), warn: 0, flags: {}, expected: {} };
    const addBias = (a, rates, levels) => {
      const e = rates.map((x, j) => x - levels[j]), q = wsum(e);
      a.m += q; a.mm += q * q; e.forEach((x, j) => { a.rm[j] += x; a.rmm[j] += x * x; });
    };
    const wsum = (v) => sum(v.map((x, j) => wt[j] * x)) / wall;
    const J = wt.length, zeros = () => Array.from({ length: J }, () => new Array(J).fill(0));
    const cd = {}, mSum = new Array(J).fill(0);
    for (const id of ids) cd[id] = { d: zeros(), dm: zeros(), n: 0 };
    const fe = (rates, Y) => sum(rates.map((x, j) => wt[j] * (x - Y[j]) * (x - Y[j]))) / wall;
    for (let k = 0; k < n; k++) {
      const { levels, data } = draw(world, r), Y = drawNext(world, levels, wNext, rn);
      const mm = cohortMeans(data).m, br = Dstar.map((d) => sum(d.map((x, i) => x * mm[i])));
      const A = br.map((x, j) => x - levels[j]);
      mm.forEach((x, i) => { mSum[i] += x; });
      for (const id of ids) {
        const raw = MODELS[id].fit(data), f = needsBal(id, opts) ? applyBal(raw, data, opts) : raw;
        if (f.balanceAuto) { acc[id].on = (acc[id].on || 0) + (f.balanceAuto.on ? 1 : 0); }
        if (f !== raw) { const q = wsum(raw.rates.map((x, j) => x - levels[j])); acc[id].rb = (acc[id].rb || 0) + q; acc[id].rbb = (acc[id].rbb || 0) + q * q; }
        const e = weightedSE(data, f.rates, levels), g = fe(f.rates, Y), er = weightedSE(data, raw.rates, levels);
        acc[id].rs += er; acc[id].rss += er * er;
        acc[id].s += e; acc[id].ss += e * e; acc[id].f += g; acc[id].ff += g * g; if (f.warnings.length) acc[id].warn++;
        const B = f.rates.map((x, j) => x - br[j]), b2 = wsum(B.map((x) => x * x)), c2 = 2 * wsum(B.map((x, j) => A[j] * x));
        acc[id].b += b2; acc[id].bb += b2 * b2; acc[id].c += c2; acc[id].cc += c2 * c2;
        addBias(acc[id], f.rates, levels);
        const W = f.weightsApprox ? null : weightsOf(f);
        if (W) { cd[id].n++; W.forEach((d, j) => d.forEach((x, i) => { cd[id].d[j][i] += x; cd[id].dm[j][i] += x * mm[i]; })); }
        for (const k in f.flags) if (f.flags[k]) {
          acc[id].flags[k] = (acc[id].flags[k] || 0) + 1;
          if (f.expected && f.expected[k]) acc[id].expected[k] = (acc[id].expected[k] || 0) + 1;
        }
      }
      const fr = fl.apply(data).rates, e = weightedSE(data, fr, levels), g = fe(fr, Y);
      acc.floor.s += e; acc.floor.ss += e * e; acc.floor.f += g; acc.floor.ff += g * g;
      const eb = weightedSE(data, br, levels), gb = fe(br, Y);
      addBias(acc.floorBlup, br, levels);
      acc.floorBlup.s += eb; acc.floorBlup.ss += eb * eb; acc.floorBlup.f += gb; acc.floorBlup.ff += gb * gb;
    }
    const out = {};
    for (const id in acc) {
      const mean = acc[id].s / n, v = Math.max(acc[id].ss / n - mean * mean, 0);
      const fm = acc[id].f / n, fv = Math.max(acc[id].ff / n - fm * fm, 0);
      const flags = {}, expected = {};
      for (const k in acc[id].flags) flags[k] = acc[id].flags[k] / n;
      for (const k in acc[id].expected) expected[k] = acc[id].expected[k] / n;
      out[id] = { mse: mean, se: Math.sqrt(v / n), fmse: fm, fse: Math.sqrt(fv / n), warnShare: acc[id].warn / n, flags, expected };
      const se = (x, xx) => Math.sqrt(Math.max(xx / n - (x / n) ** 2, 0) / n);
      if (bal && ids.includes(id) && needsBal(id, opts)) {
        out[id].raw = { mse: acc[id].rs / n, se: se(acc[id].rs, acc[id].rss), bias: { mean: (acc[id].rb || 0) / n, se: se(acc[id].rb || 0, acc[id].rbb || 0) } };
        if (acc[id].on != null) out[id].balancedShare = acc[id].on / n;
      }
      if (id !== 'floor') out[id].bias = { mean: acc[id].m / n, se: se(acc[id].m, acc[id].mm), region: acc[id].rm.map((x) => x / n), regionSe: acc[id].rm.map((x, j) => se(x, acc[id].rmm[j])) };
      if (ids.includes(id)) {
        const bm = acc[id].b / n, cm = acc[id].c / n;
        out[id].split = { b2: bm, b2se: Math.sqrt(Math.max(acc[id].bb / n - bm * bm, 0) / n), cross: cm, crossSe: Math.sqrt(Math.max(acc[id].cc / n - cm * cm, 0) / n) };
      }
    }
    for (const id of ids) if (cd[id].n === n) {
      const cv = cd[id].d.map((row, j) => row.map((x, i) => cd[id].dm[j][i] / n - (x / n) * (mSum[i] / n)));
      const own = cv.map((row, j) => row[j]), other = cv.map((row, j) => sum(row) - row[j]);
      out[id].covDiag = { own, other, ownW: wsum(own), otherW: wsum(other) };
    }
    out.floor.ftheory = ftheory;
    out.floor.rtheory = rtheory;
    return out;
  }

  /** A fit's weights d̂⁽ʲ⁾ on the cohort means (rows j), when its rates are linear in them: the BLUP's own, or a blend's zⱼeⱼ + (1 − zⱼ)b. */
  function weightsOf(f) {
    if (f.weights) return f.weights;
    if (f.z && f.b) return f.z.map((z, j) => blendWeight(z, f.b, j));
    return null;
  }

  /**
   * The pooled cross-region third moment γ̂ of the standardized cells (a year shock shared by the
   * regions: γ = ρ^(3/2)·skew(η) in the app's world, 0 without one). For triples of regions (a, b, c),
   * not all equal, Mₐᵦ꜀ = Σₜ cₜ rₐₜrᵦₜr꜀ₜ with cₜ = √(wₐₜwᵦₜw꜀ₜ) has, for noise independent over years
   * with third moments Kₐᵦ꜀/√(wₐₛwᵦₛw꜀ₛ), E M = Kₐᵦ꜀ Σₜ cₜ Σₛ uₐ(t, s)uᵦ(t, s)u꜀(t, s)/√(wₐₛwᵦₛw꜀ₛ),
   * uₐ(t, s) = δₜₛ − aₐₛ (k-statistic style, as κ̂ⱼ). Pooled as Σ M / Σ σ̂ₐσ̂ᵦσ̂꜀·coef over the triples
   * a < b < c and the pairs (a, a, b), a ≠ b. Data only. Unequal histories: each term uses the years its regions
   * were all observed (thirdCoef), σ̂ₐ² its Tₐ − 1 degrees of freedom; a triple with no common year adds nothing.
   */
  /**
   * eₜ = Σₛ uₐ(t, s)uᵦ(t, s)u꜀(t, s)/√(wₐₛwᵦₛw꜀ₛ), uₐ(t, s) = δₜₛ − pₐₛ, pₐₛ = wₐₛ/wₐ, for every year t.
   * With gₛ = 1/√(wₐₛwᵦₛw꜀ₛ): eₜ = gₜ[(1 − pₐₜ)(1 − pᵦₜ)(1 − p꜀ₜ) + pₐₜpᵦₜp꜀ₜ] − Σₛ pₐₛpᵦₛp꜀ₛgₛ, O(T) not O(T²).
   * Unequal histories (w = 0 for an unobserved cell): the noise of different years is independent, so a third moment
   * exists only in the years all three regions were observed (C = Tₐ ∩ Tᵦ ∩ T꜀, as pairCounts uses Tᵢⱼ): the sums over
   * s run over C, and eₜ = 0 outside C (cₜ = 0 there too).
   */
  function thirdCoef(w, wt, a, b, c) {
    const T = w[a].length, e = new Array(T).fill(0), inC = (s) => w[a][s] > 0 && w[b][s] > 0 && w[c][s] > 0;
    let S = 0;
    for (let s = 0; s < T; s++) {
      if (!inC(s)) continue;
      const pa = w[a][s] / wt[a], pb = w[b][s] / wt[b], pc = w[c][s] / wt[c], g = 1 / Math.sqrt(w[a][s] * w[b][s] * w[c][s]);
      S += pa * pb * pc * g;
      e[s] = g * ((1 - pa) * (1 - pb) * (1 - pc) + pa * pb * pc);
    }
    for (let t = 0; t < T; t++) if (inC(t)) e[t] -= S;
    return e;
  }

  function crossSkew(data) {
    const J = data.X.length, T = data.X[0].length, { wt, m } = cohortMeans(data), w = data.w, nj = histLen(data).n;
    const r = data.X.map((row, j) => row.map((x) => x - m[j]));
    const sd = r.map((row, j) => Math.sqrt(sum(row.map((x, t) => w[j][t] * x * x)) / (nj[j] - 1)));
    let num = 0, den = 0;
    const add = (a, b, c) => {
      const e = thirdCoef(w, wt, a, b, c), sabc = sd[a] * sd[b] * sd[c];
      for (let t = 0; t < T; t++) {
        const ct = Math.sqrt(w[a][t] * w[b][t] * w[c][t]);
        num += ct * r[a][t] * r[b][t] * r[c][t]; den += sabc * ct * e[t];
      }
    };
    for (let a = 0; a < J; a++) for (let b = 0; b < J; b++) if (a !== b) {
      add(a, a, b);
      for (let c = b + 1; c < J; c++) if (a < b) add(a, b, c);
    }
    return den !== 0 ? num / den : 0;
  }

  /**
   * Unbiased third moments Kₐᵦ꜀ of the standardized cells across regions, one per triple not all equal:
   * K̂ₐᵦ꜀ = Mₐᵦ꜀ / Σₜ cₜ Σₛ uₐ(t, s)uᵦ(t, s)u꜀(t, s)/√(wₐₛwᵦₛw꜀ₛ) (the k-statistic of crossSkew, without the
   * σ̂ that make the pooled γ̂ read low: E σ̂ₐσ̂ᵦσ̂꜀ > σₐσᵦσ꜀ when a shared shock inflates them together).
   * Noisy one by one; skewBias sums many of them. Returns K(a, b, c), symmetric; NaN for a triple with no common
   * observed year (unequal histories: nothing identifies it), which skewBias replaces by the pooled γ̂σ̂ₐσ̂ᵦσ̂꜀.
   */
  function crossThird(data) {
    const J = data.X.length, T = data.X[0].length, { wt, m } = cohortMeans(data), w = data.w;
    const r = data.X.map((row, j) => row.map((x) => x - m[j]));
    const tab = new Map(), key = (a, b, c) => [a, b, c].sort((x, y) => x - y).join(',');
    const est = (a, b, c) => {
      const e = thirdCoef(w, wt, a, b, c);
      let M = 0, coef = 0;
      for (let t = 0; t < T; t++) {
        const ct = Math.sqrt(w[a][t] * w[b][t] * w[c][t]);
        M += ct * r[a][t] * r[b][t] * r[c][t]; coef += ct * e[t];
      }
      return coef > 1e-12 ? M / coef : NaN;
    };
    return (a, b, c) => { const k = key(a, b, c); if (!tab.has(k)) tab.set(k, est(a, b, c)); return tab.get(k); };
  }

  /**
   * The plug-in bias of a fit from the skew of the noise (Finding 35 (a) + (c)), predicted from one
   * data set. Exactly, E(rateⱼ − μⱼ) = Σₗ cov(d̂ⱼₗ, μ̂ₗ) (Core.Estimates.integral_randomLin_sub). To first
   * order in the fit's variance statistics q (level-free quadratic forms of the residuals),
   * cov(d̂ⱼₗ, μ̂ₗ) ≈ Σ_q ∂d̂ⱼₗ/∂q · cov(q, μ̂ₗ), and cov(q, μ̂ₗ) = Σ Aᵢⱼ bₖ κ₃ᵢⱼₖ
   * (Cumulants.covariance_quad_lin_of_cumulants; Am = 0 for residuals) from the third moments.
   * Third moments: ĝσ̂ₖ³ per standardized cell within a region (pooled ĝ, noiseDiagnostics) and
   * γ̂σ̂ₐσ̂ᵦσ̂꜀ across regions (crossSkew, a shared year shock).
   * For corrBS and its BLUPs (ids vc, blup, blupPool) the statistics are the σ̂ₖ² (with their Wₖ) and
   * ρ̂'s numerator Σᵢ<ⱼ Qᵢⱼ, each perturbed alone (vcEstimate's perturb hook): both channels.
   * For other fits: the own-variance channel only, the derivative by refitting with region k's
   * residuals scaled by √(1 ± h) (which also moves its cross-products).
   * Leaves out the dependence through the means (τ̂²). Returns { region, portfolio, own, cross }
   * (exposure-weighted portfolio; own/cross: the portfolio parts through the σ̂ₖ² and through ρ̂), rate units.
   */
  function skewBias(id, data, opts) {
    const o = opts || {}, h = o.h || 0.05;
    const D = o.diag || noiseDiagnostics(data), J = data.X.length, T = data.X[0].length, wt = data.w.map(sum), w = data.w, nj = histLen(data).n;
    const VC = { vc: (d, p) => fitVC(d, p), blup: (d, p) => fitBLUP(d, p), blupPool: (d, p) => fitBLUP(d, Object.assign({ pooled: true }, p)) }[id];
    const fit = o.fit || ((d, p) => (VC ? VC(d, p) : MODELS[id].fit(d)));
    if (!weightsOf(fit(data))) return null;
    const gamma = o.gamma != null ? o.gamma : J > 2 ? crossSkew(data) : 0;
    const sd = D.regions.map((r) => Math.sqrt(r.s2));
    // Cross-region third moments: o.third === 'pooled' uses γ̂σ̂ₐσ̂ᵦσ̂꜀ (reads low); default: the unbiased K̂ₐᵦ꜀ per triple.
    const KX = o.third === 'pooled' ? null : crossThird(data);
    const K3 = (a, b, c) => {
      if (a === b && b === c) return D.skew * sd[a] ** 3;
      const k = KX ? KX(a, b, c) : NaN;   // NaN: no common year (unequal histories), or the pooled option
      return Number.isFinite(k) ? k : gamma * sd[a] * sd[b] * sd[c];
    };
    const u = (a, t, s) => (t === s ? 1 : 0) - w[a][s] / wt[a];
    // cov(Σₜ cₜ rₐₜrᵦₜ, μ̂ₗ) = Σₜ cₜ Σₛ uₐ(t, s)uᵦ(t, s) aₗₛ Kₐᵦₗ/√(wₐₛwᵦₛwₗₛ); s over the years all of a, b, l were observed
    const covQ = (a, b, c, l) => {
      let x = 0;
      for (let t = 0; t < T; t++) for (let s = 0; s < T; s++) if (w[a][s] > 0 && w[b][s] > 0 && w[l][s] > 0) x += c(t) * u(a, t, s) * u(b, t, s) * (w[l][s] / wt[l]) / Math.sqrt(w[a][s] * w[b][s] * w[l][s]);
      return x * K3(a, b, l);
    };
    const region = new Array(J).fill(0), part = { own: new Array(J).fill(0), cross: new Array(J).fill(0) };
    const ownCov = (k, l) => (VC || l === k ? covQ(k, k, (t) => w[k][t] / (nj[k] - 1), l) : 0);
    for (let k = 0; k < J; k++) {
      let Wp, Wm;
      if (VC) {
        Wp = weightsOf(fit(data, { perturb: { own: [k, 1 + h] } })); Wm = weightsOf(fit(data, { perturb: { own: [k, 1 - h] } }));
      } else {
        const r = D.regions[k], sc = (sg) => ({ w: data.w, X: data.X.map((row, i) => (i === k ? row.map((x) => r.mu + Math.sqrt(1 + sg * h) * (x - r.mu)) : row)) });
        Wp = weightsOf(fit(sc(1))); Wm = weightsOf(fit(sc(-1)));
      }
      const ds = 2 * h * D.regions[k].s2;
      for (let l = 0; l < J; l++) {
        const c = ownCov(k, l);
        if (c) for (let j = 0; j < J; j++) part.own[j] += (Wp[j][l] - Wm[j][l]) / ds * c;
      }
    }
    if (VC && gamma) {
      const base = vcEstimate(data, id === 'blupPool' ? { pooled: true } : {}), dq = 2e-3 * base.qa;
      if (base.rhoRaw > 0 && base.rhoRaw < 1) {
        const Wp = weightsOf(fit(data, { perturb: { q: 1e-3 } })), Wm = weightsOf(fit(data, { perturb: { q: -1e-3 } }));
        for (let l = 0; l < J; l++) {
          let c = 0;
          for (let a = 0; a < J; a++) for (let b = a + 1; b < J; b++) c += covQ(a, b, (t) => Math.sqrt(w[a][t] * w[b][t]), l);
          for (let j = 0; j < J; j++) part.cross[j] += (Wp[j][l] - Wm[j][l]) / dq * c;
        }
      }
    }
    // τ̂² channel (corrBS and its BLUPs): τ̂² = Σⱼ wⱼ*((μ̂ⱼ − μ̄)² − ĉⱼ)/n₀ is quadratic in the means, so
    // cov(τ̂², μ̂ₗ) = Σⱼ (wⱼ*/n₀) Σᵢₖ gⱼᵢgⱼₖ κ(μ̂ᵢ, μ̂ₖ, μ̂ₗ) (covariance_quad_lin_of_cumulants; g annihilates
    // the common mean), with the third cumulants of the means: δᵢₖₗκ_L (skewed levels) plus the noise part
    // Σₛ aᵢₛaₖₛaₗₛ Kᵢₖₗ/√(wᵢₛwₖₛwₗₛ). κ̂_L by its moment equation (levelThird). The ĉⱼ move with the
    // variance statistics, already counted above.
    part.tau = new Array(J).fill(0);
    let kL = 0;
    if (VC) {
      const base = vcEstimate(data, id === 'blupPool' ? { pooled: true } : {});
      if (base.tauRaw > 0) {
        const L3 = levelThird(data, K3);
        kL = L3.kappa;
        const dt = 1e-3 * base.tauRaw, Wp = weightsOf(fit(data, { perturb: { tau: dt } })), Wm = weightsOf(fit(data, { perturb: { tau: -dt } }));
        const wall = sum(wt), n0 = wall - sum(wt.map((x) => x * x)) / wall;
        for (let l = 0; l < J; l++) {
          let c = 0;
          for (let j = 0; j < J; j++) for (let i = 0; i < J; i++) for (let k = 0; k < J; k++) c += wt[j] / n0 * L3.g[j][i] * L3.g[j][k] * L3.kmean(i, k, l);
          for (let j = 0; j < J; j++) part.tau[j] += (Wp[j][l] - Wm[j][l]) / (2 * dt) * c;
        }
      }
    }
    for (let j = 0; j < J; j++) region[j] = part.own[j] + part.cross[j] + part.tau[j];
    const pw = (v) => sum(v.map((x, j) => wt[j] * x)) / sum(wt);
    return { region, portfolio: pw(region), own: pw(part.own), cross: pw(part.cross), tau: pw(part.tau), gamma, kappaLevel: kL };
  }

  /**
   * The third cumulant κ_L of the levels (iid over regions), by a moment equation on the means:
   * dⱼ = μ̂ⱼ − μ̄ = Σᵢ gⱼᵢμ̂ᵢ (gⱼᵢ = δⱼᵢ − vᵢ, vᵢ = wᵢ* / w**, Σᵢ gⱼᵢ = 0), Z = Σⱼ vⱼdⱼ³,
   * E Z = κ_L Σⱼ vⱼ Σᵢ gⱼᵢ³ + Σⱼ vⱼ Σᵢₖₗ gⱼᵢgⱼₖgⱼₗ κ(ēᵢ, ēₖ, ēₗ), with the noise part of the means
   * κ(ēᵢ, ēₖ, ēₗ) = Σₛ aᵢₛaₖₛaₗₛ Kᵢₖₗ/√(wᵢₛwₖₛwₗₛ) from the cell third moments K (given). Unbiased if K is.
   * Returns { kappa, g, kmean(i, k, l) } with kmean the third cumulants of the means (levels + noise).
   */
  function levelThird(data, K) {
    const J = data.X.length, T = data.X[0].length, { wt, m } = cohortMeans(data), w = data.w, wall = sum(wt);
    const v = wt.map((x) => x / wall), g = v.map((_, j) => v.map((vi, i) => (i === j ? 1 : 0) - vi));
    const memo = new Map();
    const knoise = (i, k, l) => {
      const key = [i, k, l].sort((x, y) => x - y).join(',');
      if (!memo.has(key)) {
        let x = 0;
        for (let s2 = 0; s2 < T; s2++) if (w[i][s2] > 0 && w[k][s2] > 0 && w[l][s2] > 0) x += (w[i][s2] / wt[i]) * (w[k][s2] / wt[k]) * (w[l][s2] / wt[l]) / Math.sqrt(w[i][s2] * w[k][s2] * w[l][s2]);
        memo.set(key, x * K(i, k, l));
      }
      return memo.get(key);
    };
    const mbar = sum(m.map((x, j) => v[j] * x));
    let Z = 0, cL = 0, nz = 0;
    for (let j = 0; j < J; j++) {
      Z += v[j] * (m[j] - mbar) ** 3;
      for (let i = 0; i < J; i++) {
        cL += v[j] * g[j][i] ** 3;
        for (let k = 0; k < J; k++) for (let l = 0; l < J; l++) nz += v[j] * g[j][i] * g[j][k] * g[j][l] * knoise(i, k, l);
      }
    }
    const kappa = (Z - nz) / cL;
    return { kappa, g, kmean: (i, k, l) => (i === k && k === l ? kappa : 0) + knoise(i, k, l) };
  }

  // ---------------------------------------------------------------- noise shape (moments only)

  /**
   * Third-moment and variance–mean checks of the noise, per region, from the data alone (PLAN
   * "Noise shape" step 1; no distribution is fitted). Within region j, rₜ = Xⱼₜ − μ̂ⱼ with
   * μ̂ⱼ = Σ aₜXⱼₜ, aₜ = wⱼₜ/wⱼ*. Assumed: noise independent over years with variance σⱼ²/wⱼₜ and
   * third cumulant κⱼ/wⱼₜ^q (q = 3/2: a standardized cell √w(X − μ)/σ has a fixed skewness, as in
   * the app's world; q = 2: the ratio is a mean over wⱼₜ independent units, as in real portfolios).
   * Sums run over the region's Tⱼ observed years (wⱼₜ > 0; Unequal.lean's obs j; T for equal histories).
   * Then, exactly (k-statistic style):
   *   E Σₜ wₜ rₜ² = (Tⱼ − 1)σⱼ²,   E Σₜ cₜ rₜ³ = κⱼ Σₜ cₜ Σₛ (δₜₛ − aₛ)³ wₛ^(−q),   cₜ = wₜ^q,
   * so σ̂ⱼ² and κ̂ⱼ are unbiased (κ̂ⱼ proved: Cumulants.kappaHat_unbiased); the skewness gⱼ = κⱼ/σⱼ³ (of one unit of volume) is estimated by
   * the ratio κ̂ⱼ/σ̂ⱼ³ (not unbiased), and pooled as Σκ̂ⱼ / Σσ̂ⱼ³ with SE from the spread over regions.
   * Common year shocks (ρ > 0) stay in rₜ and count as noise.
   *
   * Variance against mean: log σ̂ⱼ² = a + p log μ̂ⱼ over regions (Taylor's power law; p = 1 Poisson,
   * 2 gamma). Under skew μ̂ⱼ and σ̂ⱼ² from the same years move together (the Finding 35 channel), so
   * p from them is biased upwards even when σⱼ does not follow μⱼ; `power` is therefore cross-fitted:
   * σ̂² from the even years against μ̂ from the odd ones and vice versa (independent given the
   * levels). `powerSame` is the naive slope, for comparison. Needs T ≥ 4 and μ̂ > 0.
   */
  /**
   * The skew channel of Finding 35 (c) for one region with volumes w over the years:
   * Cumulants.covariance_resVar_mean with aₛ = wₛ/w*, cₜ = wₜ/(n − 1) (σ̂², eq. (41)) and third
   * moments kₛ = κ wₛ^(−q): cov(σ̂², μ̂) = Σₛ aₛkₛ Σₜ cₜ(δₜₛ − aₛ)². link: % rise of σ̂² per +1% of μ̂ from
   * the noise alone, cov·μ / (σ²·Var(μ̂ | level)), Var(μ̂ | level) = σ² Σₛ aₛ²/wₛ.
   */
  function skewLink(w0, kappa, q, s2, mu) {
    const w = w0.filter((v) => v > 0), n = w.length, ws = sum(w), a = w.map((v) => v / ws);
    let cov = 0;
    for (let s = 0; s < n; s++) {
      let e = 0;
      for (let t = 0; t < n; t++) e += w[t] / (n - 1) * ((t === s ? 1 : 0) - a[s]) ** 2;
      cov += a[s] * kappa * Math.pow(w[s], -q) * e;
    }
    const vMu = s2 * sum(a.map((v, k) => v * v / w[k]));
    return { cov, link: cov * mu / (s2 * vMu) };
  }

  function noiseDiagnostics(data, opts) {
    const q = (opts && opts.q) || 1.5;
    const J = data.X.length, T = data.X[0].length;
    // Region j on the years ts, restricted to its observed cells (wⱼₜ > 0): n = #observed, n − 1 degrees of freedom.
    const part = (j, ts0) => {
      const ts = ts0.filter((t) => data.w[j][t] > 0);
      if (!ts.length) return { mu: NaN, s2: NaN, kappa: NaN, n: 0 };
      const w = ts.map((t) => data.w[j][t]), x = ts.map((t) => data.X[j][t]), ws = sum(w);
      const a = w.map((v) => v / ws), mu = sum(x.map((v, k) => a[k] * v)), r = x.map((v) => v - mu);
      const n = ts.length, s2 = sum(r.map((v, k) => w[k] * v * v)) / (n - 1);
      let m3 = 0, c3 = 0;
      for (let t = 0; t < n; t++) {
        const c = Math.pow(w[t], q);
        m3 += c * r[t] ** 3;
        let e = 0;
        for (let u = 0; u < n; u++) e += ((t === u ? 1 : 0) - a[u]) ** 3 * Math.pow(w[u], -q);
        c3 += c * e;
      }
      // The skew channel of Finding 35 (c), Cumulants.covariance_resVar_mean with cₜ = wₜ/(n − 1) and the
      // fitted third moments kₛ = κ̂ wₛ^(−q): cov(σ̂², μ̂) = Σₛ aₛkₛ Σₜ cₜ(δₜₛ − aₛ)².
      // κ̂ needs n ≥ 3 (n = 2 with equal volumes: c3 = 0); σ̂² needs n ≥ 2.
      return { mu, s2: n > 1 ? s2 : NaN, kappa: n > 2 ? m3 / c3 : NaN, n };
    };
    const all = Array.from({ length: T }, (_, t) => t);
    const regions = Array.from({ length: J }, (_, j) => {
      const p = part(j, all);
      return { mu: p.mu, s2: p.s2, kappa: p.kappa, skew: p.kappa / Math.pow(p.s2, 1.5), n: p.n };
    });
    // Pooled skewness g (one value for all regions): mean κ̂ⱼ over (mean σ̂ⱼ²)^(3/2), over the regions with
    // Tⱼ ≥ 3 observed years (U, |U| = K; each κ̂ⱼ, σ̂ⱼ² unbiased on its own years). A ratio of
    // averages, so its bias from the κ̂–σ̂ dependence and from the 3/2 power is O(1/K); with equal σⱼ
    // it targets g, with unequal σⱼ the skewness of a region with the average variance (below g).
    const U = regions.filter((r) => r.n > 2), K = U.length;
    const kBar = sum(U.map((r) => r.kappa)) / K, sBar = sum(U.map((r) => r.s2)) / K;
    const skew = K ? kBar / Math.pow(sBar, 1.5) : NaN;
    // SE: jackknife over regions (leave one region out).
    const jk = U.map((r) => (kBar * K - r.kappa) / (K - 1) / Math.pow((sBar * K - r.s2) / (K - 1), 1.5));
    const jkBar = sum(jk) / K, skewSE = K > 1 ? Math.sqrt((K - 1) / K * sum(jk.map((v) => (v - jkBar) ** 2))) : NaN;
    const evenT = all.filter((t) => t % 2 === 0), oddT = all.filter((t) => t % 2 === 1);
    const slope = (xs, ys) => {
      const n = xs.length, mx = sum(xs) / n, my = sum(ys) / n;
      const sxx = sum(xs.map((v) => (v - mx) ** 2)), b = sum(xs.map((v, k) => (v - mx) * (ys[k] - my))) / sxx;
      const res = ys.map((v, k) => v - my - b * (xs[k] - mx));
      return { b, se: n > 2 ? Math.sqrt(sum(res.map((v) => v * v)) / (n - 2) / sxx) : NaN };
    };
    const ok = (v) => Number.isFinite(v) && v > 0;
    let power = null, powerSame = null;
    // Regions with σ̂ⱼ² (Tⱼ ≥ 2); all J for equal histories.
    const V = regions.filter((r) => r.n > 1);
    if (V.every((r) => ok(r.mu) && ok(r.s2)) && V.length > 2) powerSame = slope(V.map((r) => Math.log(r.mu)), V.map((r) => Math.log(r.s2)));
    // Cross-fit over the regions with at least two observed years in each half (all J for equal histories, T ≥ 4).
    const P = Array.from({ length: J }, (_, j) => j).filter((j) => [0, 1].every((h) => data.w[j].filter((x, t) => x > 0 && t % 2 === h).length > 1));
    if (T >= 4 && P.length > 2) {
      // Two directions (σ̂² even / μ̂ odd, and the reverse), each centred on its own means: points of
      // different directions share years (same region, or a common year shock), so a joint centring
      // would correlate them. Pooled slope Σ Sxy / Σ Sxx; SE from the J region-level contributions.
      const even = evenT, odd = oddT;
      const JP = P.length, pe = P.map((j) => part(j, even)), po = P.map((j) => part(j, odd));
      const dirs = [[po, pe], [pe, po]].map(([X, Y]) => ({ x: X.map((r) => Math.log(r.mu)), y: Y.map((r) => Math.log(r.s2)) }));
      if (dirs.every((d) => d.x.concat(d.y).every(Number.isFinite))) {
        const c = dirs.map((d) => { const mx = sum(d.x) / JP, my = sum(d.y) / JP; return { dx: d.x.map((v) => v - mx), dy: d.y.map((v) => v - my) }; });
        const sxx = sum(c.map((d) => sum(d.dx.map((v) => v * v))));
        const b = sum(c.map((d) => sum(d.dx.map((v, j) => v * d.dy[j])))) / sxx;
        // Influence of region j: Σ_dir dx(dy − b dx); its spread over regions gives the SE.
        const inf = Array.from({ length: JP }, (_, j) => sum(c.map((d) => d.dx[j] * (d.dy[j] - b * d.dx[j]))));
        power = { b, se: Math.sqrt(JP / (JP - 2) * sum(inf.map((v) => v * v))) / sxx };
      }
    }
    // The skew channel per region with the pooled ĝ (κ̂ⱼ alone is too noisy, and κ̂ⱼ/σ̂ⱼ⁴ reads low because
    // σ̂ⱼ² rises with κ̂ⱼ under skew): third moment of a cell ĝσ̂ⱼ³ wₛ^(−3/2), as the standardized cell √w(X − μ)/σ.
    regions.forEach((r, j) => { if (!(r.n > 1)) { r.covMu = NaN; r.link = NaN; return; } const sl = skewLink(data.w[j], skew * Math.pow(r.s2, 1.5), 1.5, r.s2, r.mu); r.covMu = sl.cov; r.link = sl.link; });
    // Predicted skew bias of the same-years power: log σ̂ⱼ² and log μ̂ⱼ covary by ≈ cov(σ̂ⱼ², μ̂ⱼ)/(σ̂ⱼ²μ̂ⱼ)
    // within a region (first order), against the spread of log μ̂ⱼ over the regions; the centring
    // over regions keeps (1 − 1/J) of it. Data only; 0 under symmetric noise.
    let powerSkewBias = null;
    if (powerSame) {
      const lx = V.map((r) => Math.log(r.mu)), nV = V.length, mx = sum(lx) / nV, sxx = sum(lx.map((v) => (v - mx) ** 2));
      powerSkewBias = (1 - 1 / nV) * sum(V.map((r) => r.covMu / (r.s2 * r.mu))) / sxx;
    }
    // Pooled skew link: the mean over regions; proportional to ĝ, so its SE is ĝ's scaled.
    const link = sum(U.map((r) => r.link)) / K, linkSE = Math.abs(link * skewSE / skew);
    // The skewness a variance function V(μ) = μᵖ would imply (cumulant layer, PLAN Pending; VarianceFunction.lean):
    // κ₃ = (φ/w)²VV' = pφ²μ^(2p−1)/w², so a standardized cell √w(X − μ)/σⱼ has skewness p·σⱼ/(μⱼ√w) = p × its CV.
    // With the cross-fitted p̂, σ̂ⱼ, μ̂ⱼ and the region's mean volume w̄ⱼ per observed year (wⱼ*/Tⱼ), pooled as ĝ is (mean κ over
    // (mean σ̂ⱼ²)^(3/2)). A check before relying on the layer: far from ĝ means the noise is not such a family.
    let tweedieSkew = null;
    if (power) {
      const kT = U.map((r) => power.b * r.s2 * r.s2 / (r.mu * Math.sqrt(sum(data.w[regions.indexOf(r)]) / r.n)));
      tweedieSkew = sum(kT) / K / Math.pow(sBar, 1.5);
    }
    return { q, regions, skew, skewSE, power, powerSame, powerSkewBias, link, linkSE, tweedieSkew };
  }

  /** One draw's data as CSV: one row per region and year, the columns the fit sees. */
  function toCSV(data) {
    const lines = ['region,year,volume,ratio'];
    data.X.forEach((row, j) => row.forEach((x, t) => lines.push(`${j + 1},${t + 1},${+data.w[j][t].toPrecision(10)},${+x.toPrecision(10)}`)));
    return lines.join('\n') + '\n';
  }

  // ---------------------------------------------------------------- what a theorem covers (the app's teaching badges)

  /**
   * Steps whose values are computed from estimated parameters (z, b, rates, the BLUP weights, the premium's error).
   * Their formulas are theorems for the true parameters; no theorem says the plug-in is optimal, so the page shows
   * "formula proved (true parameters)" next to "plug-in: not covered" instead of a bare "proved".
   */
  const PLUGIN_STEPS = new Set(['z', 'b', 'rates', 'b (groups)', 'rates (groups)', 'BLUP weights', 'BLUP weights (groups)', 'premium']);
  const isPlugIn = (step) => step.badge === 'proved' && PLUGIN_STEPS.has(step.name);

  /**
   * Does this world meet the hypothesis a step's note names? The app knows the truth (the fit never does).
   * Keys: 'G0' (regions uncorrelated, one σ, independent levels: the classical τ̂²), 'commonCov' (every off-diagonal
   * noise covariance of the region means equal), 'commonRho' (one noise correlation for every pair).
   * Returns { ok, text } with the reason, or null for an unknown key.
   */
  function hypothesisCheck(world, key) {
    const { J, truth, params } = world;
    const off = (f) => { for (let i = 0; i < J; i++) for (let j = 0; j < J; j++) if (i !== j && !f(i, j)) return false; return true; };
    const rhoText = params.ordered ? `ρ^|i−j| decays with distance (ρ = ${params.rho})` : `ρ = ${params.rho} between regions`;
    if (key === 'commonRho') {
      const ok = off((i, j) => Math.abs(truth.rho[i][j] - truth.rho[0][J > 1 ? 1 : 0]) < 1e-12);
      return { ok, text: ok ? `✓ this world: one noise correlation for every pair (ρ = ${truth.rho[0][1]})` : `✗ this world: ${rhoText}, not one ρ for every pair` };
    }
    if (key === 'commonCov') {
      const K = trueK(world), N = K.map((row, i) => row.map((x, j) => x - truth.L[i][j]));
      const c0 = N[0][1], scale = Math.max(...N.flat().map(Math.abs)) || 1;
      const ok = off((i, j) => Math.abs(N[i][j] - c0) < 1e-9 * scale);
      return { ok, text: ok ? `✓ this world: every off-diagonal noise covariance is the same, c = ${c0.toPrecision(3)}` : `✗ this world: the off-diagonal noise covariances differ (${params.ordered ? 'ρ decays with distance' : params.noiseSpread > 0 ? 'unequal σⱼ' : 'unequal volumes'}), so a common ĉ is a compromise` };
    }
    if (key === 'G0') {
      const uncorr = off((i, j) => truth.rho[i][j] === 0), commonSigma = truth.sigmaj2.every((x) => Math.abs(x - truth.sigmaj2[0]) < 1e-12), indLevels = !truth.grp;
      const ok = uncorr && commonSigma && indLevels;
      const bad = [];
      if (!uncorr) bad.push(rhoText);
      if (!commonSigma) bad.push('unequal σⱼ');
      if (!indLevels) bad.push('group levels (φ > 0)');
      return { ok, text: ok ? '✓ this world: regions uncorrelated, one σ, independent levels, so τ̂² is unbiased' : `✗ this world: ${bad.join('; ')}, so τ̂² is biased (it estimates ${uncorr ? 'something else' : 'τ² − c̄'})` };
    }
    return null;
  }

  /**
   * The thesis example by hand (paper §3.2, FINDINGS 16's setting made strong): three cohorts, τ² = 1, noise
   * variances 0.25, 1, 4, every noise correlation 0.8, so K = τ²I + N. Everything is exact from K:
   * b, z, cⱼ = bⱼ + zⱼ(1 − bⱼ), the blend's and the BLUP's error for each cohort, and the Bühlmann–Straub rule
   * built on the diagonal of K scored with the true K.
   */
  function thesisExample() {
    const v = [0.25, 1, 4], rho = 0.8, tau2 = 1;
    const K = v.map((a, i) => v.map((c, j) => (i === j ? a + tau2 : rho * Math.sqrt(a * c))));
    const { b, z, s2 } = bestBlendWeights(K, tau2);
    const Kd = K.map((row, i) => row.map((x, j) => (i === j ? x : 0))), bd = bestBlendWeights(Kd, tau2);
    const rows = v.map((_, j) => {
      const blendW = blendWeight(z[j], b, j), blupW = blupWeight(K, tau2, j);
      const blend = linMse(K, tau2, j, blendW), blup = linMse(K, tau2, j, blupW);
      return { b: b[j], z: z[j], c: b[j] + z[j] * (1 - b[j]), blendW, blupW, blend, blup, excess: blend / blup - 1, indep: linMse(K, tau2, j, blendWeight(bd.z[j], bd.b, j)) };
    });
    return { v, rho, tau2, K, s2, rows };
  }

  return {
    isPlugIn, hypothesisCheck, thesisExample, taperSignal, fitBLUPAuto, fitVCGP, loyoLoss, fitBLUPLoyo, gainPrice, blupBlendSpread, bsPriceLaw, crossTermBS, bsSE, noiseShape, noiseCumulants,
    DEFAULTS, MODELS, FITS, F, NOTATION, RECIPES, stepMeta, recipeNotation, recipeText,
    rng, solve, solveMany, cholesky, makeWorld, noiseFactor, trueK, draw,
    cohortMeans, blend, bestBlendWeights, blendMSE,
    eigSym, blendWeight, blupWeight, blupRows, blupThreeMeans, totalNoise, levelShare, linMse, noiseDeltas, dampedBound, correlationPrice, worldPrice, correlationIndicator,
    projectPSD, projectPSDNoise, eigenSym, bsTauBias, fhTau, minqueTau,
    maxRatio, levelCheck, kCheck, kShare, worthCheck, ownWeightWhy, fitBS, fitBSYear, twoWayResidual, kRange, fitOwn, fitPool, fitCorr, fitVC, fitBLUP, fitBLUPTaper, balanceFit, keepTotal, totalSpread, budgetLimit, gainShown, balanceAuto, crossFitLevel, BALANCE_CF_STEP, BALANCE_AUTO_STEP, fitWith, recipeSteps, BALANCE_STEP, vcEstimate, vcWCoef, vcKappaCoef, withinCoef, thirdSquared, jackknifeMSEP, jackknifeMSEPBlup, sigmaHat, sigmaHatVar, covTheta, sigmaHatMoments, corrVar, corrTheta, thesisTau, shrinkOffDiag, isPSD, THETAS, distTaper, taperRho, orderedNoise,
    floorBlend, weightedSE, simulate, weightsOf,
    fitGroupLevels, fitGroups, groupEffects, bestBlendWeightsL, blendMSEL, blupWeightL, linMseL,
    histLen, pairCounts, observedPart, onObserved, nextVolumes, drawNext, premium, floorForecast, toCSV, noiseDiagnostics, skewLink, skewBias, crossSkew, crossThird, levelThird, lomaxMoments, lomaxTruncated, claimNoise, claimRate, SHRINK_W0,
  };
});
