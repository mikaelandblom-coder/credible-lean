/*
 * Development view: cumulative incurred at every development month up to "today", by cover and layer.
 * Data (first slice, 2026-12-06) and the Benktander family on one slice, from its triangle alone (second slice, 2026-12-06):
 * BF, chain ladder and Benktander (Z = p) ultimates, and an optional fitted Z-hat by pooled MINQUE
 * (FINDINGS.md 76, 78–80; reference simulation studies/runs/pooled-minque.js, study S132).
 *
 * One file, run by the page and by the tests under Node (app/development.test.js). No dependencies.
 * Kept apart as in engine.js (PLAN.md §1, principle 1):
 *   world — makeWorld(params), draw(world, rng): the truth and one data set;
 *   view  — aggregate(data, gran, perVolume): the triangle of one slice (total, a cover, a cover × layer);
 *   fit   — estimate(tri, w, opts): pattern, BF / Benktander / chain ladder ultimates and Z-hat for each accident month
 *           still developing; truth(world, gran, k, s); collect / summarize: many draws against the true ultimate.
 *
 * Accident month s = 0..S−1, today = month S−1. Accident month s has been seen at development months
 * a = 0..S−1−s, so the newest month has one data point, the one before it two (now and a month ago), and so on:
 * the cell (s, a) was reported in calendar month t = s + a. Each (cover c, layer ℓ) has its own pattern: the share
 * of the ultimate incurred after a+1 months is F(a) = 1 − exp(−(a+1)/θ), with θ larger for liability and for
 * the excess layer. The cumulative incurred is the sum of noisy increments (it may fall: a reserve release).
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) module.exports = factory();
  else root.Development = factory();
})(typeof self !== 'undefined' ? self : this, function () {
  'use strict';

  const COVERS = ['Property', 'Liability', 'Motor'];
  const LAYERS = ['Primary', 'Middle', 'Excess'];
  /** Ultimate loss rate per unit of volume, per cover (rows) and layer (columns), and the pattern's time scale θ (months). */
  const RATE = [[0.50, 0.20, 0.10], [0.30, 0.25, 0.25], [0.60, 0.15, 0.05]];
  const THETA = [[1.5, 2.5, 4], [6, 10, 18], [2.5, 4, 8]];

  /** Reported claims per unit of volume (ultimate), per cover and layer; the mean claim is SEV = RATE / FREQ. */
  const FREQ = [[0.25, 0.04, 0.005], [0.12, 0.03, 0.004], [0.30, 0.03, 0.003]];
  const SEV = RATE.map((row, c) => row.map((r, l) => r / FREQ[c][l]));
  /** The count pattern's time scale is COUNT_SPEED · θ: claims are reported before they are settled (count pattern faster). */
  const COUNT_SPEED = 0.4;
  const THETA_N = THETA.map((row) => row.map((t) => COUNT_SPEED * t));

  /** noiseRho: correlation of the increment noise between the layers of one cover at the same development month (claims hit
   *  several layers at once; Finding 83's follow-up). 0 draws exactly the default stream. */
  const DEFAULTS = { S: 18, volume: 100, levelSd: 0.15, noise: 0.3, noiseRho: 0, seed: 1 };

  function makeWorld(over) {
    const params = Object.assign({}, DEFAULTS, over || {});
    // Volume of accident month s: slow growth, mild seasonality.
    const w = Array.from({ length: params.S }, (_, s) => params.volume * (1 + 0.01 * s) * (1 + 0.1 * Math.sin((2 * Math.PI * s) / 12)));
    return { params, S: params.S, w };
  }

  /** Expected cumulative incurred of accident month s after a+1 months, cover c, layer l (before the level shock). */
  const expected = (world, s, a, c, l) => world.w[s] * RATE[c][l] * (1 - Math.exp(-(a + 1) / THETA[c][l]));

  /** Expected cumulative reported claims of accident month s after a+1 months, cover c, layer l (before the level shock). */
  const expectedN = (world, s, a, c, l) => world.w[s] * FREQ[c][l] * (1 - Math.exp(-(a + 1) / THETA_N[c][l]));

  /** A private stream for the counts (mulberry32) with an exact Poisson sampler (Knuth, in pieces of mean ≤ 20). */
  function countStream(seed) {
    let a = seed >>> 0;
    const u = () => {
      a = (a + 0x6d2b79f5) >>> 0;
      let t = a;
      t = Math.imul(t ^ (t >>> 15), t | 1);
      t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
      return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
    };
    u.poisson = (m) => {
      let n = 0;
      while (m > 0) {
        const piece = Math.min(m, 20), L = Math.exp(-piece);
        let k = 0, prod = u();
        while (prod > L) { k++; prod *= u(); }
        n += k; m -= piece;
      }
      return n;
    };
    return u;
  }

  /**
   * One data set: for every accident month, cover and layer, the cumulative incurred at each development month seen so far.
   * The level shock (lognormal, one per accident month and cover, shared by its layers) moves the whole pattern;
   * the noise of an increment has variance noise² · rate · volume · (increment of F); with params.noiseRho = ρ > 0 the
   * layers of a cover share a part of it at each development month (normal z = √ρ·z₀ + √(1 − ρ)·zₗ, correlation ρ).
   * `level[s][c]` keeps the shocks (the truth of app/slices.js, never shown to a fit).
   */
  function draw(world, rng, opts) {
    if (opts && opts.coupled) return drawCoupled(world, rng, opts);
    const withN = !(opts && opts.counts === false), { S, params } = world, cells = [], level = [];
    const rho = params.noiseRho || 0;
    for (let s = 0; s < S; s++) {
      level.push([]);
      for (let c = 0; c < COVERS.length; c++) {
        const lvl = Math.exp(params.levelSd * rng.normal() - params.levelSd * params.levelSd / 2);
        level[s].push(lvl);
        const z0 = rho > 0 ? Array.from({ length: S - s }, () => rng.normal()) : null;
        for (let l = 0; l < LAYERS.length; l++) {
          let x = 0, prev = 0;
          for (let a = 0; a <= S - 1 - s; a++) {
            const F = 1 - Math.exp(-(a + 1) / THETA[c][l]), dF = F - prev;
            const z = rho > 0 ? Math.sqrt(rho) * z0[a] + Math.sqrt(1 - rho) * rng.normal() : rng.normal();
            x += world.w[s] * RATE[c][l] * lvl * dF + params.noise * Math.sqrt(RATE[c][l] * world.w[s] * dF) * z;
            prev = F;
            cells.push({ s, a, t: s + a, c, l, w: world.w[s], x, mu: expected(world, s, a, c, l), lvl });
          }
        }
      }
    }
    if (withN) {
      const ns = countStream(Math.floor(rng() * 4294967296));
      let n = 0, prevG = 0;
      for (const q of cells) {
        if (q.a === 0) { n = 0; prevG = 0; }
        const G = 1 - Math.exp(-(q.a + 1) / THETA_N[q.c][q.l]);
        n += ns.poisson(q.w * FREQ[q.c][q.l] * q.lvl * (G - prevG));
        prevG = G; q.n = n; q.nmu = expectedN(world, q.s, q.a, q.c, q.l);
      }
    }
    return { S, w: world.w, cells, level };
  }

  /**
   * Coupled mode of draw (opts.coupled): the incurred is generated from the claim counts. Per accident month, cover and layer the claim
   * counts get the frequency level shock (lognormal, sd levelSd, shared by the layers of a cover) and the Poisson increments of the
   * count pattern, as in the default mode. Every reported claim i has a size Y_i (gamma, mean SEV·ψ, coefficient of variation opts.sigma,
   * default 1; a sum of m sizes is gamma with shape m/σ²) and is revealed along the incurred pattern: the increment of development month a
   * is (dF_a / G_a) · Σ{Y_i : claim i reported by month a}, where F, G are the incurred and the count pattern (so E[increment] = w·RATE·dF, as in
   * the default mode). ψ is the severity level shock (lognormal, mean one, sd opts.sevSd, default levelSd; one per accident month and cover).
   * The incurred noise scales with the counts (variance ∝ counts, no `noise` parameter). Truth and expected values are those of the default
   * mode (all shocks have mean one).
   */
  function drawCoupled(world, rng, opts) {
    const { S, params } = world, sigma = opts.sigma === undefined ? 1 : opts.sigma, sevSd = opts.sevSd === undefined ? params.levelSd : opts.sevSd;
    const shape = 1 / (sigma * sigma), cells = [], level = [];
    const shock = (sd) => Math.exp(sd * rng.normal() - sd * sd / 2);
    const ns = countStream(Math.floor(rng() * 4294967296));
    for (let s = 0; s < S; s++) {
      level.push([]);
      for (let c = 0; c < COVERS.length; c++) {
        const lvl = shock(params.levelSd), psi = shock(sevSd);
        level[s].push(lvl * psi);
        for (let l = 0; l < LAYERS.length; l++) {
          let x = 0, n = 0, ysum = 0, prev = 0, prevG = 0;
          for (let a = 0; a <= S - 1 - s; a++) {
            const F = 1 - Math.exp(-(a + 1) / THETA[c][l]), G = 1 - Math.exp(-(a + 1) / THETA_N[c][l]), dF = F - prev;
            const dN = ns.poisson(world.w[s] * FREQ[c][l] * lvl * (G - prevG));
            if (dN > 0) ysum += rng.gamma(dN * shape) / shape * SEV[c][l] * psi;
            x += ysum * dF / G;
            n += dN; prev = F; prevG = G;
            cells.push({ s, a, t: s + a, c, l, w: world.w[s], x, mu: expected(world, s, a, c, l), lvl, n, nmu: expectedN(world, s, a, c, l) });
          }
        }
      }
    }
    return { S, w: world.w, cells, level };
  }

  /** Cells per accident month: S − s (one for today's month, two for the month before, …). */
  const seen = (S, s) => S - s;

  /**
   * The triangles of one granularity. gran: 'total' (one slice), 'cover' (one per cover), 'coverLayer' (one per cover × layer).
   * Each slice: { name, tri } with tri[s][a] = cumulative incurred (or per unit of volume), null where not yet seen.
   */
  function aggregate(data, gran, perVolume) {
    const key = (c, l) => (gran === 'total' ? 0 : gran === 'cover' ? c : c * LAYERS.length + l);
    const names = gran === 'total' ? ['All covers and layers']
      : gran === 'cover' ? COVERS.slice()
        : COVERS.flatMap((c) => LAYERS.map((l) => `${c} · ${l}`));
    const slices = names.map((name) => ({ name, tri: Array.from({ length: data.S }, (_, s) => new Array(seen(data.S, s)).fill(0)) }));
    const withN = data.cells.length > 0 && data.cells[0].n !== undefined;
    if (withN) for (const sl of slices) sl.ntri = Array.from({ length: data.S }, (_, s) => new Array(seen(data.S, s)).fill(0));
    for (const cell of data.cells) { const sl = slices[key(cell.c, cell.l)]; sl.tri[cell.s][cell.a] += cell.x; if (withN) sl.ntri[cell.s][cell.a] += cell.n; }
    if (perVolume) for (const sl of slices) sl.tri.forEach((row, s) => { for (let a = 0; a < row.length; a++) row[a] /= data.w[s]; });
    // Pad to a square with null so a table can index every (s, a).
    for (const sl of slices) {
      sl.tri = sl.tri.map((row) => row.concat(new Array(data.S - row.length).fill(null)));
      if (sl.ntri) sl.ntri = sl.ntri.map((row) => row.concat(new Array(data.S - row.length).fill(null)));
    }
    return slices;
  }

  /** Long CSV of what the fit would see: accident month, development month, calendar month, cover, layer, volume, cumulative incurred, reported claims. */
  function toCSV(data) {
    const withN = data.cells.length > 0 && data.cells[0].n !== undefined;
    const rows = ['accident_month,dev_month,calendar_month,cover,layer,volume,cumulative_incurred' + (withN ? ',cumulative_reported_claims' : '')];
    for (const q of data.cells) rows.push([q.s + 1, q.a + 1, q.t + 1, COVERS[q.c], LAYERS[q.l], q.w.toFixed(3), q.x.toFixed(4)].concat(withN ? [q.n] : []).join(','));
    return rows.join('\n') + '\n';
  }

  // ------------------------------------------------------------------------------------------------ the Benktander family
  // The "ultimate" is the cumulative incurred at the last development month S (the pattern need not have reached 100% there),
  // so the truth of accident month s is the expected cumulative incurred at development month S: DV.expected(world, s, S−1, …).

  /** Cover/layer pairs of slice k under granularity gran (the order of aggregate). */
  function members(gran, k) {
    const all = [];
    for (let c = 0; c < COVERS.length; c++) for (let l = 0; l < LAYERS.length; l++) all.push([c, l]);
    return gran === 'total' ? all : gran === 'cover' ? all.filter(([c]) => c === k) : all.filter(([c, l]) => c * LAYERS.length + l === k);
  }
  /** The true ultimate of accident month s in slice k: the expected cumulative incurred at the final development month. */
  const truth = (world, gran, k, s) => members(gran, k).reduce((a, [c, l]) => a + expected(world, s, world.S - 1, c, l), 0);

  /**
   * Chain-ladder pattern from the triangle: f_a = Σ X[s][a+1] / Σ X[s][a] over the months that have both, and
   * P[a] = Π_{k ≥ a} 1/f_k, the share of the final-month cumulative reached at development month a (P[S−1] = 1).
   * A column sum ≤ 0 (possible in a noisy slice) gives f = 1 and is counted in `flat`.
   */
  function fitPattern(tri) {
    const S = tri.length, f = new Array(S - 1).fill(1); let flat = 0;
    for (let a = 0; a < S - 1; a++) {
      let num = 0, den = 0;
      for (let s = 0; s + a + 1 < S; s++) { num += tri[s][a + 1]; den += tri[s][a]; }
      if (den > 0 && num > 0) f[a] = num / den; else flat++;
    }
    const P = new Array(S).fill(1);
    for (let a = S - 2; a >= 0; a--) P[a] = P[a + 1] / f[a];
    return { f, P, flat };
  }

  /** AR(1) persistence of the factor's shape Γ₀(t, s) = φ^|t−s|: Finding 78 takes Γ₀ as known; S132 uses 0.5. The one number the fit is told. */
  const PHI = 0.5;

  /**
   * Pooled MINQUE (prior W = I) on the observed cells of a triangle: Finding 79, S132 (b). Cells are the increments
   * x_{jt} = X[j][t] − X[j][t−1], mean μ_j·p_t (level per accident month, pattern p_t from fitPattern), covariance
   *   γ λ_iλ_j φ^|t−s| + δ_ij δ_ts (c + s²/w_j) + τ² δ_ij,   λ_j = w_j / mean(w),
   * four parameters θ = (γ, c, s², τ²). The forms Q_k = R V_k R (R = I − D(DᵀD)⁻¹Dᵀ, block-diagonal by accident month) are
   * never built: residuals r_j = R_j x_j give q_k = r'V_k r in O(n), and H_kl = tr(R V_k R V_l) is summed block by block.
   * Returns { theta, ok } (ok false when H is singular or a month's pattern vanishes).
   */
  function minque(tri, w, P, phi) {
    const S = tri.length, N = S - 1;
    const p = P.map((x, t) => (t ? x - P[t - 1] : x)), mw = w.reduce((a, b) => a + b, 0) / S, lam = w.map((x) => x / mw);
    const Gm = Array.from({ length: S }, (_, t) => Array.from({ length: S }, (_, u) => phi ** Math.abs(t - u)));
    const Q = [], U = [], n = [], r = [];
    for (let j = 0; j < S; j++) {
      const nj = S - j, pj = p.slice(0, nj), nn = pj.reduce((a, b) => a + b * b, 0);
      if (!(nn > 0) || !Number.isFinite(nn)) return { theta: null, ok: false };
      const q = pj.map((x) => x / Math.sqrt(nn)), x = Array.from({ length: nj }, (_, t) => tri[j][t] - (t ? tri[j][t - 1] : 0));
      const qx = q.reduce((a, b, t) => a + b * x[t], 0), q1 = q.reduce((a, b) => a + b, 0);
      Q.push(q); n.push(nj);
      r.push(x.map((v, t) => v - q[t] * qx));
      U.push(q.map((_, t) => 1 - q[t] * q1));
    }
    const sq = (v) => v.reduce((a, b) => a + b * b, 0), sm = (v) => v.reduce((a, b) => a + b, 0);
    const g = new Array(S).fill(0);
    let a1 = 0, a2 = 0, a3 = 0;
    for (let j = 0; j < S; j++) { a1 += sq(r[j]); a2 += sq(r[j]) / w[j]; a3 += sm(r[j]) ** 2; r[j].forEach((v, t) => { g[t] += lam[j] * v; }); }
    let a0 = 0; for (let t = 0; t < S; t++) for (let u = 0; u < S; u++) a0 += Gm[t][u] * g[t] * g[u];
    const qv = [a0, a1, a2, a3];
    // H, block by block.
    const H = Array.from({ length: 4 }, () => new Array(4).fill(0));
    const aj = U.map((u) => sq(u)), diagG = [], uGu = [];
    for (let j = 0; j < S; j++) {
      let qGq = 0, uG = 0;
      for (let t = 0; t < n[j]; t++) for (let u = 0; u < n[j]; u++) { qGq += Q[j][t] * Gm[t][u] * Q[j][u]; uG += U[j][t] * Gm[t][u] * U[j][u]; }
      diagG.push(n[j] - qGq); uGu.push(uG);
      const l2 = lam[j] ** 2;
      H[1][1] += n[j] - 1; H[1][2] += (n[j] - 1) / w[j]; H[2][2] += (n[j] - 1) / w[j] ** 2;
      H[1][3] += aj[j]; H[2][3] += aj[j] / w[j]; H[3][3] += aj[j] ** 2;
      H[0][1] += l2 * diagG[j]; H[0][2] += l2 * diagG[j] / w[j]; H[0][3] += l2 * uGu[j];
    }
    for (let j = 0; j < S; j++) for (let i = 0; i < S; i++) {
      let fro = 0, gq = 0, gi = 0, bil = 0;   // ‖G_ji‖², ‖G_ij q_j‖², ‖G_ji q_i‖², q_jᵀ G_ji q_i
      const wi = new Array(n[i]).fill(0);
      for (let t = 0; t < n[j]; t++) {
        let row = 0;
        for (let u = 0; u < n[i]; u++) { const G = Gm[t][u]; fro += G * G; row += G * Q[i][u]; wi[u] += G * Q[j][t]; }
        gi += row * row; bil += Q[j][t] * row;
      }
      gq = sq(wi);
      H[0][0] += lam[j] ** 2 * lam[i] ** 2 * (fro - gq - gi + bil * bil);
    }
    for (let k = 0; k < 4; k++) for (let l = 0; l < k; l++) H[k][l] = H[l][k];
    let theta;
    try { theta = solveSmall(H, qv); } catch (e) { return { theta: null, ok: false }; }
    return { theta, ok: theta.every(Number.isFinite), H, q: qv, p };
  }
  // Small Gaussian elimination (partial pivoting), local so this file keeps no dependency.
  function solveSmall(A, b) {
    const m = b.length, M = A.map((row, i) => row.concat([b[i]]));
    for (let c = 0; c < m; c++) {
      let piv = c; for (let r = c + 1; r < m; r++) if (Math.abs(M[r][c]) > Math.abs(M[piv][c])) piv = r;
      let sc = 0; for (let k = 0; k < m; k++) sc = Math.max(sc, Math.abs(A[c][k]));
      if (!(Math.abs(M[piv][c]) > 1e-12 * (sc || 1))) throw new Error('singular');
      [M[c], M[piv]] = [M[piv], M[c]];
      for (let r = c + 1; r < m; r++) { const f = M[r][c] / M[c][c]; for (let k = c; k <= m; k++) M[r][k] -= f * M[c][k]; }
    }
    const x = new Array(m);
    for (let r = m - 1; r >= 0; r--) { let v = M[r][m]; for (let k = r + 1; k < m; k++) v -= M[r][k] * x[k]; x[r] = v / M[r][r]; }
    return x;
  }

  /**
   * Plug-in weight of accident month j0 from the fitted table (Finding 76: Z* = p·Cov(V,R)/((1−p)·Var R), R = the seen cells,
   * V = the cells still to come). status 'ok', or 'varNonPos' when the fitted Var R ≤ 0 (Z-hat undefined: Finding 80).
   */
  function zHat(fit, w, S, j0, P, phi) {
    const [gam, c, s2, tau2] = fit.theta, nj = S - j0, nf = S - nj, mw = w.reduce((a, b) => a + b, 0) / S, l2 = (w[j0] / mw) ** 2;
    let gSS = 0, gSF = 0;
    for (let t = 0; t < nj; t++) { for (let u = 0; u < nj; u++) gSS += phi ** Math.abs(t - u); for (let u = nj; u < S; u++) gSF += phi ** (u - t); }
    const varR = gam * l2 * gSS + nj * (c + s2 / w[j0]) + tau2 * nj * nj, covVR = gam * l2 * gSF + tau2 * nj * nf, p = P[nj - 1];
    if (!(varR > 0)) return { z: NaN, status: 'varNonPos', varR, covVR };
    return { z: p * covVR / ((1 - p) * varR), status: 'ok', varR, covVR };
  }

  /**
   * The Benktander family on one slice's triangle (cumulative, not per volume), from the triangle and the volumes alone.
   * Accident month s (1 … S−1; month 0 is complete): x = today's cumulative, p = share reached (fitted pattern),
   *   cl  = x / p                      chain ladder,
   *   bf  = x + (1 − p)·μ̂_s           Bornhuetter–Ferguson, prior μ̂_s = ρ̂ w_s with the Cape-Cod rate ρ̂ = Σ x / Σ w_s p_s,
   *   gb  = p·cl + (1 − p)·bf          Benktander (Z = p; = x + (1 − p)·bf),
   *   zh  = Ẑ·cl + (1 − Ẑ)·bf         with the fitted Ẑ (opts.fitZ); opts.clip clips Ẑ to [0, 1] (default: not clipped, so Ẑ > 1 shows);
   *                                     where Ẑ is undefined (fitted Var R ≤ 0) it falls back to BF and `zStatus` says so.
   */
  function estimate(tri, w, opts) {
    const o = Object.assign({ fitZ: true, clip: false, phi: PHI }, opts || {}), S = tri.length;
    const pat = fitPattern(tri), P = pat.P, last = (s) => tri[s][S - 1 - s];
    let num = 0, den = 0; for (let s = 0; s < S; s++) { num += last(s); den += w[s] * P[S - 1 - s]; }
    const rho = num / den, fit = o.fitZ ? minque(tri, w, P, o.phi) : null, rows = [];
    for (let s = 1; s < S; s++) {
      const x = last(s), p = P[S - 1 - s], mu = rho * w[s], cl = x / p, bf = x + (1 - p) * mu, gb = p * cl + (1 - p) * bf;
      const row = { s, x, p, mu, cl, bf, gb, z: NaN, zStatus: 'off', zh: NaN };
      if (fit) {
        if (!fit.ok) { row.zStatus = 'unfit'; row.zh = bf; }
        else {
          const zz = zHat(fit, w, S, s, P, o.phi); row.z = zz.z; row.zStatus = zz.status;
          const use = zz.status === 'ok' ? (o.clip ? Math.min(1, Math.max(0, zz.z)) : zz.z) : 0;
          row.zh = use * cl + (1 - use) * bf;
        }
      }
      rows.push(row);
    }
    return { rows, pattern: pat, rho, fit };
  }

  // ------------------------------------------------------------------------------------------------ many draws
  /** Error of each estimate against the true ultimate, relative to it, for `n` fresh draws of the world. Returns raw records. */
  function collect(world, gran, k, rng, n, opts) {
    const out = [];
    for (let d = 0; d < n; d++) {
      const sl = aggregate(draw(world, rng, { counts: false }), gran, false)[k], est = estimate(sl.tri, world.w, opts);
      out.push(est.rows.map((r) => {
        const tr = truth(world, gran, k, r.s), e = (v) => (v - tr) / tr;
        return { s: r.s, tr, bf: e(r.bf), gb: e(r.gb), cl: e(r.cl), zh: e(r.zh), z: r.z, zStatus: r.zStatus, p: r.p };
      }));
    }
    return out;
  }
  const quant = (a, q) => { if (!a.length) return NaN; const v = a.slice().sort((x, y) => x - y); return v[Math.min(v.length - 1, Math.floor(q * v.length))]; };
  /**
   * Per accident month and overall: root-mean-square and mean relative error of each method (rms, bias), and for Ẑ: median, q10, q90 of the
   * defined values, and the shares > 1, < 0 and undefined (Var R̂ ≤ 0). `all` pools the months (each month, each draw once).
   */
  function summarize(records) {
    const M = ['bf', 'gb', 'cl', 'zh'], months = records[0].length, byMonth = [], all = {};
    const rmsOf = (vals) => Math.sqrt(vals.reduce((a, b) => a + b * b, 0) / vals.length), mean = (v) => v.reduce((a, b) => a + b, 0) / v.length;
    for (const m of M) { const v = records.flatMap((r) => r.map((x) => x[m])); all[m] = { rms: rmsOf(v), bias: mean(v) }; }
    for (let i = 0; i < months; i++) {
      const col = records.map((r) => r[i]), row = { s: col[0].s, p: mean(col.map((x) => x.p)), tr: col[0].tr };
      for (const m of M) { const v = col.map((x) => x[m]); row[m] = { rms: rmsOf(v), bias: mean(v) }; }
      const zs = col.filter((x) => x.zStatus === 'ok').map((x) => x.z), n = col.length;
      row.z = { med: quant(zs, 0.5), q10: quant(zs, 0.1), q90: quant(zs, 0.9), gt1: zs.filter((z) => z > 1).length / n, lt0: zs.filter((z) => z < 0).length / n, undef: col.filter((x) => x.zStatus !== 'ok').length / n };
      byMonth.push(row);
    }
    const zAll = records.flat(), nz = zAll.length;
    all.z = { gt1: zAll.filter((x) => x.zStatus === 'ok' && x.z > 1).length / nz, lt0: zAll.filter((x) => x.zStatus === 'ok' && x.z < 0).length / nz, undef: zAll.filter((x) => x.zStatus !== 'ok').length / nz };
    return { draws: records.length, byMonth, all };
  }

  // ------------------------------------------------------------------------------------------------ frequency × severity
  /**
   * Bühlmann–Straub on cells {j, y, v} (cohort j, value y, volume v > 0), J cohorts: pooled mean μ̂, within-cohort variance s² per unit
   * of volume from the cohorts' own spread, between-cohort variance τ² by the moment estimator (truncated at 0, so z = 0 and every
   * cohort gets μ̂), z_j = τ²/(τ² + s²/V_j), level_j = μ̂ + z_j (Ȳ_j − μ̂). A cohort without volume gets μ̂.
   */
  function bsFit(J, cells) {
    const V = new Array(J).fill(0), Sy = new Array(J).fill(0), cnt = new Array(J).fill(0);
    for (const c of cells) { V[c.j] += c.v; Sy[c.j] += c.v * c.y; cnt[c.j]++; }
    const Vt = V.reduce((a, b) => a + b, 0), mu = Vt > 0 ? Sy.reduce((a, b) => a + b, 0) / Vt : 0;
    const Yj = V.map((v, j) => (v > 0 ? Sy[j] / v : mu));
    let ss = 0, df = 0, K = 0, between = 0, sumV2 = 0;
    for (const c of cells) ss += c.v * (c.y - Yj[c.j]) ** 2;
    for (let j = 0; j < J; j++) if (V[j] > 0) { df += cnt[j] - 1; K++; between += V[j] * (Yj[j] - mu) ** 2; sumV2 += V[j] * V[j]; }
    const s2 = df > 0 ? ss / df : 0, denom = Vt - sumV2 / (Vt || 1);
    const tau2 = K > 1 && denom > 0 ? Math.max((between - (K - 1) * s2) / denom, 0) : 0;
    const z = V.map((v) => (tau2 > 0 && v > 0 ? tau2 / (tau2 + s2 / v) : 0));
    return { mu, tau2, s2, z, level: Yj.map((y, j) => mu + z[j] * (y - mu)) };
  }

  /**
   * The ultimate of every accident month s = 1 … S−1 of one slice (tri, ntri: cumulative incurred and cumulative reported claims,
   * volumes w), two ways, both of the form  x + (1 − p)·w·ρ̂_s  with p the fitted incurred pattern (fitPattern) and ρ̂_s a credibility rate
   * per unit of volume at the final development month, from the increments of accident month j at development month a, scaled by the
   * pattern's share p_a of that month (so each increment estimates the month's ultimate level):
   *   direct   — one BS on the incurred rate ΔX/(w p_a), volumes w·p_a: ρ̂ = the credibility rate;
   *   product  — φ̂ψ̂: one BS on the claim rate ΔN/(w q_a) (q_a = the claim-count pattern's share, volumes w·q_a), one BS on the mean claim
   *              (ΔX/p_a)/(ΔN/q_a) with the scaled claim counts ΔN/q_a as volumes (cells without new claims carry no weight).
   * z → 0 gives the Bornhuetter–Ferguson with the Cape-Cod rate (bf). Returns { rows, direct, freq, sev } (the three BS fits).
   */
  function fitProduct(sl, w) {
    const S = sl.tri.length, P = fitPattern(sl.tri).P, Q = fitPattern(sl.ntri).P;
    const inc = (t, s, a) => t[s][a] - (a ? t[s][a - 1] : 0), share = (R, a) => R[a] - (a ? R[a - 1] : 0);
    const cD = [], cF = [], cY = [];
    for (let s = 0; s < S; s++) for (let a = 0; a <= S - 1 - s; a++) {
      const p = share(P, a), q = share(Q, a), dX = inc(sl.tri, s, a), dN = inc(sl.ntri, s, a);
      if (p > 0) cD.push({ j: s, y: dX / (w[s] * p), v: w[s] * p });
      if (q > 0) cF.push({ j: s, y: dN / (w[s] * q), v: w[s] * q });
      if (p > 0 && q > 0 && dN > 0) cY.push({ j: s, y: (dX / p) / (dN / q), v: dN / q });
    }
    const direct = bsFit(S, cD), freq = bsFit(S, cF), sev = bsFit(S, cY), rows = [];
    let num = 0, den = 0; for (let s = 0; s < S; s++) { num += sl.tri[s][S - 1 - s]; den += w[s] * P[S - 1 - s]; }
    for (let s = 1; s < S; s++) {
      const x = sl.tri[s][S - 1 - s], p = P[S - 1 - s], rest = (1 - p) * w[s];
      rows.push({ s, x, p, bf: x + rest * (num / den), direct: x + rest * direct.level[s], product: x + rest * freq.level[s] * sev.level[s],
        zD: direct.z[s], zF: freq.z[s], zY: sev.z[s], phi: freq.level[s], psi: sev.level[s] });
    }
    return { rows, direct, freq, sev };
  }

  /** Relative errors (estimate − true)/true of bf, direct and product over `n` fresh draws (with claim counts; opts.coupled: incurred generated from the counts, see drawCoupled) of the world, slice k of gran. */
  function collectProduct(world, gran, k, rng, n, opts) {
    const out = [];
    for (let d = 0; d < n; d++) {
      const sl = aggregate(draw(world, rng, opts), gran, false)[k], fit = fitProduct(sl, world.w);
      out.push(fit.rows.map((r) => {
        const tr = truth(world, gran, k, r.s), e = (v) => (v - tr) / tr;
        return { s: r.s, bf: e(r.bf), direct: e(r.direct), product: e(r.product), zD: r.zD, zF: r.zF, zY: r.zY };
      }));
    }
    return out;
  }
  /**
   * Root-mean-square and mean relative error of bf, direct and product, over all accident months and draws (`all`) and per month;
   * `ratio` = rms(product)/rms(direct) (below 1: the product wins), `wins` = share of (draw, month) with the smaller absolute error
   * for the product, and the mean z of each BS.
   */
  function summarizeProduct(records) {
    const M = ['bf', 'direct', 'product'], months = records[0].length;
    const rmsOf = (v) => Math.sqrt(v.reduce((a, b) => a + b * b, 0) / v.length), mean = (v) => v.reduce((a, b) => a + b, 0) / v.length;
    const all = {}, flat = records.flat();
    for (const m of M) { const v = flat.map((x) => x[m]); all[m] = { rms: rmsOf(v), bias: mean(v) }; }
    const byMonth = Array.from({ length: months }, (_, i) => {
      const col = records.map((r) => r[i]), row = { s: col[0].s };
      for (const m of M) { const v = col.map((x) => x[m]); row[m] = { rms: rmsOf(v), bias: mean(v) }; }
      row.ratio = row.product.rms / row.direct.rms;
      return row;
    });
    return { draws: records.length, all, byMonth, ratio: all.product.rms / all.direct.rms,
      wins: flat.filter((x) => Math.abs(x.product) < Math.abs(x.direct)).length / flat.length,
      z: { direct: mean(flat.map((x) => x.zD)), freq: mean(flat.map((x) => x.zF)), sev: mean(flat.map((x) => x.zY)) } };
  }

  // ------------------------------------------------------------------------------------------------ accident years and the current year
  /**
   * Accident-year view of the monthly estimates (PLAN-ultimates U2). Year y holds months 12y .. 12y+11; the last year holds only the
   * m = S − 12(Y − 1) months earned so far. Each month's ultimate comes from `est` (estimate()'s rows; the oldest month, s = 0, has no row and
   * counts as complete: its last value), so a year's ultimate by method M (cl, bf, gb) is the sum over its earned months.
   * The current year, when it is not complete (m < 12), also has an unexpired part: (12 − m) months written at the average monthly volume of
   * the last 12 months (UNIFORM WRITING, an assumption the page states) at the expected rate est.rho, the Cape Cod rate built from all the
   * months' data (so the older years' ultimates feed it, as BF's a-priori does; U5 will have to account for that). It is an expectation, not
   * a development: no data of those months exist. Truth (simulated world only): the expected ultimates of the months, including the future
   * ones at the world's own volumes, so the uniform-writing error shows up in the comparison.
   * Returns { Y, m, rows: [{ y, months, earned, cl, bf, gb, truth }], unexpired: null | { months, volume, rho, ult, truth }, current: {cl, bf, gb, truth} }.
   */
  function yearView(world, gran, k, tri, est, per) {
    const P = per || 12, S = world.S, Y = Math.ceil(S / P), m = S - P * (Y - 1), ms = ['cl', 'bf', 'gb'];
    const monthUlt = (s, M) => (s === 0 ? tri[0][S - 1] : est.rows[s - 1][M]);
    const wFull = Array.from({ length: P * Y }, (_, s) => (s < S ? world.w[s] : makeWorld({ S: s + 1, volume: world.params.volume }).w[s]));
    const wTruth = { w: wFull, S };
    const rows = [];
    for (let y = 0; y < Y; y++) {
      const first = P * y, last = Math.min(P * y + P - 1, S - 1), r = { y, months: last - first + 1, earned: (last - first + 1) / P, truth: 0 };
      for (const M of ms) { r[M] = 0; for (let s = first; s <= last; s++) r[M] += monthUlt(s, M); }
      r.seen = 0; for (let s = first; s <= last; s++) r.seen += tri[s][S - 1 - s];   // on the latest diagonal
      r.unseen = r.cl > 0 ? 1 - r.seen / r.cl : NaN;   // share of the CL ultimate not yet seen (1 − p̂ of the year, volume-weighted)
      for (let s = first; s <= last; s++) r.truth += truth(wTruth, gran, k, s);
      rows.push(r);
    }
    let unexpired = null;
    if (m < P) {
      const n = P - m, vol = world.w.slice(-Math.min(P, S)).reduce((a, b) => a + b, 0) / Math.min(P, S);
      let t = 0; for (let s = S; s < P * Y; s++) t += truth(wTruth, gran, k, s);
      unexpired = { months: n, volume: vol, rho: est.rho, ult: n * vol * est.rho, truth: t };
    }
    const cur = rows[Y - 1], u = unexpired;
    const current = { truth: cur.truth + (u ? u.truth : 0) };
    for (const M of ms) current[M] = cur[M] + (u ? u.ult : 0);
    return { Y, m, rows, unexpired, current };
  }

  // ------------------------------------------------------------------------------------------------ standard error of every ultimate
  // PLAN-ultimates U4 (second half): moved from studies/runs/ultimate-se.js (S136, Finding 88; derivation in notes/ultimate-se.md).
  // ONE delta method for CL, BF and Benktander (Z = p̂) under the additive model of the increments with a random level (Mack 2008's BF model
  // plus Bühlmann–Straub's level variance, moments only): E[X_sk | U_s] = U_s y_k, Var = w_s s_k², E U_s = ρ w_s, Var U_s = ν² w_s².
  // Error e_s = g_s(D) − T_s; to first order Cov(e_s, e_t) = g_s'Σg_t − g_s'c_t − g_t'c_s + [s = t] Var T_s (gradients by finite differences).
  // Raw Mack (1993) is NOT here: calibrated up to age 9, it fails in the tail (S136). No number is set by hand: y, ρ, σ², ν² come from the triangle.

  /** Parameters of the additive model from the triangle: y (pattern increments), s2 per column, nu2, rho. */
  function additiveFit(tri, w, est) {
    const S = tri.length, P = est.pattern.P, y = P.map((v, k) => v - (k ? P[k - 1] : 0)), rho = est.rho;
    const lev = []; for (let s = 0; s < S; s++) { const a = S - 1 - s; lev.push(tri[s][a] / P[a]); }   // the year's own CL level U_s
    // s_k² = σ² |y_k| (one scale for all columns): σ² from the residuals around the year's own CL level, leverage-corrected.
    const ymax = Math.max(...y.map(Math.abs)), ya = y.map((v) => Math.max(Math.abs(v), 1e-3 * ymax));
    let num = 0, dof = 0;
    for (let s = 0; s < S; s++) {
      const a = S - 1 - s; if (a < 1) continue;
      for (let k = 0; k <= a; k++) {
        const X = tri[s][k] - (k ? tri[s][k - 1] : 0), r = X - lev[s] * y[k];
        num += r * r / (w[s] * ya[k]); dof += 1 - Math.min(0.95, Math.max(0, ya[k] / Math.abs(P[a])));
      }
    }
    const sigma2 = dof > 0 ? num / dof : 0, s2 = ya.map((v) => sigma2 * v);
    // ν²: weighted moment estimator on the CL loss ratios L_s = U_s / w_s, Var L_s = ν² + v_s, v_s = Σ_{k≤a} s_k² / (w_s p_s²); clipped at 0.
    let A = 0, Pi = 0, Pi2 = 0, PV = 0, P2V = 0;
    for (let s = 0; s < S; s++) {
      const a = S - 1 - s, p = P[a]; if (!(p > 0)) continue;
      let sk = 0; for (let k = 0; k <= a; k++) sk += s2[k];
      const L = lev[s] / w[s], v = sk / (w[s] * p * p), pi = w[s] * p;
      A += pi * (L - rho) ** 2; Pi += pi; Pi2 += pi * pi; PV += pi * v; P2V += pi * pi * v;
    }
    const nu2 = Math.max(0, (A - PV + P2V / Pi) / (Pi - Pi2 / Pi));
    return { y, s2, sigma2, nu2, rho };
  }

  /**
   * Delta-method error covariance (rows of est.rows = accident periods 1..S−1) of each method in Ms ⊂ {cl, bf, gb}.
   * `target`: 'ult' (default) is the error against the period's final ultimate T_t, the reserving use (future noise included);
   * 'level' is the error against its level U_t (T_t without the noise still to come): c_t = ν² w_t² y only, Var U_t = ν² w_t².
   * That is the error a pricing step sees when it takes the ultimate as an observation of the level (notes/ultimates-pricing.md §5, Finding 89).
   */
  function deltaCov(tri, w, est, fit, Ms, target) {
    const lev = target === 'level';
    const S = tri.length, rows = est.rows, m = rows.length, { y, s2, nu2 } = fit;
    const cells = []; for (let u = 0; u < S; u++) for (let k = 0; k <= S - 1 - u; k++) cells.push([u, k]);
    const base = Object.fromEntries(Ms.map((M) => [M, rows.map((r) => r[M])]));
    const G = Object.fromEntries(Ms.map((M) => [M, rows.map(() => new Array(cells.length).fill(0))]));
    let scale = 0, nC = 0; for (const [u, k] of cells) { scale += Math.abs(tri[u][k]); nC++; }
    const h = 1e-6 * Math.max(1e-12, scale / nC);
    cells.forEach(([u, k], i) => {   // bump increment (u, k): every later cumulative of the year moves with it
      const t2 = tri.map((row) => row.slice());
      for (let j = k; j <= S - 1 - u; j++) t2[u][j] += h;
      const e2 = estimate(t2, w, { fitZ: false });
      for (const M of Ms) for (let r = 0; r < m; r++) G[M][r][i] = (e2.rows[r][M] - base[M][r]) / h;
    });
    // Σ is block-diagonal by year u: ν² w_u² y_k y_j + [k = j] w_u s_k².  c_t(u, k) = [u = t](ν² w_t² y_k + w_t s_k²).
    const varT = (t) => { let v = nu2 * w[t] * w[t]; if (!lev) for (let k = 0; k < S; k++) v += w[t] * s2[k]; return v; };
    const start = []; let idx = 0; for (let u = 0; u < S; u++) { start.push(idx); idx += S - u; }
    const out = {};
    for (const M of Ms) {
      const g = G[M], C = Array.from({ length: m }, () => new Array(m).fill(0));
      const gy = g.map((gr) => Array.from({ length: S }, (_, u) => { let a = 0; for (let k = 0; k <= S - 1 - u; k++) a += gr[start[u] + k] * y[k]; return a; }));
      const gc = (r, t) => { let a = 0; for (let k = 0; k <= S - 1 - t; k++) a += g[r][start[t] + k] * (nu2 * w[t] * w[t] * y[k] + (lev ? 0 : w[t] * s2[k])); return a; };
      for (let r = 0; r < m; r++) for (let q = 0; q <= r; q++) {
        let a = 0;
        for (let u = 0; u < S; u++) {
          a += nu2 * w[u] * w[u] * gy[r][u] * gy[q][u];
          let b = 0; for (let k = 0; k <= S - 1 - u; k++) b += g[r][start[u] + k] * g[q][start[u] + k] * s2[k];
          a += w[u] * b;
        }
        a += -gc(r, rows[q].s) - gc(q, rows[r].s) + (r === q ? varT(rows[q].s) : 0);
        C[r][q] = C[q][r] = a;
      }
      out[M] = C;
    }
    return out;
  }

  /** One triangle: the estimates and the error covariance of CL, BF and Benktander (the delta method only). */
  function ultimateSE(tri, w, target) {
    const est = estimate(tri, w, { fitZ: false }), fit = additiveFit(tri, w, est);
    return { est, fit, cov: deltaCov(tri, w, est, fit, ['cl', 'bf', 'gb'], target), parts: 1 };
  }

  /** Independent parts (covers) fitted separately, ultimates and covariances added (Finding 88: the sum of one-cover fits is calibrated; one fit to a mixed total is not). */
  function ultimateSEParts(Rs) {
    const rows = Rs[0].est.rows.map((r, i) => Object.assign({}, r, Object.fromEntries(['cl', 'bf', 'gb', 'x', 'mu'].map((M) => [M, Rs.reduce((t, q) => t + q.est.rows[i][M], 0)]))));
    const cov = Object.fromEntries(['cl', 'bf', 'gb'].map((M) => [M, Rs[0].cov[M].map((row, i) => row.map((_, j) => Rs.reduce((t, q) => t + q.cov[M][i][j], 0)))]));
    return { est: { rows, rho: Rs.reduce((t, q) => t + q.est.rho, 0), pattern: Rs[0].est.pattern }, fit: { nu2: Rs.map((q) => q.fit.nu2) }, cov, parts: Rs.length };
  }

  /** The SE of one slice of a draw: the total is fitted cover by cover and added; a cover or a cover × layer is fitted as it is. */
  function ultimateSESlice(data, gran, k) {
    if (gran === 'total') return ultimateSEParts(aggregate(data, 'cover', false).map((sl) => ultimateSE(sl.tri, data.w)));
    return ultimateSE(aggregate(data, gran, false)[k].tri, data.w);
  }

  /** SE per accident year from the covariance of the months (rows s = 1..S−1; month 0 is complete): Var = sum of the block of that year's months. */
  function yearSE(cov, S, per) {
    const P = per || 12, Y = Math.ceil(S / P), out = [];
    for (let y = 0; y < Y; y++) {
      const idx = []; for (let s = Math.max(1, P * y); s <= Math.min(P * y + P - 1, S - 1); s++) idx.push(s - 1);
      const v = {}; for (const M of Object.keys(cov)) { let t = 0; for (const i of idx) for (const j of idx) t += cov[M][i][j]; v[M] = Math.sqrt(Math.max(0, t)); }
      out.push(v);
    }
    return out;
  }

  /** SE of the sum of all rows (a company's total over its accident years). */
  const totalSE = (cov) => Object.fromEntries(Object.keys(cov).map((M) => [M, Math.sqrt(Math.max(0, cov[M].reduce((t, row) => t + row.reduce((a, b) => a + b, 0), 0)))]));

  /**
   * Coverage of ultimate ± SE on the CAS workers' comp companies, from S136 (studies/runs/ultimate-se.out.txt, part (b)): each company's triangle
   * cut at the latest diagonal, target its lag-10 value (not final). Share of company-years with |error| ≤ 1 SE and ≤ 2 SE (normal: 68% / 95%)
   * and rms(error / SE) (1 = calibrated, > 1: SE too small). Order cl, bf, gb. NOT calibrated: shown beside the SE as a warning.
   */
  const SE_CAS = {
    incur: { n: 62, bands: [['lag 1–3', [[73, 94, 1.13], [73, 92, 1.18], [74, 94, 1.13]]], ['lag 4–6', [[90, 97, 0.78], [90, 97, 0.80], [90, 97, 0.78]]], ['lag 7–9', [[98, 99, 0.46], [97, 100, 0.40], [98, 99, 0.46]]], ['all years', [[87, 97, 0.84], [87, 96, 0.86], [87, 97, 0.84]]], ['company total', [[71, 94, 1.16], [71, 94, 1.16], [71, 94, 1.16]]]] },
    paid: { n: 58, bands: [['lag 1–3', [[44, 75, 2.11], [43, 80, 1.81], [40, 76, 2.08]]], ['lag 4–6', [[53, 82, 1.81], [56, 87, 1.66], [53, 84, 1.81]]], ['lag 7–9', [[69, 89, 1.65], [70, 88, 1.71], [69, 89, 1.65]]], ['all years', [[55, 82, 1.87], [56, 85, 1.73], [54, 83, 1.86]]], ['company total', [[39, 61, 2.74], [23, 63, 2.64], [30, 65, 2.66]]]] },
  };

  // ------------------------------------------------------------------------------------------------ two sources for one accident year
  // PLAN-ultimates U6 (exploration). Paid and incurred triangles, or the product (counts × severity), each give an ultimate for the same year.

  /**
   * Do two ultimates of the same accident year disagree by more than their combined standard error? a, b = { v, se } (se may be missing:
   * a method without a reported coverage, or an SE not computed). Combined SE = √(se_a² + se_b²), i.e. the two errors are taken as independent;
   * errors of two readings of one year are positively correlated, so the true SE of the difference is smaller and the flag is then too quiet.
   * Returns { diff, se, z, flag }; flag is null when either side has no SE (nothing to compare against), else |z| > k (default 1).
   */
  function disagree(a, b, k) {
    const bad = (x) => !x || !Number.isFinite(x.v);
    if (bad(a) || bad(b)) return { diff: NaN, se: null, z: null, flag: null };
    const diff = a.v - b.v;
    if (![a.se, b.se].every((s) => Number.isFinite(s) && s >= 0)) return { diff, se: null, z: null, flag: null };
    const se = Math.hypot(a.se, b.se), z = se > 0 ? diff / se : diff === 0 ? 0 : Math.sign(diff) * Infinity;
    return { diff, se, z, flag: Math.abs(z) > (k === undefined ? 1 : k) };
  }

  /**
   * Common target for two sources of one company (U6 follow-up): ratio of their complete oldest year (the lag-10 values, both observed),
   * level(A)/level(B). Multiplying B's ultimates and SEs by it (rescale) moves B to A's level, so the flag sees a disagreement about the
   * pattern or the year, not the open case reserve at lag 10. One noisy number taken as known: B's SE does not grow for it. NaN if B's value is not positive.
   */
  const levelRatio = (triA, triB) => { const S = triA.length, r = triA[0][S - 1] / triB[0][S - 1]; return triB[0][S - 1] > 0 && Number.isFinite(r) && r > 0 ? r : NaN; };
  const rescale = (x, r) => ({ v: x.v * r, se: x.se * r });

  /**
   * Counts × severity per accident year: the earned months of year y added up, from fitProduct(sl, w) (sl needs `ntri`), as yearView does for
   * CL / BF / Benktander (the oldest month is complete: its last value). `direct` is the one-z incurred-rate fit of the same function.
   * No standard error: the delta method of U4 covers cl, bf and gb only; a product SE is new math (parked, PLAN-ultimates U6 note).
   */
  function productYears(sl, w, per) {
    const P = per || 12, S = sl.tri.length, Y = Math.ceil(S / P), rows = fitProduct(sl, w).rows, out = [];
    const at = (s, M) => (s === 0 ? sl.tri[0][S - 1] : rows[s - 1][M]);
    for (let y = 0; y < Y; y++) {
      let product = 0, direct = 0;
      for (let s = P * y; s <= Math.min(P * y + P - 1, S - 1); s++) { product += at(s, 'product'); direct += at(s, 'direct'); }
      out.push({ y, product, direct });
    }
    return out;
  }

  /**
   * "Check your data" (Venter 2006, studies/literature.md §10bl; distribution-free, no fit beyond the chain-ladder factors): two checks of the
   * assumptions the ultimates lean on, on a cumulative triangle `tri[s][a]` (null where not yet seen).
   *  `corr`: for each pair of adjacent development steps a → a+1 and a+1 → a+2, the correlation r of the age-to-age factors over the accident
   *    months that have both (n ≥ 4), with t = r√((n − 2)/(1 − r²)); `flag` when |t| exceeds the two-sided 5% point of t(n − 2). Chain ladder assumes uncorrelated factors.
   *  `diag`: the standardised one-step residuals eₛₐ = (X[s][a+1] − f̂ₐ X[s][a]) / √X[s][a] by calendar diagonal k = s + a + 1: n, their mean, t = mean / (sd/√n)
   *    (n ≥ 3) and the share positive; `flag` when |t| exceeds the 5% point of t(n − 1). A diagonal whose residuals lean one way is a calendar-year effect (inflation, a change in
   *    claims handling), which accident-month independence rules out.
   * `corrFlagged`/`corrPairs`, `diagFlagged`/`diagCount`: how many were flagged of how many tested (about 5% by chance alone).
   */
  const tCrit = (df) => 1.96 + (1.96 ** 3 + 1.96) / (4 * df) + (5 * 1.96 ** 5 + 16 * 1.96 ** 3 + 3 * 1.96) / (96 * df * df); // two-sided 5% point of t(df), Cornish–Fisher
  function triangleChecks(tri) {
    const S = tri.length, { f } = fitPattern(tri), seen = (s, a) => a <= S - 1 - s && tri[s][a] != null;
    const fac = (s, a) => (seen(s, a + 1) && tri[s][a] > 0 ? tri[s][a + 1] / tri[s][a] : null);
    const corr = [];
    for (let a = 0; a + 2 < S; a++) {
      const xs = [], ys = [];
      for (let s = 0; s < S; s++) { const u = fac(s, a), v = fac(s, a + 1); if (u !== null && v !== null) { xs.push(u); ys.push(v); } }
      const n = xs.length; if (n < 4) continue;
      const mx = xs.reduce((p, q) => p + q, 0) / n, my = ys.reduce((p, q) => p + q, 0) / n;
      let sxy = 0, sxx = 0, syy = 0;
      for (let i = 0; i < n; i++) { sxy += (xs[i] - mx) * (ys[i] - my); sxx += (xs[i] - mx) ** 2; syy += (ys[i] - my) ** 2; }
      if (!(sxx > 0 && syy > 0)) continue;
      const r = sxy / Math.sqrt(sxx * syy), t = r * Math.sqrt((n - 2) / Math.max(1 - r * r, 1e-12));
      corr.push({ a, r, n, t, flag: Math.abs(t) > tCrit(n - 2) });
    }
    const diag = [];
    for (let k = 1; k < S; k++) {
      const e = [];
      for (let s = 0; s < S; s++) { const a = k - s - 1; if (a >= 0 && a + 1 < S && seen(s, a + 1) && tri[s][a] > 0) e.push((tri[s][a + 1] - f[a] * tri[s][a]) / Math.sqrt(tri[s][a])); }
      const n = e.length; if (n < 3) continue;
      const m = e.reduce((p, q) => p + q, 0) / n, sd = Math.sqrt(e.reduce((p, q) => p + (q - m) ** 2, 0) / (n - 1));
      const t = sd > 0 ? m / (sd / Math.sqrt(n)) : 0;
      diag.push({ k, n, mean: m, share: e.filter((x) => x > 0).length / n, t, flag: Math.abs(t) > tCrit(n - 1) });
    }
    return { corr, diag, corrPairs: corr.length, corrFlagged: corr.filter((c) => c.flag).length, diagCount: diag.length, diagFlagged: diag.filter((d) => d.flag).length };
  }

  return { disagree, levelRatio, rescale, productYears, COVERS, LAYERS, RATE, THETA, THETA_N, FREQ, SEV, COUNT_SPEED, DEFAULTS, PHI, makeWorld, expected, expectedN, draw, bsFit, fitProduct, collectProduct, summarizeProduct, aggregate, toCSV, members, truth, fitPattern, triangleChecks, minque, zHat, estimate, collect, summarize, yearView, additiveFit, deltaCov, ultimateSE, ultimateSEParts, ultimateSESlice, yearSE, totalSE, SE_CAS };
});
