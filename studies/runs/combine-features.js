// S197. Which features are worth fitting together on a card portfolio? (exploration / decide)
// node studies/runs/combine-features.js [draws] [--jobs=k]                  (S197)
// node studies/runs/combine-features.js [draws] [--jobs=k] --layer-trend   (S199: layer slopes shrunk to the common one;
//   adds trend 3 = shrunk and 4 = the same one-step slopes unshrunk, layers split/matrix only, and its own report)
//
// World: J cards, Y years of months, unequal volumes. Card levels A (frequency), B (claim scale), independent gamma, mean 1.
// Month s: claims Poisson(lambda A w_{js}), sizes Lomax(alpha, theta B e^{gamma s/12}) (claims inflation on sizes);
// each claim is reported d = 0..11 months late, independent of its size. Fixed layers, cut at 2 and 8 base mean claims.
// Target: the card's expected claims per unit volume over the next 12 months, mu_j (inflation included).
// Fits see cells only (card, month: claim count and amount per layer reported by now; the pooled count run-off), never a
// true parameter, and have no hand-set number. Collective means are estimated. Features:
//   trend  — log-linear claims inflation by Poisson quasi-likelihood with card effects: 0 none, 1 one slope for all
//            amounts (from the total amount), 2 one slope per layer (only with layers);
//   fs     — frequency x severity (BS on counts per volume times BS on amount per claim), instead of BS on amounts;
//   layers — 'total', 'split' (one BS per layer) or 'matrix' (joint blend of the layers, Finding 52);
//   dev    — use the months not yet fully reported (volume w * chain-ladder p), else only months aged >= 11.
// Oracle: best linear predictor of mu_j from all reported (month, layer) counts and amounts with true moments and
// known collective. Loss = mean over cards and draws of (fit - mu)^2 / oracle MSE - 1, oracle MSE exact.
// Ceilings: the same exact MSE for the oracle restricted to coarser statistics (no simulation).
'use strict';
const path = require('node:path');
const E = require('../../app/engine.js');
const L = require('./lib.js');

const D = 12, LAG = D - 1, TAU = 3, ALPHA = 2.5, THETA = 1.5; // mean base claim THETA/(ALPHA-1) = 1
const CUTS = [0, 2, 8, Infinity], P = 3;
const F = Array.from({ length: D }, (_, a) => (1 - Math.exp(-(a + 1) / TAU)) / (1 - Math.exp(-D / TAU)));
const pAt = (a) => (a >= LAG ? 1 : F[a]);
const sum = (a) => a.reduce((s, x) => s + x, 0);
const zeros = (n, m = n) => Array.from({ length: n }, () => new Array(m).fill(0));

// ---------------------------------------------------------------- world

function invNorm(p) { // bisection on the normal cdf (only for the fixed volume design)
  const cdf = (x) => { const t = 1 / (1 + 0.2316419 * Math.abs(x)); const q = Math.exp(-x * x / 2) / Math.sqrt(2 * Math.PI) * t * (0.31938153 + t * (-0.356563782 + t * (1.781477937 + t * (-1.821255978 + t * 1.330274429)))); return x > 0 ? 1 - q : q; };
  let lo = -8, hi = 8;
  for (let i = 0; i < 60; i++) { const m = (lo + hi) / 2; if (cdf(m) < p) lo = m; else hi = m; }
  return lo;
}

function makeWorld(q) {
  const { J, Y, claims, spread } = q, T = 12 * Y, r = E.rng(1000 + J + Y);
  // volumes: lognormal quantiles (median card), +-10% monthly; lambda = 1, so volume = expected claims per month
  const vol = Array.from({ length: J }, (_, j) => claims * Math.exp(spread * invNorm((j + 0.5) / J)));
  const w = vol.map((v) => Array.from({ length: T }, () => v * (0.9 + 0.2 * r())));
  const wf = vol.map((v) => Array.from({ length: 12 }, () => v * (0.9 + 0.2 * r())));
  const g = Array.from({ length: T + 12 }, (_, s) => Math.exp((q.gamma * s) / 12));
  return Object.assign({}, q, { T, w, wf, g });
}

/** Gamma(mean 1, sd cv) grid for expectations over B. */
function gammaGrid(cv, n = 160) {
  const k = 1 / (cv * cv), hi = 1 + 12 * cv, h = hi / n, x = [], p = [];
  for (let i = 0; i < n; i++) { const b = (i + 0.5) * h; x.push(b); p.push(Math.exp((k - 1) * Math.log(b) - k * b)); }
  const t = sum(p), m = sum(x.map((b, i) => b * p[i])) / t;
  return { x: x.map((b) => b / m), p: p.map((v) => v / t) };
}

/** Per claim with scale th: e = E[u], M = E[u u'] for u = (1{y > c_0..2}, slice_0..2). */
function claimMoments(th) {
  const S = (c) => (c === Infinity ? 0 : Math.pow(th / (th + c), ALPHA));
  const pi = [0, 1, 2].map((l) => S(CUTS[l]));
  const I = (c) => (c === Infinity ? 0 : (th / (ALPHA - 1)) * Math.pow(th / (th + c), ALPHA - 1));
  const m = [0, 1, 2].map((l) => I(CUTS[l]) - I(CUTS[l + 1]));
  const width = [0, 1, 2].map((l) => CUTS[l + 1] - CUTS[l]);
  const m2 = [0, 1, 2].map((l) => { // E[slice_l^2] = 2 int_c^d (x - c) S(x) dx
    const u0 = th + CUTS[l], G = (u) => (u === Infinity ? 0 : Math.pow(u, 2 - ALPHA) / (2 - ALPHA) - (u0 * Math.pow(u, 1 - ALPHA)) / (1 - ALPHA));
    return 2 * Math.pow(th, ALPHA) * (G(th + CUTS[l + 1]) - G(u0));
  });
  const M = zeros(6);
  for (let a = 0; a < 3; a++) for (let b = 0; b < 3; b++) {
    M[a][b] = pi[Math.max(a, b)];
    M[a][3 + b] = M[3 + b][a] = b >= a ? m[b] : width[b] * pi[a];
    M[3 + a][3 + b] = a === b ? m2[a] : width[Math.min(a, b)] * m[Math.max(a, b)];
  }
  return { e: pi.concat(m), M };
}

/** Expected layer-l amount per unit volume of card j next year, for claim-scale levels B (and A = 1). */
function layerMean(world, j, Bs, l) {
  const { T, wf, g } = world, W = sum(wf[j]);
  return Bs.map((b) => sum(wf[j].map((v, t) => v * claimMoments(THETA * b * g[T + t]).e[3 + l])) / W);
}

/** Exact moments of one card's data cells (month s, component 0..5) and of mu; returns per card weights and MSE. */
function oracle(world, views) {
  const { J, T, w, wf, g, cvF, cvS } = world, G = gammaGrid(cvS), EA2 = 1 + cvF * cvF, n = 6 * T;
  const h = [], C = []; // h[i][node] = E[cell i | B] per unit A, w; C[s] = E over B of M at month s
  for (let s = 0; s < T; s++) {
    const cm = G.x.map((b) => claimMoments(THETA * b * g[s])), M = zeros(6);
    cm.forEach((c, k) => { for (let a = 0; a < 6; a++) for (let b = 0; b < 6; b++) M[a][b] += G.p[k] * c.M[a][b]; });
    C.push(M);
    for (let a = 0; a < 6; a++) h.push(cm.map((c) => c.e[a]));
  }
  const Eh = h.map((v) => sum(v.map((x, k) => x * G.p[k])));
  const Hh = zeros(n);
  for (let i = 0; i < n; i++) for (let k = i; k < n; k++) { let s = 0; for (let q = 0; q < G.p.length; q++) s += G.p[q] * h[i][q] * h[k][q]; Hh[i][k] = Hh[k][i] = s; }
  const hB = h.map((v) => sum(v.map((x, k) => x * G.p[k] * G.x[k]))); // E[h_i B]
  const EB2 = sum(G.x.map((b, k) => b * b * G.p[k]));
  return Array.from({ length: J }, (_, j) => {
    const wfg = sum(wf[j].map((v, t) => v * g[T + t])), kap = wfg / sum(wf[j]) * (THETA / (ALPHA - 1)); // mu = kap A B
    const expo = Array.from({ length: n }, (_, i) => { const s = (i / 6) | 0; return w[j][s] * pAt(T - 1 - s); });
    const V = zeros(n), c = new Array(n), mean = Eh.map((x, i) => x * expo[i]);
    for (let i = 0; i < n; i++) {
      for (let k = 0; k < n; k++) V[i][k] = expo[i] * expo[k] * (EA2 * Hh[i][k] - Eh[i] * Eh[k]);
      c[i] = expo[i] * kap * (EA2 * hB[i] - Eh[i]);
    }
    for (let s = 0; s < T; s++) for (let a = 0; a < 6; a++) for (let b = 0; b < 6; b++) V[6 * s + a][6 * s + b] += expo[6 * s] * C[s][a][b];
    const varMu = kap * kap * (EA2 * EB2 - 1);
    const out = {};
    for (const [id, view] of Object.entries(views)) {
      // view: list of rows, each a list of cell indices summed into one statistic
      const rows = view(T);
      const V2 = rows.map((a) => rows.map((b) => { let s = 0; for (const i of a) for (const k of b) s += V[i][k]; return s; }));
      const c2 = rows.map((a) => sum(a.map((i) => c[i])));
      const scale = V2.map((r, i) => 1 / Math.sqrt(r[i]));
      const Ch = E.cholesky(V2.map((r, i) => r.map((x, k) => x * scale[i] * scale[k] + (i === k ? 1e-12 : 0))));
      if (!Ch) throw new Error('oracle covariance not positive definite: ' + id);
      const z = c2.map((x, i) => x * scale[i]);
      for (let i = 0; i < z.length; i++) { for (let k = 0; k < i; k++) z[i] -= Ch[i][k] * z[k]; z[i] /= Ch[i][i]; }
      out[id] = { mse: varMu - sum(z.map((x) => x * x)) };
      if (id === 'full') {
        const d = z.slice();
        for (let i = d.length - 1; i >= 0; i--) { for (let k = i + 1; k < d.length; k++) d[i] -= Ch[k][i] * d[k]; d[i] /= Ch[i][i]; }
        out[id].b = d.map((x, i) => x * scale[i]);
        if (LAYER_TREND) out.layer = [0, 1, 2].map((l) => { // target: the card's expected layer-l amount next year
          const kl = layerMean(world, j, G.x, l), Ek = sum(kl.map((x, q) => x * G.p[q]));
          const zl = h.map((v, i) => scale[i] * expo[i] * (EA2 * sum(v.map((x, q) => x * G.p[q] * kl[q])) - Eh[i] * Ek));
          for (let i = 0; i < zl.length; i++) { for (let k = 0; k < i; k++) zl[i] -= Ch[i][k] * zl[k]; zl[i] /= Ch[i][i]; }
          const mse = EA2 * sum(kl.map((x, q) => x * x * G.p[q])) - Ek * Ek - sum(zl.map((x) => x * x));
          for (let i = zl.length - 1; i >= 0; i--) { for (let k = i + 1; k < zl.length; k++) zl[i] -= Ch[k][i] * zl[k]; zl[i] /= Ch[i][i]; }
          return { mse, m0: Ek, b: zl.map((x, i) => x * scale[i]) };
        });
      }
    }
    return { out, mean, m0: kap, rows: views.full(T) };
  });
}

/** Statistics a feature set reads: comps are the components kept (summed within a group); dev = use young months. */
const view = (groups, dev) => (T) => {
  const rows = [];
  for (let s = 0; s < T; s++) if (dev || T - 1 - s >= LAG) for (const g of groups) rows.push(g.map((a) => 6 * s + a));
  return rows;
};
const STATS = { total: [[3, 4, 5]], fs: [[0], [3, 4, 5]], layers: [[3], [4], [5]], 'fs+layers': [[0], [3], [4], [5]], all: [[0], [1], [2], [3], [4], [5]] };
const VIEWS = { full: view(STATS.all, true) };
for (const [k, g] of Object.entries(STATS)) for (const dev of [0, 1]) VIEWS[`${k}|${dev}`] = view(g, !!dev);

// ---------------------------------------------------------------- data

/** cells[j][s] = [n0, n1, n2, a0, a1, a2] reported by now; tri[s][d] = pooled claim counts reported at delay d. */
function draw(world, r, th) {
  const { J, T, w, g } = world, tri = zeros(T, D), cells = [], mu = [], muL = [];
  for (let j = 0; j < J; j++) {
    const A = gam(r, world.cvF), B = gam(r, world.cvS), row = [];
    for (let s = 0; s < T; s++) {
      const c = [0, 0, 0, 0, 0, 0], N = r.poisson(A * w[j][s]), scale = THETA * B * g[s], age = T - 1 - s;
      for (let k = 0; k < N; k++) {
        const u = r(); let d = 0; while (u > F[d]) d++;
        if (d > age) continue;
        const y = scale * (Math.pow(1 - r(), -1 / ALPHA) - 1);
        tri[s][d]++;
        for (let l = 0; l < P; l++) if (y > CUTS[l]) { c[l]++; c[3 + l] += Math.min(y, CUTS[l + 1]) - CUTS[l]; }
      }
      row.push(c);
    }
    cells.push(row);
    mu.push(A * B * th[j]);
    if (LAYER_TREND) muL.push([0, 1, 2].map((l) => A * layerMean(world, j, [B], l)[0]));
  }
  return { cells, tri, mu, muL };
}
const gam = (r, cv) => r.gamma(1 / (cv * cv)) * cv * cv; // shape >= 4 in every world

// ---------------------------------------------------------------- fits

/** Chain ladder on the pooled count run-off: p[s] = estimated share of month s reported. */
function pattern(tri) {
  const T = tri.length, cum = tri.map((row) => { let s = 0; return row.map((x) => (s += x)); });
  const f = [];
  for (let d = 0; d < LAG; d++) {
    let a = 0, b = 0;
    for (let s = 0; s + d + 1 <= T - 1; s++) { a += cum[s][d + 1]; b += cum[s][d]; }
    f.push(b > 0 ? a / b : 1);
  }
  return Array.from({ length: T }, (_, s) => { let p = 1; for (let d = T - 1 - s; d < LAG; d++) p /= f[d]; return p; });
}

/** Poisson quasi-likelihood slope (per year) of E S_js = a_j v_js e^{gamma s/12}. */
function slope(S, v) {
  const J = S.length, T = S[0].length, t = Array.from({ length: T }, (_, s) => s / 12);
  let gam = 0;
  for (let it = 0; it < 30; it++) {
    const e = t.map((x) => Math.exp(gam * x));
    let U = 0, H = 0;
    for (let j = 0; j < J; j++) {
      let s0 = 0, s1 = 0, s2 = 0, a = 0, at = 0;
      for (let s = 0; s < T; s++) { const m = v[j][s] * e[s]; s0 += m; s1 += m * t[s]; s2 += m * t[s] * t[s]; a += S[j][s]; at += S[j][s] * t[s]; }
      if (!(s0 > 0) || !(a > 0)) continue;
      U += at - a * s1 / s0;
      H += a * (s2 / s0 - (s1 / s0) ** 2);
    }
    if (!(H > 0)) return 0;
    const step = Math.max(-0.5, Math.min(0.5, U / H));
    gam += step;
    if (Math.abs(step) < 1e-9) break;
  }
  return gam;
}

/**
 * Layer slopes around the common slope gc, shrunk (S199). One Fisher-scoring step per layer from gc (so a sparse layer
 * cannot diverge in the iteration): d_l = U_l / H_l; contrast to the common series' step, with its sandwich covariance V
 * over cells (card-month); moment estimate tau^2 = max(0, (|d|^2 - tr V) / K); d* = tau^2 (tau^2 I + V)^-1 d
 * (empirical Bayes for near-parallel slopes: Morris 1983; Robert & Saleh 1991). No hand-set number.
 */
function layerSlopes(layerS, commonS, v, gc, shrink) {
  const J = v.length, T = v[0].length, e = Array.from({ length: T }, (_, s) => Math.exp((gc * s) / 12));
  const score = (S) => {
    let U = 0, H = 0;
    const phi = new Array(J * T).fill(0);
    for (let j = 0; j < J; j++) {
      let m0 = 0, m1 = 0, a = 0;
      for (let s = 0; s < T; s++) { m0 += v[j][s] * e[s]; m1 += v[j][s] * e[s] * (s / 12); a += S[j][s]; }
      if (!(m0 > 0) || !(a > 0)) continue;
      const tbar = m1 / m0, aj = a / m0;
      for (let s = 0; s < T; s++) {
        const m = aj * v[j][s] * e[s], dt = s / 12 - tbar;
        U += dt * S[j][s]; H += m * dt * dt; phi[j * T + s] = dt * (S[j][s] - m);
      }
    }
    return H > 0 ? { d: U / H, phi: phi.map((x) => x / H) } : null;
  };
  const c = score(commonS), per = layerS.map(score), out = layerS.map(() => gc);
  const ok = per.map((x, l) => (x && c ? l : -1)).filter((l) => l >= 0), K = ok.length;
  if (!K) return out;
  const d = ok.map((l) => per[l].d - c.d), psi = ok.map((l) => per[l].phi.map((x, i) => x - c.phi[i]));
  if (!shrink) { ok.forEach((l, k) => { out[l] = gc + d[k]; }); return out; }
  const V = psi.map((a) => psi.map((b) => { let t = 0; for (let i = 0; i < a.length; i++) t += a[i] * b[i]; return t; }));
  const tau2 = Math.max(0, (sum(d.map((x) => x * x)) - sum(V.map((r, k) => r[k]))) / K);
  if (!(tau2 > 0)) return out;
  const y = E.solve(V.map((r, a) => r.map((x, b) => x + (a === b ? tau2 : 0))), d);
  ok.forEach((l, k) => { out[l] = gc + tau2 * y[k]; });
  return out;
}

/** Multivariate Buhlmann-Straub: series[k][j][s] per unit v[j][s]. Returns per card means, W and moments. */
function mbs(series, v) {
  const Q = series.length, J = v.length, T = v[0].length;
  const Jw = v.filter((row) => row.some((x) => x > 0)).length; // cards with any volume (a card may have no claim)
  const W = v.map(sum), xbar = v.map((row, j) => series.map((X) => { let s = 0; for (let t = 0; t < T; t++) if (row[t] > 0) s += row[t] * X[j][t]; return W[j] > 0 ? s / W[j] : 0; }));
  const S = zeros(Q);
  let df = 0;
  for (let j = 0; j < J; j++) {
    let n = 0;
    for (let t = 0; t < T; t++) if (v[j][t] > 0) {
      n++;
      for (let a = 0; a < Q; a++) for (let b = 0; b < Q; b++) S[a][b] += v[j][t] * (series[a][j][t] - xbar[j][a]) * (series[b][j][t] - xbar[j][b]);
    }
    df += Math.max(0, n - 1);
  }
  const Wt = sum(W), mean = series.map((_, a) => sum(W.map((x, j) => x * xbar[j][a])) / Wt), den = Wt - sum(W.map((x) => x * x)) / Wt;
  const Lam = zeros(Q);
  for (let a = 0; a < Q; a++) for (let b = 0; b < Q; b++) {
    S[a][b] /= df;
    let s = 0;
    for (let j = 0; j < J; j++) s += W[j] * (xbar[j][a] - mean[a]) * (xbar[j][b] - mean[b]);
    Lam[a][b] = (s - (Jw - 1) * S[a][b]) / den;
  }
  return { xbar, W, S, Lam, mean };
}

/** Blended level per card and series: diagonal (each series alone) or joint matrix blend. */
function blend(series, v, joint) {
  const m = mbs(series, v), Q = series.length, J = v.length;
  if (!joint || Q === 1) {
    const per = series.map((_, a) => {
      const lam = Math.max(0, m.Lam[a][a]), s = m.S[a][a];
      const z = m.W.map((W) => (lam > 0 && W > 0 ? lam / (lam + s / W) : 0));
      const zs = sum(z), mu = zs > 0 ? sum(z.map((x, j) => x * m.xbar[j][a])) / zs : m.mean[a];
      return z.map((x, j) => mu + x * (m.xbar[j][a] - mu));
    });
    return Array.from({ length: J }, (_, j) => per.map((p) => p[j]));
  }
  // PSD projection by eigenvalue clipping, then Z = Lam (Lam + S/W)^-1
  const Lam = clip(m.Lam), ridge = 1e-10 * Math.max(1e-300, ...m.S.map((r, a) => r[a]));
  const Ws = sum(m.W), mu = m.mean;
  return m.W.map((W, j) => {
    if (!(W > 0)) return mu.slice();
    const A = Lam.map((r, a) => r.map((x, b) => x + m.S[a][b] / W + (a === b ? ridge : 0)));
    const y = E.solve(A, m.xbar[j].map((x, a) => x - mu[a]));
    return Lam.map((r, a) => mu[a] + sum(r.map((x, b) => x * y[b])));
  });
}

function clip(M) { // Jacobi eigen-decomposition, negative eigenvalues to 0
  const n = M.length, A = M.map((r) => r.slice()), V = M.map((_, i) => M.map((__, j) => +(i === j)));
  for (let sw = 0; sw < 50; sw++) for (let p = 0; p < n; p++) for (let q = p + 1; q < n; q++) {
    if (Math.abs(A[p][q]) < 1e-300) continue;
    const th = (A[q][q] - A[p][p]) / (2 * A[p][q]), t = Math.sign(th || 1) / (Math.abs(th) + Math.sqrt(th * th + 1)), c = 1 / Math.sqrt(t * t + 1), s = t * c;
    for (let k = 0; k < n; k++) { const a = A[k][p], b = A[k][q]; A[k][p] = c * a - s * b; A[k][q] = s * a + c * b; }
    for (let k = 0; k < n; k++) { const a = A[p][k], b = A[q][k]; A[p][k] = c * a - s * b; A[q][k] = s * a + c * b; }
    for (let k = 0; k < n; k++) { const a = V[k][p], b = V[k][q]; V[k][p] = c * a - s * b; V[k][q] = s * a + c * b; }
  }
  return M.map((_, i) => M.map((__, j) => sum(M.map((___, k) => Math.max(0, A[k][k]) * V[i][k] * V[j][k]))));
}

/** One fit: flags { trend, fs, layers: 'total'|'split'|'matrix', dev }. Returns the premium per card. */
function fit(data, world, p, o, out) {
  const { J, T, w, wf } = world, keep = o.dev ? T : T - LAG;
  const v = w.map((row) => row.slice(0, keep).map((x, s) => x * (o.dev ? p[s] : 1)));
  const series = (k) => data.cells.map((row) => row.slice(0, keep).map((c) => (k === 'n' ? c[0] : k === 't' ? c[3] + c[4] + c[5] : c[3 + k])));
  const amounts = o.layers === 'total' ? [series('t')] : [0, 1, 2].map((l) => series(l));
  // trend factors for next year, per series
  const factor = (g, j) => sum(wf[j].map((x, t) => x * Math.exp((g * (T + t)) / 12))) / sum(wf[j]);
  const deflate = (S, expo, g) => S.map((row, j) => row.map((x, s) => (expo[j][s] > 0 ? x / (expo[j][s] * Math.exp((g * s) / 12)) : 0)));
  if (!o.fs) {
    const common = o.trend === 1 || o.trend >= 3 ? slope(series('t'), v) : 0;
    const g = o.trend >= 3 ? layerSlopes(amounts, series('t'), v, common, o.trend === 3) : amounts.map((S) => (o.trend === 2 ? slope(S, v) : common));
    if (out) out.g = common;
    const b = blend(amounts.map((S, a) => deflate(S, v, g[a])), v, o.layers === 'matrix');
    if (out && o.layers !== 'total') out.per = b.map((row, j) => row.map((x, a) => x * factor(g[a], j)));
    return Array.from({ length: J }, (_, j) => sum(b[j].map((x, a) => x * factor(g[a], j))));
  }
  const n = series('n'), gN = o.trend ? slope(n, v) : 0;
  const freq = blend([deflate(n, v, gN)], v, false);
  const common = o.trend === 1 || o.trend >= 3 ? slope(series('t'), n) : 0;
  const g = o.trend >= 3 ? layerSlopes(amounts, series('t'), n, common, o.trend === 3) : amounts.map((S) => (o.trend === 2 ? slope(S, n) : common));
  const sev = blend(amounts.map((S, a) => deflate(S, n, g[a])), n, o.layers === 'matrix');
  if (out && o.layers !== 'total') out.per = sev.map((row, j) => row.map((x, a) => freq[j][0] * factor(gN, j) * x * factor(g[a], j)));
  return Array.from({ length: J }, (_, j) => freq[j][0] * factor(gN, j) * sum(sev[j].map((x, a) => x * factor(g[a], j))));
}

const FITS = [];
for (const trend of [0, 1, 2]) for (const fs of [0, 1]) for (const layers of ['total', 'split', 'matrix']) for (const dev of [0, 1]) if (trend < 2 || layers !== 'total') FITS.push({ trend, fs, layers, dev });
const LAYER_TREND = process.argv.includes('--layer-trend');
if (LAYER_TREND) for (const trend of [3, 4]) for (const fs of [0, 1]) for (const layers of ['split', 'matrix']) for (const dev of [0, 1]) FITS.push({ trend, fs, layers, dev });
const idOf = (o) => `${o.trend}${o.fs}${o.layers[0]}${o.dev}`;

// ---------------------------------------------------------------- run one world

function run(q) {
  const world = makeWorld(q), N = q.N, orc = oracle(world, VIEWS), { J, T } = world;
  const th = orc.map((o) => o.m0), mse0 = sum(orc.map((o) => o.out.full.mse)) / J;
  const ceil = {};
  for (const id in VIEWS) if (id !== 'full') ceil[id] = 100 * (sum(orc.map((o) => o.out[id].mse)) / J / mse0 - 1);
  const loss = {}, gs = [];
  for (const f of FITS) loss[idOf(f)] = new Array(N);
  const orcSim = new Array(N);
  const mseL = LAYER_TREND ? [0, 1, 2].map((l) => sum(orc.map((o) => o.out.layer[l].mse)) / J) : null;
  const lossL = {}; // per layer: mean over draws and cards of the squared error / mean oracle MSE
  const r = E.rng(77 + 13 * J + q.Y + Math.round(1000 * q.gamma));
  for (let d = 0; d < N; d++) {
    const data = draw(world, r, th), p = pattern(data.tri);
    const sq = (pred) => sum(pred.map((x, j) => (x - data.mu[j]) ** 2)) / J / mse0;
    orcSim[d] = sq(orc.map((o, j) => {
      let s = o.m0; // known collective: E mu = kap
      o.rows.forEach((row, i) => { const c = row[0], x = data.cells[j][(c / 6) | 0][c % 6]; s += o.out.full.b[i] * (x - o.mean[c]); });
      return s;
    }));
    for (const f of FITS) {
      const out = {};
      loss[idOf(f)][d] = sq(fit(data, world, p, f, out));
      if (LAYER_TREND && f.layers !== 'total') {
        const a = lossL[idOf(f)] || (lossL[idOf(f)] = [0, 0, 0]);
        for (let l = 0; l < 3; l++) a[l] += sum(out.per.map((row, j) => (row[l] - data.muL[j][l]) ** 2)) / J / mseL[l] / N;
      }
      if (idOf(f) === '10t1') gs.push(out.g);
    }
  }
  const g = L.meanSE(gs), sd = g.se * Math.sqrt(N);
  return { q, mse0, ceil, loss, lossL, orcSim: L.meanSE(orcSim), ghat: { m: g.m, sd } };
}

// ---------------------------------------------------------------- design and report

const base = { gamma: 0.05, cvF: 0.25, cvS: 0.25, claims: 20, spread: 1.0 };
const worlds = [];
const J_ = [5, 20, 80], Y_ = [2, 3, 5];
const SCEN = [
  ['g0', { gamma: 0 }], ['g1', { gamma: 0.01 }], ['g2', { gamma: 0.02 }], ['base', {}], ['g10', { gamma: 0.10 }],
  ['small', { claims: 2 }], ['sevsame', { cvS: 0.05 }], ['sevspread', { cvS: 0.5 }],
];
if (require.main === module) main();
function main() {
const draws = L.args({ N: 200 });
for (const [name, over] of SCEN) for (const J of J_) for (const Y of Y_) worlds.push(Object.assign({}, base, over, { name, J, Y, N: draws.N }));

L.mapWorlds(__filename, worlds, run, draws.jobs, (q) => q.J * q.Y * q.claims).then((res) => (LAYER_TREND ? reportLayerTrend(res) : report(res)));
}

function report(res) {
  const pct = (a) => 100 * (sum(a) / a.length - 1);
  const med = (a) => { const b = a.slice().sort((x, y) => x - y), n = b.length; return (b[(n - 1) >> 1] + b[n >> 1]) / 2; };
  const gain = (r, without, with_) => L.paired(r.loss[without], r.loss[with_]); // MSE removed by the feature, units of oracle MSE
  const show = (g) => `${(100 * g.m).toFixed(0)}±${(200 * g.se).toFixed(0)}`.padStart(10);
  console.log(`combine-features: draws=${res[0].q.N} per world; loss = % above the oracle's exact MSE (card mean of (fit - mu)^2)`);
  console.log('fit id = trend(0 none, 1 common, 2 per layer) fs(0/1) layers(t/s/m) dev(0/1)\n');
  console.log('## Exact ceilings: % above the full oracle when only these statistics are read (known moments)');
  console.log('world      J  Y | ' + Object.keys(res[0].ceil).join('  ') + ' | oracle simulated/exact');
  for (const r of res) console.log(`${r.q.name.padEnd(10)}${String(r.q.J).padStart(2)} ${r.q.Y} | ${Object.values(r.ceil).map((x) => x.toFixed(1).padStart(6)).join(' ')} | ${r.orcSim.m.toFixed(2)}±${(2 * r.orcSim.se).toFixed(2)}`);
  console.log('\n## Fitted loss (%). Base 00t0 = BS on totals, developed months only; then one feature added; all; best of the 32');
  console.log('world      J  Y |  00t0 +trend    +fs +split +matrix  +dev | all-split all-matrix per-layer-trend(21s1 21m1) | best');
  for (const r of res) {
    const c = (id) => pct(r.loss[id]).toFixed(0).padStart(6);
    const best = Object.keys(r.loss).map((id) => [id, pct(r.loss[id])]).sort((a, b) => a[1] - b[1])[0];
    console.log(`${r.q.name.padEnd(10)}${String(r.q.J).padStart(2)} ${r.q.Y} |${c('00t0')}${c('10t0')}${c('01t0')}${c('00s0')}${c('00m0')}${c('00t1')} |${c('11s1')}${c('11m1')}${c('21s1')}${c('21m1')} | ${best[0]} ${best[1].toFixed(0)}`);
  }
  console.log('\n## Gain of adding each feature to the others (MSE removed, % of oracle MSE, paired ±2SE; negative = it costs)');
  console.log('others: trend = common, fs on, layers matrix, dev on; "per layer" = per-layer minus common trend in that fit');
  console.log('world      J  Y |      trend        fs  layers(m-t)  matrix-split       dev  per-layer | gamma/sd(ghat)');
  for (const r of res) {
    console.log(`${r.q.name.padEnd(10)}${String(r.q.J).padStart(2)} ${r.q.Y} |${show(gain(r, '01m1', '11m1'))}${show(gain(r, '10m1', '11m1'))}${show(gain(r, '11t1', '11m1'))}${show(gain(r, '11s1', '11m1'))}${show(gain(r, '11m0', '11m1'))}${show(gain(r, '11m1', '21m1'))} | ${(r.q.gamma / r.ghat.sd).toFixed(1)} (mean ghat ${r.ghat.m.toFixed(3)}, sd ${r.ghat.sd.toFixed(3)})`);
  }
  console.log('\n## The trend rule: does the common trend pay exactly when gamma/sd(ghat) > 1? (all 16 pairs 0xxx -> 1xxx per world)');
  let n = 0, agree = 0;
  const bins = [[0, 0.5], [0.5, 1], [1, 2], [2, 4], [4, Infinity]];
  const tally = bins.map(() => []);
  for (const r of res) {
    const s = r.q.gamma / r.ghat.sd;
    for (const id of Object.keys(r.loss)) if (id[0] === '0') {
      const g = gain(r, id, '1' + id.slice(1));
      tally[bins.findIndex(([a, b]) => s >= a && s < b)].push(g.m > 0 ? 1 : 0);
      n++; if ((g.m > 0) === (s > 1)) agree++;
    }
  }
  bins.forEach(([a, b], i) => console.log(`gamma/sd in [${a}, ${b}): trend pays in ${sum(tally[i])} of ${tally[i].length}`));
  console.log(`rule "add the trend iff gamma/sd > 1" agrees in ${agree} of ${n}`);
  console.log('\n## Each feature over all worlds: share of (world, other-feature setting) pairs where adding it pays, by J');
  const PAIRS = {
    trend: (id) => id[0] === '0' && ['1' + id.slice(1)], fs: (id) => id[1] === '0' && [id[0] + '1' + id.slice(2)],
    'split vs total': (id) => id[2] === 't' && id[0] < '2' && [id.slice(0, 2) + 's' + id[3]], 'matrix vs split': (id) => id[2] === 's' && [id.slice(0, 2) + 'm' + id[3]],
    dev: (id) => id[3] === '0' && [id.slice(0, 3) + '1'],
  };
  for (const [name, to] of Object.entries(PAIRS)) {
    const line = J_.map((J) => {
      const g = [];
      for (const r of res) if (r.q.J === J) for (const id of Object.keys(r.loss)) { const t = to(id); if (t) g.push(gain(r, id, t[0])); }
      return `J=${J}: pays ${(100 * g.filter((x) => x.m > 2 * x.se).length / g.length).toFixed(0)}%, costs ${(100 * g.filter((x) => x.m < -2 * x.se).length / g.length).toFixed(0)}%, median gain ${(100 * med(g.map((x) => x.m))).toFixed(0)}`;
    });
    console.log(name.padEnd(16) + line.join(' | '));
  }
  console.log('\n## All fits: loss (%) over all worlds, median and worst, by J');
  console.log('fit    ' + J_.map((J) => ('med J=' + J).padStart(10)).join('') + '     worst');
  for (const f of FITS) {
    const id = idOf(f), per = res.map((r) => pct(r.loss[id]));
    console.log(id.padEnd(6) + J_.map((J) => med(per.filter((_, i) => res[i].q.J === J)).toFixed(0).padStart(10)).join('') + Math.max(...per).toFixed(0).padStart(10));
  }
}

function reportLayerTrend(res) {
  const pct = (a) => 100 * (sum(a) / a.length - 1);
  const med = (a) => { const b = a.slice().sort((x, y) => x - y), n = b.length; return (b[(n - 1) >> 1] + b[n >> 1]) / 2; };
  const NAMES = { 0: 'none', 1: 'common', 2: 'per layer', 3: 'shrunk', 4: 'one-step' };
  const SETS = ['0s0', '0s1', '0m0', '0m1', '1s0', '1s1', '1m0', '1m1']; // fs, layers, dev
  console.log(`combine-features --layer-trend: draws=${res[0].q.N} per world; loss = % above the oracle's exact MSE`);
  console.log('\n## Loss (%) with fs on, layers matrix, young months on, by layer trend (trend id x1m1)');
  console.log('world      J  Y |' + [0, 1, 2, 3, 4].map((t) => NAMES[t].padStart(11)).join('') + ' | shrunk - common (±2SE, neg = better)');
  for (const r of res) {
    const g = L.paired(r.loss['31m1'], r.loss['11m1']);
    console.log(`${r.q.name.padEnd(10)}${String(r.q.J).padStart(2)} ${r.q.Y} |${[0, 1, 2, 3, 4].map((t) => { const x = pct(r.loss[t + '1m1']); return (x > 1e5 ? '>1e5' : x.toFixed(0)).padStart(11); }).join('')} | ${(100 * g.m).toFixed(1)} ± ${(200 * g.se).toFixed(1)}`);
  }
  console.log('\n## Pairs (world, fs / layers / dev): shrunk slopes against each rival; better / worse beyond 2 SE, median gain (% of oracle MSE)');
  for (const rival of [1, 2, 4, 0]) {
    const line = J_.map((J) => {
      const g = [];
      for (const r of res) if (r.q.J === J) for (const id of SETS) g.push(L.paired(r.loss[rival + id], r.loss['3' + id]));
      const n = g.length;
      return `J=${J}: better ${(100 * g.filter((x) => x.m > 2 * x.se).length / n).toFixed(0)}%, worse ${(100 * g.filter((x) => x.m < -2 * x.se).length / n).toFixed(0)}%, median ${(100 * med(g.map((x) => x.m))).toFixed(1)}`;
    });
    console.log(`vs ${NAMES[rival].padEnd(10)}` + line.join(' | '));
  }
  console.log('\n## Median and worst loss (%) over all worlds and fs / layers / dev settings with young months');
  for (const t of [0, 1, 2, 3, 4]) {
    const all = (J) => res.filter((r) => r.q.J === J).flatMap((r) => ['0s1', '0m1', '1s1', '1m1'].map((id) => pct(r.loss[t + id])));
    console.log(NAMES[t].padEnd(10) + J_.map((J) => `J=${J}: median ${med(all(J)).toFixed(0)}, worst ${Math.max(...all(J)).toExponential(1)}`).join(' | '));
  }
  console.log('\n## One layer as the target (fs on, matrix, young months on): median loss (%) over worlds with gamma > 0, by J');
  console.log('layer        J |' + [0, 1, 2, 3, 4].map((t) => NAMES[t].padStart(11)).join(''));
  const LN = ['bottom 0-2', 'middle 2-8', 'top 8+'];
  for (let l = 0; l < 3; l++) for (const J of J_) {
    const rs = res.filter((r) => r.q.J === J && r.q.gamma > 0);
    console.log(`${LN[l].padEnd(11)}${String(J).padStart(3)} |${[0, 1, 2, 3, 4].map((t) => { const x = med(rs.map((r) => 100 * (r.lossL[t + '1m1'][l] - 1))); return (x > 1e5 ? '>1e5' : x.toFixed(0)).padStart(11); }).join('')}`);
  }
  console.log('\n## One layer as the target, J = 80: none / common / shrunk / per layer (%), by world');
  for (const r of res) if (r.q.J === 80) console.log(`${r.q.name.padEnd(10)}Y=${r.q.Y} | ` + [0, 1, 2].map((l) => `${LN[l]}: ` + [0, 1, 3, 2].map((t) => (100 * (r.lossL[t + '1m1'][l] - 1)).toFixed(0)).join(' / ')).join(' | '));
}

module.exports = { D, F, THETA, ALPHA, CUTS, makeWorld, pattern, slope, mbs, fit };
