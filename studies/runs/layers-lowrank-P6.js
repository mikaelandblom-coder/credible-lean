// S154: does a low-rank between-cohort layer covariance pay at more layers? P = 6 (exploration; S153, Findings 59, 63, 98)
// S153 (layers-lowrank.js, P = 3): rank 1/2 gained <= ~1 point over the free fit and lost badly when a frequency or
// shape direction was missing; free has P(P+1)/2 parameters, rank r has r(2P-r+1)/2 (P = 6: 21 against 6 / 11 / 15).
// Same design with P = 6 layers whose cuts give each layer an equal share of the expected claim amount at s = 1 (so each
// layer holds 1/6 of the mean 10000; cuts differ by family), worlds scale+freq (rank 2) and +shape (rank > 2), T = 5,
// J = 10..200 nested, v = 200 and 2000, lognormal (σ = 1.5) and Lomax (α = 3).
// Methods (premium aᵀ(μ̂ + Ẑ(m_j − μ̂)), error against the true cohort mean aᵀ f θ_j h_j, exact by quadrature):
//   unsplit (scalar BS on the total, a = 1 only), split (diag), free (PSD projection), rank 1, 2, 3 (whitened by Ŝ̄ = Ŝ/(vT),
//   truncated, unwhitened: S153's "W"), rule = rank chosen by the data (no hyperparameter): keep the eigenvalues of
//   Ŝ̄^-½ (B − Ŝ/T) Ŝ̄^-½ above the Marchenko–Pastur noise edge (1 + √(P/J))² − 1 (this is the largest eigenvalue of
//   a pure-noise whitened sample covariance minus the identity that was subtracted); at least rank 1. Oracle: Ẑ = Λ(Λ + S̄)⁻¹
//   with the true Λ and the cohort-average noise. All share μ̂ and the same draws.
// Run: node studies/runs/layers-lowrank-P6.js [R=300]
'use strict';
const E = require('../../app/engine.js');
const L = require('../../app/layers.js');
const R = +(process.argv[2] || 300);
const P = 6, T = 5, f = 0.1, m0 = 10000;
let cuts = [];
const Js = [10, 15, 20, 30, 40, 60, 80, 120, 200];
const g = (y) => { const o = []; for (let k = 0; k < P; k++) { const lo = k ? cuts[k - 1] : 0; o.push(k < P - 1 ? Math.min(Math.max(y - lo, 0), cuts[k] - lo) : Math.max(y - lo, 0)); } return o; };
const sum = (a) => a.reduce((s, x) => s + x, 0);
const zeros = () => Array.from({ length: P }, () => new Array(P).fill(0));
const mul = (A, B) => A.map((r) => B[0].map((_, k) => sum(r.map((x, i) => x * B[i][k]))));
const add = (A, B, c = 1) => A.map((r, i) => r.map((x, k) => x + c * B[i][k]));
const mv = (A, x) => A.map((r) => sum(r.map((y, i) => y * x[i])));
const inv = (A) => { const n = A.length, M = A.map((r, i) => [...r, ...Array.from({ length: n }, (_, k) => (i === k ? 1 : 0))]);
  for (let c = 0; c < n; c++) { let p = c; for (let r = c + 1; r < n; r++) if (Math.abs(M[r][c]) > Math.abs(M[p][c])) p = r;
    [M[c], M[p]] = [M[p], M[c]]; const d = M[c][c]; for (let k = 0; k < 2 * n; k++) M[c][k] /= d;
    for (let r = 0; r < n; r++) if (r !== c) { const q = M[r][c]; for (let k = 0; k < 2 * n; k++) M[r][k] -= q * M[c][k]; } }
  return M.map((r) => r.slice(n)); };
const sym = (A) => A.map((r, i) => r.map((_, k) => (A[i][k] + A[k][i]) / 2));
// eigen-decomposition, descending: [{val, vec}]
const eig = (A) => { const { values, vectors } = E.eigenSym(sym(A)); return values.map((x, k) => ({ val: x, vec: vectors[k] })).sort((a, b) => b.val - a.val); };
const fromEig = (es, fn) => { const M = zeros(); es.forEach((e, k) => { const w = fn(e.val, k); if (w) for (let i = 0; i < P; i++) for (let j = 0; j < P; j++) M[i][j] += w * e.vec[i] * e.vec[j]; }); return M; };
const rankK = (A, k) => fromEig(eig(A), (v, i) => (i < k && v > 0 ? v : 0)); // Frobenius-best rank-k PSD part
function rankKW(A, Sb, k) { // whitened by S̄
  const es = eig(Sb), isq = fromEig(es, (v) => 1 / Math.sqrt(v)), sq = fromEig(es, (v) => Math.sqrt(v));
  return mul(sq, mul(rankK(mul(isq, mul(A, isq)), k), sq)); }

// ---- severity families: cohort parameters -> layer means h and cross moments by quadrature on x = ln y
const X0 = -5, X1 = 37;
function grid(N) { const dx = (X1 - X0) / N, x = [], y = [], gy = [];
  for (let i = 0; i < N; i++) { x.push(X0 + (i + 0.5) * dx); y.push(Math.exp(x[i])); gy.push(g(y[i])); } return { N, dx, x, y, gy }; }
let GH, GS;
const dens = (fam, par, G) => { const w = new Float64Array(G.N);
  if (fam === 'lognormal') for (let i = 0; i < G.N; i++) { const z = (G.x[i] - par.mu) / par.sig; w[i] = Math.exp(-z * z / 2) / (par.sig * Math.sqrt(2 * Math.PI)) * G.dx; }
  else for (let i = 0; i < G.N; i++) w[i] = par.al / par.th * Math.exp(-(par.al + 1) * Math.log1p(G.y[i] / par.th)) * G.y[i] * G.dx;
  return w; };
function setup(fam) { // equal-expected-share layers at the baseline; then rebuild the grids
  cuts = new Array(P - 1).fill(1e9); GH = grid(2000); GS = null;
  const par = params(fam, 1, 0, 0), w = dens(fam, par, GH), tot = []; 
  for (let k = 0; k < P - 1; k++) { let lo = 1, hi = 1e9; for (let it = 0; it < 200; it++) { const c = Math.sqrt(lo * hi);
    let m = 0; for (let i = 0; i < GH.N; i++) m += w[i] * Math.min(GH.y[i], c); if (m < (k + 1) / P * m0) lo = c; else hi = c; } tot.push(Math.sqrt(lo * hi)); }
  cuts = tot.map((c) => Math.round(c)); GH = grid(2000); GS = grid(40000); }
function layerMean(fam, par) { const w = dens(fam, par, GH), h = new Array(P).fill(0);
  for (let i = 0; i < GH.N; i++) for (let p = 0; p < P; p++) h[p] += w[i] * GH.gy[i][p]; return h; }
function layerSecond(fam, par) { const w = dens(fam, par, GS), M = zeros();
  for (let i = 0; i < GS.N; i++) for (let p = 0; p < P; p++) for (let q = 0; q <= p; q++) M[p][q] += w[i] * GS.gy[i][p] * GS.gy[i][q];
  for (let p = 0; p < P; p++) for (let q = 0; q < p; q++) M[q][p] = M[p][q]; return M; }
const clip = (x, a, b) => Math.min(b, Math.max(a, x));
// cohort parameters from the latent draws (s scale, z shape), family and shape-spread
function params(fam, s, z, tau) {
  if (fam === 'lognormal') { const sig = clip(1.5 + tau * 0.3 * z, 0.7, 2.5); return { sig, mu: Math.log(s * m0) - sig * sig / 2 }; }
  const al = clip(3 + tau * 0.6 * z, 2.4, 6); return { al, th: s * m0 * (al - 1) }; }
function claim(fam, par, r) { return fam === 'lognormal' ? Math.exp(par.mu + par.sig * r.normal()) : par.th * (Math.pow(1 - r(), -1 / par.al) - 1); }
const gam1 = (r, cv) => (cv > 0 ? r.gamma(1 / (cv * cv)) * cv * cv : 1);
const WORLDS = [ { name: 'scale+freq', cs: 0.3, cth: 0.3, tau: 0 }, { name: '+shape', cs: 0.3, cth: 0.3, tau: 1 } ];
const cohort = (fam, w, r) => { const s = gam1(r, w.cs), th = gam1(r, w.cth), z = r.normal(); return { s, th, z, par: params(fam, s, z, w.tau) }; };

// ---- truth: Λ, μ, S̄ (cell noise per policy), eigen structure, first-order check
function truth(fam, w) {
  const r = E.rng(777), NT = 10000, hs = [];
  for (let j = 0; j < NT; j++) { const c = cohort(fam, w, r); hs.push(layerMean(fam, c.par).map((x) => f * c.th * x)); }
  const mu = Array.from({ length: P }, (_, p) => p).map((p) => sum(hs.map((h) => h[p])) / NT), Lam = zeros();
  hs.forEach((h) => { for (let a = 0; a < P; a++) for (let b = 0; b < P; b++) Lam[a][b] += (h[a] - mu[a]) * (h[b] - mu[b]) / (NT - 1); });
  const S = zeros(), NS = 120; for (let j = 0; j < NS; j++) { const c = cohort(fam, w, r), M = layerSecond(fam, c.par);
    for (let a = 0; a < P; a++) for (let b = 0; b < P; b++) S[a][b] += f * c.th * M[a][b] / NS; }
  // first-order Λ ≈ f²(cθ² u uᵀ + cs² v vᵀ) with u = h(1), v = h'(1) at the baseline (s = 1, shape 0)
  const base = (s) => layerMean(fam, params(fam, s, 0, 0)), e = 1e-3, u = base(1), hp = base(1 + e), hm = base(1 - e), v = hp.map((x, k) => (x - hm[k]) / (2 * e));
  const F1 = zeros(); for (let a = 0; a < P; a++) for (let b = 0; b < P; b++) F1[a][b] = f * f * (w.cth ** 2 * u[a] * u[b] + w.cs ** 2 * v[a] * v[b]);
  const fro = (A) => Math.sqrt(sum(A.flatMap((q) => q.map((x) => x * x))));
  const es = eig(Lam), tot = sum(es.map((x) => Math.max(x.val, 0)));
  return { mu, Lam, S, eigShare: es.map((x) => x.val / tot), firstOrderErr: fro(add(F1, Lam, -1)) / fro(Lam), u, v };
}

// ---- one scenario
const methods = ['unsplit', 'split', 'free', 'rank1', 'rank2', 'rank3', 'rule', 'oracle'];
function scenario(fam, w, v) {
  setup(fam); const tr = truth(fam, w), a1 = new Array(P).fill(1), a3 = new Array(P).fill(0).map((_, k) => (k === P - 1 ? 1 : 0)), seed = 1000 + 17 * v + w.name.length * 31 + (fam === 'lognormal' ? 0 : 5);
  const r = E.rng(seed), Jmax = Js[Js.length - 1];
  const acc = {}; for (const J of Js) for (const a of ['tot', 'top']) acc[J + a] = methods.map(() => ({ s: 0, s2: 0 })), acc[J + a].oracleSq = 0;
  const rk = {}; for (const J of Js) rk[J] = [];
  const raw = {}; for (const J of Js) for (const a of ['tot', 'top']) raw[J + a] = methods.map(() => []);
  const Jstar = {}; for (const a of ['tot', 'top']) Jstar[a] = L.breakEvenMoments(tr.Lam, tr.S, new Array(40).fill(v * T), 40, T, a === 'tot' ? a1 : a3).Jstar;
  const Sbar = tr.S.map((row) => row.map((x) => x / (v * T))), Zor = mul(tr.Lam, inv(add(tr.Lam, Sbar)));
  const vv = Array.from({ length: Jmax }, () => new Array(T).fill(v));
  for (let rep = 0; rep < R; rep++) {
    const X = [], hj = [];
    for (let j = 0; j < Jmax; j++) { const c = cohort(fam, w, r); hj.push(layerMean(fam, c.par).map((x) => f * c.th * x)); const xs = [];
      for (let t = 0; t < T; t++) { const n = r.poisson(v * f * c.th), x = new Array(P).fill(0); for (let k = 0; k < n; k++) { const gy = g(claim(fam, c.par, r)); for (let p = 0; p < P; p++) x[p] += gy[p]; } xs.push(x.map((y) => y / v)); }
      X.push(xs); }
    for (const J of Js) {
      const fit = L.mbs(X.slice(0, J), vv.slice(0, J)), Sb = fit.S.map((q) => q.map((x) => x / (v * T))), Lraw = fit.LamRaw, mu = fit.mu;
      const Zof = (Lh) => mul(Lh, inv(add(Lh, Sb)));
      const es = eig(Sb), isq = fromEig(es, (x) => 1 / Math.sqrt(x)), wev = eig(mul(isq, mul(Lraw, isq))).map((e) => e.val), edge = (1 + Math.sqrt(P / J)) ** 2 - 1;
      const kRule = Math.max(1, wev.filter((x) => x > edge).length); rk[J].push(kRule);
      const Zs = { split: Lraw.map((q, i) => q.map((_, k) => (i === k ? Math.max(q[i], 0) / (Math.max(q[i], 0) + Sb[i][i]) : 0))),
        free: Zof(fit.Lam), rank1: Zof(rankKW(Lraw, Sb, 1)), rank2: Zof(rankKW(Lraw, Sb, 2)), rank3: Zof(rankKW(Lraw, Sb, 3)), rule: Zof(rankKW(Lraw, Sb, kRule)), oracle: Zor };
      for (const [an, a] of [['tot', a1], ['top', a3]]) {
        const lamA = Math.max(sum(mv(Lraw, a).map((x, i) => x * a[i])), 0), sA = sum(mv(Sb, a).map((x, i) => x * a[i])), zA = lamA / (lamA + sA);
        const errs = methods.map((mth) => { let e2 = 0;
          for (let j = 0; j < J; j++) { const d = fit.mean[j].map((x, k) => x - mu[k]);
            const pred = mth === 'unsplit' ? sum(a.map((x, k) => x * mu[k])) + zA * sum(a.map((x, k) => x * d[k])) : sum(a.map((x, k) => x * mu[k])) + sum(mv(Zs[mth], d).map((x, k) => x * a[k]));
            const err = pred - sum(a.map((x, k) => x * hj[j][k])); e2 += err * err; }
          return e2 / J; });
        errs.forEach((e, k) => { raw[J + an][k].push(e); });
      }
    }
  }
  return { tr, raw, Jstar, R, rk, cuts: cuts.slice() };
}

// ---- report
const mean = (x) => sum(x) / x.length;
function report(fam, w, v, res) {
  console.log(`\n== ${fam}, world ${w.name}, v = ${v} policies/cell (R = ${R}); cuts ${res.cuts.join('/')}; true Λ eigenvalue shares ${res.tr.eigShare.map((x) => (100 * x).toFixed(1)).join('/')} %, first-order f²(cθ²uuᵀ+cs²vvᵀ) misses ${(100 * res.tr.firstOrderErr).toFixed(0)}% of ‖Λ‖; Finding 63 J* (true moments): total ${res.Jstar.tot.toFixed(0)}, top layer ${res.Jstar.top.toFixed(0)}`);
  for (const an of ['tot', 'top']) {
    console.log(`  premium: ${an === 'tot' ? 'total (a = 1)' : 'top layer (a = e₆)'}; excess MSE over the oracle blend, % (± SE of the paired difference)`);
    console.log('   J    ' + methods.slice(0, -1).map((m) => m.padStart(13)).join('') + '  mean rule rank');
    for (const J of Js) { const rw = res.raw[J + an], orc = rw[methods.length - 1], mo = mean(orc);
      console.log(String(J).padStart(4) + '   ' + methods.slice(0, -1).map((m, k) => { if (an === 'top' && m === 'unsplit') return '-'.padStart(13);
        const d = rw[k].map((x, i) => x - orc[i]), mm = mean(d), se = Math.sqrt(sum(d.map((x) => (x - mm) ** 2)) / (d.length - 1) / d.length);
        return `${(100 * mm / mo).toFixed(1)}±${(100 * se / mo).toFixed(1)}`.padStart(13); }).join('') + '  ' + mean(res.rk[J]).toFixed(2)); }
    // crossings: smallest grid J from which the method stays below split
    const cross = (k) => { let c = null; for (let i = Js.length - 1; i >= 0; i--) { const rw = res.raw[Js[i] + an]; if (mean(rw[k]) < mean(rw[1])) c = Js[i]; else break; } return c; };
    console.log('   crossing J (method below split from here on): ' + ['free', 'rank1', 'rank2', 'rank3', 'rule'].map((m) => `${m} ${cross(methods.indexOf(m)) ?? '>200'}`).join(', '));
  }
}
const t0 = Date.now();
for (const fam of ['lognormal', 'lomax']) for (const w of WORLDS) for (const v of [200, 2000]) report(fam, w, v, scenario(fam, w, v));
console.log(`\n(${((Date.now() - t0) / 1000).toFixed(0)} s)`);
