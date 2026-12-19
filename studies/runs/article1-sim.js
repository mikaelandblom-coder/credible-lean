// Purpose (S177): independent evidence that article 1's statements say what we mean (owner's review of 2026-12-16,
// paper/reviews/2026-12-16-owner-article-review.md; Lean is exact only for its formal statement). Simulate the article's
// examples FROM RAW PERIOD DATA with skewed (gamma) noise and levels, and compare the simulated MSE of each rule with the
// article's formulas.
//   E1 = §9 "A three-cohort example": τ² = 1, v = (0.25, 1, 4), ρ = 0.8.
//   E2 = Example 5.6 (z₁ = −1):       τ² = 1, v = (1, 16, 16),   ρ = 0.75.
// v_j = σ²/w_j* is the noise variance of cohort j's mean (σ² = 1, w_j* = 1/v_j, T periods of w_j*/T each).
// Two noise worlds that have the SAME K at volume factor f = 1:
//   (M2)    cell noise e_jt = (√ρ c_t + √(1−ρ) u_jt)/√w_jt, fixed correlation ρ: N = N₀/f when volumes grow by f;
//   (shock) e_jt = ξ_jt + λ_j η_t, η_t a common shock per period, λ_j = √(ρ v_j T), Var ξ_jt = (1−ρ)/w_jt: the shared part of N
//           does not shrink with volume, N_ij = λ_iλ_j/T, N_jj = ρ v_j + (1−ρ)v_j/f.
// Levels μ_j = μ + L_j, L_j centred gamma(3) with variance τ²; c_t, u_jt, ξ, η centred gamma(2) (skewness 1.41), unit variance.
// Part 1 (parameters known): blend (Thm 4.x z_j, GLS b), BLUP (Lemma 4.1), Bühlmann–Straub (z = τ²/K_jj, weights ∝ 1/K_jj, scored with
//   the true K), the blend with z₁ clipped to [0, 1] (Prop 5.7), the common shift and the best balanced correction γ* of the blend
//   (Thm 7.4, Cor 7.5; u = φ = volumes w_j*). Formulas: error ω'Kω − 2τ²ω_j + τ²; clipping adds g_j dist(z_j,[0,1])²; a correction
//   adds 2γ_jψ_j + γ_j²V (ψ_j = z_j(Kβ)_j − τ²β_j). Common random numbers: one data set feeds every rule.
// Part 2 (fitted): the estimators of Theorem 6.1 (N̂_ij, τ̂²) with damping θ and τ̂²₊ = max(τ̂², 0), the blend/BLUP on K̂θ,
//   Bühlmann–Straub with its own σ̂², τ̂², and the shift of the fitted blend; MSE against the known-parameter rule.
// Run: node studies/runs/article1-sim.js [draws=40000]   (output: article1-sim.out.txt)
'use strict';
const N_DRAWS = +(process.argv[2] || 40000), J = 3, THETA = 0.5;

// ---------------------------------------------------------------- random numbers
function rng(seed) { let s = seed >>> 0; return () => { s = (s + 0x6D2B79F5) >>> 0; let t = s; t = Math.imul(t ^ (t >>> 15), t | 1); t ^= t + Math.imul(t ^ (t >>> 7), t | 61); return ((t ^ (t >>> 14)) >>> 0) / 4294967296; }; }
const U = rng(177);
function normal() { let x; do { x = U(); } while (x === 0); return Math.sqrt(-2 * Math.log(x)) * Math.cos(2 * Math.PI * U()); }
function gamma(k) { const d = k - 1 / 3, c = 1 / Math.sqrt(9 * d); for (;;) { let x, v; do { x = normal(); v = 1 + c * x; } while (v <= 0); v = v * v * v; if (Math.log(U()) < 0.5 * x * x + d - d * v + d * Math.log(v)) return d * v; } }
const std = (k) => (gamma(k) - k) / Math.sqrt(k); // mean 0, variance 1

// ---------------------------------------------------------------- small linear algebra
const sum = (a) => a.reduce((p, q) => p + q, 0);
function inv(A) {
  const n = A.length, M = A.map((r, i) => r.concat(Array.from({ length: n }, (_, j) => (i === j ? 1 : 0))));
  for (let c = 0; c < n; c++) {
    let p = c; for (let r = c + 1; r < n; r++) if (Math.abs(M[r][c]) > Math.abs(M[p][c])) p = r;
    if (Math.abs(M[p][c]) < 1e-13) return null;
    [M[c], M[p]] = [M[p], M[c]];
    const d = M[c][c]; for (let k = 0; k < 2 * n; k++) M[c][k] /= d;
    for (let r = 0; r < n; r++) if (r !== c) { const f = M[r][c]; if (f) for (let k = 0; k < 2 * n; k++) M[r][k] -= f * M[c][k]; }
  }
  return M.map((r) => r.slice(n));
}
const mulv = (A, x) => A.map((r) => sum(r.map((a, i) => a * x[i])));
const dot = (a, b) => sum(a.map((x, i) => x * b[i]));
const quad = (K, w) => dot(w, mulv(K, w));

// ---------------------------------------------------------------- the rules from a table K (and τ²)
function rules(K, tau2) {
  const Ki = inv(K); if (!Ki) return null;
  const one = new Array(J).fill(1), Ki1 = mulv(Ki, one), s2 = 1 / sum(Ki1), b = Ki1.map((x) => x * s2);
  const out = { K, tau2, b, s2, blend: [], blup: [], bs: [], z: [], g: [] };
  const diagInv = K.map((r, j) => 1 / r[j]), dsum = sum(diagInv), bBS = diagInv.map((x) => x / dsum);
  for (let j = 0; j < J; j++) {
    const g = K[j][j] - s2, z = (1 - b[j]) * tau2 / g, e = one.map((_, i) => (i === j ? 1 : 0));
    out.z.push(z); out.g.push(g);
    out.blend.push(e.map((x, i) => z * x + (1 - z) * b[i]));
    const Kie = Ki.map((r) => r[j] * tau2), c = 1 - sum(Kie);
    out.blup.push(Kie.map((x, i) => x + c * b[i]));
    const zb = tau2 / K[j][j]; out.bs.push(e.map((x, i) => zb * x + (1 - zb) * bBS[i]));
  }
  return out;
}
const errOf = (K, tau2, w, j) => quad(K, w) - 2 * tau2 * w[j] + tau2;

// A balanced correction of the blend rates θ_j = blend_j + γ_j Δ, Δ = Σ u_j(μ̂_j − blend_j). γ* from Theorem 7.4 (φ = u), shift γ = 1/U.
function correction(R, u) {
  const Ub = sum(u), beta = [], psi = [];
  const alpha = u.map((x, j) => x * (1 - R.z[j])), as = sum(alpha);
  for (let i = 0; i < J; i++) beta.push(alpha[i] - as * R.b[i]);
  const Kb = mulv(R.K, beta), V = dot(beta, Kb);
  for (let j = 0; j < J; j++) psi.push(R.z[j] * Kb[j] - R.tau2 * beta[j]);
  const lambda = (V + dot(u, psi)) / Ub, gStar = u.map((_, j) => (lambda - psi[j]) / V); // φ = u: λ = (V + Σuψ)/U and λu_j/φ_j = λ
  return { beta, psi, V, gStar, shift: u.map(() => 1 / Ub), Ub };
}

// ---------------------------------------------------------------- worlds
const EXAMPLES = {
  E1: { name: '§9 three cohorts', v: [0.25, 1, 4], rho: 0.8, tau2: 1 },
  E2: { name: 'Example 5.6 (z1 = −1)', v: [1, 16, 16], rho: 0.75, tau2: 1 },
};
// True K of a world at volume factor f.
function trueK(ex, kind, T, f) {
  const { v, rho, tau2 } = ex, K = Array.from({ length: J }, () => new Array(J).fill(0));
  for (let i = 0; i < J; i++) for (let j = 0; j < J; j++) {
    const shared = rho * Math.sqrt(v[i] * v[j]);
    if (i !== j) K[i][j] = kind === 'M2' ? shared / f : shared;
    else K[i][j] = tau2 + (kind === 'M2' ? v[i] / f : rho * v[i] + (1 - rho) * v[i] / f);
  }
  return K;
}
// One raw data set: X[j][t] = μ + L_j + e_jt; w[j][t] cell volumes.
function drawData(ex, kind, T, f) {
  const { v, rho, tau2 } = ex, mu = 5, w = v.map((vj) => new Array(T).fill(f / vj / T)), L = v.map(() => Math.sqrt(tau2) * std(3));
  const shock = Array.from({ length: T }, () => std(2));
  const common = Array.from({ length: T }, () => std(2));
  const X = v.map((vj, j) => Array.from({ length: T }, (_, t) => {
    let e;
    if (kind === 'M2') e = (Math.sqrt(rho) * common[t] + Math.sqrt(1 - rho) * std(2)) / Math.sqrt(w[j][t]);
    else e = Math.sqrt(rho * vj * T) * shock[t] + Math.sqrt((1 - rho) / w[j][t]) * std(2);
    return mu + L[j] + e;
  }));
  return { X, w, truth: L.map((l) => mu + l), mu };
}
const cohortMeans = (X, w) => X.map((row, j) => sum(row.map((x, t) => w[j][t] * x)) / sum(w[j]));

// ---------------------------------------------------------------- the estimators of Theorem 6.1 (equal histories) and BS's own
function fitK(X, w, theta) {
  const T = X[0].length, ws = w.map(sum), wss = sum(ws), q = ws.map((x) => x / wss), mu = cohortMeans(X, w), mbar = dot(q, mu);
  const N = Array.from({ length: J }, () => new Array(J).fill(0));
  for (let i = 0; i < J; i++) for (let j = i; j < J; j++) {
    let Q = 0, S = 0;
    for (let t = 0; t < T; t++) { const r = Math.sqrt(w[i][t] * w[j][t]); Q += r * (X[i][t] - mu[i]) * (X[j][t] - mu[j]); S += r; }
    const n = T - 2, D = S + n * ws[i] * ws[j] / S;
    N[i][j] = N[j][i] = Q / D;
  }
  const h = Array.from({ length: J }, (_, j) => sum(N.map((row, i) => ((i === j ? 1 : 0) - q[i]) * row[j])));
  const tauRaw = sum(ws.map((x, j) => x * ((mu[j] - mbar) ** 2 - h[j]))) / (wss - sum(ws.map((x) => x * x)) / wss), tau2 = Math.max(tauRaw, 0);
  const K = N.map((row, i) => row.map((x, j) => (i === j ? x + tau2 : x * theta)));
  return { K, tau2, tauRaw, mu };
}
function fitBS(X, w) {
  const T = X[0].length, ws = w.map(sum), wss = sum(ws), mu = cohortMeans(X, w), mw = sum(ws.map((x, j) => x * mu[j])) / wss;
  const s2 = sum(X.map((row, j) => sum(row.map((x, t) => w[j][t] * (x - mu[j]) ** 2)))) / (J * (T - 1));
  const tau2 = Math.max((sum(ws.map((x, j) => x * (mu[j] - mw) ** 2)) - (J - 1) * s2) / (wss - sum(ws.map((x) => x * x)) / wss), 0);
  const z = ws.map((x) => (tau2 > 0 ? x / (x + s2 / tau2) : 0)), zs = sum(z), b = zs > 0 ? z.map((x) => x / zs) : ws.map((x) => x / wss);
  return z.map((zj, j) => b.map((bi, i) => (i === j ? zj : 0) + (1 - zj) * bi));
}

// ---------------------------------------------------------------- one configuration
function run(exKey, kind, f, T, nd) {
  const ex = EXAMPLES[exKey], K = trueK(ex, kind, T, f), R = rules(K, ex.tau2), u = ex.v.map((vj) => f / vj);
  const C = correction(R, u);
  // Rules as weight vectors on μ̂, per cohort; extra: clipped blend of cohort j, shift, γ* (these need Δ, built from the blend rates).
  const keys = ['blend', 'blup', 'bs', 'clip', 'shift', 'best', 'fBlend', 'fBlup', 'fBS', 'fShift'];
  const acc = {}; for (const k of keys) acc[k] = { s: new Array(J).fill(0), ss: new Array(J).fill(0) };
  let balErr = 0, fitFail = 0, bigZ = 0;
  const add = (k, j, e2) => { acc[k].s[j] += e2; acc[k].ss[j] += e2 * e2; };
  const blendRates = (Rr, mu) => Rr.blend.map((w) => dot(w, mu));
  for (let d = 0; d < nd; d++) {
    const D = drawData(ex, kind, T, f), mu = cohortMeans(D.X, D.w), br = blendRates(R, mu);
    const Delta = sum(u.map((x, j) => x * (mu[j] - br[j])));
    for (let j = 0; j < J; j++) {
      const tr = D.truth[j];
      add('blend', j, (br[j] - tr) ** 2); add('blup', j, (dot(R.blup[j], mu) - tr) ** 2); add('bs', j, (dot(R.bs[j], mu) - tr) ** 2);
      const zc = Math.min(Math.max(R.z[j], 0), 1), e = mu[j], rc = zc * e + (1 - zc) * dot(R.b, mu);
      add('clip', j, (rc - tr) ** 2);
      add('shift', j, (br[j] + C.shift[j] * Delta - tr) ** 2); add('best', j, (br[j] + C.gStar[j] * Delta - tr) ** 2);
    }
    balErr = Math.max(balErr, Math.abs(sum(u.map((x, j) => x * (br[j] + C.gStar[j] * Delta))) - sum(u.map((x, j) => x * mu[j]))));
    // fitted
    const fit = fitK(D.X, D.w, THETA), Rf = fit.K && rules(fit.K, fit.tau2), Wbs = fitBS(D.X, D.w);
    for (let j = 0; j < J; j++) add('fBS', j, (dot(Wbs[j], mu) - D.truth[j]) ** 2);
    if (!Rf || !Rf.z.every(Number.isFinite)) { fitFail++; for (let j = 0; j < J; j++) { add('fBlend', j, (dot(Wbs[j], mu) - D.truth[j]) ** 2); add('fBlup', j, (dot(Wbs[j], mu) - D.truth[j]) ** 2); add('fShift', j, (dot(Wbs[j], mu) - D.truth[j]) ** 2); } continue; }
    if (Rf.z.some((x) => Math.abs(x) > 5)) bigZ++;
    const fb = blendRates(Rf, mu), fDelta = sum(u.map((x, j) => x * (mu[j] - fb[j])));
    // the fitted blend's shift uses Σu(1 − ẑ): its imbalance Δ̂ and γ = 1/U
    for (let j = 0; j < J; j++) {
      add('fBlend', j, (fb[j] - D.truth[j]) ** 2); add('fBlup', j, (dot(Rf.blup[j], mu) - D.truth[j]) ** 2);
      add('fShift', j, (fb[j] + fDelta / C.Ub - D.truth[j]) ** 2);
    }
  }
  // formulas
  const form = {
    blend: R.blend.map((w, j) => errOf(K, ex.tau2, w, j)), blup: R.blup.map((w, j) => errOf(K, ex.tau2, w, j)), bs: R.bs.map((w, j) => errOf(K, ex.tau2, w, j)),
    clip: R.z.map((z, j) => errOf(K, ex.tau2, R.blend[j], j) + R.g[j] * Math.max(0, z - 1, -z) ** 2),
    shift: R.z.map((_, j) => errOf(K, ex.tau2, R.blend[j], j) + 2 * C.shift[j] * C.psi[j] + C.shift[j] ** 2 * C.V),
    best: R.z.map((_, j) => errOf(K, ex.tau2, R.blend[j], j) + 2 * C.gStar[j] * C.psi[j] + C.gStar[j] ** 2 * C.V),
  };
  return { ex, K, R, C, acc, form, nd, balErr, fitFail, bigZ, u };
}

const f3 = (x) => x.toFixed(3).padStart(8), f2 = (x) => x.toFixed(2).padStart(7);
function report(exKey, kind, f, T, nd) {
  const r = run(exKey, kind, f, T, nd), { acc } = r;
  const mean = (k, j) => acc[k].s[j] / nd, se = (k, j) => Math.sqrt(Math.max(acc[k].ss[j] / nd - mean(k, j) ** 2, 0) / nd);
  console.log(`\n${exKey} ${r.ex.name}, noise (${kind}), volume ×${f}, T = ${T}, ${nd} draws.  K =`);
  r.K.forEach((row) => console.log('   ' + row.map(f3).join(' ')));
  console.log('   b = (' + r.R.b.map((x) => x.toFixed(3)).join(', ') + '),  z = (' + r.R.z.map((x) => x.toFixed(3)).join(', ') + '),  ψ = (' + r.C.psi.map((x) => x.toFixed(3)).join(', ') + '),  V = ' + r.C.V.toFixed(3) + ',  γ* = (' + r.C.gStar.map((x) => x.toFixed(3)).join(', ') + ') vs 1/U = ' + (1 / r.C.Ub).toFixed(3));
  console.log('Part 1, known parameters: formula | simulated ± SE  (z = deviation in SEs)');
  let maxZ = 0;
  for (const k of ['blend', 'blup', 'bs', 'clip', 'shift', 'best']) {
    const cells = [0, 1, 2].map((j) => { const z = (mean(k, j) - r.form[k][j]) / se(k, j); maxZ = Math.max(maxZ, Math.abs(z)); return `${f3(r.form[k][j])} | ${f3(mean(k, j))} ±${se(k, j).toFixed(3)} (${z >= 0 ? '+' : '−'}${Math.abs(z).toFixed(1)})`; });
    console.log(`  ${k.padEnd(6)} ` + cells.join('   '));
  }
  console.log(`  max |z| = ${maxZ.toFixed(1)}; balance of γ* held to ${r.balErr.toExponential(1)} on every draw`);
  const tot = (k) => sum([0, 1, 2].map((j) => r.u[j] * mean(k, j))), totF = (k) => sum([0, 1, 2].map((j) => r.u[j] * r.form[k][j]));
  console.log(`  volume-weighted loss: blend ${f3(totF('blend'))}, shift ${f3(totF('shift'))} | ${f3(tot('shift'))}, best correction ${f3(totF('best'))} | ${f3(tot('best'))}; shift − best: formula ${(totF('shift') - totF('best')).toFixed(4)}, simulated ${(tot('shift') - tot('best')).toFixed(4)}`);
  console.log(`Part 2, fitted (θ = ${THETA}, τ̂² truncated at 0; ${r.fitFail} fits singular → BS used, ${r.bigZ} with some |ẑ| > 5): simulated MSE per cohort, and as ratio to the known-parameter rule`);
  for (const [k, kk] of [['fBlend', 'blend'], ['fBlup', 'blup'], ['fBS', 'bs'], ['fShift', 'shift']]) {
    console.log(`  ${k.padEnd(7)}` + [0, 1, 2].map((j) => `${f3(mean(k, j))} (×${(mean(k, j) / r.form[kk][j]).toFixed(2)})`.padStart(20)).join(''));
  }
  return maxZ;
}

const maxes = [];
for (const exKey of ['E1', 'E2']) for (const kind of ['M2', 'shock']) for (const f of [1, 4]) maxes.push(report(exKey, kind, f, 4, N_DRAWS));
console.log('\nLonger histories (T = 12), volume ×1: the fit sees more periods');
for (const exKey of ['E1', 'E2']) for (const kind of ['M2', 'shock']) report(exKey, kind, 1, 12, Math.round(N_DRAWS / 2));
console.log(`\nPart 1 over the 8 worlds × 6 rules × 3 cohorts (144 comparisons): largest |z| = ${Math.max(...maxes).toFixed(1)}`);
