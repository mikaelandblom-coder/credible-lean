// Purpose: does the plug-in BLUP's full first-order excess  g₃ + 2E[AB]  rank the Henderson III / MINQUE fits the
// same way in every world? (Finding 111; follows S165 / Finding 110.) Exact, no Monte Carlo.
//   g₃ = Σₗₘ Gₗₘ Cov(θ̂ₗ, θ̂ₘ),  Gₗₘ = gₗᵀK gₘ (gₗ = ∂d*/∂θₗ),  the Kackar–Harville variance term E[B²] to first order;
//   Cov(θ̂ₗ, θ̂ₘ) = 2 tr(𝒬ₗK𝒬ₘK) + Σₛ c₄ₛ (bₛᵀ𝒬ₗbₛ)(bₛᵀ𝒬ₘbₛ)   (Finding 108, Cumulants.invQuadCov_sources);
//   2E[AB] = 2 Σₗ Σₛ c₄ₛ (bₛᵀ𝒬ₗbₛ)(bₛᵀa)(bₛᵀgₗ)                   (Finding 109/110, YearShock.crossTerm_yearShock).
// Sources s: cohort levels (bₛ = cohort indicator, c₄ = κ_u τ⁴), year shocks (period indicator, κ_η c²),
// cell noise (unit vector, κ_e (s²/w)²).  𝒬ₗ = Σₖ (H⁻¹)ₗₖ Qₖ the estimator matrices.
// Fits: 'proj' (PVₖP, ANOVA type), 'minque' (RVₖR at the true K), 'biq4' (best invariant quadratic unbiased under the
// sources' kurtosis: minimizes Cov(θ̂) alone), 'opt' (minimizes g₃ + 2E[AB] over ALL invariant unbiased fits).
// 'biq4' and 'opt' are the closed form of studies/notes in FINDINGS 111: with uₗ = (bₛᵀ𝒬ₗbₛ)ₛ, Mₛₛ' = (bₛᵀRbₛ')²,
// N = 2M⁻¹ + diag c₄, Vₛₘ the source weights of Vₘ, the optimum is U = N⁻¹V(VᵀN⁻¹V)⁻¹ − (I − N⁻¹V(VᵀN⁻¹V)⁻¹Vᵀ)N⁻¹ Cₕ G⁺,
// Cₕ = (c₄ₛ hₗₛ), hₗₛ = (bₛᵀa)(bₛᵀgₗ). Its 𝒬ₗ = Σ αₗₛ R bₛbₛᵀ R, α = M⁻¹uₗ (rebuilt and checked below).
// Output: excess as % of the BLUP's MSE, at κ = 0 and at all κ = 6 (and κ_e = 6 alone), cohorts 0 and 5.
// Run: node studies/runs/yearshock-excess.js > studies/runs/yearshock-excess.out.txt   (a few s)
'use strict';

const zeros = (r, c) => Array.from({ length: r }, () => new Array(c).fill(0));
const T_ = (A) => A[0].map((_, j) => A.map((r) => r[j]));
const mm = (A, B) => { const Bt = T_(B); return A.map((r) => Bt.map((c) => r.reduce((s, x, k) => s + x * c[k], 0))); };
const mv = (A, v) => A.map((r) => r.reduce((s, x, k) => s + x * v[k], 0));
const dot = (a, b) => a.reduce((s, x, k) => s + x * b[k], 0);
const fro = (A, B) => A.reduce((s, r, p) => s + r.reduce((t, x, q) => t + x * B[p][q], 0), 0);
const add = (A, B, t = 1) => A.map((r, p) => r.map((x, q) => x + t * B[p][q]));
function inv(A) {
  const m = A.length, M = A.map((r, i) => r.concat(Array.from({ length: m }, (_, j) => (i === j ? 1 : 0))));
  for (let c = 0; c < m; c++) {
    let p = c; for (let r = c + 1; r < m; r++) if (Math.abs(M[r][c]) > Math.abs(M[p][c])) p = r;
    [M[c], M[p]] = [M[p], M[c]];
    const d = M[c][c]; for (let k = 0; k < 2 * m; k++) M[c][k] /= d;
    for (let r = 0; r < m; r++) if (r !== c) { const f = M[r][c]; if (f) for (let k = 0; k < 2 * m; k++) M[r][k] -= f * M[c][k]; }
  }
  return M.map((r) => r.slice(m));
}
// pseudo-inverse of a small symmetric psd matrix by Jacobi eigen-decomposition (G is singular in the balanced case,
// g_c = 0; a null direction of G has g = 0, hence h = 0, so dropping it loses nothing)
function pinvSym(A0) {
  const m = A0.length, A = A0.map((r) => r.slice()), Q = zeros(m, m).map((r, i) => r.map((_, j) => (i === j ? 1 : 0)));
  for (let sweep = 0; sweep < 100; sweep++) {
    let off = 0; for (let p = 0; p < m; p++) for (let q = p + 1; q < m; q++) off += A[p][q] ** 2;
    if (off < 1e-30) break;
    for (let p = 0; p < m; p++) for (let q = p + 1; q < m; q++) {
      if (Math.abs(A[p][q]) < 1e-300) continue;
      const th = (A[q][q] - A[p][p]) / (2 * A[p][q]), t = Math.sign(th || 1) / (Math.abs(th) + Math.sqrt(th * th + 1));
      const c = 1 / Math.sqrt(t * t + 1), s = t * c;
      for (let k = 0; k < m; k++) { const x = A[k][p], y = A[k][q]; A[k][p] = c * x - s * y; A[k][q] = s * x + c * y; }
      for (let k = 0; k < m; k++) { const x = A[p][k], y = A[q][k]; A[p][k] = c * x - s * y; A[q][k] = s * x + c * y; }
      for (let k = 0; k < m; k++) { const x = Q[k][p], y = Q[k][q]; Q[k][p] = c * x - s * y; Q[k][q] = s * x + c * y; }
    }
  }
  const lmax = Math.max(...A.map((r, i) => Math.abs(r[i])));
  const li = A.map((r, i) => (Math.abs(r[i]) > 1e-10 * lmax ? 1 / r[i] : 0));
  return zeros(m, m).map((r, i) => r.map((_, j) => Q[i].reduce((s, x, k) => s + x * li[k] * Q[j][k], 0)));
}
function mulberry32(a) { return () => { a |= 0; a = (a + 0x6d2b79f5) | 0; let t = Math.imul(a ^ (a >>> 15), 1 | a); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; }; }
const normal = (u) => Math.sqrt(-2 * Math.log(1 - u())) * Math.cos(2 * Math.PI * u());

const J = 6, T = 4, n = J * T;
const b = [0.4, 0.8, 1.5, 2.5, 4, 6], a = [0.5, 1, 2, 4];
const z = (() => { const u = mulberry32(7); return Array.from({ length: n }, () => normal(u)); })(); // S164's draws
const norm1 = (w) => { const m = w.reduce((s, x) => s + x, 0) / n; return w.map((x) => x / m); };
const designs = [
  ['equal', Array(n).fill(1)],
  ['cohort', Array.from({ length: n }, (_, p) => b[Math.floor(p / T)])],
  ['period', Array.from({ length: n }, (_, p) => a[p % T])],
  ['product', Array.from({ length: n }, (_, p) => b[Math.floor(p / T)] * a[p % T])],
  ['spread 0.25', Array.from({ length: n }, (_, p) => b[Math.floor(p / T)] ** 0.25 * Math.exp(0.125 * z[p]))],
  ['spread 0.5', Array.from({ length: n }, (_, p) => b[Math.floor(p / T)] ** 0.5 * Math.exp(0.25 * z[p]))],
  ['S164', Array.from({ length: n }, (_, p) => b[Math.floor(p / T)] * Math.exp(0.5 * z[p]))],
].map(([name, w]) => [name, norm1(w)]);

const kurtoses = [['κ = 0', [0, 0, 0]], ['κ_e = 6', [0, 0, 6]], ['all κ = 6', [6, 6, 6]]];

function analyse(w, theta) {
  const V = [
    zeros(n, n).map((r, p) => r.map((_, q) => (p % T === q % T ? 1 : 0))),
    zeros(n, n).map((r, p) => r.map((_, q) => (Math.floor(p / T) === Math.floor(q / T) ? 1 : 0))),
    zeros(n, n).map((r, p) => r.map((_, q) => (p === q ? 1 / w[p] : 0))),
  ];
  const K = V[0].map((r, p) => r.map((_, q) => theta[0] * V[0][p][q] + theta[1] * V[1][p][q] + theta[2] * V[2][p][q]));
  const Ki = inv(K), one = Array(n).fill(1), Ki1 = mv(Ki, one), s1 = dot(one, Ki1);
  const blup = (ell, x0) => { const a0 = mv(Ki, ell), lam = (x0 - dot(one, a0)) / s1; return a0.map((x, p) => x + lam * Ki1[p]); };
  const P = zeros(n, n).map((r, p) => r.map((_, q) => (p === q ? 1 : 0) - 1 / n));
  const R = Ki.map((r, p) => r.map((x, q) => x - Ki1[p] * Ki1[q] / s1));
  // sources: loading vector, source type (0 level, 1 shock, 2 noise), weight in V_type, base variance
  const src = [];
  for (let j = 0; j < J; j++) src.push({ bv: Array.from({ length: n }, (_, p) => (Math.floor(p / T) === j ? 1 : 0)), ty: 1, v: 1, var: theta[1], kty: 0 });
  for (let t = 0; t < T; t++) src.push({ bv: Array.from({ length: n }, (_, p) => (p % T === t ? 1 : 0)), ty: 0, v: 1, var: theta[0], kty: 1 });
  for (let p = 0; p < n; p++) src.push({ bv: Array.from({ length: n }, (_, q) => (q === p ? 1 : 0)), ty: 2, v: 1 / w[p], var: theta[2] / w[p], kty: 2 });
  const S = src.length;
  const est = (Q) => { const Hi = inv(Q.map((Qk) => V.map((Vl) => fro(Qk, Vl)))); return [0, 1, 2].map((l) => zeros(n, n).map((r, p) => r.map((_, q) => Q.reduce((s, Qk, k) => s + Hi[l][k] * Qk[p][q], 0)))); };
  const fits = { proj: est(V.map((Vk) => mm(mm(P, Vk), P))), minque: est(V.map((Vk) => mm(mm(R, Vk), R))) };
  const Rb = src.map((s) => mv(R, s.bv));
  const M = src.map((s, i) => src.map((s2, j) => dot(s.bv, Rb[j]) ** 2));
  const Mi = inv(M);
  const Vs = src.map((s) => [0, 1, 2].map((m) => (s.ty === m ? s.v : 0))); // S × 3
  const res = [];
  for (const i of [0, J - 1]) {
    const row = Array.from({ length: n }, (_, p) => (Math.floor(p / T) === i ? 1 : 0));
    const d = blup(row.map((x) => theta[1] * x), 1);
    const g = [0, 1, 2].map((l) => { const Vd = mv(V[l], d); return blup(Vd.map((x, p) => (l === 1 ? row[p] : 0) - x), 0); });
    const Kd = mv(K, d), mse = dot(d, Kd) - 2 * theta[1] * dot(d, row) + theta[1];
    const G = g.map((gl) => g.map((gm) => dot(gl, mv(K, gm))));
    const ba = src.map((s) => dot(s.bv, d) - (s.kty === 0 && s.bv[i * T] === 1 ? 1 : 0)); // bₛᵀa (target loads on uᵢ)
    const h = [0, 1, 2].map((l) => src.map((s, k) => ba[k] * dot(s.bv, g[l])));
    const byK = {};
    for (const [kname, kap] of kurtoses) {
      const c4 = src.map((s) => kap[s.kty] * s.var ** 2);
      // excess of a fit given its estimator matrices
      const excess = (E) => {
        const u = E.map((El) => src.map((s) => dot(s.bv, mv(El, s.bv))));
        const EK = E.map((El) => mm(El, K));
        let g3 = 0, ct = 0;
        for (let l = 0; l < 3; l++) for (let m = 0; m < 3; m++) {
          const cov = 2 * fro(EK[l], T_(EK[m])) + u[l].reduce((s, x, k) => s + c4[k] * x * u[m][k], 0);
          g3 += G[l][m] * cov;
        }
        for (let l = 0; l < 3; l++) ct += 2 * u[l].reduce((s, x, k) => s + c4[k] * x * h[l][k], 0);
        return [100 * g3 / mse, 100 * ct / mse];
      };
      // closed-form optimum in u-coordinates
      const N = Mi.map((r, p) => r.map((x, q) => 2 * x + (p === q ? c4[p] : 0)));
      const Ni = inv(N), NiV = mm(Ni, Vs), W = inv(mm(T_(Vs), NiV));
      const U0 = mm(NiV, W); // S × 3 : variance-optimal (BIQUE under kurtosis)
      const Ch = zeros(S, 3).map((r, k) => r.map((_, l) => c4[k] * h[l][k]));
      const Proj = add(zeros(S, S).map((r, p) => r.map((_, q) => (p === q ? 1 : 0))), mm(NiV, mm(W, T_(Vs))), -1); // I − N⁻¹V(VᵀN⁻¹V)⁻¹Vᵀ
      const U = add(U0, mm(mm(mm(Proj, Ni), Ch), pinvSym(G)), -1);
      const build = (Uc) => [0, 1, 2].map((l) => { const al = mv(Mi, Uc.map((r) => r[l])); const Ml = zeros(n, n); for (let k = 0; k < S; k++) for (let p = 0; p < n; p++) for (let q = 0; q < n; q++) Ml[p][q] += al[k] * Rb[k][p] * Rb[k][q]; return Ml; });
      const E4 = { ...fits, biq4: build(U0), opt: build(U) };
      // checks: unbiased and invariant
      let err = 0;
      for (const f of ['biq4', 'opt']) for (let l = 0; l < 3; l++) { for (let m = 0; m < 3; m++) err = Math.max(err, Math.abs(fro(E4[f][l], V[m]) - (l === m ? 1 : 0))); err = Math.max(err, ...mv(E4[f][l], one).map(Math.abs)); }
      const out = {};
      for (const f of ['proj', 'minque', 'biq4', 'opt']) out[f] = excess(E4[f]);
      // optimality check: excess(opt + tΔ) − excess(opt) ≥ 0 for random invariant model-blind Δ (⟨Δₗ, Vₘ⟩ = 0, Δₗ1 = 0)
      const rnd = mulberry32(11 + i);
      const base = out.opt[0] + out.opt[1];
      let worst = Infinity;
      for (let trial = 0; trial < 20; trial++) {
        const D = [0, 1, 2].map(() => { const Z = zeros(n, n); for (let p = 0; p < n; p++) for (let q = 0; q <= p; q++) Z[p][q] = Z[q][p] = normal(rnd); const PZP = mm(mm(P, Z), P); const c = mv(inv(V.map((A) => V.map((B) => fro(mm(mm(P, A), P), B)))), V.map((A) => fro(PZP, A))); return add(PZP, V.map((A) => mm(mm(P, A), P)).reduce((S_, A, k) => add(S_, A, c[k]), zeros(n, n)), -1); });
        const scale = 1e-3 / Math.sqrt(D.reduce((s_, A) => s_ + fro(A, A), 0)) * Math.sqrt(E4.opt.reduce((s_, A) => s_ + fro(A, A), 0));
        const pert = excess(E4.opt.map((A, l) => add(A, D[l], scale)));
        worst = Math.min(worst, pert[0] + pert[1] - base);
      }
      byK[kname] = { out, err, worst };
    }
    res.push({ i, byK });
  }
  return res;
}

// optimality spot-check (perturbation test) on one design

for (const theta of [[0.5, 1, 2], [3, 0.5, 1]]) {
  console.log(`\n(c, τ², s²) = (${theta}), J = ${J}, T = ${T}. First-order excess g₃ + 2E[AB] as % of the BLUP's MSE (g₃ / 2E[AB] in brackets)`);
  for (const [kname] of kurtoses) {
    console.log(`\n  ${kname}`);
    console.log('  design       coh |        proj            |       minque           |        biq4            |        opt             | maxerr  pert');
    for (const [name, w] of designs) {
      for (const { i, byK } of analyse(w, theta)) {
        const { out, err, worst } = byK[kname];
        const f = (x) => `${(x[0] + x[1]).toFixed(2).padStart(7)} (${x[0].toFixed(1).padStart(5)}/${x[1].toFixed(1).padStart(6)})`;
        console.log(`  ${name.padEnd(12)} ${String(i).padStart(3)} | ${f(out.proj)} | ${f(out.minque)} | ${f(out.biq4)} | ${f(out.opt)} | ${err.toExponential(0)}  ${worst >= -1e-9 ? 'min' : 'NOT ' + worst.toExponential(1)}`);
      }
    }
  }
}
