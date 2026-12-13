// Purpose: does the year-shock plug-in's first-order cross term 2E[AB] (Finding 109, Lean
// Credibility.YearShock.crossTerm_yearShock) depend on which Henderson III / MINQUE forms fit (c, τ², s²)?
// Exact (no Monte Carlo): the formula 2·Σₗₖ (H⁻¹)ₗₖ kappaSum(Qₖ, d*, gₗ), proved for any design and any invariant forms.
//
// Henderson III depends only on the span of its forms (Core.henderson_recombine); two fits agree for every y iff
// their estimator matrices 𝒬ₗ = Σₖ (H⁻¹)ₗₖ Qₖ agree, which is what "same span" means here (the 𝒬ₗ are the dual
// basis of the span against V₀, V₁, V₂). Fits compared: 'proj' Qₖ = PVₖP (OLS residuals, the ANOVA-type fit) and
// 'minque' Qₖ = RVₖR at the true K (REML's first step from the true value).
// World: cells yⱼₜ = μ + uⱼ + ηₜ + eⱼₜ, J = 6, T = 4, (c, τ², s²) = (0.5, 1, 2) and (3, 0.5, 1). The cross term is linear in
// the sources' fourth cumulants c₄u = κ_u τ⁴, c₄η = κ_η c², c₄eⱼₜ = κ_e (s²/wⱼₜ)², so it is reported per unit excess
// kurtosis of each source (a_u, a_η, a_e; 2E[AB] = κ_u a_u + κ_η a_η + κ_e a_e), as % of the BLUP's MSE.
// Volume designs (mean volume 1 in every design, so only the spread changes):
//   'equal'        wⱼₜ = 1;
//   'cohort'       wⱼₜ = bⱼ (b = 0.4 … 6, the S164 cohort scales), constant over periods;
//   'period'       wⱼₜ = aₜ (a = 0.5, 1, 2, 4);
//   'product'      wⱼₜ = bⱼaₜ;
//   'S164'         wⱼₜ = bⱼ·exp(0.5 zⱼₜ) (S164's volumes);
//   'spread α'     wⱼₜ = bⱼ^α·exp(0.5α zⱼₜ), α = 0.25, 0.5 (milder than S164).
// Target: cohort i's level, i = 0 (smallest) and 5 (largest volume, where volumes vary by cohort).
// Run: node studies/runs/yearshock-forms.js > studies/runs/yearshock-forms.out.txt   (about 1 s)
'use strict';

const zeros = (r, c) => Array.from({ length: r }, () => new Array(c).fill(0));
const T_ = (A) => A[0].map((_, j) => A.map((r) => r[j]));
const mm = (A, B) => { const Bt = T_(B); return A.map((r) => Bt.map((c) => r.reduce((s, x, k) => s + x * c[k], 0))); };
const mv = (A, v) => A.map((r) => r.reduce((s, x, k) => s + x * v[k], 0));
const dot = (a, b) => a.reduce((s, x, k) => s + x * b[k], 0);
const fro = (A, B) => A.reduce((s, r, p) => s + r.reduce((t, x, q) => t + x * B[p][q], 0), 0);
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
  const fits = { proj: V.map((Vk) => mm(mm(P, Vk), P)), minque: V.map((Vk) => mm(mm(R, Vk), R)) };
  const est = {}; // 𝒬ₗ = Σₖ (H⁻¹)ₗₖ Qₖ
  for (const [f, Q] of Object.entries(fits)) {
    const Hi = inv(Q.map((Qk) => V.map((Vl) => fro(Qk, Vl))));
    est[f] = [0, 1, 2].map((l) => zeros(n, n).map((r, p) => r.map((_, q) => Q.reduce((s, Qk, k) => s + Hi[l][k] * Qk[p][q], 0))));
  }
  const gap = Math.max(...[0, 1, 2].map((l) => Math.max(...est.proj[l].flatMap((r, p) => r.map((x, q) => Math.abs(x - est.minque[l][p][q]))))))
    / Math.max(...est.proj.flatMap((M) => M.flatMap((r) => r.map(Math.abs))));
  const out = [];
  for (const i of [0, J - 1]) {
    const row = Array.from({ length: n }, (_, p) => (Math.floor(p / T) === i ? 1 : 0));
    const d = blup(row.map((x) => theta[1] * x), 1);
    const g = [0, 1, 2].map((l) => { const Vd = mv(V[l], d); return blup(Vd.map((x, p) => (l === 1 ? row[p] : 0) - x), 0); });
    const Kd = mv(K, d), mse = dot(d, Kd) - 2 * theta[1] * dot(d, row) + theta[1];
    // kappaSum per source with unit excess kurtosis: c₄u = τ⁴, c₄η = c², c₄eₚ = (s²/wₚ)²
    const S = (Qk, gg) => {
      let su = 0, sh = 0, se = 0;
      for (let j = 0; j < J; j++) { let qq = 0, dj = 0, gj = 0; for (let t = 0; t < T; t++) { dj += d[j * T + t]; gj += gg[j * T + t]; for (let t2 = 0; t2 < T; t2++) qq += Qk[j * T + t][j * T + t2]; } su += qq * (dj - (j === i ? 1 : 0)) * gj; }
      for (let t = 0; t < T; t++) { let qq = 0, dt = 0, gt = 0; for (let j = 0; j < J; j++) { dt += d[j * T + t]; gt += gg[j * T + t]; for (let j2 = 0; j2 < J; j2++) qq += Qk[j * T + t][j2 * T + t]; } sh += qq * dt * gt; }
      for (let p = 0; p < n; p++) se += (theta[2] / w[p]) ** 2 * Qk[p][p] * d[p] * gg[p];
      return [theta[1] ** 2 * su, theta[0] ** 2 * sh, se];
    };
    const ct = {};
    for (const f of ['proj', 'minque']) {
      const parts = [0, 0, 0];
      for (let l = 0; l < 3; l++) { const s = S(est[f][l], g[l]); for (let k = 0; k < 3; k++) parts[k] += 2 * s[k]; }
      ct[f] = parts.map((x) => (100 * x) / mse);
    }
    // Is the cross term the same for EVERY invariant unbiased fit? Iff each Fₗ (kappaSum(Q, d, gₗ) = ⟨Q, Fₗ⟩) has its
    // invariant part PFₗP in span{PVₘP}. free = max over sources and l of |PFₗP − its projection on that span| / |PFₗP|.
    const PV = V.map((Vk) => mm(mm(P, Vk), P)), G = inv(PV.map((A) => PV.map((B) => fro(A, B))));
    let free = 0;
    for (let src = 0; src < 3; src++) for (let l = 0; l < 3; l++) {
      const F = zeros(n, n), gg = g[l];
      if (src === 0) for (let j = 0; j < J; j++) { let dj = -(j === i ? 1 : 0), gj = 0; for (let t = 0; t < T; t++) { dj += d[j * T + t]; gj += gg[j * T + t]; } for (let t = 0; t < T; t++) for (let t2 = 0; t2 < T; t2++) F[j * T + t][j * T + t2] = dj * gj; }
      if (src === 1) for (let t = 0; t < T; t++) { let dt = 0, gt = 0; for (let j = 0; j < J; j++) { dt += d[j * T + t]; gt += gg[j * T + t]; } for (let j = 0; j < J; j++) for (let j2 = 0; j2 < J; j2++) F[j * T + t][j2 * T + t] = dt * gt; }
      if (src === 2) for (let p = 0; p < n; p++) F[p][p] = d[p] * gg[p];
      const PFP = mm(mm(P, F), P), nf = Math.sqrt(fro(PFP, PFP));
      if (nf < 1e-12) continue;
      const c = mv(G, PV.map((A) => fro(A, PFP)));
      const res = PFP.map((r, p) => r.map((x, q) => x - c.reduce((s, ck, k) => s + ck * PV[k][p][q], 0)));
      free = Math.max(free, Math.sqrt(fro(res, res)) / nf);
    }
    out.push({ i, ct, mse, free });
  }
  return { gap, out };
}

for (const theta of [[0.5, 1, 2], [3, 0.5, 1]]) {
  console.log(`\n(c, τ², s²) = (${theta}), J = ${J}, T = ${T}; 2E[AB] per unit excess kurtosis of each source, % of the BLUP's MSE`);
  console.log('design        span gap | cohort | proj: a_u     a_η     a_e   | minque: a_u   a_η     a_e   | all κ = 6: proj  minque | free');
  for (const [name, w] of designs) {
    const { gap, out } = analyse(w, theta);
    for (const { i, ct, free } of out) {
      const tot = (f) => (6 * (ct[f][0] + ct[f][1] + ct[f][2])).toFixed(2).padStart(7);
      console.log(`${name.padEnd(12)} ${gap.toExponential(1).padStart(8)} | ${String(i).padStart(6)} | ${ct.proj.map((x) => x.toFixed(3).padStart(7)).join(' ')} | ${ct.minque.map((x) => x.toFixed(3).padStart(7)).join(' ')} | ${tot('proj')}  ${tot('minque')} | ${free.toFixed(2)}`);
    }
  }
}
