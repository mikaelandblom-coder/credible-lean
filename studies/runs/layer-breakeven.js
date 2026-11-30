// S105: when does the fitted matrix blend beat split for layer slices? (Finding 63)
// World: J cohorts, T years, one volume v (policies) per cell. Claim count Poisson(v·f·θⱼ), θⱼ ~ Gamma(mean 1,
// CV cθ) (frequency level, shared by the layers), sizes lognormal(mean m, σ_ln) times a per-layer severity level
// (independent across layers, CV cs); layer slices [0, d₁], (d₁, d₂], (d₂, ∞) of each claim. Per-policy pure premium
// per layer Xⱼₜ = Σ_claims g(Y)/v. Exact moments (cell level, per policy): S = f·E[g gᵀ] (Finding 53: Poisson count,
// layer slices overlap, so S is not diagonal), Λ = cθ²·f²·m mᵀ + diag(cs²·f²·mₚ²) (approximately; computed by
// Monte Carlo from many cohorts below). Cohort-mean noise S̄ = S/(vT); G = Λ + S̄.
// Fits (balanced): Ŝ pooled within (df J(T − 1), estimates the cell noise S/v), B = sample covariance of cohort
// means (df J − 1), Λ̂ = B − Ŝ/T
// (Λ̂ projected to PSD as in practice). Matrix Ẑ = Λ̂(Λ̂ + Ŝ/T)⁻¹, split diag(λ̂ₚ/(λ̂ₚ + ŝₚₚ/T)).
// Excess for the total premium a = 1: vᵀGv, v = (Ẑ − Z*)ᵀa (Layers.excess_eq), in % of the floor aᵀ(Λ − Z*Λ)a.
// Reported: split's known-moment bias β (diagonal_excess_pos), the first-order price of the matrix blend
// (integral_plugInPrice_closed, normal-theory part, κ = 0): (P + 1)q/(J − 1) + (q + tr(G⁻¹S̄)aᵀS̄a)/(J(T − 1)),
// q = (S̄a)ᵀG⁻¹(S̄a); and Monte Carlo means of both fitted excesses (R replications).
// Run: node studies/runs/layer-breakeven.js [R=2000]
'use strict';
const R = +(process.argv[2] || 2000);
let seed = 105; // mulberry32
const rnd = () => { seed = (seed + 0x6D2B79F5) | 0; let t = Math.imul(seed ^ (seed >>> 15), 1 | seed);
  t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return (((t ^ (t >>> 14)) >>> 0) + 0.5) / 4294967296; };
const nrm = () => Math.sqrt(-2 * Math.log(rnd())) * Math.cos(2 * Math.PI * rnd());
const gam = (k) => { // Marsaglia–Tsang, k ≥ 1 via boost
  if (k < 1) return gam(k + 1) * Math.pow(rnd(), 1 / k);
  const d = k - 1 / 3, c = 1 / Math.sqrt(9 * d);
  for (;;) { const x = nrm(), v = Math.pow(1 + c * x, 3); if (v > 0 && Math.log(rnd()) < 0.5 * x * x + d - d * v + d * Math.log(v)) return d * v; }
};
const pois = (l) => { if (l > 50) return Math.max(0, Math.round(l + Math.sqrt(l) * nrm())); let k = 0, p = Math.exp(-l), s = p; const u = rnd(); while (u > s) { k++; p *= l / k; s += p; } return k; };
const P = 3;
const zeros = () => Array.from({ length: P }, () => Array(P).fill(0));
const add = (A, B, c = 1) => A.map((r, i) => r.map((x, k) => x + c * B[i][k]));
const scale = (A, c) => A.map((r) => r.map((x) => x * c));
const mul = (A, B) => A.map((r) => B[0].map((_, k) => r.reduce((s, x, i) => s + x * B[i][k], 0)));
const mv = (A, x) => A.map((r) => r.reduce((s, y, i) => s + y * x[i], 0));
const dot = (x, y) => x.reduce((s, a, i) => s + a * y[i], 0);
const tr = (A) => A[0].map((_, i) => A.map((r) => r[i]));
function inv(A) { const n = A.length, M = A.map((r, i) => [...r, ...Array.from({ length: n }, (_, k) => (i === k ? 1 : 0))]);
  for (let c = 0; c < n; c++) { let p = c; for (let r = c + 1; r < n; r++) if (Math.abs(M[r][c]) > Math.abs(M[p][c])) p = r;
    [M[c], M[p]] = [M[p], M[c]]; const d = M[c][c]; for (let k = 0; k < 2 * n; k++) M[c][k] /= d;
    for (let r = 0; r < n; r++) if (r !== c) { const f = M[r][c]; for (let k = 0; k < 2 * n; k++) M[r][k] -= f * M[c][k]; } }
  return M.map((r) => r.slice(n)); }
function jacobi(A) { const n = A.length; let a = A.map((r) => [...r]); let V = Array.from({ length: n }, (_, i) => Array.from({ length: n }, (_, k) => (i === k ? 1 : 0)));
  for (let sw = 0; sw < 50; sw++) for (let p = 0; p < n; p++) for (let q = p + 1; q < n; q++) { if (Math.abs(a[p][q]) < 1e-300) continue;
    const th = (a[q][q] - a[p][p]) / (2 * a[p][q]), t = Math.sign(th || 1) / (Math.abs(th) + Math.sqrt(th * th + 1)), c = 1 / Math.sqrt(t * t + 1), s = t * c;
    for (let k = 0; k < n; k++) { const x = a[k][p], y = a[k][q]; a[k][p] = c * x - s * y; a[k][q] = s * x + c * y; }
    for (let k = 0; k < n; k++) { const x = a[p][k], y = a[q][k]; a[p][k] = c * x - s * y; a[q][k] = s * x + c * y; }
    for (let k = 0; k < n; k++) { const x = V[k][p], y = V[k][q]; V[k][p] = c * x - s * y; V[k][q] = s * x + c * y; } }
  return { val: a.map((r, i) => r[i]), V }; }
const psd = (A) => { const { val, V } = jacobi(A); return V.map((r, i) => V.map((s, k) => val.reduce((acc, l, m) => acc + Math.max(l, 0) * r[m] * s[m], 0))); };

// world
const f = 0.1, mean = 10000, sl = 1.5, mu = Math.log(mean) - sl * sl / 2, d = [25000, 100000];
const g = (y) => [Math.min(y, d[0]), Math.min(Math.max(y - d[0], 0), d[1] - d[0]), Math.max(y - d[1], 0)];
const cth = 0.3, cs = 0.15;
// exact claim moments by numerical integration over the lognormal
const Eg = Array(P).fill(0), Egg = zeros();
{ const N = 200000; for (let i = 0; i < N; i++) { const z = -8 + 16 * (i + 0.5) / N, w = Math.exp(-z * z / 2) / Math.sqrt(2 * Math.PI) * 16 / N, y = Math.exp(mu + sl * z), gy = g(y);
  for (let p = 0; p < P; p++) { Eg[p] += w * gy[p]; for (let q = 0; q < P; q++) Egg[p][q] += w * gy[p] * gy[q]; } } }
// per-policy, per-year cell: severity level sₚ (mean 1, CV cs) multiplies layer p; frequency level θ
// Λ = Cov(θ f sₚ Egₚ) = f² Egₚ Eg_q (E[θ²]E[sₚs_q] − 1)
const Lam = Eg.map((a, p) => Eg.map((b, q) => f * f * a * b * ((1 + cth * cth) * (1 + (p === q ? cs * cs : 0)) - 1)));
const Scell = Egg.map((r, p) => r.map((x, q) => f * x * (1 + (p === q ? cs * cs : 0)))); // cell noise per policy, averaged over cohorts (E θ = 1)
const corr = Scell[0][1] / Math.sqrt(Scell[0][0] * Scell[1][1]);
console.log(`layer noise correlations (cell): 1-2 ${corr.toFixed(2)}, 1-3 ${(Scell[0][2] / Math.sqrt(Scell[0][0] * Scell[2][2])).toFixed(2)}, 2-3 ${(Scell[1][2] / Math.sqrt(Scell[1][1] * Scell[2][2])).toFixed(2)}`);
const a = Array(P).fill(1);
function run(J, T, v) {
  const Sb = scale(Scell, 1 / (v * T)), G = add(Lam, Sb), Gi = inv(G), Zs_ = mul(Lam, Gi);
  const floor = dot(a, mv(add(Lam, mul(Zs_, Lam), -1), a));
  const exc = (Z) => { const w = mv(tr(add(Z, Zs_, -1)), a); return dot(w, mv(G, w)); };
  const diagZ = (L, S) => L.map((r, i) => r.map((_, k) => (i === k && L[i][i] > 0 ? L[i][i] / (L[i][i] + S[i][i]) : 0)));
  const beta = exc(diagZ(Lam, Sb));
  const Sa = mv(Sb, a), q = dot(Sa, mv(Gi, Sa)), trGS = mul(Gi, Sb).reduce((s, r, i) => s + r[i], 0);
  const first = (P + 1) * q / (J - 1) + (q + trGS * dot(a, Sa)) / (J * (T - 1));
  let em = 0, es = 0, em2 = 0, es2 = 0, esR = 0, bad = 0; const eR = [];
  for (let r = 0; r < R; r++) {
    const X = [];
    for (let j = 0; j < J; j++) { const th = cth * cth * gam(1 / (cth * cth)), sv = Array.from({ length: P }, () => cs * cs * gam(1 / (cs * cs)));
      const xs = []; for (let t = 0; t < T; t++) { const n = pois(v * f * th), x = Array(P).fill(0);
        for (let c = 0; c < n; c++) { const gy = g(Math.exp(mu + sl * nrm())); for (let p = 0; p < P; p++) x[p] += sv[p] * gy[p]; }
        xs.push(x.map((y) => y / v)); } X.push(xs); }
    const m = X.map((xs) => xs[0].map((_, p) => xs.reduce((s, x) => s + x[p], 0) / T));
    let S = zeros(); for (let j = 0; j < J; j++) for (const x of X[j]) { const e = x.map((y, p) => y - m[j][p]); S = add(S, e.map((y) => e.map((z) => y * z))); }
    S = scale(S, 1 / (J * (T - 1)));
    const mb = m[0].map((_, p) => m.reduce((s, x) => s + x[p], 0) / J);
    let B = zeros(); for (const x of m) { const e = x.map((y, p) => y - mb[p]); B = add(B, e.map((y) => e.map((z) => y * z))); }
    B = scale(B, 1 / (J - 1));
    const Sbh = scale(S, 1 / T), Lr = add(B, Sbh, -1), Lh = psd(Lr);
    const xm = exc(mul(Lh, inv(add(Lh, Sbh)))), xs = exc(diagZ(Lh, Sbh));
    const xr = exc(mul(Lr, inv(add(Lr, Sbh)))), xsr = exc(diagZ(Lr.map((r, i) => r.map((y, k) => (i === k ? Math.max(y, 0) : y))), Sbh));
    if (!Number.isFinite(xm) || !Number.isFinite(xr)) { bad++; continue; }
    em += xm; es += xs; em2 += xm * xm; es2 += xs * xs; eR.push(xr); esR += xsr;
  }
  eR.sort((x, y) => x - y);
  const n = eR.length;
  const pc = (x) => (100 * x / floor).toFixed(1), se = (s, s2) => (100 * Math.sqrt(Math.max(s2 / n - (s / n) ** 2, 0) / n) / floor).toFixed(1);
  const tm = eR.slice(0, Math.floor(0.98 * n)), rawM = tm.reduce((x, y) => x + y, 0) / tm.length;
  console.log(`J=${String(J).padStart(3)} T=${T} v=${v}: split bias ${pc(beta)}, matrix first-order price ${pc(first)}; ` +
    `MC: matrix ${pc(em / n)} ± ${se(em, em2)}, split ${pc(es / n)} ± ${se(es, es2)} (PSD Λ̂); unprojected: matrix median ${pc(eR[n >> 1])}, 98%-trimmed mean ${pc(rawM)}, split ${pc(esR / n)}; J* ≈ ${(1 + (P + 1) * q / beta).toFixed(0)}${bad ? ` (${bad} singular fits dropped)` : ''}`);
}
console.log('excess over the best blend, % of its floor, total premium:');
for (const v of [200, 2000]) for (const J of [5, 10, 20, 40, 80]) run(J, 5, v);
