// Purpose: numerical check of Finding 109's year-shock cross term (Lean Credibility.YearShock.crossTerm_yearShock,
// Fitting/YearShockCrossTerm.lean; formula "Year shocks" in FINDINGS.md 109). Conjecture-check of a proved statement:
// does the closed form 2·Σₗₖ (H⁻¹)ₗₖ S(Qₖ, d*, gₗ) equal the Monte Carlo 2E[AB]?
//
// World: cells yⱼₜ = μ + uⱼ + ηₜ + eⱼₜ, J = 6 cohorts, T = 4 periods, cohort levels uⱼ (variance τ²), one year shock ηₜ
// per period shared by all cohorts (variance c), noise eⱼₜ (variance s²/wⱼₜ); the three sources are independent, non-normal
// in most worlds (standardized Laplace, centred gamma(2), centred exponential, uniform), with excess kurtoses γu, γη, γe,
// so c₄u = γu τ⁴, c₄η = γη c², c₄eⱼₜ = γe (s²/wⱼₜ)². Volumes are unequal: wⱼₜ = bⱼ·exp(0.5 zₜⱼ), bⱼ = 0.4…6 (fixed).
// Parameters (c, τ², s²) = (0.5, 1, 2), μ = 2 (the mean enters nothing: QₖX = 0). Target: cohort i's level μ + uᵢ, i = the
// smallest (0) and the largest (5) cohort by volume.
// Fit (choice of the study; both symmetric with QₖX = 0, X = 1, θ̂ = H⁻¹(yᵀQₖy)ₖ, Hₖₗ = Σ Qₖ∘Vₗ, no truncation):
//   'proj'   Qₖ = P Vₖ P,  P = I − X(XᵀX)⁻¹Xᵀ  (MINQUE with identity prior weight: ordinary-least-squares residuals);
//   'minque' Qₖ = R Vₖ R,  R = K⁻¹ − K⁻¹X(XᵀK⁻¹X)⁻¹XᵀK⁻¹ at the true K  (MINQUE at the true prior: REML's first step).
// BLUP weights d* = blup K X (τ²·row i) x₀; directions gₗ = blup K X (wₗ − Vₗd*) 0, wₗ = (0, row i, 0); checked against
// a finite difference of d*(θ) below. A = d*ᵀy − θᵢ, B = Σₗ (θ̂ₗ − θₗ) gₗᵀy.
// Formula: S(Q,d,g) = c₄u Σⱼ Q[j,j](dⱼ· − [j=i])gⱼ· + c₄η Σₜ Q[t,t] d·ₜ g·ₜ + Σⱼₜ c₄eⱼₜ Qₚₚ dₚ gₚ  (p = (j,t)).
// Reported: formula (and its parts by source) against Monte Carlo 2E[AB] ± 2SE, in units of the BLUP's MSE at the true θ.
// Note: corrBS's own Σ̂ is not a Henderson fit of these three parameters, so this does not check the app's corrBS directly.
// Second parameter set, strong shocks (the shock term is small at the first): --theta=3,0.5,1.
// Run: node studies/runs/yearshock-cross.js [draws=3000000] [--theta=c,tau2,s2] [--jobs=k]   (about 2 min each)
//   (node studies/runs/yearshock-cross.js; node studies/runs/yearshock-cross.js --theta=3,0.5,1) > studies/runs/yearshock-cross.out.txt
'use strict';
const L = require('./lib.js');
const { N, jobs } = L.args({ N: 3000000 });

// ---------------------------------------------------------------- small linear algebra (arrays of rows)
const zeros = (r, c) => Array.from({ length: r }, () => new Array(c).fill(0));
const T_ = (A) => A[0].map((_, j) => A.map((r) => r[j]));
const mm = (A, B) => { const Bt = T_(B); return A.map((r) => Bt.map((c) => r.reduce((s, x, k) => s + x * c[k], 0))); };
const mv = (A, v) => A.map((r) => r.reduce((s, x, k) => s + x * v[k], 0));
const dot = (a, b) => a.reduce((s, x, k) => s + x * b[k], 0);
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

// ---------------------------------------------------------------- the design
const J = 6, T = 4, n = J * T, mu = 2;
const thArg = process.argv.slice(2).find((a) => a.startsWith('--theta='));
const theta = thArg ? thArg.slice(8).split(',').map(Number) : [0.5, 1, 2]; // (c, τ², s²)
const cell = (j, t) => j * T + t;
function mulberry32(a) { return () => { a |= 0; a = (a + 0x6d2b79f5) | 0; let t = Math.imul(a ^ (a >>> 15), 1 | a); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; }; }
const normal = (u) => Math.sqrt(-2 * Math.log(1 - u())) * Math.cos(2 * Math.PI * u());
const w = (() => { const u = mulberry32(7), b = [0.4, 0.8, 1.5, 2.5, 4, 6]; return Array.from({ length: n }, (_, p) => b[Math.floor(p / T)] * Math.exp(0.5 * normal(u))); })();
const V = [ // V₀ year shock, V₁ cohort level, V₂ cell noise
  zeros(n, n).map((r, p) => r.map((_, q) => (p % T === q % T ? 1 : 0))),
  zeros(n, n).map((r, p) => r.map((_, q) => (Math.floor(p / T) === Math.floor(q / T) ? 1 : 0))),
  zeros(n, n).map((r, p) => r.map((_, q) => (p === q ? 1 / w[p] : 0))),
];
const X = Array.from({ length: n }, () => [1]), x0 = [1];
const Kof = (th) => V[0].map((r, p) => r.map((_, q) => th[0] * V[0][p][q] + th[1] * V[1][p][q] + th[2] * V[2][p][q]));
const rowI = (i) => Array.from({ length: n }, (_, p) => (Math.floor(p / T) === i ? 1 : 0));
// blup K X ℓ x₀ (Core.blup): d = K⁻¹(ℓ + Xλ), Xᵀd = x₀
function blup(K, ell, x0v) {
  const Ki = inv(K), Xt = T_(X), a = mv(Ki, ell), M = mm(mm(Xt, Ki), X), lam = mv(inv(M), x0v.map((x, k) => x - mv(Xt, a)[k]));
  return a.map((x, p) => x + mv(Ki, X.map((r) => r[0] * lam[0]))[p]);
}
const K0 = Kof(theta), K0i = inv(K0);
const M0i = inv(mm(mm(T_(X), K0i), X));
const proj = zeros(n, n).map((r, p) => r.map((_, q) => (p === q ? 1 : 0) - 1 / n));
const R = mm(mm(mm(K0i, X), M0i), mm(T_(X), K0i)).map((r, p) => r.map((x, q) => K0i[p][q] - x));
const forms = { proj: V.map((Vk) => mm(mm(proj, Vk), proj)), minque: V.map((Vk) => mm(mm(R, Vk), R)) };
const hend = (Q) => Q.map((Qk) => V.map((Vl) => Qk.reduce((s, r, p) => s + r.reduce((t, x, q) => t + x * Vl[p][q], 0), 0))); // H[k][l]
const design = (i) => {
  const d = blup(K0, rowI(i).map((x) => theta[1] * x), x0);
  const g = [0, 1, 2].map((l) => { // gₗ = blup K X (wₗ − Vₗ d*) 0
    const wl = l === 1 ? rowI(i) : new Array(n).fill(0), Vd = mv(V[l], d);
    return blup(K0, wl.map((x, p) => x - Vd[p]), [0]);
  });
  return { d, g };
};
const tg = [0, J - 1].map((i) => ({ i, ...design(i) }));
// finite-difference check of gₗ = ∂d*/∂θₗ
const fdErr = Math.max(...tg.flatMap(({ i, d, g }) => [0, 1, 2].map((l) => {
  const h = 1e-5, tp = theta.slice(), tm = theta.slice(); tp[l] += h; tm[l] -= h;
  const dp = blup(Kof(tp), rowI(i).map((x) => tp[1] * x), x0), dm = blup(Kof(tm), rowI(i).map((x) => tm[1] * x), x0);
  return Math.max(...g[l].map((x, p) => Math.abs(x - (dp[p] - dm[p]) / (2 * h))));
})));

// ---------------------------------------------------------------- the formula
const exk = { normal: 0, laplace: 3, gamma2: 3, exp: 6, uniform: -1.2 }; // excess kurtosis of the standardized law
function formula(Q, i, d, g, world) {
  const c4u = exk[world.lu] * theta[1] ** 2, c4h = exk[world.lh] * theta[0] ** 2, c4e = (p) => exk[world.le] * (theta[2] / w[p]) ** 2;
  const H = hend(Q), Hi = inv(H);
  const S = (Qk, dd, gg) => {
    let su = 0, sh = 0, se = 0;
    for (let j = 0; j < J; j++) {
      let qjj = 0, dj = 0, gj = 0;
      for (let t = 0; t < T; t++) { dj += dd[cell(j, t)]; gj += gg[cell(j, t)]; for (let t2 = 0; t2 < T; t2++) qjj += Qk[cell(j, t)][cell(j, t2)]; }
      su += qjj * (dj - (j === i ? 1 : 0)) * gj;
    }
    for (let t = 0; t < T; t++) {
      let qtt = 0, dt = 0, gt = 0;
      for (let j = 0; j < J; j++) { dt += dd[cell(j, t)]; gt += gg[cell(j, t)]; for (let j2 = 0; j2 < J; j2++) qtt += Qk[cell(j, t)][cell(j2, t)]; }
      sh += qtt * dt * gt;
    }
    for (let p = 0; p < n; p++) se += c4e(p) * Qk[p][p] * dd[p] * gg[p];
    return [c4u * su, c4h * sh, se];
  };
  const parts = [0, 0, 0];
  for (let l = 0; l < 3; l++) for (let k = 0; k < 3; k++) { const s = S(Q[k], d, g[l]); for (let a = 0; a < 3; a++) parts[a] += 2 * Hi[l][k] * s[a]; }
  return parts; // 2E[AB] by source: levels, shocks, noise
}
const mseA = (d, i) => { const Kd = mv(K0, d); return dot(d, Kd) - 2 * theta[1] * d.reduce((s, x, p) => s + (Math.floor(p / T) === i ? x : 0), 0) + theta[1]; };

// ---------------------------------------------------------------- Monte Carlo
const gen = {
  normal: normal,
  laplace: (u) => { const x = u() - 0.5; return -Math.sign(x) * Math.log(1 - 2 * Math.abs(x)) / Math.SQRT2; },
  gamma2: (u) => (-Math.log(1 - u()) - Math.log(1 - u()) - 2) / Math.SQRT2,
  exp: (u) => -Math.log(1 - u()) - 1,
  uniform: (u) => (2 * u() - 1) * Math.sqrt(3),
};
function simulate(world, seed) {
  const Q = forms[world.fit], H = hend(Q), Hi = inv(H);
  const Qf = Q.map((Qk) => Float64Array.from(Qk.flat()));
  const Dv = tg.map(({ d }) => Float64Array.from(d)), Gv = tg.map(({ g }) => g.map((x) => Float64Array.from(x)));
  const u = mulberry32(seed), y = new Float64Array(n), sdu = Math.sqrt(theta[1]), sdh = Math.sqrt(theta[0]);
  const gu = gen[world.lu], gh = gen[world.lh], ge = gen[world.le], sde = Array.from(w, (x) => Math.sqrt(theta[2] / x));
  const lv = new Float64Array(J), sh = new Float64Array(T), q = new Float64Array(3), th = new Float64Array(3);
  const sab = [0, 0], sab2 = [0, 0], sa2 = [0, 0];
  for (let r = 0; r < N; r++) {
    for (let j = 0; j < J; j++) lv[j] = sdu * gu(u);
    for (let t = 0; t < T; t++) sh[t] = sdh * gh(u);
    for (let p = 0; p < n; p++) y[p] = mu + lv[(p / T) | 0] + sh[p % T] + sde[p] * ge(u);
    for (let k = 0; k < 3; k++) { const Qk = Qf[k]; let s = 0; for (let p = 0; p < n; p++) { let a = 0; const o = p * n; for (let c = 0; c < n; c++) a += Qk[o + c] * y[c]; s += a * y[p]; } q[k] = s; }
    for (let l = 0; l < 3; l++) th[l] = Hi[l][0] * q[0] + Hi[l][1] * q[1] + Hi[l][2] * q[2] - theta[l];
    for (let a = 0; a < 2; a++) {
      let A = -mu - lv[tg[a].i], B = 0;
      for (let p = 0; p < n; p++) A += Dv[a][p] * y[p];
      for (let l = 0; l < 3; l++) { let s = 0; const gl = Gv[a][l]; for (let p = 0; p < n; p++) s += gl[p] * y[p]; B += th[l] * s; }
      sab[a] += A * B; sab2[a] += (A * B) ** 2; sa2[a] += A * A;
    }
  }
  return tg.map(({ i, d, g }, a) => {
    const m = sab[a] / N, se = Math.sqrt((sab2[a] / N - m * m) / N), f = formula(Q, i, d, g, world);
    return { i, f, mc: 2 * m, se: 2 * se, mse: mseA(d, i), mseMC: sa2[a] / N };
  });
}

// ---------------------------------------------------------------- the worlds
const laws = [
  ['normal levels, shocks, noise', 'normal', 'normal', 'normal'],
  ['Laplace levels only', 'laplace', 'normal', 'normal'],
  ['Laplace shocks only', 'normal', 'laplace', 'normal'],
  ['Laplace noise only', 'normal', 'normal', 'laplace'],
  ['exponential shocks only (γ = 6)', 'normal', 'exp', 'normal'],
  ['all Laplace (γ = 3, symmetric)', 'laplace', 'laplace', 'laplace'],
  ['all gamma(2) (γ = 3, skewed 1.41)', 'gamma2', 'gamma2', 'gamma2'],
  ['all exponential (γ = 6, skewed 2)', 'exp', 'exp', 'exp'],
  ['exp levels, uniform shocks, gamma(2) noise', 'exp', 'uniform', 'gamma2'],
];
const worlds = [];
for (const fit of ['proj', 'minque']) laws.forEach(([name, lu, lh, le], k) => worlds.push({ name, lu, lh, le, fit, seed: 1000 + 17 * k + (fit === 'minque' ? 5 : 0) }));

L.mapWorlds(__filename, worlds, (wd) => simulate(wd, wd.seed), jobs).then((res) => {
  console.log(`Year-shock cross term, J = ${J}, T = ${T}, (c, τ², s²) = (${theta}), μ = ${mu}, draws = ${N}`);
  console.log(`volumes: cohort totals ${Array.from({ length: J }, (_, j) => w.slice(j * T, j * T + T).reduce((a, b) => a + b, 0).toFixed(1)).join(' ')}`);
  console.log(`max |gₗ − finite difference of d*(θ)| = ${fdErr.toExponential(2)}`);
  for (const fit of ['proj', 'minque']) {
    const Hm = hend(forms[fit]), Hi = inv(Hm);
    const bias = [0, 1, 2].map((k) => Forms_E(forms[fit][k]) - Hm[k].reduce((s, h, l) => s + h * theta[l], 0));
    console.log(`\nfit '${fit}': H = ${Hm.map((r) => r.map((x) => x.toFixed(3)).join(' ')).join(' | ')};  max |E yᵀQₖy − (Hθ)ₖ| = ${Math.max(...bias.map(Math.abs)).toExponential(1)}`);
    console.log('world                                         cohort | formula: levels  shocks  noise  total | MC 2E[AB] ±2SE | z     | total / BLUP MSE (formula; MC)');
    res.forEach((r, k) => {
      if (worlds[k].fit !== fit) return;
      r.forEach((x) => {
        const tot = x.f[0] + x.f[1] + x.f[2], z = (x.mc - tot) / x.se;
        console.log(`${worlds[k].name.padEnd(45)} ${String(x.i).padStart(3)}    | ${x.f.map((v) => v.toFixed(4).padStart(8)).join(' ')} ${tot.toFixed(4).padStart(8)} | ${x.mc.toFixed(4).padStart(8)} ± ${(2 * x.se).toFixed(4)} | ${z.toFixed(1).padStart(5)} | ${(100 * tot / x.mse).toFixed(2).padStart(6)}%  ${(100 * x.mc / x.mseMC).toFixed(2).padStart(6)}%`);
      });
    });
  }
});
function Forms_E(Qk) { return Qk.reduce((s, r, p) => s + r.reduce((t, x, q) => t + x * K0[p][q], 0), 0); } // E yᵀQy = tr(QK) since QX = 0
