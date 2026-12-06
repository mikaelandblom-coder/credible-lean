// S132. Pooled Henderson III (Finding 78 rank-one forms) against pooled MINQUE (Finding 79) on a simulated paid triangle.
// World = the pooled model of Finding 78: X_{jt} = mu_j p_t + lam_j F_t + u_j + e_{jt}, cells j + t <= N (j = accident year, t = lag),
//   F ~ AR(1) shape Gamma0(t,s) = phi^|t-s| times gamma (one factor path shared by all years, loading lam_j from exposure),
//   u_j level, Var u = tau2, e independent with Var = c + s2 / w_{jt}   (C = c I, common s2),
//   exposure e_j = 100 (1+g)^j, lam_j = e_j / 100, w_{jt} = e_j (one exposure per accident year), mu_j = 0.7 e_j,
//   pattern p_t ~ (t+1) 0.6^t on lags 0..N, sum 1. Normal noise (the estimators are distribution-free; only this simulation is not).
// Estimators of (gamma, c, s2, tau2), all Henderson III theta = H^-1 (X'Q_k X), H_kl = sum Q_k o V_l, invariant forms (Q_k D = 0, D = level x pattern):
//   (a) F78: the four rank-one forms of Factor.triForms (a cell times a within-year contrast),
//   (b) MINQUE, prior W = I on the observed cells (Factor.minqueForms: R V_k R, R = W^-1 - W^-1 D (D'W^-1 D)^-1 D'W^-1),
//   (c) MINQUE, prior W = the true table on the observed cells (an oracle: what REML iteration would approach).
// Plug-in Z-hat (Factor.benktanderZHatPool) for row j0: Z = p Cov(V,R) / ((1-p) Var R), R = seen cells of row j0, V = the future cells,
//   p = pattern share of the seen lags; Var R and Cov(V,R) read off the fitted table sum_l theta_l V_l.
// Quantities: exact normal-theory relative RMSE of each estimate (Cov(q_k,q_l) = 2 tr(Q_k S Q_l S) + 4 m'Q_k S Q_l m, symmetrized Q), Monte Carlo
// check of it, cond(H), P(Var R-hat <= 0), the sample of Z-hat, and the excess MSE of the blend at the (clipped) Z-hat over the best blend,
// in % of the best blend's MSE: excess = r ((1-p)/p)^2 (Z - Z*)^2, best = v - c^2/r (r = Var R, c = Cov(R,V), v = Var V), against BF (Z=0), CL (Z=1), Benktander (Z=p).
// Run: node studies/runs/pooled-minque.js [draws]      (default 4000; common random numbers across methods)
'use strict';
const E = require('../../app/engine.js');
const DRAWS = Number(process.argv[2]) || 4000;
const zeros = (n, m) => Array.from({ length: n }, () => new Array(m).fill(0));
const mm = (A, B) => { const n = A.length, k = B.length, m = B[0].length, C = zeros(n, m);
  for (let i = 0; i < n; i++) for (let l = 0; l < k; l++) { const a = A[i][l]; if (a !== 0) for (let j = 0; j < m; j++) C[i][j] += a * B[l][j]; } return C; };
const tr = (A) => A[0].map((_, j) => A.map((r) => r[j]));
const sub = (A, B) => A.map((r, i) => r.map((x, j) => x - B[i][j]));
const inv = (A) => { const n = A.length, cols = []; for (let j = 0; j < n; j++) cols.push(E.solve(A, A.map((_, i) => (i === j ? 1 : 0)))); return tr(cols); };
const inner = (A, B) => { let s = 0; for (let i = 0; i < A.length; i++) for (let j = 0; j < A[i].length; j++) s += A[i][j] * B[i][j]; return s; };
const quant = (a, q) => { const s = a.slice().sort((x, y) => x - y); return s[Math.min(s.length - 1, Math.floor(q * s.length))]; };
const NAMES = ['gamma', 'c', 's2', 'tau2'];

// ---- one world: returns everything for a given parameter set
function world(N, o) {
  const { g, phi, kappa } = o;
  const th = o.th || [1.5 * kappa, 0.8 * kappa, 100 * kappa, 0.5 * kappa]; // gamma, c, s2, tau2 (o.th overrides, for S133)
  const e = Array.from({ length: N + 1 }, (_, j) => 100 * (1 + g) ** j), lam = e.map((x) => x / 100), mu = e.map((x) => 0.7 * x);
  const praw = Array.from({ length: N + 1 }, (_, t) => (t + 1) * 0.6 ** t), ps = praw.reduce((a, b) => a + b, 0), p = praw.map((x) => x / ps);
  const cells = [], obs = [];
  for (let j = 0; j <= N; j++) for (let t = 0; t <= N; t++) { cells.push([j, t]); if (j + t <= N) obs.push(cells.length - 1); }
  const n = cells.length, G0 = (t, s) => phi ** Math.abs(t - s);
  const V = [0, 1, 2, 3].map(() => zeros(n, n));
  for (let a = 0; a < n; a++) for (let b = 0; b < n; b++) {
    const [j, t] = cells[a], [i, s] = cells[b];
    V[0][a][b] = lam[j] * lam[i] * G0(t, s);
    if (a === b) { V[1][a][b] = 1; V[2][a][b] = 1 / e[j]; }
    if (j === i) V[3][a][b] = 1;
  }
  const table = (th_) => V[0].map((r, a) => r.map((_, b) => th_[0] * V[0][a][b] + th_[1] * V[1][a][b] + th_[2] * V[2][a][b] + th_[3] * V[3][a][b]));
  const S = table(th), idx = (j, t) => j * (N + 1) + t;
  const m = obs.map((a) => mu[cells[a][0]] * p[cells[a][1]]);
  const sub_ = (M) => obs.map((a) => obs.map((b) => M[a][b]));
  const Vo = V.map(sub_), So = sub_(S);
  const D = obs.map((a) => Array.from({ length: N + 1 }, (_, i) => (cells[a][0] === i ? p[cells[a][1]] : 0)));
  const pos = new Map(obs.map((a, k) => [a, k]));
  // (a) triForms: rank-one on the observed index
  const rk1 = (x, y, y2) => { const Q = zeros(obs.length, obs.length); Q[pos.get(idx(...x))][pos.get(idx(...y))] = p[1]; Q[pos.get(idx(...x))][pos.get(idx(...y2))] = -p[0]; return Q; };
  const tri = [rk1([N, 0], [N - 1, 0], [N - 1, 1]), rk1([0, 2], [0, 0], [0, 1]), rk1([0, 0], [0, 0], [0, 1]), rk1([N - 1, 0], [N - 1, 0], [N - 1, 1])];
  const minque = (W) => { const Wi = inv(W), WD = mm(Wi, D), M = inv(mm(tr(D), WD)); const R = sub(Wi, mm(mm(WD, M), tr(WD)));
    return Vo.map((Vk) => mm(mm(R, Vk), R)); };
  const methods = { 'F78 rank-one': tri, 'MINQUE W=I': minque(zeros(obs.length, obs.length).map((r, i) => r.map((_, j) => (i === j ? 1 : 0)))), 'MINQUE W=true': minque(So) };
  const out = {};
  for (const [name, Q] of Object.entries(methods)) {
    const H = Q.map((Qk) => Vo.map((Vl) => inner(Qk, Vl)));
    const rn = H.map((r) => Math.hypot(...r) || 1), cn = H[0].map((_, l) => Math.hypot(...H.map((r) => r[l])) || 1), Hs = H.map((r, k) => r.map((x, l) => x / rn[k] / cn[l]));
    const HtH = mm(tr(Hs), Hs), ev = E.eigenSym(HtH).values, cond = Math.sqrt(ev[3] / Math.max(ev[0], 1e-300));
    let Hi = null; try { if (cond < 1e8) Hi = inv(H); } catch (err) { Hi = null; }
    const Qs = Q.map((A) => A.map((r, i) => r.map((x, j) => (x + A[j][i]) / 2)));
    let cov = null;
    if (Hi) { const SQ = Qs.map((A) => mm(So, A)); const C = zeros(4, 4);
      for (let k = 0; k < 4; k++) for (let l = 0; l < 4; l++) { const P = mm(SQ[k], SQ[l]); let t1 = 0; for (let i = 0; i < P.length; i++) t1 += P[i][i];
        const Qkm = Qs[k].map((r) => r.reduce((s, x, j) => s + x * m[j], 0)), Qlm = Qs[l].map((r) => r.reduce((s, x, j) => s + x * m[j], 0));
        C[k][l] = 2 * t1 + 4 * Qkm.reduce((s, x, i) => s + x * So[i].reduce((u, y, j) => u + y * Qlm[j], 0), 0); }
      cov = mm(mm(Hi, C), tr(Hi)); }
    out[name] = { Q, H, Hi, cond, cov };
  }
  return { N, th, p, m, obs, cells, V, S, So, idx, out, mu, e, lam };
}

// ---- Monte Carlo for one world
function mc(w, draws, seed) {
  const { N, th, p, obs, cells, V, S, idx, m, So } = w, no = obs.length, L = E.cholesky(So);
  const rows = [N, N - 1].map((j0) => {
    const seen = [], fut = []; for (let t = 0; t <= N; t++) (j0 + t <= N ? seen : fut).push(idx(j0, t));
    const pp = p.slice(0, seen.length).reduce((a, b) => a + b, 0);
    const sum2 = (T, A, B) => { let s = 0; for (const a of A) for (const b of B) s += T[a][b]; return s; };
    const r = sum2(S, seen, seen), c = sum2(S, seen, fut), v = sum2(S, fut, fut);
    return { j0, seen, fut, p: pp, r, c, v, zstar: pp * c / ((1 - pp) * r), best: v - c * c / r };
  });
  const res = {};
  for (const name of Object.keys(w.out)) res[name] = { th: [], rows: rows.map(() => ({ z: [], den: 0, cov: 0, ex: [] })) };
  const ex0 = rows.map((R) => ({ bf: R.r * ((1 - R.p) / R.p) ** 2 * R.zstar ** 2, cl: R.r * ((1 - R.p) / R.p) ** 2 * (1 - R.zstar) ** 2, gb: R.r * ((1 - R.p) / R.p) ** 2 * (R.p - R.zstar) ** 2 }));
  const rnd = E.rng(seed);
  for (let d = 0; d < draws; d++) {
    const zv = Array.from({ length: no }, () => rnd.normal()), X = m.map((mi, i) => { let s = mi; for (let k = 0; k <= i; k++) s += L[i][k] * zv[k]; return s; });
    for (const [name, M] of Object.entries(w.out)) {
      if (!M.Hi) continue;
      const q = M.Q.map((Q) => { let s = 0; for (let i = 0; i < no; i++) { const Xi = X[i]; if (Xi === 0) continue; for (let j = 0; j < no; j++) s += Xi * Q[i][j] * X[j]; } return s; });
      const t = M.Hi.map((r) => r.reduce((s, x, k) => s + x * q[k], 0));
      res[name].th.push(t);
      const T = (a, b) => t[0] * V[0][a][b] + t[1] * V[1][a][b] + t[2] * V[2][a][b] + t[3] * V[3][a][b];
      rows.forEach((R, ri) => {
        let r = 0, c = 0; for (const a of R.seen) { for (const b of R.seen) r += T(a, b); for (const b of R.fut) c += T(a, b); }
        const o = res[name].rows[ri]; if (r <= 0) o.den++; if (c <= 0) o.cov++;
        const z = R.p * c / ((1 - R.p) * r); o.z.push(r > 0 ? z : NaN);
        const zc = r > 0 ? Math.min(w.clipHi ?? 1, Math.max(0, z)) : 0; // a practitioner clips to [0,1]; a non-positive Var R falls back to BF
        o.ex.push(R.r * ((1 - R.p) / R.p) ** 2 * (zc - R.zstar) ** 2);
      });
    }
  }
  return { rows, res, ex0 };
}

const f2 = (x, d = 2) => (Number.isFinite(x) ? x.toFixed(d) : '  n/a');
function report(label, w, draws, seed, verbose) {
  const R = mc(w, draws, seed);
  console.log(`\n=== ${label}   (N=${w.N}, true gamma,c,s2,tau2 = ${w.th.map((x) => f2(x, 2)).join(', ')}, ${draws} draws)`);
  console.log('  estimates: relative RMSE (= sqrt var / true, exact normal theory), MC bias/true in brackets, P(est<0) in %; cond(H)');
  for (const [name, M] of Object.entries(w.out)) {
    if (!M.Hi) { console.log(`  ${name.padEnd(14)} cond(H) = ${M.cond.toExponential(1)}: singular`); continue; }
    const t = R.res[name].th, parts = NAMES.map((nm, k) => {
      const mean = t.reduce((s, x) => s + x[k], 0) / t.length, sd = Math.sqrt(t.reduce((s, x) => s + (x[k] - mean) ** 2, 0) / t.length), neg = 100 * t.filter((x) => x[k] < 0).length / t.length;
      return `${nm} ${f2(Math.sqrt(M.cov[k][k]) / w.th[k])} [${f2((mean - w.th[k]) / w.th[k])}; MCsd/exact ${f2(sd / Math.sqrt(M.cov[k][k]))}] neg ${f2(neg, 0)}%`; });
    console.log(`  ${name.padEnd(14)} cond ${M.cond.toExponential(1)} | ${parts.join(' | ')}`);
  }
  console.log('  plug-in Z-hat by row (Z* true; med, q10-q90 of Z-hat; P(Var R-hat<=0); P(Cov-hat<=0); excess MSE % of best blend, Z-hat clipped to [0,1]):');
  R.rows.forEach((Rw, ri) => {
    console.log(`   row j0=${Rw.j0}${Rw.j0 === w.N ? ' (newest, 1 cell)' : ''}: p = ${f2(Rw.p, 3)}, Z* = ${f2(Rw.zstar, 3)}; excess of BF (Z=0) ${f2(100 * R.ex0[ri].bf / Rw.best, 1)}%, CL (Z=1) ${f2(100 * R.ex0[ri].cl / Rw.best, 1)}%, Benktander (Z=p) ${f2(100 * R.ex0[ri].gb / Rw.best, 1)}%`);
    for (const name of Object.keys(w.out)) {
      if (!w.out[name].Hi) continue;
      const o = R.res[name].rows[ri], z = o.z.filter(Number.isFinite), n = o.z.length;
      console.log(`     ${name.padEnd(14)} med ${f2(quant(z, 0.5))}  q10-q90 ${f2(quant(z, 0.1))}..${f2(quant(z, 0.9))}  P(den<=0) ${f2(100 * o.den / n, 1)}%  P(cov<=0) ${f2(100 * o.cov / n, 1)}%  excess ${f2(100 * o.ex.reduce((s, x) => s + x, 0) / n / Rw.best, 1)}%`);
    }
  });
}

module.exports = { world, mc, report };
if (require.main !== module) return;
const base = { g: 0.05, phi: 0.5, kappa: 1 };
console.log('S132 pooled Henderson III (F78 rank-one forms) vs pooled MINQUE (prior I; prior = true table). Base: g = 5% exposure growth, phi = 0.5, noise scale kappa = 1.');
console.log('\n##### 1. triangle size, base world');
for (const N of [5, 6, 7, 8, 9, 10]) report(`N = ${N}`, world(N, base), DRAWS, 1000 + N);
console.log('\n##### 2. sensitivity at N = 7');
for (const kappa of [0.25, 4]) report(`noise scale kappa = ${kappa} (all four variances times kappa, means unchanged)`, world(7, { ...base, kappa }), DRAWS, 2000 + kappa);
for (const g of [0.01, 0.02, 0.15]) report(`exposure growth g = ${g}`, world(7, { ...base, g }), DRAWS, 3000 + Math.round(100 * g));
for (const phi of [0, 0.9]) report(`AR(1) phi = ${phi}`, world(7, { ...base, phi }), DRAWS, 4000 + Math.round(10 * phi));
