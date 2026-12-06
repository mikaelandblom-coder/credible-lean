// S134. Shrinking the pooled plug-in Z-hat towards the fixed Benktander weight p: Z_k = p + k (Z-hat - p), k in [0, 1].
// Same worlds and estimators as S132/S133 (studies/runs/pooled-minque.js: world; MINQUE prior W = I). Z-hat = p Cov-hat/((1-p) Var R-hat) from the fitted table.
// Excess MSE of the blend at weight Z over the best blend, in %: r ((1-p)/p)^2 E(Z - Z*)^2 / (v - c^2/r)  (clipped: Z in [0,1]; unclipped: as is).
// A non-positive Var R-hat gives Z-hat := p (no information: Benktander), so k does not matter there; the S133 convention (BF fallback) is printed once as a check at k = 1.
// Data-driven k: k1 = d^2/(d^2 + V), k2 = max(0, 1 - V/d^2) (positive-part James-Stein), d = Z-hat - p, V = delta-method variance of Z-hat from the same fit:
//   Cov(theta-hat) = H^-1 C H^-T with C_kl = 2 tr(Q_k S Q_l S) at S = fitted table (MINQUE forms satisfy Q m = 0, so no mean term; exact normal-theory; V needs normal noise
//   for its form, the estimators do not). V<0 (fitted table not PSD) is set to 0 (k = 1) and counted.
// Section 2: one REML-style step (MINQUE re-run with W = fitted table, parameters floored at 1% of the largest) on fewer draws.
// Run: node studies/runs/pooled-zhat-shrink.js [draws]   (default 4000)
'use strict';
const E = require('../../app/engine.js');
const { world } = require('./pooled-minque.js');
const DRAWS = Number(process.argv[2]) || 4000;
const zeros = (n, m) => Array.from({ length: n }, () => new Array(m).fill(0));
const mm = (A, B) => { const n = A.length, k = B.length, m = B[0].length, C = zeros(n, m);
  for (let i = 0; i < n; i++) for (let l = 0; l < k; l++) { const a = A[i][l]; if (a !== 0) for (let j = 0; j < m; j++) C[i][j] += a * B[l][j]; } return C; };
const tr = (A) => A[0].map((_, j) => A.map((r) => r[j]));
const sub = (A, B) => A.map((r, i) => r.map((x, j) => x - B[i][j]));
const inv = (A) => { const n = A.length, cols = []; for (let j = 0; j < n; j++) cols.push(E.solve(A, A.map((_, i) => (i === j ? 1 : 0)))); return tr(cols); };
const inner = (A, B) => { let s = 0; for (let i = 0; i < A.length; i++) for (let j = 0; j < A[i].length; j++) s += A[i][j] * B[i][j]; return s; };
const quant = (a, q) => { const s = a.slice().sort((x, y) => x - y); return s[Math.min(s.length - 1, Math.floor(q * s.length))]; };
const clip = (z) => Math.min(1, Math.max(0, z));
const f = (x, d = 1) => (Number.isFinite(x) ? x.toFixed(d) : 'n/a');
const KS = Array.from({ length: 21 }, (_, i) => i / 20);       // grid of k
const SHOW = [0, 0.1, 0.25, 0.5, 0.75, 1];
const clip2 = (z) => Math.min(2, Math.max(0, z));   // moderate clip [0, 2]: the unclipped mean square is dominated by rare huge Z-hat (ratio of two noisy estimates)

function prep(w) {                     // everything per world that does not depend on the draw
  const { N, p, obs, cells, V, S, idx, So } = w, M = w.out['MINQUE W=I'];
  const Vo = V.map((Vk) => obs.map((a) => obs.map((b) => Vk[a][b])));
  const QV = M.Q.map((Q) => Vo.map((Va) => mm(Q, Va)));
  const T = [0, 1, 2, 3].map((k) => [0, 1, 2, 3].map((l) => [0, 1, 2, 3].map((a) => [0, 1, 2, 3].map((b) => {
    const A = QV[k][a], B = QV[l][b]; let s = 0; for (let i = 0; i < A.length; i++) for (let j = 0; j < A.length; j++) s += A[i][j] * B[j][i]; return s; }))));
  const rows = [N, N - 1].map((j0) => {
    const seen = [], fut = []; for (let t = 0; t <= N; t++) (j0 + t <= N ? seen : fut).push(idx(j0, t));
    const pp = p.slice(0, seen.length).reduce((a, b) => a + b, 0), s2 = (T_, A, B) => { let s = 0; for (const a of A) for (const b of B) s += T_[a][b]; return s; };
    const r = s2(S, seen, seen), c = s2(S, seen, fut), v = s2(S, fut, fut);
    const ar = V.map((Va) => s2(Va, seen, seen)), ac = V.map((Va) => s2(Va, seen, fut));
    return { j0, p: pp, zstar: pp * c / ((1 - pp) * r), best: v - c * c / r, scale: r * ((1 - pp) / pp) ** 2, ar, ac };
  });
  return { T, rows, Hi: M.Hi, Q: M.Q, Vo };
}
// Z-hat and its delta-method variance for one row from theta-hat
function zhat(R, th, Hi, T) {
  const r = th.reduce((s, x, a) => s + x * R.ar[a], 0), c = th.reduce((s, x, a) => s + x * R.ac[a], 0);
  if (!(r > 0)) return { ok: false, r, c };
  const k0 = R.p / (1 - R.p), z = k0 * c / r, g = th.map((_, a) => k0 * (R.ac[a] / r - c * R.ar[a] / (r * r)));
  const C = zeros(4, 4); for (let k = 0; k < 4; k++) for (let l = 0; l < 4; l++) { let s = 0; for (let a = 0; a < 4; a++) for (let b = 0; b < 4; b++) s += th[a] * th[b] * T[k][l][a][b]; C[k][l] = 2 * s; }
  const gH = g.map((_, k) => g.reduce((s, x, a) => s + x * Hi[a][k], 0));       // g' H^-1
  let V = 0; for (let k = 0; k < 4; k++) for (let l = 0; l < 4; l++) V += gH[k] * C[k][l] * gH[l];
  return { ok: true, z, V, r, c };
}

function run(w, draws, seed, label, opts = {}) {
  const P = prep(w), { N, p, obs, m, So } = w, no = obs.length, L = E.cholesky(So), M = w.out['MINQUE W=I'];
  if (!M.Hi) { console.log(`\n=== ${label} N=${N}: singular`); return null; }
  const rnd = E.rng(seed), nv = KS.length;
  const acc = P.rows.map(() => ({ cl: new Float64Array(nv), c2: new Float64Array(nv), un: new Float64Array(nv), jsC: [0, 0], jsU: [0, 0], bf1: 0, sd: 0, sd2: 0, den: 0, vneg: 0, kh: [], Vh: [], zs: [], n: 0 }));
  for (let d = 0; d < draws; d++) {
    const zv = Array.from({ length: no }, () => rnd.normal()), X = m.map((mi, i) => { let s = mi; for (let k = 0; k <= i; k++) s += L[i][k] * zv[k]; return s; });
    const q = M.Q.map((Q) => { let s = 0; for (let i = 0; i < no; i++) { const Xi = X[i]; if (Xi === 0) continue; for (let j = 0; j < no; j++) s += Xi * Q[i][j] * X[j]; } return s; });
    const th = M.Hi.map((r) => r.reduce((s, x, k) => s + x * q[k], 0));
    P.rows.forEach((R, ri) => {
      const a = acc[ri], Z = zhat(R, th, P.Hi, P.T); a.n++;
      let z = p_(R), Vh = 0; if (Z.ok) { z = Z.z; Vh = Z.V; } else a.den++;
      const dd = z - R.p; if (Z.ok && !(Vh >= 0)) { a.vneg++; Vh = 0; }
      const sq = (x) => (x - R.zstar) ** 2;
      for (let i = 0; i < nv; i++) { const zk = R.p + KS[i] * dd; a.cl[i] += sq(clip(zk)); a.c2[i] += sq(clip2(zk)); a.un[i] += sq(zk); }
      a.bf1 += sq(clip(Z.ok ? Z.z : 0));
      a.sd += dd; a.sd2 += dd * dd;
      const k1 = Z.ok && dd !== 0 ? dd * dd / (dd * dd + Vh) : 1, k2 = Z.ok && dd !== 0 ? Math.max(0, 1 - Vh / (dd * dd)) : 1;
      for (const [kk, key] of [[k1, 'js1'], [k2, 'js2']]) { const zk = R.p + kk * dd; (a[key + 'C'] = a[key + 'C'] || [0]); a[key + 'C'][0] += sq(clip(zk)); (a[key + 'U'] = a[key + 'U'] || [0]); a[key + 'U'][0] += sq(zk); }
      for (const [zt, key] of [[1, 'pt1'], [2, 'pt2']]) { const use = Z.ok && dd * dd > zt * zt * Vh; a[key] = (a[key] || 0) + sq(clip(use ? Z.z : R.p)); a[key + 'n'] = (a[key + 'n'] || 0) + (use ? 1 : 0); }
      if (Z.ok) { a.kh.push(k1); a.Vh.push(Vh); a.zs.push(Z.z); }
    });
  }
  const out = P.rows.map((R, ri) => {
    const a = acc[ri], n = a.n, ex = (s) => 100 * R.scale * (s / n) / R.best, ex0 = (z) => 100 * R.scale * (z - R.zstar) ** 2 / R.best;
    const bestOf = (arr) => { let bi = 0; for (let i = 1; i < nv; i++) if (arr[i] < arr[bi]) bi = i; return KS[bi]; };
    const delta = R.zstar - R.p, mean = a.sd / n, vmc = a.sd2 / n - mean * mean, kopt = a.sd2 > 0 ? delta * mean / (a.sd2 / n) : NaN;
    const at = (arr, k) => ex(arr[KS.indexOf(k)]);
    const zs = a.zs, mV = quant(a.Vh, 0.5);
    return { R, ex, ex0, delta, kopt, bestC: bestOf(a.cl), bestU: bestOf(a.un), bestC2: bestOf(a.c2), c2: SHOW.map((k) => at(a.c2, k)), cl: SHOW.map((k) => at(a.cl, k)), un: SHOW.map((k) => at(a.un, k)),
      bf: ex0(0), clz: ex0(1), gb: ex0(R.p), bf1: ex(a.bf1), js1C: ex(a.js1C[0]), js1U: ex(a.js1U[0]), js2C: ex(a.js2C[0]), js2U: ex(a.js2U[0]), pt1: ex(a.pt1), pt2: ex(a.pt2), pt1n: 100 * a.pt1n / n, pt2n: 100 * a.pt2n / n,
      den: 100 * a.den / n, vneg: 100 * a.vneg / n, kmed: quant(a.kh, 0.5), kq: [quant(a.kh, 0.1), quant(a.kh, 0.9)], mV, vmc, vIQR: ((quant(zs, 0.75) - quant(zs, 0.25)) / 1.349) ** 2, zmed: quant(zs, 0.5), mean };
  });
  console.log(`\n=== ${label}   (N=${N}, gamma,c,s2,tau2 = ${w.th.map((x) => f(x, 2)).join(', ')}, ${draws} draws)`);
  console.log(`   excess MSE of the blend over the best blend, %.  k = ${SHOW.join(' / ')}`);
  out.forEach((o) => {
    console.log(`   row j0=${o.R.j0}${o.R.j0 === N ? ' (newest)' : ''}: p ${f(o.R.p, 3)}, Z* ${f(o.R.zstar, 3)}, Z*-p ${f(o.delta, 3)} | fixed: BF ${f(o.bf)}  Z=p ${f(o.gb)}  CL ${f(o.clz)} | P(Var R<=0) ${f(o.den)}%`);
    console.log(`      clipped   Z_k: ${o.cl.map((x) => f(x)).join(' / ')}   best k ${f(o.bestC, 2)}   [k=1 with BF fallback (S133): ${f(o.bf1)}]`);
    console.log(`      clip [0,2] Z_k: ${o.c2.map((x) => f(x)).join(' / ')}   best k ${f(o.bestC2, 2)}`);
    console.log(`      unclipped Z_k: ${o.un.map((x) => f(x)).join(' / ')}   best k ${f(o.bestU, 2)}`);
    console.log(`      James-Stein k1 clipped/unclipped ${f(o.js1C)} / ${f(o.js1U)};  k2 (pos. part) ${f(o.js2C)} / ${f(o.js2U)};  median k1 ${f(o.kmed, 2)} (q10-q90 ${f(o.kq[0], 2)}..${f(o.kq[1], 2)}); V-hat<0 in ${f(o.vneg)}%`);
    console.log(`      pretest (use Z-hat clipped if |Z-hat-p| > t sqrt(V-hat), else Z = p): t=1 ${f(o.pt1)} (uses Z-hat in ${f(o.pt1n, 0)}%), t=2 ${f(o.pt2)} (${f(o.pt2n, 0)}%)`);
    console.log(`      V: median V-hat ${f(o.mV, 3)} vs Monte Carlo var(Z-hat) ${f(o.vmc, 3)} (robust IQR-based ${f(o.vIQR, 3)}); mean Z-hat - p ${f(o.mean, 3)} (median Z-hat ${f(o.zmed, 2)}); k_opt = (Z*-p) E(Z-hat-p)/E(Z-hat-p)^2 = ${f(o.kopt, 2)}`);
  });
  return out;
  function p_(R) { return R.p; }
}

const W0 = { g: 0.05, kappa: 1 };
const worlds = [
  ['S132 base: Z* ~ p', { phi: 0.5 }, 1000],
  ['S132 phi = 0.9: Z* 0.7-1.1', { phi: 0.9 }, 4000],
  ['S133 noise-dominated (c = 10): Z* << p', { phi: 0.5, th: [0.1, 10, 100, 0.5] }, 5000],
  ['S133 volume-noise-dominated (s2 = 1000): Z* << p', { phi: 0.5, th: [0.1, 0.8, 1000, 0.5] }, 5001],
  ['S133 level-dominated (tau2 = 20): Z* > 1', { phi: 0.5, th: [0.1, 0.8, 100, 20] }, 5002],
  ['S133 persistent strong factor (gamma = 20, phi = 0.9): Z* ~ 1', { phi: 0.9, th: [20, 0.8, 20, 0.5] }, 5003],
];
console.log('S134 shrinking the pooled plug-in Z-hat (MINQUE W = I) towards p: Z_k = p + k (Z-hat - p).');
const summary = [];
if (require.main === module) {
  console.log('\n##### 1. worlds x N = 5..10');
  for (const [label, o, s0] of worlds) for (const N of [5, 6, 7, 8, 9, 10]) {
    const res = run(world(N, { ...W0, ...o }), DRAWS, s0 + 10 * N, label); if (res) res.forEach((r) => summary.push({ label, N, ...r }));
  }
  console.log('\n##### summary: best k on the grid (clipped / unclipped) and excess % at k = 0, 0.5, 1 (clipped); fixed Z = p, CL; James-Stein k1 (clipped)');
  console.log('world | N row | Z*-p | best k C/U | k=0.5 | k=1 | Z=p | CL | JS1 | JS2 | pt1 | pt2 | k_opt');
  for (const s of summary) console.log(`${s.label.slice(0, 22).padEnd(22)} | ${s.N} ${s.R.j0 === s.N ? 'new' : 'N-1'} | ${f(s.delta, 2)} | ${f(s.bestC, 2)}/${f(s.bestU, 2)} | ${f(s.cl[2])} | ${f(s.cl[4])} | ${f(s.gb)} | ${f(s.clz)} | ${f(s.js1C)} | ${f(s.js2C)} | ${f(s.pt1)} | ${f(s.pt2)} | ${f(s.kopt, 2)}`);
}

// ---- 2. one REML-style step: MINQUE re-run with W = fitted table (parameters floored at 1% of the largest), same X draws
function reml(w, draws, seed) {
  const P = prep(w), { N, p, obs, m, So, V } = w, no = obs.length, L = E.cholesky(So), M = w.out['MINQUE W=I'];
  if (!M.Hi) return null;
  const Vo = P.Vo, D = obs.map((a) => Array.from({ length: N + 1 }, (_, i) => (w.cells[a][0] === i ? p[w.cells[a][1]] : 0)));
  const rnd = E.rng(seed), st = P.rows.map(() => ({ den: [0, 0], ex: [[0, 0], [0, 0], [0, 0]], n: 0, fail: 0 }));   // [step0, step1]; ex index: k=0.5, k=1 (clipped), k=1 S133 fallback not used
  for (let d = 0; d < draws; d++) {
    const zv = Array.from({ length: no }, () => rnd.normal()), X = m.map((mi, i) => { let s = mi; for (let k = 0; k <= i; k++) s += L[i][k] * zv[k]; return s; });
    const qOf = (Q) => Q.map((Qk) => { let s = 0; for (let i = 0; i < no; i++) { const Xi = X[i]; if (Xi === 0) continue; for (let j = 0; j < no; j++) s += Xi * Qk[i][j] * X[j]; } return s; });
    const th0 = M.Hi.map((r) => r.reduce((s, x, k) => s + x * qOf(M.Q)[k], 0)); const q0 = qOf(M.Q), t0 = M.Hi.map((r) => r.reduce((s, x, k) => s + x * q0[k], 0));
    const fl = 0.01 * Math.max(...t0.map(Math.abs)), tf = t0.map((x) => Math.max(x, fl));
    let t1 = null;
    try { const W = Vo[0].map((_, i) => Vo[0].map((__, j) => tf.reduce((s, x, a) => s + x * Vo[a][i][j], 0))), Wi = inv(W), WD = mm(Wi, D), Mi = inv(mm(tr(D), WD)), R = sub(Wi, mm(mm(WD, Mi), tr(WD)));
      const Q = Vo.map((Vk) => mm(mm(R, Vk), R)), H = Q.map((Qk) => Vo.map((Vl) => inner(Qk, Vl))), Hi = inv(H), q = qOf(Q); t1 = Hi.map((r) => r.reduce((s, x, k) => s + x * q[k], 0));
      if (!t1.every(Number.isFinite)) t1 = null; } catch (e) { t1 = null; }
    P.rows.forEach((R, ri) => { const a = st[ri]; a.n++;
      [t0, t1 || t0].forEach((th, s) => { const Z = zhat(R, th, P.Hi, P.T); if (!Z.ok) a.den[s]++; const z = Z.ok ? Z.z : R.p, dd = z - R.p;
        [0.5, 1].forEach((k, ki) => { a.ex[ki][s] += (clip(R.p + k * dd) - R.zstar) ** 2; }); });
      if (!t1) a.fail++; });
  }
  return P.rows.map((R, ri) => { const a = st[ri], e = (x) => 100 * R.scale * (x / a.n) / R.best;
    return `row j0=${R.j0}: Z* ${f(R.zstar, 2)} p ${f(R.p, 2)} | P(Var R<=0) ${f(100 * a.den[0] / a.n)}% -> ${f(100 * a.den[1] / a.n)}% | k=1 clipped excess ${f(e(a.ex[1][0]))} -> ${f(e(a.ex[1][1]))} | k=0.5 ${f(e(a.ex[0][0]))} -> ${f(e(a.ex[0][1]))} | step failed ${f(100 * a.fail / a.n)}%`; });
}
if (require.main === module) {
  console.log('\n##### 2. one REML-style step (MINQUE W = I -> W = fitted table), 1000 draws: P(Var R-hat <= 0) and excess MSE % before -> after');
  for (const [label, o, s0] of [worlds[0], worlds[4], worlds[2]]) for (const N of [5, 7, 10]) { console.log(`${label}, N = ${N}`); (reml(world(N, { ...W0, ...o }), 1000, s0 + 10 * N) || []).forEach((l) => console.log('   ' + l)); }
}
module.exports = { run, prep, zhat, worlds, W0 };
