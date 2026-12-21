// S196: S195 Part B with the common accident-year term FITTED TOGETHER with nu and tau^2 (Finding 124; notes/shared-term-price.md §5).
// Run: node studies/runs/shared-term-refit.js (output shared-term-refit.out.txt), about a minute. No hand-set hyperparameters.
// Cells: CAS wkcomp paid, chain-ladder ultimates, volume w p (S181/S194/S195). Model: X_ks = m + theta_k + a_s + eps_ks,
// Var theta = tau^2, Var eps = delta + nu/w (delta = 0 except where said), Cov a = G = c R(phi), R[s][t] = phi^|s-t| (phi = 0: iid).
// Two fits: (M) moments, any law: c, phi from cross-company residual products, then nu from within-company squares, then tau^2 from
//   between-company squares, each corrected for G (c = 0 gives Engine.fitBS back); (R) Gaussian REML used as a quasi-likelihood.
// Prices: the T-dimensional formula of Core.isGreatest_predMse_sub_blup_add_sandwich (checked by dense solves).
'use strict';
const E = require('../../app/engine.js');
const fs = require('fs'), path = require('path');
const sum = (x) => x.reduce((a, b) => a + b, 0);
const dot = (a, b) => { let s = 0; for (let i = 0; i < a.length; i++) s += a[i] * b[i]; return s; };
const mv = (A, x) => A.map((r) => dot(r, x));
const mm = (A, B) => A.map((r) => B[0].map((_, j) => { let s = 0; for (let k = 0; k < r.length; k++) s += r[k] * B[k][j]; return s; }));
const out = []; const P = (s = '') => { out.push(s); console.log(s); };
const TT = 10, T0 = 1988, FLOOR = 0.1, I10 = [...Array(TT).keys()];
const mat = (f) => I10.map((i) => I10.map((j) => f(i, j)));

// ---------- data (as S195) ----------
const rowsAll = fs.readFileSync(path.join(__dirname, '../data/cas-wkcomp-lags.csv'), 'utf8').split('\n')
  .filter((l) => l && !l.startsWith('#') && !l.startsWith('GR')).map((l) => l.split(',').map(Number));
const cos = [...new Set(rowsAll.map((r) => r[0]))], cidx = new Map(cos.map((g, j) => [g, j]));
const Xl = Array.from({ length: TT + 1 }, () => cos.map(() => Array(TT).fill(0))), Wl = Array.from({ length: TT + 1 }, () => cos.map(() => Array(TT).fill(0)));
for (const [g, ay, lag, pr, , inc] of rowsAll) if (pr / 1000 >= FLOOR && inc >= 0) { const j = cidx.get(g); Wl[lag][j][ay - T0] = pr / 1000; Xl[lag][j][ay - T0] = inc / pr; }
const lagOf = (s) => TT - s;
const fl = Array(TT + 1).fill(1), F = Array(TT + 2).fill(1);
for (let b = 1; b <= 9; b++) {
  let n = 0, d = 0;
  for (let j = 0; j < cos.length; j++) for (let s = 0; s <= TT - 1 - b; s++) if (Wl[b][j][s] > 0 && Wl[b + 1][j][s] > 0) { n += Wl[b][j][s] * Xl[b + 1][j][s]; d += Wl[b][j][s] * Xl[b][j][s]; }
  fl[b] = n / d;
}
for (let a = 9; a >= 1; a--) F[a] = F[a + 1] * fl[a];
const pa = (a) => (a >= TT ? 1 : 1 / F[a]);
const ids = cos.map((_, j) => j).filter((j) => [0, 1, 2, 3, 4].filter((s) => Wl[lagOf(s)][j][s] > 0).length >= 3);
const J = ids.length;
const W = ids.map((j) => I10.map((s) => Wl[lagOf(s)][j][s] * pa(lagOf(s))));
const Y = ids.map((j, k) => I10.map((s) => (W[k][s] > 0 ? Xl[lagOf(s)][j][s] * F[lagOf(s)] : 0)));
const Wk = W.map(sum), Wt = sum(Wk), N = sum(W.map((r) => r.filter((x) => x > 0).length));
const om = W.map((r, k) => r.map((x) => x / Wk[k])), mk = Y.map((r, k) => dot(r, om[k])), mbar = dot(mk, Wk) / Wt;
const res = Y.map((r, k) => r.map((x, s) => (W[k][s] > 0 ? x - mk[k] : 0)));
const share = Wk.map((x) => x / Wt), big = share.indexOf(Math.max(...share));
const fit0 = E.fitBS({ X: Y, w: W });
const G_of = (c, phi) => mat((s, t) => c * (phi === 0 ? (s === t ? 1 : 0) : phi ** Math.abs(s - t)));

// ---------- small linear algebra ----------
function inv(A0) { // Gauss-Jordan with pivoting; returns [inverse, log|det|]
  const n = A0.length, A = A0.map((r, i) => [...r, ...Array.from({ length: n }, (_, j) => (i === j ? 1 : 0))]); let ld = 0;
  for (let c = 0; c < n; c++) {
    let p = c; for (let r = c + 1; r < n; r++) if (Math.abs(A[r][c]) > Math.abs(A[p][c])) p = r;
    [A[c], A[p]] = [A[p], A[c]]; const v = A[c][c]; ld += Math.log(Math.abs(v)); for (let k = 0; k < 2 * n; k++) A[c][k] /= v;
    for (let r = 0; r < n; r++) if (r !== c) { const f = A[r][c]; if (f) for (let k = 0; k < 2 * n; k++) A[r][k] -= f * A[c][k]; }
  }
  return [A.map((r) => r.slice(n)), ld];
}

// ---------- the block working covariance K (no common term) through its period sums ----------
function blocks(nu, t2, delta = 0) {
  const v = W.map((r) => r.map((x) => (x > 0 ? 1 / (delta + nu / x) : 0))), V = v.map(sum), h = V.map((x) => t2 / (1 + t2 * x));
  const M = mat((s, t) => { let a = 0; for (let k = 0; k < J; k++) a -= h[k] * v[k][s] * v[k][t]; if (s === t) for (let k = 0; k < J; k++) a += v[k][s]; return a; });
  return { nu, t2, delta, v, V, h, M, Minv: inv(M)[0] };
}
// ---------- REML ----------
function reml(nu, t2, delta, G, perYear) {
  const B = blocks(nu, t2, delta), { v, V, h, M } = B;
  const q = Array(TT).fill(0); let p = 0, ld = 0;
  for (let k = 0; k < J; k++) {
    const vy = dot(v[k], Y[k]);
    for (let s = 0; s < TT; s++) { q[s] += v[k][s] * (Y[k][s] - h[k] * vy); if (v[k][s] > 0) { p += v[k][s] * Y[k][s] ** 2; ld -= Math.log(v[k][s]); } }
    p -= h[k] * vy * vy; ld += Math.log(1 + t2 * V[k]);
  }
  const [Ci, ldC] = inv(mm(G, M).map((r, i) => r.map((x, j) => x + (i === j ? 1 : 0)))); // (I + GM)^-1
  const CG = mm(Ci, G), MCG = mm(M, CG), M2 = mm(MCG, M).map((r, i) => r.map((x, j) => M[i][j] - x));
  const q2 = mv(MCG, q).map((x, i) => q[i] - x), p2 = p - dot(q, mv(CG, q));
  ld += ldC;
  if (!perYear) { const s1 = sum(M2.map(sum)), b = sum(q2); return ld + Math.log(s1) + p2 - b * b / s1; }
  const [Mi, ldM] = inv(M2); return ld + ldM + p2 - dot(q2, mv(Mi, q2));
}
function nelder(f, x0, step = 0.7) {
  const n = x0.length; let S = [x0, ...x0.map((_, i) => x0.map((x, j) => x + (i === j ? step : 0)))].map((x) => [f(x), x]);
  for (let it = 0; it < 4000; it++) {
    S.sort((a, b) => a[0] - b[0]);
    if (S[n][0] - S[0][0] < 1e-9 && Math.max(...S[n][1].map((x, i) => Math.abs(x - S[0][1][i]))) < 1e-5) break;
    const c = x0.map((_, i) => sum(S.slice(0, n).map((s) => s[1][i])) / n), at = (t) => { const x = c.map((ci, i) => ci + t * (ci - S[n][1][i])); return [f(x), x]; };
    const r = at(1);
    if (r[0] < S[0][0]) { const e = at(2); S[n] = e[0] < r[0] ? e : r; } else if (r[0] < S[n - 1][0]) S[n] = r;
    else { const k = at(r[0] < S[n][0] ? 0.5 : -0.5); if (k[0] < Math.min(r[0], S[n][0])) S[n] = k; else S = S.map((s, i) => { if (!i) return s; const x = s[1].map((xi, j) => S[0][1][j] + 0.5 * (xi - S[0][1][j])); return [f(x), x]; }); }
  }
  S.sort((a, b) => a[0] - b[0]); return S[0];
}
const clampPhi = (z) => 0.999 * Math.tanh(z);
function fitR({ shock = 'none', delta = false, perYear = false }) {
  const unpack = (x) => { let i = 0; const nu = Math.exp(x[i++]), t2 = Math.exp(x[i++]), d = delta ? Math.exp(x[i++]) : 0, c = shock !== 'none' ? Math.exp(x[i++]) : 0, phi = shock === 'ar' ? clampPhi(x[i++]) : 0; return { nu, tau2: t2, delta: d, c, phi }; };
  const f = (x) => { const o = unpack(x); if (o.nu < 1e-6 || o.tau2 < 1e-9 || o.c > 1 || o.delta > 1) return 1e12; const v = reml(o.nu, o.tau2, o.delta, G_of(o.c, o.phi), perYear); return Number.isFinite(v) ? v : 1e12; };
  let best = null;
  for (const phi0 of shock === 'ar' ? [0, 0.8, 1.8] : [0]) {
    let x = [Math.log(0.4), Math.log(0.006)].concat(delta ? [Math.log(0.01)] : [], shock !== 'none' ? [Math.log(0.005)] : [], shock === 'ar' ? [phi0] : []);
    let r = nelder(f, x); r = nelder(f, r[1], 0.3);
    if (!best || r[0] < best[0]) best = r;
  }
  return { ...unpack(best[1]), crit: best[0] };
}

// ---------- moment fit ----------
const H = om.map((o, k) => mat((s, t) => (W[k][s] > 0 ? (s === t ? 1 : 0) - o[t] : 0))); // residual maker of company k
// cross-company products: E[r_is r_jt] = c (H_i R(phi) H_j')_st, R(phi) = sum_h phi^h E_h
const sq = W.map((r) => r.map(Math.sqrt));
const Qh = I10.map((h) => H.map((Hk) => mm(Hk, mat((s, t) => (Math.abs(s - t) === h ? 1 : 0))))); // H_k E_h
const Bm = mat(() => 0), pairs = [];
for (let i = 0; i < J; i++) for (let j = i + 1; j < J; j++) {
  const Q = I10.map((h) => { const a = Qh[h][i], Hj = H[j]; const o = new Float64Array(100); for (let s = 0; s < TT; s++) for (let t = 0; t < TT; t++) { if (!(W[i][s] > 0 && W[j][t] > 0)) continue; let z = 0; for (let u = 0; u < TT; u++) z += a[s][u] * Hj[t][u]; o[s * TT + t] = z; } return o; });
  const w = new Float64Array(100); for (let s = 0; s < TT; s++) for (let t = 0; t < TT; t++) w[s * TT + t] = sq[i][s] * sq[j][t];
  for (let h = 0; h < TT; h++) for (let g = 0; g <= h; g++) { let z = 0; for (let u = 0; u < 100; u++) z += w[u] * Q[h][u] * Q[g][u]; Bm[h][g] += z; if (g !== h) Bm[g][h] += z; }
  pairs.push([i, j]);
}
// linear functional: a_h = sum om r_is r_jt q_h = sum_{i<j} sq_i sq_j (r_i' Q_h r_j); precompute Q_h weighted once per pair
const Cq = pairs.map(([i, j]) => I10.map((h) => { const a = Qh[h][i], Hj = H[j], o = new Float64Array(100); for (let s = 0; s < TT; s++) for (let t = 0; t < TT; t++) { if (!(W[i][s] > 0 && W[j][t] > 0)) continue; let z = 0; for (let u = 0; u < TT; u++) z += a[s][u] * Hj[t][u]; o[s * TT + t] = z * sq[i][s] * sq[j][t]; } return o; }));
function cPhi(r, fixedPhi) {
  const a = Array(TT).fill(0);
  pairs.forEach(([i, j], n) => { const rr = new Float64Array(100); for (let s = 0; s < TT; s++) for (let t = 0; t < TT; t++) rr[s * TT + t] = r[i][s] * r[j][t]; for (let h = 0; h < TT; h++) { const q = Cq[n][h]; let z = 0; for (let u = 0; u < 100; u++) z += q[u] * rr[u]; a[h] += z; } });
  const at = (phi) => { const f = I10.map((h) => phi ** h), num = dot(a, f), den = dot(f, mv(Bm, f)); return { phi, c: Math.max(0, num / den), gain: num > 0 ? num * num / den : 0 }; };
  if (fixedPhi !== undefined) return at(fixedPhi);
  let best = at(0); for (let k = -990; k <= 999; k++) { const t = at(k / 1000); if (t.gain > best.gain) best = t; }
  return best;
}
function momentsRest(y, c, phi) { // nu, tau^2 given G
  const G = G_of(c, phi);
  const m = y.map((r, k) => dot(r, om[k])), mw = dot(m, Wk) / Wt;
  let ssW = 0, gW = 0;
  for (let k = 0; k < J; k++) { const HG = mm(mm(H[k], G), H[k][0].map((_, t) => H[k].map((r) => r[t]))); for (let s = 0; s < TT; s++) if (W[k][s] > 0) { ssW += W[k][s] * (y[k][s] - m[k]) ** 2; gW += W[k][s] * HG[s][s]; } }
  const nuRaw = (ssW - gW) / (N - J);
  const C = om.map((a) => mv(G, a)), abar = I10.map((s) => sum(om.map((o, k) => Wk[k] * o[s])) / Wt);
  const gB = sum(om.map((o, k) => Wk[k] * dot(o, C[k]))) - Wt * dot(abar, mv(G, abar));
  const nu = Math.max(nuRaw, 0);
  const tauRaw = (sum(m.map((x, k) => Wk[k] * (x - mw) ** 2)) - (J - 1) * nu - gB) / (Wt - sum(Wk.map((x) => x * x)) / Wt);
  return { nu, nuRaw, tau2: Math.max(tauRaw, 0), tauRaw, c, phi, delta: 0, gW: gW / (N - J) };
}
const fitM = (y, r, fixedPhi) => { const cp = cPhi(r, fixedPhi); return momentsRest(y, cp.c, cp.phi); };

// ---------- prices ----------
const z_of = (B) => B.V.map((x) => B.t2 * x / (1 + B.t2 * x));
// weights of the common-mean working rule for company k: d[j][s]
function ruleCommon(B, k) {
  const z = z_of(B), Z = sum(z), bb = z.map((x) => x / Z);
  return B.v.map((v, j) => v.map((x) => ((j === k ? z[k] : 0) + (1 - z[k]) * bb[j]) * x / B.V[j]));
}
// MSE under block (nu, t2, delta) of weights d for target theta_k (+ m)
function mseK(T, d, k) {
  let a = T.t2;
  for (let j = 0; j < J; j++) { let sd = 0; for (let s = 0; s < TT; s++) if (W[j][s] > 0) { sd += d[j][s]; a += (T.delta + T.nu / W[j][s]) * d[j][s] ** 2; } a += T.t2 * sd * sd; if (j === k) a -= 2 * T.t2 * sd; }
  return a;
}
const totals = (d) => I10.map((s) => sum(d.map((r) => r[s])));
const quad = (G, a) => dot(a, mv(G, a));
function price(B, G, a, g) { // max over 1'alpha = 0 of 2 alpha'G(a-g) - alpha'(G + M^-1)alpha
  const Hm = G.map((r, i) => r.map((x, j) => x + B.Minv[i][j])), Hi = inv(Hm)[0], b = mv(G, g ? a.map((x, i) => x - g[i]) : a);
  const Hb = mv(Hi, b), H1 = Hi.map(sum); return dot(b, Hb) - sum(Hb) ** 2 / sum(H1);
}
function rulePerYear(B, k, x0) { // BLUP with a mean per accident year, weights of the years x0
  const Kinv = (u) => u.map((r, j) => { const vu = dot(B.v[j], r); return r.map((x, s) => B.v[j][s] * (x - B.h[j] * vu)); });
  const l = W.map((r, j) => r.map((x) => (j === k && x > 0 ? B.t2 : 0))), Kl = Kinv(l);
  const lam = mv(B.Minv, x0.map((x, s) => x - totals(Kl)[s])), K1 = Kinv(W.map((r) => r.map((x, s) => (x > 0 ? lam[s] : 0))));
  return Kl.map((r, j) => r.map((x, s) => x + K1[j][s]));
}
const qs = (arr, p) => { const v = arr.slice().sort((x, y) => x - y); return v[Math.round(p * (v.length - 1))]; };
const pct = (x) => (100 * x).toFixed(x < 0.0005 ? 4 : x < 0.1 ? 2 : 1) + ' %';
const three = (r) => `median ${pct(qs(r, 0.5))}, 90th pct ${pct(qs(r, 0.9))}, max ${pct(qs(r, 1))}, largest company ${pct(r[big])}, premium-weighted ${pct(dot(r, share))}`;

// ---------- run ----------
P(`S196: the common accident-year term fitted with nu and tau^2 (CAS wkcomp paid; ${J} companies, ${N} cells; Finding 124)`);
P(`check, c = 0: moments give nu = ${momentsRest(Y, 0, 0).nu.toFixed(4)}, tau^2 = ${momentsRest(Y, 0, 0).tau2.toFixed(5)}; Engine.fitBS ${fit0.sigma2.toFixed(4)}, ${fit0.tau2.toFixed(5)}`);
const M_iid = fitM(Y, res, 0), M_ar = fitM(Y, res);
const R0 = fitR({}), R_iid = fitR({ shock: 'iid' }), R_ar = fitR({ shock: 'ar' });
const D0 = fitR({ delta: true }), D_iid = fitR({ delta: true, shock: 'iid' }), D_ar = fitR({ delta: true, shock: 'ar' });
const naiveM = { nu: fit0.sigma2, tau2: fit0.tau2, delta: 0 };
const fits = [['moments, iid', M_iid, naiveM], ['moments, AR(1)', M_ar, naiveM], ['REML, iid', R_iid, R0], ['REML, AR(1)', R_ar, R0], ['REML + delta, iid', D_iid, D0], ['REML + delta, AR(1)', D_ar, D0]];
P(`\n== fits ==`);
const show = (n, f) => P(`${n.padEnd(22)} nu ${f.nu.toFixed(4)}  delta ${f.delta.toExponential(2)}  tau^2 ${f.tau2.toExponential(2)}  c ${(f.c || 0).toExponential(2)} (sd ${Math.sqrt(f.c || 0).toFixed(3)})  phi ${(f.phi || 0).toFixed(3)}${f.nuRaw !== undefined ? `  [nu raw ${f.nuRaw.toFixed(3)}: G explains ${f.gW.toFixed(3)} of ${fit0.sigma2.toFixed(3)}]` : ''}`);
show('moments, no term', naiveM); show('REML, no term', R0); show('REML + delta, no term', D0);
for (const [n, f] of fits) show(n, f);
P(`Gaussian restricted -2 log-likelihood, drop from adding the term: nu only: iid ${(R0.crit - R_iid.crit).toFixed(1)}, AR(1) ${(R0.crit - R_ar.crit).toFixed(1)}; with delta: iid ${(D0.crit - D_iid.crit).toFixed(1)}, AR(1) ${(D0.crit - D_ar.crit).toFixed(1)}; delta itself (no term) ${(R0.crit - D0.crit).toFixed(1)}`);

P(`\n== price of ignoring the term, per company (share of the MSE of the rule that ignores it, all under the joint fit) ==`);
P(`(a) same nu, tau^2 (the Lean formula); (b) the rule actually used without the term (nu, tau^2 fitted without it)`);
for (const [n, f, nv] of fits) {
  const G = G_of(f.c, f.phi), Bf = blocks(f.nu, f.tau2, f.delta), Bn = blocks(nv.nu, nv.tau2, nv.delta), T = { t2: f.tau2, nu: f.nu, delta: f.delta };
  const ra = [], rb = [], own = [], rw = [], x0w = Array(TT).fill(1 / TT);
  for (let k = 0; k < J; k++) {
    const d = ruleCommon(Bf, k), a = totals(d), e = mseK(T, d, k) + quad(G, a), pr = price(Bf, G, a);
    const dn = ruleCommon(Bn, k), en = mseK(T, dn, k) + quad(G, totals(dn));
    ra.push(pr / e); rw.push(price(Bf, G, a, x0w) / (mseK(T, d, k) + quad(G, a.map((x, s) => x - x0w[s])))); rb.push((en - (e - pr)) / en); own.push(quad(G, a) / e);
  }
  P(`${n}\n  (a) ${three(ra)}\n  (b) ${three(rb)}\n  (a) for the window level theta_k + mean of the ten a_s (no unseen common level in the error): ${three(rw)}\n      the term's own part a*'Ga*/MSE: median ${pct(qs(own, 0.5))}, max ${pct(qs(own, 1))}`);
}

// dense check of formula and fast MSE
{
  const cells = []; for (let j = 0; j < J; j++) for (let s = 0; s < TT; s++) if (W[j][s] > 0) cells.push([j, s]);
  const f = R_ar, G = G_of(f.c, f.phi);
  const Kp = cells.map(([i, s]) => cells.map(([j, t]) => G[s][t] + (i === j ? f.tau2 + (s === t ? f.nu / W[i][s] : 0) : 0)));
  const chol = (A) => { const n = A.length, L = A.map(() => new Float64Array(n)); for (let i = 0; i < n; i++) for (let j = 0; j <= i; j++) { let s = A[i][j]; for (let k = 0; k < j; k++) s -= L[i][k] * L[j][k]; L[i][j] = i === j ? Math.sqrt(s) : s / L[j][j]; } return L; };
  const L = chol(Kp), solve = (b) => { const n = b.length, y = new Float64Array(n); for (let i = 0; i < n; i++) { let s = b[i]; for (let k = 0; k < i; k++) s -= L[i][k] * y[k]; y[i] = s / L[i][i]; } for (let i = n - 1; i >= 0; i--) { let s = y[i]; for (let k = i + 1; k < n; k++) s -= L[k][i] * y[k]; y[i] = s / L[i][i]; } return y; };
  const K1 = solve(cells.map(() => 1)); let gap = 0;
  for (const k of [0, big, J - 1]) {
    const l = cells.map(([j]) => (j === k ? f.tau2 : 0)), Kl = solve(l), lam = (1 - sum(Array.from(Kl))) / sum(Array.from(K1)), dp = cells.map((_, i) => Kl[i] + lam * K1[i]);
    const e = (d) => dot(d, mv(Kp, d)) - 2 * dot(d, l) + f.tau2;
    const B = blocks(f.nu, f.tau2), d = ruleCommon(B, k), dd = cells.map(([j, s]) => d[j][s]), a = totals(d);
    gap = Math.max(gap, Math.abs(price(B, G, a) - (e(dd) - e(dp))) / (e(dd) - e(dp)), Math.abs(e(dd) - mseK({ t2: f.tau2, nu: f.nu, delta: 0 }, d, k) - quad(G, a)) / e(dd));
  }
  P(`dense-solve check (REML AR(1), 3 companies): max rel. gap ${gap.toExponential(1)}`);
}

P(`\n== (c) a mean per accident year (weights 1/10 on the years), against the best common-mean rule that knows the term ==`);
P(`long-run level m + theta_k: the years' own mean x0'a stays (x0'Gx0); window level theta_k + x0'(m + a): no term left in the per-year rule`);
const x0 = Array(TT).fill(1 / TT);
for (const [n, f] of fits) {
  const G = G_of(f.c, f.phi), Bf = blocks(f.nu, f.tau2, f.delta), T = { t2: f.tau2, nu: f.nu, delta: f.delta };
  const fy = n.startsWith('moments') ? Bf : (() => { const o = fitR({ perYear: true, delta: n.includes('delta') }); return blocks(o.nu, o.tau2, o.delta); })();
  const long_ = [], longN = [], absent = [], win = [], winC = [];
  for (let k = 0; k < J; k++) {
    const d = ruleCommon(Bf, k), a = totals(d), ec = mseK(T, d, k) + quad(G, a), best = ec - price(Bf, G, a);
    const dy = rulePerYear(fy, k, x0), ey = mseK(T, dy, k) + quad(G, x0);
    long_.push(ey / best - 1); longN.push(ey / ec - 1);
    absent.push(mseK(T, dy, k) / mseK(T, d, k) - 1); // term absent (G = 0)
    const ecw = mseK(T, d, k) + quad(G, a.map((x, s) => x - x0[s])), bestw = ecw - price(Bf, G, a, x0), eyw = mseK(T, dy, k);
    win.push(eyw / bestw - 1); winC.push(eyw / ecw - 1);
  }
  P(`${n}\n  term absent, extra MSE of estimating 10 means: ${three(absent)}\n  long-run: per-year over best: ${three(long_)}\n  long-run: per-year over the term-ignoring common mean (negative = better): median ${pct(qs(longN, 0.5))}, min ${pct(qs(longN, 0))}, max ${pct(qs(longN, 1))}\n  window: per-year over best: ${three(win)}\n  window: per-year over the term-ignoring common mean: median ${pct(qs(winC, 0.5))}, min ${pct(qs(winC, 0))}, max ${pct(qs(winC, 1))}`);
}

// ---------- how well can ten accident years pin down c and phi? parametric bootstrap of the moment fit ----------
P(`\n== sampling spread of the moment fit: parametric bootstrap, normal draws, B = 300, truth = the REML AR(1) fit ==`);
let seed = 20261221; const unif = () => { seed = (seed * 48271) % 2147483647; return seed / 2147483647; };
const norm = () => Math.sqrt(-2 * Math.log(unif())) * Math.cos(2 * Math.PI * unif());
for (const [nm, tr] of [['truth REML AR(1)', R_ar], ['truth REML iid', R_iid]]) {
  const cs = [], phis = [], cI = [], med = [], medW = [], x0w = Array(TT).fill(1 / TT), Bt = blocks(tr.nu, tr.tau2), Tt = { t2: tr.tau2, nu: tr.nu, delta: 0 }; const G = G_of(tr.c, tr.phi);
  const L = mat(() => 0); for (let i = 0; i < TT; i++) for (let j = 0; j <= i; j++) { let s = G[i][j]; for (let k = 0; k < j; k++) s -= L[i][k] * L[j][k]; L[i][j] = i === j ? Math.sqrt(Math.max(s, 0)) : (L[j][j] ? s / L[j][j] : 0); }
  for (let b = 0; b < 300; b++) {
    const a = mv(L, I10.map(norm));
    const y = W.map((r) => { const th = Math.sqrt(tr.tau2) * norm(); return r.map((x, s) => (x > 0 ? mbar + th + a[s] + Math.sqrt(tr.nu / x) * norm() : 0)); });
    const r = y.map((row, k) => { const m = dot(row, om[k]); return row.map((x, s) => (W[k][s] > 0 ? x - m : 0)); });
    const ar = cPhi(r), iid = cPhi(r, 0); cs.push(ar.c); phis.push(ar.phi); cI.push(iid.c);
    // estimated G, noise and level variances held at the truth
    const rI = [], rA = [], Gi = G_of(iid.c, 0), Ga = G_of(ar.c, ar.phi);
    for (let k = 0; k < J; k++) {
      const d = ruleCommon(Bt, k), t = totals(d), gap = t.map((x, s) => x - x0w[s]), own = mseK(Tt, d, k);
      rI.push(price(Bt, Gi, t, x0w) / (own + quad(Gi, gap))); rA.push(price(Bt, Ga, t, x0w) / (own + quad(Ga, gap)));
    }
    med.push(qs(rI, 0.5)); medW.push(qs(rA, 0.5));
  }
  const q = (x, f = (v) => v.toExponential(2)) => [0.05, 0.5, 0.95].map((p) => f(qs(x, p))).join(' / ');
  P(`${nm} (c ${tr.c.toExponential(2)}, phi ${tr.phi.toFixed(2)}): 5 % / median / 95 % of c_hat iid ${q(cI)}; AR c_hat ${q(cs)}; phi_hat ${q(phis, (v) => v.toFixed(2))}; median window-level price: iid estimate ${q(med, pct)}, AR(1) estimate ${q(medW, pct)}`);
}
fs.writeFileSync(path.join(__dirname, 'shared-term-refit.out.txt'), out.join('\n') + '\n');
