// S195: the shared-term price (Core.isGreatest_predMse_sub_blup_add_sandwich, Finding 91 (vii)) at its other instances; notes/shared-term-price.md.
// Run: node studies/runs/shared-term-price.js (prints; the saved shared-term-price.out.txt is from the first version).
// 2026-12-23: the random numbers of Parts A and C come from the engine. The first version's own generator overflowed double precision and
// cycled after 10,466 numbers (S163's log entry); it only drew inputs for identity checks. New output: shared-term-price.rng2.out.txt. Exploration; second moments are given numbers, no distribution.
// Part A (random matrices, every world checked to 1e-9): two extensions of the Lean identity, derived in the note:
//   (A1) any design X (not only X = AB): price = max over alpha of 2 alpha'G a* - alpha'(G + (A'PA)^{-1}) alpha, P = K^{-1} - K^{-1}X(X'K^{-1}X)^{-1}X'K^{-1},
//        when [A X] has full column rank (augment A by X, G by 0, and apply the Lean form);
//   (A2) the target also loads the shared term (Cov(x, Y) = l + AGg, Var Y = v + g'Gg): replace a* by a* - g.
// Part B (CAS paid, S181/S194 data, fit and cells): a common accident-year shock (G = c I) and a calendar-year inflation shock
//   (multiplicative on paid increments: G = c L L', L[s][k] = m (share of AY s's paid-to-date that fell in calendar year k)), both ignored by the
//   Buhlmann-Straub working K; target the company level mu_k (the shocks do not enter l), design 1. Price / MSE over a grid of shock sd,
//   and a moment estimate of the accident-year shock variance from cross-company residual products.
'use strict';
const E = require('../../app/engine.js');
const fs = require('fs'), path = require('path');
const sum = (x) => x.reduce((a, b) => a + b, 0);
const P = (s = '') => console.log(s);
const rowsAll = fs.readFileSync(path.join(__dirname, '../data/cas-wkcomp-lags.csv'), 'utf8').split('\n')
  .filter((l) => l && !l.startsWith('#') && !l.startsWith('GR')).map((l) => l.split(',').map(Number));
const cos = [...new Set(rowsAll.map((r) => r[0]))], cidx = new Map(cos.map((g, j) => [g, j])), JJ = cos.length, TT = 10, T0 = 1988, FLOOR = 0.1;

function chol(A) { // returns lower L or null if not PD
  const n = A.length, L = A.map(() => new Float64Array(n));
  for (let i = 0; i < n; i++) for (let j = 0; j <= i; j++) {
    let s = A[i][j]; const Li = L[i], Lj = L[j];
    for (let k = 0; k < j; k++) s -= Li[k] * Lj[k];
    if (i === j) { if (s <= 0) return null; Li[i] = Math.sqrt(s); } else Li[j] = s / Lj[j];
  }
  return L;
}
function cholSolve(L, b) {
  const n = L.length, y = new Float64Array(n);
  for (let i = 0; i < n; i++) { let s = b[i]; for (let k = 0; k < i; k++) s -= L[i][k] * y[k]; y[i] = s / L[i][i]; }
  for (let i = n - 1; i >= 0; i--) { let s = y[i]; for (let k = i + 1; k < n; k++) s -= L[k][i] * y[k]; y[i] = s / L[i][i]; }
  return y;
}
const dot = (a, b) => { let s = 0; for (let i = 0; i < a.length; i++) s += a[i] * b[i]; return s; };
const mv = (A, x) => A.map((r) => dot(r, x));
// BLUP with design 1, x0 = 1: d = Ki l + Ki 1 (1 - 1'Ki l)/(1'Ki 1)
function blup(L, l, Ki1, s1) { const Kil = cholSolve(L, l); const c = (1 - sum(Kil)) / s1; return Kil.map((x, i) => x + c * Ki1[i]); }
// small dense inverse (Gauss-Jordan)
function inv(A0) {
  const n = A0.length, A = A0.map((r, i) => [...r, ...Array.from({ length: n }, (_, j) => (i === j ? 1 : 0))]);
  for (let c = 0; c < n; c++) {
    let p = c; for (let r = c + 1; r < n; r++) if (Math.abs(A[r][c]) > Math.abs(A[p][c])) p = r;
    [A[c], A[p]] = [A[p], A[c]]; const v = A[c][c]; for (let k = 0; k < 2 * n; k++) A[c][k] /= v;
    for (let r = 0; r < n; r++) if (r !== c) { const f = A[r][c]; if (f) for (let k = 0; k < 2 * n; k++) A[r][k] -= f * A[c][k]; }
  }
  return A.map((r) => r.slice(n));
}

const col = 5; // paid
const Xl = Array.from({ length: TT + 1 }, () => cos.map(() => Array(TT).fill(0))), Wl = Array.from({ length: TT + 1 }, () => cos.map(() => Array(TT).fill(0)));
for (const r of rowsAll) { const [g, ay, lag, pr] = r, inc = r[col]; if (pr / 1000 >= FLOOR && inc >= 0) { const j = cidx.get(g); Wl[lag][j][ay - T0] = pr / 1000; Xl[lag][j][ay - T0] = inc / pr; } }
const lagOf = (s) => TT - s;
const fl = Array(TT + 1).fill(1), F = Array(TT + 2).fill(1), Wk = Array(TT + 1).fill(0);
for (let b = 1; b <= 9; b++) {
  let n = 0, d = 0;
  for (let j = 0; j < JJ; j++) for (let s = 0; s <= TT - 1 - b; s++) if (Wl[b][j][s] > 0 && Wl[b + 1][j][s] > 0) { n += Wl[b][j][s] * Xl[b + 1][j][s]; d += Wl[b][j][s] * Xl[b][j][s]; Wk[b] += Wl[b][j][s]; }
  fl[b] = n / d;
}
for (let a = 9; a >= 1; a--) F[a] = F[a + 1] * fl[a];
const pa = (a) => (a >= TT ? 1 : 1 / F[a]);
const ids = cos.map((_, j) => j).filter((j) => [0, 1, 2, 3, 4].filter((s) => Wl[lagOf(s)][j][s] > 0).length >= 3);
const U = (j, s) => (Wl[lagOf(s)][j][s] > 0 ? Xl[lagOf(s)][j][s] * F[lagOf(s)] : null);
const w = (j, s) => (U(j, s) === null ? 0 : Wl[lagOf(s)][j][s]), pp = (s) => pa(lagOf(s));
const d0 = { X: ids.map((j) => [...Array(TT).keys()].map((s) => U(j, s) ?? 0)), w: ids.map((j) => [...Array(TT).keys()].map((s) => w(j, s) * pp(s))) };
const fit = E.fitBS(d0), nu = fit.sigma2, t2 = fit.tau2, m = sum(d0.X.map((r, j) => sum(r.map((x, s) => x * d0.w[j][s])))) / sum(d0.w.map(sum));
const g = [...Array(TT).keys()].map((s) => { const a = lagOf(s); let v = 0; for (let k = a; k <= 9; k++) v += (1 / Wk[k]) * (1 / pa(k) - 1 / pa(k + 1)); return v; });
const Gam = (kind) => g.map((gt) => g.map((gs) => (nu / m ** 2) * (kind === 'add' ? Math.min(gt, gs) : Math.max(gt, gs)))); // Gamma_ts (dimensionless)

// cells
const cells = []; ids.forEach((j, jj) => { for (let s = 0; s < TT; s++) if (d0.w[jj][s] > 0) cells.push({ c: jj, t: s, vol: d0.w[jj][s] }); });
const N = cells.length, J = ids.length;
const K = cells.map((a) => cells.map((b) => (a.c === b.c ? t2 : 0) + (a === b ? nu / a.vol : 0)));
P(`S195: the shared-term price at its other instances (Core.isGreatest_predMse_sub_blup_add_sandwich; notes/shared-term-price.md).`);

// ---------- Part A: random matrices ----------
const T_ = (A) => A[0].map((_, j) => A.map((r) => r[j]));
const mm = (A, B) => A.map((r) => B[0].map((_, j) => r.reduce((s, x, k) => s + x * B[k][j], 0)));
const add = (A, B) => A.map((r, i) => r.map((x, j) => x + B[i][j]));
const sub = (a, b) => a.map((x, i) => x - b[i]);
const U01 = E.rng(20261221), rnd = () => U01() - 0.5;
const randM = (r, c) => Array.from({ length: r }, () => Array.from({ length: c }, rnd));
function gblup(K, X, l, x0) { // universal kriging weights
  const Ki = inv(K), KiX = mm(Ki, X), Kil = mv(Ki, l), S = inv(mm(T_(X), KiX)), r = sub(x0, mv(T_(X), Kil));
  return add([Kil], [mv(KiX, mv(S, r))])[0];
}
const pmse = (K, l, v, d) => dot(d, mv(K, d)) - 2 * dot(d, l) + v;
const isPD = (A) => chol(A) !== null;
// max over alpha with B'alpha = 0 (B may be null: unconstrained) of 2 alpha'b - alpha'H alpha
function qmax(H, b, B) {
  const Nn = inv(H), Nb = mv(Nn, b); let val = dot(b, Nb);
  if (B) { const NB = mm(Nn, B), S = inv(mm(T_(B), NB)), u = mv(T_(B), Nb); val -= dot(u, mv(S, u)); }
  return val;
}
let worst1 = 0, worst2 = 0, worst3 = 0, nPD = 0, nHneg = 0;
for (let trial = 0; trial < 400; trial++) {
  const n = 12, m_ = 3, q = 2;
  const R = randM(n, n), K = add(mm(R, T_(R)), R.map((r, i) => r.map((_, j) => (i === j ? 0.5 : 0))));
  const A = randM(n, m_), G0 = randM(m_, m_), G = G0.map((r, i) => r.map((x, j) => (x + G0[j][i]) * (trial % 2 ? 1 : 0.3)));
  const Kp = add(K, mm(mm(A, G), T_(A)));
  if (!isPD(Kp)) continue; nPD++;
  const l = Array.from({ length: n }, rnd), v = 5, g = Array.from({ length: m_ }, rnd), x0 = Array.from({ length: q }, rnd);
  const lp = add([l], [mv(A, mv(G, g))])[0], vp = v + dot(g, mv(G, g));
  const Ki = inv(K), M = mm(mm(T_(A), Ki), A);
  // (A1) generic design X, target unchanged
  const X = randM(n, q), ds = gblup(K, X, l, x0), dp = gblup(Kp, X, l, x0);
  const price1 = pmse(Kp, l, v, ds) - pmse(Kp, l, v, dp);
  const KiX = mm(Ki, X), Pm = add(Ki, mm(mm(KiX, inv(mm(T_(X), KiX))), T_(KiX)).map((r) => r.map((x) => -x)));
  const H1 = add(G, inv(mm(mm(T_(A), Pm), A))), a1 = mv(T_(A), ds);
  if (!isPD(H1)) nHneg++;
  worst1 = Math.max(worst1, Math.abs(qmax(H1, mv(G, a1), null) - price1) / Math.max(price1, 1e-12));
  // (A2) design in range X = AB, target loads the shared term with g
  const B = randM(m_, 1), XA = mm(A, B), x0b = [rnd()];
  const ds2 = gblup(K, XA, l, x0b), dp2 = gblup(Kp, XA, lp, x0b);
  const price2 = pmse(Kp, lp, vp, ds2) - pmse(Kp, lp, vp, dp2);
  worst2 = Math.max(worst2, Math.abs(qmax(add(G, inv(M)), mv(G, sub(mv(T_(A), ds2), g)), B) - price2) / Math.max(price2, 1e-12));
  // (A1 + A2) generic design and a loaded target
  const ds3 = gblup(K, X, l, x0), dp3 = gblup(Kp, X, lp, x0);
  const price3 = pmse(Kp, lp, vp, ds3) - pmse(Kp, lp, vp, dp3);
  worst3 = Math.max(worst3, Math.abs(qmax(H1, mv(G, sub(mv(T_(A), ds3), g)), null) - price3) / Math.max(price3, 1e-12));
}
P(`\nPart A (random K, A, G with no sign condition, K' > 0; ${nPD} worlds): max rel. gap formula vs exact price:`);
P(`  (A1) any design, H = G + (A'PA)^{-1}, unconstrained:        ${worst1.toExponential(1)}   (H not PD in ${nHneg} worlds)`);
P(`  (A2) design X = AB, target loading g, a* -> a* - g:        ${worst2.toExponential(1)}`);
P(`  (A1+A2) any design and target loading g:                    ${worst3.toExponential(1)}`);

// ---------- Part B: CAS paid, accident-year and calendar-year shocks ----------
P(`\nPart B: CAS paid, ${J} companies, ${N} cells; fitted nu = ${nu.toFixed(4)}, tau^2 = ${t2.toFixed(5)}, m = ${m.toFixed(3)} (S181/S194). Target: company level, design 1.`);
const LK = chol(K), Ki1 = cholSolve(LK, cells.map(() => 1)), s1K = sum(Ki1);
const KiA = [...Array(TT).keys()].map((t) => cholSolve(LK, cells.map((c) => (c.t === t ? 1 : 0))));
const Mm = [...Array(TT).keys()].map((t) => [...Array(TT).keys()].map((s) => sum(cells.map((c, i) => (c.t === t ? KiA[s][i] : 0)))));
const Minv = inv(Mm);
const dsAll = [...Array(J).keys()].map((k) => blup(LK, cells.map((c) => (c.c === k ? t2 : 0)), Ki1, s1K));
const aAll = dsAll.map((ds) => [...Array(TT).keys()].map((t) => sum(cells.map((c, i) => (c.t === t ? ds[i] : 0)))));
const share = (k) => sum(cells.filter((c) => c.c === k).map((c) => c.vol)) / sum(cells.map((c) => c.vol));
// calendar-year loadings: AY s, lag a = 1..lagOf(s), calendar index s + a - 1
const L = [...Array(TT).keys()].map((s) => { const r = Array(TT).fill(0), la = lagOf(s); for (let a = 1; a <= la; a++) r[s + a - 1] = m * (pa(a) - (a > 1 ? pa(a - 1) : 0)) / pa(la); return r; });
const LLt = mm(L, T_(L));
// moment estimate of a common accident-year shock: residuals about each company's v-weighted mean
const byCo = [...Array(J).keys()].map((k) => cells.filter((c) => c.c === k));
const Uc = (c) => d0.X[c.c][c.t], wt = byCo.map((cs) => { const V = sum(cs.map((c) => c.vol)); const a = Array(TT).fill(0); cs.forEach((c) => (a[c.t] = c.vol / V)); return a; });
const res = byCo.map((cs, k) => { const mk = sum(cs.map((c) => wt[k][c.t] * Uc(c))); const r = Array(TT).fill(null); cs.forEach((c) => (r[c.t] = Uc(c) - mk)); return r; });
function estC(keep, unit) {
  let numC = 0, denC = 0;
  for (const i of keep) for (const j of keep) if (i < j) {
    const aa = dot(wt[i], wt[j]);
    for (let s = 0; s < TT; s++) if (res[i][s] !== null && res[j][s] !== null) {
      const om = unit ? 1 : Math.sqrt(wt[i][s] * wt[j][s]);
      numC += om * res[i][s] * res[j][s]; denC += om * (1 - wt[i][s] - wt[j][s] + aa);
    }
  }
  return numC / denC;
}
const allCo = [...Array(J).keys()], bySize = allCo.slice().sort((x, y) => share(y) - share(x));
const cHat = estC(allCo, false);
const ayRes = [...Array(TT).keys()].map((t) => { let a = 0, b = 0; byCo.forEach((cs, k) => cs.forEach((c) => { if (c.t === t) { a += c.vol * res[k][t]; b += c.vol; } })); return a / b; });
P(`moment estimate of a common accident-year shock variance (cross-company residual products, unbiased for any noise law under the shock model): c = ${cHat.toExponential(3)} (sd ${cHat > 0 ? Math.sqrt(cHat).toFixed(4) : 'n/a'}); it also absorbs the pooled-pattern error (Finding 91)`);
P(`  subsets: top 20 companies ${estC(bySize.slice(0, 20), false).toExponential(2)}, the rest ${estC(bySize.slice(20), false).toExponential(2)}, unit pair weights ${estC(allCo, true).toExponential(2)}`);
P(`  volume-weighted mean residual by accident year 1988..1997: ${ayRes.map((x) => x.toFixed(3)).join(' ')}`);
const q3 = (arr) => { const v = arr.slice().sort((x, y) => x - y); return [v[0], v[Math.floor(v.length / 2)], v[v.length - 1]]; };
const fmt = (t) => t.map((x) => x.toExponential(2)).join(' / ');
for (const [name, Gbase] of [['accident-year shock, G = c I', [...Array(TT).keys()].map((i) => [...Array(TT).keys()].map((j) => (i === j ? 1 : 0)))], ['calendar-year shock, G = c L L\'', LLt]]) {
  P(`\n== ${name} ==`);
  const sds = [0.01, 0.02, 0.05, 0.1].concat(name.startsWith('acc') && cHat > 0 ? [Math.sqrt(cHat)] : []);
  for (const sd of sds) {
    const G = Gbase.map((r) => r.map((x) => sd * sd * x));
    const H = G.map((r, t) => r.map((x, s) => x + Minv[t][s]));
    const rows = dsAll.map((ds, k) => {
      const a = aAll[k], own = dot(a, mv(G, a)), price = qmax(H, mv(G, a), [[...Array(TT)].map(() => 1)].length ? T_([Array(TT).fill(1)]) : null);
      const mseK = dot(ds, mv(K, ds)) - 2 * t2 * sum(cells.map((c, i) => (c.c === k ? ds[i] : 0))) + t2;
      return { k, price, rel: price / (mseK + own), own: own / (mseK + own), sh: share(k), contrast: Math.sqrt(sum(a.map((x) => (x - 1 / TT) ** 2))) };
    });
    const big = rows.slice().sort((x, y) => y.sh - x.sh)[0];
    P(`sd ${sd.toFixed(4)}: shock's own cost a*'Ga*/MSE ${fmt(q3(rows.map((r) => r.own)))}; price/MSE min/median/max ${fmt(q3(rows.map((r) => r.rel)))}; largest company ${big.rel.toExponential(2)}`);
  }
  // exact check of the T-dim formula at sd 0.05 by a dense solve for 3 companies
  const sd = 0.05, G = Gbase.map((r) => r.map((x) => sd * sd * x));
  const Ef = cells.map((a) => cells.map((b) => G[a.t][b.t])), Kp = add(K, Ef), LKp = chol(Kp), Ki1p = cholSolve(LKp, cells.map(() => 1)), s1p = sum(Ki1p);
  const H = G.map((r, t) => r.map((x, s) => x + Minv[t][s]));
  let gap = 0;
  for (const k of [0, Math.floor(J / 2), J - 1]) {
    const l = cells.map((c) => (c.c === k ? t2 : 0)), ds = dsAll[k], dp = blup(LKp, l, Ki1p, s1p);
    const pr = (dot(ds, mv(Kp, ds)) - 2 * dot(ds, l)) - (dot(dp, mv(Kp, dp)) - 2 * dot(dp, l));
    gap = Math.max(gap, Math.abs(qmax(H, mv(G, aAll[k]), T_([Array(TT).fill(1)])) - pr) / pr);
  }
  P(`dense-solve check at sd 0.05 (3 companies): max rel. gap ${gap.toExponential(1)}`);
}
// period totals of d*: how unequal are they (what drives the price)?
P(`\nperiod totals a* of d* (AY 1988..1997), median company: ${aAll[Math.floor(J / 2)].map((x) => x.toFixed(3)).join(' ')}`);
P(`largest company:                                       ${aAll[dsAll.map((_, k) => k).sort((x, y) => share(y) - share(x))[0]].map((x) => x.toFixed(3)).join(' ')}`);
P(`calendar loadings L/m, row AY 1997 / 1993 / 1988: ${[9, 5, 0].map((s) => L[s].map((x) => (x / m).toFixed(2)).join(' ')).join(' | ')}`);

// ---------- Part C: crossed levels, a one-way (row) model used when a column term beta^2 [same column] is present ----------
P(`\nPart C: crossed table 4 rows x 3 columns, alpha^2 = 1, beta^2 = 0.5, gamma^2 = 0.2, noise sigma^2/w; working model drops the column term.`);
for (const [name, wf] of [['balanced, w = 1', () => 1], ['unbalanced, w in (0.2, 5)', () => Math.exp(3.2 * rnd())]]) {
  const cl = []; for (let r = 0; r < 4; r++) for (let c = 0; c < 3; c++) cl.push({ r, c, w: wf() });
  const n = cl.length, Kw = cl.map((a) => cl.map((b) => (a.r === b.r ? 1 : 0) + (a === b ? 0.2 + 1 / a.w : 0)));
  const Z = cl.map((a) => [0, 1, 2].map((c) => (a.c === c ? 1 : 0))), G = [0, 1, 2].map((i) => [0, 1, 2].map((j) => (i === j ? 0.5 : 0)));
  const Kp = add(Kw, mm(mm(Z, G), T_(Z))), X = cl.map(() => [1]), Ki = inv(Kw), M = mm(mm(T_(Z), Ki), Z), H = add(G, inv(M)), B = [[1], [1], [1]];
  const rowP = [], cellP = [];
  for (let r = 0; r < 4; r++) { // target: row level (g = 0)
    const l = cl.map((a) => (a.r === r ? 1 : 0)), ds = gblup(Kw, X, l, [1]), dp = gblup(Kp, X, l, [1]);
    const pr = pmse(Kp, l, 1, ds) - pmse(Kp, l, 1, dp); rowP.push([pr, qmax(H, mv(G, mv(T_(Z), ds)), B), pmse(Kp, l, 1, ds)]);
  }
  for (let i = 0; i < n; i++) { // target: cell level mu_i (loads the column term: g = e_col)
    const l = cl.map((a) => (a.r === cl[i].r ? 1 : 0) + (a === cl[i] ? 0.2 : 0)), g = [0, 1, 2].map((c) => (c === cl[i].c ? 1 : 0));
    const lp = add([l], [mv(Z, mv(G, g))])[0], ds = gblup(Kw, X, l, [1]), dp = gblup(Kp, X, lp, [1]);
    const v = 1.2 + 0.5, pr = pmse(Kp, lp, v, ds) - pmse(Kp, lp, v, dp);
    cellP.push([pr, qmax(H, mv(G, sub(mv(T_(Z), ds), g)), B), pmse(Kp, lp, v, ds)]);
  }
  const gapR = Math.max(...rowP.map(([a, b]) => Math.abs(a - b))), gapC = Math.max(...cellP.map(([a, b]) => Math.abs(a - b) / a));
  P(`${name}: row targets price/MSE max ${Math.max(...rowP.map(([a, , c]) => a / c)).toExponential(2)} (formula gap ${gapR.toExponential(1)}); ` +
    `cell targets price/MSE min/max ${Math.min(...cellP.map(([a, , c]) => a / c)).toFixed(3)} / ${Math.max(...cellP.map(([a, , c]) => a / c)).toFixed(3)} (formula rel. gap ${gapC.toExponential(1)})`);
}
