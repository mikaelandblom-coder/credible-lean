// S194: the exact price of keeping the volume rule w p under a pooled fitted pattern (Finding 91 (vii) (b)-(d)), CAS paid, S181's fitted moments.
// Run: node studies/runs/article3-pattern-price.js (output article3-pattern-price.out.txt). Same data, floor, companies, links and fit as S181 / S193.
//
// Model (S193's header): cells (j, t) with U_jt the chain-ladder ultimate, K = block-diagonal BS covariance tau^2 1 1' + diag(nu / (w_jt p_t)) per company,
// design 1 (collective mean estimated), target the level mu_k of company k (l = tau^2 on k's cells). The pooled pattern adds
//   E = m^2 (1 1' (x) Gamma)                [shared part, E = A G A', A the cell -> period aggregation, G = m^2 Gamma]
//     + tau^2 (I (x) Gamma) + Gamma_tt nu/(w p) on the diagonal   [Hadamard parts]
// with Gamma = Gamma^add (v of the older year) or Gamma^CL (v of the newer year, Finding 91 (v); not >= 0).
// For each target k: d* = BLUP(K), d'* = BLUP(K' = K + E) by dense solves (one Cholesky of K', 83 right-hand sides), price = MSE_K'(d*) - MSE_K'(d'*),
// checked against the identity h'E d* (h = d* - d'*) and against the T-dimensional formula of Finding 91 (vii) (shared part only):
//   price = max over contrasts alpha (1'alpha = 0) of 2 alpha'G a* - alpha'(G + M^{-1}) alpha,   a* = A'd* (period totals of d*), M = A'K^{-1}A.
// Also: the change in company k's own within-year proportions (the volume rule itself) and the bound eps/(1+eps) d*'Ed* of S193.
'use strict';
const E = require('../../app/engine.js');
const fs = require('fs'), path = require('path');
const sum = (x) => x.reduce((a, b) => a + b, 0);
const out = []; const P = (s = '') => { out.push(s); console.log(s); };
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
P(`S194: exact price of keeping the volume rule w p under a pooled fitted pattern (Finding 91 (vii) (b)-(d)); CAS paid, ${J} companies, ${N} cells.`);
P(`fitted nu = ${nu.toFixed(4)}, tau^2 = ${t2.toFixed(5)}, m = ${m.toFixed(3)} (S181/S193)`);
const LK = chol(K), Ki1 = cholSolve(LK, cells.map(() => 1)), s1K = sum(Ki1);
// M = A'K^{-1}A (T x T): columns K^{-1}A e_t
const KiA = [...Array(TT).keys()].map((t) => cholSolve(LK, cells.map((c) => (c.t === t ? 1 : 0))));
const M = [...Array(TT).keys()].map((t) => [...Array(TT).keys()].map((s) => sum(cells.map((c, i) => (c.t === t ? KiA[s][i] : 0)))));
const Minv = inv(M);
const mse = (Km, d, l) => dot(d, mv(Km, d)) - 2 * dot(d, l) + t2;

for (const kind of ['add', 'CL']) {
  const Gm = Gam(kind), G = Gm.map((r) => r.map((x) => m * m * x));
  for (const hadamard of [false, true]) {
    const Ef = cells.map((a) => cells.map((b) => m * m * Gm[a.t][b.t] + (hadamard ? (a.c === b.c ? t2 * Gm[a.t][b.t] : 0) + (a === b ? (nu / a.vol) * Gm[a.t][a.t] : 0) : 0)));
    const Kp = K.map((r, i) => r.map((x, j) => x + Ef[i][j]));
    const LKp = chol(Kp);
    P(`\n== Gamma^${kind}, ${hadamard ? 'shared + Hadamard parts' : 'shared part only'} ==  K' positive definite: ${LKp ? 'yes' : 'NO'}`);
    if (!LKp) continue;
    const Ki1p = cholSolve(LKp, cells.map(() => 1)), s1p = sum(Ki1p);
    const rows = [];
    for (let k = 0; k < J; k++) {
      const l = cells.map((c) => (c.c === k ? t2 : 0));
      const ds = blup(LK, l, Ki1, s1K), dp = blup(LKp, l, Ki1p, s1p);
      const h = ds.map((x, i) => x - dp[i]);
      const mseS = mse(Kp, ds, l), mseP = mse(Kp, dp, l), price = mseS - mseP;
      const ident = dot(h, mv(Ef, ds)), own = dot(ds, mv(Ef, ds));
      // T-dim formula (shared part): price = (G a)' Q (G a), Q = N - N1(1'N1)^{-1}1'N, N = (G + M^{-1})^{-1}
      const a = [...Array(TT).keys()].map((t) => sum(cells.map((c, i) => (c.t === t ? ds[i] : 0))));
      const Nn = inv(G.map((r, t) => r.map((x, s) => x + Minv[t][s]))), Ga = mv(G, a), N1 = Nn.map(sum), s11 = sum(N1);
      const tform = dot(Ga, mv(Nn, Ga)) - dot(N1, Ga) ** 2 / s11;
      // own-year proportions of company k (the volume rule): total variation distance between d*_k / sum and d'*_k / sum
      const idx = cells.map((c, i) => (c.c === k ? i : -1)).filter((i) => i >= 0);
      const zs = sum(idx.map((i) => ds[i])), zp = sum(idx.map((i) => dp[i]));
      const tv = 0.5 * sum(idx.map((i) => Math.abs(ds[i] / zs - dp[i] / zp)));
      const share = sum(idx.map((i) => cells[i].vol)) / sum(cells.map((c) => c.vol));
      // shape: d'*_kt = (w_kt p_t / nu)(kappa'_k - (G a')_t), a' = A'd'* (exact for the shared part): check, and bound the shape error
      const ap = [...Array(TT).keys()].map((t) => sum(cells.map((c, i) => (c.t === t ? dp[i] : 0)))), del = mv(G, ap);
      const Wk_ = sum(idx.map((i) => cells[i].vol)), kap = idx.map((i) => (nu * dp[i]) / cells[i].vol + del[cells[i].t]);
      const kapGap = (Math.max(...kap) - Math.min(...kap)) / Math.abs(kap[0]);
      const shapeErr = Math.max(...idx.map((i) => Math.abs((dp[i] / zp) / (ds[i] / zs) - 1)));
      const dIdx = idx.map((i) => del[cells[i].t]), spread = Math.max(...dIdx) - Math.min(...dIdx);
      const bExact = (spread * Wk_) / (nu * zp), v1 = nu * g[TT - 1] / m ** 2, bApprox = m * m * v1 * (1 / t2 + Wk_ / nu);
      const apMin = Math.min(...ap), apL1 = sum(ap.map(Math.abs));
      rows.push({ k, price, rel: price / mseS, ident, tform, own, ownRel: own / mseS, tv, zs, zp, share, kapGap, shapeErr, bExact, bApprox, apMin, apL1 });
    }
    const q = (arr, f) => { const v = arr.map(f).sort((x, y) => x - y); return [v[0], v[Math.floor(v.length / 2)], v[v.length - 1]]; };
    const fmt = (t) => t.map((x) => x.toExponential(2)).join(' / ');
    P(`price / MSE_K'(d*)                      min / median / max: ${fmt(q(rows, (r) => r.rel))}`);
    P(`price / d*'E d* (pattern's own cost)    min / median / max: ${fmt(q(rows, (r) => r.price / r.own))}   (S193 bound eps/(1+eps) = 0.247, additive only)`);
    P(`d*'E d* / MSE_K'(d*)                    min / median / max: ${fmt(q(rows, (r) => r.ownRel))}`);
    P(`identity h'E d* vs price, max rel. gap: ${Math.max(...rows.map((r) => Math.abs(r.ident - r.price) / r.price)).toExponential(1)}` +
      (hadamard ? '' : `;  T-dim formula vs price, max rel. gap: ${Math.max(...rows.map((r) => Math.abs(r.tform - r.price) / r.price)).toExponential(1)}`));
    P(`own-year proportions (volume rule), total variation d* vs d'*: min / median / max: ${fmt(q(rows, (r) => r.tv))}`);
    P(`own total weight z: d* vs d'*, max |change|: ${Math.max(...rows.map((r) => Math.abs(r.zs - r.zp))).toExponential(2)}`);
    if (!hadamard) {
      P(`shape form d'*_kt = (w_kt p_t/nu)(kappa'_k - (G a')_t): max rel. spread of kappa'_k over a company's years ${Math.max(...rows.map((r) => r.kapGap)).toExponential(1)} (exact if ~1e-10)`);
      P(`own-year shape error max_t |pi'_kt/pi_kt - 1|  min / median / max: ${fmt(q(rows, (r) => r.shapeErr))}`);
      P(`  bound spread(G a') W_k/(nu s'_k):              min / median / max: ${fmt(q(rows, (r) => r.bExact))}; holds for all: ${rows.every((r) => r.shapeErr <= r.bExact * (1 + 1e-9))}`);
      P(`  first-order bound m^2 v_1 (1/tau^2 + W_k/nu):  min / median / max: ${fmt(q(rows, (r) => r.bApprox))}; holds for all: ${rows.every((r) => r.shapeErr <= r.bApprox)}`);
      P(`  period totals a' of d'*: min entry ${Math.min(...rows.map((r) => r.apMin)).toExponential(2)}, max |a'|_1 ${Math.max(...rows.map((r) => r.apL1)).toFixed(4)}`);
    }
    const big = rows.slice().sort((x, y) => y.share - x.share).slice(0, 3), small = rows.slice().sort((x, y) => x.share - y.share).slice(0, 3);
    P('largest three companies (volume share, price/MSE, TV): ' + big.map((r) => `${(100 * r.share).toFixed(1)}% ${r.rel.toExponential(2)} ${r.tv.toExponential(1)}`).join('; '));
    P('smallest three companies (volume share, price/MSE, TV): ' + small.map((r) => `${(100 * r.share).toFixed(3)}% ${r.rel.toExponential(2)} ${r.tv.toExponential(1)}`).join('; '));
  }
}
fs.writeFileSync(path.join(__dirname, 'article3-pattern-price.out.txt'), out.join('\n') + '\n');
