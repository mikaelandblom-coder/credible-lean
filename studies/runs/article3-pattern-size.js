// S193: how far a pooled, fitted development pattern can move the volume rule w p of article 3 (Proposition 5.1, Remark 5.4), on the CAS
// workers' compensation triangles of S181. No simulation: the size of the perturbation, from Finding 91's first-order pattern covariance.
// Run: node studies/runs/article3-pattern-size.js (output article3-pattern-size.out.txt). Same data, floor, companies and link ratios as S181.
//
// Setting (Finding 91 (i), (iv), (v)): the pricing data are each company's chain-ladder ultimates U_jt = X_jt / p_hat_t (one per accident
// year, latest diagonal), the pattern pooled over all companies. With levels around a common mean m and the noise of the volume rule,
// Var(U_jt | level) = nu / (w_jt p_t), the pattern adds (first order) m^2 Gamma_ts to every pair of cells (i,t), (j,s), the same for all
// companies, Gamma_ts = v of the older year (additive increments, Gamma^add) or of the newer year (chain-ladder mean, Gamma^CL, (v)), with
// m^2 v_t / nu = g_t = sum_{k >= a_t} (1 / W_k)(1 / Y_k - 1 / Y_{k+1}), W_k the premium entering link k, Y_k the developed share at lag k
// (one nu and one m for every row; W in $M). Chain ladder keeps the mean (E[1/p_hat] = 1/p under Mack's model), so the weights of the
// known-pattern model stay unbiased and only the covariance changes: K' = K + E, E = m^2 (1 1' (x) Gamma) + (Hadamard terms tau^2 (I (x) Gamma)
// + Gamma_tt on the noise). eps = spectral radius of D^{-1/2} E D^{-1/2}, D the noise diagonal, bounds |d'Ed| <= eps d'Dd <= eps Var(d'U - L)
// for every d and a target L independent of the pattern. Finding 91 (vii): the price of keeping the known-pattern weights d* is exactly
// h'Ed*, h = d* - d'*, and for E >= 0 at most eps/(1 + eps) * d*'Ed* (eps here is an upper bound for the eps of (vii), taken over h with 1'h = 0).
// Kantorovich with a = 1 - eps, A = 1 + eps would give eps^2/(1 - eps^2) of the best error: useless at the eps found below.
// Paid triangle only: the incurred pattern is not increasing (p > 1 at every lag), and Finding 91's Gamma assumes increments with the pattern's sign.
// The shared part's spectrum: D^{-1/2}(1 1' (x) Gamma)D^{-1/2} = U Gamma U' with U'U = diag(P_t), P_t = p_t sum_j w_jt / nu, so its
// nonzero eigenvalues are those of diag(sqrt P) Gamma diag(sqrt P).
'use strict';
const E = require('../../app/engine.js');
const fs = require('fs'), path = require('path');
const sum = (x) => x.reduce((a, b) => a + b, 0);
const out = []; const P = (s = '') => { out.push(s); console.log(s); };
const rowsAll = fs.readFileSync(path.join(__dirname, '../data/cas-wkcomp-lags.csv'), 'utf8').split('\n')
  .filter((l) => l && !l.startsWith('#') && !l.startsWith('GR')).map((l) => l.split(',').map(Number));
const cos = [...new Set(rowsAll.map((r) => r[0]))], cidx = new Map(cos.map((g, j) => [g, j])), JJ = cos.length, TT = 10, T0 = 1988, FLOOR = 0.1;

// symmetric eigenvalues (cyclic Jacobi), small matrices only
function eigSym(A0) {
  const n = A0.length, A = A0.map((r) => r.slice());
  for (let sweep = 0; sweep < 100; sweep++) {
    let off = 0; for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) off += A[i][j] ** 2;
    if (off < 1e-30) break;
    for (let p = 0; p < n; p++) for (let q = p + 1; q < n; q++) {
      if (Math.abs(A[p][q]) < 1e-300) continue;
      const th = (A[q][q] - A[p][p]) / (2 * A[p][q]), t = Math.sign(th || 1) / (Math.abs(th) + Math.sqrt(th * th + 1)), c = 1 / Math.sqrt(t * t + 1), s = t * c;
      for (let k = 0; k < n; k++) { const akp = A[k][p], akq = A[k][q]; A[k][p] = c * akp - s * akq; A[k][q] = s * akp + c * akq; }
      for (let k = 0; k < n; k++) { const apk = A[p][k], aqk = A[q][k]; A[p][k] = c * apk - s * aqk; A[q][k] = s * apk + c * aqk; }
    }
  }
  return A.map((r, i) => r[i]);
}

function run(col, name) {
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
  const d = { X: ids.map((j) => [...Array(TT).keys()].map((s) => U(j, s) ?? 0)), w: ids.map((j) => [...Array(TT).keys()].map((s) => w(j, s) * pp(s))) };
  const fit = E.fitBS(d), nu = fit.sigma2, t2 = fit.tau2, mbar = sum(d.X.map((r, j) => sum(r.map((x, s) => x * d.w[j][s])))) / sum(d.w.map(sum));
  // g_t = m^2 v_t / nu for accident year s (lag a = 10 - s); lag 10 (s = 0) is developed: g = 0
  const g = [...Array(TT).keys()].map((s) => { const a = lagOf(s); let v = 0; for (let k = a; k <= 9; k++) v += (1 / Wk[k]) * (1 / pa(k) - 1 / pa(k + 1)); return v; });
  const Pt = [...Array(TT).keys()].map((s) => pp(s) * sum(ids.map((j) => w(j, s))));
  const shared = (kind) => {
    const G = g.map((gt, t) => g.map((gs, s) => (kind === 'add' ? Math.min(gt, gs) : Math.max(gt, gs))));
    const A = G.map((r, t) => r.map((x, s) => Math.sqrt(Pt[t]) * x * Math.sqrt(Pt[s])));
    const ev = eigSym(A); return Math.max(...ev.map(Math.abs));
  };
  const epsAdd = shared('add'), epsCL = shared('CL');
  // per company: its own cells against the shared part (the scale that moves its within-cohort weights): max_t g_t w_jt p_t
  const perCo = ids.map((j) => Math.max(...[...Array(TT).keys()].map((s) => g[s] * w(j, s) * pp(s)))).sort((a, b) => b - a);
  // Hadamard parts: noise x (1 + Gamma_tt): Gamma_tt = nu g_t / m^2; level block tau^2 Gamma within a company, relative to its noise
  const epsD = (nu / mbar ** 2) * Math.max(...g);
  const epsTau = (t2 / mbar ** 2) * Math.max(...ids.map((j) => sum([...Array(TT).keys()].map((s) => g[s] * w(j, s) * pp(s)))));
  P(`\n== ${name} triangle (${ids.length} companies, cutoff 1997) ==`);
  P('developed share p by accident year 1997..1989: ' + [9, 8, 7, 6, 5, 4, 3, 2, 1].map((s) => pp(s).toFixed(3)).join(' '));
  P(`premium entering link k = 1..9 ($M): ` + Wk.slice(1).map((x) => x.toFixed(0)).join(' '));
  P(`fitted nu = ${nu.toFixed(4)}, tau^2 = ${t2.toFixed(5)}, portfolio mean m = ${mbar.toFixed(3)}`);
  P('g_t = m^2 v_t / nu (1/$M), accident year 1997..1989: ' + [9, 8, 7, 6, 5, 4, 3, 2, 1].map((s) => g[s].toExponential(2)).join(' '));
  P(`shared part, spectral radius eps: Gamma^add ${epsAdd.toFixed(4)}, Gamma^CL ${epsCL.toFixed(4)}`);
  P(`  (the whole youngest year against the pattern's volume: (1 - p_1) sum_j w_j,1997 / W_1 = ${((1 - pp(9)) * sum(ids.map((j) => w(j, 9))) / Wk[1]).toFixed(4)})`);
  P(`per company, max_t g_t w_jt p_t (largest five): ${perCo.slice(0, 5).map((x) => x.toFixed(4)).join(' ')}; median ${perCo[Math.floor(perCo.length / 2)].toExponential(2)}`);
  P(`Hadamard parts: noise (Gamma_tt) ${epsD.toExponential(2)}, level block (tau^2 Gamma) ${epsTau.toExponential(2)}`);
  const eps = epsAdd + epsD + epsTau;
  P(`eps (additive increments, all parts) = ${eps.toFixed(4)}: price of keeping w p <= eps/(1 + eps) = ${(eps / (1 + eps)).toFixed(3)} of the pattern's own cost d*'Ed*`);
  P('  (Kantorovich on the whole error would allow ' + (100 * eps ** 2 / (1 - eps ** 2)).toFixed(1) + ' %: too loose; under the chain-ladder mean E is not >= 0, bound open)');
}
P('S193: size of a pooled pattern\'s error against the volume rule w p (article 3, Remark 5.4; Finding 91 (vii)).');
run(5, 'paid');
fs.writeFileSync(path.join(__dirname, 'article3-pattern-size.out.txt'), out.join('\n') + '\n');
