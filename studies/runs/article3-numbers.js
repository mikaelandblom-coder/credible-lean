// Article 3 (paper/journal/a3/article.tex): every number printed in the article, and the identities its propositions state,
// recomputed from the model (no simulation). Run: node studies/runs/article3-numbers.js (output: article3-numbers.out.txt).
//
// Part A, "what aggregation costs" (cells μ_jt, covariance K̄; target: the level μ_k of cohort k = 0; τ² = 1, s² = 1):
//   noise model (M2):    cov of the noise of cells (i,s), (j,t) = δ_st ρ_ij σ_is σ_jt, σ_jt² = s²/w_jt     (ρ_ii = 1)
//   noise model (shock): cov of the noise of cells (i,s), (j,t) = δ_st (c + δ_ij s²/w_jt)                   (c = shock variance)
//   cell-level BLUP d* (weights sum to one, K̄d − ℓ constant); cohort-mean rule d = Ac, A = volume shares w_jt/w_j*, c the best
//   weights on the means; price = (Ac − d*)ᵀK̄(Ac − d*), also computed as MSE(Ac) − MSE(d*) (they must agree).
//   Theorem 3.1(iii) is checked too: the price is zero iff (K̄Ac*)_(i,s) does not depend on s for every cohort i.
// Part B, "immature years": Proposition 5.1 (chain-ladder ultimates lose nothing), Corollary 5.3 (a year's ultimate), Proposition 5.2
//   (Bornhuetter–Ferguson shrinks twice) on random instances, and the worked examples of Section 5.
'use strict';

// ---------- linear algebra ----------
function solveMat(A, B) { // A X = B, B an n×m matrix (array of rows); Gauss–Jordan with partial pivoting
  const n = A.length, m = B[0].length, M = A.map((r, i) => [...r, ...B[i]]);
  for (let c = 0; c < n; c++) {
    let p = c; for (let r = c + 1; r < n; r++) if (Math.abs(M[r][c]) > Math.abs(M[p][c])) p = r;
    [M[c], M[p]] = [M[p], M[c]];
    for (let r = 0; r < n; r++) if (r !== c) { const f = M[r][c] / M[c][c]; for (let k = c; k < n + m; k++) M[r][k] -= f * M[c][k]; }
  }
  return M.map((r, i) => r.slice(n).map((v) => v / r[i]));
}
const solve = (A, b) => solveMat(A, b.map((v) => [v])).map((r) => r[0]);
const mv = (K, x) => K.map((r) => r.reduce((s, v, j) => s + v * x[j], 0));
const dot = (x, y) => x.reduce((s, v, i) => s + v * y[i], 0);
const sum = (x) => x.reduce((a, b) => a + b, 0);
const vsub = (x, y) => x.map((v, i) => v - y[i]);
const T_ = (A) => A[0].map((_, j) => A.map((r) => r[j]));
const mm = (A, B) => A.map((r) => B[0].map((_, j) => r.reduce((s, v, k) => s + v * B[k][j], 0)));
// best unbiased weights d (sum 1) for target covariances l: K d − l constant
function blup(K, l) {
  const n = K.length, one = Array(n).fill(1), Kl = solve(K, l), K1 = solve(K, one);
  const b = K1.map((v) => v / sum(K1)); // GLS weights
  return Kl.map((v, i) => v + (1 - sum(Kl)) * b[i]);
}
const mse = (K, l, vy, d) => dot(d, mv(K, d)) - 2 * dot(d, l) + vy;
const maxabs = (x) => Math.max(...x.map(Math.abs));
let worst = 0; const chk = (name, err, tol = 1e-8) => { worst = Math.max(worst, err); if (!(err < tol)) throw new Error(`${name}: ${err}`); };

// ---------- Part A ----------
function cellsWorld(model, w, par, tau2 = 1, s2 = 1) {
  const J = w.length, T = w[0].length, N = J * T, id = (j, t) => j * T + t;
  const K = Array.from({ length: N }, () => Array(N).fill(0));
  for (let i = 0; i < J; i++) for (let j = 0; j < J; j++) for (let s = 0; s < T; s++) for (let t = 0; t < T; t++) {
    let v = i === j ? tau2 : 0;
    if (s === t) v += model === 'M2'
      ? (i === j ? 1 : par) * Math.sqrt(s2 / w[i][s]) * Math.sqrt(s2 / w[j][t])
      : par + (i === j ? s2 / w[j][t] : 0);
    K[id(i, s)][id(j, t)] = v;
  }
  const A = Array.from({ length: N }, () => Array(J).fill(0));
  for (let j = 0; j < J; j++) { const ws = sum(w[j]); for (let t = 0; t < T; t++) A[id(j, t)][j] = w[j][t] / ws; }
  return { K, A, J, T, N, id, tau2 };
}
function price(wd, k = 0) {
  const { K, A, J, T, N, id, tau2 } = wd;
  const l = Array(N).fill(0); for (let t = 0; t < T; t++) l[id(k, t)] = tau2;
  const dstar = blup(K, l), Kx = mm(mm(T_(A), K), A), lx = mm(T_(A), l.map((v) => [v])).map((r) => r[0]);
  const c = blup(Kx, lx), dc = A.map((r) => dot(r, c));
  const mseCell = mse(K, l, tau2, dstar), mseMeans = mse(K, l, tau2, dc);
  const diff = vsub(dc, dstar), quad = dot(diff, mv(K, diff));
  chk('price: quadratic form = difference of MSEs', Math.abs(quad - (mseMeans - mseCell)));
  chk('price: MSE of the means rule from the aggregated moments', Math.abs(mse(Kx, lx, tau2, c) - mseMeans));
  // Theorem 3.1(iii): zero iff K̄Ac* is constant over the periods of each cohort
  const g = mv(K, dc); let spread = 0;
  for (let i = 0; i < J; i++) { const col = []; for (let t = 0; t < T; t++) col.push(g[id(i, t)]); spread = Math.max(spread, Math.max(...col) - Math.min(...col)); }
  const zero = quad < 1e-12 * mseCell, flat = spread < 1e-9;
  if (zero !== flat) throw new Error(`Theorem 3.1(iii) fails: price ${quad}, spread ${spread}`);
  return { pct: 100 * quad / mseCell, mseCell, mseMeans, sd: 100 * (Math.sqrt(mseMeans / mseCell) - 1), spread };
}

const out = [];
const P = (s = '') => { out.push(s); console.log(s); };
const f = (x, d = 1) => x.toFixed(d);

P('Article 3, Part A: the price of aggregating cells to cohort means (target: cohort 1; tau^2 = s^2 = 1).');
P('price = excess MSE of the best rule on the cohort means over the best rule on the cells, in % of the cells-rule MSE;');
P('typical error = % more typical error (square root of the MSE ratio).');
const worlds = [
  ['crossing shares (1,4;4,1)', [[1, 4], [4, 1]]],
  ['crossing shares (1,9;9,1)', [[1, 9], [9, 1]]],
  ['proportional volumes (1,2;2,4)', [[1, 2], [2, 4]]],
  ['constant volumes (1,1;4,4)', [[1, 1], [4, 4]]],
  ['20% growth vs flat, 5 years', [[1, 1.2, 1.44, 1.728, 2.0736], [1, 1, 1, 1, 1]]],
  ['mild drift (1,1.5;1.5,1)', [[1, 1.5], [1.5, 1]]],
];
P('\n(M2): noise correlation rho fixed, noise variance s^2/w');
P('world                            rho   price %   typical error %   cells MSE   means MSE');
for (const [name, w] of worlds) for (const rho of [0, 0.3, 0.6, 0.9]) {
  const r = price(cellsWorld('M2', w, rho));
  P(`${name.padEnd(32)} ${String(rho).padEnd(4)} ${f(r.pct, 2).padStart(8)} ${f(r.sd, 2).padStart(12)} ${f(r.mseCell, 4).padStart(14)} ${f(r.mseMeans, 4).padStart(10)}`);
}
P('\n(shock): common shock of variance c in every period, noise variance s^2/w on top; c = 0.3, 0.6 (cohort means = volume-weighted means)');
P('world                            c     price %   typical error %   cells MSE   means MSE');
for (const [name, w] of worlds) for (const c of [0, 0.3, 0.6]) {
  const r = price(cellsWorld('shock', w, c));
  P(`${name.padEnd(32)} ${String(c).padEnd(4)} ${f(r.pct, 2).padStart(8)} ${f(r.sd, 2).padStart(12)} ${f(r.mseCell, 4).padStart(14)} ${f(r.mseMeans, 4).padStart(10)}`);
}
// the same volumes, the two models matched at one period's covariance: rho = c/(c + 1/w) is not constant over periods, so the models differ
P('\nTheorem 3.1(iii) held (price zero iff K A c* constant over each cohort\'s periods) in every world above.');

// random worlds: Theorem 3.1 (identity) and the lossless conditions of Corollary 3.2
let rnd = (() => { let a = 12345; return () => { a |= 0; a = (a + 0x6D2B79F5) | 0; let t = Math.imul(a ^ (a >>> 15), 1 | a); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; }; })();
let nz = 0, nl = 0;
for (let it = 0; it < 300; it++) {
  const J = 2 + Math.floor(rnd() * 3), T = 2 + Math.floor(rnd() * 3);
  const base = Array.from({ length: J }, () => 0.5 + 3 * rnd());
  const kind = it % 3; // 0 proportional shares (M2 lossless), 1 constant volumes (both models lossless), 2 arbitrary
  const prof = Array.from({ length: T }, () => 0.5 + 2 * rnd());
  const wf = Array.from({ length: J }, (_, j) => Array.from({ length: T }, (_, t) =>
    kind === 0 ? base[j] * prof[t] : kind === 1 ? base[j] : 0.3 + 4 * rnd()));
  const rho = 0.2 + 0.7 * rnd(), c = 0.2 + 0.6 * rnd();
  const rM = price(cellsWorld('M2', wf, rho)), rS = price(cellsWorld('shock', wf, c));
  if (kind === 0) { chk('proportional volumes, (M2): lossless', rM.pct, 1e-8); nz++; }
  if (kind === 1) { chk('constant volumes, (M2): lossless', rM.pct, 1e-8); chk('constant volumes, shock: lossless', rS.pct, 1e-8); nz++; }
  if (kind === 0) { if (!(rS.pct > 1e-6)) throw new Error('proportional volumes, shock, expected a price'); nl++; }
}
P(`${nz} random worlds: zero price where Corollary 3.2 says so (proportional volumes under (M2); constant volumes under either model); ` +
  `${nl} random proportional-volume worlds under the shock model all had a positive price.`);

// Remark 3.3: uncorrelated cohorts with an own shock (C = c I, no shared part) and volume-weighted means are not lossless under (S)
{
  const wd = cellsWorld('M2', [[1, 4], [4, 1]], 0); // rho = 0: tau^2 + s^2/w on the diagonal
  for (let j = 0; j < wd.J; j++) for (let t = 0; t < wd.T; t++) wd.K[wd.id(j, t)][wd.id(j, t)] += 0.3;
  const r = price(wd);
  P(`\nRemark 3.3: uncorrelated cohorts with an own shock C = 0.3 I, crossing shares (1,4;4,1), volume-weighted means: price ${f(r.pct, 2)} %` +
    ' (zero only with inverse-variance weights, Corollary 3.2(b)).');
}
// Section 4, "A price in data": a price r is the error of discarding the share f = r/((1+r)z) of one cohort's data (Bühlmann–Straub rate, factor z)
{
  const share = (r, z) => r / ((1 + r) * z);
  for (const z of [0.8, 0.5]) { // check the closed form against the error ratio x/(z + (1-z)x), x = 1/(1-f)
    for (const r of [0.1, 0.01]) { const x = 1 / (1 - share(r, z)); chk('data yardstick', Math.abs(x / (z + (1 - z) * x) - (1 + r))); }
  }
  P(`Section 4 yardstick: price 10% = discarding ${f(100 * share(0.1, 0.8), 0)} % of the data at z = 0.8, ${f(100 * share(0.1, 0.5), 0)} % at z = 0.5; ` +
    `price 1% = ${f(100 * share(0.01, 0.8), 1)} % at z = 0.8, ${f(100 * share(0.01, 0.5), 1)} % at z = 0.5.`);
}

// ---------- Part B ----------
P('\nArticle 3, Part B: immature years.');
// random cell model: rows u with cells i in u, shares y_i, observed share p_u, volumes w_u, noise nu_u, row-level covariance R.
function immWorld(U) {
  const rows = [];
  for (let u = 0; u < U; u++) {
    const m = 1 + Math.floor(rnd() * 3); let y = Array.from({ length: m }, () => 0.1 + rnd()); const ys = sum(y);
    const p = u === 0 ? 0.3 + 0.6 * rnd() : (rnd() < 0.5 ? 1 : 0.3 + 0.6 * rnd()); // row 0: immature
    y = y.map((v) => (v / ys) * p); // observed cells' shares, summing to p
    rows.push({ y, p, w: 0.5 + 3 * rnd(), nu: 0.5 + 2 * rnd() });
  }
  const G = Array.from({ length: U }, () => Array.from({ length: U }, () => rnd() - 0.5)); const R = mm(G, T_(G));
  for (let u = 0; u < U; u++) R[u][u] += 0.2 + rnd();
  const cells = []; rows.forEach((r, u) => r.y.forEach((y, k) => cells.push({ u, y, n: r.nu / (r.w * y) })));
  return { rows, R, cells, U };
}
function sigmaOf(W) { return W.cells.map((a) => W.cells.map((b) => W.R[a.u][b.u] + (a === b ? a.n : 0))); }
for (let it = 0; it < 200; it++) {
  const W = immWorld(2 + Math.floor(rnd() * 3)), { U, R, rows, cells } = W, n = cells.length;
  const Sig = sigmaOf(W);
  // Gamma: cells-by-rows, Gamma_{iu} = y_i/p_u
  const Gm = cells.map((a) => Array.from({ length: U }, (_, u) => (a.u === u ? a.y / rows[u].p : 0)));
  const Kx = mm(mm(T_(Gm), Sig), Gm), delta = rows.map((r) => r.nu / (r.w * r.p));
  const KxExp = R.map((r, i) => r.map((v, j) => v + (i === j ? delta[i] : 0)));
  chk('Prop 5.1: Gamma^T Sigma Gamma = R + diag(nu/(w p))', maxabs(Kx.flat().map((v, i) => v - KxExp.flat()[i])));
  // target: the level of row 1 (any row); l_i = R_{u(i),1}
  const tgt = 1, l = cells.map((a) => R[a.u][tgt]), lx = R.map((r) => r[tgt]), vy = R[tgt][tgt];
  const dstar = blup(Sig, l), astar = blup(Kx, lx);
  chk('Prop 5.1(ii): d* = Gamma a*', maxabs(vsub(dstar, mv(Gm, astar))));
  const a0 = Array.from({ length: U }, () => rnd()); const sa = sum(a0), a = a0.map((v) => v / sa);
  const loss = mse(Sig, l, vy, mv(Gm, a)) - mse(Sig, l, vy, dstar), lossX = dot(vsub(a, astar), mv(Kx, vsub(a, astar)));
  chk('Prop 5.1(i)/(ii): loss of a^T U-hat = (a - a*)^T K_x (a - a*)', Math.abs(loss - lossX));
  chk('Prop 5.1(i): mse(Gamma a) from the ultimates\' moments', Math.abs(mse(Sig, l, vy, mv(Gm, a)) - mse(Kx, lx, vy, a)));
  // Corollary 5.3, row u = 0 (immature, p < 1): target Y_u = all cells of row u (observed and to come) with weights y
  const u = 0, p = rows[u].p, nuw = rows[u].nu / rows[u].w, du = delta[u];
  // observed cells only are data; cells to come: noise uncorrelated with everything else, Var F = (1 - p) nu/w
  const lY = cells.map((c) => R[c.u][u] + (c.u === u ? nuw : 0)), vY = R[u][u] + nuw;
  const dY = blup(Sig, lY), mseY = mse(Sig, lY, vY, dY);
  const lL = cells.map((c) => R[c.u][u]), dL = blup(Sig, lL), mseL = mse(Sig, lL, R[u][u], dL);
  chk('Cor 5.3(i): error of the best predictor of Y_u', Math.abs(mseY - ((1 - p) ** 2 * mseL + (1 - p) * nuw)));
  const cvec = cells.map((c) => (c.u === u ? c.y : 0)); // c^T r = p U-hat_u
  const dBest = cvec.map((v, i) => v + (1 - p) * dL[i]);
  chk('Cor 5.3(i): best weights for Y_u are c + (1-p) d_L', maxabs(vsub(dBest, dY)));
  // (ii): a = best unbiased weights for L_u on the ultimates of the OTHER rows, V its error
  const idx = [...Array(U).keys()].filter((r) => r !== u);
  const KxO = idx.map((i) => idx.map((j) => Kx[i][j])), lxO = idx.map((i) => lx0(i));
  function lx0(i) { return R[i][u]; }
  const aO = blup(KxO, lxO), aFull = Array(U).fill(0); idx.forEach((r, k) => { aFull[r] = aO[k]; });
  const lxU = R.map((r) => r[u]), V = mse(Kx, lxU, R[u][u], aFull), Z = V / (V + du);
  const lhat = mv(Gm, aFull.map((v, i) => v + Z * ((i === u ? 1 : 0) - v))); // weights of m + Z(U_u - m) on cells
  chk('Cor 5.3(ii): L-hat = m + Z (U-hat_u - m)', maxabs(vsub(lhat, dL)));
  const bfPlain = cvec.map((v, i) => v + (1 - p) * mv(Gm, aFull)[i]); // p U_u + (1-p) m
  const excess = mse(Sig, lY, vY, bfPlain) - mseY;
  chk('Cor 5.3(iii): plain BF loses (1-p)^2 V^2/(V + delta_u)', Math.abs(excess - (1 - p) ** 2 * V * V / (V + du)));
}
P('200 random cell models (2-4 accident years, 1-3 cells each, random level covariance R): Propositions 5.1 and Corollary 5.3 hold to 1e-8.');

// Proposition 5.2, Bornhuetter–Ferguson
for (let it = 0; it < 200; it++) {
  const t2 = 0.1 + 2 * rnd(), v = 0.1 + 3 * rnd(), p = 0.05 + 0.9 * rnd();
  const VBF = p * p * v + (1 - p) * (1 - p) * t2, zs = t2 / (t2 + v), zt = p * t2 / (t2 + VBF);
  chk('Prop 5.2(ii) difference', Math.abs(zs - zt - t2 * (1 - p) * ((2 - p) * t2 - p * v) / ((t2 + v) * (t2 + VBF))));
}
{
  const t2 = 1, v = 1, p = 0.5, VBF = p * p * v + (1 - p) ** 2 * t2, zs = t2 / (t2 + v), zt = p * t2 / (t2 + VBF);
  const bestMse = t2 * v / (t2 + v), excess = (zs - zt) ** 2 * (t2 + v);
  P(`\nProposition 5.2, tau^2 = v = 1, p = 1/2: V_BF = ${f(VBF, 4)}, best weight on the data ${f(zs, 4)}, weight after double shrinkage ${f(zt, 4)}, ` +
    `difference ${f(zs - zt, 4)} (= 1/6), excess error ${f(excess, 4)} (= 1/18) = ${f(100 * excess / bestMse, 1)}% of the best blend's error ${f(bestMse, 2)}; ` +
    `typical error +${f(100 * (Math.sqrt(1 + excess / bestMse) - 1), 1)}%.`);
}

// Worked example: one cohort, three accident years, row levels L_u = mu_j + year effect (variance th2), target mu_j.
{
  const t2 = 1, th2 = 0.5, nuw = 1, ps = [1, 0.8, 0.4], U = 3;
  const R = Array.from({ length: U }, (_, i) => Array.from({ length: U }, (_, j) => t2 + (i === j ? th2 : 0)));
  const dTrue = ps.map((p) => nuw / p), dWrong = ps.map(() => nuw);
  const Kx = R.map((r, i) => r.map((v, j) => v + (i === j ? dTrue[i] : 0))), Kw = R.map((r, i) => r.map((v, j) => v + (i === j ? dWrong[i] : 0)));
  const l = Array(U).fill(t2), a = blup(Kx, l), aw = blup(Kw, l);
  const best = mse(Kx, l, t2, a), wrong = mse(Kx, l, t2, aw), pr = dot(vsub(aw, a), mv(Kx, vsub(aw, a)));
  chk('example: price as a difference', Math.abs(wrong - best - pr));
  const closed = aw.reduce((s, v, i) => s + (v - a[i]) ** 2 * (th2 + dTrue[i]), 0); chk('example: closed form', Math.abs(closed - pr));
  P(`\nWorked example (one cohort, 3 accident years, p = (1, 0.8, 0.4), tau^2 = 1, year effect 0.5, nu/w = 1, target mu_j):`);
  P(`  best weights on the ultimates ${a.map((x) => f(x, 4)).join(', ')}; weights treating the young years as mature ${aw.map((x) => f(x, 4)).join(', ')}`);
  P(`  best error ${f(best, 4)}; error of the mature-noise weights ${f(wrong, 4)}; price ${f(pr, 4)} = ${f(100 * pr / best, 2)}% of the best error; typical error +${f(100 * (Math.sqrt(wrong / best) - 1), 2)}%`);
}
P(`\nlargest deviation in any identity checked: ${worst.toExponential(2)}`);
require('fs').writeFileSync(__dirname + '/article3-numbers.out.txt', out.join('\n') + '\n');
