// S185/S186: does the size-dependent noise nu0/(w^kappa p) (S184) beat the constant-nu weights w p on HELD-OUT ultimates, and is part of the size effect in tau^2?
// Run: node studies/runs/article3-sizeheldout.js [B] (default 1000; output article3-sizeheldout.out.txt). Illustrative, one triangle, one split.
// S186 repeats the split with NTR = 3 (train 1988-90, score 1991-97) and NTR = 7 (train 1988-94, score 1995-97); NTR = 5 reproduces S185.
// Link ratios: F0 uses all years, but training year s has lag 10-s and its factors fl[b], b >= 10-s, use accident years s' <= 9-b <= NTR-2 only (asserted below).
// Split: everything is FITTED on accident years 1988-92 (s = 0..4: lags 10..6, link ratios of lags >= 6 use only these years), SCORED on 1993-97 (s = 5..9)
// against the chain-ladder ultimates U of those years (as S181; the realised final payments are not in the data). Rules, all fitted on the training years only:
//  R1 constant nu, constant tau^2, weights w p (S181);  R2 weights w^k p with k = kappa-hat fitted on the training years, constant tau^2 (S184);
//  R3 = R1 weights + tau_j^2 = t0 (c_j/c_ref)^(-lam), lam by Gaussian ML (working model, not a core assumption);  R4 = R2 weights + the same tau^2(size);
//  references: grand mean (z = 0) and own weighted mean (z = 1).
'use strict';
const E = require('../../app/engine.js');
const fs = require('fs'), path = require('path');
const sum = (x) => x.reduce((a, b) => a + b, 0);
const dot = (x, y) => x.reduce((s, v, i) => s + v * y[i], 0);
const mv = (K, x) => K.map((r) => r.reduce((s, v, j) => s + v * x[j], 0));
const out = []; const P = (s = '') => { out.push(s); console.log(s); };
const B = +process.argv[2] || 1000;
let NTR = 5; // training years s = 0..NTR-1, set per split
const SPLITS = (process.argv[3] || '5,3,7').split(',').map(Number);
const rowsAll = fs.readFileSync(path.join(__dirname, '../data/cas-wkcomp-lags.csv'), 'utf8').split('\n')
  .filter((l) => l && !l.startsWith('#') && !l.startsWith('GR')).map((l) => l.split(',').map(Number));
const cos = [...new Set(rowsAll.map((r) => r[0]))], cidx = new Map(cos.map((g, j) => [g, j])), JJ = cos.length, TT = 10, T0 = 1988, FLOOR = 0.1, COL = 5;
const Xl = Array.from({ length: TT + 1 }, () => cos.map(() => Array(TT).fill(0))), Wl = Array.from({ length: TT + 1 }, () => cos.map(() => Array(TT).fill(0)));
for (const r of rowsAll) { const [g, ay, lag, pr] = r, inc = r[COL]; if (pr / 1000 >= FLOOR && inc >= 0) { const j = cidx.get(g); Wl[lag][j][ay - T0] = pr / 1000; Xl[lag][j][ay - T0] = inc / pr; } }
const lagOf = (s) => TT - s;
function linkF(list) {
  const fl = Array(TT + 1).fill(1), F = Array(TT + 2).fill(1);
  for (let b = 1; b <= 9; b++) { let n = 0, d = 0;
    for (const j of list) for (let s = 0; s <= TT - 1 - b; s++) if (Wl[b][j][s] > 0 && Wl[b + 1][j][s] > 0) { n += Wl[b][j][s] * Xl[b + 1][j][s]; d += Wl[b][j][s] * Xl[b][j][s]; }
    fl[b] = n / d; }
  for (let a = 9; a >= 1; a--) F[a] = F[a + 1] * fl[a];
  return F;
}
const eligible = (j) => [...Array(NTR).keys()].filter((s) => Wl[lagOf(s)][j][s] > 0).length >= 3;
const meanPrem = (j) => { const v = []; for (let s = 0; s < TT; s++) if (Wl[lagOf(s)][j][s] > 0) v.push(Wl[lagOf(s)][j][s]); return sum(v) / v.length; };
const F0 = linkF([...Array(JJ).keys()]); let ids0 = [];

// data of a list of companies (repeats allowed) under link ratios F
function dataOf(list, F) {
  const pa = (a) => 1 / F[a], p = (s) => pa(lagOf(s));
  const has = (j, s) => Wl[lagOf(s)][j][s] > 0;
  const U = (j, s) => (has(j, s) ? Xl[lagOf(s)][j][s] * F[lagOf(s)] : 0);
  const w = (j, s) => Wl[lagOf(s)][j][s];
  const S = [...Array(TT).keys()];
  return { list, F, p, has, U, w, X: list.map((j) => S.map((s) => U(j, s))), Wm: list.map((j) => S.map((s) => w(j, s))), S };
}
// quasi-Poisson regression of y on [1, log size], log link; returns slope
function slopeQP(sz, y) {
  let b0 = Math.log(sum(y) / y.length), b1 = 0;
  for (let it = 0; it < 50; it++) {
    let g0 = 0, g1 = 0, h00 = 0, h01 = 0, h11 = 0;
    for (let i = 0; i < y.length; i++) { const x = Math.log(sz[i]), mu = Math.exp(b0 + b1 * x); const r = y[i] - mu; g0 += r; g1 += r * x; h00 += mu; h01 += mu * x; h11 += mu * x * x; }
    const det = h00 * h11 - h01 * h01, d0 = (h11 * g0 - h01 * g1) / det, d1 = (-h01 * g0 + h00 * g1) / det;
    b0 += d0; b1 += d1; if (Math.abs(d0) + Math.abs(d1) < 1e-12) break;
  }
  return b1;
}
// rows used: scaled deviations at trial exponent kp; sizeFn(i, s) = the size variable
function rowsAt(D, kp, sizeFn) {
  const v = D.Wm.map((r, i) => r.map((w, s) => (w > 0 ? Math.pow(w, kp) * D.p(s) : 0)));
  const d = { X: D.X, w: v }, m = E.cohortMeans(d).m, vstar = v.map(sum), y = [], sz = [];
  D.list.forEach((j, i) => { for (const s of D.S) if (v[i][s] > 0) { const a = v[i][s] / vstar[i]; if (a >= 0.9) continue;
    y.push(v[i][s] * (D.X[i][s] - m[i]) ** 2 / (1 - a)); sz.push(sizeFn(i, s)); } });
  return { y, sz };
}
function fitKappa(D, sizeFn) {
  let k = 1;
  for (let it = 0; it < 100; it++) {
    const { y, sz } = rowsAt(D, k, sizeFn), b1 = slopeQP(sz, y), kn = k - b1;
    if (Math.abs(kn - k) < 1e-9) { k = kn; break; } k = kn;
  }
  return k;
}
function fitAt(D, k) { // nu0, tau2 from fitBS with precision w^k p
  const d = { X: D.X, w: D.Wm.map((r) => r.map((w, s) => (w > 0 ? Math.pow(w, k) * D.p(s) : 0))) };
  const f = E.fitBS(d); return { nu0: f.sigma2, t2: f.tau2 };
}
const cellSize = (D) => (i, s) => D.Wm[i][s];
const coSize = (D) => (i) => meanPrem(D.list[i]);
// seeded generator
function mulberry32(a) { return () => { a |= 0; a = (a + 0x6D2B79F5) | 0; let t = Math.imul(a ^ (a >>> 15), 1 | a); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; }; }
let rnd = mulberry32(20261221);
const pick = (arr) => Array.from({ length: arr.length }, () => arr[Math.floor(rnd() * arr.length)]);
const pct = (a, p) => { const x = [...a].filter(Number.isFinite).sort((u, v) => u - v); return x[Math.min(x.length - 1, Math.floor(p * x.length))]; };

function trainData(list, F) { const D = dataOf(list, F);
  D.Wm = D.Wm.map((r) => r.map((w, s) => (s < NTR ? w : 0))); D.X = D.X.map((r, i) => r.map((x, s) => (s < NTR ? x : 0))); return D; }
const compMean = (D) => D.Wm.map((r) => { const v = r.filter((w) => w > 0); return sum(v) / v.length; }); // training mean premium
// Gaussian REML for tau0 given lam; x = weighted company means, pi = total precision, nu = noise scale, c = size
function negll(x, pi, nu, c, tau0, lam) {
  const v = x.map((_, i) => tau0 * Math.pow(c[i], -lam) + nu / pi[i]), W = v.map((a) => 1 / a), sw = sum(W), mu = dot(W, x) / sw;
  return 0.5 * (sum(v.map(Math.log)) + sum(x.map((xi, i) => (xi - mu) ** 2 * W[i])) + Math.log(sw));
}
function fitTau(x, pi, nu, c, lam) { // golden section on log tau0
  let a = Math.log(1e-6), b = Math.log(5); const g = (Math.sqrt(5) - 1) / 2; let x1 = b - g * (b - a), x2 = a + g * (b - a), f1 = negll(x, pi, nu, c, Math.exp(x1), lam), f2 = negll(x, pi, nu, c, Math.exp(x2), lam);
  for (let it = 0; it < 80; it++) { if (f1 < f2) { b = x2; x2 = x1; f2 = f1; x1 = b - g * (b - a); f1 = negll(x, pi, nu, c, Math.exp(x1), lam); } else { a = x1; x1 = x2; f1 = f2; x2 = a + g * (b - a); f2 = negll(x, pi, nu, c, Math.exp(x2), lam); } }
  const t = Math.exp((a + b) / 2); return { tau0: t, nll: negll(x, pi, nu, c, t, lam) };
}
function fitLam(x, pi, nu, c) { let best = null; for (let l = -1.5; l <= 1.5001; l += 0.05) { const f = fitTau(x, pi, nu, c, l); if (!best || f.nll < best.nll) best = { lam: l, ...f }; } return best; }

// fit all rules on the training data of list (with link ratios F); returns predictors m-hat per company and fit details
function fitRules(D) {
  const kap = fitKappa(D, cellSize(D)), cm = compMean(D), cref = [...cm].sort((u, v) => u - v)[Math.floor(cm.length / 2)], cs = cm.map((c) => c / cref);
  const out = { kap, cref }, J = D.list.length;
  const prep = (k) => { const w = D.Wm.map((r) => r.map((x, s) => (x > 0 ? Math.pow(x, k) * D.p(s) : 0))); const d = { X: D.X, w }; const bs = E.fitBS(d); const pi = w.map(sum), xb = D.X.map((r, i) => sum(r.map((x, s) => x * w[i][s])) / pi[i]); return { w, bs, pi, xb }; };
  const pred = (pr, tauj) => { const v = pr.xb.map((_, i) => tauj[i] + pr.bs.sigma2 / pr.pi[i]), W = v.map((a) => 1 / a), mu = dot(W, pr.xb) / sum(W);
    return { mu, z: pr.xb.map((_, i) => tauj[i] * W[i]), m: pr.xb.map((x, i) => (tauj[i] * W[i]) * x + (1 - tauj[i] * W[i]) * mu) }; };
  const p1 = prep(1), p2 = prep(kap);
  out.R1 = pred(p1, Array(J).fill(p1.bs.tau2)); out.R2 = pred(p2, Array(J).fill(p2.bs.tau2));
  const l3 = fitLam(p1.xb, p1.pi, p1.bs.sigma2, cs), l4 = fitLam(p2.xb, p2.pi, p2.bs.sigma2, cs), l30 = fitTau(p1.xb, p1.pi, p1.bs.sigma2, cs, 0), l40 = fitTau(p2.xb, p2.pi, p2.bs.sigma2, cs, 0);
  out.R3 = pred(p1, cs.map((c) => l3.tau0 * Math.pow(c, -l3.lam))); out.R4 = pred(p2, cs.map((c) => l4.tau0 * Math.pow(c, -l4.lam)));
  out.lam3 = l3.lam; out.lam4 = l4.lam; out.lr3 = 2 * (l30.nll - l3.nll); out.lr4 = 2 * (l40.nll - l4.nll); out.tau3 = l3.tau0; out.tau4 = l4.tau0; out.p1 = p1; out.p2 = p2; out.cs = cs;
  out.R0 = { m: Array(J).fill(out.R2.mu) }; out.Rz1 = { m: p2.xb };
  return out;
}
const RULES = [['R1', 'constant nu, w p (S181)'], ['R2', 'kappa-hat: w^k p'], ['R3', 'R1 + tau^2(size)'], ['R4', 'R2 + tau^2(size)'], ['R0', 'grand mean (z = 0)'], ['Rz1', 'own mean, w^k p (z = 1)']];
// scores of every rule on the held-out cells of D.list
function score(D, fr) {
  const rows = D.list.map((j, i) => { const cells = []; for (let s = NTR; s < TT; s++) if (D.has(j, s)) cells.push({ s, w: D.w(j, s), U: D.U(j, s) }); return { i, cells, W: sum(cells.map((c) => c.w)) }; }).filter((r) => r.cells.length);
  const res = {};
  for (const [r] of RULES) { const m = fr[r].m; let aw = 0, aww = 0, au = 0, cc = 0, cw = 0; const byY = Array(TT).fill(0), byYw = Array(TT).fill(0), perCo = [];
    for (const row of rows) { const T = sum(row.cells.map((c) => c.w * c.U)) / row.W, e = (T - m[row.i]) ** 2; aw += row.W * e; aww += row.W; au += e; perCo.push(e);
      for (const c of row.cells) { const ec = (c.U - m[row.i]) ** 2; cc += c.w * ec; cw += c.w; byY[c.s] += c.w * ec; byYw[c.s] += c.w; } }
    res[r] = { prem: aw / aww, unw: au / rows.length, cell: cc / cw, byY: byY.map((x, s) => (byYw[s] ? x / byYw[s] : NaN)), perCo }; }
  res.size = rows.map((r) => fr.cs[r.i]); res.Wt = rows.map((r) => r.W); res.n = rows.length;
  return res;
}
const dp = (a, b) => 100 * (a / b - 1);

const SUMM = [];
const runSplit = () => {
const TR = `${T0}-${String(T0 + NTR - 1).slice(2)}`, TE = `${T0 + NTR}-${String(T0 + TT - 1).slice(2)}`;
ids0 = [...Array(JJ).keys()].filter(eligible); rnd = mulberry32(20261221);
// assert: training ultimates use link ratios from training years only
for (let b = 10 - NTR + 1; b <= 9; b++) if (TT - 1 - b > NTR - 2) throw new Error('link ratio leaks');
P(`\n######## split ${TR} -> ${TE} (NTR = ${NTR})`);
P(`S186/S185: held-out ultimates, fit on ${TR}, score on ${TE}: weights w^k p against constant-nu weights w p, and size in tau^2 (CAS Schedule P workers' comp, paid)`);
const D0 = trainData(ids0, F0), Dfull = dataOf(ids0, F0);
// scoring needs the full data (U of the later years): score on Dfull cells
const fr0 = fitRules(D0), sc0 = score(Dfull, fr0);
P(`\n== Fit on ${TR} (${D0.list.length} companies, ${sum(D0.Wm.map((r) => r.filter((w) => w > 0).length))} company-years; ${sc0.n} companies with a ${TE} cell) ==`);
P(`kappa-hat (training years only) = ${fr0.kap.toFixed(3)}   (S184, all ten years: 0.339)`);
const show = (nm, p, r) => P(`  ${nm}: nu = ${p.bs.sigma2.toFixed(4)}, tau^2 = ${p.bs.tau2.toFixed(4)} (E.fitBS); mean z = ${(sum(r.z) / r.z.length).toFixed(3)}`);
show('w p (k=1)', fr0.p1, fr0.R1); show('w^kappa p', fr0.p2, fr0.R2);
P(`tau^2(size) = t0 (c/c_ref)^(-lam), c_ref = ${fr0.cref.toFixed(2)} $M (median company mean premium), Gaussian REML on the company means:`);
P(`  with weights w p:      lam-hat = ${fr0.lam3.toFixed(2)}, t0 = ${fr0.tau3.toFixed(4)}, LR vs lam = 0: ${fr0.lr3.toFixed(2)}`);
P(`  with weights w^k p:    lam-hat = ${fr0.lam4.toFixed(2)}, t0 = ${fr0.tau4.toFixed(4)}, LR vs lam = 0: ${fr0.lr4.toFixed(2)}   (chi2(1) 3.84 at 5 %)`);
// descriptive: tau_j^2 by terciles of size, from (xbar - mu)^2 - nu/pi
{ const p = fr0.p2, mu = fr0.R2.mu, idx = p.xb.map((_, i) => i).sort((a, b) => fr0.cs[a] - fr0.cs[b]), n = idx.length;
  P('descriptive: mean of (xbar_j - mu)^2 - nu/pi_j (an estimate of tau_j^2; weights w^k p) by terciles of company size:');
  for (let g = 0; g < 3; g++) { const ii = idx.slice(Math.floor(g * n / 3), Math.floor((g + 1) * n / 3)); P(`  tercile ${g + 1}: mean premium ${(sum(ii.map((i) => fr0.cs[i] * fr0.cref)) / ii.length).toFixed(2)} $M, n=${ii.length}: tau_j^2-hat ${(sum(ii.map((i) => (p.xb[i] - mu) ** 2 - p.bs.sigma2 / p.pi[i])) / ii.length).toFixed(4)}, mean noise part nu/pi ${(sum(ii.map((i) => p.bs.sigma2 / p.pi[i])) / ii.length).toFixed(4)}`); } }

P(`\n== Held-out error on the later years (${TE}), mean squared error of the predicted company level ==`);
P('target = the company\'s premium-weighted mean chain-ladder ultimate over its held-out cells; "prem-weighted" weights companies by held-out premium, "per company" equally; "cell" = squared error of each cell\'s ultimate, premium-weighted (includes the cell\'s own noise)');
P('rule                                   prem-weighted   vs R1     per company   vs R1     cell (incl. noise)   vs R1');
for (const [r, nm] of RULES) P(`  ${r.padEnd(4)} ${nm.padEnd(30)} ${sc0[r].prem.toFixed(5).padStart(10)} ${dp(sc0[r].prem, sc0.R1.prem).toFixed(2).padStart(8)} % ${sc0[r].unw.toFixed(5).padStart(11)} ${dp(sc0[r].unw, sc0.R1.unw).toFixed(2).padStart(8)} % ${sc0[r].cell.toFixed(5).padStart(12)} ${dp(sc0[r].cell, sc0.R1.cell).toFixed(2).padStart(8)} %`);
P('\nby accident year (cell-level, premium-weighted, % vs R1):  ' + RULES.slice(1, 4).map(([r]) => r).join('   '));
for (let s = NTR; s < TT; s++) if (Number.isFinite(sc0.R1.byY[s])) P(`  ${T0 + s}: R1 ${sc0.R1.byY[s].toFixed(5)}   ` + ['R2', 'R3', 'R4'].map((r) => `${r} ${dp(sc0[r].byY[s], sc0.R1.byY[s]).toFixed(2)} %`).join('   '));
{ const idx = sc0.size.map((_, i) => i).sort((a, b) => sc0.size[a] - sc0.size[b]), n = idx.length;
  P('\nby size tercile of the company (per-company mean squared error of the level; % vs R1):');
  for (let g = 0; g < 3; g++) { const ii = idx.slice(Math.floor(g * n / 3), Math.floor((g + 1) * n / 3)); const m = (r) => sum(ii.map((i) => sc0[r].perCo[i])) / ii.length;
    P(`  tercile ${g + 1} (n=${ii.length}): R1 ${m('R1').toFixed(5)}   ` + ['R2', 'R3', 'R4', 'R0', 'Rz1'].map((r) => `${r} ${dp(m(r), m('R1')).toFixed(1)} %`).join('   ')); } }

// bootstrap: resample companies, refit everything on the training years, score on the later years
P(`\n== Company bootstrap, B = ${B}, seed 20261221 (resample the ${ids0.length} companies, refit kappa, nu, tau^2, lam on ${TR}, score on ${TE}) ==`);
const terc = [[], [], []], tercP = [[], [], []];
const acc = { R2: [], R3: [], R4: [], R0: [], Rz1: [] }, accU = { R2: [], R3: [], R4: [], R0: [], Rz1: [] }, accC = { R2: [], R4: [] }, kb = [], lb = [];
for (let b = 0; b < B; b++) { const list = pick(ids0), Dt = trainData(list, F0), Df = dataOf(list, F0), fr = fitRules(Dt), sc = score(Df, fr); kb.push(fr.kap); lb.push(fr.lam4);
  for (const r of Object.keys(acc)) { acc[r].push(dp(sc[r].prem, sc.R1.prem)); accU[r].push(dp(sc[r].unw, sc.R1.unw)); } for (const r of ['R2', 'R4']) accC[r].push(dp(sc[r].cell, sc.R1.cell));
  { const idx = sc.size.map((_, i) => i).sort((a, b) => sc.size[a] - sc.size[b]), n = idx.length;
    for (let g = 0; g < 3; g++) { const ii = idx.slice(Math.floor(g * n / 3), Math.floor((g + 1) * n / 3)); terc[g].push(dp(sum(ii.map((i) => sc.R2.perCo[i])), sum(ii.map((i) => sc.R1.perCo[i]))));
      tercP[g].push(dp(sum(ii.map((i) => sc.Wt[i] * sc.R2.perCo[i])), sum(ii.map((i) => sc.Wt[i] * sc.R1.perCo[i])))); } } }
const ci = (a) => `${pct(a, 0.5).toFixed(2)} % [${pct(a, 0.025).toFixed(2)}, ${pct(a, 0.975).toFixed(2)}]`;
P(`kappa-hat on ${TR}: median ${pct(kb, 0.5).toFixed(3)}, 95% ${pct(kb, 0.025).toFixed(3)}..${pct(kb, 0.975).toFixed(3)};  lam-hat (weights w^k p): median ${pct(lb, 0.5).toFixed(2)}, 95% ${pct(lb, 0.025).toFixed(2)}..${pct(lb, 0.975).toFixed(2)}`);
P('change in held-out error against R1, median [95 % interval] over replicates; (negative = better than R1); share of replicates where the rule beats R1:');
for (const r of ['R2', 'R3', 'R4', 'R0', 'Rz1']) P(`  ${r.padEnd(4)} prem-weighted ${ci(acc[r]).padEnd(28)} (beats R1 in ${(100 * acc[r].filter((x) => x < 0).length / B).toFixed(0)} %)   per company ${ci(accU[r]).padEnd(28)} (${(100 * accU[r].filter((x) => x < 0).length / B).toFixed(0)} %)` + (accC[r] ? `   cell ${ci(accC[r])}` : ''));
P('R2 against R1 by size tercile of the company (terciles of each replicate; per-company MSE of the level; median [95 % interval], share where R2 better):');
for (let g = 0; g < 3; g++) P(`  tercile ${g + 1}: per company ${ci(terc[g])} (${(100 * terc[g].filter((x) => x < 0).length / B).toFixed(0)} %)   premium-weighted within tercile ${ci(tercP[g])} (${(100 * tercP[g].filter((x) => x < 0).length / B).toFixed(0)} %)`);
SUMM.push({ TR, TE, kap: fr0.kap, pc: dp(sc0.R2.unw, sc0.R1.unw), pw: dp(sc0.R2.prem, sc0.R1.prem), ter: [0, 1, 2].map((g) => { const idx = sc0.size.map((_, i) => i).sort((a, b) => sc0.size[a] - sc0.size[b]), n = idx.length, ii = idx.slice(Math.floor(g * n / 3), Math.floor((g + 1) * n / 3)); return dp(sum(ii.map((i) => sc0.R2.perCo[i])), sum(ii.map((i) => sc0.R1.perCo[i]))); }), bpc: ci(accU.R2), bpw: ci(acc.R2), bt: [0, 1, 2].map((g) => ci(terc[g])) });
};
for (const n of SPLITS) { NTR = n; runSplit(); }
P('\n######## summary: R2 (w^k p) against R1 (w p); negative = R2 better; per company, premium-weighted, size terciles (point estimate; bootstrap median [95 % interval] in parentheses)');
for (const x of SUMM) P(`  train ${x.TR} score ${x.TE}: kappa ${x.kap.toFixed(2)}; per company ${x.pc.toFixed(1)} % ${x.bpc}; prem-weighted ${x.pw.toFixed(1)} % ${x.bpw}; terciles small/mid/large ${x.ter.map((v) => v.toFixed(1) + ' %').join(' / ')}`);
fs.writeFileSync(path.join(__dirname, 'article3-sizeheldout.out.txt'), out.join('\n') + '\n');
