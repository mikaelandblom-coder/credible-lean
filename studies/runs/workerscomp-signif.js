// Is the held-out gain on workers' comp (S86, S89) beyond chance? For each fit, fold k (fit years 1..k,
// predict k + 1, k = 2..6) and class j, the payroll-weighted squared error wⱼ,ₖ₊₁(rateⱼ − Xⱼ,ₖ₊₁)². The score is
// Σₖ (Σⱼ errors / Σⱼ w) relative to BS, as in S89. Paired class bootstrap (classes resampled with replacement,
// the same classes for both fits, rates held fixed): a 90% interval for the ratio, and the share of resamples
// in which the fit beats BS. Also the per-fold ratios (a gain should show in most years, not one).
// Run: node studies/runs/workerscomp-signif.js [resamples]
'use strict';
const fs = require('fs'), path = require('path');
const E = require('../../app/engine.js');
const B = +(process.argv[2] || 4000);
const sum = (a) => a.reduce((s, x) => s + x, 0);
const rows = fs.readFileSync(path.join(__dirname, '../data/workerscomp.csv'), 'utf8').split('\n')
  .filter((l) => l && !l.startsWith('#') && !l.startsWith('CL')).map((l) => l.split(',').map(Number));
const cls = [...new Set(rows.map((r) => r[0]))].sort((a, b) => a - b), T = 7, J = cls.length;
const X = cls.map(() => Array(T).fill(0)), W = cls.map(() => Array(T).fill(0));
for (const [c, y, pr, loss] of rows) { const j = cls.indexOf(c); W[j][y - 1] = pr / 1e6; X[j][y - 1] = pr > 0 ? 100 * loss / pr : 0; }
const cut = (a, t0, t1) => a.map((r) => r.slice(t0, t1));
const K = require('./vc-kappa-lib.js');
const FITS = K.FITS, names = Object.keys(FITS), folds = [2, 3, 4, 5, 6];
// err[f][k][j], wts[k][j], small[k][j]
const err = names.map(() => []), wts = [], small = [];
for (const k of folds) {
  const fit = { X: cut(X, 0, k), w: cut(W, 0, k) }, wtk = fit.w.map(sum), med = [...wtk].sort((a, b) => a - b)[Math.floor(J / 2)];
  wts.push(W.map((r) => r[k])); small.push(wtk.map((x) => x < med));
  names.forEach((n, i) => { const R = FITS[n](fit); err[i].push(R.map((x, j) => W[j][k] * (x - X[j][k]) ** 2)); });
}
const score = (i, idx, sub) => sum(folds.map((_, f) => {
  const use = idx.filter((j) => !sub || small[f][j]);
  return sum(use.map((j) => err[i][f][j])) / sum(use.map((j) => wts[f][j]));
}));
const r = E.rng(5), all = [...Array(J).keys()];
const boots = Array.from({ length: B }, () => Array.from({ length: J }, () => Math.floor(r() * J)));
const q = (a, p) => { const s = [...a].sort((x, y) => x - y); return s[Math.min(s.length - 1, Math.floor(p * s.length))]; };
const iBS = names.indexOf('BS');
for (const sub of [false, true]) {
  console.log(`\n${sub ? 'small classes (below the median payroll of the fit years)' : 'all classes'}: score relative to BS, 90% paired class-bootstrap interval, P(beats BS), per-fold ratios k = 2..6`);
  names.forEach((n, i) => {
    if (i === iBS) return;
    const pt = score(i, all, sub) / score(iBS, all, sub);
    const bs = boots.map((idx) => score(i, idx, sub) / score(iBS, idx, sub));
    const pf = folds.map((_, f) => { const use = all.filter((j) => !sub || small[f][j]); return sum(use.map((j) => err[i][f][j])) / sum(use.map((j) => err[iBS][f][j])); });
    console.log(`  ${n.padEnd(9)} ${(100 * pt).toFixed(1).padStart(6)}  [${(100 * q(bs, 0.05)).toFixed(1)}, ${(100 * q(bs, 0.95)).toFixed(1)}]  P ${(bs.filter((x) => x < 1).length / B).toFixed(2)}  | ${pf.map((x) => (100 * x).toFixed(0)).join(' ')}`);
  });
}
// Which classes carry the gain: the share of BS − fit (all classes, summed over folds) from the 5 classes that give most.
for (const n of ['model W', 'κ abs']) {
  const i = names.indexOf(n), d = all.map((j) => sum(folds.map((_, f) => (err[iBS][f][j] - err[i][f][j]) / sum(wts[f])))), tot = sum(d);
  const top = [...all].sort((a, b) => d[b] - d[a]).slice(0, 5);
  console.log(`\n${n}: gain over BS from the 5 classes that give most: ${(100 * sum(top.map((j) => d[j])) / tot).toFixed(0)}% (classes ${top.map((j) => cls[j]).join(', ')}; payroll $M ${top.map((j) => sum(W[j]).toFixed(0)).join(', ')})`);
}
