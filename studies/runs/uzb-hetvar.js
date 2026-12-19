// S173: per-region Z for the Uzbek crop series (S171 cotton, S172 grain) with the correlated model that allows unequal
// region variances: L_it = mu_i + c_t + e_it, Var e_it = sigma_i^2, common correlation rho (corrBS's K = Sigma + tau^2 I,
// Sigma_ii = sigma_i^2/n, Sigma_ij = rho sigma_i sigma_j/n). Three variance steps, same S106 pair estimator for rho and
// the engine's MINQUE tau^2:
//   pooled  = E.fitVC(.., {pooled:true})  one sigma^2 (this is S171/S172's "covariance share" Z, per region equal)
//   credib  = E.fitVC(..)                 sigma~_j^2 by credibility for the variances (the app's default)
//   own     = raw sigma^_j^2, rho^ recomputed with them (S106 weights 1), tau^2 = minqueTau; no variance smoothing
// Output: per-region Z (z_j of eq. (26)), year-bootstrap 5/50/95 % (years resampled as in S171; L fixed from the trend fit).
// Data and recipe as S171 (cotton) and S172 (grain): theta = 0.9, linear trend, L = max(0, theta - y/yhat)/theta.
// Run: node studies/runs/uzb-hetvar.js [nBoot=1000]
'use strict';
const fs = require('fs'), path = require('path');
const E = require('../../app/engine.js');
const sum = (a) => a.reduce((s, x) => s + x, 0), mean = (a) => sum(a) / a.length;
const vr = (a) => { const m = mean(a); return sum(a.map((x) => (x - m) ** 2)) / (a.length - 1); };
function lossCost(y, theta) {
  const t = y.map((_, i) => i), tb = mean(t), yb = mean(y);
  const b = sum(t.map((x, i) => (x - tb) * (y[i] - yb))) / sum(t.map((x) => (x - tb) ** 2)), a = yb - b * tb;
  return y.map((v, i) => Math.max(0, theta - v / (a + b * i)) / theta);
}
function solve(A, b) { // Gaussian elimination, partial pivoting
  const n = b.length, M = A.map((r, i) => [...r, b[i]]);
  for (let c = 0; c < n; c++) {
    let p = c; for (let r = c + 1; r < n; r++) if (Math.abs(M[r][c]) > Math.abs(M[p][c])) p = r;
    [M[c], M[p]] = [M[p], M[c]];
    for (let r = c + 1; r < n; r++) { const f = M[r][c] / M[c][c]; for (let k = c; k <= n; k++) M[r][k] -= f * M[c][k]; }
  }
  const x = new Array(n).fill(0);
  for (let r = n - 1; r >= 0; r--) x[r] = (M[r][n] - sum(M[r].slice(r + 1, n).map((v, k) => v * x[r + 1 + k]))) / M[r][r];
  return x;
}
// own variances, S106 pair estimator (weights 1), MINQUE tau^2, GLS z (eq. (26)); the sigma_j^2 floored at fl*pooled
function fitOwn(L, fl) {
  const J = L.length, n = L[0].length, m = L.map(mean), own = L.map(vr), pooled = mean(own);
  const s2 = own.map((x) => Math.max(x, fl * pooled)), sd = s2.map(Math.sqrt);
  let qn = 0, qa = 0;
  for (let i = 0; i < J; i++) for (let j = i + 1; j < J; j++) {
    let q = 0; for (let t = 0; t < n; t++) q += (L[i][t] - m[i]) * (L[j][t] - m[j]);
    qn += q; qa += sd[i] * sd[j] * ((n - 2) + 1);
  }
  const rho = Math.min(Math.max(qn / qa, 0), 1 - 1e-9), wt = new Array(J).fill(n);
  const Sig = s2.map((x, i) => s2.map((_, j) => (i === j ? x / n : rho * sd[i] * sd[j] / n)));
  const t0 = Math.max(E.thesisTau(m, wt, Sig).tau2, 0), tau2 = Math.max(E.minqueTau(m, Sig, t0), 0);
  const K = Sig.map((r, i) => r.map((x, j) => x + (i === j ? tau2 : 0)));
  const u = solve(K, new Array(J).fill(1)), tot = sum(u), b = u.map((x) => x / tot), s = 1 / tot;
  const z = tau2 > 0 ? b.map((bj, j) => (1 - bj) * tau2 / (K[j][j] - s)) : b.map(() => 0);
  return { z, rho, tau2, own };
}
const q = (a, p) => { const s = [...a].filter((x) => !isNaN(x)).sort((x, y) => x - y); return s[Math.min(s.length - 1, Math.floor(p * s.length))]; };
const NB = +(process.argv[2] || 1000), theta = 0.9;
for (const crop of ['cotton', 'grain']) {
  const lines = fs.readFileSync(path.join(__dirname, `../data/uzb/${crop}-region.csv`), 'utf8').trim().split('\n').filter((l) => !l.startsWith('#'));
  const T = 15, names = [], Y = [];
  for (const l of lines.slice(1)) { const c = l.split(','); names.push(c[0].replace(' region', '')); Y.push(c.slice(1, 1 + T).map(Number)); }
  const J = names.length, L = Y.map((y) => lossCost(y, theta));
  const fit = (Lx) => {
    const d = { X: Lx, w: Lx.map((r) => r.map(() => 1)) };
    const pl = E.fitVC(d, { pooled: true }), cr = E.fitVC(d), ow = fitOwn(Lx, 1e-3);
    return { pl, cr, ow };
  };
  const f = fit(L), u = E.rng(173);
  const B = { pl: [], cr: [], ow: [] };
  for (let b = 0; b < NB; b++) {
    const ix = Array.from({ length: T }, () => Math.floor(u() * T)), fb = fit(L.map((r) => ix.map((t) => r[t])));
    B.pl.push(fb.pl.z); B.cr.push(fb.cr.z); B.ow.push(fb.ow.z);
  }
  const ci = (arr, j) => [0.05, 0.5, 0.95].map((p) => q(arr.map((z) => z[j]), p).toFixed(2)).join('/');
  const plainZ = (() => { const m = L.map(mean), EPV = mean(L.map(vr)), V = vr(m) - EPV / T; return V > 0 ? T / (T + EPV / V) : 0; })();
  console.log(`\n=== ${crop}: J = ${J}, n = ${T}, theta = ${theta}; plain Z ${plainZ.toFixed(3)} ===`);
  console.log(`pooled : rho ${f.pl.rho.toFixed(3)} tau2 ${f.pl.tau2.toExponential(2)}  Z (all regions) ${f.pl.z[0].toFixed(3)}`);
  console.log(`credib : rho ${f.cr.rho.toFixed(3)} tau2 ${f.cr.tau2.toExponential(2)}  beta2 ${f.cr.between ? f.cr.between.toExponential(2) : 0}  Z range ${Math.min(...f.cr.z).toFixed(3)}-${Math.max(...f.cr.z).toFixed(3)}`);
  console.log(`own    : rho ${f.ow.rho.toFixed(3)} tau2 ${f.ow.tau2.toExponential(2)}  sigma^2 range ${Math.min(...f.ow.own).toExponential(2)}-${Math.max(...f.ow.own).toExponential(2)} (${(Math.max(...f.ow.own) / Math.min(...f.ow.own.filter((x) => x > 0))).toFixed(0)}x)`);
  console.log('region | sigma^2 | Z pooled | Z credib | Z own  (year bootstrap 5/50/95) | own - pooled');
  for (let j = 0; j < J; j++) console.log(`${names[j].padEnd(14)} ${f.ow.own[j].toExponential(1)}  ${f.pl.z[j].toFixed(2)}  ${f.cr.z[j].toFixed(2)} (${ci(B.cr, j)})  ${f.ow.z[j].toFixed(2)} (${ci(B.ow, j)})  ${(f.ow.z[j] - f.pl.z[j]).toFixed(2)}`);
  const oz = f.ow.z, pz = f.pl.z[0];
  console.log(`own z: min ${Math.min(...oz).toFixed(2)} max ${Math.max(...oz).toFixed(2)}; regions with z > 1: ${oz.filter((x) => x > 1).length}, z < 0: ${oz.filter((x) => x < 0).length}; mean |own - pooled| ${mean(oz.map((x) => Math.abs(x - pz))).toFixed(2)}; mean own ${mean(oz).toFixed(2)}`);
  const sdZ = (arr) => { const s = arr.map((z) => Math.sqrt(vr(z))); return mean(s); };
  console.log(`bootstrap sd of own z across regions, averaged over draws ${sdZ(B.ow).toFixed(2)}; share of draws where own z leaves [0,1] somewhere ${(B.ow.filter((z) => z.some((x) => x < 0 || x > 1)).length / NB * 100).toFixed(0)}%`);
}
// the censored loss cost ties each region's variance to its level: rank correlation of sigma^2_j with L-bar_j across regions
{
  const rk = (a) => a.map((x) => a.filter((y) => y < x).length + (a.filter((y) => y === x).length - 1) / 2);
  const cor = (a, b) => { const ma = mean(a), mb = mean(b); return sum(a.map((x, i) => (x - ma) * (b[i] - mb))) / Math.sqrt(sum(a.map((x) => (x - ma) ** 2)) * sum(b.map((x) => (x - mb) ** 2))); };
  for (const crop of ['cotton', 'grain']) {
    const lines = fs.readFileSync(path.join(__dirname, `../data/uzb/${crop}-region.csv`), 'utf8').trim().split('\n').filter((l) => !l.startsWith('#'));
    const L = lines.slice(1).map((l) => lossCost(l.split(',').slice(1, 16).map(Number), theta));
    console.log(`\n${crop}: rank correlation of region variance with region mean loss cost ${cor(rk(L.map(vr)), rk(L.map(mean))).toFixed(2)}`);
  }
}
