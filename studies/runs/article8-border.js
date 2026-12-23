// S219: numerical check of the closed forms of article 8 (Theorems on the split and the border): one company, any reference B whose error is uncorrelated with the company's noise.
// T = E(B - mu_j)^2, N* = noise of the inverse-variance mean, x = T/N* (= W/k_j), rule z = x/(x + r), r = k/k_j. Errors over T N* scale:
//   against the reference (z = 0):  (x + r^2)/(x + r)^2,      worst over x: 1/(4 r (1 - r)) at x = r(1 - 2r) for r < 1/2, never above 1 for r >= 1/2
//   against the own mean (z = 1):   x (x + r^2)/(x + r)^2,    worst over x: r^2/(4(r - 1)) at x = r^2/(r - 2) for r > 2, never above 1 for r <= 2
//   against the best z:             1 + x (1 - r)^2/(x + r)^2, worst over x: 1 + (1 - r)^2/(4 r) at x = r
// Part A compares each with a grid search. Part B checks the split itself by simulation: skewed noise, biased random reference, unequal year variances, any year weights.
// A check, not a study: nothing is chosen from its output. Run: node studies/runs/article8-border.js (output article8-border.out.txt)
'use strict';
const fs = require('fs'), path = require('path'); const out = []; const P = (s) => { out.push(s); console.log(s); };
const grid = []; for (let u = -9; u <= 9; u += 0.0005) grid.push(Math.exp(u));
const max = (f) => { let b = -Infinity, a = 0; for (const x of grid) { const v = f(x); if (v > b) { b = v; a = x; } } return [b, a]; };
const err = (z, x) => z * z / x + (1 - z) ** 2; // over T
P('A. worst error over all volumes x, grid | closed form (at x)');
for (const r of [0.1, 0.25, 0.4, 0.5, 0.8, 1.25, 2, 3, 4, 5, 10, 17]) { const z = (x) => x / (x + r);
  const [t, xt] = max((x) => err(z(x), x)), [o, xo] = max((x) => err(z(x), x) * x), [b, xb] = max((x) => err(z(x), x) / (1 / (1 + x)));
  P(`  r = ${String(r).padEnd(5)} reference ${t.toFixed(5)} | ${(r < 0.5 ? 1 / (4 * r * (1 - r)) : 1).toFixed(5)} (${r < 0.5 ? xt.toFixed(3) + ' | ' + (r * (1 - 2 * r)).toFixed(3) : 'sup, not attained'});  own ${o.toFixed(5)} | ${(r > 2 ? r * r / (4 * (r - 1)) : 1).toFixed(5)} (${r > 2 ? xo.toFixed(3) + ' | ' + (r * r / (r - 2)).toFixed(3) : 'sup, not attained'});  best ${b.toFixed(5)} | ${(1 + (1 - r) ** 2 / (4 * r)).toFixed(5)} (${xb.toFixed(3)} | ${r})`); }
let s = 20261227; const rnd = () => { s |= 0; s = (s + 0x6D2B79F5) | 0; let t = Math.imul(s ^ (s >>> 15), 1 | s); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
const ex = () => -Math.log(1 - rnd()) - 1; // mean 0, variance 1, skewed
P('B. the split by simulation (1e6 draws): level = 0.7 L1 + 0.4 L2, reference = 0.15 + 0.5 L1 + 0.3 L3 (biased, correlated with the level), skewed noise');
{ const s2 = [0.5, 1.2, 3], prec = s2.map((v) => 1 / v), Wp = prec.reduce((a, b) => a + b), Ns = 1 / Wp, T = 0.15 ** 2 + 0.2 ** 2 + 0.4 ** 2 + 0.3 ** 2, zs = T / (T + Ns), n = 1e6;
  const rules = [[[2, 0.8, 1 / 3], 0.3], [[1, 1, 1], 0.6], [[1, 3, -0.5], 0.9]]; const acc = rules.map(() => [0, 0]);
  for (let i = 0; i < n; i++) { const L1 = ex(), L2 = ex(), L3 = ex(), mu = 0.7 * L1 + 0.4 * L2, B = 0.15 + 0.5 * L1 + 0.3 * L3, X = s2.map((v) => mu + Math.sqrt(v) * ex());
    rules.forEach(([v, z], k) => { const V = v[0] + v[1] + v[2], e = (z * (v[0] * X[0] + v[1] * X[1] + v[2] * X[2]) / V + (1 - z) * B - mu) ** 2; acc[k][0] += e; acc[k][1] += e * e; }); }
  rules.forEach(([v, z], k) => { const V = v[0] + v[1] + v[2], Nv = v.reduce((a, q, t) => a + q * q * s2[t], 0) / V ** 2, th = T * Ns / (T + Ns) + (T + Ns) * (z - zs) ** 2 + z * z * (Nv - Ns), m = acc[k][0] / n, se = Math.sqrt((acc[k][1] / n - m * m) / n);
    P(`  v = (${v.map((q) => q.toFixed(2)).join(', ')}), z = ${z}: simulated ${m.toFixed(5)} (se ${se.toFixed(5)}), formula ${th.toFixed(5)}, ${((m - th) / se).toFixed(2)} se`); }); }
fs.writeFileSync(path.join(__dirname, 'article8-border.out.txt'), out.join('\n') + '\n');
