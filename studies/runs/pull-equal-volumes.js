// EXPLORATION, seen first in a scratch run (2026-12-29; S267): with equal volumes, is the package's pull towards the pooled noise variance a function of the data?
// vcEstimate regresses (own - pooled)^2 on two columns (spread of the true variances, kurtosis). Equal volumes make them parallel; its guard |det| > 1e-300 does not catch
// round-off. The same portfolio in other units (values x 3) or in reverse order must get the same weight. 200 portfolios, 100 cohorts, 5 years, chi-square claims. Also the rates.
'use strict';
const E = require('./lib.js').E; let u = 7;
const R = () => { u = (u * 48271) % 2147483647; return u / 2147483647; }, chi = () => { const z = Math.sqrt(-2 * Math.log(R())) * Math.cos(2 * Math.PI * R()); return z * z; };
const W = (X) => X.map((x) => x.map(() => 1)), zeta = (X) => E.vcEstimate({ X, w: W(X) }).zeta[0], rates = (X) => E.FITS['corrBS/3']({ X, w: W(X) }).rates;
let ch = 0, big = null, mx = 0; const zs = [], dr = [];
for (let r = 0; r < 200; r++) {
  const X = Array.from({ length: 100 }, () => { const l = 10 + 0.4 * chi(); return Array.from({ length: 5 }, () => l + chi()); });
  const a = zeta(X), b = zeta(X.map((x) => x.map((y) => 3 * y))), c = zeta(X.slice().reverse()), d = Math.max(Math.abs(a - b), Math.abs(a - c)); zs.push(a);
  if (d > 0.01) ch++; if (d > mx) { mx = d; big = [a, b, c]; }
  if (r < 60) { const p = rates(X), q = rates(X.map((x) => x.map((y) => 3 * y))).map((y) => y / 3), m = p.reduce((s, x) => s + x, 0) / 100;
    dr.push(Math.sqrt(p.reduce((s, x, j) => s + (x - q[j]) ** 2, 0) / p.reduce((s, x) => s + (x - m) ** 2, 0))); }
}
zs.sort((a, b) => a - b); dr.sort((a, b) => a - b);
console.log(`weight on the own variance changes by more than 0.01 in ${ch} of 200 portfolios; largest: ${big.map((x) => x.toFixed(2)).join(', ')} (as given, x 3, reversed)`);
console.log(`weight, quartiles over portfolios: ${[50, 100, 150].map((i) => zs[i].toFixed(2)).join(', ')}`);
console.log(`corrBS/3 rates, other units against as given: root mean square change over the spread of the rates, median ${dr[30].toFixed(3)}, 90 % ${dr[54].toFixed(3)}, largest ${dr[59].toFixed(3)} (60 portfolios)`);
