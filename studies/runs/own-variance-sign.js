// S243. Question: Finding 198 proves the sign of Finding 35's bias for own noise variances with a known tau2 and even yearly volumes.
//   What do a fit with known tau2, and the package's default (tau2 fitted, variances partly shrunk, a fitted correlation), do outside that?
// EXPLORATION, no protocol: written after first looks in Python at the same kind of worlds (named in the log entry).
// Score: volume-weighted total of the rates minus own experience's total (unbiased), in % of the expected claims; +- is 2 SE.
// Part A is an exact sum, no simulation. Run: node studies/runs/own-variance-sign.js [draws]      (about a minute)
'use strict';
const L = require('./lib.js'), { E } = L, { N } = L.args({ N: 1500 }), SEED = 243;
const sum = L.sum;
function poi(l, K) { const p = [Math.exp(-l)]; for (let k = 1; k < K; k++) p.push(p[k - 1] * l / k); return p; }
// E[(N - EN)/(a + s)] / (EN E[1/(a + s)]) for two Poisson years with volumes v and frequency f; s = unbiased noise estimate, a = c * f
function exact(v, f, c) {
  const p = v.map((x) => poi(x * f, Math.ceil(x * f + 12 * Math.sqrt(x * f) + 30))), V = sum(v); let A = 0, B = 0;
  p[0].forEach((q0, x) => p[1].forEach((q1, y) => { const g = q0 * q1 / (c * f + v[0] * v[1] / V * (x / v[0] - y / v[1]) ** 2); A += g * (x + y - V * f); B += g; }));
  return A / (V * f * B);
}
function draw(r, J, v, f, cv, sig) {   // gamma level with coefficient of variation cv, Poisson counts, lognormal sizes with mean 1
  const X = [], w = [];
  for (let j = 0; j < J; j++) {
    const th = cv > 0 ? r.gamma(1 / cv ** 2) * cv ** 2 : 1;
    X.push(v.map((x) => { const n = r.poisson(x * f * th); let s = 0; for (let k = 0; k < n; k++) s += sig ? Math.exp(sig * r.normal() - sig * sig / 2) : 1; return s / (x * f); }));
    w.push(v.map((x) => x * f));
  }
  return { X, w };
}
function known(d, tau2) {   // own noise variances, tau2 known
  const { m, wt } = E.cohortMeans(d), z = d.X.map((x, j) => { const s = sum(x.map((y, t) => d.w[j][t] * (y - m[j]) ** 2)) / (x.length - 1); return tau2 * wt[j] / (tau2 * wt[j] + s); });
  const M = sum(z.map((q, j) => q * m[j])) / sum(z); return z.map((q, j) => q * m[j] + (1 - q) * M);
}
const off = (d, rates) => { const { m, wt } = E.cohortMeans(d); return sum(wt.map((q, j) => q * (rates[j] - m[j]))) / sum(wt); };
L.study({ S: 'S243', seed: SEED }, () => {
  console.log('A. Exact: relative gap between the mean of a cohort weighted by 1/(a + s) and its true mean, two Poisson years, a = c * frequency');
  for (const v of [[1, 1], [2, 1], [3, 1], [5, 1], [20, 1]]) for (const f of [0.8, 1, 3]) console.log(`  volumes ${v.join(':')}, ${f} claims per unit: ` + [0.001, 0.1, 1, 10].map((c) => `c=${c} ${(100 * exact(v, f, c)).toFixed(1)} %`).join(', '));
  const corr = L.fit('corrBS/3'), bs = L.fit('BS/1');
  console.log(`B. Total minus own experience's, % of expected claims, 20 cohorts, ${N} draws. "known": own variances, tau2 known; default: corrBS/3; BS/1 balances by itself`);
  let worst = 0, seen = 0;
  for (const [name, v] of [['5 even years', [1, 1, 1, 1, 1]], ['growing 1 to 2.2', [1, 1.2, 1.5, 1.8, 2.2]], ['one year a fifth', [5, 5, 5, 5, 1]], ['2 years 20:1', [20, 1]]])
    for (const [f, cv, sig] of [[5, 0.3, 0], [5, 0.3, 1], [0.8, 0.3, 1], [0.8, 0.03, 0]]) {
      const r = E.rng(SEED), a = [], b = [], c = []; let zero = 0;
      for (let k = 0; k < N; k++) {
        const d = draw(r, 20, v, f, cv, sig); if (d.X.every((x) => sum(x) === 0)) continue;
        a.push(off(d, known(d, cv * cv)));
        const g = corr(d); b.push(off(d, g.rates)); c.push(off(d, bs(d).rates));
        if (g.rho === 0 && g.tau2 > 0) {   // the identity of Finding 198 (a) on the package's own fit
          const { m, wt } = E.cohortMeans(d), s = g.sigma2, sb = sum(g.z.map((q, j) => q * s[j])) / sum(g.z);
          worst = Math.max(worst, Math.abs(off(d, g.rates) + sum(g.z.map((q, j) => q * (s[j] - sb) * (m[j] - g.mu))) / g.tau2 / sum(wt))); seen++;
        }
        if (g.rho === 0) zero++;
      }
      const p = (x) => L.pm(L.meanSE(x), 100, 2);
      console.log(`  ${name}, ${f} claims per unit and year, level cv ${cv}, sizes ${sig ? 'lognormal(1)' : 'equal'}: known ${p(a)}; default ${p(b)} (rho 0 in ${(100 * zero / a.length).toFixed(0)} %); BS ${p(c)}`);
    }
  console.log(`C. Largest gap between the default's total and the identity, ${seen} draws with rho 0 and tau2 > 0: ${worst < 1e-9 ? 'below 1e-9' : worst.toExponential(1)}`);
});
