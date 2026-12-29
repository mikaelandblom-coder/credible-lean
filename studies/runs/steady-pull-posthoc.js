// S270, POST HOC (written after steady-pull-short.js had been read; a first version ran in a scratch file with the same seeds). S268 found corrBS/4 steady with 5 years (largest change of the mean weight 0.097
// at log-range 0.2, limit 0.1); S270 found 0.18. Chance? S268's part 1 again for corrBS/4, T = 5, log-range 0.2: 5 x 100 new portfolios. Exploration, no verdict.
// Run: node studies/runs/steady-pull-posthoc.js
'use strict';
const L = require('./lib.js'), { E, sum, range } = L, SEEDS = [1, 2, 3, 4, 5].map((k) => 99000 + k);
L.study({ S: 'S270', seed: SEEDS }, () => {
  for (const seed of SEEDS) {
    const r = E.rng(seed), chi = () => r.normal() ** 2, d = [];
    for (let k = 0; k < 100; k++) {
      const X = range(100).map(() => { const l = 10 + 0.4 * chi(); return range(5).map(() => l + chi()); }), vols = () => range(100).map(() => Array(5).fill(Math.exp(0.2 * r())));
      const mean = (w) => sum(E.vcEstimate({ X, w }, { vcW: 'within', tau: 'minque' }).zeta) / 100;
      d.push(Math.abs(mean(vols()) - mean(vols())));
    }
    d.sort((a, b) => b - a);
    console.log(`seed ${seed}: largest change of the mean weight ${d[0].toFixed(3)}, above 0.1 in ${d.filter((x) => x > 0.1).length} of 100, median ${d[50].toFixed(3)}`);
  }
});
