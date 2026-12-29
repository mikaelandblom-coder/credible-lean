// Reference numbers of every named fit (Engine.FITS) and of the shared tools, on eight small data sets. Not a study: a guard.
// CI reruns it and compares with the saved output (the manifest row with "ci": true), so a fit cannot change its meaning unnoticed (studies/ENGINE.md, "Guard").
// If a line changes: the engine must get a new fit name (corrBS/4, ...) and the old one keep its numbers; new names add lines here.
// Run: node studies/runs/reference.js
'use strict';
const L = require('./lib.js');
const { E, range, sum } = L, num = (x, digits) => (x == null ? '–' : Number.isFinite(x) ? x.toPrecision(digits || 10) : String(x));

const sim = (p, seed) => E.draw(E.makeWorld(p), E.rng(seed)).data;
const cut = (d, lost) => ({ X: d.X.map((r, j) => r.map((x, t) => (lost(j, t) ? 0 : x))), w: d.w.map((r, j) => r.map((w, t) => (lost(j, t) ? 0 : w))) });
const short = cut(sim({ J: 6, T: 6, rho: 0.3, noiseSpread: 1 }, 3), (j, t) => (j === 0 && t < 5) || j === 1 || (j === 2 && t === 0));
const SMALL = 36;   // a draw whose eq. (39) τ̂² is negative while MINQUE's is not
const CAPPED = 'ρ̂ above 1, capped';   // ρ̂ = 1 − 1e-9 makes K̂ nearly singular: the last bits of another machine grow to 1e-8, so 6 digits here
const DATA = {
  'simulated 8 × 10, ρ 0.3': sim({ J: 8, T: 10, rho: 0.3, noiseSpread: 1 }, 1),
  'simulated 20 × 5, ρ 0.6': sim({ J: 20, T: 5, rho: 0.6, volume: 4400 }, 2),
  'one region with 1 year, one with 0': short,
  'small volumes, eq. (39) negative': sim({ J: 8, T: 5, rho: 0.3, noiseSpread: 1, volume: 50 }, SMALL),
  'ρ̂ near 1': sim({ J: 6, T: 8, rho: 0.98, volume: 4400 }, 4),
  [CAPPED]: sim({ J: 6, T: 10, rho: 0.99, noiseSpread: 2 }, 22),
  'Hachemeister 5 × 12': L.DataSets.hachemeister(),
  'workers’ comp. classes 1–30': L.table(L.csv('workerscomp.csv').filter((r) => r.CL <= 30), { unit: 'CL', period: 'YR', w: (r) => r.PR / 1e6, x: (r) => r.LOSS / r.PR }),
};

L.study({ S: 'reference', seed: [1, 2, 3, SMALL, 4, 22] }, () => {
  // the page's corrBS and BLUP are corrBS/3 and BLUP/3 (corrBS/4, S268, and corrBS/5, S270, are not on the page)
  for (const [name, d] of Object.entries(DATA)) for (const [id, top] of [['vc', 'corrBS/3'], ['blup', 'BLUP/3']]) {
    if (E.fitWith(id, d).rates.some((x, j) => !Object.is(x, L.fit(top)(d).rates[j]))) throw new Error(`the page's "${id}" is no longer ${top} (${name})`);
  }
  for (const [name, d] of Object.entries(DATA)) {
    console.log(`\n${name}: ${d.X.length} units, ${sum(d.w.map((r) => r.filter((w) => w > 0).length))} cells, volume ${num(sum(d.w.map(sum)))}, Σ X ${num(sum(d.X.map(sum)))}`);
    console.log('fit          first rate     last rate      weighted mean  Σ rate²        z of the last  τ̂²');
    const wt = d.w.map(sum), J = wt.length, digits = name === CAPPED ? 6 : 10;
    for (const id of Object.keys(E.FITS)) {
      const f = L.fit(id)(d);
      console.log(id.padEnd(12), [f.rates[0], f.rates[J - 1], L.wmean(f.rates, wt), L.dot(f.rates, f.rates), f.z && f.z[J - 1], f.tau2].map((x) => num(x, digits).padEnd(14)).join(' ').trimEnd());
    }
    const cf = E.crossFitLevel(d), jk = E.observedPart(d).data;
    console.log(`cross-fitted level ${num(cf && cf.level, digits)}; leave-one-year-out loss BS ${num(E.loyoLoss(d, E.fitBS), digits)}, corrBS ${num(E.loyoLoss(d, L.fit('corrBS/3')), digits)}; jackknife error of the first region ${num(E.jackknifeMSEP(jk).msep[0], digits)}`);
  }
  const cas = L.cas(), all = range(cas.J), links = L.casLinks(cas, all), r = E.rng(5), x = range(400).map(() => r());
  console.log(`\nSchedule P paid, ${cas.J} companies: development to ultimate ${links.slice(1, 10).map((f) => f.toFixed(6)).join(' ')}`);
  console.log(`tools on 400 uniforms, seed 5: mean ${num(L.meanSE(x).m)}, se ${num(L.meanSE(x).se)}, median ${num(L.quantile(x, 0.5))}, bootstrap sd of the mean ${num(L.meanSE(L.bootstrap(x, 200, 6, (s) => sum(s) / s.length)).se * Math.sqrt(200))}`);
  console.log(`quasi-Poisson slope of y = 1..6 on log(1..6): ${num(L.quasiPoisson(range(6).map((i) => [1, Math.log(i + 1)]), range(6).map((i) => i + 1))[1])}`);
});
