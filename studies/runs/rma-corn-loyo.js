// Part 2 of the crop-insurance study (data and part 1: studies/runs/rma-corn.js). Existing fits scored by leaving
// one year out, per state (cohorts = the state's counties, states with ≥ MINJ counties): fit on the other 23 years,
// predict each county's loss cost in the held-out year. Liability-weighted squared error and Poisson deviance,
// summed over held-out years and states, pool = 100. 'abs' scores the rates as they are; 'rel' rescales each
// fit's rates to the held-out year's state total first (relativities within the state: the state level is a
// separate question). Fit data: raw (a fit with correlated noise sees the state's year effect as common
// correlation) or with the per-state year index divided out (estimated on the fit years only).
// SE: paired difference to BS, years as replicates (sd over held-out years × √n).
// With WIN > 0: fit on the WIN years just before the held-out year instead (forecast from a short history).
// Run: node studies/runs/rma-corn-loyo.js [MINJ=30] [WIN=0]
'use strict';
const E = require('../../app/engine.js');
const D = require('./rma-corn.js');
const sum = (a) => a.reduce((s, x) => s + x, 0);
const MINJ = +(process.argv[2] || 30), WIN = +(process.argv[3] || 0), T = D.T;

function rhoZero(data) {   // corrBS with ρ = 0 (as studies/runs/workerscomp.js)
  const vc = E.fitVC(data), { m, wt } = E.cohortMeans(data);
  const Sig = wt.map((x, i) => wt.map((_, j) => (i === j ? vc.sigma2[i] / x : 0)));
  const t2 = Math.max(E.thesisTau(m, wt, Sig).tau2, 0);
  const K = Sig.map((r, i) => r.map((x, j) => (i === j ? x + t2 : x)));
  const { b, z } = E.bestBlendWeights(K, t2);
  return E.blend(m, z, b).rates;
}
const FITS = {
  pool: (d) => E.fitPool(d).rates, own: (d) => E.cohortMeans(d).m, BS: (d) => E.fitBS(d).rates,
  'cBS r=0': rhoZero, cBS: (d) => E.fitVC(d).rates, BLUP: (d) => E.fitBLUP(d).rates,
  'full S': (d) => E.fitCorr(d).rates,
};
const names = Object.keys(FITS);
function yearAdjust(X, W) {   // per-state multiplicative year index, from these years only
  const n = X[0].length, idx = Array.from({ length: n }, (_, t) => sum(X.map((r, j) => W[j][t] * r[t])) / sum(W.map((r) => r[t])));
  const mi = sum(idx) / n;
  return X.map((r) => r.map((x, t) => (idx[t] > 0 ? x * mi / idx[t] : x)));
}
const LOSS = { se: (p, y) => (p - y) ** 2, pd: (p, y) => 2 * ((y > 0 ? y * Math.log(y / Math.max(p, 1e-9)) : 0) - (y - p)) };

const big = D.states.map((s, i) => ({ s, js: D.sid.map((x, j) => (x === i ? j : -1)).filter((j) => j >= 0) })).filter((g) => g.js.length >= MINJ);
console.log(WIN ? `fit window: the ${WIN} years before each held-out year (held out ${D.Y0 + WIN}–${D.Y0 + T - 1})` : 'leave one year out (fit on the other 23)');
console.log(`states with ≥ ${MINJ} counties: ${big.map((g) => `${g.s} ${g.js.length}`).join(', ')}`);

const tot = {}, perYear = {};   // key → loss → fit → value; per held-out year for the SE
const info = [];
for (const g of big) {
  const X = g.js.map((j) => D.X0[j]), W = g.js.map((j) => D.W0[j]);
  for (let h = WIN; h < T; h++) {
    const keep = WIN ? [...Array(WIN).keys()].map((i) => h - WIN + i) : [...Array(T).keys()].filter((t) => t !== h);
    const Wf = W.map((r) => keep.map((t) => r[t])), Xr = X.map((r) => keep.map((t) => r[t]));
    const y = X.map((r) => r[h]), w = W.map((r) => r[h]);
    for (const adj of [false, true]) {
      const data = { X: adj ? yearAdjust(Xr, Wf) : Xr, w: Wf };
      if (h === WIN) { const vc = E.fitVC(data), bs = E.fitBS(data); info.push(`${g.s}${adj ? ' adj' : ' raw'}: BS z ${Math.min(...bs.z).toFixed(2)}–${Math.max(...bs.z).toFixed(2)}, cBS ρ̂ ${vc.rhoRaw.toFixed(3)}`); }
      const R = names.map((n) => FITS[n](data));
      for (const rel of [false, true]) {
        const key = `${adj ? 'adj' : 'raw'} ${rel ? 'rel' : 'abs'}`;
        tot[key] = tot[key] || { se: names.map(() => 0), pd: names.map(() => 0) };
        perYear[key] = perYear[key] || { se: names.map(() => Array(T).fill(0)), pd: names.map(() => Array(T).fill(0)) };
        R.forEach((r, i) => {
          const gsc = rel ? sum(w.map((x, j) => x * y[j])) / sum(w.map((x, j) => x * r[j])) : 1;
          for (const L of ['se', 'pd']) {
            const v = sum(r.map((x, j) => w[j] * LOSS[L](gsc * x, y[j])));
            tot[key][L][i] += v; perYear[key][L][i][h] += v;
          }
        });
      }
    }
  }
}
console.log(info.join('\n'));
const sd = (a) => { const m = sum(a) / a.length; return Math.sqrt(sum(a.map((x) => (x - m) ** 2)) / (a.length - 1)); };
const iBS = names.indexOf('BS');
for (const L of ['se', 'pd']) {
  console.log(`\n${L === 'se' ? 'squared error' : 'Poisson deviance'}, liability-weighted, all states and held-out years, pool = 100;  (± SE of the difference to BS, years as replicates)`);
  console.log('             ' + names.map((n) => n.padStart(16)).join(''));
  for (const key in tot) {
    const p = tot[key][L][0];
    console.log(`  ${key}    ` + names.map((n, i) => {
      const d = perYear[key][L][i].map((v, t) => v - perYear[key][L][iBS][t]).slice(WIN);
      return `${(100 * tot[key][L][i] / p).toFixed(1)} ±${(100 * Math.sqrt(d.length) * sd(d) / p).toFixed(1)}`.padStart(16);
    }).join(''));
  }
}
