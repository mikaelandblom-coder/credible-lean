// S245: does Bühlmann–Straub with a year-centred noise variance (BSy/1, Finding 143) predict held-out crop years better
// than plain Bühlmann–Straub? Raw corn loss costs by county, a data set with large common year effects (S144).
//
// PROTOCOL, written and committed before BSy was run on these data (2026-12-26).
//   Seen before writing it: these data are NOT fresh. S106, S144, S145, S146 and the thin and total studies used them, and
//     Finding 143 was found by explaining S144. Known numbers (saved outputs of S144, engine of that time), liability-weighted,
//     pool = 100, raw data, 5 fit years: squared error of relativities own 134.7, BS 99.8, corrBS 6726.7, BLUP 1263.1;
//     Poisson deviance of relativities own 125.9, BS 98.2; BS's z as low as 0.00–0.06 in Michigan and 0.00 in Ohio (first
//     window). After the state year index is divided out BS has higher z, and its squared error of relativities is 106.0
//     against the pool's 100: more credibility did not help there. A plain run of rma-prep.js (count of county-years) is the
//     only thing run for this study so far. No result of BSy on these data has been seen. Expectation, stated to be
//     checked: uncertain; the year-adjusted arm of S144 suggests BSy may well do worse than BS on squared error.
//   Data: studies/data/rma/corn-county.csv (rma-prep.js, downloaded again 2026-12-26; hash in the output; USDA may have
//     revised years, so the fits also in S144 are printed to compare). As S144: counties with liability ≥ $1M in every year
//     2001–2024 (a choice that looks ahead, the same for every fit), states with ≥ 30 of them, each state fitted alone.
//     Cohort = county, ratio = loss cost in % of liability, volume = liability. Nothing else dropped or capped.
//     The volumes are not in proportion, so Finding 143's immunity is NOT proved for these data: BSy's σ̂² does not see a
//     year effect, its means and τ̂² can.
//   Held out: one year; fitted on the 5 years before (PRIMARY, S144's headline, where a year effect averages out least),
//     on the 10 years before, and on all other 23 years (leave one year out, which uses later years).
//   Fits, none with a hand-set number: pool/1, own/1, BS/1, BSy/1, corrBS/3 (the package's default), BLUP/3 (the page's
//     recommended model), and 'BS adj' = BS/1 after dividing each fit year by the state's year index (S144's adj arm), the
//     simple alternative that needs no new fit.
//   PRIMARY score: liability-weighted squared error of relativities: each fit's rates rescaled to the held-out year's
//     total of its state (nobody can price the year's level), 5 fit years, summed over states and held-out years, pool = 100.
//   PRIMARY comparison: BSy − BS. Secondary comparisons of BSy: with own, pool, BS adj, corrBS, BLUP. Secondary scores:
//     Poisson deviance of relativities; both scores for the rates as they are (absolute).
//   Uncertainty: SE of each difference with held-out years as replicates (states of one year move together). The fit
//     windows overlap, so years are not independent and the SE is rough. 19, 14 and 24 held-out years.
//   What counts: BSy helps on these data if the primary difference is below −2 SE; against the fit if it is above +2 SE,
//     or if BSy does not beat the pool by 2 SE (credibility with it adds nothing shown), or if 'BS adj' beats it by 2 SE
//     (dividing out the index is enough). Anything within 2 SE is "no difference seen". Secondary rows do not replace the
//     primary one.
//   Also reported: per state the primary score; the primary difference without the two held-out years with the largest
//     absolute share of it; and, to say what the fit did, per window the share of fits with τ̂² = 0, the median z of BS and
//     BSy, the median σ̂² of BSy over that of BS, and the departure of the volumes from proportion (profileGap).
//   One run, no seed (nothing is random). Anything added after seeing output is marked post hoc.
// Run: node studies/runs/rma-prep.js (data, see its header), then node studies/runs/rma-corn-bsy.js
'use strict';
const fs = require('node:fs'), path = require('node:path'), crypto = require('node:crypto');
const L = require('./lib.js'), { E, sum, LOSS } = L, P = console.log;
const D = require('./rma-corn.js'), T = D.T, MINJ = 30;

function yearAdjust(X, W) {   // S144's: per-state multiplicative year index, from the fit years only
  const n = X[0].length, idx = Array.from({ length: n }, (_, t) => sum(X.map((r, j) => W[j][t] * r[t])) / sum(W.map((r) => r[t])));
  const mi = sum(idx) / n;
  return X.map((r) => r.map((x, t) => (idx[t] > 0 ? x * mi / idx[t] : x)));
}
const NAMED = ['pool/1', 'own/1', 'BS/1', 'BSy/1', 'corrBS/3', 'BLUP/3'], names = [...NAMED, 'BS adj'];
const iP = 0, iBS = names.indexOf('BS/1'), iY = names.indexOf('BSy/1');
const SCORES = [['se', true, 'squared error, relativities'], ['pd', true, 'Poisson deviance, relativities'], ['se', false, 'squared error, rates as they are'], ['pd', false, 'Poisson deviance, rates as they are']];
const WINDOWS = [[5, '5 years before'], [10, '10 years before'], [0, 'leave one year out']];

const states = D.states.map((s, i) => ({ s, js: D.sid.map((x, j) => (x === i ? j : -1)).filter((j) => j >= 0) })).filter((g) => g.js.length >= MINJ);

function run(win) {
  const folds = L.holdOut(T, win);
  const zero = () => names.map(() => folds.map(() => 0));
  const tot = SCORES.map(zero), byState = states.map(zero), diag = { n: 0, bs0: 0, y0: 0, zbs: [], zy: [], ratio: [], gap: [] };
  states.forEach((g, gi) => {
    const X = g.js.map((j) => D.X0[j]), W = g.js.map((j) => D.W0[j]);
    folds.forEach(({ held: h, fit }, k) => {
      const Wf = W.map((r) => fit.map((t) => r[t])), Xf = X.map((r) => fit.map((t) => r[t])), data = { X: Xf, w: Wf };
      const y = X.map((r) => r[h]), w = W.map((r) => r[h]);
      const fits = NAMED.map((n) => L.fit(n)(data));
      const bs = fits[iBS], by = fits[iY];
      diag.n++; diag.bs0 += bs.tau2 > 0 ? 0 : 1; diag.y0 += by.tau2 > 0 ? 0 : 1;
      diag.zbs.push(...bs.z); diag.zy.push(...by.z); diag.ratio.push(by.sigma2 / bs.sigma2); diag.gap.push(by.profileGap);
      const R = [...fits.map((f) => f.rates), L.fit('BS/1')({ X: yearAdjust(Xf, Wf), w: Wf }).rates];
      R.forEach((r, i) => {
        const scale = sum(w.map((x, j) => x * y[j])) / sum(w.map((x, j) => x * r[j]));
        SCORES.forEach(([l, rel], s) => {
          const v = sum(r.map((x, j) => w[j] * LOSS[l]((rel ? scale : 1) * x, y[j])));
          tot[s][i][k] += v; if (s === 0) byState[gi][i][k] += v;
        });
      });
    });
  });
  return { folds, tot, byState, diag };
}

const col = (xs) => xs.map((x) => String(x).padStart(16)).join('');
const value = (v, se) => `${v.toFixed(1)} ±${se.toFixed(1)}`;
/** a − b over held-out years (entries `on`), in % of the pool's total: [value, SE]. */
function diff(a, b, pool, on) {
  const pick = (x) => (on ? on.map((k) => x[k]) : x), p = sum(pick(pool)) / 100, d = L.paired(pick(a), pick(b)), n = pick(a).length;
  return [n * d.m / p, n * d.se / p];
}

L.study({ S: 'S245', seed: 'none' }, () => {
  const file = path.join(__dirname, '../data/rma/corn-county.csv');
  P(`corn loss cost by county, data corn-county.csv ${crypto.createHash('sha256').update(fs.readFileSync(file)).digest('hex').slice(0, 8)}`);
  P(`states with ≥ ${MINJ} counties: ${states.map((g) => `${g.s} ${g.js.length}`).join(', ')}`);
  for (const [win, label] of WINDOWS) {
    const R = run(win), years = R.folds.map((f) => 2001 + f.held);
    P(`\n================ fit: ${label}; held out ${years[0]}–${years.at(-1)} (${years.length} years)${win === 5 ? '  [PRIMARY window]' : ''}`);
    P('\npool = 100  (± SE of the difference to BS/1, held-out years as replicates)');
    P(''.padEnd(36) + col(names));
    SCORES.forEach(([, , name], s) => P(name.padEnd(36) + col(names.map((_, i) => { const r = L.relative(R.tot[s][i], R.tot[s][iP], R.tot[s][iBS]); return value(r.v, r.se); }))));
    P('\nBSy/1 minus each other fit, points of the pool (negative: BSy better), ± 1 SE');
    P(''.padEnd(36) + col(names.filter((_, i) => i !== iY)));
    SCORES.forEach(([, , name], s) => P(name.padEnd(36) + col(names.map((_, i) => i).filter((i) => i !== iY).map((i) => value(...diff(R.tot[s][iY], R.tot[s][i], R.tot[s][iP]))))));
    const se = R.tot[0], d = R.folds.map((_, k) => se[iY][k] - se[iBS][k]), all = R.folds.map((_, k) => k);
    const top = all.slice().sort((a, b) => Math.abs(d[b]) - Math.abs(d[a])).slice(0, 2), rest = all.filter((k) => !top.includes(k));
    const [v, e] = diff(se[iY], se[iBS], se[iP], rest);
    P(`\nprimary score, BSy − BS without ${top.map((k) => years[k]).sort().join(' and ')} (largest absolute shares): ${value(v, e)}`);
    P(`held-out years with BSy better / worse than BS on the primary score: ${d.filter((x) => x < 0).length} / ${d.filter((x) => x > 0).length}`);
    P('\nprimary score by state (pool of the state = 100; ± SE of the difference to BS/1)');
    P(''.padEnd(36) + col(names));
    states.forEach((g, gi) => P(`  ${g.s} (${g.js.length})`.padEnd(36) + col(names.map((_, i) => { const r = L.relative(R.byState[gi][i], R.byState[gi][iP], R.byState[gi][iBS]); return value(r.v, r.se); }))));
    const q = (a, p) => L.quantile(a, p).toFixed(2), G = R.diag;
    P(`\nfits (state × held-out year): ${G.n}; τ̂² = 0 in ${G.bs0} (BS) and ${G.y0} (BSy)`);
    P(`z, median (10 %–90 %): BS ${q(G.zbs, 0.5)} (${q(G.zbs, 0.1)}–${q(G.zbs, 0.9)}), BSy ${q(G.zy, 0.5)} (${q(G.zy, 0.1)}–${q(G.zy, 0.9)})`);
    P(`σ̂² of BSy over that of BS, median (range): ${q(G.ratio, 0.5)} (${Math.min(...G.ratio).toFixed(2)}–${Math.max(...G.ratio).toFixed(2)})`);
    P(`departure of the volumes from proportion, median (largest): ${q(G.gap, 0.5)} (${Math.max(...G.gap).toFixed(2)})`);
  }
});
