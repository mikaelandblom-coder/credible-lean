// S215: Bühlmann–Straub against correlated-cohort fits on Florida flood insurance (NFIP), county × year 2010–2025,
// held out by year. Data: studies/data/nfip/florida-county-year.csv (studies/runs/nfip-prep.py, literature §10cx).
//
// PROTOCOL, written and committed before any fit was run (2026-12-23).
//   Cohorts: the 67 counties. Volume w_ct: policy-years. Ratio: paid loss per policy-year.
//   Inflation: primary scores are relative within a year, so no statewide price index can change them. For the dollar
//     arm, losses are divided by I_t = the state's mean insured coverage per policy-year in year t over its 2010–2025
//     mean (from the data itself; it rose 18 %, less than consumer prices, so it is a partial index), and the
//     prediction for held-out year h is multiplied by I_h (exposure information, known without the losses).
//   Large storm years: no cap, no year and no county dropped, no hand-set threshold.
//     PRIMARY ("relative"): in the fit years each county's ratio is divided by that year's statewide ratio (times the
//     mean of those over the fit years); in the held-out year h the predicted rates are scaled to the year's actual
//     state total, the error is measured in units of the state's ratio in h, and every held-out year counts once.
//     SECONDARY ("dollar"): no year index, coverage-index dollars, predictions not rescaled, squared dollar errors
//     summed over years (the storm years decide this by construction).
//   Held out: leave one year out (primary; fit on the other 15), and fit on the 10 or 5 years before.
//   Scores: policy-year-weighted squared error (primary) and Poisson deviance, pool = 100, SE of the difference to
//     BS with held-out years as replicates.
//   Fits, none with a hand-set parameter: pool; BS; cBS (own variances, ρ = 0); corr (the app's fitVC, one common ρ);
//     corr pooled (fitVC with one noise variance); dist and dist BLUP (ρ = r∞ + r₀·exp(−d/R), S107).
//   The comparison that answers the question: corr and dist against BS, relative, leave one year out.
// Run: node studies/runs/nfip-county.js [WIN=0]
'use strict';
const fs = require('fs'), path = require('path');
const E = require('../../app/engine.js');
const sum = (a) => a.reduce((s, x) => s + x, 0);
// distFit and rhoZero are S107's (runs/rma-corn-dist.js, which cannot be required without the RMA data).
const RGRID = Array.from({ length: 31 }, (_, i) => 10 * Math.pow(200, i / 30));
function distFit(data, dist) {
  const vc = E.fitVC(data), { m, wt } = E.cohortMeans(data), J = m.length, n = data.w[0].length;
  const sg = vc.sigma2.map(Math.sqrt);
  // pair estimates ρ̂ᵢⱼ = Qᵢⱼ / (σ̃ᵢσ̃ⱼ((T − 2) + Sᵢⱼ²/(wᵢ*wⱼ*)))
  const S = [], P = [];
  for (let i = 0; i < J; i++) { S.push([]); for (let k = 0; k < J; k++) { let s = 0; for (let t = 0; t < n; t++) s += Math.sqrt(data.w[i][t] * data.w[k][t]); S[i].push(s); } }
  for (let i = 0; i < J; i++) for (let k = i + 1; k < J; k++) {
    let q = 0; for (let t = 0; t < n; t++) q += Math.sqrt(data.w[i][t] * data.w[k][t]) * (data.X[i][t] - m[i]) * (data.X[k][t] - m[k]);
    P.push([dist[i][k], q / (sg[i] * sg[k] * ((n - 2) + S[i][k] ** 2 / (wt[i] * wt[k])))]);
  }
  // least squares in (r∞, r₀) for each R, under r∞, r₀ ≥ 0, r∞ + r₀ ≤ 1 (checked on the vertices and edges)
  let best = null;
  for (const R of RGRID) {
    const e = P.map(([d]) => Math.exp(-d / R)), y = P.map((p) => p[1]);
    const N = P.length, se = sum(e), see = sum(e.map((x) => x * x)), sy = sum(y), sey = sum(e.map((x, i) => x * y[i])), syy = sum(y.map((x) => x * x));
    const loss = (a, b) => syy - 2 * a * sy - 2 * b * sey + a * a * N + 2 * a * b * se + b * b * see;
    const cl = (x) => Math.min(1, Math.max(0, x));
    const det = N * see - se * se;
    const cands = [[0, 0], [cl(sy / N), 0], [0, cl(sey / see)]];
    if (det > 0) cands.push([(see * sy - se * sey) / det, (N * sey - se * sy) / det]);
    // edge r∞ + r₀ = 1: a = 1 − b
    const f0 = loss(1, 0), f5 = loss(0.5, 0.5), f1 = loss(0, 1), A2 = 2 * (f0 - 2 * f5 + f1), B1 = -3 * f0 + 4 * f5 - f1;
    const bb = A2 > 0 ? cl(-B1 / (2 * A2)) : 0; cands.push([1 - bb, bb]);
    for (const [a, b] of cands) {
      if (a < 0 || b < 0 || a + b > 1 + 1e-12) continue;
      const L = loss(a, b); if (!best || L < best.L) best = { L, a, b, R };
    }
  }
  const rho = (i, k) => (i === k ? 1 : best.a + best.b * Math.exp(-dist[i][k] / best.R));
  const Sig = m.map((_, i) => m.map((_, k) => sg[i] * sg[k] * rho(i, k) * S[i][k] / (wt[i] * wt[k])));
  const t2 = Math.max(E.thesisTau(m, wt, Sig).tau2, 0);
  const K = Sig.map((r, i) => r.map((x, k) => (i === k ? x + t2 : x)));
  const { b, z } = E.bestBlendWeights(K, t2);
  const blend = E.blend(m, z, b).rates;
  const blup = m.map((_, j) => { const d = E.blupWeight(K, t2, j); return sum(d.map((x, i) => x * m[i])); });
  return { blend, blup, par: best, t2, K, wt, sigma2: vc.sigma2 };
}
function rhoZero(data) {   // corrBS with ρ = 0 (as S86, S106)
  const vc = E.fitVC(data), { m, wt } = E.cohortMeans(data);
  const Sig = wt.map((x, i) => wt.map((_, j) => (i === j ? vc.sigma2[i] / x : 0)));
  const t2 = Math.max(E.thesisTau(m, wt, Sig).tau2, 0);
  const K = Sig.map((r, i) => r.map((x, j) => (i === j ? x + t2 : x)));
  const { b, z } = E.bestBlendWeights(K, t2);
  return E.blend(m, z, b).rates;
}

// ---------------------------------------------------------------- data
const Y0 = 2010, T = 16;
const rec = new Map();
for (const l of fs.readFileSync(path.join(__dirname, '../data/nfip/florida-county-year.csv'), 'utf8').trim().split('\n').slice(1)) {
  const [fips, y, py, cov, claims, paid, lat, lon] = l.split(',');
  if (!rec.has(fips)) rec.set(fips, { fips, lat: +lat, lon: +lon, w: Array(T), cov: Array(T), L: Array(T), N: Array(T) });
  const r = rec.get(fips), t = +y - Y0; r.w[t] = +py; r.cov[t] = +cov * 1e6; r.L[t] = +paid; r.N[t] = +claims;
}
const C = [...rec.values()], J = C.length;
const years = [...Array(T).keys()];
const PY = years.map((t) => sum(C.map((c) => c.w[t])));
const M = years.map((t) => sum(C.map((c) => c.L[t])) / PY[t]);          // state's paid per policy-year
const cov = years.map((t) => sum(C.map((c) => c.cov[t])) / PY[t]), I = cov.map((x) => x / (sum(cov) / T));
const rad = Math.PI / 180;
const km = (a, b) => { const h = Math.sin((b.lat - a.lat) * rad / 2) ** 2 + Math.cos(a.lat * rad) * Math.cos(b.lat * rad) * Math.sin((b.lon - a.lon) * rad / 2) ** 2; return 2 * 6371 * Math.asin(Math.sqrt(h)); };
const dist = C.map((a) => C.map((b) => km(a, b)));

// relative arm: divide the state's year out (mean of the fit years' indices kept, as S107); dollar arm: coverage index
function fitData(keep, arm) {
  const mi = sum(keep.map((t) => M[t])) / keep.length;
  return { X: C.map((c) => keep.map((t) => c.L[t] / c.w[t] * (arm === 'rel' ? mi / M[t] : 1 / I[t]))), w: C.map((c) => keep.map((t) => c.w[t])) };
}
const names = ['pool', 'BS', 'cBS r=0', 'corr', 'corr pooled', 'dist', 'dist BLUP'];
function fits(data) {
  const vc = E.fitVC(data), df = distFit(data, dist);
  return { R: [E.fitPool(data).rates, E.fitBS(data).rates, rhoZero(data), vc.rates, E.fitVC(data, { pooled: true }).rates, df.blend, df.blup], vc, df };
}

// ---------------------------------------------------------------- held out
const LOSS = { se: (p, y) => (p - y) ** 2, pd: (p, y) => 2 * ((y > 0 ? y * Math.log(y / Math.max(p, 1e-9)) : 0) - (y - p)) };
const WIN = +(process.argv[2] || 0), held = years.slice(WIN);
const score = {}, neg = names.map(() => 0);   // score[arm][loss][fit][held index]
const par = [];
held.forEach((h, hi) => {
  const keep = WIN ? years.slice(h - WIN, h) : years.filter((t) => t !== h);
  for (const arm of ['rel', 'dollar']) {
    const f = fits(fitData(keep, arm));
    if (arm === 'rel') par.push({ h: Y0 + h, rho: f.vc.rho, a: f.df.par.a, b: f.df.par.b, R: f.df.par.R });
    const w = C.map((c) => c.w[h]), y = C.map((c) => c.L[h] / c.w[h]), W = sum(w);
    for (const L of ['se', 'pd']) {
      score[arm] = score[arm] || { se: names.map(() => []), pd: names.map(() => []) };
      f.R.forEach((r, i) => {
        let v;
        if (arm === 'rel') { const g = M[h] * W / sum(r.map((x, j) => w[j] * x)); v = sum(r.map((x, j) => w[j] * LOSS[L](g * x / M[h], y[j] / M[h]))) / W; }
        else v = sum(r.map((x, j) => w[j] * LOSS[L](x * I[h], y[j])));
        score[arm][L][i].push(v);
      });
    }
    if (arm === 'rel') f.R.forEach((r, i) => { neg[i] += r.filter((x) => x < 0).length; });
  }
});

// ---------------------------------------------------------------- report
const sd = (a) => { const m = sum(a) / a.length; return Math.sqrt(sum(a.map((x) => (x - m) ** 2)) / (a.length - 1)); };
const iBS = names.indexOf('BS');
const row = (s, sub) => names.map((n, i) => {
  const ix = held.map((_, k) => k).filter(sub || (() => true));
  const p = sum(ix.map((k) => s[0][k])), d = ix.map((k) => s[i][k] - s[iBS][k]);
  return `${(100 * sum(ix.map((k) => s[i][k])) / p).toFixed(1)} ±${(100 * Math.sqrt(d.length) * sd(d) / p).toFixed(1)}`.padStart(14);
}).join('');
console.log(`Florida NFIP, ${J} counties, ${Y0}–${Y0 + T - 1}. ${WIN ? `Fit on the ${WIN} years before (held out ${Y0 + WIN}–${Y0 + T - 1})` : 'Leave one year out'}.`);
console.log('pool = 100;  ± SE of the difference to BS, held-out years as replicates');
console.log(''.padEnd(22) + names.map((n) => n.padStart(14)).join(''));
for (const arm of ['rel', 'dollar']) for (const L of ['se', 'pd']) console.log(`${arm === 'rel' ? 'PRIMARY relative' : 'dollar'} ${L}`.padEnd(22) + row(score[arm][L]));
console.log('\nwithout one held-out storm year (relative se / dollar se):');
for (const y of [2017, 2022, 2024]) for (const arm of ['rel', 'dollar']) if (held.includes(y - Y0)) console.log(`${arm} without ${y}`.padEnd(22) + row(score[arm].se, (k) => held[k] !== y - Y0));
console.log('\nper held-out year, squared error as % of pool (relative arm), and the year\'s share of the dollar pool error');
const dp = sum(score.dollar.se[0]);
held.forEach((h, k) => console.log(`  ${Y0 + h} ${(M[h]).toFixed(0).padStart(5)} $/py`.padEnd(22) + names.map((_, i) => (100 * score.rel.se[i][k] / score.rel.se[0][k]).toFixed(1).padStart(14)).join('') + `   ${(100 * score.dollar.se[0][k] / dp).toFixed(1)}%`));
console.log('\nnegative predicted rates (relative arm, county-years):', names.map((n, i) => `${n} ${neg[i]}`).join(', '));
const rg = (k) => { const a = par.map((p) => p[k]).sort((x, y) => x - y); return `${a[a.length >> 1].toFixed(2)} (${a[0].toFixed(2)}–${a[a.length - 1].toFixed(2)})`; };
console.log(`fitted correlation, relative arm, median (range): common ρ ${rg('rho')}; dist r∞ ${rg('a')}, r₀ ${rg('b')}, R km ${rg('R')}`);

// Finding 65's gate, if a K̂ fitted on all 16 years were the truth
if (!WIN) {
  console.log('\nif K̂ (all 16 years) were true: level MSE ignore / BLUP, level MSE as % of one year\'s noise, bound on the held-out gain of modelling the correlation');
  for (const arm of ['rel', 'dollar']) {
    const df = distFit(fitData(years, arm), dist), pr = E.correlationPrice(df.K, df.t2, df.wt), W = pr.weighted;
    const noise = sum(df.wt.map((x, j) => x * df.sigma2[j] / (x / T))) / sum(df.wt);
    console.log(`  ${arm}: ${(W.ignore / W.best).toFixed(3)}  ${(100 * W.best / noise).toFixed(1)}%  ≤ ${(100 * (W.ignore - W.best) / (W.ignore + noise)).toFixed(2)}%   (τ̂² ${df.t2.toPrecision(3)}, ρ fit r∞ ${df.par.a.toFixed(2)} r₀ ${df.par.b.toFixed(2)} R ${df.par.R.toFixed(0)} km)`);
  }
}

// ---------------------------------------------------------------- added after the first run (not in the protocol)
// "Each year counts once" does not make years equal: a year whose losses sit in small counties has large relative errors.
if (!WIN) {
  const s = score.rel.se[0], tot = sum(s);
  console.log('\nPOST HOC. share of the relative pool error by held-out year:', held.map((h, k) => `${Y0 + h} ${(100 * s[k] / tot).toFixed(1)}%`).join(', '));
  console.log('relative se without:'.padEnd(22));
  for (const drop of [[2018], [2021], [2018, 2021]]) console.log(`  ${drop.join(', ')}`.padEnd(22) + row(score.rel.se, (k) => !drop.includes(held[k] + Y0)));
  console.log('held-out years better / worse than BS by more than 0.1 % (relative se):', names.map((n, i) => { const r = held.map((_, k) => score.rel.se[i][k] / score.rel.se[iBS][k]); return `${n} ${r.filter((x) => x < 0.999).length}/${r.filter((x) => x > 1.001).length}`; }).join(', '));
  const rel = (ts) => C.map((c) => sum(ts.map((t) => c.L[t] / c.w[t] / M[t])) / ts.length);
  const corr = (a, b) => { const ma = sum(a) / a.length, mb = sum(b) / b.length; return sum(a.map((x, i) => (x - ma) * (b[i] - mb))) / Math.sqrt(sum(a.map((x) => (x - ma) ** 2)) * sum(b.map((x) => (x - mb) ** 2))); };
  const rank = (a) => { const r = []; a.map((x, i) => [x, i]).sort((p, q) => p[0] - q[0]).forEach(([, i], k) => { r[i] = k; }); return r; };
  console.log('county relativity (mean of yearly county/state ratios), correlation between two sets of years:');
  for (const [nm, p, q] of [['odd / even', years.filter((t) => t % 2), years.filter((t) => !(t % 2))], ['2010–17 / 2018–25', years.slice(0, 8), years.slice(8)]]) console.log(`  ${nm}: rank ${corr(rank(rel(p)), rank(rel(q))).toFixed(2)}, linear ${corr(rel(p), rel(q)).toFixed(2)}`);
  const full = fitData(years, 'rel'), bs = E.fitBS(full), vc = E.fitVC(full);
  console.log(`all 16 years, relative: BS τ̂² ${bs.tau2.toPrecision(3)}, z ${Math.min(...bs.z).toFixed(2)}–${Math.max(...bs.z).toFixed(2)}; fitVC τ̂² ${vc.steps.find((x) => x.name === 'τ̂²').values[0].toPrecision(3)} (truncated to 0 when negative)`);
}
