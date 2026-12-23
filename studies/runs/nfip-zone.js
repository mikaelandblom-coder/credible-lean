// S216: does a flood-zone tariff carry the loss level that county rates could not (S215)? Florida NFIP, county × zone
// group × year 2010–2025, held out by year. Data: studies/data/nfip/florida-county-zone-year.csv (nfip-prep.py).
//
// PROTOCOL, written and committed before any fit was run (2026-12-23).
//   Seen before writing it: S215's results; statewide paid by raw rated zone before and after 2021 (A and V carry most);
//     exposure by zone group and year; that no paid claim sits in a county × zone × year without exposure.
//   Zone groups (NFIP's rated zone): V (coastal), A (rest of the special flood hazard area), X (all others).
//   Cells: 67 counties × zone group (no V inland). Volume: policy-years. Ratio: paid loss per policy-year.
//   Loss scale: S215's (header of nfip-county.js). PRIMARY "relative": fit-year ratios divided by that year's state
//     ratio; held-out predictions scaled to the year's state total, error in units of the state's ratio, each held-out
//     year counts once. SECONDARY "dollar": coverage-index dollars, not rescaled. No cap, nothing dropped.
//   Held out: leave one year out (primary), and fit on the 10 or 5 years before.
//   Fits, none with a hand-set parameter (credibility is Bühlmann–Straub, τ̂² ≤ 0 truncated to 0):
//     state      the state rate (= 100 in the tables)
//     county     S215's Bühlmann–Straub on counties, the county rate in every zone
//     zone       zone tariff: each zone group's pooled rate
//     z+county   tariff × county factor, BS on county loss / tariff-expected loss (weights: expected loss)
//     z+county it the same, tariff and county factors refitted in turn until they settle
//     z+cell     tariff × county × zone factor, one BS over all cells
//     z+cell/zone the same, BS separately in each zone group (own variances)
//     z+both     two-level (hierarchical) BS: county factor, and county × zone factor around it
//   Scores: policy-year-weighted squared error (primary) and Poisson deviance. PRIMARY unit: the county × zone cell
//     (what a tariff prices). Secondary unit: the county (S215's), predictions added up with the held-out year's
//     exposure mix. SE of differences with held-out years as replicates, against the state rate and the zone tariff.
//   Questions: (1) zone against state; (2) each z+… against zone.
//   Which years carry it: each held-out year's share of the state rate's error and of the zone tariff's gain, and the
//     scores without the two years with the largest absolute share of that gain (this rule, not a chosen year).
//   Also: whether county factors on top of the tariff persist (correlation between odd/even years, first/last eight).
// Run: node studies/runs/nfip-zone.js [WIN=0]
'use strict';
const fs = require('fs'), path = require('path');
const E = require('../../app/engine.js');
const sum = (a) => a.reduce((s, x) => s + x, 0);

// ---------------------------------------------------------------- data
const Y0 = 2010, T = 16, years = [...Array(T).keys()], ZONES = ['A', 'V', 'X'];
const read = (f) => fs.readFileSync(path.join(__dirname, '../data/nfip', f), 'utf8').trim().split('\n').slice(1).map((l) => l.split(','));
const cells = new Map(), counties = [];
for (const [fips, zone, y, py, cov, , paid] of read('florida-county-zone-year.csv')) {
  if (!counties.includes(fips)) counties.push(fips);
  const key = fips + zone;
  if (!cells.has(key)) cells.set(key, { c: counties.indexOf(fips), g: ZONES.indexOf(zone), w: Array(T).fill(0), cov: Array(T).fill(0), L: Array(T).fill(0) });
  const r = cells.get(key), t = +y - Y0; r.w[t] = +py; r.cov[t] = +cov * 1e6; r.L[t] = +paid;
}
const K = [...cells.values()], J = counties.length;
const PY = years.map((t) => sum(K.map((k) => k.w[t])));
const M = years.map((t) => sum(K.map((k) => k.L[t])) / PY[t]);
const cov = years.map((t) => sum(K.map((k) => k.cov[t])) / PY[t]), I = cov.map((x) => x / (sum(cov) / T));

// ---------------------------------------------------------------- fits
// Bühlmann–Straub on rows {w, x} (per period), rows or periods without volume left out (E.fitBS needs none empty).
function bs(rows) {
  const r = rows.map((q) => {
    let wt = 0, s = 0, n = 0; q.w.forEach((w, t) => { if (w > 0) { wt += w; s += w * q.x[t]; n++; } });
    const m = wt > 0 ? s / wt : 0; let ss = 0; q.w.forEach((w, t) => { if (w > 0) ss += w * (q.x[t] - m) ** 2; });
    return { wt, m, n, ss };
  });
  const u = r.filter((q) => q.wt > 0);
  const sigma2 = sum(u.map((q) => q.ss)) / sum(u.map((q) => q.n - 1));
  const { tau2, mu } = level(u.map((q) => q.m), u.map((q) => q.wt), sigma2);
  const z = r.map((q) => (tau2 > 0 && q.wt > 0 ? q.wt / (q.wt + sigma2 / tau2) : 0));
  return { rates: r.map((q, i) => z[i] * q.m + (1 - z[i]) * mu), z, mu, tau2, sigma2, wt: r.map((q) => q.wt), m: r.map((q) => q.m) };
}
// between-level variance (truncated) and collective mean, for means m with noise variance s2 / w
function level(m, w, s2) {
  const W = sum(w), mw = sum(m.map((x, i) => w[i] * x)) / W;
  const tau2 = Math.max(0, (sum(m.map((x, i) => w[i] * (x - mw) ** 2)) - (m.length - 1) * s2) / (W - sum(w.map((x) => x * x)) / W));
  const z = w.map((x) => (tau2 > 0 ? x / (x + s2 / tau2) : 0)), Z = sum(z);
  return { tau2, mu: Z > 0 ? sum(m.map((x, i) => z[i] * x)) / Z : mw };
}
// two levels: cells (rows with a county c) inside counties
function bsTwo(rows) {
  const one = bs(rows), s2 = one.sigma2;
  const by = [...Array(J).keys()].map((c) => rows.map((q, i) => i).filter((i) => rows[i].c === c && one.wt[i] > 0));
  let num = 0, den = 0;
  for (const ix of by) {
    const W = sum(ix.map((i) => one.wt[i])), m = sum(ix.map((i) => one.wt[i] * one.m[i])) / W;
    num += sum(ix.map((i) => one.wt[i] * (one.m[i] - m) ** 2)) - (ix.length - 1) * s2;
    den += W - sum(ix.map((i) => one.wt[i] ** 2)) / W;
  }
  const t2 = Math.max(0, num / den);
  const z = one.wt.map((w) => (t2 > 0 && w > 0 ? w / (w + s2 / t2) : 0));
  const v = by.map((ix) => (t2 > 0 ? sum(ix.map((i) => z[i])) : sum(ix.map((i) => one.wt[i]))));
  const B = by.map((ix, c) => sum(ix.map((i) => (t2 > 0 ? z[i] : one.wt[i]) * one.m[i])) / v[c]);
  const noise = t2 > 0 ? t2 : s2, top = level(B, v, noise);
  const u = B.map((x, c) => { const k = top.tau2 > 0 ? v[c] / (v[c] + noise / top.tau2) : 0; return k * x + (1 - k) * top.mu; });
  return { rates: rows.map((q, i) => z[i] * one.m[i] + (1 - z[i]) * u[q.c]), t1: top.tau2, t2 };
}

// fit-year ratios, arm applied: cell loss x[i][s] and volume w[i][s]; returns predicted rate per cell for each method
const names = ['state', 'county', 'zone', 'z+county', 'z+county it', 'z+cell', 'z+cell/zone', 'z+both'];
function fits(keep, arm) {
  const mi = sum(keep.map((t) => M[t])) / keep.length;
  const w = K.map((k) => keep.map((t) => k.w[t]));
  const L = K.map((k) => keep.map((t) => k.L[t] * (arm === 'rel' ? mi / M[t] : 1 / I[t])));
  const ix = K.map((_, i) => i), T2 = keep.map((_, s) => s);
  const rate = (sel) => sum(sel.map((i) => sum(L[i]))) / sum(sel.map((i) => sum(w[i])));
  const state = rate(ix), m = ZONES.map((_, g) => rate(ix.filter((i) => K[i].g === g)));
  const inC = [...Array(J).keys()].map((c) => ix.filter((i) => K[i].c === c));
  const ratio = (l, e) => (e > 0 ? l / e : 0);
  const county = bs(inC.map((is) => {
    const v = T2.map((s) => sum(is.map((i) => w[i][s])));
    return { w: v, x: T2.map((s) => ratio(sum(is.map((i) => L[i][s])), v[s])) };
  }));
  const factor = (mz) => bs(inC.map((is) => {
    const e = T2.map((s) => sum(is.map((i) => w[i][s] * mz[K[i].g])));
    return { w: e, x: T2.map((s) => ratio(sum(is.map((i) => L[i][s])), e[s])) };
  }));
  const u = factor(m);
  let mz = m.slice(), ui = u, rounds = 0;
  for (; rounds < 1000; rounds++) {
    const next = ZONES.map((_, g) => { const is = ix.filter((i) => K[i].g === g); return sum(is.map((i) => sum(L[i]))) / sum(is.map((i) => ui.rates[K[i].c] * sum(w[i]))); });
    const gap = Math.max(...next.map((x, g) => Math.abs(x / mz[g] - 1)));
    mz = next; ui = factor(mz);
    if (gap < 1e-10) break;
  }
  const rows = ix.map((i) => ({ c: K[i].c, w: w[i].map((v) => v * m[K[i].g]), x: w[i].map((v, s) => ratio(L[i][s], v * m[K[i].g])) }));
  const cell = bs(rows), two = bsTwo(rows);
  const byZone = ZONES.map((_, g) => { const is = ix.filter((i) => K[i].g === g); return { is, f: bs(is.map((i) => rows[i])) }; });
  const cz = Array(K.length); byZone.forEach(({ is, f }) => is.forEach((i, n) => { cz[i] = f.rates[n]; }));
  const R = [
    ix.map(() => state),
    ix.map((i) => county.rates[K[i].c]),
    ix.map((i) => m[K[i].g]),
    ix.map((i) => m[K[i].g] * u.rates[K[i].c]),
    ix.map((i) => mz[K[i].g] * ui.rates[K[i].c]),
    ix.map((i) => m[K[i].g] * cell.rates[i]),
    ix.map((i) => m[K[i].g] * cz[i]),
    ix.map((i) => m[K[i].g] * two.rates[i]),
  ];
  return { R, m: m.map((x) => x / state), mz: mz.map((x) => x / state), rounds, u, cell, two, byZone, county, inC };
}

// check against S215: this file's BS on counties is the app's
{
  const d = [...Array(J).keys()].map((c) => years.map((t) => [sum(K.filter((k) => k.c === c).map((k) => k.w[t])), sum(K.filter((k) => k.c === c).map((k) => k.L[t]))]));
  const a = E.fitBS({ X: d.map((r) => r.map(([w, l]) => l / w)), w: d.map((r) => r.map(([w]) => w)) });
  const b = bs(d.map((r) => ({ w: r.map(([w]) => w), x: r.map(([w, l]) => l / w) })));
  if (Math.max(...a.rates.map((x, i) => Math.abs(x / b.rates[i] - 1))) > 1e-9) throw new Error('bs() differs from E.fitBS');
}

// ---------------------------------------------------------------- held out
const LOSS = { se: (p, y) => (p - y) ** 2, pd: (p, y) => 2 * ((y > 0 ? y * Math.log(y / Math.max(p, 1e-9)) : 0) - (y - p)) };
const WIN = +(process.argv[2] || 0), held = years.slice(WIN);
const score = {};   // score[`arm unit loss`][fit][held index]
const info = [];
held.forEach((h, hi) => {
  const keep = WIN ? years.slice(h - WIN, h) : years.filter((t) => t !== h);
  const on = K.map((_, i) => i).filter((i) => K[i].w[h] > 0), W = PY[h];
  for (const arm of ['rel', 'dollar']) {
    const f = fits(keep, arm);
    if (arm === 'rel') info.push(f);
    f.R.forEach((r, n) => {
      const g = arm === 'rel' ? M[h] * W / sum(on.map((i) => K[i].w[h] * r[i])) : I[h], unit = arm === 'rel' ? M[h] : 1;
      const cellU = on.map((i) => [K[i].w[h], g * r[i] / unit, K[i].L[h] / K[i].w[h] / unit]);
      const countyU = [...Array(J).keys()].map((c) => {
        const is = on.filter((i) => K[i].c === c), w = sum(is.map((i) => K[i].w[h]));
        return [w, g * sum(is.map((i) => K[i].w[h] * r[i])) / w / unit, sum(is.map((i) => K[i].L[h])) / w / unit];
      });
      for (const [nm, us] of [['cell', cellU], ['county', countyU]]) for (const l of ['se', 'pd']) {
        const key = `${arm} ${nm} ${l}`;
        score[key] = score[key] || names.map(() => []);
        score[key][n][hi] = sum(us.map(([w, p, y]) => w * LOSS[l](p, y))) / W;
      }
    });
  }
});

// ---------------------------------------------------------------- report
const sd = (a) => { const m = sum(a) / a.length; return Math.sqrt(sum(a.map((x) => (x - m) ** 2)) / (a.length - 1)); };
const all = held.map((_, k) => k), iZ = names.indexOf('zone');
const row = (s, ix = all, base = 0) => names.map((_, i) => {
  const p = sum(ix.map((k) => s[0][k])), d = ix.map((k) => s[i][k] - s[base][k]);
  return `${(100 * sum(ix.map((k) => s[i][k])) / p).toFixed(1)} ±${(100 * Math.sqrt(d.length) * sd(d) / p).toFixed(1)}`.padStart(13);
}).join('');
const head = ''.padEnd(24) + names.map((n) => n.padStart(13)).join('');
console.log(`Florida NFIP, ${J} counties × zone group (${K.length} cells), ${Y0}–${Y0 + T - 1}. ${WIN ? `Fit on the ${WIN} years before (held out ${Y0 + WIN}–${Y0 + T - 1})` : 'Leave one year out'}.`);
console.log('state rate = 100;  held-out years as replicates');
for (const [base, nm] of [[0, 'state rate'], [iZ, 'zone tariff']]) {
  console.log(`\n± SE of the difference to the ${nm}\n${head}`);
  for (const arm of ['rel', 'dollar']) for (const u of ['cell', 'county']) for (const l of ['se', 'pd']) console.log(`${arm === 'rel' ? 'relative' : 'dollar'} ${u} ${l}`.padEnd(24) + row(score[`${arm} ${u} ${l}`], all, base));
}

const s = score['rel cell se'], gain = all.map((k) => s[0][k] - s[iZ][k]), G = sum(gain), P = sum(s[0]);
console.log(`\nby held-out year (relative, cells): share of the state rate's error and the zone tariff's gain over it in % of the state rate's total error (positive = tariff better; total ${(100 * G / P).toFixed(1)}), then squared error as % of the state rate`);
console.log('  year   $/py  error   gain'.padEnd(34) + names.map((n) => n.padStart(13)).join(''));
all.forEach((k) => { const h = held[k]; console.log(`  ${Y0 + h} ${M[h].toFixed(0).padStart(5)} ${(100 * s[0][k] / P).toFixed(1).padStart(6)}% ${(100 * gain[k] / P).toFixed(2).padStart(7)}`.padEnd(34) + names.map((_, i) => (100 * s[i][k] / s[0][k]).toFixed(1).padStart(13)).join('')); });
const top = all.slice().sort((a, b) => Math.abs(gain[b]) - Math.abs(gain[a])).slice(0, 2), rest = all.filter((k) => !top.includes(k));
console.log(`\nwithout ${top.map((k) => Y0 + held[k]).sort().join(', ')} (largest absolute shares of the gain); ± against the zone tariff\n${head}`);
for (const arm of ['rel', 'dollar']) for (const u of ['cell', 'county']) console.log(`${arm === 'rel' ? 'relative' : 'dollar'} ${u} se`.padEnd(24) + row(score[`${arm} ${u} se`], rest, iZ));
console.log('\nheld-out years better / worse than the zone tariff by more than 0.1 % (relative, cells):', names.map((n, i) => `${n} ${all.filter((k) => s[i][k] < 0.999 * s[iZ][k]).length}/${all.filter((k) => s[i][k] > 1.001 * s[iZ][k]).length}`).join(', '));

const rg = (a, d = 2) => { const x = a.slice().sort((p, q) => p - q); return `${x[x.length >> 1].toFixed(d)} (${x[0].toFixed(d)}–${x[x.length - 1].toFixed(d)})`; };
console.log('\nfitted, relative arm, median (range) over the fits:');
ZONES.forEach((z, g) => console.log(`  zone ${z} relativity to state: ${rg(info.map((f) => f.m[g]))}; with county factors ${rg(info.map((f) => f.mz[g]))}`));
console.log(`  iterations ${rg(info.map((f) => f.rounds), 0)}`);
console.log(`  county factor τ̂² ${rg(info.map((f) => f.u.tau2), 3)}; cells τ̂² ${rg(info.map((f) => f.cell.tau2), 3)}; two-level county τ̂² ${rg(info.map((f) => f.two.t1), 3)}, cell-in-county τ̂² ${rg(info.map((f) => f.two.t2), 3)}`);
ZONES.forEach((z, g) => console.log(`  by zone ${z}: τ̂² ${rg(info.map((f) => f.byZone[g].f.tau2), 3)}`));

if (!WIN) {
  console.log('\nshare of policy-years and of paid: ' + ZONES.map((z, g) => `${z} ${(100 * sum(K.filter((k) => k.g === g).map((k) => sum(k.w))) / sum(PY)).toFixed(0)}% / ${(100 * sum(K.filter((k) => k.g === g).map((k) => sum(k.L))) / sum(K.map((k) => sum(k.L)))).toFixed(0)}%`).join(', '));
  console.log('zone rate / state rate by year:');
  ZONES.forEach((z, g) => console.log(`  ${z} ` + years.map((t) => { const is = K.filter((k) => k.g === g); return (sum(is.map((k) => k.L[t])) / sum(is.map((k) => k.w[t])) / M[t]).toFixed(2); }).join(' ')));
  // county loss over tariff-expected loss, mean of yearly ratios to the year's state ratio, tariff from the same years
  const rel = (ts) => { const f = fits(ts, 'rel'); return [...Array(J).keys()].map((c) => sum(ts.map((t) => sum(f.inC[c].map((i) => K[i].L[t] / M[t])) / sum(f.inC[c].map((i) => K[i].w[t] * f.m[K[i].g])))) / ts.length); };
  const corr = (a, b) => { const ma = sum(a) / a.length, mb = sum(b) / b.length; return sum(a.map((x, i) => (x - ma) * (b[i] - mb))) / Math.sqrt(sum(a.map((x) => (x - ma) ** 2)) * sum(b.map((x) => (x - mb) ** 2))); };
  const rank = (a) => { const r = []; a.map((x, i) => [x, i]).sort((p, q) => p[0] - q[0]).forEach(([, i], k) => { r[i] = k; }); return r; };
  console.log('county loss over tariff-expected loss, correlation between two sets of years:');
  for (const [nm, p, q] of [['odd / even', years.filter((t) => t % 2), years.filter((t) => !(t % 2))], ['2010–17 / 2018–25', years.slice(0, 8), years.slice(8)]]) console.log(`  ${nm}: rank ${corr(rank(rel(p)), rank(rel(q))).toFixed(2)}, linear ${corr(rel(p), rel(q)).toFixed(2)}`);
}

// ---------------------------------------------------------------- added after the first run (not in the protocol)
// The relative score counts every year once, and zone relativities differ between dry and storm years. This score
// gives the split of a storm's total its dollar weight: tariffs fitted on coverage-index dollars, predictions scaled
// to the held-out year's total (as in the relative arm), squared dollar errors summed over years.
{
  const se = names.map(() => []), pd = names.map(() => []), rels = [], ratio = [];
  held.forEach((h, hi) => {
    const keep = WIN ? years.slice(h - WIN, h) : years.filter((t) => t !== h), f = fits(keep, 'dollar');
    const on = K.map((_, i) => i).filter((i) => K[i].w[h] > 0), W = PY[h];
    rels.push(f.m);
    f.R.forEach((r, n) => {
      const g = M[h] * W / sum(on.map((i) => K[i].w[h] * r[i]));
      se[n][hi] = sum(on.map((i) => K[i].w[h] * (g * r[i] - K[i].L[h] / K[i].w[h]) ** 2)) / W;
      pd[n][hi] = sum(on.map((i) => K[i].w[h] * LOSS.pd(g * r[i], K[i].L[h] / K[i].w[h]))) / W;
    });
  });
  const p = sum(se[0]);
  console.log(`\nPOST HOC. year's total known, dollar errors (cells); ± against the zone tariff\n${head}`);
  console.log('dollar-weighted se'.padEnd(24) + row(se, all, iZ));
  console.log('dollar-weighted pd'.padEnd(24) + row(pd, all, iZ));
  console.log('without 2022, 2024 se'.padEnd(24) + row(se, all.filter((k) => ![2022, 2024].includes(Y0 + held[k])), iZ));
  console.log('per year: share of the state rate\'s error, then % of the state rate');
  all.forEach((k) => console.log(`  ${Y0 + held[k]} ${(100 * se[0][k] / p).toFixed(1).padStart(5)}%`.padEnd(24) + names.map((_, i) => (100 * se[i][k] / se[0][k]).toFixed(1).padStart(13)).join('')));
  ZONES.forEach((z, g) => console.log(`  zone ${z} relativity to state, dollar fit: ${rg(rels.map((m) => m[g]))}`));
  // z+both assumes a county's zone cells have independent noise: then county totals would have the cells' variance
  const k2 = info.map((f) => f.u.sigma2 / f.cell.sigma2);
  console.log(`noise variance, county totals (z+county) / cells (z+cell), relative arm: ${rg(k2)}`);
  const pairs = [];
  years.forEach((t) => [...Array(J).keys()].forEach((c) => {
    const get = (g) => K.find((k) => k.c === c && k.g === g), a = get(0), x = get(2);
    const dev = (k) => k.L[t] / k.w[t] / M[t] - sum(years.map((s) => k.L[s] / M[s])) / sum(k.w);
    if (a.w[t] > 0 && x.w[t] > 0) pairs.push([dev(a), dev(x), Math.sqrt(a.w[t] * x.w[t])]);
  }));
  const s = (f) => sum(pairs.map(([a, b, w]) => w * f(a, b)));
  console.log(`correlation of the A and X cells' deviations within a county and year (weighted): ${(s((a, b) => a * b) / Math.sqrt(s((a) => a * a) * s((a, b) => b * b))).toFixed(2)}`);
}
