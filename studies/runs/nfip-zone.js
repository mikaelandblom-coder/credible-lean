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
// On the library since 2026-12-23 (same numbers); the script that wrote the saved output: git show 7c1f9d7:studies/runs/nfip-zone.js
'use strict';
const L = require('./lib.js');
const { sum, range, dot, LOSS } = L, BS = L.fit('BS/1'), P = console.log;

// ---------------------------------------------------------------- data
const Y0 = 2010, T = 16, years = range(T), ZONES = ['A', 'V', 'X'], cells = new Map();
for (const r of L.csv('nfip/florida-county-zone-year.csv')) {
  const key = r.fips + r.zone;
  if (!cells.has(key)) cells.set(key, { fips: r.fips, g: ZONES.indexOf(r.zone), w: Array(T).fill(0), cov: Array(T).fill(0), L: Array(T).fill(0) });
  const k = cells.get(key), t = r.year - Y0; k.w[t] = r.policy_years; k.cov[t] = r.coverage_musd * 1e6; k.L[t] = r.paid_usd;
}
const K = [...cells.values()], counties = [...new Set(K.map((k) => k.fips))], J = counties.length, ix = range(K.length);
K.forEach((k) => { k.c = counties.indexOf(k.fips); });
const inC = range(J).map((c) => ix.filter((i) => K[i].c === c)), inZ = ZONES.map((_, g) => ix.filter((i) => K[i].g === g));
const PY = years.map((t) => sum(K.map((k) => k.w[t]))), M = years.map((t) => sum(K.map((k) => k.L[t])) / PY[t]);
const cov = years.map((t) => sum(K.map((k) => k.cov[t])) / PY[t]), I = cov.map((x) => x / (sum(cov) / T));

// ---------------------------------------------------------------- fits
const ratios = (loss, w) => ({ w, X: w.map((r, i) => r.map((v, s) => (v > 0 ? loss[i][s] / v : 0))) });
// two levels: cells (rows) inside counties, on the one-level fit's σ̂²
function bsTwo(data, one) {
  const wt = data.w.map(sum), s2 = one.sigma2, m = one.means, by = inC.map((is) => is.filter((i) => wt[i] > 0));
  // between-level variance (truncated) of means m with noise variance s2 / w, and what each mean lacks of it: Σ w(m − m̄)² − (n − 1) s2
  const part = (is, ms, w) => { const mw = L.wmean(is.map((i) => ms[i]), is.map((i) => w[i])), W = sum(is.map((i) => w[i])); return { q: sum(is.map((i) => w[i] * (ms[i] - mw) ** 2)), n: is.length - 1, d: W - sum(is.map((i) => w[i] ** 2)) / W, mw }; };
  const ps = by.map((is) => part(is, m, wt)), t2 = Math.max(0, sum(ps.map((p) => p.q - p.n * s2)) / sum(ps.map((p) => p.d)));
  const z = wt.map((w) => (t2 > 0 && w > 0 ? w / (w + s2 / t2) : 0)), a = t2 > 0 ? z : wt;   // weight of a cell in its county's mean
  const v = by.map((is) => sum(is.map((i) => a[i]))), B = by.map((is) => L.wmean(is.map((i) => m[i]), is.map((i) => a[i])));
  const noise = t2 > 0 ? t2 : s2, top = part(range(J), B, v), t1 = Math.max(0, (top.q - top.n * noise) / top.d);
  const zc = v.map((x) => (t1 > 0 ? x / (x + noise / t1) : 0)), mu = sum(zc) > 0 ? L.wmean(B, zc) : top.mw;
  return { rates: ix.map((i) => (z[i] > 0 ? z[i] * m[i] : 0) + (1 - z[i]) * (zc[K[i].c] * B[K[i].c] + (1 - zc[K[i].c]) * mu)), t1, t2 };
}

// each method's predicted rate per cell, from the years `keep`; arm: how a year's losses are brought to a common scale
const names = ['state', 'county', 'zone', 'z+county', 'z+county it', 'z+cell', 'z+cell/zone', 'z+both'];
function fits(keep, arm) {
  const mi = sum(keep.map((t) => M[t])) / keep.length, w = K.map((k) => keep.map((t) => k.w[t]));
  const loss = K.map((k) => keep.map((t) => k.L[t] * (arm === 'rel' ? mi / M[t] : 1 / I[t])));
  const rate = (is) => sum(is.map((i) => sum(loss[i]))) / sum(is.map((i) => sum(w[i])));
  // BS on the counties' losses over an expected loss with cell rates e[i]
  const onCounties = (e) => BS(ratios(inC.map((is) => keep.map((_, s) => sum(is.map((i) => loss[i][s])))), inC.map((is) => keep.map((_, s) => sum(is.map((i) => w[i][s] * e(i)))))));
  const state = rate(ix), m = inZ.map(rate), county = onCounties(() => 1), u = onCounties((i) => m[K[i].g]);
  let mz = m, ui = u, rounds = 0;
  for (; rounds < 1000; rounds++) {
    const next = inZ.map((is) => sum(is.map((i) => sum(loss[i]))) / sum(is.map((i) => ui.rates[K[i].c] * sum(w[i]))));
    const gap = Math.max(...next.map((x, g) => Math.abs(x / mz[g] - 1)));
    mz = next; ui = onCounties((i) => mz[K[i].g]);
    if (gap < 1e-10) break;
  }
  const data = ratios(loss, w.map((r, i) => r.map((v) => v * m[K[i].g]))), cell = BS(data), two = bsTwo(data, cell);
  const byZone = inZ.map((is) => BS({ X: is.map((i) => data.X[i]), w: is.map((i) => data.w[i]) }));
  const zone = (i) => m[K[i].g], c = (i) => K[i].c;
  const R = [() => state, (i) => county.rates[c(i)], zone, (i) => zone(i) * u.rates[c(i)], (i) => mz[K[i].g] * ui.rates[c(i)], (i) => zone(i) * cell.rates[i],
    (i) => zone(i) * byZone[K[i].g].rates[inZ[K[i].g].indexOf(i)], (i) => zone(i) * two.rates[i]].map((f) => ix.map(f));
  return { R, m: m.map((x) => x / state), mz: mz.map((x) => x / state), rounds, u, cell, two, byZone };
}

// ---------------------------------------------------------------- held out
const WIN = +(process.argv[2] || 0), folds = L.holdOut(T, WIN), all = range(folds.length), info = [];
// score[`arm unit loss`][fit][held index], volume-weighted mean loss over the held-out year's units
const score = {}, put = (key, n, k, us, l) => { (score[key] = score[key] || names.map(() => []))[n][k] = sum(us.map(([w, p, y]) => w * LOSS[l](p, y))) / sum(us.map(([w]) => w)); };
folds.forEach(({ held: h, fit }, k) => {
  const on = ix.filter((i) => K[i].w[h] > 0), total = (r) => M[h] * PY[h] / sum(on.map((i) => K[i].w[h] * r[i]));   // scale to the year's state total
  for (const arm of ['rel', 'dollar']) {
    const f = fits(fit, arm), unit = arm === 'rel' ? M[h] : 1;
    info.push({ arm, ...f });
    f.R.forEach((r, n) => {
      const units = (g, div) => on.map((i) => [K[i].w[h], g * r[i] / div, K[i].L[h] / K[i].w[h] / div]), us = units(arm === 'rel' ? total(r) : I[h], unit);
      const byCounty = inC.map((is) => { const q = us.filter((_, a) => is.includes(on[a])), w = q.map((x) => x[0]); return [sum(w), L.wmean(q.map((x) => x[1]), w), L.wmean(q.map((x) => x[2]), w)]; });
      for (const l of ['se', 'pd']) {
        put(`${arm} cell ${l}`, n, k, us, l); put(`${arm} county ${l}`, n, k, byCounty, l);
        if (arm === 'dollar') put(`known ${l}`, n, k, units(total(r), 1), l);   // post hoc, last section
      }
    });
  }
});
const rel = info.filter((f) => f.arm === 'rel'), dol = info.filter((f) => f.arm === 'dollar');

// ---------------------------------------------------------------- report
const line = (cols) => cols.map((x) => x.padStart(13)).join(''), head = ''.padEnd(24) + line(names), iZ = names.indexOf('zone'), year = (k) => Y0 + folds[k].held;
const row = (label, s, base, on = all) => { const at = (a) => on.map((k) => a[k]); return label.padEnd(24) + line(names.map((_, i) => { const r = L.relative(at(s[i]), at(s[0]), at(s[base])); return `${r.v.toFixed(1)} ±${r.se.toFixed(1)}`; })); };
const arms = [['rel', 'relative'], ['dollar', 'dollar']];
function report() {
  P(`Florida NFIP, ${J} counties × zone group (${K.length} cells), ${Y0}–${Y0 + T - 1}. ${WIN ? `Fit on the ${WIN} years before (held out ${Y0 + WIN}–${Y0 + T - 1})` : 'Leave one year out'}.`);
  P('state rate = 100;  held-out years as replicates');
  for (const [base, nm] of [[0, 'state rate'], [iZ, 'zone tariff']]) {
    P(`\n± SE of the difference to the ${nm}\n${head}`);
    for (const [arm, a] of arms) for (const u of ['cell', 'county']) for (const l of ['se', 'pd']) P(row(`${a} ${u} ${l}`, score[`${arm} ${u} ${l}`], base));
  }

  const s = score['rel cell se'], gain = all.map((k) => s[0][k] - s[iZ][k]), tot = sum(s[0]);
  P(`\nby held-out year (relative, cells): share of the state rate's error and the zone tariff's gain over it in % of the state rate's total error (positive = tariff better; total ${(100 * sum(gain) / tot).toFixed(1)}), then squared error as % of the state rate`);
  P('  year   $/py  error   gain'.padEnd(34) + line(names));
  const share = (t, k) => line(t.map((x) => (100 * x[k] / t[0][k]).toFixed(1)));
  all.forEach((k) => P(`  ${year(k)} ${M[folds[k].held].toFixed(0).padStart(5)} ${(100 * s[0][k] / tot).toFixed(1).padStart(6)}% ${(100 * gain[k] / tot).toFixed(2).padStart(7)}`.padEnd(34) + share(s, k)));
  const top = all.slice().sort((a, b) => Math.abs(gain[b]) - Math.abs(gain[a])).slice(0, 2), rest = all.filter((k) => !top.includes(k));
  P(`\nwithout ${top.map(year).sort().join(', ')} (largest absolute shares of the gain); ± against the zone tariff\n${head}`);
  for (const [arm, a] of arms) for (const u of ['cell', 'county']) P(row(`${a} ${u} se`, score[`${arm} ${u} se`], iZ, rest));
  const count = (i, f) => all.filter((k) => f(s[i][k] / s[iZ][k])).length;
  P('\nheld-out years better / worse than the zone tariff by more than 0.1 % (relative, cells):', names.map((n, i) => `${n} ${count(i, (x) => x < 0.999)}/${count(i, (x) => x > 1.001)}`).join(', '));

  const rg = (a, d = 2) => `${L.quantile(a, 0.5).toFixed(d)} (${Math.min(...a).toFixed(d)}–${Math.max(...a).toFixed(d)})`, over = (f, d) => rg(rel.map(f), d);
  P('\nfitted, relative arm, median (range) over the fits:');
  ZONES.forEach((z, g) => P(`  zone ${z} relativity to state: ${over((f) => f.m[g])}; with county factors ${over((f) => f.mz[g])}`));
  P(`  iterations ${over((f) => f.rounds, 0)}`);
  P(`  county factor τ̂² ${over((f) => f.u.tau2, 3)}; cells τ̂² ${over((f) => f.cell.tau2, 3)}; two-level county τ̂² ${over((f) => f.two.t1, 3)}, cell-in-county τ̂² ${over((f) => f.two.t2, 3)}`);
  ZONES.forEach((z, g) => P(`  by zone ${z}: τ̂² ${over((f) => f.byZone[g].tau2, 3)}`));

  if (!WIN) {
    const tot2 = (is, what) => sum(is.map((i) => sum(K[i][what])));
    P('\nshare of policy-years and of paid: ' + ZONES.map((z, g) => `${z} ${(100 * tot2(inZ[g], 'w') / sum(PY)).toFixed(0)}% / ${(100 * tot2(inZ[g], 'L') / tot2(ix, 'L')).toFixed(0)}%`).join(', '));
    P('zone rate / state rate by year:');
    ZONES.forEach((z, g) => P(`  ${z} ` + years.map((t) => (sum(inZ[g].map((i) => K[i].L[t])) / sum(inZ[g].map((i) => K[i].w[t])) / M[t]).toFixed(2)).join(' ')));
    // county loss over tariff-expected loss, mean of yearly ratios to the year's state ratio, tariff from the same years
    const factor = (ts) => { const f = fits(ts, 'rel'); return inC.map((is) => sum(ts.map((t) => sum(is.map((i) => K[i].L[t] / M[t])) / sum(is.map((i) => K[i].w[t] * f.m[K[i].g])))) / ts.length); };
    const corr = (a, b) => { const d = (x) => { const m = sum(x) / x.length; return x.map((v) => v - m); }, p = d(a), q = d(b); return dot(p, q) / Math.sqrt(dot(p, p) * dot(q, q)); };
    const rank = (a) => { const r = []; a.map((x, i) => [x, i]).sort((p, q) => p[0] - q[0]).forEach(([, i], k) => { r[i] = k; }); return r; };
    P('county loss over tariff-expected loss, correlation between two sets of years:');
    for (const [nm, p, q] of [['odd / even', years.filter((t) => t % 2), years.filter((t) => !(t % 2))], ['2010–17 / 2018–25', years.slice(0, 8), years.slice(8)]]) P(`  ${nm}: rank ${corr(rank(factor(p)), rank(factor(q))).toFixed(2)}, linear ${corr(factor(p), factor(q)).toFixed(2)}`);
  }

  // ---- added after the first run (not in the protocol)
  // The relative score counts every year once, and zone relativities differ between dry and storm years. This score
  // gives the split of a storm's total its dollar weight: tariffs fitted on coverage-index dollars, predictions scaled
  // to the held-out year's total (as in the relative arm), squared dollar errors summed over years.
  const se = score['known se'];
  P(`\nPOST HOC. year's total known, dollar errors (cells); ± against the zone tariff\n${head}`);
  P(row('dollar-weighted se', se, iZ));
  P(row('dollar-weighted pd', score['known pd'], iZ));
  P(row('without 2022, 2024 se', se, iZ, all.filter((k) => ![2022, 2024].includes(year(k)))));
  P('per year: share of the state rate\'s error, then % of the state rate');
  all.forEach((k) => P(`  ${year(k)} ${(100 * se[0][k] / sum(se[0])).toFixed(1).padStart(5)}%`.padEnd(24) + share(se, k)));
  ZONES.forEach((z, g) => P(`  zone ${z} relativity to state, dollar fit: ${rg(dol.map((f) => f.m[g]))}`));
  // z+both assumes a county's zone cells have independent noise: then county totals would have the cells' variance
  P(`noise variance, county totals (z+county) / cells (z+cell), relative arm: ${over((f) => f.u.sigma2 / f.cell.sigma2)}`);
  const dev = (k, t) => k.L[t] / k.w[t] / M[t] - sum(years.map((s) => k.L[s] / M[s])) / sum(k.w);
  const pairs = years.flatMap((t) => inC.map((is) => [0, 2].map((g) => K[is.find((i) => K[i].g === g)])).filter(([a, x]) => a.w[t] > 0 && x.w[t] > 0).map(([a, x]) => [dev(a, t), dev(x, t), Math.sqrt(a.w[t] * x.w[t])]));
  const s2 = (f) => sum(pairs.map(([a, b, w]) => w * f(a, b)));
  P(`correlation of the A and X cells' deviations within a county and year (weighted): ${(s2((a, b) => a * b) / Math.sqrt(s2((a) => a * a) * s2((a, b) => b * b))).toFixed(2)}`);
}
L.study({ S: 'S216', seed: 'none' }, report);
