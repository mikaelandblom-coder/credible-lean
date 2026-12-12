// Real data with spatial structure: US crop insurance, corn, counties × 24 years (2001–2024), from USDA RMA's
// Summary of Business (prepared by studies/runs/rma-prep.js into studies/data/rma/corn-county.csv; sources there).
// Ratio X_jt = loss cost = 100 · indemnity / liability; volume w_jt = liability in $M. Cohorts = counties.
// Question (owner, 2026-12-01): is there correlated noise between cohorts that a common year effect does not
// explain (the thesis's within-period cross-cohort covariance; Hachemeister S85 and workers' comp S86 had none)?
// Part 1: the pair estimator of the noise correlation (thesis §2.8, Unequal.qHat_unbiasedMean; Poon & Lu 2015 Thm 4.5)
//   ρ̂_jk = Q_jk / (σ̂_j σ̂_k ((T − 2) + S_jk²/(w_j w_k))),  Q_jk = Σ_t √(w_jt w_kt)(X_jt − X̄_j)(X_kt − X̄_k),
// averaged over pairs by distance between county centroids, after removing a year effect (none / national /
// per state; multiplicative index as in S86, additive as a check). Baseline: the same with each county's years
// permuted independently (keeps the mechanical −1/J of removing a year effect, removes any real correlation).
// SE: years as replicates (sd over years of a bin's per-year cross-product sum).
// Run: node studies/runs/rma-corn.js [minLiab=1]   (counties with liability ≥ minLiab $M in every year)
'use strict';
const fs = require('fs'), path = require('path');
const E = require('../../app/engine.js');
const sum = (a) => a.reduce((s, x) => s + x, 0);
const MIN = require.main === module ? +(process.argv[2] || 1) : +(process.env.RMA_MIN || 1);   // RMA_MIN: liability floor when required (rma-corn-thin.js)
const dir = path.join(__dirname, '../data/rma');
const Y0 = 2001, T = 24;

// ---------------------------------------------------------------- data
const rec = new Map();
for (const l of fs.readFileSync(path.join(dir, 'corn-county.csv'), 'utf8').trim().split('\n').slice(1)) {
  const [fips, st, y, liab, , ind, lat, lon] = l.split(',');
  if (!rec.has(fips)) rec.set(fips, { fips, st, lat: +lat, lon: +lon, w: Array(T).fill(0), L: Array(T).fill(0) });
  const r = rec.get(fips); r.w[+y - Y0] = +liab / 1e6; r.L[+y - Y0] = +ind / 1e6;
}
const C = [...rec.values()].filter((r) => r.w.every((x) => x >= MIN));
const J = C.length;
for (const c of C) c.X = c.w.map((w, t) => 100 * c.L[t] / w);
const states = [...new Set(C.map((c) => c.st))].sort();
const sid = C.map((c) => states.indexOf(c.st));

// State adjacency from the TopoJSON (two states share a boundary arc).
const topo = JSON.parse(fs.readFileSync(path.join(dir, 'counties-10m.json'), 'utf8'));
const ST_FIPS = {};
for (const c of rec.values()) ST_FIPS[c.fips.slice(0, 2)] = c.st;
const arcOwners = new Map();
for (const g of topo.objects.states.geometries) {
  const polys = g.type === 'Polygon' ? [g.arcs] : g.type === 'MultiPolygon' ? g.arcs : [];
  for (const p of polys) for (const r of p) for (const a of r) { const k = a >= 0 ? a : ~a; if (!arcOwners.has(k)) arcOwners.set(k, new Set()); arcOwners.get(k).add(ST_FIPS[g.id]); }
}
const adj = new Set();
for (const s of arcOwners.values()) for (const a of s) for (const b of s) if (a !== b) adj.add(`${a}|${b}`);

const R = 6371, rad = Math.PI / 180;
const km = (a, b) => { const dl = (b.lat - a.lat) * rad, dn = (b.lon - a.lon) * rad, h = Math.sin(dl / 2) ** 2 + Math.cos(a.lat * rad) * Math.cos(b.lat * rad) * Math.sin(dn / 2) ** 2; return 2 * R * Math.asin(Math.sqrt(h)); };

// ---------------------------------------------------------------- year effects
// mode 'none' | 'nat' | 'state'; mult: divide by the year's index (liability-weighted LCR over its mean), else subtract.
function adjust(X, W, mode, mult) {
  const groups = mode === 'none' ? [] : mode === 'nat' ? [C.map((_, j) => j)] : states.map((_, s) => C.map((_, j) => j).filter((j) => sid[j] === s));
  const out = X.map((r) => r.slice());
  for (const g of groups) {
    const idx = Array.from({ length: T }, (_, t) => sum(g.map((j) => W[j][t] * X[j][t])) / sum(g.map((j) => W[j][t])));
    const mi = sum(idx) / T;
    for (const j of g) for (let t = 0; t < T; t++) out[j][t] = mult ? (idx[t] > 0 ? X[j][t] * mi / idx[t] : X[j][t]) : X[j][t] - idx[t] + mi;
  }
  return out;
}

// ---------------------------------------------------------------- pairs and bins
const DB = [0, 50, 100, 150, 200, 300, 500, 800, 1200, 1e9];
const binOf = (d) => { let b = 0; while (d >= DB[b + 1]) b++; return b; };
const pairs = [];   // [j, k, bin, rel] rel: 0 same state, 1 adjacent state, 2 other
for (let j = 0; j < J; j++) for (let k = j + 1; k < J; k++) {
  const d = km(C[j], C[k]), rel = sid[j] === sid[k] ? 0 : adj.has(`${C[j].st}|${C[k].st}`) ? 1 : 2;
  pairs.push([j, k, binOf(d), rel]);
}
const NB = DB.length - 1;

// Bin means of ρ̂ and per-year contributions (for the SE over years).
function corrBins(X, W) {
  const wj = W.map((r) => sum(r)), m = X.map((r, j) => sum(r.map((x, t) => W[j][t] * x)) / wj[j]);
  const sg = X.map((r, j) => Math.sqrt(sum(r.map((x, t) => W[j][t] * (x - m[j]) ** 2)) / (T - 1)));
  const U = X.map((r, j) => r.map((x, t) => Math.sqrt(W[j][t]) * (x - m[j]) / (sg[j] || 1)));
  const acc = () => ({ n: 0, s: 0, yt: Array(T).fill(0) });
  const byD = Array.from({ length: NB }, acc), byDR = Array.from({ length: NB }, () => [acc(), acc(), acc()]), byR = [acc(), acc(), acc()];
  for (const [j, k, b, rel] of pairs) {
    if (!sg[j] || !sg[k]) continue;
    let S = 0; for (let t = 0; t < T; t++) S += Math.sqrt(W[j][t] * W[k][t]);
    const den = (T - 2) + S * S / (wj[j] * wj[k]);
    let q = 0;
    for (const o of [byD[b], byDR[b][rel], byR[rel]]) o.n++;
    for (let t = 0; t < T; t++) { const v = U[j][t] * U[k][t] / den; q += v; byD[b].yt[t] += v; byDR[b][rel].yt[t] += v; byR[rel].yt[t] += v; }
    byD[b].s += q; byDR[b][rel].s += q; byR[rel].s += q;
  }
  const fin = (o) => { const r = o.n ? o.s / o.n : NaN, a = o.yt.map((v) => v / (o.n || 1)), mu = sum(a) / T; return { n: o.n, r, se: Math.sqrt(T * sum(a.map((v) => (v - mu) ** 2)) / (T - 1)), yt: a }; };
  return { byD: byD.map(fin), byDR: byDR.map((x) => x.map(fin)), byR: byR.map(fin) };
}

function perm(seed) {
  const u = E.rng(seed), Xp = [], Wp = [];
  for (const c of C) { const ix = Array.from({ length: T }, (_, t) => t); for (let i = T - 1; i > 0; i--) { const k = Math.floor(u() * (i + 1)); [ix[i], ix[k]] = [ix[k], ix[i]]; } Xp.push(ix.map((t) => c.X[t])); Wp.push(ix.map((t) => c.w[t])); }
  return { X: Xp, W: Wp };
}

// ---------------------------------------------------------------- part 1
const W0 = C.map((c) => c.w), X0 = C.map((c) => c.X);
const RES = {};
if (require.main === module) {
{
  const wt = W0.map((r) => sum(r)), q = (a, p) => { const s = [...a].sort((x, y) => x - y); return s[Math.min(s.length - 1, Math.floor(p * s.length))]; };
  console.log(`corn, ${Y0}–${Y0 + T - 1}: J = ${J} counties with liability ≥ $${MIN}M every year (of ${rec.size}), ${states.length} states, ${pairs.length} pairs`);
  console.log(`liability per county ($M, 24 years) 10/50/90%: ${[0.1, 0.5, 0.9].map((p) => q(wt, p).toFixed(0)).join(' / ')}; share of all corn liability ${(100 * sum(wt) / sum([...rec.values()].map((r) => sum(r.w)))).toFixed(0)}%`);
  const nat = Array.from({ length: T }, (_, t) => 100 * sum(C.map((c) => c.L[t])) / sum(C.map((c) => c.w[t])));
  console.log('national loss cost (% of liability) by year: ' + nat.map((x, t) => `${String(Y0 + t).slice(2)}:${x.toFixed(1)}`).join(' '));
  console.log('counties per state: ' + states.map((s, i) => `${s} ${sid.filter((x) => x === i).length}`).join(', '));
}
const f2 = (x) => (isNaN(x) ? '   –  ' : (x >= 0 ? ' ' : '') + x.toFixed(3));
for (const [mode, mult] of [['none', true], ['nat', true], ['state', true], ['nat', false], ['state', false]]) {
  const key = `${mode} ${mult ? 'mult' : 'add'}`, Xa = adjust(X0, W0, mode, mult), r = corrBins(Xa, W0);
  const nulls = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map((s) => { const p = perm(1000 + s); return corrBins(adjust(p.X, p.W, mode, mult), p.W); });
  const base = (sel) => sum(nulls.map(sel)) / nulls.length;
  RES[key] = { r, Xa };
  console.log(`\nyear effect: ${key}.  mean ρ̂ by distance (km): estimate [permutation baseline] ± SE over years`);
  for (let b = 0; b < NB; b++) {
    const o = r.byD[b], nb = base((n) => n.byD[b].r);
    const s = r.byDR[b].map((x, i) => `${['same', 'adj', 'far'][i]} ${f2(x.r)} (${x.n})`).join('  ');
    console.log(`  ${String(DB[b]).padStart(4)}–${b === NB - 1 ? '    ' : String(DB[b + 1]).padEnd(4)} n ${String(o.n).padStart(6)}  ${f2(o.r)} [${f2(nb)}] ± ${o.se.toFixed(3)}   | ${s}`);
  }
  console.log('  by state relation: ' + r.byR.map((o, i) => `${['same state', 'adjacent state', 'other'][i]} ${f2(o.r)} [${f2(base((n) => n.byR[i].r))}] ± ${o.se.toFixed(3)} (n ${o.n})`).join(';  '));
  const near = r.byD[0].yt.map((v, t) => [Y0 + t, v]).sort((a, b) => b[1] - a[1]);
  console.log('  0–50 km bin, per-year contribution (sums to the mean), largest: ' + near.slice(0, 5).map(([y, v]) => `${y} ${v.toFixed(3)}`).join(', ') + '; smallest: ' + near.slice(-3).map(([y, v]) => `${y} ${v.toFixed(3)}`).join(', '));
}
}
module.exports = { C, J, T, Y0, states, sid, adjust, corrBins, pairs, km, RES, W0, X0 };

// Levels (Poon & Lu's first kind, what RMA's spatial smoothing targets): the correlation of the counties' 24-year
// loss costs, as deviations from their state's mean, by distance (Moran-type: mean product over the variance).
// Raw, so the noise of a county mean (σ²/w*, itself correlated between neighbours) is in it.
if (require.main === module) {
  const Xa = adjust(X0, W0, 'state', true), wt = W0.map((r) => sum(r));
  const m = Xa.map((r, j) => sum(r.map((x, t) => W0[j][t] * x)) / wt[j]);
  const dev = m.map(() => 0);
  states.forEach((_, s) => { const g = C.map((_, j) => j).filter((j) => sid[j] === s), ms = sum(g.map((j) => wt[j] * m[j])) / sum(g.map((j) => wt[j])); for (const j of g) dev[j] = m[j] - ms; });
  const v = sum(dev.map((x) => x * x)) / J, acc = Array.from({ length: DB.length - 1 }, () => ({ n: 0, s: 0 }));
  for (const [j, k, b] of pairs) { if (sid[j] !== sid[k]) continue; acc[b].n++; acc[b].s += dev[j] * dev[k]; }
  console.log('\nlevels: county 24-year loss cost minus its state mean (state year index divided out); correlation by distance, same-state pairs:');
  console.log('  ' + acc.map((o, b) => (o.n ? `${DB[b]}–: ${(o.s / o.n / v).toFixed(2)} (${o.n})` : '')).filter(Boolean).join('  '));
  console.log(`  sd of the county levels within state: ${Math.sqrt(v).toFixed(2)} points of loss cost (national mean ${(100 * sum(C.map((c) => sum(c.L))) / sum(wt)).toFixed(2)})`);
}
