// S142. Does a triangle-only diagnostic say where the delta SE fails? (PLAN-ultimates U7, first slice; exploration.)
//
// S136 found the delta SE (cl, bf, gb) about 1.8x too small on CAS paid, with the realized correlation of neighbouring years' errors twice the model's:
// a common factor across accident years. Two diagnostics from the cut triangle alone, no hand-set number:
//   Q  (calendar / diagonal effect)  standardized link-ratio residuals z_{s,a} = sqrt(C_{s,a}) (r_{s,a} - f_a) / sigma_a (sigma_a^2 = Mack's column
//      estimate, columns with >= 3 ratios); diagonal d = s + a + 1; Q = (sum_d m_d mean_d(z)^2) / D over the D diagonals with m_d >= 2 cells.
//      Under no diagonal effect E Q is about 1 (a little below: f_a is estimated).
//   Tr (pattern drift by accident year)  pooled correlation of z with the accident-year index s inside each column, times sqrt(n cells): about N(0,1)
//      under stability (also a little conservative).
// Check (a) false alarms on the simulated Development world cut as a 10 x 10 triangle (no diagonal effect by construction), (b) on the 65 CAS
// companies, incurred and paid: companies grouped by tercile of Q (or |Tr|), coverage of |error| <= 1 SE of the Benktander ultimate against the
// lag-10 value and rms z = rms(error / SE) over accident years 2-10. If the diagnostic is useful, rms z rises with Q.
// Run: node studies/runs/diagnostics-diagonal.js [draws]   (default 400)
'use strict';
const fs = require('fs'), path = require('path');
const DV = require('../../app/development.js');
const DS = require('../../app/data-sets.js');
const E = require('../../app/engine.js');
const SE = require('./ultimate-se.js');

/** Standardized link-ratio residuals of a cut triangle: [{ s, a, d, z }]. */
function linkResiduals(tri) {
  const S = tri.length, out = [];
  for (let a = 0; a < S - 1; a++) {
    const cells = [];
    for (let s = 0; s + a + 1 < S; s++) if (tri[s][a] > 0 && Number.isFinite(tri[s][a + 1])) cells.push({ s, C: tri[s][a], r: tri[s][a + 1] / tri[s][a] });
    if (cells.length < 3) continue;
    const den = cells.reduce((t, c) => t + c.C, 0), f = cells.reduce((t, c) => t + c.C * c.r, 0) / den;
    const sig2 = cells.reduce((t, c) => t + c.C * (c.r - f) ** 2, 0) / (cells.length - 1);
    if (!(sig2 > 0)) continue;
    for (const c of cells) out.push({ s: c.s, a, d: c.s + a + 1, z: Math.sqrt(c.C) * (c.r - f) / Math.sqrt(sig2) });
  }
  return out;
}
/** Diagonal effect Q and drift statistic Tr from a cut triangle (NaN when too few cells). */
function diagnostics(tri) {
  const res = linkResiduals(tri), byD = new Map();
  for (const r of res) { if (!byD.has(r.d)) byD.set(r.d, []); byD.get(r.d).push(r.z); }
  let q = 0, D = 0;
  for (const zs of byD.values()) if (zs.length >= 2) { const m = zs.reduce((a, b) => a + b, 0) / zs.length; q += zs.length * m * m; D++; }
  let num = 0, n = 0;
  const cols = new Map();
  for (const r of res) { if (!cols.has(r.a)) cols.set(r.a, []); cols.get(r.a).push(r); }
  for (const rs of cols.values()) {
    const ms = rs.reduce((t, r) => t + r.s, 0) / rs.length, vs = Math.sqrt(rs.reduce((t, r) => t + (r.s - ms) ** 2, 0) / rs.length);
    if (!(vs > 0)) continue;
    for (const r of rs) { num += r.z * (r.s - ms) / vs; n++; }
  }
  return { Q: D ? q / D : NaN, Tr: n ? num / Math.sqrt(n) : NaN, D, n };
}

const rank = (x) => { const o = x.map((v, i) => [v, i]).sort((a, b) => a[0] - b[0]), r = new Array(x.length); o.forEach(([, i], k) => { r[i] = k; }); return r; };
function pearson(x, y) {
  const n = x.length, mx = x.reduce((a, b) => a + b, 0) / n, my = y.reduce((a, b) => a + b, 0) / n; let sxy = 0, sxx = 0, syy = 0;
  for (let i = 0; i < n; i++) { sxy += (x[i] - mx) * (y[i] - my); sxx += (x[i] - mx) ** 2; syy += (y[i] - my) ** 2; }
  return sxy / Math.sqrt(sxx * syy);
}
const spearman = (x, y) => pearson(rank(x), rank(y));
const quant = (a, p) => { const v = a.slice().sort((x, y) => x - y); return v[Math.min(v.length - 1, Math.floor(p * v.length))]; };
const f2 = (x) => (Number.isFinite(x) ? x.toFixed(2) : '  - ');

// ------------------------------------------------------------------------------------------------ (a) false alarms in the simulated world
function simCase(draws, seed) {
  const world = DV.makeWorld({ S: 10 }), S = world.S, rng = E.rng(seed), Qs = [], Ts = [];
  for (let d = 0; d < draws; d++) {
    const all = SE.drawAll(world, rng), full = SE.sliceOf(all, S, 'total', 0), tri = full.map((row, s) => row.map((v, a) => (s + a <= S - 1 ? v : null)));
    const g = diagnostics(tri); if (Number.isFinite(g.Q)) { Qs.push(g.Q); Ts.push(g.Tr); }
  }
  console.log(`\n--- (a) simulated Development world, total, 10 x 10 triangle, ${Qs.length} draws (no diagonal effect, no drift by construction)`);
  console.log(`Q quantiles 10/50/90/95%: ${[.1, .5, .9, .95].map((p) => f2(quant(Qs, p))).join(' / ')}   |Tr| quantiles 50/90/95%: ${[.5, .9, .95].map((p) => f2(quant(Ts.map(Math.abs), p))).join(' / ')}`);
  return { Qs, Ts };
}
// ------------------------------------------------------------------------------------------------ (b) CAS
function casCase(measure, sim) {
  const ds = DS.casParse(fs.readFileSync(path.join(__dirname, '../data/cas-wkcomp-lags.csv'), 'utf8')), S = ds.S, rows = [];
  for (const c of DS.usable(ds)) {
    const t = DS.casTriangle(ds, { company: c.code, measure });
    if (!t.tri.every((row) => row[0] > 0)) continue;
    let R; try { R = SE.ultimateSE(t.tri, t.w); } catch (e) { continue; }
    const est = R.est.rows; if (!est.every((r) => Number.isFinite(r.gb) && Number.isFinite(R.cov.gb[est.indexOf(r)][est.indexOf(r)]))) continue;
    const z = est.map((r, i) => (r.gb - t.final[r.s]) / Math.sqrt(R.cov.gb[i][i]));
    const g = diagnostics(t.tri);
    if (Number.isFinite(g.Q)) rows.push({ code: c.code, Q: g.Q, Tr: g.Tr, z });
  }
  const sum = (rs) => { const zz = rs.flatMap((r) => r.z); return { n: rs.length, cov: zz.filter((x) => Math.abs(x) <= 1).length / zz.length, rms: Math.sqrt(zz.reduce((t, x) => t + x * x, 0) / zz.length) }; };
  console.log(`\n--- (b) CAS workers' comp, ${DS.MEASURES[measure].toLowerCase()}, Benktander ultimate vs lag-10 value: ${rows.length} companies`);
  console.log(`Q: median ${f2(quant(rows.map((r) => r.Q), .5))} (sim median ${f2(quant(sim.Qs, .5))}, sim 95% ${f2(quant(sim.Qs, .95))}); share above the sim 95%: ${(100 * rows.filter((r) => r.Q > quant(sim.Qs, .95)).length / rows.length).toFixed(0)}%`);
  console.log(`|Tr|: median ${f2(quant(rows.map((r) => Math.abs(r.Tr)), .5))} (sim median ${f2(quant(sim.Ts.map(Math.abs), .5))}, sim 95% ${f2(quant(sim.Ts.map(Math.abs), .95))}); share above the sim 95%: ${(100 * rows.filter((r) => Math.abs(r.Tr) > quant(sim.Ts.map(Math.abs), .95)).length / rows.length).toFixed(0)}%`);
  for (const [name, key] of [['Q', (r) => r.Q], ['|Tr|', (r) => Math.abs(r.Tr)]]) {
    const o = rows.slice().sort((a, b) => key(a) - key(b)), k = Math.floor(o.length / 3), parts = [o.slice(0, k), o.slice(k, 2 * k), o.slice(2 * k)];
    const rmsAll = rows.map((r) => Math.sqrt(r.z.reduce((t, x) => t + x * x, 0) / r.z.length));
    console.log(`by tercile of ${name.padEnd(4)}: ` + parts.map((p, i) => { const s = sum(p); return `${['low ', 'mid ', 'high'][i]} n=${s.n} cov1 ${(100 * s.cov).toFixed(0)}% rms z ${f2(s.rms)}`; }).join(' | ') + `   Spearman(${name}, company rms z) = ${f2(spearman(rows.map(key), rmsAll))}`);
  }
}

const draws = +(process.argv[2] || 400);
console.log('S142: calendar (diagonal) and drift diagnostics from the cut triangle, against where the delta SE fails.');
const sim = simCase(draws, 21);
casCase('incur', sim);
casCase('paid', sim);
