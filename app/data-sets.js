/*
 * Public data sets for the app (PLAN-ultimates U1): parse, validate, one adapter per world. No dependencies; run by the page
 * and by the tests under Node (app/data-sets.test.js).
 *
 * First set: CAS Loss Reserving Data (NAIC Schedule P), workers' compensation, all development lags 1–10, $000, net of
 * reinsurance (studies/data/cas-wkcomp-lags.csv, built by studies/runs/cas-schedulep-data.py). Columns GRCODE (company), AY (accident
 * year), LAG (development year 1..10), PREM, INCUR (cumulative incurred), PAID (cumulative paid).
 *
 * Adapter for the Development world: casTriangle(ds, opts) returns what the page's simulated draw returns for one slice, so the same
 * fit code (Development.estimate) serves both:  { S, w, tri, final, name }.
 *   tri[s][a]  cumulative amount of accident year s at development year a + 1, null where not yet seen on the latest diagonal
 *              (the cut: cell (s, a) is seen iff s + a ≤ S − 1, as in development.js; S = number of accident years);
 *   w[s]       premium of accident year s (the volume);
 *   final[s]   the lag-10 value, standing in for the ultimate (it is NOT final: workers' compensation keeps developing).
 * Real data have no truth to compare with; `final` is the 10-year value, and the page says so.
 *
 * Second set: Hachemeister (1975) trend data for the Trend lines world, see `hachemeister` below.
 *
 * Bad files fail loudly (throw an Error that names the line or the company), never a silent repair.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) module.exports = factory();
  else root.DataSets = factory();
})(typeof self !== 'undefined' ? self : this, function () {
  'use strict';

  const CAS_COLUMNS = ['GRCODE', 'AY', 'LAG', 'PREM', 'INCUR', 'PAID'];
  const MEASURES = { incur: 'Incurred', paid: 'Paid' };

  /** Parse a CSV with a header row and `#` comment lines; every field must be a finite number. Returns [{col: value}]. */
  function parseCSV(text, columns) {
    if (typeof text !== 'string') throw new Error('data file: not text');
    const lines = text.split(/\r?\n/).map((l, i) => ({ l: l.trim(), n: i + 1 })).filter((x) => x.l && !x.l.startsWith('#'));
    if (!lines.length) throw new Error('data file: empty');
    const head = lines[0].l.split(',').map((x) => x.trim());
    for (const c of columns) if (!head.includes(c)) throw new Error(`data file: missing column ${c} (header: ${head.join(',')})`);
    const idx = columns.map((c) => head.indexOf(c));
    return lines.slice(1).map(({ l, n }) => {
      const f = l.split(',');
      if (f.length !== head.length) throw new Error(`data file line ${n}: ${f.length} fields, expected ${head.length}`);
      const o = {};
      columns.forEach((c, k) => {
        const raw = f[idx[k]].trim(), v = raw === '' ? NaN : Number(raw);
        if (!Number.isFinite(v)) throw new Error(`data file line ${n}: ${c} = "${raw}" is not a number`);
        o[c] = v;
      });
      return o;
    });
  }

  /**
   * Validate the Schedule P file and index it: { ay0, S, companies: [{ code, prem[s], incur[s][a], paid[s][a] }] } with s = accident
   * year − ay0 and a = lag − 1. Every company must have every (AY, lag) cell exactly once, the same S × S grid, and a premium that does
   * not change with the lag.
   */
  function casParse(text) {
    const rows = parseCSV(text, CAS_COLUMNS);
    if (!rows.length) throw new Error('data file: no rows');
    const ays = [...new Set(rows.map((r) => r.AY))].sort((x, y) => x - y), S = ays.length, ay0 = ays[0];
    if (ays[S - 1] - ay0 !== S - 1) throw new Error(`data file: accident years ${ay0}…${ays[S - 1]} are not consecutive`);
    const lags = [...new Set(rows.map((r) => r.LAG))].sort((x, y) => x - y);
    if (lags.length !== S || lags[0] !== 1 || lags[S - 1] !== S) throw new Error(`data file: lags ${lags.join(',')} do not form 1…${S} (the triangle must be square)`);
    const by = new Map();
    for (const r of rows) {
      let c = by.get(r.GRCODE);
      if (!c) { c = { code: r.GRCODE, prem: new Array(S).fill(NaN), incur: Array.from({ length: S }, () => new Array(S).fill(NaN)), paid: Array.from({ length: S }, () => new Array(S).fill(NaN)) }; by.set(r.GRCODE, c); }
      const s = r.AY - ay0, a = r.LAG - 1;
      if (!Number.isNaN(c.incur[s][a])) throw new Error(`data file: company ${r.GRCODE}, AY ${r.AY}, lag ${r.LAG} appears twice`);
      c.incur[s][a] = r.INCUR; c.paid[s][a] = r.PAID;
      if (Number.isNaN(c.prem[s])) c.prem[s] = r.PREM;
      else if (c.prem[s] !== r.PREM) throw new Error(`data file: company ${r.GRCODE}, AY ${r.AY}: premium changes with the lag`);
    }
    for (const c of by.values()) for (let s = 0; s < S; s++) for (let a = 0; a < S; a++) {
      if (Number.isNaN(c.incur[s][a])) throw new Error(`data file: company ${c.code} is missing AY ${ay0 + s}, lag ${a + 1}`);
    }
    return { ay0, S, companies: [...by.values()] };
  }

  /** Companies that can be fitted: premium positive in every accident year. */
  const usable = (ds) => ds.companies.filter((c) => c.prem.every((p) => p > 0));

  /**
   * One triangle for the Development world. opts.company: a GRCODE, or 'all' (the sum of all companies); opts.measure: 'incur' | 'paid'.
   * Companies with a non-positive premium are left out of 'all' (the volume must be positive).
   */
  function casTriangle(ds, opts) {
    const o = Object.assign({ company: 'all', measure: 'incur' }, opts || {}), S = ds.S;
    if (!MEASURES[o.measure]) throw new Error(`unknown measure ${o.measure}`);
    let cs;
    if (o.company === 'all') cs = usable(ds);
    else { const c = ds.companies.find((x) => x.code === +o.company); if (!c) throw new Error(`no company ${o.company}`); if (!c.prem.every((p) => p > 0)) throw new Error(`company ${o.company}: premium not positive in every year`); cs = [c]; }
    if (!cs.length) throw new Error('no company with positive premium');
    const full = Array.from({ length: S }, (_, s) => Array.from({ length: S }, (_, a) => cs.reduce((t, c) => t + c[o.measure][s][a], 0)));
    const w = Array.from({ length: S }, (_, s) => cs.reduce((t, c) => t + c.prem[s], 0));
    const tri = full.map((row, s) => row.map((v, a) => (s + a <= S - 1 ? v : null)));
    return { S, w, tri, final: full.map((row) => row[S - 1]), name: o.company === 'all' ? `All ${cs.length} companies` : `Company ${o.company}` };
  }

  /**
   * Score an estimator on every usable company, each cut at the latest diagonal: relative error (estimate − final) / final of every
   * method per accident year still developing (s = 1…S−1; the oldest year is complete by definition). `estimate(tri, w)` is
   * Development.estimate (or anything returning { rows: [{ s, bf, gb, cl, … }] }). Returns { n, skipped, methods: {m: {rms, bias}}, byYear }.
   */
  function casScore(ds, estimate, opts, methods) {
    const ms = methods || ['bf', 'gb', 'cl'], acc = {}, byYear = [];
    for (const m of ms) acc[m] = { se: 0, e: 0, n: 0 };
    let n = 0, skipped = 0;
    for (const c of usable(ds)) {
      const t = casTriangle(ds, Object.assign({}, opts, { company: c.code }));
      let est; try { est = estimate(t.tri, t.w); } catch (e) { skipped++; continue; }
      const ok = est.rows.every((r) => ms.every((m) => Number.isFinite(r[m]))) && est.rows.every((r) => t.final[r.s] > 0);
      if (!ok) { skipped++; continue; }
      n++;
      for (const r of est.rows) {
        const k = r.s - 1; byYear[k] = byYear[k] || Object.fromEntries(ms.map((m) => [m, { se: 0, e: 0, n: 0 }]));
        for (const m of ms) { const e = (r[m] - t.final[r.s]) / t.final[r.s]; acc[m].se += e * e; acc[m].e += e; acc[m].n++; byYear[k][m].se += e * e; byYear[k][m].e += e; byYear[k][m].n++; }
      }
    }
    const fin = (a) => ({ rms: a.n ? Math.sqrt(a.se / a.n) : NaN, bias: a.n ? a.e / a.n : NaN });
    return { n, skipped, methods: Object.fromEntries(ms.map((m) => [m, fin(acc[m])])), byYear: byYear.map((y, k) => ({ s: k + 1, methods: Object.fromEntries(ms.map((m) => [m, fin(y[m])])) })) };
  }

  /**
   * Hachemeister (1975), bodily-injury average claim amounts, 5 US states × 12 quarters (1970 Q3 – 1973 Q2); the weights are the
   * numbers of claims. Hosted (owner decision 2026-12-07) and cited to the 1975 Berkeley credibility proceedings paper, not to the
   * R package actuar. Adapter for the Trend lines world: hachemeister() returns what Lines.draw returns as `data`, { w, X } with
   * w[j][t] the claims of state j in quarter t and X[j][t] its average claim amount, so Lines.fit and the Decide panel serve it as
   * they serve a simulated draw. There is no truth to compare with.
   */
  const HACHEMEISTER = {
    X: [
      [1738, 1642, 1794, 2051, 2079, 2234, 2032, 2035, 2115, 2262, 2267, 2517],
      [1364, 1408, 1597, 1444, 1342, 1675, 1470, 1448, 1464, 1831, 1612, 1471],
      [1759, 1685, 1479, 1763, 1674, 2103, 1502, 1622, 1828, 2155, 2233, 2059],
      [1223, 1146, 1010, 1257, 1426, 1532, 1953, 1123, 1343, 1243, 1762, 1306],
      [1456, 1499, 1609, 1741, 1482, 1572, 1606, 1735, 1607, 1573, 1613, 1690],
    ],
    w: [
      [7861, 9251, 8706, 8575, 7917, 8263, 9456, 8003, 7365, 7832, 7849, 9077],
      [1622, 1742, 1523, 1515, 1622, 1602, 1964, 1515, 1527, 1748, 1654, 1861],
      [1147, 1357, 1329, 1204, 998, 1077, 1277, 1218, 896, 1003, 1108, 1121],
      [407, 396, 348, 341, 315, 328, 352, 331, 287, 384, 321, 342],
      [2902, 3172, 3046, 3068, 2693, 2910, 3275, 2697, 2663, 3017, 3242, 3425],
    ],
  };
  const hachemeister = () => ({ w: HACHEMEISTER.w.map((r) => r.slice()), X: HACHEMEISTER.X.map((r) => r.slice()) });

  return { CAS_COLUMNS, MEASURES, parseCSV, casParse, casTriangle, casScore, usable, hachemeister };
});
