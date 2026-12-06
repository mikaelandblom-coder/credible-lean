/*
 * Development view: cumulative incurred at every development month up to "today", by cover and layer.
 * Data only for now (first slice, 2026-12-06; no fit yet, the development formulas are still being worked out:
 * notes/card-data.md "Estimating the development pattern in the same fit", Findings 74–76).
 *
 * One file, run by the page and by the tests under Node (app/development.test.js). No dependencies.
 * Kept apart as in engine.js (PLAN.md §1, principle 1):
 *   world — makeWorld(params), draw(world, rng): the truth and one data set;
 *   view  — aggregate(data, gran, perVolume): the triangle of one slice (total, a cover, a cover × layer).
 *
 * Accident month s = 0..S−1, today = month S−1. Accident month s has been seen at development months
 * a = 0..S−1−s, so the newest month has one data point, the one before it two (now and a month ago), and so on:
 * the cell (s, a) was reported in calendar month t = s + a. Each (cover c, layer ℓ) has its own pattern: the share
 * of the ultimate incurred after a+1 months is F(a) = 1 − exp(−(a+1)/θ), with θ larger for liability and for
 * the excess layer. The cumulative incurred is the sum of noisy increments (it may fall: a reserve release).
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) module.exports = factory();
  else root.Development = factory();
})(typeof self !== 'undefined' ? self : this, function () {
  'use strict';

  const COVERS = ['Property', 'Liability', 'Motor'];
  const LAYERS = ['Primary', 'Middle', 'Excess'];
  /** Ultimate loss rate per unit of volume, per cover (rows) and layer (columns), and the pattern's time scale θ (months). */
  const RATE = [[0.50, 0.20, 0.10], [0.30, 0.25, 0.25], [0.60, 0.15, 0.05]];
  const THETA = [[1.5, 2.5, 4], [6, 10, 18], [2.5, 4, 8]];

  const DEFAULTS = { S: 18, volume: 100, levelSd: 0.15, noise: 0.3, seed: 1 };

  function makeWorld(over) {
    const params = Object.assign({}, DEFAULTS, over || {});
    // Volume of accident month s: slow growth, mild seasonality.
    const w = Array.from({ length: params.S }, (_, s) => params.volume * (1 + 0.01 * s) * (1 + 0.1 * Math.sin((2 * Math.PI * s) / 12)));
    return { params, S: params.S, w };
  }

  /** Expected cumulative incurred of accident month s after a+1 months, cover c, layer l (before the level shock). */
  const expected = (world, s, a, c, l) => world.w[s] * RATE[c][l] * (1 - Math.exp(-(a + 1) / THETA[c][l]));

  /**
   * One data set: for every accident month, cover and layer, the cumulative incurred at each development month seen so far.
   * The level shock (lognormal, one per accident month and cover, shared by its layers) moves the whole pattern;
   * the noise of an increment has variance noise² · rate · volume · (increment of F).
   */
  function draw(world, rng) {
    const { S, params } = world, cells = [];
    for (let s = 0; s < S; s++) {
      for (let c = 0; c < COVERS.length; c++) {
        const lvl = Math.exp(params.levelSd * rng.normal() - params.levelSd * params.levelSd / 2);
        for (let l = 0; l < LAYERS.length; l++) {
          let x = 0, prev = 0;
          for (let a = 0; a <= S - 1 - s; a++) {
            const F = 1 - Math.exp(-(a + 1) / THETA[c][l]), dF = F - prev;
            x += world.w[s] * RATE[c][l] * lvl * dF + params.noise * Math.sqrt(RATE[c][l] * world.w[s] * dF) * rng.normal();
            prev = F;
            cells.push({ s, a, t: s + a, c, l, w: world.w[s], x, mu: expected(world, s, a, c, l) });
          }
        }
      }
    }
    return { S, w: world.w, cells };
  }

  /** Cells per accident month: S − s (one for today's month, two for the month before, …). */
  const seen = (S, s) => S - s;

  /**
   * The triangles of one granularity. gran: 'total' (one slice), 'cover' (one per cover), 'coverLayer' (one per cover × layer).
   * Each slice: { name, tri } with tri[s][a] = cumulative incurred (or per unit of volume), null where not yet seen.
   */
  function aggregate(data, gran, perVolume) {
    const key = (c, l) => (gran === 'total' ? 0 : gran === 'cover' ? c : c * LAYERS.length + l);
    const names = gran === 'total' ? ['All covers and layers']
      : gran === 'cover' ? COVERS.slice()
        : COVERS.flatMap((c) => LAYERS.map((l) => `${c} · ${l}`));
    const slices = names.map((name) => ({ name, tri: Array.from({ length: data.S }, (_, s) => new Array(seen(data.S, s)).fill(0)) }));
    for (const cell of data.cells) slices[key(cell.c, cell.l)].tri[cell.s][cell.a] += cell.x;
    if (perVolume) for (const sl of slices) sl.tri.forEach((row, s) => { for (let a = 0; a < row.length; a++) row[a] /= data.w[s]; });
    // Pad to a square with null so a table can index every (s, a).
    for (const sl of slices) sl.tri = sl.tri.map((row) => row.concat(new Array(data.S - row.length).fill(null)));
    return slices;
  }

  /** Long CSV of what the fit would see: accident month, development month, calendar month, cover, layer, volume, cumulative incurred. */
  function toCSV(data) {
    const rows = ['accident_month,dev_month,calendar_month,cover,layer,volume,cumulative_incurred'];
    for (const q of data.cells) rows.push([q.s + 1, q.a + 1, q.t + 1, COVERS[q.c], LAYERS[q.l], q.w.toFixed(3), q.x.toFixed(4)].join(','));
    return rows.join('\n') + '\n';
  }

  return { COVERS, LAYERS, DEFAULTS, makeWorld, expected, draw, aggregate, toCSV };
});
