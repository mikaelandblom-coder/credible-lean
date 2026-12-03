/*
 * Comparing two fits on held-out years: the Decide tool shared by the yearly worlds (Regions, Table, Layers,
 * Trend lines). The practitioner's question: "on my own data, which of two fits should I use?".
 *
 * Rolling origin, one year ahead. For each origin t₀ = burn, …, T − 1 both fits are refitted on the years
 * before t₀ only and predict year t₀; each is scored by the volume-weighted squared error against what year
 * t₀ actually shows, loss = Σⱼ wⱼₜ₀ (p̂ⱼ − xⱼₜ₀)² / Σⱼ wⱼₜ₀. The two fits are compared by the paired
 * differences of their losses (the year's noise and shock hit both alike).
 *
 * Why the score is fair, for every distribution: on a held-out year the fit's error is independent of the
 * year's noise, so the mean score is the true MSE plus the noise's price, and the price cancels in the
 * difference of two fits (CrossFit.integral_heldOutScore_sub). Limits: each origin scores a fit trained on
 * fewer years than the final one, and with a handful of origins the test has little power.
 *
 * One-year-ahead targets do not overlap, so the differences are taken as uncorrelated and the test is
 * Monthly.dmTest with horizon 1 (Diebold–Mariano with the Harvey–Leybourne–Newbold correction: a paired
 * t-test against t(n − 1)).
 *
 * A world plugs in through an adapter: years(data), truncate(data, t₀) (the years before t₀), observed(data,
 * t₀) → { x, w } (year t₀'s ratios and volumes; w = 0 where a cell has no data), fits (id → name),
 * predict(id, data, opts) → the fit's rates for the next year, and for the power study draw(world, r) →
 * { data, level(t₀) } (the true level per cell in year t₀). Optional levelShare(data, t₀) → { share, cap, kappa }:
 * the plug-in level share of year t₀'s score and the cap on any fit's held-out gain (Finding 65).
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) {
    module.exports = factory(require('./engine.js'), require('./monthly.js'), require('./crossed.js'), require('./lines.js'), require('./layers.js'));
  } else root.Holdout = factory(root.Engine, root.Monthly, root.Crossed, root.Lines, root.Layers);
}(typeof self !== 'undefined' ? self : this, function (E, MO, CR, TL, LY) {
  'use strict';
  const sum = (a) => a.reduce((s, x) => s + x, 0);
  const cols = (M, t0) => M.map((r) => r.slice(0, t0));

  /** Volume-weighted squared error of predictions p against observations x (cells with w = 0 left out). */
  function loss(p, x, w) {
    let s = 0, W = 0;
    for (let j = 0; j < p.length; j++) if (w[j] > 0) { s += w[j] * (p[j] - x[j]) ** 2; W += w[j]; }
    return W > 0 ? s / W : NaN;
  }

  // ---------- adapters, one per yearly world

  const regions = {
    name: 'regions', minTrain: 2,
    years: (d) => d.X[0].length,
    truncate: (d, t0) => Object.assign({}, d, { X: cols(d.X, t0), w: cols(d.w, t0) }),
    observed: (d, t0) => ({ x: d.X.map((r) => r[t0]), w: d.w.map((r) => r[t0]) }),
    fits: () => Object.fromEntries(Object.entries(E.MODELS).filter(([, m]) => m.ready).map(([id, m]) => [id, m.short || m.name])),
    predict: (id, d, o) => E.fitWith(id, d, { balance: (o && o.balance) || false }).rates,
    draw: (world, r) => { const s = E.draw(world, r); return { data: s.data, level: () => s.levels }; },
    // Finding 65: the level share M/(M + N) of the held-out score and the cap on any fit's gain (Engine.levelShare).
    levelShare: (d, t0) => E.levelShare(regions.truncate(d, t0), regions.observed(d, t0).w),
  };

  const crossed = {
    name: 'crossed', minTrain: 2,
    years: (d) => Math.max(...d.cells.map((c) => c.X.length)),
    truncate: (d, t0) => Object.assign({}, d, { cells: d.cells.map((c) => Object.assign({}, c, { w: c.w.slice(0, t0), X: c.X.slice(0, t0) })) }),
    observed: (d, t0) => ({ x: d.cells.map((c) => (c.X.length > t0 ? c.X[t0] : 0)), w: d.cells.map((c) => (c.w.length > t0 ? c.w[t0] : 0)) }),
    fits: () => ({ crossed: 'Crossed fit (rows and columns)', thesis: 'Thesis fit (cells only)' }),
    predict: (id, d, o) => (id === 'thesis' ? CR.thesisFit(d) : CR.fit(d, o)).rates,
    draw: (world, r) => { const s = CR.draw(world, r); return { data: s.data, level: () => s.levels }; },
  };

  const layers = {
    name: 'layers', minTrain: 2,
    years: (d) => d.w[0].length,
    truncate: (d, t0) => Object.assign({}, d, { w: cols(d.w, t0), N: cols(d.N, t0), L: cols(d.L, t0) }),
    observed: (d, t0) => ({ x: d.L.map((r, j) => sum(r[t0]) / d.w[j][t0]), w: d.w.map((r) => r[t0]) }),
    fits: () => Object.fromEntries(LY.FITS.map((f) => [f.id, f.name])),
    predict: (id, d) => LY.fit(d).rates[id],
    draw: (world, r) => { const s = LY.draw(world, r); return { data: s.data, level: () => s.level }; },
  };

  const LINE_NAMES = { joint: 'Joint lines, shocks modelled', indep: 'Lines by credibility, shocks ignored', common: 'Portfolio trend for every cohort', own: 'Own line only' };
  const lines = {
    name: 'lines', minTrain: 3,
    years: (d) => d.X[0].length,
    truncate: (d, t0) => ({ w: cols(d.w, t0), X: cols(d.X, t0) }),
    observed: (d, t0) => ({ x: d.X.map((r) => r[t0]), w: d.w.map((r) => r[t0]) }),
    fits: () => Object.fromEntries(TL.FITS.map((k) => [k, LINE_NAMES[k] || k])),
    predict: (id, d) => TL.fit(d, id).pred.map((p) => p.forecast),
    draw: (world, r) => {
      const s = TL.draw(world, r), { u } = TL.timeAxis(world.w);
      return { data: s.data, level: (t0) => s.beta.map((b) => b[0] + b[1] * u[t0]) };
    },
  };

  const ADAPTERS = { regions, crossed, layers, lines };

  // ---------- the comparison

  /** Origins t₀ = burn … T − 1 (0-based years), each with at least ad.minTrain training years. */
  function origins(ad, T, burn) {
    const b = Math.max(burn, ad.minTrain), out = [];
    for (let t0 = b; t0 < T; t0++) out.push(t0);
    return out;
  }

  /**
   * Finding 65: per origin the plug-in level share of the held-out score and the cap on any fit's gain, averaged
   * over the origins (null for adapters without levelShare). κ̂ is the last origin's.
   */
  function levelShareOf(ad, data, opts) {
    const o = Object.assign({ burn: 3 }, opts || {}), ts = origins(ad, ad.years(data), o.burn);
    if (!ad.levelShare || !ts.length) return null;
    const ls = ts.map((t0) => ad.levelShare(data, t0)), avg = (k) => sum(ls.map((x) => x[k])) / ls.length;
    return { share: avg('share'), cap: avg('cap'), first: ls[0].share, last: ls[ls.length - 1].share, kappa: ls[ls.length - 1].kappa };
  }

  /**
   * One data set: per origin the two losses and their difference, the test on the differences, and the
   * verdict at level alpha: 'A' (A's loss lower), 'B', or 'none' ("no evidence of a difference", not a tie).
   */
  function compare(ad, data, a, b, opts) {
    const o = Object.assign({ burn: 3, alpha: 0.05 }, opts || {}), T = ad.years(data);
    const ts = origins(ad, T, o.burn), la = [], lb = [];
    for (const t0 of ts) {
      const tr = ad.truncate(data, t0), ob = ad.observed(data, t0);
      la.push(loss(ad.predict(a, tr, o.fit), ob.x, ob.w));
      lb.push(loss(ad.predict(b, tr, o.fit), ob.x, ob.w));
    }
    const d = la.map((x, k) => x - lb[k]), test = d.length > 2 ? MO.dmTest(d, 1) : null;
    const verdict = !test || !(test.p < o.alpha) ? 'none' : test.mean < 0 ? 'A' : 'B';
    const share = levelShareOf(ad, data, o);
    return { origins: ts, la, lb, d, test, verdict, meanA: sum(la) / la.length, meanB: sum(lb) / lb.length, share };
  }

  /**
   * Power over n draws of a world: how often the test picks A, picks B or finds no difference, against which
   * fit is truly better on the same origins (the true levels in place of the observations: the held-out loss
   * without the noise's price, so its sign is the sign of the true MSE difference).
   */
  function power(ad, world, a, b, n, seed, opts) {
    const o = Object.assign({ burn: 3, alpha: 0.05 }, opts || {}), r = E.rng(seed >>> 0);
    const out = { n: 0, A: 0, B: 0, none: 0, trueDiff: 0, trueDiffSq: 0, trueB: 0 };
    for (let k = 0; k < n; k++) {
      const s = ad.draw(world, r), c = compare(ad, s.data, a, b, o);
      out.n++; out[c.verdict]++;
      let td = 0, tb = 0;
      for (const t0 of c.origins) {
        const tr = ad.truncate(s.data, t0), w = ad.observed(s.data, t0).w, lev = s.level(t0), lB = loss(ad.predict(b, tr, o.fit), lev, w);
        td += loss(ad.predict(a, tr, o.fit), lev, w) - lB; tb += lB;
      }
      td /= c.origins.length;
      out.trueDiff += td; out.trueDiffSq += td * td; out.trueB += tb / c.origins.length;
    }
    return out;
  }

  /** Merge power() results computed in chunks: the true difference as a mean with its standard error, and B's mean true loss. */
  function mergePower(parts) {
    const m = { n: 0, A: 0, B: 0, none: 0, trueDiff: 0, trueDiffSq: 0, trueB: 0 };
    for (const p of parts) for (const k in m) m[k] += p[k];
    const mean = m.trueDiff / m.n, v = Math.max(m.trueDiffSq / m.n - mean * mean, 0);
    return { n: m.n, A: m.A / m.n, B: m.B / m.n, none: m.none / m.n, trueDiff: mean, trueDiffSe: Math.sqrt(v / m.n), trueB: m.trueB / m.n };
  }

  return { ADAPTERS, loss, origins, compare, power, mergePower, levelShareOf };
}));
