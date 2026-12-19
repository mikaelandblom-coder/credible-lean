// Tests for app/development.js: the development view (cumulative incurred per development month, by cover and layer).
// Run: node --test app/development.test.js
'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const D = require('./development.js');
const E = require('./engine.js');
const { close, sum } = require('./test-util.js');

test('Each accident month is seen once more than the next: today has one data point, last month two', () => {
  const w = D.makeWorld({ S: 12 }), data = D.draw(w, E.rng(1)), nCell = D.COVERS.length * D.LAYERS.length;
  assert.equal(data.cells.length, nCell * sum(Array.from({ length: 12 }, (_, s) => 12 - s)));
  for (const s of [0, 5, 10, 11]) {
    const as = new Set(data.cells.filter((q) => q.s === s && q.c === 0 && q.l === 0).map((q) => q.a));
    assert.deepEqual([...as].sort((a, b) => a - b), Array.from({ length: 12 - s }, (_, a) => a));
  }
  assert.ok(data.cells.every((q) => q.t === q.s + q.a && q.t <= 11), 'nothing after today');
});

test('Granularity only regroups: the total is the sum of the covers and of the cover × layer slices, cell by cell', () => {
  const data = D.draw(D.makeWorld({ S: 10 }), E.rng(2));
  const tot = D.aggregate(data, 'total')[0].tri, cov = D.aggregate(data, 'cover'), cl = D.aggregate(data, 'coverLayer');
  assert.equal(cov.length, 3); assert.equal(cl.length, 9);
  for (let s = 0; s < 10; s++) for (let a = 0; a < 10; a++) {
    if (a > 9 - s) { assert.equal(tot[s][a], null); continue; }
    close(sum(cov.map((x) => x.tri[s][a])), tot[s][a], 1e-12, 'covers');
    close(sum(cl.map((x) => x.tri[s][a])), tot[s][a], 1e-12, 'slices');
  }
});

test('Without noise the cumulative incurred follows the pattern and grows with the development month; per volume divides by volume', () => {
  const w = D.makeWorld({ S: 14, noise: 0, levelSd: 0 }), data = D.draw(w, E.rng(3));
  for (const q of data.cells) close(q.x, q.mu, 1e-12, 'x = expected');
  const tri = D.aggregate(data, 'cover')[1].tri, pv = D.aggregate(data, 'cover', true)[1].tri;
  for (let s = 0; s < 14; s++) for (let a = 0; a + s < 14; a++) {
    if (a > 0) assert.ok(tri[s][a] > tri[s][a - 1]);
    close(pv[s][a] * w.w[s], tri[s][a], 1e-12, 'per volume');
  }
});

test('The draw is reproducible from the seed; the CSV has one row per cell', () => {
  const w = D.makeWorld({ S: 6 }), a = D.draw(w, E.rng(7)), b = D.draw(w, E.rng(7));
  assert.deepEqual(a.cells, b.cells);
  assert.equal(D.toCSV(a).trim().split('\n').length, a.cells.length + 1);
});

test('The level shock has mean one: the average cumulative incurred matches the expected pattern', () => {
  const w = D.makeWorld({ S: 4, levelSd: 0.3, noise: 0.3 }), r = E.rng(5), n = 4000;
  let x = 0, mu = 0;
  for (let k = 0; k < n; k++) { const q = D.draw(w, r).cells.find((c) => c.s === 0 && c.a === 3 && c.c === 1 && c.l === 0); x += q.x / n; mu = q.mu; }
  close(x, mu, 0.03, 'mean');
});

// ---------------------------------------------------------------- the Benktander family (second slice)
const zeros = (n, m) => Array.from({ length: n }, () => new Array(m).fill(0));
const mm = (A, B) => A.map((r) => B[0].map((_, j) => r.reduce((s, x, l) => s + x * B[l][j], 0)));
const tp = (A) => A[0].map((_, j) => A.map((r) => r[j]));
const inv = (A) => tp(A.map((_, j) => E.solve(A, A.map((__, i) => (i === j ? 1 : 0)))));
/** Dense pooled model of Finding 78 on the observed cells: forms R V_k R, q_k = x'Q_k x, H_kl = <Q_k, V_l>, as in studies/runs/pooled-minque.js. */
function dense(tri, w, P, phi) {
  const S = tri.length, cells = [];
  for (let j = 0; j < S; j++) for (let t = 0; t < S - j; t++) cells.push([j, t]);
  const n = cells.length, p = P.map((x, t) => (t ? x - P[t - 1] : x)), mw = w.reduce((a, b) => a + b, 0) / S, lam = w.map((x) => x / mw);
  const V = [0, 1, 2, 3].map(() => zeros(n, n));
  cells.forEach(([j, t], a) => cells.forEach(([i, s], b) => {
    V[0][a][b] = lam[j] * lam[i] * phi ** Math.abs(t - s);
    if (a === b) { V[1][a][b] = 1; V[2][a][b] = 1 / w[j]; }
    if (j === i) V[3][a][b] = 1;
  }));
  const D = cells.map(([j, t]) => Array.from({ length: S }, (_, i) => (i === j ? p[t] : 0)));
  const R = mm(zeros(n, n).map((r, i) => r.map((_, k) => (i === k ? 1 : 0))).map((r, i) => r.map((x, k) => x - mm(mm(D, inv(mm(tp(D), D))), tp(D))[i][k])), zeros(n, n).map((r, i) => r.map((_, k) => (i === k ? 1 : 0))));
  const x = cells.map(([j, t]) => tri[j][t] - (t ? tri[j][t - 1] : 0)), Q = V.map((Vk) => mm(mm(R, Vk), R));
  const q = Q.map((Qk) => x.reduce((s, xi, i) => s + xi * Qk[i].reduce((u, y, j) => u + y * x[j], 0), 0));
  const H = Q.map((Qk) => V.map((Vl) => Qk.reduce((s, r, i) => s + r.reduce((u, y, j) => u + y * Vl[i][j], 0), 0)));
  return { q, H, cells, V, p, lam };
}

test('Pooled MINQUE: the block-by-block q and H equal the dense forms R V R (S = 5, 6)', () => {
  for (const S of [5, 6]) {
    const w = D.makeWorld({ S }), sl = D.aggregate(D.draw(w, E.rng(11 + S)), 'cover')[1], P = D.fitPattern(sl.tri).P;
    const m = D.minque(sl.tri, w.w, P, 0.5), d = dense(sl.tri, w.w, P, 0.5);
    assert.ok(m.ok);
    d.q.forEach((v, k) => close(m.q[k], v, 1e-8, `q${k}`));
    d.H.forEach((r, k) => r.forEach((v, l) => close(m.H[k][l], v, 1e-8, `H${k}${l}`)));
  }
});

test('Pooled MINQUE is unbiased for (γ, c, s², τ²) on data from its own model, whatever the level (Finding 79)', () => {
  const S = 6, w = Array.from({ length: S }, (_, j) => 100 * 1.05 ** j), phi = 0.5, th = [1.5, 0.8, 100, 0.5];
  const P0 = Array.from({ length: S }, (_, t) => (t + 1) * 0.6 ** t), ps = sum(P0), pinc = P0.map((x) => x / ps);
  const P = pinc.map((_, t) => sum(pinc.slice(0, t + 1))), tri0 = Array.from({ length: S }, (_, j) => new Array(S - j).fill(0));
  const d = dense(tri0.map((r) => r.concat(new Array(S - r.length).fill(0))), w, P, phi), n = d.cells.length;
  const Sg = d.V[0].map((r, a) => r.map((_, b) => th.reduce((s, t, k) => s + t * d.V[k][a][b], 0))), L = E.cholesky(Sg), rnd = E.rng(21);
  const est = [0, 0, 0, 0], draws = 3000;
  for (let it = 0; it < draws; it++) {
    const z = Array.from({ length: n }, () => rnd.normal());
    const x = d.cells.map(([j, t], i) => 70 * w[j] / 100 * 1.7 * d.p[t] * (1 + 5 * (j % 2)) + L[i].reduce((s, l, k) => s + l * z[k], 0));
    const tri = Array.from({ length: S }, () => new Array(S).fill(null)), run = new Array(S).fill(0);
    d.cells.forEach(([j, t], i) => { run[j] += x[i]; tri[j][t] = run[j]; });
    const f = D.minque(tri, w, P, phi); assert.ok(f.ok);
    f.theta.forEach((v, k) => { est[k] += v / draws; });
  }
  est.forEach((v, k) => assert.ok(Math.abs(v - th[k]) < 0.15 * th[k], `theta${k}: ${v} vs ${th[k]}`));
});

test('Without noise and level shock on one cover × layer, CL, BF and Benktander all hit the true ultimate', () => {
  const w = D.makeWorld({ S: 12, noise: 0, levelSd: 0 }), k = 4, sl = D.aggregate(D.draw(w, E.rng(1)), 'coverLayer')[k];
  const est = D.estimate(sl.tri, w.w, { fitZ: false });
  assert.equal(est.rows.length, 11);
  assert.deepEqual(est.rows.map((r) => r.s), Array.from({ length: 11 }, (_, i) => i + 1));
  for (const r of est.rows) {
    const tr = D.truth(w, 'coverLayer', k, r.s);
    close(r.cl, tr, 1e-9, 'cl'); close(r.bf, tr, 1e-9, 'bf'); close(r.gb, tr, 1e-9, 'gb');
    close(r.gb, r.x + (1 - r.p) * r.bf, 1e-9, 'Benktander = x + (1 − p)·BF');
  }
});

test('Truth is the expected cumulative incurred at the final development month, summed over the slice', () => {
  const w = D.makeWorld({ S: 9 });
  assert.equal(D.members('total', 0).length, 9); assert.equal(D.members('cover', 1).length, 3); assert.deepEqual(D.members('coverLayer', 5), [[1, 2]]);
  close(D.truth(w, 'total', 0, 3), sum(D.members('total', 0).map(([c, l]) => D.expected(w, 3, 8, c, l))), 1e-12, 'total');
  close(D.truth(w, 'total', 0, 3), sum([0, 1, 2].map((c) => D.truth(w, 'cover', c, 3))), 1e-12, 'covers add up');
});

test('The blend at Ẑ = p is Benktander, at Ẑ = 0 BF, at Ẑ = 1 CL; Ẑ is not clipped unless asked', () => {
  const w = D.makeWorld({ S: 14, noise: 0.3 }), sl = D.aggregate(D.draw(w, E.rng(4)), 'total')[0];
  const raw = D.estimate(sl.tri, w.w), clip = D.estimate(sl.tri, w.w, { clip: true });
  let big = 0;
  raw.rows.forEach((r, i) => {
    assert.equal(r.zStatus === 'ok' || r.zStatus === 'varNonPos', true);
    if (r.zStatus === 'ok') {
      close(r.zh, r.z * r.cl + (1 - r.z) * r.bf, 1e-9, 'blend');
      if (r.z > 1 || r.z < 0) { big++; assert.notEqual(clip.rows[i].zh, r.zh); }
      else close(clip.rows[i].zh, r.zh, 1e-12, 'in range: same');
    } else close(r.zh, r.bf, 1e-12, 'undefined Ẑ falls back to BF');
  });
  assert.ok(big > 0, 'with 13 developing months some Ẑ falls outside [0, 1] (the months near maturity)');
  assert.ok(D.estimate(sl.tri, w.w, { fitZ: false }).rows.every((r) => r.zStatus === 'off' && Number.isNaN(r.zh)));
});

test('Many draws: the summary is reproducible, shares add up, and the errors are of the usual order', () => {
  const w = D.makeWorld({ S: 12 }), run = () => D.summarize(D.collect(w, 'cover', 1, E.rng(5), 60));
  const a = run(), b = run();
  assert.deepEqual(a, b);
  assert.equal(a.draws, 60); assert.equal(a.byMonth.length, 11);
  for (const r of a.byMonth) { assert.ok(r.z.gt1 + r.z.lt0 + r.z.undef <= 1 + 1e-12); for (const m of ['bf', 'gb', 'cl', 'zh']) assert.ok(Number.isFinite(r[m].rms) && r[m].rms >= Math.abs(r[m].bias) - 1e-12); }
  // The newest month: CL extrapolates one cell by 1/p, so it is far worse than BF, with Benktander (p·CL + (1 − p)·BF) in between.
  const last = a.byMonth[10];
  assert.ok(last.cl.rms > last.gb.rms && last.gb.rms > last.bf.rms * 0.99, `${last.cl.rms} ${last.gb.rms} ${last.bf.rms}`);
});

// ---------------------------------------------------------------- claim counts and the frequency × severity fit (third slice)
test('Counts do not touch the incurred: the same seed gives the same incurred with or without them (and as before counts existed)', () => {
  const w = D.makeWorld({ S: 6 }), a = D.draw(w, E.rng(1)), b = D.draw(w, E.rng(1), { counts: false });
  assert.deepEqual(a.cells.map((q) => q.x), b.cells.map((q) => q.x));
  assert.ok(b.cells.every((q) => q.n === undefined));
  close(a.cells[0].x, 24.704612012236534, 1e-12, 'first cell of seed 1, S = 6, as drawn before counts');
  close(a.cells[1].x, 37.90496699125939, 1e-12, 'second cell');
});

test('Counts: whole numbers, cumulative (never fall), reproducible, and the aggregate slices add up', () => {
  const w = D.makeWorld({ S: 8 }), data = D.draw(w, E.rng(3)), again = D.draw(w, E.rng(3));
  assert.deepEqual(data.cells.map((q) => q.n), again.cells.map((q) => q.n));
  const prev = {};
  for (const q of data.cells) {
    assert.ok(Number.isInteger(q.n) && q.n >= 0);
    const key = `${q.s},${q.c},${q.l}`;
    if (q.a > 0) assert.ok(q.n >= prev[key], 'cumulative');
    prev[key] = q.n;
  }
  const tot = D.aggregate(data, 'total')[0], cov = D.aggregate(data, 'cover'), cl = D.aggregate(data, 'coverLayer');
  for (let s = 0; s < 8; s++) for (let a = 0; a < 8; a++) {
    if (a > 7 - s) { assert.equal(tot.ntri[s][a], null); continue; }
    assert.equal(sum(cov.map((x) => x.ntri[s][a])), tot.ntri[s][a]);
    assert.equal(sum(cl.map((x) => x.ntri[s][a])), tot.ntri[s][a]);
  }
});

test('The count pattern is faster than the incurred pattern in every cover and layer; mean claim = incurred rate ÷ claim rate', () => {
  const w = D.makeWorld({ S: 12 });
  for (let c = 0; c < 3; c++) for (let l = 0; l < 3; l++) {
    for (const a of [0, 3, 6]) {
      const fx = D.expected(w, 4, a, c, l) / D.expected(w, 4, 11, c, l), fn = D.expectedN(w, 4, a, c, l) / D.expectedN(w, 4, 11, c, l);
      assert.ok(fn > fx, `count share ${fn} > incurred share ${fx} at a = ${a}, (${c}, ${l})`);
    }
    close(D.FREQ[c][l] * D.SEV[c][l], [[0.50, 0.20, 0.10], [0.30, 0.25, 0.25], [0.60, 0.15, 0.05]][c][l], 1e-12, 'rate = freq × sev');
  }
});

test('The average count matches the expected count (the level shock has mean one, counts are Poisson given it)', () => {
  const w = D.makeWorld({ S: 5, levelSd: 0.3 }), r = E.rng(11), n = 3000;
  let x = 0, mu = 0, v = 0;
  for (let k = 0; k < n; k++) { const q = D.draw(w, r).cells.find((c) => c.s === 0 && c.a === 4 && c.c === 0 && c.l === 0); x += q.n / n; v += q.n * q.n / n; mu = q.nmu; }
  close(x, mu, 0.02, 'mean count');
  assert.ok(v - x * x > mu, 'overdispersed: the shared level adds variance to the Poisson');
});

test('CSV: one more column, the cumulative reported claims', () => {
  const data = D.draw(D.makeWorld({ S: 4 }), E.rng(2)), rows = D.toCSV(data).trim().split('\n');
  assert.equal(rows[0].split(',').length, 8); assert.ok(rows[0].endsWith(',cumulative_reported_claims'));
  assert.equal(rows.length, data.cells.length + 1);
  assert.ok(rows.slice(1).every((r, i) => Number(r.split(',')[7]) === data.cells[i].n));
  assert.equal(D.toCSV(D.draw(D.makeWorld({ S: 4 }), E.rng(2), { counts: false })).split('\n')[0].split(',').length, 7);
});

test('Bühlmann–Straub on cells: no spread between cohorts gives z = 0 and the pooled mean; no noise within gives z = 1', () => {
  const same = D.bsFit(3, [0, 1, 2].flatMap((j) => [1, 2, 3].map((t) => ({ j, y: [1, 3, 2][t - 1] + 0 * j, v: 5 }))));
  assert.deepEqual(same.z, [0, 0, 0]); close(same.level[0], 2, 1e-12, 'pooled');
  const exact = D.bsFit(3, [0, 1, 2].flatMap((j) => [1, 2].map(() => ({ j, y: 10 * j, v: 4 }))));
  for (const z of exact.z) close(z, 1, 1e-12, 'z = 1'); close(exact.level[2], 20, 1e-12, 'own level');
  const none = D.bsFit(2, [{ j: 0, y: 3, v: 2 }]);
  assert.equal(none.level[1], none.mu, 'a cohort without volume gets the pooled mean');
});

test('fitProduct: ultimate = today + (1 − p)·w·rate; BF for z = 0; both fits agree and recover the truth without any noise or level shock', () => {
  // No incurred noise, no level shock: only the Poisson counts are random, so the direct fit is exact and the product is close.
  const w = D.makeWorld({ S: 14, noise: 0, levelSd: 0, volume: 4000 }), sl = D.aggregate(D.draw(w, E.rng(6)), 'total')[0];
  const fit = D.fitProduct(sl, w.w);
  assert.equal(fit.rows.length, 13);
  for (const r of fit.rows) {
    const tr = D.truth(w, 'total', 0, r.s);
    assert.ok(Math.abs(r.direct / tr - 1) < 0.02, `direct ${r.direct} vs ${tr}`);
    assert.ok(Math.abs(r.product / tr - 1) < 0.1, `product ${r.product} vs ${tr}`);
    assert.ok(r.zD >= 0 && r.zD <= 1 && r.zF >= 0 && r.zF <= 1 && r.zY >= 0 && r.zY <= 1);
  }
  const est = D.estimate(sl.tri, w.w, { fitZ: false });
  fit.rows.forEach((r, i) => { close(r.bf, est.rows[i].bf, 1e-9, 'bf = estimate().bf'); close(r.x, est.rows[i].x, 1e-12, 'today'); });
});

test('Many draws of the product fit: reproducible, finite, and a ratio that is the quotient of the two rms errors', () => {
  const w = D.makeWorld({ S: 12 }), run = () => D.summarizeProduct(D.collectProduct(w, 'cover', 0, E.rng(5), 40));
  const a = run(), b = run();
  assert.deepEqual(a, b);
  assert.equal(a.draws, 40); assert.equal(a.byMonth.length, 11);
  close(a.ratio, a.all.product.rms / a.all.direct.rms, 1e-12, 'ratio');
  for (const m of ['bf', 'direct', 'product']) assert.ok(Number.isFinite(a.all[m].rms) && a.all[m].rms > 0 && a.all[m].rms < 1, m);
  assert.ok(a.wins > 0 && a.wins < 1);
  assert.ok(a.z.direct >= 0 && a.z.direct <= 1 && a.z.freq >= 0 && a.z.freq <= 1 && a.z.sev >= 0 && a.z.sev <= 1);
});

test('The ordinary many-draws study (collect) is untouched by counts: it draws no counts and keeps its random stream', () => {
  const w = D.makeWorld({ S: 8 }), r1 = E.rng(21), r2 = E.rng(21);
  const a = D.collect(w, 'total', 0, r1, 3), b = D.collect(w, 'total', 0, r2, 3);
  assert.deepEqual(a, b);
});

test('Coupled draw: default stays as before; coupled incurred is built from the counts, unbiased, with variance growing with the counts', () => {
  const w = D.makeWorld({ S: 10 });
  // The default mode is unchanged: no option, or coupled: false, gives the same data for the same seed.
  assert.deepEqual(D.draw(w, E.rng(3)), D.draw(w, E.rng(3), { coupled: false }));
  const cp = D.draw(w, E.rng(3), { coupled: true }), again = D.draw(w, E.rng(3), { coupled: true });
  assert.deepEqual(cp, again);
  assert.equal(cp.cells.length, D.draw(w, E.rng(3)).cells.length);
  // Cumulative and nonnegative; no new claims in a month means no new incurred only if the running claim total is zero.
  const by = new Map();
  for (const q of cp.cells) {
    const key = `${q.s}-${q.c}-${q.l}`, prev = by.get(key) || { x: 0, n: 0 };
    assert.ok(q.x >= prev.x - 1e-12 && q.n >= prev.n && q.x >= 0 && Number.isInteger(q.n), 'cumulative');
    if (q.n === 0) assert.equal(q.x, 0, 'no claims, no incurred');
    by.set(key, { x: q.x, n: q.n });
  }
  // Mean of the cumulative incurred and counts equals the expected ones (all shocks have mean one).
  const N = 400, sx = {}, sn = {}, big = D.makeWorld({ S: 6, volume: 2000 }), rng = E.rng(11);
  for (let d = 0; d < N; d++) for (const q of D.draw(big, rng, { coupled: true }).cells) {
    if (q.c !== 0 || q.l !== 0 || q.s !== 0) continue;
    sx[q.a] = (sx[q.a] || 0) + q.x / N; sn[q.a] = (sn[q.a] || 0) + q.n / N;
  }
  for (const a of [0, 2, 5]) { close(sx[a] / D.expected(big, 0, a, 0, 0), 1, 0.08, `mean incurred at ${a}`); close(sn[a] / D.expectedN(big, 0, a, 0, 0), 1, 0.08, `mean count at ${a}`); }
  // Noise scales with the counts: relative sd of the incurred falls as volume (hence counts) grows; a smaller sigma gives a smaller spread.
  const rsd = (opts, vol) => {
    const wd = D.makeWorld({ S: 4, volume: vol, levelSd: 0 }), r = E.rng(5), v = [];
    for (let d = 0; d < 300; d++) v.push(D.draw(wd, r, opts).cells.find((q) => q.s === 0 && q.a === 3 && q.c === 1 && q.l === 0).x);
    const m = v.reduce((a, b) => a + b, 0) / v.length;
    return Math.sqrt(v.reduce((a, b) => a + (b - m) * (b - m), 0) / v.length) / m;
  };
  assert.ok(rsd({ coupled: true, sevSd: 0 }, 4000) < 0.6 * rsd({ coupled: true, sevSd: 0 }, 400), 'relative noise falls with the counts');
  assert.ok(rsd({ coupled: true, sigma: 0.3, sevSd: 0 }, 400) < rsd({ coupled: true, sigma: 1.5, sevSd: 0 }, 400), 'sigma scales the spread');
});

test('Frequency × severity panel in coupled mode: reproducible, finite, default mode unchanged by the new argument', () => {
  const w = D.makeWorld({ S: 12 }), run = (o) => D.summarizeProduct(D.collectProduct(w, 'cover', 0, E.rng(5), 30, o));
  assert.deepEqual(run(), run({ coupled: false }));
  const a = run({ coupled: true }), b = run({ coupled: true });
  assert.deepEqual(a, b);
  assert.notDeepEqual(a, run());
  close(a.ratio, a.all.product.rms / a.all.direct.rms, 1e-12, 'ratio');
  for (const m of ['bf', 'direct', 'product']) assert.ok(Number.isFinite(a.all[m].rms) && a.all[m].rms > 0, m);
});

test('yearView: years are sums of their months; the current year adds an unexpired part at the Cape Cod rate (PLAN-ultimates U2)', () => {
  const world = D.makeWorld({ S: 18, volume: 100, levelSd: 0.15, noise: 0.3 }), data = D.draw(world, E.rng(3));
  const sl = D.aggregate(data, 'total', false)[0], est = D.estimate(sl.tri, data.w, { fitZ: false });
  const yv = D.yearView(world, 'total', 0, sl.tri, est);
  assert.equal(yv.Y, 2); assert.equal(yv.m, 6); assert.equal(yv.rows.length, 2);
  // year 0 = months 0..11: month 0 is its last value, months 1..11 are the estimate rows
  const cl0 = sl.tri[0][17] + est.rows.slice(0, 11).reduce((a, r) => a + r.cl, 0);
  assert.ok(Math.abs(yv.rows[0].cl - cl0) < 1e-9 * cl0);
  assert.equal(yv.rows[1].months, 6);
  // not yet seen: 1 − (latest-diagonal sum) ÷ CL ultimate; month 0 is complete, the youngest year has the larger unseen share
  const seen0 = sl.tri.slice(0, 12).reduce((a, row, s) => a + row[17 - s], 0);
  assert.ok(Math.abs(yv.rows[0].seen - seen0) < 1e-9 * seen0);
  assert.ok(Math.abs(yv.rows[0].unseen - (1 - seen0 / yv.rows[0].cl)) < 1e-12);
  assert.ok(yv.rows[1].unseen > yv.rows[0].unseen && yv.rows[0].unseen >= 0 && yv.rows[1].unseen < 1);
  // unexpired: 6 months at the mean volume of the last 12 months and the Cape Cod rate; the current year's ultimate = earned part + it
  const vol = data.w.slice(-12).reduce((a, b) => a + b, 0) / 12;
  assert.ok(Math.abs(yv.unexpired.ult - 6 * vol * est.rho) < 1e-9);
  assert.ok(Math.abs(yv.current.bf - (yv.rows[1].bf + yv.unexpired.ult)) < 1e-9);
  // the truth of the current year includes the six future months at the world's own volumes
  const w2 = D.makeWorld({ S: 24, volume: 100 }).w, fut = [18, 19, 20, 21, 22, 23].reduce((a, s) => a + D.truth({ w: w2, S: 18 }, 'total', 0, s), 0);
  assert.ok(Math.abs(yv.unexpired.truth - fut) < 1e-9);
  // a complete year (S = 24) has no unexpired part
  const w24 = D.makeWorld({ S: 24, volume: 100 }), d24 = D.draw(w24, E.rng(3)), s24 = D.aggregate(d24, 'total', false)[0];
  const y24 = D.yearView(w24, 'total', 0, s24.tri, D.estimate(s24.tri, d24.w, { fitZ: false }));
  assert.equal(y24.unexpired, null); assert.equal(y24.m, 12); assert.equal(y24.Y, 2);
});

// ---- standard error of every ultimate (PLAN-ultimates U4, second half; S136, Finding 88)
const SEstudy = require('../studies/runs/ultimate-se.js');
const seDraw = (S, seed) => { const world = D.makeWorld({ S, volume: 100, levelSd: 0.15, noise: 0.3 }); return { world, data: D.draw(world, E.rng(seed)) }; };
/** Smallest eigenvalue of a symmetric matrix by Jacobi rotations. */
function minEig(A) {
  const n = A.length, M = A.map((r) => r.slice());
  for (let sweep = 0; sweep < 60; sweep++) {
    let off = 0; for (let i = 0; i < n; i++) for (let j = 0; j < i; j++) off += M[i][j] ** 2;
    if (off < 1e-24) break;
    for (let p = 0; p < n; p++) for (let q = 0; q < p; q++) {
      if (Math.abs(M[p][q]) < 1e-300) continue;
      const th = (M[q][q] - M[p][p]) / (2 * M[p][q]), t = Math.sign(th || 1) / (Math.abs(th) + Math.sqrt(th * th + 1)), c = 1 / Math.sqrt(t * t + 1), s = t * c;
      for (let k = 0; k < n; k++) { const a = M[k][p], b = M[k][q]; M[k][p] = c * a - s * b; M[k][q] = s * a + c * b; }
      for (let k = 0; k < n; k++) { const a = M[p][k], b = M[q][k]; M[p][k] = c * a - s * b; M[q][k] = s * a + c * b; }
    }
  }
  return Math.min(...M.map((r, i) => r[i]));
}

test('ultimateSE agrees with the study script (same fixed draw): ultimates and error covariances of CL, BF, Benktander', () => {
  const { data } = seDraw(18, 7), sl = D.aggregate(data, 'cover', false)[1];
  const a = D.ultimateSE(sl.tri, data.w), b = SEstudy.ultimateSE(sl.tri, data.w);
  for (const M of ['cl', 'bf', 'gb']) {
    assert.equal(a.cov[M].length, 17);
    a.cov[M].forEach((row, i) => row.forEach((v, j) => close(v, b.cov[M][i][j], 1e-9 * Math.max(1, Math.abs(v)), `${M}[${i}][${j}]`)));
    a.est.rows.forEach((r, i) => close(r[M], b.est.rows[i][M], 1e-9, M));
  }
  close(a.fit.nu2, b.fit.nu2, 1e-12, 'nu2'); close(a.fit.sigma2, b.fit.sigma2, 1e-12, 'sigma2');
});

test('ultimateSE: the covariance is symmetric and positive semi-definite, variances positive, for every method and slice', () => {
  const { data } = seDraw(14, 3);
  for (const [gran, k] of [['total', 0], ['cover', 0], ['coverLayer', 5]]) {
    const R = D.ultimateSESlice(data, gran, k);
    for (const M of ['cl', 'bf', 'gb']) {
      const C = R.cov[M], tr = C.reduce((t, r, i) => t + r[i], 0);
      C.forEach((row, i) => { assert.ok(row[i] > 0, `${gran} ${M} var ${i}`); row.forEach((v, j) => close(v, C[j][i], 1e-9 * (Math.abs(v) + 1), 'symmetric')); });
      assert.ok(minEig(C) > -1e-6 * tr, `${gran} ${M} min eigenvalue ${minEig(C)} (trace ${tr})`);
    }
  }
});

test('ultimateSESlice: the total is the sum of the three covers fitted one by one (Finding 88); a cover is fitted as it is', () => {
  const { data } = seDraw(14, 5), parts = D.aggregate(data, 'cover', false).map((sl) => D.ultimateSE(sl.tri, data.w)), tot = D.ultimateSESlice(data, 'total', 0);
  assert.equal(tot.parts, 3);
  for (const M of ['cl', 'bf', 'gb']) tot.est.rows.forEach((r, i) => { close(r[M], parts.reduce((t, q) => t + q.est.rows[i][M], 0), 1e-9, M); close(tot.cov[M][i][i], parts.reduce((t, q) => t + q.cov[M][i][i], 0), 1e-9 * tot.cov[M][i][i], 'var'); });
  assert.equal(D.ultimateSESlice(data, 'cover', 1).parts, 1);
});

test('yearSE: the variance of an accident year is the sum of its months’ covariance block; the first month (complete) adds nothing', () => {
  const { data } = seDraw(18, 9), R = D.ultimateSESlice(data, 'total', 0), ys = D.yearSE(R.cov, 18);
  assert.equal(ys.length, 2);
  for (const M of ['cl', 'bf', 'gb']) {
    let v0 = 0; for (let i = 0; i < 11; i++) for (let j = 0; j < 11; j++) v0 += R.cov[M][i][j];   // months 1..11 are rows 0..10
    close(ys[0][M], Math.sqrt(v0), 1e-9 * Math.sqrt(v0), 'year 1');
    let v1 = 0; for (let i = 11; i < 17; i++) for (let j = 11; j < 17; j++) v1 += R.cov[M][i][j];
    close(ys[1][M], Math.sqrt(v1), 1e-9 * Math.sqrt(v1), 'year 2');
  }
  assert.equal(D.totalSE({ cl: [[4, 1], [1, 9]] }).cl, Math.sqrt(15));
});

test('SE_CAS: the coverage numbers shown on the page are the ones in the S136 output (part b)', () => {
  const fs = require('fs'), path = require('path'), f = path.join(__dirname, '../studies/runs/ultimate-se.out.txt');
  if (!fs.existsSync(f)) return;
  const txt = fs.readFileSync(f, 'utf8');
  for (const [meas, label] of [['incur', 'incurred'], ['paid', 'paid']]) {
    const part = txt.split('--- (b)').find((s) => s.startsWith(` CAS workers' comp, ${label}`));
    assert.ok(part, label);
    const rowOf = (name) => part.split('\n').find((l) => l.startsWith(name)).split('|').slice(1).map((c) => c.trim().split(/\s+/).map((x) => parseFloat(x)));   // [mack, macks, cl, bf, gb] × [±1, ±2, rms z]
    const map = { 'lag 1–3': 'lag 1-3', 'lag 4–6': 'lag 4-6', 'lag 7–9': 'lag 7-9', 'all years': 'all company-AYs', 'company total': 'company total' };
    for (const [name, vals] of D.SE_CAS[meas].bands) { const r = rowOf(map[name]); [2, 3, 4].forEach((c, i) => assert.deepEqual(vals[i], r[c], `${meas} ${name} ${i}`)); }
    assert.ok(part.includes(`${D.SE_CAS[meas].n} companies`));
  }
});

test('triangleChecks (Venter 2006): independent factors rarely flag; a calendar-year shock flags its diagonal with a positive mean; alternating factors flag the correlation', () => {
  const S = 12, f0 = Array.from({ length: S - 1 }, (_, a) => 1 + 1.5 / (a + 1) ** 1.3);
  const build = (r, opts) => {
    const o = opts || {}, tri = [];
    for (let s = 0; s < S; s++) {
      const row = [100 * (1 + 0.1 * r.unit(1, true))]; let prev = 0;
      for (let a = 0; a < S - 1 - s; a++) {
        const z = r.unit(1, true), g = o.anti ? -0.6 * prev + 0.8 * z : z; prev = g;
        let f = 1 + (f0[a] - 1) * (1 + 0.08 * g);
        if (o.shock && s + a + 1 === S - 1) f = 1 + (f - 1) * 1.5;
        row.push(row[a] * f);
      }
      tri.push(row.concat(Array(s).fill(null)));
    }
    return tri;
  };
  const r = E.rng(11); let cf = 0, cp = 0, df = 0, dc = 0;
  for (let i = 0; i < 200; i++) { const c = D.triangleChecks(build(r)); cf += c.corrFlagged; cp += c.corrPairs; df += c.diagFlagged; dc += c.diagCount; }
  assert.ok(cp > 1000 && cf / cp < 0.12, `correlation flags by chance ${cf}/${cp}`);
  assert.ok(df / dc < 0.12, `diagonal flags by chance ${df}/${dc}`);
  let hit = 0; const N = 100;
  for (let i = 0; i < N; i++) { const c = D.triangleChecks(build(r, { shock: true })), d = c.diag.find((x) => x.k === S - 1); if (d && d.flag && d.mean > 0 && d.share > 0.7) hit++; }
  assert.ok(hit > 0.8 * N, `shock found in ${hit}/${N}`);
  let anti = 0, wrong = 0, tot = 0; for (let i = 0; i < N; i++) { const c = D.triangleChecks(build(r, { anti: true })); anti += c.corr.filter((x) => x.flag && x.r < 0).length; wrong += c.corr.filter((x) => x.flag && x.r > 0).length; tot += c.corrPairs; }
  assert.ok(anti / tot > 0.2 && wrong / tot < 0.04, `negative correlation found ${anti}/${tot}, positive ${wrong}`);
  const c = D.triangleChecks(build(E.rng(3)));
  c.corr.forEach((x) => { assert.ok(x.r >= -1 && x.r <= 1 && x.n >= 4); }); c.diag.forEach((x) => { assert.ok(x.share >= 0 && x.share <= 1 && x.n >= 3); });
});
