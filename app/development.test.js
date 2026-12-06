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
