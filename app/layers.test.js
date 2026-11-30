// Tests for app/layers.js: claim-size layers and bands (Findings 52–54), exact moments against simulation and the
// Lean statements checked numerically. Run: node --test app/layers.test.js
'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const path = require('node:path');
const { execFileSync } = require('node:child_process');
const L = require('./layers.js');
const E = require('./engine.js');

const close = (a, b, tol, msg) =>
  assert.ok(Math.abs(a - b) <= tol * Math.max(1, Math.abs(a), Math.abs(b)), `${msg}: ${a} vs ${b}`);
const sum = (a) => a.reduce((s, x) => s + x, 0);

test('Band moments add up to the Lomax moments', () => {
  for (const [alpha, s, cuts] of [[2.5, 10, [20, 100]], [4, 3, [1, 5]], [3.2, 1, [0.5, 2, 9]]]) {
    const st = L.bandStats(alpha, s, cuts), M = E.lomaxMoments(alpha);
    close(sum(st.map((b) => b.p)), 1, 1e-12, 'Σ p');
    close(sum(st.map((b) => b.m1)), s * M.m1, 1e-10, 'Σ E[Y; b]');
    close(sum(st.map((b) => b.m2)), s * s * M.m2, 1e-9, 'Σ E[Y²; b]');
  }
});

test('Layers and bands both add up to the claim; layer losses from band counts and losses', () => {
  const cuts = [20, 100], af = { layers: L.affine(cuts, 'layers'), bands: L.affine(cuts, 'bands') };
  for (const y of [3, 20, 57, 100, 640]) {
    const k = y < 20 ? 0 : y < 100 ? 1 : 2;
    for (const c of ['layers', 'bands']) { const { al, be } = af[c][k]; close(sum(al.map((a, i) => a + be[i] * y)), y, 1e-12, `${c} at ${y}`); }
    const lay = L.layerLosses(cuts, [k === 0 ? 1 : 0, k === 1 ? 1 : 0, k === 2 ? 1 : 0], [k === 0 ? y : 0, k === 1 ? y : 0, k === 2 ? y : 0]);
    assert.deepEqual(lay.map((x) => +x.toFixed(9)), [Math.min(y, 20), Math.min(Math.max(y - 20, 0), 80), Math.max(y - 100, 0)]);
  }
});

test('Cell covariance by simulation matches the closed form, for each count shock (LayerMoments.covariance_csum, covariance_csum_streams)', () => {
  const r = E.rng(11), n = 40000, w = 40, A = 1.2, B = 0.8;
  for (const shock of ['none', 'shared', 'band']) {
    const p = Object.assign({}, L.DEFAULTS, { shock, alpha: 4.5, theta: 6, cuts: [3, 8] });
    const th = L.cohortMoments(p, A, B, 'bands'), tc = L.countMoments(p, A, B), P = 3;
    const mx = new Array(P).fill(0), mxx = Array.from({ length: P }, () => new Array(P).fill(0));
    const mn = new Array(P).fill(0), mnn = Array.from({ length: P }, () => new Array(P).fill(0));
    for (let i = 0; i < n; i++) {
      const c = L.drawCell(p, A, B, w, r);
      for (let a = 0; a < P; a++) { mx[a] += c.L[a] / n; mn[a] += c.N[a] / n;
        for (let b = 0; b < P; b++) { mxx[a][b] += c.L[a] * c.L[b] / n; mnn[a][b] += c.N[a] * c.N[b] / n; } }
    }
    for (let a = 0; a < P; a++) {
      close(mx[a], th.m[a] * w, 0.03, `${shock}: mean loss band ${a}`);
      for (let b = a; b < P; b++) {
        const cov = mxx[a][b] - mx[a] * mx[b], ref = th.S[a][b] * w, scaleAB = Math.sqrt(th.S[a][a] * th.S[b][b]) * w;
        assert.ok(Math.abs(cov - ref) <= 0.06 * scaleAB, `${shock}: loss cov ${a}${b} ${cov} vs ${ref}`);
        const cn = mnn[a][b] - mn[a] * mn[b], rn = tc.S[a][b] * w, sn = Math.sqrt(tc.S[a][a] * tc.S[b][b]) * w;
        assert.ok(Math.abs(cn - rn) <= 0.05 * sn, `${shock}: count cov ${a}${b} ${cn} vs ${rn}`);
      }
    }
    if (shock !== 'shared') for (let a = 0; a < P; a++) for (let b = a + 1; b < P; b++) assert.equal(th.S[a][b], 0, 'disjoint bands, no shared shock: uncorrelated');
  }
});

test('Layer slices are positively correlated in every world (Finding 53)', () => {
  for (const shock of ['none', 'shared', 'band']) {
    const p = Object.assign({}, L.DEFAULTS, { shock });
    const S = L.cohortMoments(p, 1, 1, 'layers').S;
    for (let a = 0; a < 3; a++) for (let b = a + 1; b < 3; b++) assert.ok(S[a][b] > 0, `${shock} ${a}${b}`);
  }
});

test('The matrix blend is never worse than split or unsplit, in every world (Layers.matrix_le_split, matrix_le_unsplit)', () => {
  const r = E.rng(5);
  for (let k = 0; k < 12; k++) {
    const par = { alpha: 2.2 + 6 * r(), cvF: 0.6 * r(), cvS: 0.6 * r(), shock: ['none', 'shared', 'band'][k % 3], disp: 4 * r(),
      cuts: [2 + 10 * r(), 30 + 100 * r()], spread: 1.5 * r(), nLevels: 3000 };
    const w = L.makeWorld(par), fl = L.floors(w, L.exact(w));
    fl.matrix.per.forEach((m, j) => {
      assert.ok(m <= fl.split.per[j] * (1 + 1e-9), `split, cohort ${j}, ${JSON.stringify(par)}`);
      assert.ok(m <= fl.unsplit.per[j] * (1 + 1e-9), `unsplit, cohort ${j}`);
      assert.ok(fl.bandMatrix.per[j] <= fl.bandSplit.per[j] * (1 + 1e-9), `bands, cohort ${j}`);
    });
  }
});

test('Split and unsplit have no fixed order (Layers.split_lt_unsplit_example, unsplit_lt_split_example)', () => {
  const ratio = (par) => { const w = L.makeWorld(Object.assign({ nLevels: 4000 }, par)), fl = L.floors(w, L.exact(w)); return fl.split.mean / fl.unsplit.mean; };
  assert.ok(ratio({}) < 1, 'default world (heavy tail): split wins');
  assert.ok(ratio({ alpha: 8, cuts: [3, 8], shock: 'shared', disp: 5 }) > 1, 'light tail, shared shock: unsplit wins');
});

test('Band-count check: correlated only under a shared shock (Finding 54)', () => {
  const r = E.rng(3);
  for (const [shock, corr] of [['none', false], ['band', false], ['shared', true]]) {
    const w = L.makeWorld({ shock, J: 200, alpha: 4, cuts: [5, 15] }), f = L.fit(L.draw(w, r).data);
    assert.equal(f.counts.uncorrelated, !corr, `${shock}: ${f.counts.pairs.map((q) => q.r.toFixed(3))}`);
    if (shock === 'band') f.counts.disp.forEach((d) => assert.ok(d > 1.8, `overdispersed band ${d}`));
  }
});

test('Fits: equal to the floor\'s form; own and pool are the ends; the fitted matrix beats pool and own in the default world', () => {
  const w = L.makeWorld({}), { data } = L.draw(w, E.rng(1)), f = L.fit(data);
  f.z.unsplit.forEach((z) => assert.ok(z >= 0 && z <= 1));
  f.z.split.forEach((zs) => zs.forEach((z) => assert.ok(z >= 0 && z <= 1)));
  const s = L.simulate(w, 60, 2);
  assert.ok(s.matrix.mse < s.pool.mse && s.matrix.mse < s.own.mse);
  assert.ok(s.split.mse < s.unsplit.mse, 'heavy tail: split beats unsplit (S93 on LGPIF, MAE)');
});

test('Every Lean name the card links is a proved declaration', () => {
  const proved = new Set(execFileSync('python3', [path.join(__dirname, '..', 'scripts', 'progress.py'), '--proved'], { encoding: 'utf8' }).split(/\s+/).filter(Boolean));
  for (const k in L.LEAN) assert.ok(proved.has('Credibility.' + L.LEAN[k]), L.LEAN[k]);
});
