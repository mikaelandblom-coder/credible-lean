// Tests for the current-year ultimate in app/monthly-ultimates.js (PLAN-ultimates U5, Monthly; derivation notes/current-year-ultimate.md):
// the data end k months into the year; target = the year's volume-weighted loss ratio; BLUP (conditional) against the unconditional
// predictor (earned months at their estimate, unearned months at the earlier years' season mean).
// Run: node --test app/monthly-current-year.test.js
'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const M = require('./monthly.js');
const MU = require('./monthly-ultimates.js');
const { close, sum } = require('./test-util.js');

const world = (p) => M.makeWorld(p || {});
const trueTab = (w) => ({ phi: w.truth.phi, A: w.truth.A, C: w.truth.C, s2: w.truth.s2 });
const dot = (a, b) => sum(a.map((x, i) => x * b[i]));

test('drawCurrentYear: the world\'s cells (same stream as drawCells), k earned months observed, target = Σ bᵤ X over the whole year', () => {
  const w = world({ J: 3 }), k = 4, pat = MU.monthlyPattern(6, 28), d = MU.drawCurrentYear(w, pat, M.rng(4), k), c = M.drawCells(w, M.rng(4), 12);
  assert.equal(d.T, 28); assert.equal(d.start, 24);
  for (let j = 0; j < 3; j++) {
    const all = c.data.X[j].concat(c.future[j]);
    assert.deepEqual(d.data.X[j], all.slice(0, 28)); assert.deepEqual(d.Xyear[j], all.slice(24));
    close(sum(d.b[j]), 1, 1e-12, 'b sums to 1');
    close(d.b[j][5], w.wFuture[j][5] / sum(w.wFuture[j]), 1e-12, 'b = volume share');
    close(d.target[j], dot(d.b[j], all.slice(24)), 1e-12, 'target');
    for (let t = 0; t < 28; t++) {
      close(d.full[j][t], d.data.X[j][t], 1e-9, 'fully developed = X');
      assert.equal(d.tris[j][t].filter((x) => x !== null).length, 28 - t);
    }
  }
  assert.throws(() => MU.drawCurrentYear(w, pat, M.rng(1), 0)); assert.throws(() => MU.drawCurrentYear(w, MU.monthlyPattern(6, 24), M.rng(1), 4));
});

test('yearMoments: with nothing of the year observed and flat weights it is Monthly.targetMoments, and yearBlup is Monthly.predictor', () => {
  const w = world({ J: 3 }), tab = trueTab(w), spec = { start: 24, b: w.wFuture.map(() => new Array(12).fill(1 / 12)), wTarget: w.wFuture };
  const a = MU.yearMoments(3, w.w, tab, spec), ref = M.targetMoments(3, w.w, tab, w.wFuture);
  for (let j = 0; j < 3; j++) { a.ell(j).forEach((x, p) => close(x, ref.ell(j)[p], 1e-12, `ℓ ${j},${p}`)); close(a.v(j), ref.v(j), 1e-12, 'v'); }
  const B = MU.yearBlup(a), P = M.predictor(3, 2, w.w, tab, w.wFuture);
  for (let j = 0; j < 3; j++) { B.weights[j].forEach((x, p) => close(x, P.weights[j][p], 1e-8, 'weights')); close(B.mse[j], P.mse[j], 1e-8, 'mse'); }
});

test('both predictors are unbiased under the cohort season (Xᵀd = x0); the unconditional one uses only own earned months and earlier years', () => {
  const w = world(), k = 5, Tn = 29, wObs = w.w.map((row, j) => row.concat(w.wFuture[j].slice(0, k)));
  const spec = { start: 24, b: MU.yearWeights(w.wFuture), wTarget: w.wFuture }, mom = MU.yearMoments(w.J, wObs, trueTab(w), spec);
  const dU = MU.unconditionalWeights(w.J, Tn, spec), B = MU.yearBlup(mom);
  const Xt = (d) => { const out = new Array(12 * w.J).fill(0); d.forEach((x, p) => { out[mom.cl(p)] += x; }); return out; };
  for (let j = 0; j < w.J; j++) {
    const x0 = mom.x0(j);
    Xt(dU[j]).forEach((x, c) => close(x, x0[c], 1e-12, `unconditional ${j},${c}`));
    Xt(B.weights[j]).forEach((x, c) => close(x, x0[c], 1e-9, `BLUP ${j},${c}`));
    dU[j].forEach((x, p) => {
      const i = Math.floor(p / Tn), t = p % Tn;
      if (i !== j) assert.equal(x, 0, 'other cohorts');
      else if (t >= 24) close(x, spec.b[j][t - 24], 1e-12, 'earned month at its own share');
      else if (t % 12 >= k) close(x, spec.b[j][t % 12] / 2, 1e-12, 'unearned month: mean of the two earlier years');
      else assert.equal(x, 0, 'earlier years of earned calendar months are not used');
    });
  }
});

test('the gap unconditional − BLUP is (dU − d*)ᵀK(dU − d*) ≥ 0 (Blup.predMse_eq_blup_add), on full and on CL-with-known-pattern data', () => {
  const w = world();
  for (const k of [1, 4, 11]) {
    const ex = MU.currentYearExact(w, k, 6);
    for (const part of ['full', 'knownPattern']) for (let j = 0; j < w.J; j++) assert.ok(ex[part].uncond[j] >= ex[part].blup[j] - 1e-12, `${k} ${part} ${j}`);
    assert.ok(ex.knownPattern.blupMean >= ex.full.blupMean, 'undeveloped data cost something');
  }
  const k = 4, Tn = 28, wObs = w.w.map((row, j) => row.concat(w.wFuture[j].slice(0, k)));
  const spec = { start: 24, b: MU.yearWeights(w.wFuture), wTarget: w.wFuture }, mom = MU.yearMoments(w.J, wObs, trueTab(w), spec);
  const dU = MU.unconditionalWeights(w.J, Tn, spec), B = MU.yearBlup(mom);
  for (let j = 0; j < w.J; j++) {
    const e = dU[j].map((x, p) => x - B.weights[j][p]), q = dot(e, mom.K.map((row) => dot(row, e)));
    close(M.predMse(mom, j, dU[j]) - B.mse[j], q, 1e-9, 'gap');
  }
  // More of the year earned: less to predict.
  const e1 = MU.currentYearExact(w, 1, 6), e11 = MU.currentYearExact(w, 11, 6);
  assert.ok(e11.full.blupMean < e1.full.blupMean && e11.full.uncondMean < e1.full.uncondMean);
});

test('the exact MSE matches the simulation (true tables, k = 4): full data, and CL ratios with the pattern known (error uncorrelated with X, variance s²(1−p)/(wp))', () => {
  const w = world(), k = 4, Tn = 28, theta = 6, pat = MU.monthlyPattern(theta, Tn), r = M.rng(21), ex = MU.currentYearExact(w, k, theta);
  const tab = trueTab(w), spec = { start: 24, b: MU.yearWeights(w.wFuture), wTarget: w.wFuture }, dU = MU.unconditionalWeights(w.J, Tn, spec);
  const wObs = w.w.map((row, j) => row.concat(w.wFuture[j].slice(0, k)));
  const Bf = MU.yearBlup(MU.yearMoments(w.J, wObs, tab, spec));
  const Bk = MU.yearBlup(MU.yearMoments(w.J, wObs.map((row) => row.map((x, t) => x * pat.P[Tn - 1 - t])), tab, spec));
  const se = { bf: 0, uf: 0, bk: 0, uk: 0 }, N = 500;
  for (let i = 0; i < N; i++) {
    const d = MU.drawCurrentYear(w, pat, r, k);
    const Xk = d.tris.map((tri, j) => tri.map((row, t) => row[Tn - 1 - t] / (d.data.w[j][t] * pat.P[Tn - 1 - t])));
    for (let j = 0; j < w.J; j++) {
      se.bf += (MU.applyWeights(Bf.weights[j], d.full) - d.target[j]) ** 2; se.uf += (MU.applyWeights(dU[j], d.full) - d.target[j]) ** 2;
      se.bk += (MU.applyWeights(Bk.weights[j], Xk) - d.target[j]) ** 2; se.uk += (MU.applyWeights(dU[j], Xk) - d.target[j]) ** 2;
    }
  }
  const sim = (x) => x / (N * w.J);
  const pairs = [['bf', ex.full.blupMean], ['uf', ex.full.uncondMean], ['bk', ex.knownPattern.blupMean], ['uk', ex.knownPattern.uncondMean]];
  for (const [key, e] of pairs) assert.ok(Math.abs(sim(se[key]) / e - 1) < 0.12, `${key}: simulated ${sim(se[key])} vs exact ${e}`);
});

test('fitCurrentYear: five finite predictions, no fallback on the default world; Σ and w·p̂ enter only the estimated BLUP', () => {
  const w = world(), k = 4, d = MU.drawCurrentYear(w, MU.monthlyPattern(6, 28), M.rng(6), k), est = MU.estimatedData(w, d);
  assert.equal(est.Sigma[0].length, 28);
  const f = MU.fitCurrentYear(w, d, est);
  for (const key of MU.CY_KEYS) { assert.equal(f[key].fallback, false, key); assert.equal(f[key].pred.length, w.J); assert.ok(f[key].pred.every(Number.isFinite), key); }
  assert.ok(f.asExact.pred.some((x, j) => Math.abs(x - f.estimated.pred[j]) > 1e-6), 'estimated differs from as exact');
});

test('everything developed (a very fast pattern): CL data = full data, so as exact, estimated and ideal predict alike', () => {
  const w = world(), d = MU.drawCurrentYear(w, MU.monthlyPattern(0.2, 28), M.rng(3), 4), est = MU.estimatedData(w, d), f = MU.fitCurrentYear(w, d, est);
  f.ideal.pred.forEach((x, j) => { close(f.asExact.pred[j], x, 0.01, `as exact ${j}`); close(f.estimated.pred[j], x, 0.01, `estimated ${j}`); close(f.uncond.pred[j], f.uncondIdeal.pred[j], 0.01, `unconditional ${j}`); });
});

test('collectYear / mergeYear / summarizeYear: chunks merge to the one-run sums; gaps are the differences of the MSEs', () => {
  const w = world({ J: 3 }), a = MU.collectYear(w, { n: 2, seed: 7, k: 3 }), b = MU.collectYear(w, { n: 1, seed: 8, k: 3 }), m = MU.mergeYear([a, b]);
  assert.equal(m.n, 3);
  for (const key of MU.CY_KEYS) close(m.se[key], a.se[key] + b.se[key], 1e-12, key);
  const s = MU.summarizeYear(w, m);
  close(s.gap.estimated, s.uncond - s.estimated, 1e-12, 'gap'); close(s.gap.ideal, s.uncondIdeal - s.ideal, 1e-12, 'gap ideal');
  assert.ok(s.maturityEarned > 0 && s.maturityEarned < 1);
  assert.ok(s.gap.exactFull >= 0 && s.gap.exactKnownPattern >= 0);
});

// ---------------------------------------------------------------- S141: BLUP with φ̂ from the index, and the middle predictor

test('middleWeights: unbiased (Xᵀd = x0); unearned months exactly as the unconditional predictor; cells of unearned calendar months in the earlier years only that way', () => {
  const w = world(), k = 5, Tn = 29, wObs = w.w.map((row, j) => row.concat(w.wFuture[j].slice(0, k)));
  const spec = { start: 24, b: MU.yearWeights(w.wFuture), wTarget: w.wFuture }, mom = MU.yearMoments(w.J, wObs, trueTab(w), spec);
  const dU = MU.unconditionalWeights(w.J, Tn, spec), dM = MU.middleWeights(w.J, Tn, spec, trueTab(w), wObs.map((row) => row.map((x) => x * 0.7)), null, dU);
  const Xt = (d) => { const out = new Array(12 * w.J).fill(0); d.forEach((x, p) => { out[mom.cl(p)] += x; }); return out; };
  for (let j = 0; j < w.J; j++) {
    const x0 = mom.x0(j);
    Xt(dM[j]).forEach((x, c) => close(x, x0[c], 1e-10, `middle ${j},${c}`));
    dM[j].forEach((x, p) => { if (p % Tn % 12 >= k) assert.equal(x, dU[j][p], 'unearned calendar months: the season-mean weights'); });
  }
});

test('middle: on fully developed data it is the unconditional predictor (an exact observation is not shrunk); BLUP ≤ middle always; with the pattern known it sits between', () => {
  const w = world();
  for (const k of [1, 4, 8, 11]) {
    const ex = MU.currentYearExact(w, k, 6);
    ex.full.middle.forEach((x, j) => close(x, ex.full.uncond[j], 1e-9, `full ${k} ${j}`));
    for (const part of ['full', 'knownPattern']) for (let j = 0; j < w.J; j++) assert.ok(ex[part].middle[j] >= ex[part].blup[j] - 1e-12, `${part} ${k} ${j}`);
    assert.ok(ex.knownPattern.middleMean < ex.knownPattern.uncondMean, `shrinking the young earned months helps (k = ${k})`);
  }
});

test('middle = BLUP when there is nothing for φ to do (φ = 0, flat volumes, earlier years fully developed): the working covariance is the true one', () => {
  const w = world({ J: 3, phi: 0, volume: 'flat' }), k = 4, Tn = 28;
  const wObs = w.w.map((row, j) => row.concat(w.wFuture[j].slice(0, k)).map((x, t) => (t >= 24 ? 0.5 * x : x)));
  const spec = { start: 24, b: MU.yearWeights(w.wFuture), wTarget: w.wFuture }, dU = MU.unconditionalWeights(w.J, Tn, spec);
  const B = MU.yearBlup(MU.yearMoments(w.J, wObs, trueTab(w), spec)), dM = MU.middleWeights(w.J, Tn, spec, trueTab(w), wObs, null, dU);
  for (let j = 0; j < w.J; j++) dM[j].forEach((x, p) => close(x, B.weights[j][p], 1e-8, `weights ${j},${p}`));
});

test('the exact MSE of the middle predictor matches the simulation (true tables, k = 4, CL ratios with the pattern known)', () => {
  const w = world(), k = 4, Tn = 28, theta = 6, pat = MU.monthlyPattern(theta, Tn), r = M.rng(33), ex = MU.currentYearExact(w, k, theta);
  const spec = { start: 24, b: MU.yearWeights(w.wFuture), wTarget: w.wFuture }, dU = MU.unconditionalWeights(w.J, Tn, spec);
  const wObs = w.w.map((row, j) => row.concat(w.wFuture[j].slice(0, k)).map((x, t) => x * pat.P[Tn - 1 - t]));
  const dM = MU.middleWeights(w.J, Tn, spec, trueTab(w), wObs, null, dU);
  let se = 0; const N = 500;
  for (let i = 0; i < N; i++) {
    const d = MU.drawCurrentYear(w, pat, r, k), Xk = d.tris.map((tri, j) => tri.map((row, t) => row[Tn - 1 - t] / (d.data.w[j][t] * pat.P[Tn - 1 - t])));
    for (let j = 0; j < w.J; j++) se += (MU.applyWeights(dM[j], Xk) - d.target[j]) ** 2;
  }
  assert.ok(Math.abs(se / (N * w.J) / ex.knownPattern.middleMean - 1) < 0.12, `simulated ${se / (N * w.J)} vs exact ${ex.knownPattern.middleMean}`);
});

test('drawCurrentYear in a world with an index: the world\'s cells and index (same stream as drawCells), index kept in data; none without', () => {
  const w = world({ J: 3, indexYears: 5 }), d = MU.drawCurrentYear(w, MU.monthlyPattern(6, 28), M.rng(4), 4), c = M.drawCells(w, M.rng(4), 12);
  assert.deepEqual(d.data.index, c.data.index); assert.equal(d.data.index.length, 12 * 5 + 24);
  d.data.X.forEach((row, j) => assert.deepEqual(row, c.data.X[j].concat(c.future[j]).slice(0, 28)));
  assert.equal(MU.drawCurrentYear(world(), MU.monthlyPattern(6, 28), M.rng(4), 4).data.index, undefined);
});

test('fitCurrentYear: seven predictions; φ̂ of estimatedIndex is the index fit; without an index it is the estimated prediction (flagged); the old five do not depend on the index', () => {
  const w = world({ indexYears: 5 }), k = 4, pat = MU.monthlyPattern(6, 28), d = MU.drawCurrentYear(w, pat, M.rng(6), k), est = MU.estimatedData(w, d), f = MU.fitCurrentYear(w, d, est);
  for (const key of MU.CY_ALL) { assert.equal(f[key].fallback, false, key); assert.ok(f[key].pred.every(Number.isFinite), key); }
  close(f.estimatedIndex.phi, M.fit({ J: w.J, Y: w.Y, w: d.data.w.map((row, j) => row.map((v, t) => v * est.p[j][t])), X: est.X, index: d.data.index }, { phiMethod: 'index', psd: true }).phi, 1e-12, 'φ̂ index');
  assert.ok(f.estimatedIndex.phi !== f.estimated.phi);
  const g = MU.fitCurrentYear(w, Object.assign({}, d, { data: { J: d.data.J, Y: d.data.Y, w: d.data.w, X: d.data.X } }), est);
  for (const key of MU.CY_KEYS.concat(['middle'])) f[key].pred.forEach((x, j) => close(x, g[key].pred[j], 1e-12, `${key} ${j}`));
  assert.equal(g.estimatedIndex.noIndex, true); g.estimatedIndex.pred.forEach((x, j) => close(x, g.estimated.pred[j], 1e-12, 'no index'));
});

test('collectYear / summarizeYear carry the two new predictors; the exact gap of the middle one is below the BLUP\'s', () => {
  const w = world({ J: 3, indexYears: 4 }), a = MU.collectYear(w, { n: 2, seed: 7, k: 3, phiMethod: 'profile' }), b = MU.collectYear(w, { n: 1, seed: 8, k: 3 }), m = MU.mergeYear([a, b]);
  for (const key of MU.CY_EXTRA) { close(m.se[key], a.se[key] + b.se[key], 1e-12, key); assert.ok(m.se[key] > 0); }
  const s = MU.summarizeYear(w, m);
  close(s.gap.middle, s.uncond - s.middle, 1e-12, 'gap middle'); close(s.gap.estimatedIndex, s.uncond - s.estimatedIndex, 1e-12, 'gap index');
  assert.ok(s.gap.exactMiddleKnownPattern <= s.gap.exactKnownPattern + 1e-12 && s.gap.exactMiddleFull >= -1e-12);
});

test('currentYearBF (Finding 113): the BLUP is reported + level exactly; plain BF from earlier years loses a non-negative excess; equals the exact BLUP MSE', () => {
  const w = world({ J: 3 }), theta = 6;
  for (const k of [2, 5, 9]) {
    const Tn = 24 + k, pat = MU.monthlyPattern(theta, Tn), r = MU.currentYearBF(w, k, theta);
    const wObs = w.w.map((row, j) => row.concat(w.wFuture[j].slice(0, k)).map((x, t) => (t >= 24 ? x * pat.P[Tn - 1 - t] : x)));
    const spec = { start: 24, b: MU.yearWeights(w.wFuture), wTarget: w.wFuture }, B = MU.yearBlup(MU.yearMoments(w.J, wObs, trueTab(w), spec));
    r.rows.forEach((row, j) => {
      row.rep.forEach((x, p) => close(x + row.level[p], B.weights[j][p], 1e-8, `k ${k} cohort ${j} cell ${p}: BLUP = reported + level`));
      close(row.blup, B.mse[j], 1e-9, 'blup MSE');
      assert.ok(row.excess >= -1e-12, `excess ≥ 0 (k ${k}, ${j})`);
      assert.ok(row.P > 0 && row.P < 1);
    });
    assert.ok(r.excess > 0, `plain BF is strictly worse (k ${k})`);
  }
});
