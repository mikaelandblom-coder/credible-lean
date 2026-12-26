// app/engine.js: plug-in bias of the fits and the balance switch (Finding 35, 46; S63, S76).
// Part of the engine's tests (see engine.test.js). Run: node --test app/engine-balance.test.js
'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const E = require('./engine.js');
const { close, sum } = require('./test-util.js');

// Monte Carlo runs shared by several tests (simulate's draws depend on the seed, not on the models listed).
const simCache = new Map();
const sim = (params, ids, n, seed, factor = 1, opts) => {
  const key = JSON.stringify([params, ids, n, seed, factor, opts]);
  if (!simCache.has(key)) simCache.set(key, E.simulate(E.makeWorld(params), ids, n, seed, factor, opts));
  return simCache.get(key);
};
test('Excess over the oracle BLUP splits into E B² + 2E[AB] (Core.Target.integral_sq_plugIn); the cross term is 0 under normal noise (plugIn_mse_of_normal), not in the gamma world', () => {
  for (const [p, seed] of [[{}, 7], [{ normal: true }, 1], [{ rho: 0.6, normal: true }, 2], [{ T: 4, levelShape: 1, noiseShape: 1 }, 7]]) {
    const res = sim(p, ['blup', 'bs'], 3000, seed);
    for (const id of ['blup', 'bs']) {
      const s = res[id].split;
      close(res[id].mse - res.floorBlup.mse, s.b2 + s.cross, 1e-10, `identity ${id} ${JSON.stringify(p)}`);
      assert.ok(s.b2 > 0);
    }
    const s = res.blup.split;
    if (p.normal) {
      assert.ok(Math.abs(s.cross) < 4 * s.crossSe, `normal: cross ${s.cross} ± ${s.crossSe}`);
      assert.ok(Math.abs(s.cross) < 0.15 * s.b2, `normal: cross ${s.cross} small against E B² ${s.b2}`);
    } else {
      assert.ok(s.cross < -4 * s.crossSe, `gamma: cross ${s.cross} ± ${s.crossSe} clearly negative`);
    }
  }
  // The normal switch draws normal levels: no skew in the level draws.
  const r = E.rng(3), wn = E.makeWorld({ normal: true, J: 3 }), lv = [];
  for (let k = 0; k < 4000; k++) lv.push(...E.draw(wn, r).levels);
  const m = lv.reduce((a, x) => a + x, 0) / lv.length, sd = Math.sqrt(lv.reduce((a, x) => a + (x - m) ** 2, 0) / lv.length);
  const skew = lv.reduce((a, x) => a + ((x - m) / sd) ** 3, 0) / lv.length;
  assert.ok(Math.abs(skew) < 0.1, `skew ${skew}`);
});
test('Plug-in bias: the BLUP on corrBS K̂ is even and translation invariant, so unbiased under normal noise (blup_plugIn_unbiased_of_symmetric); under gamma noise it prices low, BS and the oracle do not', () => {
  // Hypotheses of the theorem: data X → c + X shifts every rate by c; X → −X flips them (K̂ even).
  const world = E.makeWorld({ rho: 0.4, noiseSpread: 1 }), { data } = E.draw(world, E.rng(8)), f = E.fitBLUP(data);
  const shift = E.fitBLUP({ w: data.w, X: data.X.map((row) => row.map((x) => x + 0.37)) });
  const flip = E.fitBLUP({ w: data.w, X: data.X.map((row) => row.map((x) => -x)) });
  f.rates.forEach((x, j) => { close(shift.rates[j], x + 0.37, 1e-10, `shift ${j}`); close(flip.rates[j], -x, 1e-10, `flip ${j}`); });
  // The normal and gamma worlds are the excess-split test's runs (same seeds, shared).
  for (const [p, seed] of [[{ normal: true }, 1], [{ normal: true, T: 4, rho: 0.6 }, 6], [{ T: 4, levelShape: 1, noiseShape: 1 }, 7]]) {
    const res = sim(p, ['blup', 'bs'], 3000, seed), b = res.blup.bias;
    for (const id of ['floorBlup', 'bs']) assert.ok(Math.abs(res[id].bias.mean) < 4 * res[id].bias.se, `${id} unbiased ${JSON.stringify(p)}`);
    if (p.normal) b.region.forEach((m, j) => assert.ok(Math.abs(m) < 4 * b.regionSe[j], `normal: region ${j} ${m} ± ${b.regionSe[j]}`));
    else assert.ok(b.mean < -5 * b.se, `gamma: ${b.mean} ± ${b.se} clearly negative`);   // −7 SE; −33 SE with own-data Wⱼ (S92)
  }
});
// The gamma world of Finding 35, one run shared by the next two tests.
const GAMMA4 = { T: 4, levelShape: 1, noiseShape: 1 }, SIM_IDS = ['blup', 'blupPool', 'bs', 'own'], SIM_BAL = ['blup', 'vc'];
test('Finding 35 remedies: BLUP balanced by a common shift (exact exposure balance, linear weights summing to 1) and BLUP with a pooled σ̂²; both remove the under-pricing without correlation', () => {
  const world = E.makeWorld({ rho: 0.4, noiseSpread: 1 }), { data } = E.draw(world, E.rng(9));
  // The common shift itself (exact balance, weights summing to 1, exact MSE) is the balance-switch test's.
  const pooled = E.vcEstimate(data, { pooled: true });
  pooled.s2.forEach((x) => close(x, pooled.pooled, 1e-12, 'one σ̃²'));
  const res = sim(GAMMA4, SIM_IDS, 2000, 21), rb = sim(GAMMA4, SIM_BAL, 2000, 21, 1, { balance: true });
  assert.ok(res.blup.bias.mean < -5 * res.blup.bias.se, 'BLUP prices low');   // −6.5 SE; −26 SE with own-data Wⱼ (S92)
  assert.ok(Math.abs(res.blupPool.bias.mean) < 4 * res.blupPool.bias.se, `pooled unbiased: ${res.blupPool.bias.mean}`);
  assert.ok(Math.abs(rb.blup.bias.mean) < 4 * rb.blup.bias.se, `balanced unbiased: ${rb.blup.bias.mean}`);
  // Accuracy: with own-data Wⱼ both remedies were also more accurate here; with the volume-aware Wⱼ (S92) the BLUP's
  // bias is a quarter of that and it is the more accurate of the three (MSE 5.63e-3 against pooled 5.87e-3).
  assert.ok(res.blup.mse < res.blupPool.mse, 'BLUP more accurate than the pooled BLUP (S92)');
  close(rb.blup.raw.mse, res.blup.mse, 1e-12, 'raw MSE is the unbalanced fit');
});
test('Σcov(d̂ᵢ, μ̂ᵢ) over draws equals the simulated bias (Core.Estimates.integral_randomLin_sub); exactly 0 at the portfolio level for balanced fits (integral_portfolio_sub_of_balanced)', () => {
  const res = sim(GAMMA4, SIM_IDS, 2000, 21), rb = sim(GAMMA4, SIM_BAL, 2000, 21, 1, { balance: true });
  const c = res.blup.covDiag;
  assert.ok(Math.abs(c.ownW + c.otherW - res.blup.bias.mean) < 4 * res.blup.bias.se, `sum ${c.ownW + c.otherW} vs bias ${res.blup.bias.mean}`);
  assert.ok(c.otherW < -5 * res.blup.bias.se, 'the portfolio weights carry most of it');   // −7 SE; −18 SE with own-data Wⱼ (S92)
  for (const d of [res.bs.covDiag, rb.blup.covDiag, rb.vc.covDiag]) assert.ok(Math.abs(d.ownW + d.otherW) < 1e-12, `balanced: ${d.ownW + d.otherW}`);
  assert.equal(res.own.covDiag, undefined, 'own: no z, b, weights');
  const f = E.fitBLUP(E.draw(E.makeWorld({}), E.rng(2)).data);
  E.weightsOf(f).forEach((d) => close(sum(d), 1, 1e-12, 'weights sum to 1'));
});
test('Balance switch: any fit shifted by one D is exposure-balanced, linear weights still sum to 1, plug-in MSE exact; already balanced models untouched; recipe gets the step', () => {
  const world = E.makeWorld({ rho: 0.5, noiseSpread: 1 }), { data } = E.draw(world, E.rng(12)), wt = data.w.map(sum), m = E.cohortMeans(data).m;
  for (const id of Object.keys(E.MODELS)) {
    const raw = E.MODELS[id].fit(data), f = E.fitWith(id, data, { balance: true });
    close(sum(wt.map((x, j) => x * f.rates[j])), sum(wt.map((x, j) => x * m[j])), 1e-10, `${id} balanced`);
    if (E.MODELS[id].balanced) { assert.deepEqual(f.rates, raw.rates, `${id} left alone`); assert.ok(!f.balanced); assert.equal(E.recipeSteps(id, { balance: true }), E.RECIPES[id].steps); continue; }
    f.rates.forEach((x, j) => close(x, raw.rates[j] + f.shift, 1e-12, `${id} common shift`));
    assert.ok(!f.flags.offBalance && !f.warnings.concat(f.notes).some((t) => /off-balance/.test(t)), `${id}: no off-balance message`);
    if (f.weights) f.weights.forEach((d, j) => { close(sum(d), 1, 1e-12, `${id} sum`); close(sum(d.map((x, i) => x * m[i])), f.rates[j], 1e-10, `${id} linear`);
      if (raw.K) close(f.levelMSE[j], E.linMse(raw.K, raw.tau2, j, d), 1e-12, `${id} MSE`); });
    const names = f.steps.map((x) => x.name), rs = E.recipeSteps(id, { balance: true, branch: raw.branch }).map((x) => x.name);
    assert.equal(names[names.length - 1], 'balance');
    assert.deepEqual(rs.filter((x) => x !== 'premium').sort(), names.slice().sort(), `${id}: recipe steps`);
    assert.ok(E.recipeText(id, { balance: true }).includes(E.F.balance));
  }
});
test('Balance to the cross-fitted level (Finding 35, S63; Core.Estimates.integral_crossFit_sub): exact level, common shift, fallback, unbiased and cheaper than exposure balance under correlation', () => {
  const world = E.makeWorld({ rho: 0.6, T: 5 }), { data } = E.draw(world, E.rng(5)), wt = data.w.map(sum), wall = sum(wt);
  const cf = E.crossFitLevel(data);
  close(sum(cf.cbar), 1, 1e-12, 'c̄ sums to 1');
  close(sum(cf.pi), 1, 1e-12, 'year shares');
  const shifted = { w: data.w, X: data.X.map((row) => row.map((x) => x + 0.3)) };
  close(E.crossFitLevel(shifted).level, cf.level + 0.3, 1e-10, 'translation equivariant');
  for (const id of Object.keys(E.MODELS)) {
    const raw = E.MODELS[id].fit(data), f = E.fitWith(id, data, { balance: 'crossFit' });
    if (E.MODELS[id].balanced) { assert.deepEqual(f.rates, raw.rates, `${id} left alone`); continue; }
    close(sum(wt.map((x, j) => x * f.rates[j])) / wall, cf.level, 1e-10, `${id} at the cross-fitted level`);
    f.rates.forEach((x, j) => close(x, raw.rates[j] + f.shift, 1e-12, `${id} common shift`));
    assert.equal(f.balanceTarget, 'crossFit');
    if (f.weights) f.weights.forEach((d) => close(sum(d), 1, 1e-12, `${id} weights sum to 1`));
    assert.equal(f.steps[f.steps.length - 1].lean, E.BALANCE_CF_STEP.lean);
  }
  assert.ok(E.recipeSteps('blup', { balance: 'crossFit' }).some((s) => s === E.BALANCE_CF_STEP), 'recipe step');
  const odd = { w: data.w.map((row, i) => (i === 0 ? row.map((x, t) => x * (1 + 0.1 * t)) : row)), X: data.X };
  assert.ok(E.crossFitLevel(odd) !== null, 'year shares differ: still a cross-fitted level (common πₛ, BalanceCost.balance_cost_cellLin)');
  const short = { w: data.w.map((row) => row.slice(0, 2)), X: data.X.map((row) => row.slice(0, 2)) };
  assert.equal(E.crossFitLevel(short), null, 'T < 3: no cross-fitted level');
  const fb = E.fitWith('blup', short, { balance: 'crossFit' }), m = E.cohortMeans(short).m, wo = short.w.map(sum);
  assert.equal(fb.balanceTarget, 'exposure');
  close(sum(wo.map((x, j) => x * fb.rates[j])), sum(wo.map((x, j) => x * m[j])), 1e-10, 'fallback: exposure balance');
  // "Always" (the bias-aware variant): every draw at the cross-fitted level, also where the cost rule would leave it.
  const ws = E.makeWorld({ noiseSpread: 2, T: 5 }), rs = E.rng(11);
  let left = 0;
  for (let k = 0; k < 20; k++) {
    const d = E.draw(ws, rs).data, w2 = d.w.map(sum), f2 = E.fitWith('blup', d, { balance: 'crossFit' });
    close(sum(f2.rates.map((x, j) => w2[j] * x)) / sum(w2), E.crossFitLevel(d).level, 1e-10, 'portfolio level = cross-fitted level');
    if (!E.balanceAuto(E.fitBLUP(d), d).balanceAuto.on) left++;
  }
  assert.ok(left > 0, 'some draws the rule would leave unbalanced');
  const n = 1200, raw = E.simulate(world, ['blup'], n, 31), ex = E.simulate(world, ['blup'], n, 31, 1, { balance: true }), c = E.simulate(world, ['blup'], n, 31, 1, { balance: 'crossFit' });
  assert.ok(raw.blup.bias.mean < -4 * raw.blup.bias.se, `unbalanced prices low: ${raw.blup.bias.mean}`);
  assert.ok(Math.abs(c.blup.bias.mean) < 4 * c.blup.bias.se, `cross-fitted unbiased: ${c.blup.bias.mean} ± ${c.blup.bias.se}`);
  assert.ok(c.blup.mse < ex.blup.mse, `cheaper than exposure balance: ${c.blup.mse} vs ${ex.blup.mse}`);
  assert.equal(c.blup.covDiag, undefined, 'first-order weights: no covariance diagnosis');
});
test('Balance when it pays (Finding 46, S76; BalanceCost.balance_cost_portLin): the plug-in cost decides, the readout is the gap to the cross-fitted level, and the rule beats always balancing with unequal noise', () => {
  const world = E.makeWorld({ rho: 0.3, T: 5, noiseSpread: 2 }), { data } = E.draw(world, E.rng(3)), wt = data.w.map(sum), wall = sum(wt);
  const cf = E.crossFitLevel(data);
  for (const id of ['vc', 'blup', 'bs']) {
    const raw = E.MODELS[id].fit(data), f = E.fitWith(id, data, { balance: 'auto' });
    if (E.MODELS[id].balanced) { assert.deepEqual(f.rates, raw.rates, `${id} left alone`); continue; }
    const b = f.balanceAuto;
    assert.ok(b && b.available, `${id} rule available`);
    assert.equal(b.on, b.cost < 0, `${id} balanced iff the cost is negative`);
    close(b.errTarget ** 2 - b.errFit ** 2, b.cost, 1e-12, `${id} cost = target error² − own error²`);
    close(b.D, cf.level - sum(wt.map((x, j) => x * raw.rates[j])) / wall, 1e-12, `${id} readout: gap to the cross-fitted level`);
    const want = b.on ? cf.level : sum(wt.map((x, j) => x * raw.rates[j])) / wall;
    close(sum(wt.map((x, j) => x * f.rates[j])) / wall, want, 1e-10, `${id} portfolio level as chosen`);
    assert.equal(f.steps[f.steps.length - 1].lean, E.BALANCE_AUTO_STEP.lean);
  }
  assert.ok(E.recipeSteps('vc', { balance: 'auto' }).some((s) => s === E.BALANCE_AUTO_STEP), 'recipe step');
  const n = 300, auto = E.simulate(world, ['vc'], n, 11, 1, { balance: 'auto' }), on = E.simulate(world, ['vc'], n, 11, 1, { balance: 'crossFit' });
  assert.ok(auto.vc.mse < on.vc.mse, `auto cheaper than always on: ${auto.vc.mse} vs ${on.vc.mse}`);
  assert.ok(auto.vc.balancedShare < 0.2, `rarely balanced with σⱼ spread 2: ${auto.vc.balancedShare}`);
  assert.ok(auto.vc.raw && auto.vc.raw.bias, 'unbalanced bias reported');
});
test('Balance priced on the yearly cells (BalanceCost.integral_sq_cellLin_sub, balance_cost_cellLin): on one volume shape the fit’s own price equals its price on K̂; with volumes that vary by year the cross-fitted balance is unbiased (integral_crossFit_sub needs no shape)', () => {
  const world = E.makeWorld({ rho: 0.5 }), { data } = E.draw(world, E.rng(4)), f = E.fitVC(data), info = E.balanceAuto(f, data).balanceAuto;
  const wt = data.w.map(sum), wall = sum(wt), u = wt.map((x) => x / wall), J = u.length, K = f.K, t2 = f.tau2;
  const c = new Array(J).fill(0);
  E.weightsOf(f).forEach((d, j) => d.forEach((x, i) => { c[i] += u[j] * x; }));
  let q = 0;
  for (let i = 0; i < J; i++) for (let k = 0; k < J; k++) q += c[i] * K[i][k] * c[k];
  const mseK = q - 2 * t2 * sum(c.map((x, i) => x * u[i])) + t2 * sum(u.map((x) => x * x));
  assert.ok(Math.abs(info.portMse - mseK) < 1e-12 * mseK, `cell price ${info.portMse} = K̂ price ${mseK}`);
  const vw = E.makeWorld({ rho: 0.5, volNoise: 0.2, volTrend: 0.05 }), n = 1500;
  const raw = E.simulate(vw, ['blup'], n, 21), cf = E.simulate(vw, ['blup'], n, 21, 1, { balance: 'crossFit' });
  assert.ok(raw.blup.bias.mean < -3 * raw.blup.bias.se, `unbalanced prices low with varying volumes: ${raw.blup.bias.mean} ± ${raw.blup.bias.se}`);
  assert.ok(Math.abs(cf.blup.bias.mean) < 4 * cf.blup.bias.se, `cross-fitted unbiased with varying volumes: ${cf.blup.bias.mean} ± ${cf.blup.bias.se}`);
});

test('the off-balance note without a fitted correlation gives the shortfall and E.keepTotal removes it (Finding 198)', () => {
  let low = 0, corr = 0;
  for (let seed = 1; seed <= 300; seed++) {
    const r = E.rng(seed), rho = seed % 2 ? 0 : 0.6, { data } = E.draw(E.makeWorld({ rho }), r), f = E.fitVC(data);
    const wt = data.w.map((x) => x.reduce((a, b) => a + b, 0)), tot = (x) => wt.reduce((s, w, j) => s + w * x[j], 0), gap = 1 - tot(f.rates) / tot(f.means);
    const note = f.notes.concat(f.warnings).filter((t) => /off-balance/.test(t));
    assert.equal(note.length, Math.abs(gap) > 0.01 ? 1 : 0);
    if (!note.length) continue;
    if (f.rho > 0) { corr++; assert.ok(!/keepTotal/.test(note[0]), 'with a correlation balance can cost, so no advice to balance'); continue; }
    low++;
    assert.ok(note[0].includes(`${Math.abs(100 * gap).toFixed(1)}% ${gap > 0 ? 'below' : 'above'} own experience`) && /keepTotal/.test(note[0]) && !/more error/.test(note[0]));
    const k = E.keepTotal(f, data);
    assert.ok(Math.abs(tot(k.rates) / tot(f.means) - 1) < 1e-9 && !k.notes.some((t) => /off-balance/.test(t)));
  }
  assert.ok(low > 0 && corr > 0, `both cases seen: ${low}, ${corr}`);
});
