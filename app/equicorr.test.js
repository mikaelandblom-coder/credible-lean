// The one-correlation BLUP as three means (Handbook res:blup_equicorr, EquicorrModel.lean) and the
// noise of a total over regions (Finding 67, TotalRisk.lean).
'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const E = require('./engine.js');
const { close, sum } = require('./test-util.js');

const worlds = [
  { rho: 0.5, spread: 1, noiseSpread: 1 },
  { rho: 0.3, spread: 0.5, J: 12, T: 6 },
  { rho: 0.7, spread: 1.5, noiseSpread: 0.5, J: 5, T: 4 },
];

test('Stable volume shares: the three-term weights are blupWeight on corrBS’s K̂ (Model.blupWeight_of_stable)', () => {
  let checked = 0;
  for (const [k, p] of worlds.entries()) {
    const world = E.makeWorld(p), r = E.rng(100 + k);
    for (let rep = 0; rep < 20; rep++) {
      const { data } = E.draw(world, r), tm = E.blupThreeMeans(data);
      assert.ok(tm.drift < 1e-12, 'the default world has stable shares wⱼₜ = aⱼgₜ');
      tm.weights.forEach((w, j) => {
        close(sum(w), 1, 1e-12, 'weights sum to 1');
        w.forEach((x, i) => close(x, tm.exact[j][i], 1e-9, `world ${k}, region ${j}, weight ${i}`));
        close(tm.rates[j], sum(tm.exact[j].map((x, i) => x * tm.means[i])), 1e-9, 'rate');
        close(tm.z[j] + tm.y[j] + tm.rest[j], 1, 1e-12, 'z + y + rest = 1');
        if (tm.tau2 > 0 && tm.rho > 0) assert.ok(tm.y[j] < 0, 'y < 0 under ρ̂ > 0');
      });
      checked++;
    }
  }
  assert.ok(checked === 60);
});

test('Own zⱼ is at least Bühlmann–Straub’s z on the same parameters: the shared noise ρ̂sⱼ² is not held against it', () => {
  const world = E.makeWorld({ rho: 0.5, spread: 1 }), r = E.rng(5);
  for (let rep = 0; rep < 20; rep++) {
    const tm = E.blupThreeMeans(E.draw(world, r).data);
    tm.z.forEach((z, j) => close(z, tm.tau2 / (tm.tau2 + (1 - tm.rho) * tm.s[j] ** 2), 1e-12, 'zⱼ = τ̂²/dⱼ'));
    tm.z.forEach((z, j) => assert.ok(z >= tm.tau2 / (tm.tau2 + tm.s[j] ** 2) - 1e-12, 'zⱼ ≥ τ̂²/(τ̂² + sⱼ²)'));
  }
});

test('Equal volumes and variances: μ̂ˢ is the GLS mean and the BLUP is the blend (Core.blupWeight_equicorr_const)', () => {
  const T = 5, J = 4, r = E.rng(9), w = Array.from({ length: J }, () => new Array(T).fill(100));
  const X = w.map((row) => row.map(() => 1 + 0.2 * r.normal()));
  const tm = E.blupThreeMeans({ w, X }, { pooled: true });
  tm.ws.forEach((x, i) => close(x, tm.b[i], 1e-12, 'μ̂ˢ weights = GLS weights'));
  tm.y.forEach((y, j) => close(tm.rates[j], tm.z[j] * tm.means[j] + (1 - tm.z[j]) * tm.muGls, 1e-12, 'blend'));
});

test('Drifting volume shares: report the gap of the three-term weights to blupWeight (stable-share approximation)', () => {
  const lines = [];
  for (const vol of [0.05, 0.2, 0.5]) {
    const world = E.makeWorld({ rho: 0.5, spread: 1, noiseSpread: 1, volNoise: vol, volTrend: vol / 2 }), r = E.rng(21);
    let gap = 0, rateGap = 0, drift = 0, n = 0;
    for (let rep = 0; rep < 40; rep++) {
      const tm = E.blupThreeMeans(E.draw(world, r).data);
      assert.ok(tm.drift > 0, 'shares drift');
      tm.weights.forEach((w) => close(sum(w), 1, 1e-12, 'still unbiased: weights sum to 1'));
      gap = Math.max(gap, ...tm.gap); rateGap = Math.max(rateGap, ...tm.rateGap.map(Math.abs)); drift += tm.drift; n++;
    }
    assert.ok(Number.isFinite(gap) && gap < 0.5, `gap ${gap} stays moderate`);
    lines.push(`volNoise ${vol}: mean share drift ${(drift / n).toFixed(3)}, max weight gap ${gap.toExponential(2)}, max rate gap ${rateGap.toExponential(2)}`);
  }
  console.log('  three means vs blupWeight(K̂) under drifting shares:\n  ' + lines.join('\n  '));
});

test('Total over regions (Finding 67): ratio = 1 + ρ̂(n_eff − 1) for stable shares, at most that when they drift', () => {
  for (const [p, stable] of [[{ rho: 0.4, spread: 1 }, true], [{ rho: 0.4, spread: 1, volNoise: 0.3, volTrend: 0.1 }, false]]) {
    const world = E.makeWorld(p), r = E.rng(3);
    for (let rep = 0; rep < 20; rep++) {
      const tn = E.totalNoise(E.draw(world, r).data);
      assert.ok(tn.nEff >= 1 - 1e-12 && tn.nEff <= world.J + 1e-9, 'n_eff ∈ [1, J]');
      if (stable) close(tn.ratio, tn.equi, 1e-9, 'equality'); else assert.ok(tn.ratio <= tn.equi + 1e-12, `${tn.ratio} ≤ ${tn.equi}`);
      if (tn.rho > 0) assert.ok(tn.ratio > 1, 'positive correlation adds up');
    }
  }
});

test('Balance shift (Finding 16): on K̂ the bound is 0 for the BLUP and the blend’s price against it for corrBS', () => {
  const world = E.makeWorld({ rho: 0.5, spread: 1, noiseSpread: 1 }), { data } = E.draw(world, E.rng(4));
  const b = E.balanceFit(E.fitBLUP(data), data), v = E.balanceFit(E.fitVC(data), data);
  if (E.fitVC(data).tau2 > 0) {
    close(b.shiftBound, 0, 1e-9, 'BLUP: the shift is the best balanced correction');
    assert.ok(v.shiftBound >= 0, 'blend: a price ≥ 0');
    assert.ok(/commonShift_le_add_blendPrice/.test(v.steps[v.steps.length - 1].note));
  }
});
