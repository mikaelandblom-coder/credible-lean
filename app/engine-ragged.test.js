// Unequal history lengths and group sizes in the app's world and fits (studies/PLAN.md §7, step 4).
// Unobserved cells have volume 0 (Unequal.lean: obs j ⊆ T); every estimator reads "observed" as w > 0.
// Run: node --test app/engine-ragged.test.js
'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const E = require('./engine.js');
const { close, sum } = require('./test-util.js');

const RAGGED = { J: 6, T: 8, minT: 4, rho: 0.5, noiseSpread: 1 };

test('World: histories from minT to T, early cells unobserved (w = 0, X = 0), lengths not tied to volume', () => {
  const world = E.makeWorld(RAGGED), { T } = world, n = E.histLen(world).n;
  assert.deepEqual(world.truth.start, [0, 4, 3, 1, 0, 4]);
  assert.deepEqual(n, [8, 4, 5, 7, 8, 4]);
  assert.ok(E.histLen(world).ragged && Math.min(...n) === RAGGED.minT && Math.max(...n) === T);
  world.w.forEach((row, j) => row.forEach((x, t) => assert.equal(x > 0, t >= world.truth.start[j], `w[${j}][${t}]`)));
  const r = E.rng(3);
  for (let k = 0; k < 20; k++) for (const ordered of [false, true]) {
    const { data } = E.draw(E.makeWorld(Object.assign({}, RAGGED, { ordered })), r);
    data.X.forEach((row, j) => row.forEach((x, t) => {
      assert.ok(Number.isFinite(x), 'X finite');
      if (!(data.w[j][t] > 0)) assert.equal(x, 0, 'unobserved cell');
    }));
  }
  // off by default, and the equal-history world is untouched
  assert.ok(!E.histLen(E.makeWorld({})).ragged);
  assert.equal(E.makeWorld({ minT: 8, T: 8 }).w[1].every((x) => x > 0), true);
  assert.equal(E.makeWorld({ minT: 1, T: 8 }).truth.start.every((s) => s <= 5), true, 'minT clamped to 3');
});

test('Pair counts nᵢⱼ (Unequal.count): T − 2 for equal histories, Tⱼ − 2 on the diagonal, 0 where nothing is shared', () => {
  const full = E.makeWorld({ J: 4, T: 6 }), wt = full.w.map(sum), N = E.pairCounts({ w: full.w }, wt);
  N.forEach((row) => row.forEach((x) => close(x, 4, 1e-12, 'T − 2')));
  const world = E.makeWorld(RAGGED), W = world.w.map(sum), M = E.pairCounts({ w: world.w }, W), n = E.histLen(world).n;
  n.forEach((x, j) => close(M[j][j], x - 2, 1e-12, `n_${j}${j}`));
  M.forEach((row, i) => row.forEach((x, j) => close(x, M[j][i], 1e-12, 'symmetric')));
  const disjoint = { w: [[1, 1, 0, 0], [0, 0, 1, 1]] };
  close(E.pairCounts(disjoint, [2, 2])[0][1], 0 - 0 - 0, 1e-12, 'no common year');
});

test('Floor: true K is exact in a ragged world (covariance of the means, floor MSE within 4 SE of simulation)', () => {
  const world = E.makeWorld(Object.assign({}, RAGGED, { rho: 0.5 })), K = E.trueK(world), { J, truth } = world;
  const r = E.rng(5), n = 40000, cov = Array.from({ length: J }, () => new Array(J).fill(0));
  const fl = E.floorBlend(world), wt = world.w.map(sum), wall = sum(wt);
  let s = 0, ss = 0;
  for (let k = 0; k < n; k++) {
    const { levels, data } = E.draw(world, r), m = E.cohortMeans(data).m, e = m.map((x, j) => x - levels[j]);
    for (let i = 0; i < J; i++) for (let j = 0; j < J; j++) cov[i][j] += e[i] * e[j] / n;
    const q = E.weightedSE(data, fl.apply(data).rates, levels);
    s += q; ss += q * q;
  }
  for (let i = 0; i < J; i++) for (let j = 0; j < J; j++) {
    const exact = K[i][j] - (i === j ? truth.tau2 : 0);
    const scale = Math.sqrt((K[i][i] - truth.tau2) * (K[j][j] - truth.tau2));
    assert.ok(Math.abs(cov[i][j] - exact) < 0.06 * scale, `cov(${i},${j}) ${cov[i][j]} vs ${exact}`);
  }
  const exact = sum(wt.map((w, j) => w * E.blendMSE(K, truth.tau2, fl.b, fl.s2, j, fl.z[j]))) / wall;
  const mean = s / n, se = Math.sqrt((ss / n - mean * mean) / n);
  assert.ok(Math.abs(mean - exact) < 4 * se, `floor: simulated ${mean} vs exact ${exact} (se ${se})`);
});

test('σ̂ᵢⱼρᵢⱼ^ (eq. (39) with nᵢⱼ) is unbiased for the noise covariance in a ragged world (Unequal.sigRhoHat_unbiasedMean)', () => {
  const world = E.makeWorld(RAGGED), K = E.trueK(world), r = E.rng(7), n = 20000, J = world.J;
  const mean = Array.from({ length: J }, () => new Array(J).fill(0)), m2 = Array.from({ length: J }, () => new Array(J).fill(0));
  for (let k = 0; k < n; k++) {
    const Sig = E.sigmaHat(E.draw(world, r).data).Sig;
    for (let i = 0; i < J; i++) for (let j = 0; j < J; j++) { mean[i][j] += Sig[i][j] / n; m2[i][j] += Sig[i][j] ** 2 / n; }
  }
  for (let i = 0; i < J; i++) for (let j = 0; j < J; j++) {
    const exact = K[i][j] - (i === j ? world.truth.tau2 : 0), se = Math.sqrt(Math.max(m2[i][j] - mean[i][j] ** 2, 0) / n);
    assert.ok(Math.abs(mean[i][j] - exact) < 4.5 * se + 1e-12, `Σ̂(${i},${j}): ${mean[i][j]} vs ${exact} (se ${se})`);
  }
});

test('BS on ragged data: σ̂² pooled by degrees of freedom Tⱼ − 1, τ̂² as in eq. (13), from the observed cells only', () => {
  const world = E.makeWorld(RAGGED), { data } = E.draw(world, E.rng(9)), f = E.fitBS(data), n = E.histLen(data).n;
  let ss = 0;
  const wt = [], m = [];
  data.X.forEach((row, j) => {
    const obs = row.map((x, t) => [x, data.w[j][t]]).filter((p) => p[1] > 0), W = sum(obs.map((p) => p[1]));
    wt.push(W); m.push(sum(obs.map((p) => p[0] * p[1])) / W);
    ss += sum(obs.map((p) => p[1] * (p[0] - m[j]) ** 2));
  });
  const sigma2 = ss / (sum(n) - n.length), wall = sum(wt), mw = sum(m.map((x, j) => wt[j] * x)) / wall;
  close(f.sigma2, sigma2, 1e-12, 'σ̂²');
  const tau = (sum(m.map((x, j) => wt[j] * (x - mw) ** 2)) - (m.length - 1) * sigma2) / (wall - sum(wt.map((x) => x * x)) / wall);
  close(f.tau2, Math.max(tau, 0), 1e-12, 'τ̂²');
  f.means.forEach((x, j) => close(x, m[j], 1e-12, 'μ̂ⱼ'));
});

test('Correlated BS (vc) equals BS on ragged data when ρ̂ = 0 and all σ̃ⱼ equal (β² = 0)', () => {
  const r = E.rng(17);
  let checked = 0;
  for (const params of [{ rho: 0, J: 6, T: 8, minT: 4 }, { rho: 0, J: 4, T: 5, minT: 3, spread: 2 }, { rho: 0, J: 12, T: 10, minT: 5, tau: 0.03 }]) {
    const world = E.makeWorld(params);
    for (let k = 0; k < 400; k++) {
      const { data } = E.draw(world, r), f = E.fitVC(data, { tau: 'thesis' });   // eq. (39); the default MINQUE differs from BS's τ̂² on unequal volumes
      if (f.rhoRaw > 0 || f.between > 0) continue;
      const bs = E.fitBS(data);
      f.rates.forEach((x, j) => { close(x, bs.rates[j], 1e-9, 'rate'); close(f.z[j], bs.z[j], 1e-9, 'z'); close(f.b[j], bs.b[j], 1e-9, 'b'); });
      checked++;
    }
  }
  assert.ok(checked > 100, `only ${checked} draws with ρ̂ = 0 and β² = 0`);
});

test('Ragged fits: K̂ ≻ 0, finite rates, jackknife MSEP and simulate run for the supported models', () => {
  const world = E.makeWorld(RAGGED), r = E.rng(11);
  for (let k = 0; k < 30; k++) {
    const { data } = E.draw(world, r);
    for (const id of ['bs', 'vc', 'blup', 'blupPool', 'corr', 'corrC', 'own', 'pool']) {
      const f = E.MODELS[id].fit(data);
      assert.ok(f.rates.every(Number.isFinite), `${id}: rates finite`);
      if (f.K) assert.ok(E.cholesky(f.K), `${id}: K̂ ≻ 0`);
    }
    const ms = E.jackknifeMSEP(data);
    assert.ok(ms.typical.every((x) => Number.isFinite(x) && x >= 0), 'jackknife MSEP finite');
  }
  const res = E.simulate(world, ['bs', 'vc', 'blup'], 200, 13);
  for (const id of ['bs', 'vc', 'blup', 'floor']) assert.ok(Number.isFinite(res[id].mse) && Number.isFinite(res[id].fmse), `${id} mse`);
  assert.ok(res.floor.mse < res.bs.mse, 'the true-K floor beats BS');
});

test('Ragged fits: next year’s volume is a region’s own yearly mean wⱼ*/Tⱼ', () => {
  const world = E.makeWorld(RAGGED), { data } = E.draw(world, E.rng(2)), n = E.histLen(data).n, V = E.nextVolumes(data);
  V.forEach((x, j) => close(x, sum(data.w[j]) / n[j], 1e-12, 'wⱼ,next'));
});

test('Noise diagnostics on unequal histories: per region over its Tⱼ observed years, σ̂ⱼ², κ̂₃ⱼ (Tⱼ ≥ 3), σ̂⁴ⱼ, κ̂₄ⱼ (Tⱼ ≥ 4) unbiased by simulation', () => {
  // ρ = 0.5: a gamma year shock (shared) and gamma region noise, shape k; per standardized cell
  // κ₃ = (a³ + b³)·2/√k·σⱼ³, κ₄ = (a⁴ + b⁴)·6/k·σⱼ⁴, a = √ρ, b = √(1 − ρ); independent over years within a region.
  const P = { J: 6, T: 8, minT: 3, rho: 0.5, noiseSpread: 1, noiseShape: 2 }, world = E.makeWorld(P), r = E.rng(5), N = 4000;
  const a = Math.sqrt(P.rho), b = Math.sqrt(1 - P.rho), g3 = (a ** 3 + b ** 3) * 2 / Math.sqrt(P.noiseShape), g4 = (a ** 4 + b ** 4) * 6 / P.noiseShape;
  const F = ['s2', 's4', 'k4', 'k3', 'kd', 's2d'], acc = world.truth.sigmaj2.map(() => Object.fromEntries(F.map((f) => [f, []])));
  let n;
  for (let i = 0; i < N; i++) {
    const { data } = E.draw(world, r), C = E.noiseCumulants(data), D = E.noiseDiagnostics(data);
    n = E.histLen(data).n;
    C.forEach((c, j) => {
      assert.equal(c.n, n[j]);
      for (const f of ['s2', 's4', 'k4', 'k3']) acc[j][f].push(c[f]);
      acc[j].kd.push(D.regions[j].kappa); acc[j].s2d.push(D.regions[j].s2);
    });
  }
  assert.ok(n.includes(3) && n.includes(8), `histories 3 to 8: ${n}`);
  const zOf = (xs, t) => { const m = sum(xs) / xs.length, v = sum(xs.map((x) => (x - m) ** 2)) / (xs.length - 1); return (m - t) / Math.sqrt(v / xs.length); };
  world.truth.sigmaj2.forEach((s2, j) => {
    const want = { s2, s2d: s2, k3: g3 * s2 ** 1.5, kd: g3 * s2 ** 1.5, s4: s2 * s2, k4: g4 * s2 * s2 };
    for (const f of F) {
      if (n[j] === 3 && (f === 's4' || f === 'k4')) { assert.ok(acc[j][f].every(Number.isNaN), `R${j + 1} ${f}: not defined at Tⱼ = 3`); continue; }
      const z = zOf(acc[j][f], want[f]);
      assert.ok(Math.abs(z) < 4, `R${j + 1} (Tⱼ = ${n[j]}) ${f}: z = ${z.toFixed(2)}`);
    }
  });
  // The pooled summaries and the cross-fitted power are defined on ragged data.
  const { data } = E.draw(world, E.rng(4)), D = E.noiseDiagnostics(data), S = E.noiseShape(data);
  assert.ok([D.skew, D.skewSE, D.link, D.power.b, D.tweedieSkew].every(Number.isFinite), 'noiseDiagnostics finite');
  assert.ok(S && Number.isFinite(S.kurt) && S.N === sum(n) && S.N4 === sum(n.filter((x) => x > 3)), 'noiseShape pools Tⱼ ≥ 4 for κ₄');
});

test('Fourth moments at Tⱼ = 3 are not identified: three residuals summing to 0 have Σr⁴ = (Σr²)²/2 (equal volumes)', () => {
  const data = { X: [[1, 2, 4.5]], w: [[1, 1, 1]] }, c = E.noiseCumulants(data)[0];
  assert.ok(Number.isFinite(c.k3) && Number.isNaN(c.k4) && E.noiseShape(data) === null);
});

test('Group sizes: consecutive blocks of the given sizes, level covariance L, group-aware floor, BLUP groups fit', () => {
  const world = E.makeWorld({ J: 8, T: 6, groups: 3, groupSizes: [5, 2, 1], phi: 0.6, rho: 0.3 }), { grp, L, tau2 } = world.truth;
  assert.deepEqual(grp, [0, 0, 0, 0, 0, 1, 1, 2]);
  grp.forEach((gi, i) => grp.forEach((gj, j) => close(L[i][j], i === j ? tau2 : gi === gj ? 0.6 * tau2 : 0, 1e-12, `L[${i}][${j}]`)));
  assert.deepEqual(E.makeWorld({ J: 8, groups: 3 }).truth.grp, [0, 1, 2, 0, 1, 2, 0, 1], 'default: j mod G');
  assert.throws(() => E.makeWorld({ J: 8, groups: 3, groupSizes: [5, 2, 2] }), /groupSizes/);
  assert.throws(() => E.makeWorld({ J: 8, groups: 2, groupSizes: [8] }), /groupSizes/);
  const fl = E.floorBlend(world);
  assert.ok(fl.z.every(Number.isFinite));
  const r = E.rng(15);
  for (let k = 0; k < 20; k++) {
    const { data } = E.draw(world, r);
    assert.deepEqual(Array.from(data.grp), grp);
    const g = E.fitGroupLevels(data);
    assert.ok(g && g.rates.every(Number.isFinite), 'BLUP groups: rates finite');
    assert.ok(E.cholesky(g.K), 'K̂ (groups) ≻ 0');
  }
});

test('Groups with unequal histories: BLUP groups still runs, and the group-aware floor is exact in the combined world', () => {
  const world = E.makeWorld({ J: 8, T: 8, minT: 4, groups: 2, groupSizes: [6, 2], phi: 0.5, rho: 0.4 }), r = E.rng(19);
  const fl = E.floorBlend(world), wt = world.w.map(sum), wall = sum(wt);
  const exact = sum(wt.map((w, j) => w * E.blendMSEL(fl.K, world.truth.L, fl.b, j, fl.z[j]))) / wall;
  let s = 0, ss = 0; const n = 20000;
  for (let k = 0; k < n; k++) {
    const { levels, data } = E.draw(world, r), q = E.weightedSE(data, fl.apply(data).rates, levels);
    s += q; ss += q * q;
    if (k < 15) assert.ok(E.fitGroupLevels(data).rates.every(Number.isFinite));
  }
  const mean = s / n, se = Math.sqrt((ss / n - mean * mean) / n);
  assert.ok(Math.abs(mean - exact) < 4 * se, `floor ${mean} vs exact ${exact} (se ${se})`);
});

// Balance and the cross-fitted level on unequal histories: only weights enter, but the year-s weights must sit on the regions
// observed in year s (renormalised), or the unobserved cells (X = 0) pull the level down (by 13% of the tariff in this world before the fix).
test('Cross-fitted level on ragged data: no downward drift against the exposure level, finite, weights sum to 1', () => {
  const world = E.makeWorld(RAGGED), r = E.rng(21), d = [];
  for (let k = 0; k < 400; k++) {
    const { data } = E.draw(world, r), cf = E.crossFitLevel(data);
    assert.ok(cf && Number.isFinite(cf.level), 'level');
    close(sum(cf.cbar), 1, 1e-9, 'Σ c̄ = 1');
    cf.cs.forEach((c, s) => { close(sum(c), 1, 1e-9, 'Σ c⁽ˢ⁾'); c.forEach((x, i) => { if (!(data.w[i][s] > 0)) assert.equal(x, 0, 'no weight on an unobserved cell'); }); });
    const wt = data.w.map(sum), W = sum(wt);
    d.push(cf.level - sum(data.X.map((row, j) => wt[j] / W * sum(row.map((x, t) => data.w[j][t] * x)) / wt[j])));
  }
  const mean = sum(d) / d.length, se = Math.sqrt(sum(d.map((x) => (x - mean) ** 2)) / (d.length - 1) / d.length);
  assert.ok(Math.abs(mean) < 4 * se + 0.003, `mean gap ${mean} (se ${se})`);
});

test('Balance on ragged data: exposure balance is exact, cross-fit and auto run and give finite rates', () => {
  const world = E.makeWorld(Object.assign({}, RAGGED, { groups: 2 })), { data } = E.draw(world, E.rng(4));
  const wt = data.w.map(sum), W = sum(wt), m = data.X.map((row, j) => sum(row.map((x, t) => data.w[j][t] * x)) / wt[j]);
  for (const id of ['blup', 'vc', 'blupPool', 'corr']) {
    const f = E.fitWith(id, data, { balance: true });
    close(sum(f.rates.map((x, j) => wt[j] * x)) / W, sum(m.map((x, j) => wt[j] * x)) / W, 1e-9, id + ' balanced on exposures');
    for (const bal of ['crossFit', 'auto']) {
      const g = E.fitWith(id, data, { balance: bal });
      assert.ok(g.rates.every(Number.isFinite), `${id} ${bal}`);
      if (g.balanceAuto && g.balanceAuto.available) assert.ok(Number.isFinite(g.balanceAuto.cost) && Number.isFinite(g.balanceAuto.seD), `${id} auto readout`);
    }
  }
});

test('Cross-region third moments on unequal histories (crossThird, crossSkew): K̂ₐᵦ꜀ unbiased by simulation, ≈ 0 without a shared shock', () => {
  // Shared gamma year shock (shape k) with weight ρ: a standardized cell triple has K = ρ^(3/2)·(2/√k)·σₐσᵦσ꜀ (not all equal),
  // years independent; each term uses the years its regions were all observed (thirdCoef).
  const world = E.makeWorld(RAGGED), r = E.rng(1), N = 8000, p = world.params, s2 = world.truth.sigmaj2;
  const g = Math.pow(p.rho, 1.5) * 2 / Math.sqrt(p.noiseShape);
  const triples = [[0, 1, 2], [1, 2, 5], [0, 0, 1], [1, 5, 5], [2, 3, 4], [1, 1, 5]], acc = triples.map(() => []);
  for (let i = 0; i < N; i++) {
    const K = E.crossThird(E.draw(world, r).data);
    triples.forEach((t, q) => acc[q].push(K(...t)));
  }
  triples.forEach((t, q) => {
    const x = acc[q], m = sum(x) / N, se = Math.sqrt(sum(x.map((v) => (v - m) ** 2)) / (N - 1) / N), want = g * Math.sqrt(s2[t[0]] * s2[t[1]] * s2[t[2]]);
    assert.ok(Math.abs(m - want) < 4 * se, `K̂(${t}): ${m} ± ${se} vs ${want}`);
  });
  let g0 = 0;
  const w0 = E.makeWorld(Object.assign({}, RAGGED, { rho: 0 }));
  for (let n = 0; n < 200; n++) g0 += E.crossSkew(E.draw(w0, r).data);
  assert.ok(Math.abs(g0 / 200) < 0.03, `γ̂ at ρ = 0: ${g0 / 200}`);
  // no common year: nothing identifies K (NaN); crossSkew skips the triple
  const d = { X: [[1, 2, 3, 0, 0, 0], [0, 0, 0, 2, 1, 4], [1, 3, 2, 1, 5, 2]], w: [[1, 1, 1, 0, 0, 0], [0, 0, 0, 1, 1, 1], [1, 1, 1, 1, 1, 1]] };
  assert.ok(Number.isNaN(E.crossThird(d)(0, 1, 2)) && Number.isFinite(E.crossSkew(d)));
});

test('Skew bias on unequal histories (Finding 35): finite, predicts corrBS’s plug-in under-pricing as on full histories, ≈ 0 for the pooled BLUP', () => {
  const world = E.makeWorld({ J: 8, T: 8, minT: 4, rho: 0.5, noiseSpread: 1 }), r = E.rng(23), wt = world.w.map(sum), wall = sum(wt), N = 300;
  let sim = 0, pred = 0, pool = 0;
  for (let n = 0; n < N; n++) {
    const { data } = E.draw(world, r), f = E.fitVC(data), g = E.fitBS(data), b = E.skewBias('vc', data);
    assert.ok([b.portfolio, b.own, b.cross, b.tau].every(Number.isFinite), 'skewBias finite');
    sim += sum(f.rates.map((x, j) => wt[j] * (x - g.rates[j]))) / wall;
    pred += b.portfolio; pool += E.skewBias('blupPool', data).portfolio;
  }
  sim /= N; pred /= N;
  assert.ok(sim < 0 && pred < 0 && Math.abs(pred / sim - 1) < 0.5, `predicted ${pred} vs simulated ${sim}`);
  assert.ok(Math.abs(pool / N) < 0.2 * Math.abs(sim), `pooled σ̂²: small on average, ${pool / N}`);
});

test('Total over regions on unequal histories (Finding 67): K̂’s full noise variance matches the simulated variance of Σⱼ wⱼ*(μ̂ⱼ − μⱼ); ratio below 1 + ρ̂(n_eff − 1)', () => {
  const world = E.makeWorld(RAGGED), r = E.rng(31), N = 6000, wt = world.w.map(sum);
  assert.ok(E.histLen(world).ragged);
  let v = 0, full = 0, below = 0;
  for (let k = 0; k < N; k++) {
    const { levels, data } = E.draw(world, r), m = E.cohortMeans(data).m, tn = E.totalNoise(data);
    const x = sum(m.map((mj, j) => wt[j] * (mj - levels[j])));
    v += x * x / N; full += tn.full / N;
    assert.ok(tn.nEff >= 1 - 1e-12 && tn.nEff <= world.J + 1e-9, 'n_eff ∈ [1, J]');
    assert.ok(tn.ratio <= tn.equi + 1e-12, `${tn.ratio} ≤ ${tn.equi}`);   // Cauchy–Schwarz on the common years (equality at ρ̂ = 0)
    if (tn.rho > 0) { assert.ok(tn.ratio > 1, 'positive correlation adds up'); if (tn.ratio < tn.equi - 1e-9) below++; }
  }
  assert.ok(Math.abs(full / v - 1) < 0.1, `mean K̂ total noise ${full} vs simulated ${v}`);
  assert.ok(below > 0, 'unequal histories: pair correlations strictly below ρ̂, so ratio < equi');
});

test('BLUP as three means on unequal histories: weights sum to 1, close to the exact BLUP on K̂ and as accurate in simulation (stable-share approximation)', () => {
  const world = E.makeWorld(RAGGED), r = E.rng(33), N = 1500;
  let t = 0, b = 0, gap = 0;
  for (let k = 0; k < N; k++) {
    const { levels, data } = E.draw(world, r), tm = E.blupThreeMeans(data);
    assert.ok(tm.ragged && tm.drift > 0, 'histories differ: not stable shares');
    tm.weights.forEach((w) => close(sum(w), 1, 1e-12, 'weights sum to 1'));
    assert.ok(tm.rates.every(Number.isFinite), 'rates finite');
    gap = Math.max(gap, ...tm.gap);
    t += E.weightedSE(data, tm.rates, levels) / N; b += E.weightedSE(data, E.fitBLUP(data).rates, levels) / N;
  }
  assert.ok(gap > 1e-6, 'an approximation, not the exact weights');
  assert.ok(Math.abs(t / b - 1) < 0.05, `three means ${t} vs exact BLUP on K̂ ${b}`);
});

test('BLUP as three means: regions that share one observed window (late start for all) keep stable shares, so it is exact', () => {
  const world = E.makeWorld({ J: 6, T: 8, rho: 0.5, noiseSpread: 1 }), r = E.rng(35);
  for (let k = 0; k < 10; k++) {
    const full = E.draw(world, r).data;
    const data = { w: full.w.map((row) => row.map((x, t) => (t < 2 ? 0 : x))), X: full.X.map((row) => row.map((x, t) => (t < 2 ? 0 : x))) };
    const tm = E.blupThreeMeans(data), tn = E.totalNoise(data);
    assert.ok(tm.ragged && tm.drift < 1e-12, 'same window, proportional volumes');
    tm.weights.forEach((w, j) => w.forEach((x, i) => close(x, tm.exact[j][i], 1e-9, `weight ${j},${i}`)));
    close(tn.ratio, tn.equi, 1e-9, 'total noise: equality');
  }
});

/** A drawn table with one more region that has `n` observed years (the last ones); n = 0: none. */
function withShortRegion(seed, n, params) {
  const world = E.makeWorld(Object.assign({ J: 6, T: 6, rho: 0.4, noiseSpread: 1 }, params || {})), { data } = E.draw(world, E.rng(seed)), T = 6;
  const cut = (row) => row.map((x, t) => (t >= T - n ? x : 0));
  return { rest: { w: data.w.slice(1), X: data.X.slice(1) }, data: { w: [cut(data.w[0]), ...data.w.slice(1)], X: [cut(data.X[0]), ...data.X.slice(1)] } };
}

test('A region with one observed year: every fit finite, its variance is the pooled one, and it adds nothing to σ̂², β², κ̄, ρ̂', () => {
  for (let seed = 1; seed <= 20; seed++) {
    const { rest, data } = withShortRegion(seed, 1);
    for (const id of Object.keys(E.MODELS)) if (E.MODELS[id].ready && id !== 'vcGP') {
      for (const balance of [false, 'auto']) {
        const f = E.fitWith(id, data, { balance });
        assert.ok(f.rates.every(Number.isFinite), `${id} (balance ${balance}): rates ${f.rates}`);
      }
    }
    for (const opts of [{}, { vcW: 'own' }, { corrW: true }, { pooled: true }, { rhoOwn: true }, { tau: 'thesis' }]) {
      const a = E.vcEstimate(data, opts), b = E.vcEstimate(rest, opts);
      assert.ok(Number.isNaN(a.own[0]) && a.zeta[0] === 0);
      close(a.s2[0], a.pooled, 1e-12, 'σ̃² of the one-year region = σ̂²');
      close(a.pooled, b.pooled, 1e-12, 'σ̂²'); close(a.between, b.between, 1e-9, 'β²'); close(a.rhoRaw, b.rhoRaw, 1e-9, 'ρ̂');
      if (b.kappa != null) close(a.kappa, b.kappa, 1e-9, 'κ̄');
    }
    const Sh = E.sigmaHat(data);
    close(Sh.Sig[0][0] * Sh.wt[0], E.fitBS(data).sigma2, 1e-12, 'thesis table: σ̂²/w on the diagonal');
    assert.ok(Sh.Sig[0].slice(1).every((x) => x === 0), 'no covariance estimate for its pairs');
    assert.ok(E.jackknifeMSEP(data).msep.every(Number.isFinite) && E.jackknifeMSEPBlup(data).msep.every(Number.isFinite), 'jackknife');
    assert.ok(Number.isFinite(E.loyoLoss(data, E.fitVC)), 'leave one year out');
  }
});

test('A region with no observed year: the fits refuse it, fitWith fits the others and gives it their portfolio level', () => {
  const { rest, data } = withShortRegion(4, 0);
  for (const f of [E.fitBS, E.fitVC, E.fitBLUP, E.fitCorr]) assert.throws(() => f(data), /region 1 has no observed year/);
  for (const id of ['bs', 'vc', 'blup', 'corr', 'own', 'pool']) for (const balance of [false, true, 'auto']) {
    const f = E.fitWith(id, data, { balance }), g = E.fitWith(id, rest, { balance });
    f.rates.slice(1).forEach((x, j) => assert.equal(x, g.rates[j], `${id}: the other regions as without it`));
    if (id !== 'own') close(f.rates[0], g.mu + (g.shift || 0), 1e-12, `${id}: portfolio level`); else close(f.rates[0], E.fitPool(rest).mu, 1e-12, 'own: the pooled mean');
  }
  assert.throws(() => E.fitVC({ w: [[1], [2], [1]], X: [[1], [2], [3]] }), /two observed years/);
  assert.throws(() => E.fitBS({ w: [[1], [2], [1]], X: [[1], [2], [3]] }), /two observed years/);
});

test('Held-out comparison on unequal histories: early origins with short or empty regions give finite scores', () => {
  const H = require('./holdout.js'), world = E.makeWorld({ J: 8, T: 10, minT: 3 }), { data } = E.draw(world, E.rng(12));
  const c = H.compare(H.ADAPTERS.regions, data, 'vc', 'bs');
  assert.equal(c.origins.length, 7);
  assert.ok(c.la.concat(c.lb).every(Number.isFinite), `losses ${c.la} | ${c.lb}`);
});

test('Two years: the fits run, the jackknife has nothing to refit and says NaN instead of throwing', () => {
  const { data } = E.draw(E.makeWorld({ J: 4, T: 2 }), E.rng(3));
  for (const f of [E.jackknifeMSEP(data), E.jackknifeMSEPBlup(data)]) {
    assert.ok(f.rates.every(Number.isFinite) && f.naive.every(Number.isFinite));
    assert.ok(f.msep.every(Number.isNaN) && f.typical.every(Number.isNaN));
  }
});

test('Only one region with a spread of its own: no pair informs ρ̂, so ρ̂ = 0 whatever the rounding; one observed region is refused', () => {
  const only = (d, keep) => ({ w: d.w.map((r, j) => r.map((x, t) => (keep(j, t) ? x : 0))), X: d.X.map((r, j) => r.map((x, t) => (keep(j, t) ? x : 0))) });
  for (let seed = 1; seed <= 300; seed++) {
    const d = E.draw(E.makeWorld({ J: 5, T: 6, rho: 0.4, noiseSpread: 1 }), E.rng(seed)).data, one = only(d, (j, t) => j === 0 || t === 5);
    const p = E.vcEstimate(one), up = E.vcEstimate({ X: one.X, w: one.w.map((r) => r.map((x) => 1.1 * x)) });
    assert.equal(p.rhoRaw, 0); assert.equal(up.rhoRaw, 0);
    assert.ok(E.fitVC(one).rates.concat(E.fitBLUP(one).rates).every(Number.isFinite));
  }
  const d = E.draw(E.makeWorld({ J: 5, T: 6 }), E.rng(1)).data, apart = only(d, (j, t) => (j === 0 ? t < 3 : j === 1 && t >= 3));
  const two = { X: apart.X.slice(0, 2), w: apart.w.slice(0, 2) };   // no common year
  assert.equal(E.vcEstimate(two).rhoRaw, 0); assert.ok(E.fitVC(two).rates.every(Number.isFinite));
  for (const id of ['vc', 'blup', 'grp', 'corr', 'bs']) assert.throws(() => E.fitWith(id, only(d, (j) => j === 0)), /only one region/);
});

test('Leave one year out on two years: a fit that needs two years has no score (NaN); premium refuses a fit with a region left out', () => {
  const { data } = E.draw(E.makeWorld({ J: 5, T: 2 }), E.rng(3));
  for (const f of [E.fitBS, E.fitVC, E.fitBLUP]) assert.ok(Number.isNaN(E.loyoLoss(data, f)));
  assert.ok(Number.isFinite(E.loyoLoss(data, E.fitPool)));
  const { data: gap } = withShortRegion(4, 0);
  assert.throws(() => E.premium(E.fitWith('blup', gap), gap, gap.w.map(() => 500)), /fit.fitted/);
});
