// app/engine.js: fitted K̂ beyond corrBS: taper, the variance of Σ̂, groups, gain against price, PSD tables.
// Part of the engine's tests (see engine.test.js). Run: node --test app/engine-fits.test.js
'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const E = require('./engine.js');
const { close, sum, checkRecipe } = require('./test-util.js');

test('Distance taper ρ^|tᵢ−tⱼ|: PSD for any positions, ties allowed (distTaper_posSemidef); K̂ ≻ 0 by posDef_distTaper_hadamard; ρ̂ by the damping study’s plug-in rule S3', () => {
  const r = E.rng(31);
  // The theorem: R(ρ, t) ⪰ 0 for ρ ∈ [0, 1] and any positions t ∈ ℕ (ties allowed).
  for (let k = 0; k < 300; k++) {
    const n = 1 + Math.floor(r() * 9), t = Array.from({ length: n }, () => Math.floor(r() * 5)), rho = k % 10 === 0 ? 1 : r();
    const R = E.distTaper(rho, n, t);
    assert.ok(E.eigSym(R)[0] > -1e-12, `PSD at ρ = ${rho}, t = ${t}`);
    R.forEach((row, i) => assert.equal(row[i], 1, 'unit diagonal'));
  }
  // With every pair at distance 1 the criterion's minimiser is S3's θ̂ = r̄²/(r̄² + (1 − r̄²)²/(T − 1)).
  for (const [params, seed] of [[{ rho: 0.5 }, 1], [{ rho: 0.9, T: 5 }, 2], [{ rho: 0.1, J: 12 }, 3]]) {
    const { data } = E.draw(E.makeWorld(params), E.rng(seed)), { Sig } = E.sigmaHat(data), J = Sig.length, T = data.X[0].length;
    let s = 0, n = 0;
    for (let i = 0; i < J; i++) for (let j = i + 1; j < J; j++) { s += Sig[i][j] / Math.sqrt(Sig[i][i] * Sig[j][j]); n++; }
    const rb = s / n, th = rb * rb / (rb * rb + (1 - rb * rb) ** 2 / (T - 1));
    assert.ok(Math.abs(E.taperRho(Sig, T, () => 1).rho - th) <= 0.0006, `S3 θ̂ ${th}`);
  }
  // The ordered world: corr(εᵢ, εⱼ) = ρ^|i−j|, in trueK and in the draws.
  const wo = E.makeWorld({ rho: 0.7, ordered: true, J: 5 });
  assert.equal(wo.truth.rho[0][3], Math.pow(0.7, 3));
  const acc = [0, 0, 0, 0], N = 20000;
  for (let k = 0; k < N; k++) { const e = E.orderedNoise(5, 0.7, r, 2, false); for (let d = 1; d <= 4; d++) acc[d - 1] += e[0] * e[d]; }
  acc.forEach((x, i) => close(x / N, Math.pow(0.7, i + 1), 0.04, `corr at distance ${i + 1}`));
  // The fit: K̂ = R(ρ̂) ⊙ (Σ̂ + τ̂²I) ≻ 0 in every draw; ρ̂ follows the world.
  for (const [params, lo, hi] of [[{ rho: 0 }, 0, 0.6], [{ rho: 0.8, ordered: true }, 0.6, 1], [{ rho: 0.8, ordered: true, J: 12, T: 4 }, 0.3, 1], [{ rho: 0.5 }, 0.5, 1]]) {
    const world = E.makeWorld(params);
    let mean = 0;
    for (let k = 0; k < 200; k++) {
      const { data } = E.draw(world, r), f = E.fitCorr(data, { taper: 'distance' }), est = E.sigmaHat(data);
      assert.ok(E.cholesky(f.K), 'K̂ ≻ 0');
      assert.ok(f.rhoTaper >= 0 && f.rhoTaper <= f.rhoFit && f.rhoFit <= 1, 'ρ ∈ [0, ρ̂]');
      const R = E.distTaper(f.rhoTaper, f.K.length);
      f.K.forEach((row, i) => row.forEach((x, j) => close(x, R[i][j] * (est.Sig[i][j] + (i === j ? f.tau2 : 0)), 1e-12, 'K̂ = R ⊙ (Σ̂ + τ̂²I)')));
      const step = f.steps.find((s) => s.name === 'tapered K̂');
      if (E.isPSD(est.Sig) && f.tau2 > 0) {
        assert.equal(step.badge, 'proved');
        const Kraw = est.Sig.map((row, i) => row.map((y, j) => y + (i === j ? f.tau2 : 0)));
        for (const x of [0, 0.3, 0.9, 1]) {
          const Rx = E.distTaper(x, R.length);
          assert.ok(E.cholesky(Kraw.map((row, i) => row.map((y, j) => Rx[i][j] * y))), `≻ 0 at ρ = ${x}`);
        }
      }
      mean += f.rhoFit / 200;
    }
    assert.ok(mean >= lo && mean <= hi, `${JSON.stringify(params)}: mean ρ̂ ${mean} in [${lo}, ${hi}]`);
  }
});
test('corr damps by S3’s θ̂ = r̄²/(r̄² + (1 − r̄²)²/(T − 1)), lowered only if K̂ is not ≻ 0; the old grid rule stays as thetaRule "grid"', () => {
  const r = E.rng(41);
  for (const params of [{}, { rho: 0.6 }, { rho: 0.9, T: 5 }, { J: 12, rho: 0.3 }]) {
    const world = E.makeWorld(params);
    for (let k = 0; k < 100; k++) {
      const { data } = E.draw(world, r), { Sig } = E.sigmaHat(data), J = Sig.length, T = data.X[0].length;
      let s = 0, n = 0;
      for (let i = 0; i < J; i++) for (let j = i + 1; j < J; j++) { s += Sig[i][j] / Math.sqrt(Sig[i][i] * Sig[j][j]); n++; }
      const rb = Math.max(-1, Math.min(1, s / n)), th = Math.min(rb * rb / (rb * rb + (1 - rb * rb) ** 2 / (T - 1)), 0.999);
      const f = E.fitCorr(data);
      assert.ok(Math.abs(f.thetaFit - th) <= 0.0006, `θ̂ ${f.thetaFit} vs ${th}`);
      assert.ok(f.theta <= f.thetaFit && f.theta >= 0 && E.cholesky(f.K), 'lowered only as needed, K̂ ≻ 0');
      if (f.theta < f.thetaFit) assert.ok(!E.cholesky(E.shrinkOffDiag(f.theta + 0.05, Sig).map((row, i) => row.map((x, j) => x + (i === j ? f.tau2 : 0)))), 'one step up fails');
      const g = E.fitCorr(data, { thetaRule: 'grid' });
      assert.ok(E.THETAS.includes(g.theta));
    }
  }
});
test('BLUP taper: the BLUP (Core.blupWeight_optimal) on corr taper’s K̂; beats BLUP on corrBS’s K̂ with many ordered regions (studies S36)', () => {
  const r = E.rng(51), sum = (a) => a.reduce((s, x) => s + x, 0);
  const { data } = E.draw(E.makeWorld({ rho: 0.7, ordered: true }), r);
  const f = E.fitBLUPTaper(data), base = E.fitCorr(data, { taper: 'distance' });
  f.rates.forEach((x, j) => close(x, sum(E.blupWeight(base.K, base.tau2, j).map((d, i) => d * base.means[i])), 1e-12, `rate ${j}`));
  f.weights.forEach((d) => close(sum(d), 1, 1e-12, 'weights sum to 1'));
  const world = E.makeWorld({ J: 20, rho: 0.9, ordered: true });
  let a = 0, b = 0;
  for (let k = 0; k < 150; k++) {
    const { levels, data: d } = E.draw(world, r);
    a += E.weightedSE(d, E.fitBLUPTaper(d).rates, levels); b += E.weightedSE(d, E.fitBLUP(d).rates, levels);
  }
  assert.ok(a < 0.9 * b, `BLUP taper ${a} vs BLUP ${b}`);
});
test('G2 V: exact Var Σ̂ᵢⱼ (sigmaHatVar); unit weights give variance_crossResid’s closed form; matches Monte Carlo with the shock kurtosis', () => {
  // Closed form of Cumulants.variance_crossResid (D = 1): Σₜₜ' [GⁱⁱGʲʲ + GⁱʲGʲⁱ] + Σₛ (1 − aᵢₛ − aⱼₛ + T aᵢₛaⱼₛ)² kₛᵢⱼᵢⱼ.
  const world = E.makeWorld({ J: 4, T: 5, rho: 0.5, noiseSpread: 1, spread: 1.5 }), { w, J, T } = world;
  const sd = world.truth.sigmaj2.map(Math.sqrt), cov = sd.map((a, i) => sd.map((b, j) => (i === j ? a * a : 0.5 * a * b)));
  const kappa = 3, wt = w.map(sum), a = (i, s) => w[i][s] / wt[i], dl = (t, s) => (t === s ? 1 : 0);
  const N = (s, b, c) => cov[b][c] / Math.sqrt(w[b][s] * w[c][s]);
  const resCross = (b, c, t, t2) => sum(Array.from({ length: T }, (_, s) => (dl(t, s) - a(b, s)) * (dl(t2, s) - a(c, s)) * N(s, b, c)));
  const V = E.sigmaHatVar(w, cov, kappa, true);
  for (let i = 0; i < J; i++) for (let j = i + 1; j < J; j++) {
    let q = 0;
    for (let t = 0; t < T; t++) for (let t2 = 0; t2 < T; t2++) q += resCross(i, i, t, t2) * resCross(j, j, t, t2) + resCross(i, j, t, t2) * resCross(j, i, t, t2);
    for (let s = 0; s < T; s++) q += (1 - a(i, s) - a(j, s) + T * a(i, s) * a(j, s)) ** 2 * kappa * N(s, i, j) ** 2;
    close(V[i][j], q, 1e-10, `crossResid ${i}${j}`);
  }
  // Monte Carlo on the app's weighted Σ̂ (eq. (39)), gamma world: shock kurtosis 6/k = 3.
  const g = E.makeWorld({ rho: 0.6, T: 5 }), gs = g.truth.sigmaj2.map(Math.sqrt);
  const gc = gs.map((x, i) => gs.map((y, j) => (i === j ? x * x : 0.6 * x * y)));
  const Vg = E.sigmaHatVar(g.w, gc, 3), r = E.rng(5), M = 20000;
  let m = 0, m2 = 0;
  for (let k = 0; k < M; k++) { const x = E.sigmaHat(E.draw(g, r).data).Sig[0][1]; m += x; m2 += x * x; }
  const v = m2 / M - (m / M) ** 2;
  assert.ok(Math.abs(v / Vg[0][1] - 1) < 0.08 && v > 1.25 * E.sigmaHatVar(g.w, gc, 0)[0][1], `MC ${v} vs ${Vg[0][1]}`);
  // covTheta with the true table: θ* = Σs²/(Σs² + ΣV) (Damping.bestTheta), in (0, 1); κ lowers it.
  const d = E.draw(g, r).data, t0 = E.covTheta(d, 0, { cov: gc }).theta, t3 = E.covTheta(d, 3, { cov: gc }).theta;
  assert.ok(t0 > t3 && t3 > 0 && t0 < 1);
  assert.ok(E.fitCorr(d, { thetaRule: 'cov' }).thetaFit <= 0.999);
});
test('G2: delta-method Var r̂ᵢⱼ (corrVar) from the exact covariances of Σ̂; normal theory gives S3’s (1 − r²)²/(T − 1) when balanced; κ raises it', () => {
  const world = E.makeWorld({ J: 5, T: 10, rho: 0.6, spread: 0, growth: 0 }), sd = world.truth.sigmaj2.map(Math.sqrt);
  const M0 = E.sigmaHatMoments(world.w, sd, 0.6, 0, null);
  close(E.corrVar(M0, 0, 1), (1 - 0.36) ** 2 / 9, 1e-9, 'balanced normal = S3');
  const cov = sd.map((a, i) => sd.map((b, j) => (i === j ? a * a : 0.6 * a * b)));
  const M = E.sigmaHatMoments(world.w, sd, 0.6, 3, () => 3);
  close(M.cv(0, 1, 0, 1), E.sigmaHatVar(world.w, cov, 3)[0][1], 1e-10, 'cv = sigmaHatVar for i ≠ j');
  assert.ok(E.corrVar(M, 0, 1) > 1.3 * E.corrVar(M0, 0, 1));
  // corrTheta with κ = 0 is S3's θ̂ in a balanced world.
  const d = E.draw(world, E.rng(9)).data, t = E.corrTheta(d), rb = t.rbar;
  if (rb > 0) close(t.theta, rb * rb / (rb * rb + (1 - rb * rb) ** 2 / 9), 1e-9, 'κ = 0: S3');
});
test('taper signal (studies/runs/taper-signal.js): almost never tapers a common ρ; tapers a clear distance decay; auto = the chosen fit', () => {
  const r = E.rng(61);
  let common = 0, ordered = 0;
  const wc = E.makeWorld({ J: 20, T: 10, rho: 0.6 }), wo = E.makeWorld({ J: 20, T: 20, rho: 0.9, ordered: true });
  for (let k = 0; k < 60; k++) {
    if (E.taperSignal(E.draw(wc, r).data).preferTaper) common++;
    if (E.taperSignal(E.draw(wo, r).data).preferTaper) ordered++;
  }
  assert.ok(common <= 3, `common world tapered ${common}/60`);
  assert.ok(ordered >= 40, `ordered world tapered ${ordered}/60`);
  const { data } = E.draw(wo, r), a = E.fitBLUPAuto(data);
  const ref = a.signal.preferTaper ? E.fitBLUPTaper(data) : E.fitBLUP(data);
  a.rates.forEach((x, j) => close(x, ref.rates[j], 1e-12, `rate ${j}`));
  assert.equal(a.notes.length, 1);
});
test('leave-one-year-out loss (S49): own means score worse than the blend on average; fitBLUPLoyo is the chosen fit', () => {
  const r = E.rng(71), w = E.makeWorld({ T: 6 });
  let own = 0, bs = 0;
  for (let k = 0; k < 40; k++) { const { data } = E.draw(w, r); own += E.loyoLoss(data, E.fitOwn); bs += E.loyoLoss(data, E.fitBS); }
  assert.ok(bs < own, `BS ${bs} vs own ${own}`);
  const { data } = E.draw(E.makeWorld({ J: 10, T: 6, rho: 0.8, ordered: true }), r), f = E.fitBLUPLoyo(data);
  const ref = f.loyo.preferTaper ? E.fitBLUPTaper(data) : E.fitBLUP(data);
  f.rates.forEach((x, j) => close(x, ref.rates[j], 1e-12, `rate ${j}`));
});
test('gain against price (S56–S57): exact plug-in gains on corrBS’s K̂; region variances chosen with a σⱼ spread, pooled mostly without', () => {
  const r = E.rng(81);
  const { data } = E.draw(E.makeWorld({ rho: 0.6 }), r), g = E.gainPrice(data);
  assert.ok(g.gain.corrBSoverBS >= -1e-12 && g.gain.blupOverBlend >= -1e-12 && g.gain.regionVariances >= -1e-12, 'the floor is optimal on K̂ (Core.bestZ_eq, blupWeight_optimal)');
  assert.ok(g.price.regionVariances > 0 && g.price.fitBS > 0);
  const J = data.X.length, ge = E.gainPrice(data, { lawB: 'exact' });
  assert.ok(Math.abs(ge.price.regionVariances - (1 - 1 / J) ** 2 * g.price.regionVariances) < 1e-12 * g.price.regionVariances,
    'law (b): exact = (1 − 1/J)² · bound (Cumulants.ownPrice_sub_pooled_of_balanced, _le_of_balanced)');
  let reg0 = 0, reg2 = 0, n0 = 0, n2 = 0;
  const w0 = E.makeWorld({ T: 10 }), w2 = E.makeWorld({ T: 10, noiseSpread: 2 });
  for (let k = 0; k < 60; k++) {
    const a = E.gainPrice(E.draw(w0, r).data), b = E.gainPrice(E.draw(w2, r).data);
    if (a) { n0++; if (a.verdict === 'region') reg0++; }
    if (b) { n2++; if (b.verdict === 'region') reg2++; }
  }
  assert.ok(reg0 / n0 < 0.4, `equal σⱼ: region ${reg0}/${n0}`);
  assert.ok(reg2 / n2 > 0.6, `σⱼ spread: region ${reg2}/${n2}`);
});
test('Conditional recipes: every branch of BLUP auto and corrBS g/p is reached, and its steps match the recipe on that path', () => {
  const cases = { blupA: [{ J: 20, T: 20, rho: 0.9, ordered: true }, { J: 20, rho: 0.6 }], vcGP: [{ T: 5 }, { T: 10, noiseSpread: 2 }] };
  for (const [id, worlds] of Object.entries(cases)) {
    const seen = new Set();
    for (const params of worlds) {
      const world = E.makeWorld(params), r = E.rng(91);
      for (let k = 0; k < 30; k++) {
        const { data } = E.draw(world, r), fit = E.MODELS[id].fit(data);
        if (seen.has(fit.branch)) continue;
        seen.add(fit.branch);
        checkRecipe(E, id, fit, data);
        assert.ok(E.recipeText(id).includes('(only if'), `${id}: the text marks the conditional steps`);
      }
    }
    const want = id === 'blupA' ? ['taper', 'corrBS'] : ['pooled', 'region'];
    for (const b of want) assert.ok(seen.has(b), `${id}: branch ${b} reached`);
  }
});
test('gain against price: law (a) with and without the kurtosis terms; γL a sensitivity, linear', () => {
  const { data } = E.draw(E.makeWorld({}), E.rng(81));
  const g0 = E.gainPrice(data), g3 = E.gainPrice(data, { gammaL: 3 }), p = g0.price;
  assert.ok(g0.noiseShape && p.fitBSNormal > 0 && p.fitBSPerGammaL > 0);
  assert.ok(Math.abs(p.fitBS - (p.fitBSNormal + p.fitBSNoiseKurt)) < 1e-12, 'γL = 0: normal + noise term');
  assert.equal(Math.sign(p.fitBSNoiseKurt), Math.sign(g0.noiseShape.kurt), 'the noise term has the sign of γ̂N');
  assert.ok(Math.abs(g3.price.fitBS - p.fitBS - 3 * p.fitBSPerGammaL) < 1e-12, 'linear in γL');
  assert.equal(g3.verdict, g0.verdict, 'law (a) does not enter the variance verdict');
});
// ---------------------------------------------------------------- step 4: group levels (PLAN G4, S69)

test('Group world: Var μⱼ = τ², cov within a group = φτ², 0 across (Hierarchical.lean, Bridge 4); trueK carries L', () => {
  const world = E.makeWorld({ groups: 2, phi: 0.6, J: 6, normal: true }), r = E.rng(41), n = 20000;
  const s = { v: 0, w: 0, a: 0 };
  for (let k = 0; k < n; k++) {
    const { levels } = E.draw(world, r), d = levels.map((x) => x - 1);
    s.v += d[0] * d[0]; s.w += d[0] * d[2]; s.a += d[0] * d[1];   // regions 0, 2 share group 0; region 1 is in group 1
  }
  const t2 = world.truth.tau2;
  assert.ok(Math.abs(s.v / n / t2 - 1) < 0.05, `Var ${s.v / n}`);
  assert.ok(Math.abs(s.w / n / t2 - 0.6) < 0.05, `within ${s.w / n}`);
  assert.ok(Math.abs(s.a / n / t2) < 0.05, `across ${s.a / n}`);
  const K = E.trueK(world), K0 = E.trueK(E.makeWorld({ J: 6, normal: true }));
  assert.ok(Math.abs(K[0][2] - K0[0][2] - 0.6 * t2) < 1e-12 && Math.abs(K[0][1] - K0[0][1]) < 1e-12);
});
test('Group floor: the blend z with L minimises the blend MSE; the BLUP with L beats it (Core.blup_optimal)', () => {
  const world = E.makeWorld({ groups: 3, phi: 0.7, J: 9 }), K = E.trueK(world), L = world.truth.L;
  const { b, z } = E.bestBlendWeightsL(K, L);
  for (let j = 0; j < 9; j++) {
    const f = (x) => E.blendMSEL(K, L, b, j, x);
    assert.ok(f(z[j]) <= f(z[j] + 1e-3) && f(z[j]) <= f(z[j] - 1e-3), `z_${j} not optimal`);
    const d = E.blupWeightL(K, L, j), wb = b.map((x, i) => (i === j ? z[j] : 0) + (1 - z[j]) * x);
    assert.ok(Math.abs(d.reduce((a, x) => a + x, 0) - 1) < 1e-9);
    assert.ok(E.linMseL(K, L, j, d) <= E.linMseL(K, L, j, wb) + 1e-12);
    assert.ok(Math.abs(E.linMseL(K, L, j, wb) - f(z[j])) < 1e-12, 'linMseL of the blend weights is the blend MSE');
  }
});
test('Group fit: the first pass is about unbiased (phiTauPooled_unbiasedG), and the recipe matches both branches', () => {
  const world = E.makeWorld({ groups: 3, phi: 0.6, J: 12, T: 6, tau: 0.15 }), r = E.rng(43), n = 300;
  let sl = 0, st = 0;
  const seen = new Set();
  for (let k = 0; k < n; k++) {
    const { data } = E.draw(world, r), g = E.fitGroupLevels(data), f = g.steps.find((x) => x.name === 'first pass').values;
    sl += f[0]; st += f[1];   // the first pass is unbiased (phiTauPooled_unbiasedG); the GLS pass with V̂ from it is not exactly
    if (k < 40) {
      const fit = E.MODELS.grp.fit(data);
      if (seen.has(fit.branch)) continue;
      seen.add(fit.branch);
      checkRecipe(E, 'grp', fit, data);
    }
  }
  const t2 = world.truth.tau2;
  assert.ok(Math.abs(sl / n / (0.4 * t2) - 1) < 0.15, `λ̂ mean ${sl / n} vs ${0.4 * t2}`);
  assert.ok(Math.abs(st / n / (0.6 * t2) - 1) < 0.2, `φτ²^ mean ${st / n} vs ${0.6 * t2}`);
  assert.ok(seen.has('groups'), 'the groups branch is reached');
  const none = E.MODELS.grp.fit(E.draw(E.makeWorld({}), E.rng(1)).data);
  assert.equal(none.branch, 'none', 'no groups in the data: no groups');
});
test('Group world: the group fit beats the BLUP without groups when the shared share is large (S69, statistical)', () => {
  const world = E.makeWorld({ groups: 2, phi: 0.8, J: 10, T: 6, tau: 0.15 });
  const out = E.simulate(world, ['grp', 'blup'], 120, 7);
  assert.ok(out.grp.mse < out.blup.mse, `grp ${out.grp.mse} vs blup ${out.blup.mse}`);
  assert.ok(out.floorBlup.mse <= out.floor.mse * 1.05, 'the group-aware oracle is no worse than the floor blend');
});
test('Group effects (Unequal.groupEffect_eq_blup, NoiseG.mse_groupEffect_blup): the exact MSE formula matches Monte Carlo with the true K, and weights sum to 0', () => {
  const world = E.makeWorld({ groups: 3, phi: 0.6, T: 6 }), t = world.truth, K = E.trueK(world), grp = world.truth.grp;
  const W = E.groupEffects(K, grp, t.phi * t.tau2, null), r = E.rng(17), N = 4000, se = W.map(() => 0);
  W.forEach((e) => close(sum(e.d), 0, 1e-9, 'Σd = 0: unbiased for a mean-zero effect whatever μ'));
  for (let n = 0; n < N; n++) {
    const { data, groupEffects: b } = E.draw(world, r), m = data.X.map((x, j) => sum(x.map((v, s) => v * data.w[j][s])) / sum(data.w[j]));
    W.forEach((e, g) => { se[g] += (sum(e.d.map((x, i) => x * m[i])) - b[g]) ** 2 / N; });
  }
  W.forEach((e, g) => assert.ok(Math.abs(se[g] / e.mse - 1) < 0.08, `group ${g}: MC ${se[g]} vs ${e.mse}`));
  const f = E.fitGroupLevels(E.draw(world, r).data);
  assert.equal(f.groupEffects.length, 3);
  assert.ok(f.groupEffects.every((e) => Number.isFinite(e.est) && e.mse >= 0));
});
test('Nearest PSD table (G2a; ConeProjection.existsUnique_proj_posSemidef): PSD, identity on PSD tables, never further from a PSD truth; corr fits always get K̂ ≻ 0 by theorem', () => {
  const r = E.rng(78), frob = (A, B) => Math.sqrt(A.reduce((s, row, i) => s + row.reduce((t, x, j) => t + (x - B[i][j]) ** 2, 0), 0));
  for (let k = 0; k < 200; k++) {
    const n = 2 + (k % 6);
    const G = Array.from({ length: n }, () => Array.from({ length: n }, () => r.normal()));
    const B = G.map((ri) => G.map((rj) => ri.reduce((s, x, t) => s + x * rj[t], 0) / n));   // PSD truth
    const N = Array.from({ length: n }, () => new Array(n).fill(0));
    for (let i = 0; i < n; i++) for (let j = 0; j <= i; j++) { const x = 1.5 * r.normal(); N[i][j] = x; N[j][i] = x; }
    const A = B.map((row, i) => row.map((x, j) => x + N[i][j]));
    const { P, clipped, moved } = E.projectPSD(A);
    assert.ok(E.isPSD(P), 'projection is PSD');
    assert.ok(frob(P, B) <= frob(A, B) + 1e-9, 'never further from the truth');
    assert.ok(Math.abs(moved - frob(P, A)) < 1e-9);
    if (!clipped) assert.ok(frob(P, A) === 0);
    const again = E.projectPSD(P);
    assert.ok(frob(again.P, P) < 1e-9, 'idempotent');
    assert.ok(frob(E.projectPSD(B).P, B) < 1e-9, 'identity on a PSD table');
  }
  let notPsd = 0;
  // Volumes of different shapes over the years (S78): with T = 3 < J, Σ̂ is not PSD.
  for (const params of [{ J: 8, T: 5, rho: 0.6 }, { J: 12, T: 3, rho: 0.3 }]) {
    const world = E.makeWorld(params), rr = E.rng(7);
    world.w = world.w.map((row) => row.map((x) => x * Math.exp(0.3 * rr.normal())));
    for (let k = 0; k < 40; k++) {
      const { data } = E.draw(world, rr);
      if (!E.isPSD(E.sigmaHat(data).Sig)) notPsd++;
      const f = E.fitCorr(data), st = f.steps.find((s) => s.name === 'damped K̂');
      assert.equal(st.badge, 'proved', 'damped K̂ by theorem');
      assert.ok(!f.flags.thetaLow, 'θ̂ never lowered');
      const t = E.fitCorr(data, { taper: 'distance' }), ts = t.steps.find((s) => s.name === 'tapered K̂');
      if (t.tau2 > 0) assert.equal(ts.badge, 'proved', 'tapered K̂ by theorem when τ̂² > 0');
    }
  }
  assert.ok(notPsd > 0, 'the worlds include draws where Σ̂ is not PSD');
});
test('Volumes vary by year (S79): off is one shape wⱼₜ = aⱼgₜ; on gives each region its own shape, fixed per world', () => {
  const ratio = (w) => w.map((row) => row.map((x, t) => x / w[0][t]));
  const off = E.makeWorld({ J: 6, T: 5 });
  for (const row of ratio(off.w)) for (const x of row) assert.ok(Math.abs(x - row[0]) < 1e-9, 'off: proportional');
  const on = E.makeWorld({ J: 6, T: 5, volNoise: 0.2, volTrend: 0.05 });
  assert.deepEqual(on.w, E.makeWorld({ J: 6, T: 5, volNoise: 0.2, volTrend: 0.05 }).w, 'fixed per world');
  assert.notDeepEqual(on.w, E.makeWorld({ J: 6, T: 5, volNoise: 0.2, volTrend: 0.05, volSeed: 2 }).w, 'volSeed changes it');
  assert.ok(ratio(on.w).some((row) => row.some((x) => Math.abs(x / row[0] - 1) > 0.05)), 'on: not proportional');
  // the floor and the draws use the world's volumes
  const { data } = E.draw(on, E.rng(1));
  assert.deepEqual(data.w, on.w);
  // with T = 3 < J and different shapes, Σ̂ is not PSD (S78), and the corr fit still gets K̂ ≻ 0 by theorem
  const w3 = E.makeWorld({ J: 8, T: 3, volNoise: 0.2, volTrend: 0.05 }), r = E.rng(3);
  let notPsd = 0;
  for (let k = 0; k < 20; k++) {
    const d = E.draw(w3, r).data;
    if (!E.isPSD(E.sigmaHat(d).Sig)) notPsd++;
    assert.equal(E.fitCorr(d).steps.find((s) => s.name === 'damped K̂').badge, 'proved');
  }
  assert.ok(notPsd > 0);
});
test('BS τ̂² under correlation: E τ̂² = τ² − c̄ exactly, and the engine\'s τ̂² agrees on average (Finding 49, S94)', () => {
  const tauOf = (f) => f.steps.find((s) => s.name === 'τ̂²').values[0];
  // equal σ, no groups: the split is −c̄ alone (Model.tauHatBS_unbiased_corr); c̄ by its definition from trueK
  for (const par of [{ rho: 0.3 }, { rho: 0.6, T: 5 }, { rho: 0.6, ordered: true, J: 12 }]) {
    const w = E.makeWorld(par), t = E.bsTauBias(w), K = E.trueK(w), wt = w.w.map((r) => r.reduce((s, x) => s + x, 0));
    let num = 0, den = 0;
    K.forEach((row, i) => row.forEach((k, j) => { if (i !== j) { num += wt[i] * wt[j] * k; den += wt[i] * wt[j]; } }));
    assert.ok(Math.abs(t.cbar - num / den) < 1e-12 && Math.abs(t.Et - (t.tau2 - t.cbar)) < 1e-12 && Math.abs(t.spread) < 1e-12, JSON.stringify(par));
  }
  const w0 = E.bsTauBias(E.makeWorld({}));
  assert.ok(Math.abs(w0.Et - w0.tau2) < 1e-12, 'uncorrelated, common σ: unbiased (Model.tauHatBS_unbiased)');
  // Monte Carlo against the exact mean, with σⱼ spread and groups (all three channels)
  const w = E.makeWorld({ rho: 0.6, noiseSpread: 1, groups: 2, phi: 0.5 }), t = E.bsTauBias(w), r = E.rng(9), n = 4000;
  let s = 0, ss = 0;
  for (let k = 0; k < n; k++) { const x = tauOf(E.fitBS(E.draw(w, r).data)); s += x; ss += x * x; }
  const m = s / n, se = Math.sqrt((ss / n - m * m) / n);
  assert.ok(Math.abs(m - t.Et) < 4 * se, `MC ${m} vs exact ${t.Et} (SE ${se})`);
  assert.ok(t.cbar > 0 && t.groups < 0 && t.spread < 0, 'all three channels lower τ̂² here');
});
test('BLUP against the blend (Finding 45, PlugInMix): no "none extra"; spread S from the fitted rates, safe range (1 − θ)S', () => {
  assert.ok(!E.F.gainPrice.includes('none extra') && !E.F.blupPrice.includes('none extra'));
  assert.ok(E.F.blupPrice.includes('rᵀQr') && /cross term .*unknown/.test(E.F.blupPrice), 'names the weight price and the unknown cross term');
  const r = E.rng(83), { data } = E.draw(E.makeWorld({ rho: 0.6, noiseSpread: 2 }), r), sp = E.blupBlendSpread(data);
  assert.ok(sp && sp.S > 0, 'blend and BLUP differ under correlation and a σⱼ spread');
  const f = E.fitVC(data), wt = data.w.map((x) => x.reduce((a, b) => a + b, 0)), W = wt.reduce((a, b) => a + b, 0);
  sp.blendRates.forEach((x, j) => close(x, f.rates[j], 1e-12, `blend rate ${j}`));
  const fb = E.fitBLUP(data);
  sp.blupRates.forEach((x, j) => close(x, fb.rates[j], 1e-10, `BLUP rate ${j} = fit BLUP on the same K̂`));
  close(sp.S, wt.reduce((a, w, j) => a + w * (sp.blupRates[j] - sp.blendRates[j]) ** 2, 0) / W, 1e-12 * sp.S, 'S as the weighted mean square');
  close(sp.safe(0), sp.S, 1e-15, 'θ = 0: the whole spread'); close(sp.safe(1), 0, 1e-15, 'θ = 1: no loss tolerated'); close(sp.safe(0.5), sp.S / 2, 1e-15);
  assert.ok(sp.gainOnK >= -1e-12, 'on K̂ the BLUP is optimal (blupWeight_optimal)');
  // With no correlation and equal σⱼ the BLUP is the blend (Finding 18): S smaller than with them.
  const sp0 = E.blupBlendSpread(E.draw(E.makeWorld({}), E.rng(5)).data);
  assert.ok(!sp0 || sp0.S < sp.S, `S without correlation ${sp0 && sp0.S} below ${sp.S}`);
});
test('one-step MINQUE τ̂² (S167): unbiased for any prior with the true Σ; equals s² − v on a balanced diagonal; reaches fitVC', () => {
  const J = 6, Sig = Array.from({ length: J }, (_, i) => Array.from({ length: J }, (__, j) => (i === j ? 0.002 * (i + 1) : 0.0005)));
  // exact expectation: E mᵀR²m = tr(R²(Σ + τ²I)) for any prior τ₀², so (E − tr(R²Σ))/tr(R²) = τ²; check it by pushing the true mean through
  const t2 = 0.004, K = Sig.map((row, i) => row.map((x, j) => (i === j ? x + t2 : x)));
  const L = E.cholesky(K), rr = E.rng(11);
  let acc = 0; const n = 20000;
  for (let k = 0; k < n; k++) {
    const z = Array.from({ length: J }, () => rr.normal()), m = L.map((row) => sum(row.map((x, j) => x * z[j])));   // L lower factor: m ~ (0, K)
    acc += E.minqueTau(m.map((x) => x + 1), Sig, 0.001);
  }
  close(acc / n, t2, 2e-4, 'unbiased at prior 0.001');
  const m0 = [1.1, 0.95, 1.02, 0.88, 1.2], v = 0.004, mbar = sum(m0) / 5, diag = m0.map((_, i) => m0.map((__, j) => (i === j ? v : 0)));
  close(E.minqueTau(m0, diag, 0.01), sum(m0.map((x) => (x - mbar) ** 2)) / 4 - v, 1e-10, 'balanced: s² − v at any prior');
  const { data } = E.draw(E.makeWorld({ rho: 0.3 }), E.rng(5));
  const f = E.fitVC(data), p = E.vcEstimate(data, { tau: 'thesis' });
  close(f.tau2, Math.max(E.minqueTau(f.means, p.Sig, Math.max(p.tauRaw, 0)), 0), 1e-12, 'fitVC default τ̂² is the one-step MINQUE started at eq. (39)');
  close(E.fitVC(data, { tau: 'minque' }).tau2, f.tau2, 1e-12, "tau: 'minque' is the default");
  close(E.fitVC(data, { tau: 'thesis' }).tau2, Math.max(p.tauRaw, 0), 1e-12, "tau: 'thesis' keeps eq. (39)");
  assert.equal(E.fitVC(data, { tau: 0.05 }).tau2, 0.05);
  assert.ok(E.fitBLUP(data, { tau: 'minque' }).rates.every(Number.isFinite));
});
test('Fay–Herriot moment τ̂² (literature §10o, S100): solves rᵀ(Σ̂ + τ²I)⁻¹r = J − 1; diagonal equal v gives s² − v; 0 without a root', () => {
  const m = [1.1, 0.95, 1.02, 0.88, 1.2], J = m.length, v = 0.004, mbar = sum(m) / J;
  const diag = m.map((_, i) => m.map((__, j) => (i === j ? v : 0)));
  close(E.fhTau(m, diag), sum(m.map((x) => (x - mbar) ** 2)) / (J - 1) - v, 1e-10, 'balanced: s² − v');
  assert.equal(E.fhTau(m, diag.map((row) => row.map((x) => x * 1e3))), 0, 'no root: 0');
  // unequal, correlated table: the root satisfies the equation
  const Sig = m.map((_, i) => m.map((__, j) => (i === j ? 0.002 * (i + 1) : 0.0008)));
  const t2 = E.fhTau(m, Sig), K = Sig.map((row, i) => row.map((x, j) => (i === j ? x + t2 : x)));
  const Ki1 = E.solve(K, m.map(() => 1)), Kim = E.solve(K, m), mu = sum(Kim) / sum(Ki1);
  close(sum(m.map((x, j) => (x - mu) * (Kim[j] - mu * Ki1[j]))), J - 1, 1e-9, 'Q(τ̂²) = J − 1');
  // the option reaches fitVC and the BLUP
  const { data } = E.draw(E.makeWorld({ rho: 0.3 }), E.rng(5));
  const f = E.fitVC(data, { tau: 'fh' });
  close(f.tau2, Math.max(E.fhTau(f.means, E.vcEstimate(data, { tau: 'thesis' }).Sig), 0), 1e-12, 'fitVC tau: fh');
  assert.ok(E.fitBLUP(data, { tau: 'fh' }).rates.every(Number.isFinite));
});
