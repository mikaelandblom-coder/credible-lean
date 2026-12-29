// app/engine.js: the noise shape (third and fourth cumulants), skew bias, Lomax claims (Findings 35, 47).
// Part of the engine's tests (see engine.test.js). Run: node --test app/engine-noise.test.js
'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const E = require('./engine.js');
const { close, sum } = require('./test-util.js');

test('Noise shape: κ̂ⱼ unbiased for the third cumulant (any distribution, q = 3/2), 0 under normal noise; cross-fitted variance power ≈ 0 where the same-years slope is biased up', () => {
  for (const [params, n] of [[{}, 2000], [{ T: 4, noiseShape: 1 }, 2000], [{ rho: 0.6 }, 1500], [{ normal: true }, 1500]]) {
    const world = E.makeWorld(params), r = E.rng(7), p = world.params;
    const a = Math.sqrt(p.rho), b = Math.sqrt(1 - p.rho), g = p.normal ? 0 : (a ** 3 + b ** 3) * 2 / Math.sqrt(p.noiseShape);
    const k = [], pw = [], ps = [];
    for (let i = 0; i < n; i++) {
      const D = E.noiseDiagnostics(E.draw(world, r).data);
      k.push(D.regions[0].kappa / world.truth.sigmaj2[0] ** 1.5);
      if (D.power) pw.push(D.power.b);
      if (D.powerSame) ps.push(D.powerSame.b);
    }
    const m = sum(k) / n, se = Math.sqrt(sum(k.map((v) => (v - m) ** 2)) / (n - 1) / n);
    assert.ok(Math.abs(m - g) < 4 * se, `${JSON.stringify(params)}: κ̂/σ³ ${m} ± ${se} vs ${g}`);
    assert.ok(pw.length > 0.95 * n, `power defined in ${pw.length} of ${n} draws (needs every μ̂ > 0)`);
    const np = pw.length, mp = sum(pw) / np, sp = Math.sqrt(sum(pw.map((v) => (v - mp) ** 2)) / (np - 1) / np);
    assert.ok(Math.abs(mp) < 0.15 && Math.abs(mp) < 6 * sp + 0.05, `power ${mp} ± ${sp}`);
    if (!p.normal && p.rho === 0) assert.ok(sum(ps) / ps.length > 1, `same-years slope biased up: ${sum(ps) / ps.length}`);
  }
});
test('Lomax claims world: moments of the claim (recursion E Yⁿ⁺¹/E Yⁿ = (n+1)/(α−n−1)), the claim rate keeps mean μ and variance σⱼ²', () => {
  for (const a of [2.5, 3.5, 6]) {
    const M = E.lomaxMoments(a);
    close(M.m2 / M.m1, 2 / (a - 2), 1e-12, 'm2/m1');
    if (a > 3) close(M.m3 / M.m2, 3 / (a - 3), 1e-12, 'm3/m2'); else assert.equal(M.m3, Infinity);
    if (a > 4) close(M.m4 / M.m3, 4 / (a - 4), 1e-12, 'm4/m3'); else assert.equal(M.m4, Infinity);
    const world = E.makeWorld({ lomax: a, noiseSpread: 1 });
    for (let j = 0; j < world.J; j++) {
      const lam = E.claimRate(world, j), sc = world.truth.sigmaj2[j] * M.m1 / (world.truth.mu * M.m2);
      close(lam * sc * M.m1, world.truth.mu, 1e-12, 'mean per vehicle-year');
      close(lam * sc * sc * M.m2, world.truth.sigmaj2[j], 1e-12, 'variance per vehicle-year');
    }
  }
  const w = E.makeWorld({ lomax: 3 });
  assert.ok(Math.abs(E.claimRate(w, 0) - 0.111) < 0.001, 'σ = 6, α = 3: about 0.11 claims per vehicle-year');
});
test('Lomax claim noise has mean 0, variance 1 and the compound Poisson skewness, exactly drawn (n ≤ 200) and split (n > 200)', () => {
  const a = 8, M = E.lomaxMoments(a), r = E.rng(21);
  for (const [n, N] of [[20, 60000], [150, 30000], [2000, 30000]]) {
    let s = 0, ss = 0, s3 = 0;
    for (let k = 0; k < N; k++) { const x = E.claimNoise(r, n, a); s += x; ss += x * x; s3 += x * x * x; }
    const m = s / N, v = ss / N - m * m, g = (s3 / N - 3 * m * v - m ** 3) / v ** 1.5;
    const skew = M.m3 / (Math.sqrt(n) * M.m2 ** 1.5);
    assert.ok(Math.abs(m) < 4 / Math.sqrt(N), `n = ${n}: mean ${m}`);
    assert.ok(Math.abs(v - 1) < 0.04, `n = ${n}: variance ${v}`);
    assert.ok(Math.abs(g - skew) < 0.25 * skew + 0.05, `n = ${n}: skewness ${g} vs ${skew}`);
  }
});
test('Lomax claims world: the floor MSE is unchanged (only two moments enter), and heavy tails (α = 3) run through every fit', () => {
  const world = E.makeWorld({ lomax: 6, rho: 0.5 }), fl = E.floorBlend(world), tau2 = world.truth.tau2;
  const wt = world.w.map(sum), wall = sum(wt);
  const exact = sum(wt.map((x, j) => x * E.blendMSE(fl.K, tau2, fl.b, fl.s2, j, fl.z[j]))) / wall;
  const sim = E.simulate(world, [], 8000, 4).floor;
  assert.ok(Math.abs(sim.mse - exact) < 4 * sim.se, `${sim.mse} ± ${sim.se} vs ${exact}`);
  for (const p of [{ lomax: 3 }, { lomax: 2.2, rho: 0.5, ordered: true, spread: 2, volume: 5000 }]) {
    const res = E.simulate(E.makeWorld(p), ['bs', 'vc', 'blup'], 30, 9);
    for (const [id, x] of Object.entries(res)) if (x && typeof x.mse === 'number') assert.ok(Number.isFinite(x.mse), `${JSON.stringify(p)} ${id}: ${x.mse}`);
  }
});
test('Noise shape: the skew channel cov(σ̂ⱼ², μ̂ⱼ) = Σₛ aₛkₛ Σₜ cₜ(δₜₛ − aₛ)² (Cumulants.covariance_resVar_mean) against Monte Carlo; 0 for normal noise', () => {
  const world = E.makeWorld({}), j = 2, s2 = world.truth.sigmaj2[j], k = Math.pow(s2, 1.5) * 2 / Math.sqrt(world.params.noiseShape);
  const pred = E.skewLink(world.w[j], k, 1.5, s2, 1).cov, r = E.rng(17), N = 20000;
  let sx = 0, sy = 0, sxy = 0;
  for (let n = 0; n < N; n++) {
    const d = E.draw(world, r).data, w = d.w[j], x = d.X[j], ws = sum(w), mu = sum(x.map((v, t) => w[t] * v)) / ws;
    const v = sum(x.map((y, t) => w[t] * (y - mu) ** 2)) / (x.length - 1);
    sx += v; sy += mu; sxy += v * mu;
  }
  const mc = sxy / N - sx * sy / N / N;
  assert.ok(Math.abs(mc / pred - 1) < 0.1, `MC ${mc} vs ${pred}`);
  const D = E.noiseDiagnostics(E.draw(E.makeWorld({ normal: true }), r).data);
  assert.ok(Number.isFinite(D.link) && Number.isFinite(D.powerSkewBias));
});
test('Finding 35: the first-order skew bias (skewBias) predicts the plug-in under-pricing of corrBS; 0 for the pooled BLUP', () => {
  const world = E.makeWorld({ T: 6 }), r = E.rng(23), wt = world.w.map(sum), wall = sum(wt);
  let sim = 0, pred = 0, pool = 0;
  const N = 300;
  for (let n = 0; n < N; n++) {
    const { data } = E.draw(world, r), f = E.fitVC(data), g = E.fitBS(data);
    sim += sum(f.rates.map((x, j) => wt[j] * (x - g.rates[j]))) / wall;   // BS is balanced: portfolio bias 0
    pred += E.skewBias('vc', data).portfolio;
    pool += E.skewBias('blupPool', data).portfolio;
  }
  sim /= N; pred /= N;
  assert.ok(sim < 0 && pred < 0 && Math.abs(pred / sim - 1) < 0.5, `predicted ${pred} vs simulated ${sim}`);
  assert.ok(Math.abs(pool / N) < 0.2 * Math.abs(sim), `pooled σ̂²: small on average, ${pool / N}`);
});
test('Finding 35, ρ̂ channel: the pooled cross-region third moment γ̂ (crossSkew) is ≈ 0 without a shared shock and tends to ρ^(3/2)·skew(η) with many years; vcEstimate’s perturb hook moves one statistic', () => {
  const r = E.rng(29);
  let g0 = 0;
  const w0 = E.makeWorld({ rho: 0 });
  for (let n = 0; n < 200; n++) g0 += E.crossSkew(E.draw(w0, r).data);
  assert.ok(Math.abs(g0 / 200) < 0.03, `γ̂ at ρ = 0: ${g0 / 200}`);
  const w6 = E.makeWorld({ rho: 0.6, T: 100, growth: 0 });
  let g6 = 0;
  for (let n = 0; n < 100; n++) g6 += E.crossSkew(E.draw(w6, r).data);
  close(g6 / 100, Math.pow(0.6, 1.5) * Math.SQRT2, 0.1, 'γ̂ at ρ = 0.6, T = 100');
  const d = E.draw(E.makeWorld({ rho: 0.6 }), r).data, a = E.vcEstimate(d), b = E.vcEstimate(d, { perturb: { own: [2, 1.1] } }), c = E.vcEstimate(d, { perturb: { q: 0.01 } });
  close(b.own[2], 1.1 * a.own[2], 1e-12, 'own scaled'); close(b.own[3], a.own[3], 1e-12, 'others kept');
  close(c.rhoRaw, a.rhoRaw + 0.01, 1e-9, 'ρ̂ shifted'); close(c.own[0], a.own[0], 1e-12, 'variances kept');
});
test('law (a) exact form (Cumulants.bsPrice_of_balanced_cumulants): κ = 0 gives bsPrice_of_balanced, below the old bound; kurtosis terms as in Lean', () => {
  for (const [J, T] of [[2, 2], [8, 10], [30, 4]]) for (const z of [0.3, 0.6, 0.9]) {
    const exact0 = (2 / J) * (1 + (J - 1) / (J * (T - 1))) * (1 - z) / z;
    assert.ok(Math.abs(E.bsPriceLaw(z, J, T, 0, 0) - exact0) < 1e-12, 'bsPrice_of_balanced');
    assert.ok(E.bsPriceLaw(z, J, T, 0, 0) <= (2 / J) * T / (T - 1) * (1 - z) / z + 1e-12, 'bsPrice_le_of_balanced');
    // Lean's bracket: κL/(J s²) + κN/σ⁴ · z²/(JT), s = τ² + σ²/(wT); here τ² = 1, σ²/(wT) = 1/z − 1.
    const tau2 = 1, s = tau2 / z, gL = 1.7, gN = 2.3, kL = gL * tau2 * tau2;
    const lean = (1 - 1 / J) * (1 - z) / z * (2 / (J * (T - 1)) + 2 / (J - 1) + kL / (J * s * s) + gN * z * z / (J * T));
    assert.ok(Math.abs(E.bsPriceLaw(z, J, T, gL, gN) - lean) < 1e-12, 'kurtosis terms');
  }
});
test('noise shape: pooled √w-scaled residuals recover the noise excess kurtosis (gamma shape k: 6/k), ≈ 0 when normal; skewness reads low', () => {
  const avg = (params, n) => {
    const w = E.makeWorld(params), r = E.rng(17); let sk = 0, ku = 0, m = 0;
    for (let k = 0; k < n; k++) { const s = E.noiseShape(E.draw(w, r).data); if (s) { sk += s.skew; ku += s.kurt; m++; } }
    return { skew: sk / m, kurt: ku / m };
  };
  const nrm = avg({ normal: true }, 300), gam = avg({ noiseShape: 2 }, 1000);
  assert.ok(Math.abs(nrm.kurt) < 0.25 && Math.abs(nrm.skew) < 0.1, `normal: ${JSON.stringify(nrm)}`);
  assert.ok(Math.abs(gam.kurt - 3) < 0.5, `gamma(2) kurtosis 3 (one draw's SD ≈ 4.5, mean ≈ 2.8): ${gam.kurt}`);
  assert.ok(gam.skew > 0.9 && gam.skew < Math.SQRT2, `gamma(2) skewness √2, read low: ${gam.skew}`);
  const s = E.noiseShape(E.draw(E.makeWorld({}), E.rng(1)).data);
  assert.ok(Math.abs(s.skewSE - Math.sqrt(6 / s.N)) < 1e-12 && Math.abs(s.kurtSE - Math.sqrt(24 / s.N)) < 1e-12 && s.N === 80);
});
test('shrinking noise shape (params.shrink): skewness ∝ 1/√w, excess kurtosis ∝ 1/w; the noise turns normal with volume', () => {
  const avg = (volume) => {
    const w = E.makeWorld({ shrink: true, volume }), r = E.rng(7); let sk = 0, ku = 0;
    for (let k = 0; k < 600; k++) { const s = E.noiseShape(E.draw(w, r).data); sk += s.skew; ku += s.kurt; }
    return { skew: sk / 600, kurt: ku / 600 };
  };
  const a = avg(5000), b = avg(50000);
  assert.ok(b.kurt < a.kurt / 3 && b.kurt < 0.25, `kurtosis falls ~1/w: ${a.kurt} → ${b.kurt}`);
  assert.ok(b.skew < a.skew / 2 && b.skew < 0.25, `skewness falls ~1/√w: ${a.skew} → ${b.skew}`);
  const world = E.makeWorld({ volume: 50000 }), r = E.rng(7);
  let ku = 0; for (let k = 0; k < 300; k++) ku += E.noiseShape(E.draw(world, r).data).kurt;
  assert.ok(ku / 300 > 2, `without shrink the shape stays (kurtosis 3): ${ku / 300}`);
});
test('Cumulant-layer check (noiseDiagnostics.tweedieSkew): with gamma cells of variance φμ²/w (V = μ², p = 2) the implied skewness p·σ/(μ√w) matches ĝ', () => {
  const r = E.rng(41), J = 20, T = 10, w = 50, phi = 1;
  let g = 0, gt = 0, n = 0;
  for (let s = 0; s < 40; s++) {
    const mu = Array.from({ length: J }, (_, j) => 0.4 * Math.exp(1.6 * j / (J - 1)));
    const data = { w: mu.map(() => Array(T).fill(w)), X: mu.map((m) => Array.from({ length: T }, () => m + m * Math.sqrt(phi / w) * r.unit(w / phi))) };
    const D = E.noiseDiagnostics(data);
    if (D.tweedieSkew == null) continue;
    g += D.skew; gt += D.tweedieSkew; n++;
  }
  g /= n; gt /= n;
  // pooled as ĝ (mean κ over (mean σ²)^(3/2)), with κⱼ = 2σⱼ⁴/(μⱼ√w) = 2μⱼ³φ²/√w and σⱼ² = φμⱼ²
  const mu = Array.from({ length: J }, (_, j) => 0.4 * Math.exp(1.6 * j / (J - 1)));
  const want = 2 * phi ** 2 * sum(mu.map((m) => m ** 3)) / J / Math.sqrt(w) / Math.pow(phi * sum(mu.map((m) => m * m)) / J, 1.5);
  assert.ok(n > 30, `power defined in ${n} draws`);
  assert.ok(Math.abs(gt / want - 1) < 0.25, `implied ${gt} vs ${want}`);
  assert.ok(Math.abs(gt / g - 1) < 0.35, `implied ${gt} vs ĝ ${g}`);
});
test('Cross term of the BS plug-in (Cumulants.crossTerm_bs_of_cumulants): equal volumes give the balanced closed form −2(1 − 1/J)z(1 − z)(γL + γN/T)/J·(1 − z)τ²', () => {
  for (const [J, T, wv, s2, t2] of [[8, 10, 50, 36, 0.01], [4, 3, 7, 2, 0.3], [20, 5, 500, 36, 0.002]]) {
    const w = Array.from({ length: J }, () => Array(T).fill(wv)), z = t2 / (t2 + s2 / (wv * T));
    for (let j = 0; j < J; j += 3) {
      const c = E.crossTermBS(w, s2, t2, j), base = -2 * (1 - 1 / J) * z * (1 - z) / J * (1 - z) * t2;
      close(c.level * t2 * t2, base, 1e-9, 'level part, γL = 1');
      close(c.noise * s2 * s2, base / T, 1e-9, 'noise part, γN = 1');
    }
  }
  // Finding 39: unequal volumes where the noise part is positive (one region's volume in one year)
  const w = [[1000, 1, 1, 1], [50, 50, 50, 50], [50, 50, 50, 50], [50, 50, 50, 50]];
  assert.ok(E.crossTermBS(w, 36, 0.01, 0).noise > 0, 'noise part > 0 for the concentrated region');
});
test('Finding 47 (VcW.integral_vcWCorr_equal, integral_vcWCorr): the corrected Wⱼ coefficients; equal volumes give (T−1)³/(T(T−2)(T−3)) and −2/(T(T−3)); Monte Carlo E[λW + μσ̂⁴] ≈ Var σ̂² with unequal volumes and gamma noise', () => {
  for (const T of [4, 5, 10]) {
    const c = E.vcWCoef(Array(T).fill(300));
    assert.ok(Math.abs(c.lam - (T - 1) ** 3 / (T * (T - 2) * (T - 3))) < 1e-9 && Math.abs(c.mu + 2 / (T * (T - 3))) < 1e-9, `T = ${T}: ${c.lam}, ${c.mu}`);
  }
  const c3 = E.vcWCoef([300, 300, 300]);
  assert.ok(Math.abs(c3.lam - 2) < 1e-9 && c3.mu === 0, 'T = 3: normal part only, λ = (T−1)/(T−2)');
  const w = [200, 800, 400, 1500, 300, 600], T = w.length, ws = w.reduce((a, b) => a + b), { lam, mu } = E.vcWCoef(w), r = E.rng(5);
  let sW = 0, s1 = 0, s2 = 0;
  const N = 40000;
  for (let n = 0; n < N; n++) {
    const X = w.map((x) => Math.sqrt(36 / x) * r.skewed(2)), m = X.reduce((z, x, t) => z + w[t] * x, 0) / ws;
    const u = X.map((x, t) => w[t] * (x - m) ** 2 * T / (T - 1)), s = u.reduce((a, b) => a + b) / T;
    sW += lam * u.reduce((z, x) => z + (x - s) ** 2, 0) / (T * (T - 1)) + mu * s * s; s1 += s; s2 += s * s;
  }
  const v = s2 / N - (s1 / N) ** 2;
  assert.ok(Math.abs(sW / N / v - 1) < 0.06, `E W̃ / Var σ̂² = ${sW / N / v}`);
});

// Finding 109's check for the BS fit the app runs: the closed form `crossTermBS` against the cross term computed from the moment tables
// with no closed form (the plug-in's weights linearised in the statistics θ = (P, B) of the fit, `studies/runs/cross-term.js` style):
// 2E[AⱼBⱼ] = 2 Σₖ Σₘ cₘ [2(aᵀC uₘ)(gₖᵀC uₘ) + Σₚ aₚ gₖₚ uₘₚ² κₚ], primitives (levels, cells), a = the plug-in rate's weights minus the target.
function crossNumeric(w, s2, t2, gL, gN, j) {
  const J = w.length, T = w[0].length, W = w.map(sum), Wall = sum(W), a = w.map((r, i) => r.map((x) => x / W[i])), n = J + J * T, cell = (i, t) => J + i * T + t;
  const Cd = new Float64Array(n), kap = new Float64Array(n);
  for (let i = 0; i < J; i++) { Cd[i] = t2; kap[i] = gL * t2 * t2; for (let t = 0; t < T; t++) { Cd[cell(i, t)] = s2 / w[i][t]; kap[cell(i, t)] = gN * s2 * s2 / (w[i][t] ** 2); } }
  const pull = (beta) => { const v = new Float64Array(n); for (let i = 0; i < J; i++) { v[i] = beta[i]; for (let t = 0; t < T; t++) v[cell(i, t)] = beta[i] * a[i][t]; } return v; };
  const stats = [[], []];
  for (let i = 0; i < J; i++) for (let t = 0; t < T; t++) { const u = new Float64Array(n); for (let s = 0; s < T; s++) u[cell(i, s)] = (s === t ? 1 : 0) - a[i][s]; stats[0].push({ c: w[i][t] / (J * (T - 1)), u }); }
  for (let i = 0; i < J; i++) stats[1].push({ c: W[i], u: pull(W.map((x, l) => (l === i ? 1 : 0) - x / Wall)) });
  const EQ = stats.map((S) => S.reduce((acc, { c, u }) => { let q = 0; for (let p = 0; p < n; p++) q += u[p] * u[p] * Cd[p]; return acc + c * q; }, 0));
  const cc = Wall - sum(W.map((x) => x * x)) / Wall;
  const weights = (th) => {
    const z = W.map((x) => x / (x + th[0] / ((th[1] - (J - 1) * th[0]) / cc))), zs = sum(z), b = z.map((x) => x / zs);
    return z.map((zj, r) => b.map((bi, i) => (i === r ? zj : 0) + (1 - zj) * bi));
  };
  const D = weights(EQ), av = pull(D[j]); av[j] -= 1;
  let cross = 0;
  for (let k = 0; k < 2; k++) {
    const h = 1e-6 * EQ[k], tp = EQ.slice(), tm = EQ.slice(); tp[k] += h; tm[k] -= h;
    const Dp = weights(tp)[j], Dm = weights(tm)[j], g = pull(Dp.map((x, i) => (x - Dm[i]) / (2 * h)));
    for (const { c, u } of stats[k]) {
      let aCu = 0, gCu = 0, kk = 0;
      for (let p = 0; p < n; p++) if (u[p] !== 0) { aCu += av[p] * Cd[p] * u[p]; gCu += g[p] * Cd[p] * u[p]; kk += av[p] * g[p] * u[p] * u[p] * kap[p]; }
      cross += 2 * c * (2 * aCu * gCu + kk);
    }
  }
  return cross;
}
test('Cross term of the BS plug-in, any volumes: the closed form equals the moment-table computation (level and noise parts) for the fit the app runs', () => {
  const unbalanced = Array.from({ length: 5 }, (_, j) => Array.from({ length: 4 }, (_, t) => 30 * Math.pow(16, j / 4 - 0.5) * (1 + 0.5 * ((j + t) % 3))));
  for (const [w, s2, t2] of [[unbalanced, 36, 0.02], [unbalanced, 4, 0.5], [[[1000, 1, 1, 1], [50, 50, 50, 50], [50, 50, 50, 50]], 36, 0.01]]) {
    for (let j = 0; j < w.length; j++) {
      const c = E.crossTermBS(w, s2, t2, j);
      const L = crossNumeric(w, s2, t2, 1, 0, j), N = crossNumeric(w, s2, t2, 0, 1, j);
      close(c.level * t2 * t2, L, 1e-5 * (Math.abs(L) + 1e-9), `level part, region ${j}`);
      close(c.noise * s2 * s2, N, 1e-5 * (Math.abs(N) + 1e-9), `noise part, region ${j}`);
    }
  }
});

test('bsSE (Finding 108): Gaussian σ̂² has variance 2σ⁴/(J(T−1)) with equal volumes; kurtosis raises it; Monte Carlo of fitBS with skewed noise and levels agrees', () => {
  const J = 6, T = 5, s2 = 4, t2 = 0.5, w = Array.from({ length: J }, () => Array(T).fill(10));
  const g = E.bsSE(w, s2, t2, 0, 0);
  close(g.sigma2 ** 2, 2 * s2 * s2 / (J * (T - 1)), 1e-10, 'Var σ̂² Gaussian');
  assert.deepEqual(g.gaussian, { sigma2: g.sigma2, tau2: g.tau2 });
  const k = E.bsSE(w, s2, t2, 2, 3);
  assert.ok(k.sigma2 > g.sigma2 && k.tau2 > g.tau2);
  // Monte Carlo, unequal volumes, centred gamma noise (excess kurtosis 6/shape) and gamma levels
  const wu = Array.from({ length: J }, (_, j) => Array.from({ length: T }, (_, t) => 6 + 5 * ((j + 2 * t) % 4)));
  const r = E.rng(5), shN = 2, shL = 3, gN = 6 / shN, gL = 6 / shL, N = 6000, pred = E.bsSE(wu, s2, t2, gL, gN);
  const draw = (sh) => (r.unit(sh, false));
  const sg = [], tu = [];
  for (let i = 0; i < N; i++) {
    const L = wu.map(() => Math.sqrt(t2) * draw(shL)), X = wu.map((row, j) => row.map((x) => 1 + L[j] + Math.sqrt(s2 / x) * draw(shN)));
    const f = E.fitBS({ X, w: wu }); sg.push(f.sigma2); tu.push(f.tau2 === 0 ? NaN : f.tau2);
  }
  const sd = (v) => { const m = sum(v) / v.length; return Math.sqrt(sum(v.map((x) => (x - m) ** 2)) / (v.length - 1)); };
  assert.ok(Math.abs(sd(sg) / pred.sigma2 - 1) < 0.1, `σ̂²: MC ${sd(sg)} vs ${pred.sigma2}`);
  const ok = tu.filter(Number.isFinite);
  assert.ok(ok.length > 0.97 * N, 'τ̂² rarely truncated here');
  assert.ok(Math.abs(sd(ok) / pred.tau2 - 1) < 0.12, `τ̂²: MC ${sd(ok)} vs ${pred.tau2}`);
});

test('opts.pull (Finding 155, not a default): σ̃ⱼ² stays within the factor Hⱼ = 1 + √(Aⱼ + Cⱼκ̄/σ̂⁴) of the own σ̂ⱼ²; unchanged where the default already does; no bound at σ̂ⱼ² = 0', () => {
  const opt = { vcW: 'kappa', tau: 'minque' };
  for (const params of [{ T: 5, noiseSpread: 2 }, { T: 3, noiseSpread: 1, rho: 0.6 }, { T: 10, noiseSpread: 0 }, { T: 5, minT: 3, noiseSpread: 2 }]) {
    const world = E.makeWorld(params), r = E.rng(11);
    let bound = 0;
    for (let i = 0; i < 40; i++) {
      const { data } = E.draw(world, r), a = E.vcEstimate(data, opt), b = E.vcEstimate(data, { ...opt, pull: true });
      a.own.forEach((x, j) => {
        const { A, C } = E.vcKappaCoef(data.w[j]), H = 1 + Math.sqrt(A + C * a.kappa / a.pooled ** 2);
        assert.ok(b.s2[j] <= H * x * (1 + 1e-12) && x <= H * b.s2[j] * (1 + 1e-12));
        if (a.s2[j] <= H * x && x <= H * a.s2[j]) assert.equal(a.s2[j], b.s2[j]); else bound++;
      });
      assert.ok(E.fitVC(data, { ...opt, pull: true }).rates.every(Number.isFinite));
    }
    if (params.noiseSpread === 2) assert.ok(bound > 0);
  }
  const X = [[1, 1, 1, 1], [0.5, 1.2, 0.9, 1.6], [1.3, 0.7, 1.1, 0.8]], w = X.map((x) => x.map(() => 10));   // region 1: σ̂² = 0
  assert.equal(E.vcEstimate({ X, w }, { ...opt, pull: true }).s2[0], E.vcEstimate({ X, w }, opt).s2[0]);
});

test('opts.oneWeight (Finding 163, not a default): one weight in [0, 1] for all regions, and the fit returns numbers', () => {
  const opt = { vcW: 'kappa', tau: 'minque' }, r = E.rng(11);
  for (const noiseSpread of [0, 2]) {
    const world = E.makeWorld({ J: 8, T: 5, noiseSpread });
    for (let k = 0; k < 20; k++) {
      const { data } = E.draw(world, r), a = E.vcEstimate(data, opt), b = E.vcEstimate(data, { ...opt, oneWeight: Math.max(a.tauRaw, 0) });
      const pool = a.own.reduce((x, y) => x + y, 0) / a.own.length, om = b.s2.map((x, j) => (x - pool) / (b.own[j] - pool));
      om.forEach((x) => assert.ok(x > -1e-9 && x < 1 + 1e-9 && Math.abs(x - om[0]) < 1e-6));
      assert.ok(E.fitVC(data, { ...opt, oneWeight: Math.max(a.tauRaw, 0) }).rates.every(Number.isFinite));
    }
  }
});

test('corrBS/4 (S268): the pull does not depend on units, order or tiny volume differences, equal volumes included', () => {
  const r = E.rng(17), top = (a) => Math.max(...a.map(Math.abs)), OPT = (vcW) => ({ vcW, tau: 'minque' });
  for (const vcW of ['within', 'volumes']) for (const T of [3, 5]) for (let k = 0; k < 15; k++) {
    const X = Array.from({ length: 40 }, () => { const l = 10 + r.unit(4), s = r() < 0.5 ? 1 : 2; return Array.from({ length: T }, () => l + s * r.unit(1)); }), w = X.map((x) => x.map(() => 1));
    const f = (d) => { const v = E.fitVC(d, OPT(vcW)), z = E.vcEstimate(d, OPT(vcW)).zeta; return { r: v.rates, z }; }, a = f({ X, w });
    const same = (b, tol, back) => { assert.ok(top(a.z.map((z, j) => z - (back ? b.z[39 - j] : b.z[j]))) < tol); assert.ok(top(a.r.map((x, j) => x - (back ? b.r[39 - j] : b.r[j]))) < 10 * tol); };
    const u = f({ X: X.map((x) => x.map((y) => 1e6 * y)), w: w.map((x) => x.map((v) => 7 * v)) }); u.r = u.r.map((x) => x / 1e6);
    same(u, 1e-7); same(f({ X: X.slice().reverse(), w }), 1e-7, true);
    same(f({ X, w: w.map((x) => { const e = 1 + 1e-7 * r(); return x.map(() => e); }) }), 1e-4);
  }
});

test('withinCoef: N/det is unbiased for κ with unequal volumes (exact on a two-point noise law), det = 0 at three equal volumes', () => {
  assert.ok(Math.abs(E.withinCoef([1, 1, 1]).det) < 1e-12);
  // cells X = e/√w-scaled two-point draws with variance s/w and fourth cumulant k/w³: P(high) solves it per cell; all 2⁴ outcomes summed
  const w = [1, 2, 5, 1.5], s = 1, k = 3, f = E.withinCoef(w), T = 4, W = 9.5;
  const cell = w.map((v) => { const ex = k / v / (s * s), pq = 1 / (ex + 6), p = (1 - Math.sqrt(1 - 4 * pq)) / 2, sd = Math.sqrt(s / v); return [[sd * Math.sqrt((1 - p) / p), p], [-sd * Math.sqrt(p / (1 - p)), 1 - p]]; });
  let mean = 0;
  for (let i = 0; i < 16; i++) {
    const pick = cell.map((c, t) => c[(i >> t) & 1]), P = pick.reduce((a, c) => a * c[1], 1), m = pick.reduce((a, c, t) => a + w[t] * c[0], 0) / W;
    const u = pick.map((c, t) => w[t] * (c[0] - m) ** 2), own = u.reduce((a, b) => a + b) / (T - 1), R = u.reduce((a, x) => a + (x * T / (T - 1) - own) ** 2, 0) / (T * (T - 1));
    mean += P * ((1 + f.A) * R - f.e1 * own * own) / f.det;
  }
  assert.ok(Math.abs(mean - k) < 1e-9, `${mean}`);
});

test('corrBS/5 (S270): corrBS/4 from 4 years on; steady with 2 and 3 years; equal volumes with 3 years call the whole excess spread true', () => {
  const r = E.rng(23), top = (a) => Math.max(...a.map(Math.abs));
  const make = (T, vol) => { const X = Array.from({ length: 40 }, () => { const l = 10 + r.unit(4), s = r() < 0.5 ? 1 : 3; return Array.from({ length: T }, () => l + s * r.unit(1)); }); return { X, w: X.map((x) => { const v = vol(); return x.map(() => v); }) }; };
  for (const T of [4, 7]) { const d = make(T, () => 1 + r()); assert.deepEqual(E.FITS['corrBS/5'](d).rates, E.FITS['corrBS/4'](d).rates); }
  for (const vcW of ['within-true', 'within-skew']) for (const T of [2, 3]) for (let k = 0; k < 15; k++) {
    const { X, w } = make(T, () => 1), z = (d) => E.vcEstimate(d, { vcW, tau: 'minque' }).zeta, a = z({ X, w });
    const same = (b, tol, back) => assert.ok(top(a.map((x, j) => x - (back ? b[39 - j] : b[j]))) < tol);
    same(z({ X: X.map((x) => x.map((y) => 1e6 * y)), w: w.map((x) => x.map((v) => 7 * v)) }), 1e-7); same(z({ X: X.slice().reverse(), w }), 1e-7, true);
    same(z({ X, w: w.map((x) => { const e = 1 + 1e-7 * r(); return x.map(() => e); }) }), 1e-4);
  }
  const d = make(3, () => 2), v = E.vcEstimate(d, { vcW: 'within-true', tau: 'minque' }), c = v.pooled, M = (v.own.reduce((s, x) => s + (x - c) ** 2, 0) / 40 - c * c) / 2;   // A = 1 at three equal volumes
  assert.ok(M > 0 && Math.abs(v.betweenRaw / M - 1) < 1e-9 && v.kappa < 1e-9 * c * c);
});

test('thirdSquared: products of two regions are unbiased for κ₃² with unequal volumes (exact on a two-point noise law)', () => {
  // cells with variance s/w and third cumulant k/w²: two regions of 3 cells, all 2⁶ outcomes summed; other levels in the two regions
  const w = [[1, 2, 5], [3, 1, 1.5]], s = 1, k = 1.7;
  const cell = w.flat().map((v) => { const sk = k / Math.sqrt(v), p = (1 - sk / Math.sqrt(sk * sk + 4)) / 2, sd = Math.sqrt(s / v); return [[sd * Math.sqrt((1 - p) / p), p], [-sd * Math.sqrt(p / (1 - p)), 1 - p]]; });
  let mean = 0;
  for (let i = 0; i < 64; i++) { const pick = cell.map((c, t) => c[(i >> t) & 1]), P = pick.reduce((a, c) => a * c[1], 1), x = pick.map((c) => c[0]); mean += P * E.thirdSquared({ X: [x.slice(0, 3), x.slice(3).map((y) => y + 4)], w }, 1); }
  assert.ok(Math.abs(mean - k * k) < 1e-9, `${mean}`);
  assert.equal(E.thirdSquared({ X: [[1, 2], [3, 5]], w: [[1, 1], [1, 1]] }, 1), 0);
});
