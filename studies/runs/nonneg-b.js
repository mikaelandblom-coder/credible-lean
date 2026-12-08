// S145 (Deep Review lead 3): does constraining the portfolio weights to b_j ≥ 0 remove z_j < 0, and how does it compare
// with correlation damping of K̂ in short, near-singular histories (T = 3–5, J = 5–20, ρ up to 0.9)?
//
// Part 1 (algebra, true K): with b the GLS weights under b ≥ 0 (KKT: Kb = s²·1 + λ, λ ≥ 0, λⱼbⱼ = 0, s² = bᵀKb) and the best z for
//   those b (L = τ²I), the numerator of z is B − C = τ²(1 − bⱼ) − λⱼ. So zⱼ ≥ 0 for every cohort with bⱼ > 0 (λⱼ = 0, bⱼ ≤ 1), and
//   zⱼ < 0 only for an excluded cohort (bⱼ = 0) whose multiplier λⱼ = (Kb)ⱼ − bᵀKb exceeds τ². A random search of true K's
//   (equicorrelated noise, unequal volumes and σⱼ) checks the identity and looks for zⱼ < 0 and zⱼ > 1.
// Part 2 (fits on draws): for each world, the same draws through
//   BS | GLS on K̂(θ) | GLS on K̂(θ) with b ≥ 0 (z by the general formula, and z clipped to [0,1]) | BLUP on K̂(θ), θ ∈ {1, 0.5, θ̂ (corr rule)}.
//   Entries: exposure-weighted MSE in % of the oracle BLUP (true K, true τ²); then the share of draws with any z < 0 / any z > 1.
// Run: node studies/runs/nonneg-b.js [draws] [--jobs=k]
'use strict';
const E = require('../../app/engine.js');
const L = require('./lib.js');
const sum = (a) => a.reduce((s, x) => s + x, 0);
const { N, jobs } = L.args({ N: 400 });

/** min bᵀKb s.t. Σb = 1, b ≥ 0 by an active set; KKT-checked. Returns { b, lam, s2 } with λᵢ = (Kb)ᵢ − bᵀKb. */
function nnGLS(K) {
  try { return nnGLSraw(K); } catch (e) {   // singular K̂ (e.g. τ̂² = 0 and a rank-deficient table): a tiny relative ridge
    const J = K.length, eps = 1e-8 * sum(K.map((row, i) => row[i])) / J;
    return nnGLSraw(K.map((row, i) => row.map((x, k) => x + (i === k ? eps : 0))));
  }
}
function nnGLSraw(K) {
  const J = K.length;
  let S = Array.from({ length: J }, (_, i) => i);
  let b = null;
  for (let it = 0; it < 4 * J + 20; it++) {
    const sub = S.map((i) => S.map((k) => K[i][k])), u = E.solve(sub, new Array(S.length).fill(1)), tot = sum(u);
    const bs = u.map((x) => x / tot);
    const neg = bs.reduce((a, x, k) => (x < bs[a] ? k : a), 0);
    if (bs[neg] < 0) { S = S.filter((_, k) => k !== neg); continue; }
    b = new Array(J).fill(0); S.forEach((i, k) => { b[i] = bs[k]; });
    const Kb = K.map((row) => sum(row.map((x, i) => x * b[i]))), s2 = sum(b.map((x, i) => x * Kb[i]));
    let worst = -1e-12, wi = -1;
    for (let i = 0; i < J; i++) if (!S.includes(i) && Kb[i] - s2 < worst) { worst = Kb[i] - s2; wi = i; }
    if (wi < 0) return { b, lam: Kb.map((x) => x - s2), s2 };
    S.push(wi);
  }
  // no convergence (degenerate K): fall back to the weights of the last pass, clipped
  const bc = b ? b.map((x) => Math.max(x, 0)) : new Array(J).fill(1 / J), t = sum(bc), bb = bc.map((x) => x / t);
  const Kb = K.map((row) => sum(row.map((x, i) => x * bb[i]))), s2 = sum(bb.map((x, i) => x * Kb[i]));
  return { b: bb, lam: Kb.map((x) => x - s2), s2, failed: true };
}

/** Best z for weights b (any b with Σb = 1) when L = τ²I: z = (B − C)/(A + B − 2C), as Core.bestZ on these moments. */
function bestZ(K, tau2, b) {
  const J = K.length, Kb = K.map((row) => sum(row.map((x, i) => x * b[i]))), bKb = sum(b.map((x, i) => x * Kb[i]));
  return b.map((bj, j) => {
    const A = K[j][j] - tau2, B = bKb - 2 * tau2 * bj + tau2, C = Kb[j] - tau2 * bj, g = A + B - 2 * C;
    return g > 1e-300 ? (B - C) / g : 0;
  });
}

const rates = (m, z, b) => { const mu = sum(m.map((x, i) => b[i] * x)); return m.map((x, j) => z[j] * x + (1 - z[j]) * mu); };
const clip = (z) => z.map((x) => Math.min(Math.max(x, 0), 1));

function part1() {
  // random true K: equicorrelated noise with unequal variances (σⱼ² spread, volumes unequal), τ² small or large
  const r = E.rng(145), out = [];
  for (const J of [3, 5, 10, 20]) {
    let n = 0, idErr = 0, neg = 0, over = 0, negIdx = 0, excl = 0, nExcl = 0, maxLam = 0;
    for (let k = 0; k < 4000; k++) {
      const rho = [0.3, 0.6, 0.9, -1 / (J - 1) * 0.9][k % 4] , tau2 = Math.exp(-6 + 6 * r()), v = Array.from({ length: J }, () => Math.exp(2.5 * (r() - 0.5) * 2));
      // add a random common-shock block structure on half of the cohorts for non-equicorrelated cases
      const blk = (i) => (k % 8 >= 4 ? (i % 2) : 0);
      const K = v.map((vi, i) => v.map((vk, j) => (i === j ? vi + tau2 : Math.sqrt(vi * vk) * (blk(i) === blk(j) ? rho : rho * 0.3))));
      if (!E.cholesky(K)) continue;
      n++;
      const { b, lam } = nnGLS(K), z = bestZ(K, tau2, b);
      const Kb = K.map((row) => sum(row.map((x, i) => x * b[i]))), s2 = sum(b.map((x, i) => x * Kb[i]));
      const den = b.map((_, j) => (K[j][j] - tau2) + (s2 - 2 * tau2 * b[j] + tau2) - 2 * (Kb[j] - tau2 * b[j]));
      b.forEach((bj, j) => {
        if (den[j] > 1e-12) idErr = Math.max(idErr, Math.abs(z[j] - (tau2 * (1 - bj) - lam[j]) / den[j]));
        if (bj > 1e-9) { nExcl += 0; if (z[j] < -1e-9) negIdx++; } else { excl++; }
        if (z[j] < -1e-9) neg++;
        if (z[j] > 1 + 1e-9) over++;
        maxLam = Math.max(maxLam, lam[j] / tau2);
      });
    }
    out.push(`J=${String(J).padEnd(2)} worlds ${n}  max|z − (τ²(1−b)−λ)/g| ${idErr.toExponential(1)}  cohorts excluded (b=0): ${excl}  z<0: ${neg} (with b>0: ${negIdx})  z>1: ${over}`);
  }
  // the app's worlds (equicorrelated noise, volumes spread 1, σⱼ equal or spread): true K, cohorts with b = 0 and z < 0
  for (const noiseSpread of [0, 1]) {
    let n = 0, excl = 0, neg = 0, over = 0, negAndExcl = 0;
    for (const J of [5, 10, 20]) for (const T of [3, 5, 10]) for (const rho of [0.3, 0.6, 0.9]) for (const tau of [0.05, 0.1, 0.2]) {
      const world = E.makeWorld({ J, T, rho, tau, noiseSpread, volume: 500, spread: 1 }), K = E.trueK(world), tau2 = world.truth.tau2;
      const { b } = nnGLS(K), z = bestZ(K, tau2, b); n++;
      b.forEach((bj, j) => { if (bj < 1e-9) excl++; if (z[j] < -1e-9) { neg++; if (bj < 1e-9) negAndExcl++; } if (z[j] > 1 + 1e-9) over++; });
    }
    out.push(`app worlds, noiseSpread ${noiseSpread}: ${n} worlds (J 5–20, T 3–10, ρ .3–.9, τ .05–.2): cohorts with b = 0: ${excl}, z < 0: ${neg} (all with b = 0: ${negAndExcl === neg}), z > 1: ${over}`);
  }
  return out;
}

// part 2 ---------------------------------------------------------------------------------------------------
const THETAS = [['θ=1', { theta: 1 }], ['θ=½', { theta: 0.5 }], ['θ̂', { thetaRule: 'corr' }]];
const worlds = L.grid({ T: [3, 4, 5], J: [5, 10, 20], rho: [0.3, 0.6, 0.9] });

function oneWorld(p) {
  const world = E.makeWorld({ J: p.J, T: p.T, rho: p.rho, volume: 500, spread: 1 }), fl = E.floorBlend(world), r = E.rng(145);
  const Dstar = fl.K.map((_, j) => E.blupWeight(fl.K, world.truth.tau2, j));
  const ids = ['BS'];
  for (const [t] of THETAS) ids.push(`GLS ${t}`, `b≥0 ${t}`, `b≥0 clip ${t}`, `BLUP ${t}`);
  const S = Object.fromEntries(ids.concat(['oracle', 'blend*']).map((k) => [k, []]));
  const zneg = Object.fromEntries(ids.map((k) => [k, 0])), zover = Object.fromEntries(ids.map((k) => [k, 0])), nzneg = Object.fromEntries(ids.map((k) => [k, 0]));
  const fb = { n: 0, tauZero: 0, exclShare: 0 };
  for (let k = 0; k < N; k++) {
    const { levels, data } = E.draw(world, r), se = (x) => E.weightedSE(data, x, levels), m = E.cohortMeans(data).m;
    S.oracle.push(se(Dstar.map((d) => sum(d.map((x, i) => x * m[i])))));
    S['blend*'].push(se(fl.apply(data).rates));
    const bs = E.fitBS(data); S.BS.push(se(bs.rates));
    zneg.BS += bs.z.some((x) => x < 0); zover.BS += bs.z.some((x) => x > 1);
    for (const [t, o] of THETAS) {
      let f; try { f = E.fitCorr(data, o); } catch (e) { f = E.fitCorr(data, { theta: 0 }); fb.n++; }
      const K = f.K, tau2 = f.tau2, g = E.bestBlendWeights(K, tau2), nn = nnGLS(K), zn = bestZ(K, tau2, nn.b);
      if (t === 'θ̂') fb.exclShare += nn.b.filter((x) => x < 1e-9).length / p.J;
      const rec = (id, z, b) => { S[id].push(se(rates(m, z, b))); zneg[id] += z.some((x) => x < 0); zover[id] += z.some((x) => x > 1); nzneg[id] += z.filter((x) => x < 0).length / z.length; };
      rec(`GLS ${t}`, g.z, g.b);
      rec(`b≥0 ${t}`, zn, nn.b);
      rec(`b≥0 clip ${t}`, clip(zn), nn.b);
      S[`BLUP ${t}`].push(se(K.map((_, j) => sum(E.blupWeight(K, tau2, j).map((x, i) => x * m[i])))));
    }
  }
  const o = L.meanSE(S.oracle).m;
  return { p, ids, o, mse: Object.fromEntries(ids.map((k) => [k, 100 * L.meanSE(S[k]).m / o])), blend: 100 * L.meanSE(S['blend*']).m / o,
    se: Object.fromEntries(ids.map((k) => [k, 200 * L.paired(S[k], S.oracle).se / o])),
    zneg: Object.fromEntries(ids.map((k) => [k, zneg[k] / N])), zover: Object.fromEntries(ids.map((k) => [k, zover[k] / N])), fb: { n: fb.n / (N * THETAS.length), excl: fb.exclShare / N } };
}

L.mapWorlds(__filename, worlds, oneWorld, jobs, (p) => p.J ** 3).then((res) => {
  console.log('Part 1: true K, b ≥ 0 (algebra z = (τ²(1−b) − λ)/g; random equicorrelated / block worlds)');
  part1().forEach((l) => console.log('  ' + l));
  console.log(`\nPart 2: J regions × T years, common ρ; volume 500, spread 1; ${N} draws per world; MSE in % of the oracle BLUP (± 2 SE of the paired difference to it)`);
  const ids = res[0].ids;
  console.log('world         | oracle blend* | ' + ids.join(' | '));
  for (const r of res) {
    const name = `J=${String(r.p.J).padEnd(2)} T=${r.p.T} ρ=${r.p.rho}`;
    console.log(`${name.padEnd(13)} | ${r.blend.toFixed(0).padStart(6)} | ` + ids.map((k) => r.mse[k].toFixed(0).padStart(k.length)).join(' | '));
  }
  console.log('\nShare of draws with any z < 0 / any z > 1 (%), and for θ̂: share of cohorts with b = 0 under b ≥ 0, fits that fell back to θ = 0 (%)');
  console.log('world         | ' + ids.map((k) => k).join(' | '));
  for (const r of res) {
    const name = `J=${String(r.p.J).padEnd(2)} T=${r.p.T} ρ=${r.p.rho}`;
    console.log(`${name.padEnd(13)} | ` + ids.map((k) => `${(100 * r.zneg[k]).toFixed(0)}/${(100 * r.zover[k]).toFixed(0)}`.padStart(k.length)).join(' | ') + ` | excl ${(100 * r.fb.excl).toFixed(0)} fb ${(100 * r.fb.n).toFixed(0)}`);
  }
});
