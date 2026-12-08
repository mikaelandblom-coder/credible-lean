// S147 (H4 of S13 after S146 / Finding 94): the plug-in cross term 2E[AB] with UNEQUAL volumes, where cohort j's mean
// loads the common year shock by sⱼ = √(ρvⱼ), so the fit's error B can carry it.
// World: the app's default (E.makeWorld, spread 1, growth 0.03), J = 10, T = 10, ρ ∈ {0.5, 0.9}.
// Fits: E.fitCorr(data, { common: true, theta }) and E.fitCorr(data, { theta }) (full Σ̂, projected), θ ∈ {0, .5, .9, 1}.
// Split as E.simulate: A = oracle (BLUP with true K, floorBlup) − μⱼ, B = fit − oracle, exposure-weighted; cross = 2E[AB].
// Channels: B = Δm with Δ = d̂ − d* (rows sum to 0), m = m° + sη̃ (m° shock-free, η̃ = Σₜ αₜηₜ, αₜ = √(gₜ/G)), so
//   E[AB] = E[Σ ωⱼAⱼ(Δm°)ⱼ] (rest) + E[η̃ Σ ωⱼAⱼ(Δs)ⱼ] (shock channel); the second is 0 when s ∝ 1 (S146).
// Laws set apart as in shock-cross-term.js Part 1 (own copy of E.draw with separate laws for shock, region part, levels;
// with the engine's laws it reproduces E.draw draw for draw, checked below).
// Prediction of the shock's own (κ_η-linear) term, first order: with q = η̃² (the shock's share of the dispersion of the
// means, in τ̂²) and λ = Ŝ_η = Σₜ(ηₜ − αₜη̃)²/(T−1) (the shock's part of Σ̂: exactly λ ssᵀ),
//   E[AB]_κη ≈ κ_η Σⱼ ωⱼ aⱼ [Σαₜ⁴ ∂_q gⱼ + (1 − Σαₜ⁴)/(T−1) ∂_λ gⱼ],  aⱼ = (d*s)ⱼ, gⱼ = (Δ(q, λ)s)ⱼ,
// Δ(q, λ) the fit's weights on the population moments with those two shock statistics (finite differences).
// Run: node studies/runs/shock-cross-unequal.js [draws]
'use strict';
const E = require('../../app/engine.js');
const N = +(process.argv[2] || 20000);
const THETAS = [0, 0.5, 0.9, 1];
const LAW = {
  normal: { d: (r) => r.normal(), k: 0 },
  gamma4: { d: (r) => r.skewed(4), k: 1.5 },
  gamma2: { d: (r) => r.skewed(2), k: 3 },
  'gamma0.5': { d: (r) => r.skewed(0.5), k: 12 },
};
const sum = (v) => v.reduce((x, y) => x + y, 0);

// E.draw for a plain world (no groups, not ordered, full histories), laws apart; also returns η̃ and s.
function drawApart(world, r, L) {
  const { J, T, w, truth, params } = world, rho = params.rho, a = Math.sqrt(rho), b = Math.sqrt(1 - rho);
  const tau = Math.sqrt(truth.tau2), sig = truth.sigmaj2.map(Math.sqrt);
  const levels = [];
  for (let j = 0; j < J; j++) levels.push(truth.mu + tau * L.lev.d(r));
  const eta = [];
  for (let t = 0; t < T; t++) eta.push(L.shock.d(r));
  const X = [], shock = [];
  for (let j = 0; j < J; j++) {
    const row = []; let sh = 0, wt = 0;
    for (let t = 0; t < T; t++) {
      const e = a * eta[t] + b * L.xi.d(r);
      row.push(levels[j] + sig[j] / Math.sqrt(w[j][t]) * e);
      sh += Math.sqrt(w[j][t]) * sig[j] * a * eta[t]; wt += w[j][t];
    }
    X.push(row); shock.push(sh / wt);
  }
  return { levels, data: { w: world.w, X }, shock };
}

// Fit weights d̂ (rows) from E.fitCorr's z, b: rateⱼ = zⱼmⱼ + (1 − zⱼ)Σbᵢmᵢ.
const weights = (z, b) => z.map((zj, j) => b.map((bi, i) => (i === j ? zj : 0) + (1 - zj) * bi));

// Population version of the fit, the shock's two statistics set to (q, λ).
function popWeights(world, K, s, q, lam, theta, common) {
  const { J, truth } = world, tau2 = truth.tau2, wt = world.w.map(sum), W = sum(wt), om = wt.map((x) => x / W);
  const vp = K.map((row, j) => row[j] - tau2 - s[j] * s[j]);            // idiosyncratic part (1 − ρ)vⱼ
  const C = K.map((row, i) => row.map((x, j) => (i === j ? tau2 + vp[j] : 0) + q * s[i] * s[j]));   // Cov(m) with η̃² = q
  const Cw = C.map((row) => sum(row.map((x, i) => x * om[i]))), wCw = sum(Cw.map((x, i) => x * om[i]));
  const disp = sum(wt.map((x, j) => x * (C[j][j] - 2 * Cw[j] + wCw)));    // E Σ wⱼ(mⱼ − m̄_w)² given q
  let Sig = K.map((row, i) => row.map((x, j) => (i === j ? vp[j] : 0) + lam * s[i] * s[j]));
  let cbar = null;
  if (common) { let a = 0; for (let i = 0; i < J; i++) for (let j = 0; j < J; j++) if (i !== j) a += Sig[i][j]; cbar = a / (J * (J - 1)); Sig = Sig.map((row, i) => row.map((x, j) => (i === j ? x : cbar))); }
  const c = Sig.map((_, j) => sum(Sig.map((row, i) => ((i === j ? 1 : 0) - om[i]) * row[j])));
  const t2 = (disp - sum(wt.map((x, j) => x * c[j]))) / (W - sum(wt.map((x) => x * x)) / W);
  if (common) {
    const z = Sig.map((row, j) => t2 / (t2 + row[j] - theta * cbar)), zs = sum(z);
    return weights(z, z.map((x) => x / zs));
  }
  const Kh = E.shrinkOffDiag(theta, Sig).map((row, i) => row.map((x, j) => (i === j ? x + t2 : x)));
  const { b, z } = E.bestBlendWeights(Kh, t2);
  return weights(z, b);
}

function predict(world, K, Dstar, s, theta, common) {
  const wt = world.w.map(sum), W = sum(wt), om = wt.map((x) => x / W), T = world.T;
  const g = world.w[0], G = sum(g), al4 = sum(g.map((x) => (x / G) ** 2));
  const a = Dstar.map((d) => sum(d.map((x, i) => x * s[i])));
  const gOf = (q, lam) => popWeights(world, K, s, q, lam, theta, common).map((d, j) => sum(d.map((x, i) => (x - Dstar[j][i]) * s[i])));
  const h = 1e-4, gq = gOf(1 + h, 1).map((x, j) => (x - gOf(1 - h, 1)[j]) / (2 * h)), gl = gOf(1, 1 + h).map((x, j) => (x - gOf(1, 1 - h)[j]) / (2 * h));
  const Q = sum(om.map((o, j) => o * a[j] * gq[j])), Lm = sum(om.map((o, j) => o * a[j] * gl[j]));
  return { perKappa: Q * al4 + Lm * (1 - al4) / (T - 1), q: Q, lam: Lm, al4, g0: gOf(1, 1) };
}

function run(world, Ls, seed, n) {
  const fl = E.floorBlend(world), K = fl.K, J = world.J;
  const Dstar = K.map((_, j) => E.blupWeight(K, world.truth.tau2, j));
  const wt = world.w.map(sum), W = sum(wt), om = wt.map((x) => x / W);
  const r = E.rng(seed), fits = [];
  for (const common of [true, false]) for (const th of THETAS) fits.push({ common, th, c: 0, cc: 0, sh: 0, shsh: 0, b2: 0, fail: 0 });
  for (let k = 0; k < n; k++) {
    const { levels, data, shock } = drawApart(world, r, Ls);
    const m = E.cohortMeans(data).m, br = Dstar.map((d) => sum(d.map((x, i) => x * m[i])));
    const A = br.map((x, j) => x - levels[j]);
    for (const f of fits) {
      let fit;
      try { fit = E.fitCorr(data, { common: f.common, theta: f.th }); } catch (e) { f.fail++; continue; }
      const D = weights(fit.z, fit.b);
      let ab = 0, shc = 0, bb = 0;
      for (let j = 0; j < J; j++) {
        const B = fit.rates[j] - br[j];
        let ds = 0; for (let i = 0; i < J; i++) ds += (D[j][i] - Dstar[j][i]) * shock[i];
        ab += om[j] * A[j] * B; shc += om[j] * A[j] * ds; bb += om[j] * B * B;
      }
      f.c += ab; f.cc += ab * ab; f.sh += shc; f.shsh += shc * shc; f.b2 += bb;
    }
  }
  return fits.map((f) => {
    const n2 = n - f.fail, c = f.c / n2, s = f.sh / n2;
    return { common: f.common, th: f.th, cross: 2 * c, se: 2 * Math.sqrt(Math.max(f.cc / n2 - c * c, 0) / n2), shock: 2 * s, shSe: 2 * Math.sqrt(Math.max(f.shsh / n2 - s * s, 0) / n2), b2: f.b2 / n2, fail: f.fail };
  });
}

const f6 = (x) => (x * 1e6).toFixed(1).padStart(7);
console.log(`draws ${N}; app default world (spread 1, growth 0.03), J = 10, T = 10; 2E[AB] and E B² in units of 1e-6, exposure-weighted`);
// check: with the engine's laws drawApart reproduces E.draw
{
  const world = E.makeWorld({ J: 10, T: 10, rho: 0.5 }), r1 = E.rng(5), r2 = E.rng(5);
  const d1 = E.draw(world, r1), d2 = drawApart(world, r2, { shock: LAW.gamma2, xi: LAW.gamma2, lev: LAW.gamma4 });
  let mx = 0; d1.data.X.forEach((row, j) => row.forEach((x, t) => { mx = Math.max(mx, Math.abs(x - d2.data.X[j][t])); }));
  console.log(`check drawApart = E.draw (engine laws): max |ΔX| = ${mx.toExponential(1)}`);
}
const CASES = [
  ['engine laws', 'gamma2', 'gamma2', 'gamma4'],
  ['normal shock', 'normal', 'gamma2', 'gamma4'],
  ['shock only gamma2', 'gamma2', 'normal', 'normal'],
  ['shock only gamma0.5', 'gamma0.5', 'normal', 'normal'],
  ['all normal', 'normal', 'normal', 'normal'],
];
for (const rho of [0.5, 0.9]) {
  const world = E.makeWorld({ J: 10, T: 10, rho, spread: 1, growth: 0.03 });
  const K = E.trueK(world), tau2 = world.truth.tau2, wt = world.w.map(sum);
  const s = K.map((row, j) => Math.sqrt(rho * world.truth.sigma2 / wt[j]));
  const Dstar = K.map((_, j) => E.blupWeight(K, tau2, j));
  console.log(`\nρ = ${rho}: sⱼ = √(ρvⱼ) from ${s[0].toFixed(4)} to ${s[9].toFixed(4)} (equal volumes: all ${Math.sqrt(rho * 36 / 5000).toFixed(4)})`);
  console.log('predicted shock-law term per unit κ_η, 2E[AB]/κ_η (1e-6):  [q-part, λ-part]');
  for (const common of [true, false]) {
    console.log(`  ${common ? 'common' : 'full  '}: ` + THETAS.map((th) => { const p = predict(world, K, Dstar, s, th, common); return `θ=${th}: ${f6(2 * p.perKappa).trim()} [${f6(2 * p.q * p.al4).trim()}, ${f6(2 * p.lam * (1 - p.al4) / 9).trim()}]`; }).join('  '));
  }
  for (const [name, sh, xi, lv] of CASES) {
    const res = run(world, { shock: LAW[sh], xi: LAW[xi], lev: LAW[lv] }, 2026, N);
    console.log(`${name} (shock ${sh}, region ${xi}, levels ${lv}):   2E[AB] ± se | shock channel ± se | E B²`);
    for (const x of res) console.log(`  ${x.common ? 'common' : 'full  '} θ = ${x.th.toFixed(1)}: ${f6(x.cross)} ± ${f6(x.se).trim().padEnd(5)} | ${f6(x.shock)} ± ${f6(x.shSe).trim().padEnd(5)} | ${f6(x.b2)}${x.fail ? `  (${x.fail} not PD)` : ''}`);
  }
}
