// S135: is γ̂ stable enough for the joint (μⱼ, σⱼ²) blend to be an app option? (PLAN Pending, Finding 68; notes/variance-blend.md §7)
// γ̂, κ̄̂₃ come from jointFit (S114: the linear moment equation E[(X̄ⱼ − μ̂)(σ̂ⱼ² − σ̄²)] = γ + κ̄₃/Wⱼ, κ̄₃ ≥ 0, |γ| ≤ τ̂β̂).
// Per world and (J, T, volume): mean, sd, sd/mean of γ̂, P(γ̂ ≤ 0), P(τ̂² = 0), γ̂/γ median, κ̄̂₃ mean, sd, P(κ̄̂₃ = 0).
// Rule of thumb from the owner: unstable if sd(γ̂) > mean(γ̂) at J ≤ 20.
//  (R-f) Regions world with variances that follow means: cohorts differ in claim rate λⱼ (gamma, CV 0.5), common Lomax(5)
//        severity, volumes from the engine's makeWorld (spread 1): σⱼ² ∝ μⱼ, γ = m₁m₂Vλ > 0 (S114's frequency world).
//  (R-0) the engine's own Regions world (levels and noise drawn separately, γ = 0): what γ̂ shows where there is nothing to find.
//  (D)   Development world (app/development.js): cohort = accident month (S = J), the observations are the three covers at the
//        month's latest development lag, as ratios to the expected pattern (volume wₛ·Σₗ rateₗ Fₗ/noise²). The world has no
//        cohort-level mean or variance heterogeneity (μₛ = 1, level shocks iid), so γ = 0, τ² = 0.
// Run: node studies/runs/gamma-stability.js [draws]
'use strict';
const E = require('../../app/engine.js'), DV = require('../../app/development.js');
const { jointFit } = require('./vc-kappa-lib.js');
const N = +(process.argv[2] || 400);
const sum = (a) => a.reduce((s, x) => s + x, 0);
const q = (a, p) => { const s = [...a].sort((x, y) => x - y); return s[Math.min(s.length - 1, Math.floor(p * s.length))]; };
const pct = (x) => `${(100 * x).toFixed(0)}%`.padStart(4);

function summarize(label, gs, k3s, taus, truth) {
  const m = sum(gs) / gs.length, sd = Math.sqrt(sum(gs.map((g) => (g - m) ** 2)) / (gs.length - 1));
  const m3 = sum(k3s) / k3s.length, sd3 = Math.sqrt(sum(k3s.map((g) => (g - m3) ** 2)) / (k3s.length - 1));
  const p0 = gs.filter((g) => g <= 0).length / gs.length, pt = taus.filter((t) => t === 0).length / taus.length, pk = k3s.filter((k) => k === 0).length / k3s.length;
  const rel = truth ? ` γ̂/γ med ${(q(gs, 0.5) / truth.gamma).toFixed(2)} [${(q(gs, 0.1) / truth.gamma).toFixed(2)}, ${(q(gs, 0.9) / truth.gamma).toFixed(2)}]` : '';
  const flag = truth ? (sd > m ? 'UNSTABLE' : 'ok') : '';
  console.log(`  ${label.padEnd(22)} γ ${truth ? truth.gamma.toPrecision(3) : '0'.padEnd(5)} | γ̂ mean ${m.toPrecision(3).padStart(8)} sd ${sd.toPrecision(3).padStart(8)} sd/mean ${(sd / m).toFixed(2).padStart(6)} P(γ̂≤0) ${pct(p0)} P(τ̂²=0) ${pct(pt)}${rel} | κ̄̂₃ mean ${m3.toPrecision(3)} sd ${sd3.toPrecision(3)} P(=0) ${pct(pk)} ${flag}`);
  return { m, sd, p0 };
}

// ---- (R-f) frequency worlds: variances follow means
console.log(`(R-f) Regions world, σⱼ² ∝ μⱼ (γ > 0), λⱼ gamma CV 0.5, Lomax(5) severity, λ̄ = 0.05 per unit volume, engine volumes (spread 1), ${N} draws`);
const M5 = E.lomaxMoments(5), alpha = 5, c = 0.5, lbar = 0.05;
const orc = { gamma: M5.m1 * M5.m2 * c * c * lbar * lbar, tau2: M5.m1 ** 2 * c * c * lbar * lbar };
console.log(`  true τ² ${orc.tau2.toPrecision(3)}, γ ${orc.gamma.toPrecision(3)}; expected claims per region-year ≈ 0.05 × volume`);
for (const T of [3, 5]) for (const vol of [50, 200, 1000]) for (const J of [10, 20, 30, 50]) {
  const base = E.makeWorld({ J, T, volume: vol, spread: 1, growth: 0.03, tau: 0.1, sigma: 1 }), r = E.rng(1000 * J + vol + T), k = 1 / (c * c);
  const gs = [], k3s = [], taus = [];
  for (let n = 0; n < N; n++) {
    const lam = Array.from({ length: J }, () => lbar * r.gamma(k) / k);
    const X = lam.map((l, j) => base.w[j].map((w) => { const nn = l * w; return w > 0 ? (nn * M5.m1 + Math.sqrt(nn * M5.m2) * E.claimNoise(r, nn, alpha)) / w : 0; }));
    const f = jointFit({ X, w: base.w }); gs.push(f.gamma); k3s.push(f.kappa3); taus.push(f.tau2);
  }
  summarize(`T=${T} vol=${vol} J=${J}`, gs, k3s, taus, orc);
}

// ---- (R-0) the engine's own world: γ = 0
console.log(`\n(R-0) engine Regions world (γ = 0, τ = 0.1, σ = 6, gamma noise, volumes spread 1), ${N} draws: γ̂ where nothing is there`);
for (const T of [3, 5]) for (const vol of [200, 1000, 5000]) for (const J of [10, 20, 50]) {
  const world = E.makeWorld({ J, T, volume: vol, spread: 1, noiseSpread: 1, lomax: 5 }), r = E.rng(7 + J + vol + T);
  const gs = [], k3s = [], taus = [];
  for (let n = 0; n < N; n++) { const f = jointFit(E.draw(world, r).data); gs.push(f.gamma); k3s.push(f.kappa3); taus.push(f.tau2); }
  summarize(`T=${T} vol=${vol} J=${J}`, gs, k3s, taus, null);
}

// ---- (D) Development world
console.log(`\n(D) Development world: cohort = accident month (J = S), observations = three covers at the latest lag, ${N} draws; γ = 0, τ² = 0 by construction`);
for (const vol of [100, 1000]) for (const J of [10, 20, 30, 50]) {
  const world = DV.makeWorld({ S: J, volume: vol }), r = E.rng(3 + J + vol), gs = [], k3s = [], taus = [];
  for (let n = 0; n < N; n++) {
    const d = DV.draw(world, r), X = [], W = [];
    for (let s = 0; s < J; s++) {
      const a = J - 1 - s, xr = [], wr = [];
      for (let cv = 0; cv < DV.COVERS.length; cv++) {
        let obs = 0, ex = 0;
        for (const cell of d.cells) if (cell.s === s && cell.a === a && cell.c === cv) { obs += cell.x; ex += cell.mu; }
        xr.push(obs / ex); wr.push(ex / (world.params.noise ** 2));
      }
      X.push(xr); W.push(wr);
    }
    const f = jointFit({ X, w: W }); gs.push(f.gamma); k3s.push(f.kappa3); taus.push(f.tau2);
  }
  summarize(`vol=${vol} J=${J}`, gs, k3s, taus, null);
}
