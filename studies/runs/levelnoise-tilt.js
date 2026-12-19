// S176: Finding 117's exact tilt formula against S175's oracle arm, with no noise at all.
// Core.Estimates.integral_randomLin_tilt_sub_nonpos: weights b_j = a_j g_j / sum a g (a = pooled-variance GLS weights,
// Finding 69) with the noise centred given what b sees have bias E(sum_j b_j mu_j - sum_j a_j mu_j). Here b = oracle GLS
// with the TRUE sigma_j^2 = phi mu_j^p (S175's arm orS), so the bias needs only mu and volumes, no observations.
// First order (argued, not proved): -p E[sum_j a_j (1 - z_j)] Cov(ln mu, mu), Cov(ln mu, mu) = s^2 for lognormal mean 1.
// World: S175's lognormal family (CV 0.8, mean 1, tau^2 = 0.64), volumes lognormal CV 1, T = 6, phi as in S175.
// Run: node studies/runs/levelnoise-tilt.js [reps=20000]
'use strict';
const E = require('../../app/engine.js');
const R = +(process.argv[2] || 20000), T = 6;
const sum = (a) => a.reduce((s, x) => s + x, 0);
console.log(`S176 levelnoise-tilt: ${R} draws, T = ${T}, lognormal levels CV 0.8; bias of the level in % of E mu = 1`);
console.log('J   p     exact tilt (= oracle bias)   first order');
for (const J of [10, 30]) for (const p of [0.5, 1, 1.5, 2]) {
  const u = E.rng(1), sLn = Math.sqrt(Math.log(1.64)), sV = Math.sqrt(Math.log(2)), tau2 = 0.64;
  let emp = 0; { const u2 = E.rng(999); for (let i = 0; i < 20000; i++) emp += Math.exp(sLn * u2.normal() - sLn * sLn / 2) ** p; emp /= 20000; }
  const phi = tau2 * T / (emp * 2);
  let bias = 0, fo = 0;
  for (let r = 0; r < R; r++) {
    const mu = Array.from({ length: J }, () => Math.exp(sLn * u.normal() - sLn * sLn / 2));
    const v = Array.from({ length: J }, () => Math.exp(sV * u.normal() - sV * sV / 2));
    const vs = mu.map((m, j) => phi * m ** p / (T * v[j])), vp = v.map((w) => phi * emp / (T * w));
    const ub = vs.map((x) => 1 / (tau2 + x)), b = ub.map((x) => x / sum(ub));
    const ua = vp.map((x) => 1 / (tau2 + x)), a = ua.map((x) => x / sum(ua)), z = vp.map((x) => tau2 / (tau2 + x));
    bias += sum(b.map((x, j) => x * mu[j])) - sum(a.map((x, j) => x * mu[j]));
    fo += -p * sum(a.map((x, j) => x * (1 - z[j]))) * sLn * sLn;
  }
  console.log(`${String(J).padEnd(3)} ${String(p).padEnd(5)} ${(100 * bias / R).toFixed(1).padStart(8)}                    ${(100 * fo / R).toFixed(1).padStart(6)}`);
}
console.log('S175 simulated oracle orS, lognormal (s.e. 0.3-0.6): J = 10: -15.3 / -19.6 / -20.3; J = 30: -16.0 / -19.2 / -20.8 (p = 1 / 1.5 / 2)');
