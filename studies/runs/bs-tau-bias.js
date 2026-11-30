// Finding 49 in the app's worlds: how far is E τ̂² of the Bühlmann–Straub fit (eq. (13)) from τ² when the regions'
// noise is correlated? Exact: τ̂² = (Σⱼ wⱼ(μ̂ⱼ − μ̄)² − (J − 1)σ̂²)/D with D = w − Σwⱼ²/w, so
//   E τ̂² = (Σⱼ wⱼKⱼⱼ − Σᵢⱼ wᵢwⱼKᵢⱼ/w − (J − 1)/J·Σⱼ σⱼ²)/D,
// K = Cov(μ̂) the app's trueK and E σ̂ⱼ² = σⱼ² (independent years). Split of the bias τ̃² − τ² into −c̄ (the
// volume-weighted noise covariance, Model.tauHatBS_unbiased_corr) and the σⱼ-spread term (tauHatBS_unbiased_general).
// Then the Monte Carlo mean of the engine's raw τ̂² as a check, the share of draws truncated at 0, and the error of
// BS against BS given the true τ² (same σ̂²), both in % of the floor. Run: node studies/runs/bs-tau-bias.js [draws]
'use strict';
const E = require('../../app/engine.js');
const n = +(process.argv[2] || 2000);
const sum = (a) => a.reduce((s, x) => s + x, 0);

function exact(world) { // E.bsTauBias: the exact E τ̂² and its split (engine; pinned by a Node test)
  const t = E.bsTauBias(world);
  return { Et: t.Et, tau2: t.tau2, cbar: t.cbar, cTerm: -t.cbar, gTerm: t.groups, spread: t.spread };
}

/** BS with the true τ² (its σ̂², z and b otherwise as fitBS). */
function bsTrueTau(data, tau2) {
  const f = E.fitBS(data), wt = data.w.map(sum);
  const z = wt.map((x) => x / (x + f.sigma2 / tau2)), zs = sum(z), b = z.map((x) => x / zs);
  return E.blend(f.means, z, b).rates;
}

const worlds = [];
for (const rho of [0, 0.3, 0.6]) worlds.push({ rho });
worlds.push({ rho: 0.6, T: 5 }, { rho: 0.6, J: 20 }, { rho: 0.6, noiseSpread: 1 }, { rho: 0.6, ordered: true },
  { rho: 0.3, volume: 4400 }, { rho: 0.6, tau: 0.05 }, { rho: 0.6, groups: 2, phi: 0.5 }, { rho: 0, noiseSpread: 1 });
console.log(`App worlds (defaults J = 8, T = 10, τ = 0.10, σ = 6, volume 500, spread 1), ${n} draws each`);
console.log('world                         τ²       E τ̂²     c̄/τ²    bias: −c̄   groups  σ spread   MC mean τ̂²   τ̂²≤0   BS   BS(true τ²)  (% of floor)');
for (const par of worlds) {
  const w = E.makeWorld(par), ex = exact(w), r = E.rng(7), fl = E.floorBlend(w);
  let mt = 0, neg = 0, eBS = 0, eT = 0, eF = 0;
  for (let k = 0; k < n; k++) {
    const { levels, data } = E.draw(w, r), f = E.fitBS(data);
    const tr = f.steps.find((s) => s.name === 'τ̂²').values[0];
    mt += tr / n; if (tr <= 0) neg++;
    eBS += E.weightedSE(data, f.rates, levels); eT += E.weightedSE(data, bsTrueTau(data, w.truth.tau2), levels); eF += E.weightedSE(data, fl.apply(data).rates, levels);
  }
  const f4 = (x) => (x * 1e4).toFixed(2).padStart(8);
  console.log(`${JSON.stringify(par).padEnd(28)}${f4(ex.tau2)}${f4(ex.Et)}${(ex.cbar / ex.tau2).toFixed(2).padStart(8)}${f4(ex.cTerm)}${f4(ex.gTerm)}${f4(ex.spread)}${f4(mt).padStart(12)}${(100 * neg / n).toFixed(0).padStart(6)}%${(100 * eBS / eF).toFixed(0).padStart(6)}${(100 * eT / eF).toFixed(0).padStart(10)}`);
}
console.log('variances in units of 10⁻⁴; "groups": the same −Σᵢ≠ⱼ wᵢwⱼLᵢⱼ/(wD) channel for group level covariance (not noise)');
