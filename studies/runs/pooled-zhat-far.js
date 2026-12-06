// S133. Does the plug-in Z-hat beat Benktander's fixed Z = p when the best weight Z* is far from p? (Finding 80's open test.)
// Same pooled triangle world and estimators as S132 (studies/runs/pooled-minque.js: world, mc, report), but the four moments
// (gamma, c, s2, tau2) set per world so that Z* sits far below p (cell noise dominates: BF-like) or far above (level or a persistent
// factor dominates: CL-like). Exposure growth g = 5%. Excess MSE of the blend at the clipped Z-hat, in % of the best blend's MSE,
// against BF (Z=0), CL (Z=1), Benktander (Z=p). Normal noise (the estimators are distribution-free; only the simulation is not).
// A second pass repeats the Z* > 1 worlds with Z-hat clipped below at 0 only.
// Run: node studies/runs/pooled-zhat-far.js [draws]   (default 4000)
const { world, report } = require('./pooled-minque.js');
const DRAWS = Number(process.argv[2]) || 4000;
const worlds = [
  ['noise-dominated (c = 10): Z* << p', { phi: 0.5, th: [0.1, 10, 100, 0.5] }],
  ['volume-noise-dominated (s2 = 1000): Z* << p', { phi: 0.5, th: [0.1, 0.8, 1000, 0.5] }],
  ['level-dominated (tau2 = 20), weak factor: Z* > 1', { phi: 0.5, th: [0.1, 0.8, 100, 20] }],
  ['persistent strong factor (gamma = 20, phi = 0.9): Z* ~ 1', { phi: 0.9, th: [20, 0.8, 20, 0.5] }],
];
console.log('S133 plug-in Z-hat against fixed weights in worlds with Z* far from p (S132 machinery).');
for (const N of [7, 10]) worlds.forEach(([label, o], k) => report(`${label}`, world(N, { g: 0.05, kappa: 1, ...o }), DRAWS, 5000 + 10 * N + k));
console.log('\n##### Z* > 1 worlds again, Z-hat clipped to [0, inf) instead of [0, 1] (a clip at 1 can never beat CL when Z* > 1)');
for (const N of [7, 10]) worlds.slice(2).forEach(([label, o], k) => { const w = world(N, { g: 0.05, kappa: 1, ...o }); w.clipHi = Infinity;
  report(`${label}, no upper clip`, w, DRAWS, 5000 + 10 * N + k + 2); });
