// S250, part 2. EXPLORATION, post hoc: written after S250's result, when a test failed after the slices default was switched.
// Question: how does the noise-metric projection do on draws whose noise persists across a month's development months (the coupled draw,
// which S250's worlds did not include)? Default world, one seed, four settings of the noise fit, 200 draws.
// Run: node studies/runs/noise-projection-coupled.js
'use strict';
const L = require('./lib.js');
const SL = require('../../app/slices.js'), DV = require('../../app/development.js');
L.study({ S: 'S250', seed: 3 }, async () => {
  const w = DV.makeWorld({}), p = SL.coupledMoments(w).p;
  console.log('Mean squared error of the total per volume ± 2 SE, coupled draws, 200 of them.');
  for (const [name, fit] of [['auto', { noise: 'auto', p }], ['auto, power shape', { noise: 'auto', p, shape: 'power' }], ['within', { p }], ['auto, fitted pattern', { noise: 'auto' }]]) {
    for (const project of ['frobenius', 'noise']) {
      const a = SL.simulate(w, 200, 3, null, { draw: { coupled: true }, fit: { project, ...fit } });
      console.log(`${name.padEnd(22)} ${project.padEnd(9)} ${['split', 'cover', 'joint', 'pool'].map((i) => `${i} ${a[i].mse.toFixed(3)} ± ${(2 * a[i].se).toFixed(3)}`).join('  ')}`);
    }
  }
});
