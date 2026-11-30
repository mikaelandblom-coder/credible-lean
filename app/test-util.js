// Shared helpers for the app's Node tests (not loaded by the page).
'use strict';
const assert = require('node:assert/strict');
const path = require('node:path');
const { execFileSync } = require('node:child_process');

/** |a − b| ≤ tol · max(1, |a|, |b|). */
const close = (a, b, tol, msg) =>
  assert.ok(Math.abs(a - b) <= tol * Math.max(1, Math.abs(a), Math.abs(b)), `${msg}: ${a} vs ${b}`);
const sum = (a) => a.reduce((s, x) => s + x, 0);

/** The proved declarations, as PROGRESS.md and the handbook check list them (fully qualified). */
let provedCache = null;
const proved = () => provedCache || (provedCache = new Set(execFileSync('python3',
  [path.join(__dirname, '..', 'scripts', 'progress.py'), '--proved'], { encoding: 'utf8' }).split(/\s+/).filter(Boolean)));

/**
 * A fit's steps (plus its premium step) match the engine's recipe on the branch the fit took:
 * same step names, each formula starts with the recipe's, and badge and Lean name agree unless the step varies.
 */
function checkRecipe(E, id, fit, data, label = id) {
  const pr = E.premium(fit, data, E.nextVolumes(data));
  const steps = fit.steps.concat(pr ? [pr.step] : []), rs = E.recipeSteps(id, { branch: fit.branch });
  const at = fit.branch ? `${label} (branch ${fit.branch})` : label;
  assert.deepEqual(rs.map((s) => s.name).sort(), steps.map((s) => s.name).sort(), `${at}: step names`);
  for (const s of steps) {
    const x = rs.find((y) => y.name === s.name);
    assert.ok(s.formula.startsWith(x.formula), `${at}/${s.name}: formula differs from the recipe`);
    if (!x.varies) {
      assert.equal(x.badge, s.badge, `${at}/${s.name}: badge`);
      assert.equal(x.lean || null, s.lean || null, `${at}/${s.name}: Lean name`);
    }
  }
  return steps;
}

module.exports = { close, sum, proved, checkRecipe };
