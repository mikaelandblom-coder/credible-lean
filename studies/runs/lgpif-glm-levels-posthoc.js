// S269, POST HOC (written after lgpif-glm-levels.js showed τ̂² = 0 in every fold; no protocol, no held-out scores).
// (1) Why τ̂² = 0: the moment estimate of the entities' level variance before truncation, one layer (the total) against
//     the 1ᵀΛ1 of S93's three layers after the positive semidefinite projection (S148's number), at three volume exponents.
// (2) How far the repaired factor (version A) would move if τ̂² were S148's positive values.
// Run: node studies/runs/lgpif-glm-levels-posthoc.js
'use strict';
const fs = require('fs'), path = require('path');
const src = fs.readFileSync(path.join(__dirname, 'lgpif-glm-levels.js'), 'utf8');
// the definitions of the committed study (everything between its requires and its report), evaluated here
const body = src.slice(src.indexOf('const G = require'), src.indexOf("const VARS = ['GLM γ Q'"));
new Function('require', `${body}
const loss = D.loss, folds = [ALLY, ...ALLY.map((h) => ALLY.filter((t) => t !== h))];
console.log('S269 post hoc (1): the level variance of the relativities of the GLM as fitted');
for (const train of folds) {
  const g = fitGLM(rowsOf(train), ALL), mu = ids.map((_, j) => YEARS.map((_, t) => (X[j][t] ? muRow(g.b, X[j][t]) : NaN)));
  for (const e of [1, 2 - g.p, 0]) {
    const v = ids.map((_, j) => train.map((t) => (w[j][t] > 0 && X[j][t] ? w[j][t] * mu[j][t] ** e : 0)));
    const run = (L, f) => mbs(ids.map((_, j) => train.map((t, i) => (v[j][i] > 0 ? f(j, t) : Array(L).fill(0)))), v, null);
    const one = run(1, (j, t) => [pp(j, t) / mu[j][t]]), three = run(3, (j, t) => loss[j][t].map((x) => x / w[j][t] / mu[j][t]));
    console.log(\`  years \${train.map((t) => YEARS[t]).join(' ')}, e = \${e.toFixed(2)}: one layer, raw \${one.ev[0].toPrecision(3)}; three layers, projected 1ᵀΛ1 \${sum(three.Lam.map(sum)).toPrecision(3)}, eigenvalues before \${three.ev.map((x) => x.toPrecision(3)).join(' ')}\`);
  }
}
console.log('\\nS269 post hoc (2): version A at given τ̂²');
for (const train of folds) {
  const g = fitGLM(rowsOf(train), ALL), F = factors(train, g), rows = proj(rowsOf(train));
  const P = pieces(rows, irls(rows, g.p, C11.map((_, i) => i)), g.p), unit = trDiv(P.V, P.LL);
  const at = (t) => Math.max(0, 1 - (F.spread + t * unit) / F.chi).toFixed(3);
  console.log(\`  years \${train.map((t) => YEARS[t]).join(' ')}: term per unit τ² \${unit.toFixed(1)}; γ_Q \${F.gQ.toFixed(3)}; at τ² = 0.031 / 0.058 / 0.083: \${at(0.031)} / \${at(0.058)} / \${at(0.083)}; τ² that lowers γ by 0.05: \${(0.05 * F.chi / unit).toFixed(3)}\`);
}
console.log(\`\\nReference: S269, seed none (no random numbers), engine \${process.env.STUDY_COMMIT || 'uncommitted'}\`);
`)((m) => require(m.startsWith('./') ? path.join(__dirname, m) : m));
