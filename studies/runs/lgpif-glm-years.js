// S99 (after S98): why does cross-validation shrink the LGPIF GLM so much more than Copas' γ = (χ² − k)/χ²? Because the
// covariate effects move from year to year (Copas 1986: past and future differ), and an entity-clustered sandwich only
// sees the noise within the training years. Test: refit the GLM per year (the 11 covariates other than the no-claim
// credit, which is 0 for everyone in 2006–2007), Q = Σ_t (β̂_t − β̄)ᵀ V̂_t⁻¹ (β̂_t − β̄) (V̂_t the per-year sandwich, β̄ the
// precision-weighted mean), against (T − 1)k. Then the year-aware factor γ_Q = (1 − Q / ((T − 1)·χ²))⁺, χ² = β̂ᵀV̂⁻¹β̂ of
// the pooled fit: Bühlmann's z = 1 − (spread between years)/(spread of the pooled coefficients), years as observations
// (derivation in the S99 entry). Also per block (entity type; the rest). Scored as S98, leave one year out.
// Run: node studies/runs/lgpif-glm-years.js
'use strict';
const G = require('./lgpif-glm.js'), S = require('./lgpif-glm-shrink.js');
const { D, X, pp, FEAT, ALL, fitGLM, credOnGLM, solve } = G;
const { rowsOf, covB, shrunk, gammaCV, report } = S;
const { ids, w, YEARS, T, sum, zeros, inv, fits, Sclaims } = D;
const ALLY = [0, 1, 2, 3, 4], eta = (b, x) => sum(x.map((v, a) => v * b[a]));
const C11 = ALL.filter((a) => FEAT[a] !== 'NoClaimCredit'), TYP = [1, 2, 3, 4, 5], OTH = C11.filter((a) => a > 5);

function irlsWarm(rows, p, cols, b0) { // IRLS from b0 with step-halving on the Tweedie quasi-deviance
  const xs = rows.map((r) => cols.map((c) => r.x[c])), k = cols.length;
  const qd = (b) => sum(rows.map((r, i) => { const mu = Math.exp(eta(b, xs[i])); return r.w * (mu ** (2 - p) / (2 - p) - r.y * mu ** (1 - p) / (1 - p)); }));
  let b = b0.slice(), f = qd(b);
  for (let it = 0; it < 200; it++) { const A = zeros(k), g = Array(k).fill(0);
    rows.forEach((r, i) => { const e = eta(b, xs[i]), mu = Math.exp(e), W = r.w * mu ** (2 - p), z = e + (r.y - mu) / mu;
      for (let a = 0; a < k; a++) { g[a] += W * xs[i][a] * z; for (let c = 0; c < k; c++) A[a][c] += W * xs[i][a] * xs[i][c]; } });
    const nb = solve(A, g); let st = 1, cand = nb, fc = qd(nb);
    for (let h = 0; h < 30 && !(fc <= f); h++) { st /= 2; cand = b.map((x, a) => x + st * (nb[a] - x)); fc = qd(cand); }
    const d = Math.max(...cand.map((x, a) => Math.abs(x - b[a]))); b = cand; f = fc; if (d < 1e-9) break; }
  return b;
}
const proj = (rows, cols) => rows.map((r) => ({ ...r, x: cols.map((c) => r.x[c]) }));
const q = (u, M, v) => sum(u.map((x, a) => x * sum(v.map((y, c) => M[a][c] * y))));
// Q and χ² over a block of covariates (indices into C11), from per-year fits and the pooled fit on C11.
function yearSpread(train, p) {
  const pr = proj(rowsOf(train), C11), b0 = irlsWarm(pr, p, C11.map((_, i) => i), Array(C11.length).fill(0).map((_, i) => (i ? 0 : Math.log(sum(pr.map((r) => r.w * r.y)) / sum(pr.map((r) => r.w))))));
  const Vp = covSand(pr, b0, p), per = train.map((t) => { const r = proj(rowsOf([t]), C11), b = irlsWarm(r, p, C11.map((_, i) => i), b0); return { b, V: covSand(r, b, p) }; });
  const block = (I) => { // I: positions in C11
    const sub = (M) => I.map((a) => I.map((c) => M[a][c])), bb = per.map((x) => ({ b: I.map((i) => x.b[i]), W: inv(sub(x.V)) }));
    const Ws = bb.reduce((A, x) => A.map((r, i) => r.map((v, k) => v + x.W[i][k])), I.map(() => I.map(() => 0)));
    const m = inv(Ws).map((r) => sum(r.map((v, k) => v * sum(bb.map((x) => sum(x.W[k].map((u, c) => u * x.b[c])))))));
    const Q = sum(bb.map((x) => { const d = x.b.map((v, i) => v - m[i]); return q(d, x.W, d); })), bp = I.map((i) => b0[i]), chi = q(bp, inv(sub(Vp)), bp);
    return { Q, chi, df: (train.length - 1) * I.length, g: Math.max(0, 1 - Q / ((train.length - 1) * chi)), gc: Math.max(0, 1 - I.length / chi) }; };
  const pos = (cols) => cols.map((a) => C11.indexOf(a));
  return { all: block(pos(C11.slice(1))), types: block(pos(TYP)), others: block(pos(OTH)), per };
}
function covSand(rows, b, p) { const k = b.length, A = zeros(k), U = new Map();
  for (const r of rows) { const mu = Math.exp(eta(b, r.x)), s = r.w * mu ** (1 - p) * (r.y - mu);
    for (let a = 0; a < k; a++) for (let c = 0; c < k; c++) A[a][c] += r.w * mu ** (2 - p) * r.x[a] * r.x[c];
    if (!U.has(r.j)) U.set(r.j, Array(k).fill(0)); const u = U.get(r.j); for (let a = 0; a < k; a++) u[a] += s * r.x[a]; }
  const B = zeros(k); for (const u of U.values()) for (let a = 0; a < k; a++) for (let c = 0; c < k; c++) B[a][c] += u[a] * u[c];
  const Ai = inv(A), mm = (P, Q2) => P.map((r) => Q2[0].map((_, c) => sum(r.map((x, i) => x * Q2[i][c])))), n = U.size;
  return mm(mm(Ai, B), Ai).map((r) => r.map((x) => x * n / (n - 1))); }

// Reused by lgpif-mult.js (S148); the report below runs only as a script.
module.exports = { yearSpread };
if (require.main !== module) return; // CommonJS: a top-level return ends the module when required

const VARS = ['GLM', 'GLM γ CV', 'GLM γ Q', 'GLM γ Q blocks'];
function fold(train) {
  const rows = rowsOf(train), g = fitGLM(rows, ALL), Y = yearSpread(train, g.p), gcv = gammaCV(train);
  const blocks = ALL.map((a) => (a === 0 ? 1 : TYP.includes(a) ? Y.types.g : Y.others.g)); // no-claim credit with the rest
  const Sx = { GLM: ALL.map(() => 1), 'GLM γ CV': ALL.map(() => gcv), 'GLM γ Q': ALL.map(() => Y.all.g), 'GLM γ Q blocks': blocks };
  const out = {};
  for (const v of VARS) { const f = shrunk(rows, g.b, Sx[v]), mu = ids.map((_, j) => YEARS.map((_, t) => (X[j][t] ? f(X[j][t]) : NaN)));
    out[v] = { mu, C: credOnGLM(train, mu, false).out }; }
  return { g, Y, gcv, out, S93: fits(train, Sclaims) };
}
const fmt = (b) => `Q ${b.Q.toFixed(1)} on ${b.df} df, χ² ${b.chi.toFixed(1)}: γ_Q ${b.g.toFixed(2)} (Copas γ ${b.gc.toFixed(2)})`;
{
  const F = fold(ALLY);
  console.log(`S99. LGPIF, year-to-year spread of the GLM's effects (Tweedie p̂ = ${F.g.p}, 11 covariates without the no-claim credit):`);
  console.log('per-year slopes (sandwich SE in brackets):');
  C11.slice(1).forEach((a, i) => console.log(`  ${FEAT[a].padEnd(14)}` + F.Y.per.map((x) => `${x.b[i + 1].toFixed(2).padStart(7)} (${Math.sqrt(x.V[i + 1][i + 1]).toFixed(2)})`).join('')));
  for (const k of ['all', 'types', 'others']) console.log(`  ${k.padEnd(7)}: ${fmt(F.Y[k])}`);
  const misc = ALLY.map((t) => { let l = 0, v = 0; ids.forEach((_, j) => { if (X[j][t] && TYP.every((a) => X[j][t][a] === 0)) { l += pp(j, t) * w[j][t]; v += w[j][t]; } }); return (l / v).toFixed(0); });
  console.log(`  base type Misc, pure premium by year ($ per $M): ${misc.join(' / ')} (CV γ on all years ${F.gcv.toFixed(2)})`);
}
const recs = [], log = [], names = ['pool', 'BS split (no GLM)', ...VARS.flatMap((v) => [`${v} rebal`, `${v} × unsplit`, `${v} × split`])];
for (let h = 0; h < T; h++) {
  const train = ALLY.filter((t) => t !== h), F = fold(train);
  log.push(`${YEARS[h]}: γ CV ${F.gcv.toFixed(2)}, γ_Q ${F.Y.all.g.toFixed(2)} (types ${F.Y.types.g.toFixed(2)}, rest ${F.Y.others.g.toFixed(2)})`);
  ids.forEach((_, j) => { if (!(w[j][h] > 0) || !X[j][h] || !(sum(train.map((t) => w[j][t])) > 0)) return;
    const pred = { pool: F.S93.pool[j], 'BS split (no GLM)': F.S93['split/years'][j] };
    for (const v of VARS) { const o = F.out[v]; pred[`${v} rebal`] = o.mu[j][h] * o.C['layer pool'][j];
      pred[`${v} × unsplit`] = o.mu[j][h] * o.C['layer unsplit'][j]; pred[`${v} × split`] = o.mu[j][h] * o.C['layer split'][j]; }
    recs.push({ j, h, v: w[j][h], y: pp(j, h), pred }); });
}
console.log(`\nheld out (leave one year out), ${recs.length} entity-years; per fold: ${log.join('; ')}`);
report(recs, names, 'GLM rebal', ['pool', 'BS split (no GLM)', ...VARS.map((v) => `${v} rebal`), 'GLM γ Q blocks × split']);
