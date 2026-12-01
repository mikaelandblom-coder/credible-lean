// S98 (PLAN "The variance blend's root issue" (c), after S97): a fair standard approach on LGPIF. S97's Tweedie GLM
// was worse than the pool held out (its relativities too spread for new years). Here the GLM's covariate part is
// shrunk, with no hand-set hyperparameter, then credibility is put on top as in S97:
//   γ sandwich: the whole linear predictor shrunk by γ = (χ² − k)/χ² (Copas 1983; van Houwelingen & le Cessie 1990),
//     χ² = β̂ᵀV̂⁻¹β̂ over the k covariate coefficients, V̂ the entity-clustered sandwich (distribution-free: only the
//     mean model and independence across entities); γ = 1 − 1/F̄, the Bühlmann form of a credibility factor.
//   γ model: the same with the model-based V̂ = φ̂_Pearson·A⁻¹ (assumes the Tweedie variance and independent years).
//   γ CV: γ minimizing the Poisson deviance in an inner leave-one-year-out over the training years.
//   z per coef: each centred coefficient shrunk by its own z_k = (β̂_k² − V̂_kk)⁺/β̂_k² (sandwich V̂).
// The intercept is reset for balance on the training years. Item 5 of the plan: are year shocks shared within entity
// type or county (cross-entity covariance of the GLM residuals in the same year, against different years)?
// Run: node studies/runs/lgpif-glm-shrink.js
'use strict';
const G = require('./lgpif-glm.js');
const { D, X, pp, FEAT, ALL, irls, fitGLM, muOf, credOnGLM, gini } = G;
const { ids, J, w, loss, clm, YEARS, T, sum, zeros, inv, fits, Sclaims } = D;
const tot = (v) => sum(v), K = FEAT.length;
const ALLY = [0, 1, 2, 3, 4];
const rowsOf = (train) => { const r = []; ids.forEach((_, j) => train.forEach((t) => { if (X[j][t]) r.push({ j, t, x: X[j][t], y: pp(j, t), w: w[j][t] }); })); return r; };
const eta = (b, x) => sum(x.map((v, a) => v * b[a]));

// Covariance of β̂: model-based φ̂A⁻¹ and entity-clustered sandwich A⁻¹BA⁻¹ (quasi-score w·μ^{1−p}(y − μ)·x, log link).
function covB(rows, b, p) {
  const A = zeros(K), U = new Map(); let pear = 0;
  for (const r of rows) { const mu = Math.exp(eta(b, r.x)), s = r.w * mu ** (1 - p) * (r.y - mu);
    pear += r.w * (r.y - mu) ** 2 / mu ** p;
    for (let a = 0; a < K; a++) for (let c = 0; c < K; c++) A[a][c] += r.w * mu ** (2 - p) * r.x[a] * r.x[c];
    if (!U.has(r.j)) U.set(r.j, Array(K).fill(0)); const u = U.get(r.j); for (let a = 0; a < K; a++) u[a] += s * r.x[a]; }
  const B = zeros(K); for (const u of U.values()) for (let a = 0; a < K; a++) for (let c = 0; c < K; c++) B[a][c] += u[a] * u[c];
  const Ai = inv(A), n = U.size, f = n / (n - 1), phi = pear / (rows.length - K);
  const mm = (P, Q) => P.map((r) => Q[0].map((_, c) => sum(r.map((x, i) => x * Q[i][c]))));
  return { model: Ai.map((r) => r.map((x) => x * phi)), sand: mm(mm(Ai, B), Ai).map((r) => r.map((x) => x * f)) };
}
function gammaOf(b, V) { // γ = (χ² − k)⁺/χ² over the covariate block (indices 1..K−1)
  const idx = ALL.slice(1), Vs = idx.map((a) => idx.map((c) => V[a][c])), bs = idx.map((a) => b[a]), Vi = inv(Vs);
  const chi = sum(bs.map((x, a) => x * sum(bs.map((y, c) => Vi[a][c] * y)))); return { chi, g: Math.max(0, (chi - idx.length) / chi) };
}
// Shrunk predictor: centred covariates (coverage-weighted means over the training rows), slopes × s_a, intercept for balance.
function shrunk(rows, b, s) {
  const W = sum(rows.map((r) => r.w)), xbar = ALL.map((a) => sum(rows.map((r) => r.w * r.x[a])) / W);
  const lin = (x) => sum(ALL.slice(1).map((a) => s[a] * b[a] * (x[a] - xbar[a])));
  const c = Math.log(sum(rows.map((r) => r.w * r.y)) / sum(rows.map((r) => r.w * Math.exp(lin(r.x)))));
  return (x) => Math.exp(c + lin(x));
}
const pdev = (p, y) => 2 * ((y > 0 ? y * Math.log(y / p) : 0) - (y - p));
// Each inner fold refits the Tweedie power p on its own training years (fitGLM's profile likelihood), so the inner
// validation year influences neither p nor the coefficients (third review, 2026-12-01; before, p came from the outer fit).
function gammaCV(train) { // inner leave-one-year-out over the training years, γ on a grid, Poisson deviance
  const grid = Array.from({ length: 31 }, (_, i) => i * 0.05), dev = grid.map(() => 0);
  for (const i of train) { const tr = train.filter((t) => t !== i), rows = rowsOf(tr), b = fitGLM(rows, ALL).b, test = rowsOf([i]);
    grid.forEach((g, k) => { const f = shrunk(rows, b, ALL.map(() => g)); dev[k] += sum(test.map((r) => r.w * pdev(f(r.x), r.y))); }); }
  return grid[dev.indexOf(Math.min(...dev))];
}

const VARS = ['GLM', 'GLM γ sandwich', 'GLM γ model', 'GLM γ CV', 'GLM z per coef'];
function fold(train) {
  const rows = rowsOf(train), g = fitGLM(rows, ALL), V = covB(rows, g.b, g.p);
  const gs = gammaOf(g.b, V.sand), gm = gammaOf(g.b, V.model), gcv = gammaCV(train);
  const zc = ALL.map((a) => (a === 0 ? 1 : Math.max(0, g.b[a] ** 2 - V.sand[a][a]) / g.b[a] ** 2));
  const S = { GLM: ALL.map(() => 1), 'GLM γ sandwich': ALL.map(() => gs.g), 'GLM γ model': ALL.map(() => gm.g), 'GLM γ CV': ALL.map(() => gcv), 'GLM z per coef': zc };
  const out = {};
  for (const v of VARS) { const f = shrunk(rows, g.b, S[v]), mu = ids.map((_, j) => YEARS.map((_, t) => (X[j][t] ? f(X[j][t]) : NaN)));
    out[v] = { mu, C: credOnGLM(train, mu, false).out }; }
  return { g, V, gs, gm, gcv, zc, out, S93: fits(train, Sclaims) };
}

// Scores of held-out records {j, h, v, y, pred}: MSE, MAE, Poisson deviance (pool = 100), paired Δ to `base`, pred/act,
// Gini within year, pred/act by quintile for `qnames`. Reused by lgpif-glm-years.js.
function report(recs, names, base, qnames) {
  const LOSS = { se: (p, y) => (p - y) ** 2, ae: (p, y) => Math.abs(p - y), pd: pdev };
  const errF = (n, k, rs = recs) => sum(rs.map((r) => r.v * LOSS[k](r.pred[n], r.y)));
  const pool = Object.fromEntries(Object.keys(LOSS).map((k) => [k, errF('pool', k)])), actual = sum(recs.map((r) => r.v * r.y));
  const ents = [...new Set(recs.map((r) => r.j))], BASE = base;
  const sd = (a) => { const m = sum(a) / a.length; return Math.sqrt(sum(a.map((x) => (x - m) ** 2)) / (a.length - 1)); };
  const paired = (n, k) => { const d = new Map(); recs.forEach((r) => d.set(r.j, (d.get(r.j) || 0) + r.v * (LOSS[k](r.pred[n], r.y) - LOSS[k](r.pred[BASE], r.y))));
    const a = ents.map((j) => d.get(j)); return `${(sum(a) / pool[k] * 100).toFixed(2)} ± ${(Math.sqrt(a.length) * sd(a) / pool[k] * 100).toFixed(2)}`; };
  let seed = 20261130; const rnd = () => { seed = (seed + 0x6d2b79f5) | 0; let t = Math.imul(seed ^ (seed >>> 15), 1 | seed); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
  const byEnt = new Map(); recs.forEach((r) => { if (!byEnt.has(r.j)) byEnt.set(r.j, []); byEnt.get(r.j).push(r); });
  const boots = Array.from({ length: 200 }, () => ents.flatMap(() => byEnt.get(ents[Math.floor(rnd() * ents.length)])));
  const gCov = (rs, n) => sum(YEARS.map((_, h) => gini(rs.filter((r) => r.h === h), (r) => r.pred[n], () => 1))) / T;
  console.log(`coverage-weighted, pool = 100; Δ = paired difference to ${base}, % of pool ± entity-clustered SE;`);
  console.log('Gini ×100 within year (coverage as base), mean of five ± entity bootstrap SE');
  console.log('method'.padEnd(26) + 'MSE'.padStart(7) + 'MAE'.padStart(7) + 'Pois dev'.padStart(9) + 'ΔPois dev'.padStart(15) + 'pred/act'.padStart(9) + 'Gini'.padStart(14) + 'ΔGini'.padStart(14));
  for (const n of names) {
    const gc = gCov(recs, n);
    console.log(n.padEnd(26) + ['se', 'ae', 'pd'].map((k) => (errF(n, k) / pool[k] * 100).toFixed(1).padStart(k === 'pd' ? 9 : 7)).join('') +
      (n === BASE ? '' : paired(n, 'pd')).padStart(15) + (sum(recs.map((r) => r.v * r.pred[n])) / actual).toFixed(3).padStart(9) +
      `${(gc * 100).toFixed(1)} ± ${(sd(boots.map((b) => gCov(b, n))) * 100).toFixed(1)}`.padStart(14) +
      (n === BASE ? '' : `${((gc - gCov(recs, BASE)) * 100).toFixed(1)} ± ${(sd(boots.map((b) => gCov(b, n) - gCov(b, BASE))) * 100).toFixed(1)}`).padStart(14));
  }
  console.log('\npredicted / actual by quintile of the method\'s prediction (coverage-weighted; Q1 = lowest):');
  for (const n of qnames) {
    const a = [...recs].sort((x, y) => x.pred[n] - y.pred[n]), V = sum(a.map((r) => r.v)); let c = 0; const q = Array.from({ length: 5 }, () => ({ p: 0, y: 0 }));
    for (const r of a) { const b = Math.min(4, Math.floor(5 * (c + r.v / 2) / V)); c += r.v; q[b].p += r.v * r.pred[n]; q[b].y += r.v * r.y; }
    console.log('  ' + n.padEnd(24) + q.map((x) => (x.p / x.y).toFixed(2)).join(' / '));
  }
}

module.exports = { rowsOf, covB, gammaOf, shrunk, pdev, gammaCV, report };
if (require.main !== module) return; // CommonJS: a top-level return ends the module when required

// ---- full data: shrinkage factors
{
  const F = fold(ALLY), f3 = (x) => x.toFixed(3);
  console.log(`S98. LGPIF, Tweedie GLM (p̂ = ${F.g.p}) shrunk; all five years:`);
  console.log(`  χ² sandwich ${F.gs.chi.toFixed(1)} on ${K - 1} df → γ = ${f3(F.gs.g)}; χ² model ${F.gm.chi.toFixed(1)} → γ = ${f3(F.gm.g)}; γ CV ${F.gcv.toFixed(2)}`);
  console.log('  coefficient, SE model, SE sandwich, z per coef:');
  for (let a = 1; a < K; a++) console.log(`    ${FEAT[a].padEnd(14)} ${f3(F.g.b[a]).padStart(7)}  ${f3(Math.sqrt(F.V.model[a][a])).padStart(6)}  ${f3(Math.sqrt(F.V.sand[a][a])).padStart(6)}  ${f3(F.zc[a])}`);
}

// ---- held out: leave one year out
const recs = [], names = ['pool', 'BS split (no GLM)', ...VARS.flatMap((v) => [`${v} rebal`, `${v} × unsplit`, `${v} × split`])], log = [];
for (let h = 0; h < T; h++) {
  const train = ALLY.filter((t) => t !== h), F = fold(train);
  log.push(`${YEARS[h]}: p̂ ${F.g.p}, γ sandwich ${F.gs.g.toFixed(2)}, model ${F.gm.g.toFixed(2)}, CV ${F.gcv.toFixed(2)}`);
  ids.forEach((_, j) => { if (!(w[j][h] > 0) || !X[j][h] || !(sum(train.map((t) => w[j][t])) > 0)) return;
    const pred = { pool: F.S93.pool[j], 'BS split (no GLM)': F.S93['split/years'][j] };
    for (const v of VARS) { const o = F.out[v]; pred[`${v} rebal`] = o.mu[j][h] * o.C['layer pool'][j];
      pred[`${v} × unsplit`] = o.mu[j][h] * o.C['layer unsplit'][j]; pred[`${v} × split`] = o.mu[j][h] * o.C['layer split'][j]; }
    recs.push({ j, h, v: w[j][h], y: pp(j, h), pred }); });
}
console.log(`\nheld out (leave one year out), ${recs.length} entity-years; per fold: ${log.join('; ')}`);
report(recs, names, 'GLM rebal', ['pool', 'BS split (no GLM)', ...VARS.map((v) => `${v} rebal`), 'GLM γ CV × split']);

// ---- item 5: shared year shocks. GLM (all years) residual relativities e = loss/(w·μ̂·R̄) − 1, R̄ the collective. For a
// grouping, C_same = Σ ω e_jt e_kt over pairs j ≠ k in one group and the same year, C_diff the same over different
// years (a shared permanent misfit of the group, cancelled in the difference); ω = ṽ_jt·ṽ_ks. c = C_same − C_diff is
// the covariance of a year shock shared by the group; jackknife over years. Also capped at 25k per claim (layer 1).
{
  const F = fold(ALLY), mu = F.out.GLM.mu, county = new Map();
  for (const r of clm) if (r.county) county.set(r.PolicyNum, r.county);
  const typeOf = (j) => { const x = X[j].find((v) => v); return x ? FEAT.slice(1, 6).findIndex((_, a) => x[a + 1] === 1) : -2; };
  const groups = { all: () => 0, 'entity type': typeOf, county: (j) => county.get(ids[j]) ?? null };
  const cap = (j, t) => loss[j][t][0], full = (j, t) => tot(loss[j][t]);
  console.log(`\nitem 5, shared year shocks in the GLM residuals (relativity units; ${county.size} entities with a county, from their claims):`);
  for (const [lab, L] of [['total', full], ['capped 25k', cap]]) {
    const vt = (j, t) => (X[j][t] ? w[j][t] * mu[j][t] : 0);
    const Rbar = sum(ids.map((_, j) => sum(ALLY.map((t) => (vt(j, t) > 0 ? L(j, t) : 0))))) / sum(ids.map((_, j) => sum(ALLY.map((t) => vt(j, t)))));
    const e = ids.map((_, j) => ALLY.map((t) => (vt(j, t) > 0 ? L(j, t) / (vt(j, t) * Rbar) - 1 : null)));
    // noise per unit volume (within-entity) for scale: Var e_jt ≈ s/ṽ_jt
    let sn = 0, dn = 0; ids.forEach((_, j) => { const ts = ALLY.filter((t) => e[j][t] !== null); if (ts.length < 2) return;
      const vs = ts.map((t) => vt(j, t)), m = sum(ts.map((t, i) => vs[i] * e[j][t])) / sum(vs); ts.forEach((t, i) => { sn += vs[i] * (e[j][t] - m) ** 2; }); dn += ts.length - 1; });
    const s = sn / dn;
    for (const [gl, gf] of Object.entries(groups)) {
      const by = new Map(); ids.forEach((_, j) => { const g = gf(j); if (g === null || g === -2) return; if (!by.has(g)) by.set(g, []); by.get(g).push(j); });
      const est = (years) => { let ns = 0, ds = 0, nd = 0, dd = 0;
        for (const mem of by.values()) for (const t of years) for (const u of years) {
          // Σ_{j≠k} a_j b_k = (Σa)(Σb) − Σ a_j b_j, with a = ṽe, b = ṽe (weights ω = ṽṽ)
          let A = 0, B = 0, AB = 0, VA = 0, VB = 0, VV = 0;
          for (const j of mem) { const at = e[j][t] !== null ? vt(j, t) : 0, bu = e[j][u] !== null ? vt(j, u) : 0;
            const xa = at ? at * e[j][t] : 0, xb = bu ? bu * e[j][u] : 0; A += xa; B += xb; AB += xa * xb; VA += at; VB += bu; VV += at * bu; }
          const num = A * B - AB, den = VA * VB - VV; if (t === u) { ns += num; ds += den; } else { nd += num; dd += den; } }
        return ns / ds - nd / dd; };
      const c = est(ALLY), jk = ALLY.map((t) => est(ALLY.filter((u) => u !== t))), jm = sum(jk) / T;
      const se = Math.sqrt((T - 1) / T * sum(jk.map((x) => (x - jm) ** 2)));
      const vmed = [...ids.keys()].map((j) => sum(ALLY.map((t) => vt(j, t))) / T).filter((x) => x > 0).sort((a, b) => a - b), v90 = vmed[Math.floor(0.9 * vmed.length)];
      console.log(`  ${lab.padEnd(11)} ${gl.padEnd(12)} ${String(by.size).padStart(4)} groups: c = ${c.toPrecision(3)} ± ${se.toPrecision(2)} (jackknife over years);` +
        ` noise s/ṽ at the 90% entity ${(s / v90).toPrecision(3)}, so ρ ≈ ${(c / (s / v90)).toPrecision(2)} there`);
    }
  }
}
