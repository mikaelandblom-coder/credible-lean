// S269: S99 on LGPIF again with the year-aware factor repaired for the entity levels (Finding 55 (D), correction 2026-12-29).
//
// PROTOCOL (written and committed before this script was first run)
// Question. S99's γ_Q = (1 − (Q/(T−1))/χ²)⁺ counts the entities' own levels as signal. How far does the factor move
//   when they are taken out, and does the held-out score change against γ_Q and against the cross-validated factor γ CV?
// The repaired factor. The finding: γ = (1 − (Q/(T−1) + τ̂²·T·tr(V_t⁻¹LLᵀ))/χ²)⁺. It is stated (and proved,
//   Core.integral_yearChi2_eq_signal_add) with ONE metric V_t for χ² = T·δ̄ᵀV_t⁻¹δ̄ and for Q, V_t holding noise only.
//   S99 does not do that: χ² is in the metric of the pooled entity-clustered sandwich V_p, Q in that of each year's
//   sandwich. So the term needs a choice. Q, χ², the GLM and everything else stay exactly as in S99.
//   A (PRIMARY): V_t/T = V_p, the metric χ² uses, so the term is τ̂²·tr(V_p⁻¹LLᵀ), the levels' share of χ² as S99
//     computes it. L = A⁻¹[a_1 … a_J], a_j = Σ_t w_jt μ_jt^{2−p} x_jt, A = Σ_j Σ_t w μ^{2−p} x xᵀ (pooled fit).
//   B (check): the term year by year in Q's metric, τ̂²·Σ_t tr(V_t⁻¹L_tL_tᵀ), V_t the year's sandwich, L_t from that year.
//   C (check, no τ̂²): the levels' share from the covariance of an entity's score contributions in different years:
//     Σ_j T_j/(T_j−1)·Σ_{t≠s} u_jt u_jsᵀ between A⁻¹'s (times n/(n−1), as the sandwich), traced against V_p⁻¹.
//   τ̂² in A and B: the Bühlmann–Straub moment estimate (S93's mbs, one layer, projected to ≥ 0) on the relativities
//     loss/(w μ) of the GLM as fitted on the training years, volume w μ^{2−p} (the Tweedie weight, as in S148).
// Primary score: coverage-weighted Poisson deviance, pool = 100, leave one year out, price = tariff × split credibility.
// Comparisons: A − γ_Q and A − γ CV, paired, entity-clustered SE; each year's difference is printed too. Secondary:
//   the tariff alone; unsplit; MSE, MAE, Gini; B and C. No per-block factor (S99's "γ_Q blocks" is not repaired here).
// Data and replications: LGPIF 2006–2010, the five folds; no random draws except S99's entity bootstrap for Gini (seed
//   20261130). ALREADY SEEN: these data and these folds (S97–S99, S148), γ_Q 0.55, γ CV 0.35 on all years, the note that
//   γ about 0.3 did best held out (S98), and S148's small τ̂². The repair can only lower γ, towards γ CV: a gain on
//   these data is therefore expected if anything and confirms nothing.
// Expected: the finding says the factors should move little. Against that: A moves a factor by more than 0.05.
// Against the repair: A scores worse than γ_Q by more than 2 SE. Within 2 SE is "no difference seen".
// Checks before reading anything: the recomputed χ² equals S99's, and γ_Q's held-out rows equal S99's saved output
//   (deviance 100.2 alone, 98.9 split).
// Limits known in advance: no fresh data; entity-clustered SE ignores year shocks shared by entities; V_t in S99
//   contains the levels within a year, which the theorem's V_t does not.
// Run: node studies/runs/lgpif-glm-levels.js
'use strict';
const G = require('./lgpif-glm.js'), S = require('./lgpif-glm-shrink.js'), Yr = require('./lgpif-glm-years.js');
const { D, X, pp, FEAT, ALL, irls, fitGLM, credOnGLM } = G;
const { rowsOf, shrunk, gammaCV, report, pdev } = S;
const { ids, w, YEARS, T, sum, zeros, inv, mbs, fits, Sclaims } = D;
const ALLY = [0, 1, 2, 3, 4];
const C11 = ALL.filter((a) => FEAT[a] !== 'NoClaimCredit'), K = C11.length, SL = C11.map((_, i) => i).slice(1); // slopes
const sub = (M) => SL.map((a) => SL.map((c) => M[a][c]));
const mm = (P, Q) => P.map((r) => Q[0].map((_, c) => sum(r.map((x, i) => x * Q[i][c]))));
const trDiv = (V, C) => { const Vi = inv(sub(V)), Cs = sub(C); return sum(Vi.map((r, a) => sum(r.map((x, c) => x * Cs[c][a])))); };
const proj = (rows) => rows.map((r) => ({ ...r, x: C11.map((c) => r.x[c]) }));
const muRow = (b, x) => Math.exp(sum(x.map((v, a) => v * b[a])));

// The pieces of the pooled or a one-year fit: Ai = A⁻¹, V = entity-clustered sandwich (as S99's), per entity the sum
// a_j of its information weights × x, and the cross-year part of the sandwich's middle.
function pieces(rows, b, p) {
  const A = zeros(K), E = new Map();
  for (const r of rows) { const mu = muRow(b, r.x), W = r.w * mu ** (2 - p), s = r.w * mu ** (1 - p) * (r.y - mu);
    for (let a = 0; a < K; a++) for (let c = 0; c < K; c++) A[a][c] += W * r.x[a] * r.x[c];
    if (!E.has(r.j)) E.set(r.j, []); E.get(r.j).push({ a: r.x.map((x) => W * x), u: r.x.map((x) => s * x) }); }
  const B = zeros(K), AA = zeros(K), Bc = zeros(K);
  for (const list of E.values()) {
    const u = C11.map((_, a) => sum(list.map((o) => o.u[a]))), a_ = C11.map((_, a) => sum(list.map((o) => o.a[a]))), n = list.length;
    for (let a = 0; a < K; a++) for (let c = 0; c < K; c++) { B[a][c] += u[a] * u[c]; AA[a][c] += a_[a] * a_[c];
      if (n > 1) Bc[a][c] += n / (n - 1) * (u[a] * u[c] - sum(list.map((o) => o.u[a] * o.u[c]))); }
  }
  const Ai = inv(A), n = E.size, f = n / (n - 1), sw = (M, k = 1) => mm(mm(Ai, M), Ai).map((r) => r.map((x) => x * k));
  return { V: sw(B, f), LL: sw(AA), Cx: sw(Bc, f) };
}

function tau2Of(train, mu, p) {
  const v = ids.map((_, j) => train.map((t) => (w[j][t] > 0 && X[j][t] ? w[j][t] * mu[j][t] ** (2 - p) : 0)));
  const R = ids.map((_, j) => train.map((t, i) => [v[j][i] > 0 ? pp(j, t) / mu[j][t] : 0]));
  return mbs(R, v, null).Lam[0][0];
}

function factors(train, g) {
  const Y = Yr.yearSpread(train, g.p), rows = proj(rowsOf(train)), b = irls(rows, g.p, C11.map((_, i) => i));
  const P = pieces(rows, b, g.p), bs = SL.map((i) => b[i]), Vi = inv(sub(P.V));
  const chi = sum(bs.map((x, a) => x * sum(bs.map((y, c) => Vi[a][c] * y))));
  if (Math.abs(chi / Y.all.chi - 1) > 1e-4) throw new Error(`χ² does not match S99: ${chi} against ${Y.all.chi}`);
  const full = fitGLM(rowsOf(train), ALL).b; // the GLM as fitted, all covariates, for τ̂²
  const mu = ids.map((_, j) => YEARS.map((_, t) => (X[j][t] ? muRow(full, X[j][t]) : NaN)));
  const t2 = tau2Of(train, mu, g.p);
  const per = train.map((t) => { const r = proj(rowsOf([t])), bt = irls(r, g.p, C11.map((_, i) => i)); return pieces(r, bt, g.p); });
  const lam = { A: t2 * trDiv(P.V, P.LL), B: t2 * sum(per.map((x) => trDiv(x.V, x.LL))), C: trDiv(P.V, P.Cx) };
  const spread = Y.all.Q / (train.length - 1);
  const gm = Object.fromEntries(Object.entries(lam).map(([k, l]) => [k, Math.min(1, Math.max(0, 1 - (spread + l) / Y.all.chi))]));
  return { Q: Y.all.Q, chi: Y.all.chi, spread, t2, lam, gm, gQ: Y.all.g };
}

const VARS = ['GLM γ Q', 'GLM γ CV', 'GLM γ A', 'GLM γ B', 'GLM γ C'];
function fold(train) {
  const rows = rowsOf(train), g = fitGLM(rows, ALL), F = factors(train, g), gcv = gammaCV(train);
  const gam = { 'GLM γ Q': F.gQ, 'GLM γ CV': gcv, 'GLM γ A': F.gm.A, 'GLM γ B': F.gm.B, 'GLM γ C': F.gm.C };
  const out = {};
  for (const v of VARS) { const f = shrunk(rows, g.b, ALL.map(() => gam[v])), mu = ids.map((_, j) => YEARS.map((_, t) => (X[j][t] ? f(X[j][t]) : NaN)));
    out[v] = { mu, C: credOnGLM(train, mu, false).out }; }
  return { F, gcv, gam, out, S93: fits(train, Sclaims) };
}
const line = (F, gcv) => `Q/(T−1) ${F.spread.toFixed(1)}, χ² ${F.chi.toFixed(1)}, τ̂² ${F.t2.toFixed(3)}; levels' term A ${F.lam.A.toFixed(2)}, B ${F.lam.B.toFixed(2)}, C ${F.lam.C.toFixed(2)}; ` +
  `γ_Q ${F.gQ.toFixed(3)}, A ${F.gm.A.toFixed(3)}, B ${F.gm.B.toFixed(3)}, C ${F.gm.C.toFixed(3)}, CV ${gcv.toFixed(2)}`;

console.log('S269. LGPIF, the year-aware factor with the entity levels taken out (Finding 55 (D)); see the protocol in the script.');
console.log(`all five years: ${line(factors(ALLY, fitGLM(rowsOf(ALLY), ALL)), gammaCV(ALLY))}`);
const recs = [], names = ['pool', ...VARS.flatMap((v) => [`${v} rebal`, `${v} × unsplit`, `${v} × split`])];
console.log('per fold (held-out year):');
for (let h = 0; h < T; h++) {
  const train = ALLY.filter((t) => t !== h), F = fold(train);
  console.log(`  ${YEARS[h]}: ${line(F.F, F.gcv)}`);
  ids.forEach((_, j) => { if (!(w[j][h] > 0) || !X[j][h] || !(sum(train.map((t) => w[j][t])) > 0)) return;
    const pred = { pool: F.S93.pool[j] };
    for (const v of VARS) { const o = F.out[v]; pred[`${v} rebal`] = o.mu[j][h] * o.C['layer pool'][j];
      pred[`${v} × unsplit`] = o.mu[j][h] * o.C['layer unsplit'][j]; pred[`${v} × split`] = o.mu[j][h] * o.C['layer split'][j]; }
    recs.push({ j, h, v: w[j][h], y: pp(j, h), pred }); });
}
console.log(`\nheld out (leave one year out), ${recs.length} entity-years`);
for (const kind of ['× split', 'rebal']) for (const base of ['GLM γ Q', 'GLM γ CV']) {
  console.log(`\n--- ${kind === 'rebal' ? 'tariff alone' : 'tariff × split credibility'}, differences to ${base}`);
  report(recs, ['pool', ...VARS.map((v) => `${v} ${kind}`)], `${base} ${kind}`, []);
}
console.log('\nPoisson deviance difference by held-out year, % of that year\'s pool (tariff × split):');
for (const base of ['GLM γ Q', 'GLM γ CV']) for (const v of ['GLM γ A', 'GLM γ B', 'GLM γ C']) {
  const d = YEARS.map((_, h) => { const rs = recs.filter((r) => r.h === h), e = (n) => sum(rs.map((r) => r.v * pdev(r.pred[n], r.y)));
    return (e(`${v} × split`) - e(`${base} × split`)) / e('pool') * 100; });
  console.log(`  ${`${v} − ${base}`.padEnd(24)}` + d.map((x) => x.toFixed(2).padStart(7)).join(''));
}
console.log(`\nReference: S269, seed 20261130, engine ${process.env.STUDY_COMMIT || 'uncommitted'}`);
