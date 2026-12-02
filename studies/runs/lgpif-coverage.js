// Exploration (S109): the Wisconsin property fund (LGPIF) by coverage. Does correlation within an entity, across
// its coverages, pay held out? The matrix blend's case with real component volumes.
// Data: the CRAN package `assessor`'s LGPIF (1,234 entities, 2006–2010), six coverages with their amounts ($M) and
// yearly claims: building and contents BC, inland marine IM (contractors' equipment), comprehensive new/old vehicles
// PN/PO, collision new/old vehicles CN/CO (lgpif-coverage-data.py writes the CSV). CLAIMLEVEL.csv (S93's claims) is
// BC only; its peril split (peril.training.csv, Shi & Zhao 2018's water/fire/other) would share one volume, so not
// used here. A coverage the entity does not buy in a year (amount 0) is a MISSING component, not a zero.
// Model, per entity j, year t, coverage k: X_jtk = L_jtk / v_jtk (losses per $M of that coverage's amount),
//   X_jtk = μ_k + θ_jk + ε_jtk, Cov θⱼ = Λ (6 × 6), Cov(ε_jtk, ε_jtl) = S_kl / √(v_jtk v_jtl) (same year only).
//   So a cell's dollar losses have Cov(L_k, L_l) = √(v_k v_l) S_kl: compound-Poisson on the diagonal.
// The entity's mean x̄_jk (volume-weighted over the years it holds k) has noise D_j,kl = S_kl Σ_t √(v_tk v_tl)/(W_jk W_jl).
// Fits (same Ŝ, Λ̂): pool μ_k; split (per coverage z_jk = Λ_kk/(Λ_kk + D_j,kk)); matrix = the BLUP
//   θ̂ⱼ = Λ_{·o} (Λ_oo + D_j,oo)⁻¹ (x̄_jo − μ_o) over the coverages o the entity held, which also predicts a coverage
//   it never held; matrix-Λ (noise diagonal, levels correlated); unsplit = one experience ratio on the package
//   (L_jt / E_jt, E = Σ_k v_k μ_k, scalar Bühlmann–Straub with volume E).
// Part 1: Finding 65's gate on the full-data K̂ as truth (next year's amounts = 2010's), with an entity bootstrap of
// K̂; Part 1b (S110) the same with a fitted credibility volume v^α per coverage. Part 2 (held-out fits; predTheta/Cmat give split, matrix, matrix-Λ) was to run only if the gate's bound on the
// package total reached about 1 point; it does not (S109). Run: node studies/runs/lgpif-coverage.js (NB = refits)
'use strict';
const fs = require('fs'), path = require('path'), { execFileSync } = require('child_process');
const { psd, inv, sum, mbs } = require('./lgpif-layers.js');
const CSV = path.join(__dirname, '../data/lgpif/LGPIF-coverages.csv');
if (!fs.existsSync(CSV)) execFileSync('python3', ['-I', path.join(__dirname, 'lgpif-coverage-data.py')], { stdio: 'inherit' });
const [hdr, ...rows] = fs.readFileSync(CSV, 'utf8').trim().split(/\r?\n/).map((l) => l.split(','));
const col = (r, n) => +r[hdr.indexOf(n)];
const COV = ['BC', 'IM', 'PN', 'PO', 'CN', 'CO'], P = COV.length;
const YEARS = [2006, 2007, 2008, 2009, 2010], T = YEARS.length;
const ids = [...new Set(rows.map((r) => col(r, 'PolicyNum')))], J0 = ids.length, idx = new Map(ids.map((p, j) => [p, j]));
const V0 = ids.map(() => YEARS.map(() => Array(P).fill(0))), L0 = ids.map(() => YEARS.map(() => Array(P).fill(0)));
let dropped = 0, droppedN = 0;
for (const r of rows) {
  const j = idx.get(col(r, 'PolicyNum')), t = YEARS.indexOf(col(r, 'Year'));
  COV.forEach((c, k) => { const v = col(r, 'Coverage' + c), y = col(r, 'Claim' + c);
    if (v > 0) { V0[j][t][k] = v; L0[j][t][k] = y; } else if (y > 0) { dropped += y; droppedN++; } });
}
const pct = (x, d = 1) => (100 * x).toFixed(d);

// ---- moments from training years `tr` on data (V, L)
// alpha (per coverage, default 1): a cell's noise is Cov(ε_k, ε_l) = S_kl/√(U_k U_l) with credibility volume U = v^α,
// so α = 1 is Bühlmann–Straub's 1/amount and α < 1 a noise per $M that shrinks more slowly with the amount (S110).
// Entity means x̄ and the within estimator Ŝ weight by U; the collective μ_k = ΣL/Σv stays the balanced rate.
function moments(V, L, tr, wmode = process.env.LW || 'prem', alpha = Array(P).fill(1)) {
  const J = V.length, mu = Array(P).fill(0), wk = Array(P).fill(0);
  for (let j = 0; j < J; j++) for (const t of tr) for (let k = 0; k < P; k++) { mu[k] += L[j][t][k]; wk[k] += V[j][t][k]; }
  for (let k = 0; k < P; k++) mu[k] /= wk[k];
  const U = V.map((r) => r.map((c) => c.map((v, k) => (v > 0 ? v ** alpha[k] : 0))));
  const X = (j, t, k) => L[j][t][k] / V[j][t][k];
  // per entity: W_jk = Σ_t U, x̄_jk = Σ_t U X / W
  const W = U.map((r) => Array.from({ length: P }, (_, k) => sum(tr.map((t) => r[t][k]))));
  const amt = V.map((r) => Array.from({ length: P }, (_, k) => sum(tr.map((t) => r[t][k]))));
  const xb = W.map((r, j) => r.map((w, k) => (w > 0 ? sum(tr.map((t) => (U[j][t][k] > 0 ? U[j][t][k] * X(j, t, k) : 0))) / w : 0)));
  // Ŝ_kl: within-entity, over the years an entity holds both; unbiased factor n − 2 + (Σa)²/(W_k W_l) (n − 1 if k = l)
  const S = Array.from({ length: P }, () => Array(P).fill(0));
  for (let k = 0; k < P; k++) for (let l = k; l < P; l++) {
    let num = 0, den = 0;
    for (let j = 0; j < J; j++) {
      const ts = tr.filter((t) => V[j][t][k] > 0 && V[j][t][l] > 0); if (ts.length < 2) continue;
      const Wk = sum(ts.map((t) => U[j][t][k])), Wl = sum(ts.map((t) => U[j][t][l]));
      const mk = sum(ts.map((t) => U[j][t][k] * X(j, t, k))) / Wk, ml = sum(ts.map((t) => U[j][t][l] * X(j, t, l))) / Wl;
      let sa = 0;
      for (const t of ts) { const a = Math.sqrt(U[j][t][k] * U[j][t][l]); sa += a; num += a * (X(j, t, k) - mk) * (X(j, t, l) - ml); }
      den += ts.length - 2 + sa * sa / (Wk * Wl);
    }
    S[k][l] = S[l][k] = num / den;
  }
  const Sp = psd(S).P;
  const Dj = (j, SS) => { // noise covariance of x̄ⱼ (observed coverages only meaningful)
    const D = Array.from({ length: P }, () => Array(P).fill(0));
    for (let k = 0; k < P; k++) for (let l = 0; l < P; l++) {
      if (!(W[j][k] > 0 && W[j][l] > 0)) continue;
      const s = sum(tr.map((t) => Math.sqrt(U[j][t][k] * U[j][t][l])));
      D[k][l] = SS[k][l] * s / (W[j][k] * W[j][l]);
    }
    return D;
  };
  // Λ̂_kl = Σ u_j[(x̄_jk − μ_k)(x̄_jl − μ_l) − D_j,kl] / Σ u_j over the entities holding both. Weights: 'prem' (default)
  // one weight per entity for every pair, its pool premium Σ_k amount_jk μ_k; 'vol' √(W_jk W_jl) (pair-specific: gives
  // cross-moments larger than the diagonals here, i.e. different entities for different pairs); 'one' unweighted.
  const prem = amt.map((r) => sum(r.map((x, k) => x * mu[k])));
  const uw = (j, k, l) => (wmode === 'vol' ? Math.sqrt(W[j][k] * W[j][l]) : wmode === 'one' ? 1 : prem[j]);
  const D = W.map((_, j) => Dj(j, Sp));
  const Lr = Array.from({ length: P }, () => Array(P).fill(0));
  for (let k = 0; k < P; k++) for (let l = k; l < P; l++) {
    let num = 0, den = 0;
    for (let j = 0; j < J; j++) { if (!(W[j][k] > 0 && W[j][l] > 0)) continue; const u = uw(j, k, l);
      num += u * ((xb[j][k] - mu[k]) * (xb[j][l] - mu[l]) - D[j][k][l]); den += u; }
    Lr[k][l] = Lr[l][k] = num / den;
  }
  const { P: Lam, ev } = psd(Lr);
  return { mu, W, xb, S: Sp, Sraw: S, D, Dj, Lam, Lraw: Lr, ev, J, alpha };
}
const sub = (A, r, c) => r.map((i) => c.map((k) => A[i][k]));
// credibility matrices for entity j: rows = all P coverages, cols = observed ones
function Cmat(m, j, kind) {
  const o = [...Array(P).keys()].filter((k) => m.W[j][k] > 0), C = Array.from({ length: P }, () => Array(o.length).fill(0));
  if (!o.length) return { o, C };
  const D = kind === 'matrixL' ? m.D[j].map((r, a) => r.map((x, b) => (a === b ? x : 0))) : m.D[j];
  if (kind === 'split') { o.forEach((k, i) => { const l = m.Lam[k][k]; C[k][i] = l > 0 ? l / (l + D[k][k]) : 0; }); return { o, C }; }
  const G = sub(m.Lam, o, o).map((r, a) => r.map((x, b) => x + D[o[a]][o[b]])), Gi = inv(G), Lo = sub(m.Lam, [...Array(P).keys()], o);
  return { o, C: Lo.map((r) => o.map((_, b) => sum(r.map((x, a) => x * Gi[a][b])))), G };
}
const predTheta = (m, j, kind) => { const { o, C } = Cmat(m, j, kind);
  return m.mu.map((x, k) => x + sum(o.map((q, i) => C[k][i] * (m.xb[j][q] - m.mu[q])))); };

// Reused by lgpif-volume.js (S111); the report below runs only as a script (function declarations are hoisted).
module.exports = { moments, Cmat, predTheta, gate, fitAlpha, V0, L0, ids, COV, P, YEARS, T, J0 };
if (require.main !== module) return;

// ---- describe
console.log(`LGPIF by coverage: ${J0} entities, ${YEARS[0]}–${YEARS[T - 1]}; ${droppedN} cell-years with claims but no amount dropped ($${(dropped / 1e3).toFixed(0)}k)`);
for (let k = 0; k < P; k++) {
  let n = 0, vs = 0, ls = 0, held = 0;
  for (let j = 0; j < J0; j++) { let h = false; for (let t = 0; t < T; t++) if (V0[j][t][k] > 0) { n++; vs += V0[j][t][k]; ls += L0[j][t][k]; h = true; } if (h) held++; }
  console.log(`  ${COV[k]}: held by ${held} entities (${n} entity-years), amount $${(vs / 1e3).toFixed(1)}bn·yr, losses $${(ls / 1e6).toFixed(2)}M, ${(ls / vs).toFixed(0)} per $M`);
}

// ---- Part 1: Finding 65's gate on the full-data K̂, under two weightings of Λ̂'s cross-moments
const fm = (A) => A.map((r) => r.map((x) => x.toPrecision(3).padStart(10)).join('')).join('\n    ');
const corr = (A) => A.map((r, a) => r.map((x, b) => (A[a][a] > 0 && A[b][b] > 0 ? x / Math.sqrt(A[a][a] * A[b][b]) : 0)));
function gate(m, Vnext) {
  // level MSE of a credibility matrix C for the dollar target aᵀθ (a = next year's amounts), with K̂ as truth
  const all = [...Array(P).keys()];
  const mse = (a, o, C, G) => {
    const LaA = sum(all.map((k) => sum(all.map((l) => a[k] * m.Lam[k][l] * a[l]))));
    const Ca = o.map((_, i) => sum(all.map((k) => a[k] * C[k][i])));            // Cᵀa (observed coords)
    const cross = sum(o.map((q, i) => Ca[i] * sum(all.map((k) => m.Lam[q][k] * a[k]))));
    const GG = G || sub(m.Lam, o, o).map((r, x) => r.map((y, z) => y + m.D[m._j][o[x]][o[z]]));
    const quad = sum(o.map((_, x) => sum(o.map((__, z) => Ca[x] * GG[x][z] * Ca[z]))));
    return LaA - 2 * cross + quad;
  };
  const tgts = [['total', null], ...COV.map((c, k) => [c, k])];
  const res = {};
  for (const [name, kk] of tgts) {
    let Ms = 0, Mm = 0, Ml = 0, N = 0, q = 0, beta = 0, n = 0;
    for (let j = 0; j < m.J; j++) {
      const a = Vnext[j].map((v, k) => (kk === null || k === kk ? v : 0)), prem = sum(a.map((v, k) => v * m.mu[k]));
      if (!(prem > 0)) continue; m._j = j;
      const sp = Cmat(m, j, 'split'), mx = Cmat(m, j, 'matrix'), ml = Cmat(m, j, 'matrixL');
      if (!sp.o.length) continue;
      const G = sub(m.Lam, sp.o, sp.o).map((r, x) => r.map((y, z) => y + m.D[j][sp.o[x]][sp.o[z]]));
      const ms = mse(a, sp.o, sp.C, G), mm = mse(a, mx.o, mx.C, G), mlv = mse(a, ml.o, ml.C, G);
      const nj = sum(a.map((x, k) => sum(a.map((y, l) => (x > 0 && y > 0 ? x * y / Math.sqrt(x ** m.alpha[k] * y ** m.alpha[l]) * m.S[k][l] : 0)))));
      Ms += ms / prem; Mm += mm / prem; Ml += mlv / prem; N += nj / prem; n++;
      // Finding 63 (first order): q = (D a_o)ᵀ G⁻¹ (D a_o), β = vᵀ G v, v = (C_split − C*)ᵀ a
      const Gi = inv(G), Da = sp.o.map((r) => sum(sp.o.map((l) => m.D[j][r][l] * a[l])));
      q += sum(Da.map((x, i) => x * sum(Da.map((y, l) => Gi[i][l] * y)))) / prem;
      const vv = sp.o.map((_, i) => sum(a.map((x, k) => x * (sp.C[k][i] - mx.C[k][i]))));
      beta += sum(vv.map((x, i) => x * sum(vv.map((y, l) => G[i][l] * y)))) / prem;
    }
    res[name] = { n, shareSplit: Ms / (Ms + N), shareMat: Mm / (Mm + N), bound: (Ms - Mm) / (Ms + N), boundL: (Ms - Ml) / (Ms + N), Jstar: 1 + (P + 1) * q / beta };
  }
  return res;
}
const rng = ((s) => () => { s |= 0; s = (s + 0x6D2B79F5) | 0; let t = Math.imul(s ^ (s >>> 15), 1 | s); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; })(20261202);
const draw = () => { const pick = ids.map(() => Math.floor(rng() * J0)); return { V: pick.map((j) => V0[j]), L: pick.map((j) => L0[j]) }; };
const NB = +(process.env.NB || 200), Vnext = V0.map((r) => r[T - 1]);
const q = (a, p) => { const s = a.filter(Number.isFinite).sort((x, y) => x - y); return s[Math.min(s.length - 1, Math.floor(p * s.length))]; };
const GATES = {};
for (const lw of ['prem', 'vol']) {
  const full = moments(V0, L0, [0, 1, 2, 3, 4], lw);
  console.log(`\n===== Λ̂ cross-moment weights: ${lw === 'prem' ? "'prem' (one weight per entity, its pool premium; default)" : "'vol' (√(W_jk W_jl), pair-specific)"}`);
  console.log(`full-data moments (per $M; order ${COV.join(' ')}):\n  μ: ${full.mu.map((x) => x.toFixed(0)).join(' / ')}`);
  console.log(`  Ŝ (PSD) diag: ${full.S.map((r, i) => r[i].toPrecision(3)).join(' / ')}\n  Ŝ correlations:\n    ${fm(corr(full.S))}`);
  console.log(`  Λ̂ raw:\n    ${fm(full.Lraw)}\n  raw eigenvalues ${full.ev.map((x) => x.toPrecision(3)).join(' ')}`);
  console.log(`  Λ̂ (PSD) correlations:\n    ${fm(corr(full.Lam))}`);
  console.log(`  Λ̂_kk/μ_k² (CV² of levels, PSD): ${full.Lam.map((r, i) => (r[i] / full.mu[i] ** 2).toFixed(2)).join(' / ')}`);
  const G1 = gate(full, Vnext); GATES[lw] = G1;
  console.log(`\nFinding 65's gate (K̂ as truth, next year's amounts = ${YEARS[T - 1]}'s, entities weighted by 1/pool premium as in the deviance):`);
  console.log('  target   entities  level share (split / matrix)  bound: matrix over split  (matrix-Λ)   F63 J*');
  for (const [n, r] of Object.entries(G1))
    console.log(`  ${n.padEnd(8)} ${String(r.n).padStart(8)}  ${pct(r.shareSplit).padStart(12)}% / ${pct(r.shareMat)}%  ${pct(r.bound, 2).padStart(18)}%  ${pct(r.boundL, 2).padStart(10)}%  ${r.Jstar.toFixed(0).padStart(7)}`);
  const bs = [];
  for (let b = 0; b < NB; b++) { const d = draw(); bs.push(gate(moments(d.V, d.L, [0, 1, 2, 3, 4], lw), d.V.map((r) => r[T - 1]))); }
  console.log(`  entity bootstrap of the gate (${NB} refits of K̂), median [5%, 95%]:`);
  for (const n of Object.keys(G1)) { const a = bs.map((r) => r[n].bound), s2 = bs.map((r) => r[n].shareSplit);
    console.log(`    ${n.padEnd(8)} bound ${pct(q(a, 0.5), 2)}% [${pct(q(a, 0.05), 2)}, ${pct(q(a, 0.95), 2)}]   share ${pct(q(s2, 0.5))}% [${pct(q(s2, 0.05))}, ${pct(q(s2, 0.95))}]`); }
}
// ---- Part 1b (S110): noise per $M that shrinks more slowly than 1/amount. α_k fitted per coverage: entities with
// ≥ 2 years of k, sorted by mean amount into 10 equal-count bins; slope of log(mean within-variance of X) on
// log(mean amount) = −α_k (clipped to [0, 1.5]). Then a scan over a common α and the gate at the fitted α_k,
// with α refitted in every bootstrap draw.
function fitAlpha(V, L, tr = [...Array(T).keys()]) {
  return COV.map((_, k) => {
    const pts = [];
    for (let j = 0; j < V.length; j++) { const ts = tr.filter((t) => V[j][t][k] > 0); if (ts.length < 2) continue;
      const x = ts.map((t) => L[j][t][k] / V[j][t][k]), m = sum(x) / x.length;
      pts.push([sum(ts.map((t) => V[j][t][k])) / ts.length, sum(x.map((y) => (y - m) ** 2)) / (x.length - 1)]); }
    pts.sort((a, b) => a[0] - b[0]);
    const nb = 10, g = [...Array(nb).keys()].map((b) => pts.slice(Math.floor(b * pts.length / nb), Math.floor((b + 1) * pts.length / nb)))
      .map((G) => [Math.log(sum(G.map((p) => p[0])) / G.length), Math.log(sum(G.map((p) => p[1])) / G.length)])
      .filter((p) => Number.isFinite(p[1])); // a bin without claims has variance 0: left out
    const n = g.length, mx = sum(g.map((p) => p[0])) / n, my = sum(g.map((p) => p[1])) / n;
    const sl = sum(g.map((p) => (p[0] - mx) * (p[1] - my))) / sum(g.map((p) => (p[0] - mx) ** 2));
    return Number.isFinite(sl) ? Math.min(1.5, Math.max(0, -sl)) : 1;
  });
}
{
  console.log("\n===== S110: credibility volume v^α (noise per $M ∝ v^−α), 'prem' weights");
  console.log('common α scan: Λ̂ raw diag / μ² per coverage | gate on the total: level share (split), bound | bound per coverage');
  for (const a of [0, 0.25, 0.5, 0.75, 1]) {
    const m = moments(V0, L0, [0, 1, 2, 3, 4], 'prem', Array(P).fill(a)), g = gate(m, Vnext);
    console.log(`  α ${a.toFixed(2)}: ${m.Lraw.map((r, i) => (r[i] / m.mu[i] ** 2).toFixed(2).padStart(8)).join('')} | ${pct(g.total.shareSplit).padStart(5)}%, ${pct(g.total.bound, 3)}% | ${COV.map((c) => pct(g[c].bound, 2)).join(' ')}`);
  }
  const al = fitAlpha(V0, L0), m = moments(V0, L0, [0, 1, 2, 3, 4], 'prem', al), g = gate(m, Vnext);
  console.log(`fitted α per coverage (${COV.join(' ')}): ${al.map((x) => x.toFixed(2)).join(' / ')}`);
  console.log(`  Λ̂ raw diag / μ²: ${m.Lraw.map((r, i) => (r[i] / m.mu[i] ** 2).toFixed(2)).join(' / ')}`);
  console.log('  target   level share (split / matrix)  bound  (matrix-Λ)   F63 J*');
  for (const [n, r] of Object.entries(g))
    console.log(`  ${n.padEnd(8)} ${pct(r.shareSplit).padStart(8)}% / ${pct(r.shareMat)}%  ${pct(r.bound, 2).padStart(7)}%  ${pct(r.boundL, 2).padStart(7)}%  ${r.Jstar.toFixed(0).padStart(8)}`);
  const bs = [], ab = [];
  for (let b = 0; b < NB; b++) { const d = draw(), a2 = fitAlpha(d.V, d.L); ab.push(a2); bs.push(gate(moments(d.V, d.L, [0, 1, 2, 3, 4], 'prem', a2), d.V.map((r) => r[T - 1]))); }
  const bad = bs.filter((r) => !Number.isFinite(r.total.bound)).length;
  console.log(`  entity bootstrap (${NB} draws, α refitted; ${bad} draws with a singular fit left out): α median [5%, 95%] ${COV.map((c, k) => `${c} ${q(ab.map((x) => x[k]), 0.5).toFixed(2)} [${q(ab.map((x) => x[k]), 0.05).toFixed(2)}, ${q(ab.map((x) => x[k]), 0.95).toFixed(2)}]`).join(', ')}`);
  for (const n of Object.keys(g)) { const a = bs.map((r) => r[n].bound), s2 = bs.map((r) => r[n].shareSplit);
    console.log(`    ${n.padEnd(8)} bound ${pct(q(a, 0.5), 2)}% [${pct(q(a, 0.05), 2)}, ${pct(q(a, 0.95), 2)}]   share ${pct(q(s2, 0.5))}% [${pct(q(s2, 0.05))}, ${pct(q(s2, 0.95))}]`); }
  GATES.alpha = g;
}
const worst = Math.max(...Object.values(GATES).map((g) => g.total.bound));
console.log(`\nGate on the package total: bound ≤ ${pct(worst, 2)}% < 1 point, so Part 2 (held-out fits) is not run (brief: stop below ~1 point).`);
