// S124 (owner asked 2026-12-06): the (N, Z) span pricer of Finding 72 / S119 / S120 on policy-level data with several
// policies per cohort: euMTPL (CASdatasets, GPL >= 2), 2.37M policy-years, calendar years 7-9, cohorts = provinces (108) or
// province x gender x fuel (862). Per cohort and year the cell has N claims, Z claim-free policies, L loss, W exposure.
// Candidates, all fitted from the training years alone (S123's design, the app's pricers of app/layers.js re-done with
// the noise taken from the policies, since two training years leave no cohort-year replication to stack on):
//   pool, own (cohort mean), totals (BS on L/W), product (BS frequency x BS mean severity, rescaled to the training
//   loss), blend2 (totals + a(product - totals)), span (totals + a(product - totals) + b zF(zeta - zbar) psi: the
//   regressors of S119 with Z), zero-share Z column from the data. a, b by held-out-year stacking inside the training
//   years: fit on one training year, target the other (and back), weight W.
// Noise per unit of exposure: s2 = sum_cells (SqX - X^2/W) / sum_cells (n - 1) from the policies (X = N or L); per-claim
// severity noise from sum (SqY - L^2/N) / sum (positive policies - 1). Between-cohort variance as mbs/freqSevFit.
// Held out: leave one year out (3 folds), target the cell's pure premium L/W, weight W; level-matched (every price list
// multiplied by the held-out portfolio's loss rate over its own mean) so that relativities are scored, and raw.
// S125 (2026-12-06) reuses this file for pg15training (2 years, one training year per fold): optional arguments
// `csv def:type,...` and a column `part` ('all', or 0/1 = the two random halves of a year's policies, see pg15-data.py) used
// for the inner stack when a fold has a single training year; each direction (hold out one year) is also printed alone.
// Paired differences against the totals, clustered by cohort. Rows blend2*, span* are in-sample ceilings (coefficients fitted
// on the held-out year), not pricers. Run: node studies/runs/eumtpl-span.js   (S125: node studies/runs/eumtpl-span.js ../data/pg15-cells.csv subgroup2:all)
'use strict';
const fs = require('fs'), path = require('path');
const rows = fs.readFileSync(path.join(__dirname, process.argv[2] || '../data/eumtpl-cells.csv'), 'utf8').trim().split('\n').slice(1)
  .map((l) => l.split(',')).map((a) => ({ def: a[0], type: a[1], cohort: a[2], year: +a[3], n: +a[4], W: +a[5], N: +a[6], L: +a[7], Z: +a[8], SqN: +a[9], SqL: +a[10], SqY: +a[11], part: a[12] === undefined ? 'all' : a[12] }));
const sum = (v) => v.reduce((s, x) => s + x, 0);

function solve(A, b) { const n = b.length, M = A.map((r, i) => [...r, b[i]]);
  for (let c = 0; c < n; c++) { let p = c; for (let r = c + 1; r < n; r++) if (Math.abs(M[r][c]) > Math.abs(M[p][c])) p = r;
    [M[c], M[p]] = [M[p], M[c]]; for (let r = 0; r < n; r++) if (r !== c) { const f = M[r][c] / M[c][c]; for (let k = c; k <= n; k++) M[r][k] -= f * M[c][k]; } }
  return M.map((r, i) => r[n] / r[i]); }

// scalar BS: per-cohort sums X_j with volumes V_j, noise s2 per unit volume; returns the credibility prices and z
function bs(X, V, s2) {
  const J = X.length, Vt = sum(V), mu = sum(X) / Vt, m = X.map((x, j) => (V[j] > 0 ? x / V[j] : mu));
  const live = V.map((v) => v > 0), Jl = sum(live.map(Number));
  const Bm = sum(V.map((v, j) => v / Vt * (m[j] - mu) ** 2));
  const c = Jl > 1 ? (Jl - 1) / Jl / sum(V.map((v) => v / Vt * (1 - v / Vt))) : 0;
  const lam = Jl > 1 ? Math.max(c * (Bm * Jl / (Jl - 1) - s2 * Jl / Vt), 0) : 0;
  const z = V.map((v) => (lam > 0 && v > 0 ? lam / (lam + s2 / v) : 0));
  return { price: m.map((x, j) => mu + z[j] * (x - mu)), z, mu, lam };
}

// fit every pricer from the cells of the given years; cohorts = all cohort labels (empty ones get the collective)
function fit(cells, cohorts, years, part = 'all') {
  const A = cohorts.map(() => ({ n: 0, W: 0, N: 0, L: 0, Z: 0 }));
  let dfN = 0, ssN = 0, ssL = 0, dfY = 0, ssY = 0; const idx = new Map(cohorts.map((c, j) => [c, j]));
  for (const r of cells) { if (!years.includes(r.year) || r.part !== part) continue; const a = A[idx.get(r.cohort)];
    a.n += r.n; a.W += r.W; a.N += r.N; a.L += r.L; a.Z += r.Z;
    if (r.n > 1 && r.W > 0) { dfN += r.n - 1; ssN += r.SqN - r.N * r.N / r.W; ssL += r.SqL - r.L * r.L / r.W; }
    const pos = r.n - r.Z; if (pos > 1 && r.N > 0) { dfY += pos - 1; ssY += r.SqY - r.L * r.L / r.N; } }
  const W = A.map((a) => a.W), Wt = sum(W), Lt = sum(A.map((a) => a.L)), Nt = sum(A.map((a) => a.N));
  const tot = bs(A.map((a) => a.L), W, ssL / dfN), frq = bs(A.map((a) => a.N), W, ssN / dfN);
  // severity BS with claim counts as volumes (freqSevFit)
  const nj = A.map((a) => a.N), mY = Lt / Nt, s2Y = ssY / dfY, Yj = A.map((a) => (a.N > 0 ? a.L / a.N : mY));
  const K = nj.filter((x) => x > 0).length;
  const BmY = sum(nj.map((x, j) => x / Nt * (Yj[j] - mY) ** 2)), cY = K > 1 ? (K - 1) / K / sum(nj.map((x) => x / Nt * (1 - x / Nt))) : 0;
  const tau2 = K > 1 ? Math.max(cY * (BmY * K / (K - 1) - s2Y * K / Nt), 0) : 0;
  const zY = nj.map((x) => (tau2 > 0 && x > 0 ? tau2 / (tau2 + s2Y / x) : 0)), psi = Yj.map((y, j) => mY + zY[j] * (y - mY));
  let prod = frq.price.map((f, j) => f * psi[j]); const lvl = (Lt / Wt) / (sum(prod.map((p, j) => p * W[j])) / Wt); prod = prod.map((p) => p * lvl);
  const zbar = sum(A.map((a) => a.Z)) / sum(A.map((a) => a.n));
  const zreg = A.map((a, j) => (a.n > 0 ? frq.z[j] * (a.Z / a.n - zbar) * psi[j] * lvl : 0));
  return { pool: A.map(() => Lt / Wt), own: A.map((a) => (a.W > 0 ? a.L / a.W : Lt / Wt)), tot: tot.price, prod, zreg,
    zTot: tot.z, zF: frq.z, zY, W, info: { s2L: ssL / dfN, s2N: ssN / dfN, s2Y, lamL: tot.lam, lamN: frq.lam, tau2, zbar } };
}

// weighted least squares coefficients on columns xs (arrays per row) for target ys, weights ws
function wls(xs, ys, ws) { const k = xs[0].length, G = Array.from({ length: k }, () => Array(k).fill(0)), h = Array(k).fill(0);
  xs.forEach((x, i) => { for (let a = 0; a < k; a++) { h[a] += ws[i] * x[a] * ys[i]; for (let b = 0; b < k; b++) G[a][b] += ws[i] * x[a] * x[b]; } });
  const D = G.map((r, a) => Math.sqrt(r[a]) || 1), Gs = G.map((r, a) => r.map((x, b) => x / (D[a] * D[b]) + (a === b ? 1e-9 : 0)));
  return solve(Gs, h.map((x, a) => x / D[a])).map((x, a) => x / D[a]); }

function run(def, type, holds) {
  const cells = rows.filter((r) => r.def === def && r.type === type), cohorts = [...new Set(cells.map((r) => r.cohort))];
  const YEARS = [...new Set(cells.map((r) => r.year))].sort(), idx = new Map(cohorts.map((c, j) => [c, j]));
  const cell = (y, part = 'all') => { const o = cohorts.map(() => null); cells.filter((r) => r.year === y && r.part === part).forEach((r) => { o[idx.get(r.cohort)] = r; }); return o; };
  const names = ['pool', 'own', 'totals', 'product', 'blend2', 'span', 'blend2*', 'span*'];
  const keys = ['raw', 'lvl'], J = cohorts.length;
  const acc = {}; keys.forEach((k) => names.forEach((n) => { acc[k + n] = Array(J).fill(0); })); const wsum = Array(J).fill(0);
  const coefs = []; let infoSum = null; const zsum = { tot: 0, F: 0, Y: 0, wt: 0 };
  for (const h of holds || YEARS) {
    const tr = YEARS.filter((y) => y !== h), F = fit(cells, cohorts, tr);
    // inner stacking: fit on one training year, target the other
    const X2 = [], X1 = [], Y = [], Wt = [];
    // (one training year: fit on one random half of its policies, target the other half, and back)
    const inner = tr.length > 1 ? tr.map((b) => [tr.filter((y) => y !== b), 'all', b, 'all']) : [[tr, '0', tr[0], '1'], [tr, '1', tr[0], '0']];
    for (const [a, pf, b, pt] of inner) { const Fi = fit(cells, cohorts, a, pf), cb = cell(b, pt);
      cohorts.forEach((_, j) => { const c = cb[j]; if (!c || !(c.W > 0)) return;
        X1.push([Fi.prod[j] - Fi.tot[j]]); X2.push([Fi.prod[j] - Fi.tot[j], Fi.zreg[j]]); Y.push(c.L / c.W - Fi.tot[j]); Wt.push(c.W); }); }
    const c1 = wls(X1, Y, Wt), c2 = wls(X2, Y, Wt); coefs.push({ h, c1, c2 });
    const price = { pool: F.pool, own: F.own, totals: F.tot, product: F.prod,
      blend2: F.tot.map((t, j) => t + c1[0] * (F.prod[j] - t)), span: F.tot.map((t, j) => t + c2[0] * (F.prod[j] - t) + c2[1] * F.zreg[j]) };
    const ch = cell(h);
    { // oracle ceiling: the same two spans with coefficients fitted on the held-out year itself (in sample, not a pricer)
      const o1 = [], o2 = [], oy = [], ow = [], oj = [];
      cohorts.forEach((_, j) => { const c = ch[j]; if (!c || !(c.W > 0)) return; o1.push([F.prod[j] - F.tot[j]]); o2.push([F.prod[j] - F.tot[j], F.zreg[j]]); oy.push(c.L / c.W - F.tot[j]); ow.push(c.W); });
      const q1 = wls(o1, oy, ow), q2 = wls(o2, oy, ow); coefs[coefs.length - 1].oracle = [q1, q2];
      price['blend2*'] = F.tot.map((t, j) => t + q1[0] * (F.prod[j] - t)); price['span*'] = F.tot.map((t, j) => t + q2[0] * (F.prod[j] - t) + q2[1] * F.zreg[j]); }
    const Wh = ch.map((c) => (c ? c.W : 0)), Wht = sum(Wh), Lh = sum(ch.map((c) => (c ? c.L : 0)));
    names.forEach((n) => { const p = price[n], lv = (Lh / Wht) / (sum(p.map((x, j) => x * Wh[j])) / Wht);
      cohorts.forEach((_, j) => { const c = ch[j]; if (!c || !(c.W > 0)) return; const y = c.L / c.W;
        acc['raw' + n][j] += c.W * (y - p[j]) ** 2; acc['lvl' + n][j] += c.W * (y - lv * p[j]) ** 2; }); });
    cohorts.forEach((_, j) => { wsum[j] += Wh[j]; });
    const wv = F.W, wt = sum(wv); zsum.tot += sum(F.zTot.map((z, j) => z * wv[j])) / wt; zsum.F += sum(F.zF.map((z, j) => z * wv[j])) / wt; zsum.Y += sum(F.zY.map((z, j) => z * wv[j])) / wt; zsum.wt++;
    infoSum = F.info;
  }
  const Wall = sum(wsum);
  console.log(`\n=== ${def} / ${type}: ${J} cohorts, ${YEARS.length} years (held out ${holds ? holds.join('') + ' only' : 'each in turn'}), exposure ${Wall.toFixed(0)}`);
  console.log(`last fold's noise/between: s2L ${infoSum.s2L.toFixed(0)}, s2N ${infoSum.s2N.toFixed(3)}, s2Y ${infoSum.s2Y.toExponential(2)}, lamL ${infoSum.lamL.toFixed(0)}, lamN ${infoSum.lamN.toExponential(2)}, tau2Y ${infoSum.tau2.toExponential(2)}; claim-free share ${infoSum.zbar.toFixed(4)}`);
  console.log(`mean credibility (exposure-weighted over folds): totals ${(zsum.tot / zsum.wt).toFixed(3)}, frequency ${(zsum.F / zsum.wt).toFixed(3)}, severity ${(zsum.Y / zsum.wt).toFixed(3)}`);
  coefs.forEach((c) => console.log(`fold h=${c.h}: blend2 a=${c.c1[0].toFixed(3)}; span a=${c.c2[0].toFixed(3)}, b=${c.c2[1].toFixed(3)}; oracle blend2 a=${c.oracle[0][0].toFixed(3)}, span a=${c.oracle[1][0].toFixed(3)}, b=${c.oracle[1][1].toFixed(3)}`));
  for (const k of keys) {
    const base = acc[k + 'totals'], mse0 = sum(base) / Wall;
    console.log(`-- ${k === 'raw' ? 'raw (no level adjustment)' : 'level-matched (relativities)'}: MSE of the pure premium (per exposure unit^2) and ratio to totals; paired difference ± cohort-clustered SE`);
    for (const n of names) { const v = acc[k + n], mse = sum(v) / Wall, d = v.map((x, j) => x - base[j]), dm = sum(d) / J;
      const se = Math.sqrt(sum(d.map((x) => (x - dm) ** 2)) * J / (J - 1)) / Wall;
      console.log(`   ${n.padEnd(8)} MSE ${mse.toExponential(4)}  ratio ${(mse / mse0).toFixed(4)}  Δ vs totals ${(((mse - mse0) / mse0) * 100).toFixed(2)}% ± ${((se / mse0) * 100).toFixed(2)}%`); }
    if (process.argv[2]) { // S125: what Z adds on top of the α-blend, paired and clustered (stacked, and the in-sample ceilings)
      for (const [a, b] of [['span', 'blend2'], ['span*', 'blend2*']]) { const d = acc[k + a].map((x, j) => x - acc[k + b][j]), dm = sum(d) / J;
        const se = Math.sqrt(sum(d.map((x) => (x - dm) ** 2)) * J / (J - 1)) / Wall;
        console.log(`   ${a} minus ${b}: ${((sum(d) / Wall / mse0) * 100).toFixed(2)}% ± ${((se / mse0) * 100).toFixed(2)}% of the totals' MSE`); } }
  }
}
const combos = process.argv[3] ? process.argv[3].split(',').map((t) => t.split(':')) : [['province', 'all'], ['province', 'cd'], ['prov_gender_fuel', 'all'], ['prov_gender_fuel', 'cd']];
for (const [def, type] of combos) {
  run(def, type);
  const ys = [...new Set(rows.filter((r) => r.def === def && r.type === type).map((r) => r.year))].sort();
  if (process.argv[2] && ys.length === 2) { run(def, type, [ys[0]]); run(def, type, [ys[1]]); } // S125: each direction alone
}
