// S123 (exploration; owner asked 2026-12-06): Finding 72's split frequency × severity pricer and S119's span idea
// on real data, LGPIF (the data and moments of S93, lgpif-layers.js). Candidates, all fitted from the training
// years alone: unsplit (BS on the totals), layer split, product (BS frequency × BS mean severity; 'fs' raw,
// 'fs+bal' rescaled to the training losses), and two stacked blends of them: blend2 = best sum-to-one blend of
// unsplit and fs+bal (S119's α-blend), blend3 = the same with the layer split added. Stack weights come from
// an inner leave-one-year-out within the training years (weighted least squares, coverage weights). The span
// of S119 has regressors (T, ψ̂, Nψ̂, Zψ̂) from the frequency side; with one policy per entity-year and no Z
// (claim-free policies) the entity-level analogue is the blend of the candidates above.
// Also: the zero/dispersion profile of the counts (PLAN.md:400 asks whether real data carry excess zeros).
// Held out: leave one year out, coverage-weighted; paired differences clustered by entity. Run: node studies/runs/lgpif-freqsev.js
'use strict';
const D = require('./lgpif-layers.js');
const { ids, J, w, loss, cnt, YEARS, T, sum, fits, Sclaims } = D;
const tot = (v) => sum(v);
const ALL = [0, 1, 2, 3, 4];

// ---- zero / dispersion profile of the claim counts
{
  let ey = 0, z0 = 0, zP = 0, nEy = 0, f = 0, W = 0;
  ids.forEach((_, j) => ALL.forEach((t) => { if (w[j][t] > 0) { f += cnt[j][t]; W += w[j][t]; } }));
  const fbar = f / W;
  ids.forEach((_, j) => ALL.forEach((t) => { if (!(w[j][t] > 0)) return; nEy++; ey += cnt[j][t]; if (cnt[j][t] === 0) z0++; zP += Math.exp(-fbar * w[j][t]); }));
  // entity-level rates: Poisson zero share with each entity's own all-years rate (a lower bound on excess zeros)
  let zE = 0;
  ids.forEach((_, j) => { const wt = sum(w[j]), n = sum(cnt[j]); if (!(wt > 0)) return; ALL.forEach((t) => { if (w[j][t] > 0) zE += Math.exp(-(n / wt) * w[j][t]); }); });
  const entZero = ids.filter((_, j) => sum(cnt[j]) === 0).length;
  console.log(`counts: ${nEy} entity-years, mean count ${(ey / nEy).toFixed(3)}, zero share ${(z0 / nEy * 100).toFixed(1)}%;`
    + ` Poisson zero share at the pooled rate ${(zP / nEy * 100).toFixed(1)}%, at each entity's own rate ${(zE / nEy * 100).toFixed(1)}%;`
    + ` entities with no claim in 5 years ${entZero} of ${J} (${(entZero / J * 100).toFixed(1)}%)`);
}

// ---- stacking: weights c (sum to one) for candidates P[m][j] against y, volume v
function stack(rows, ms) { // rows: [{v, y, p: {name: value}}]; minimize Σ v (y − Σ c_m p_m)², Σ c = 1
  const k = ms.length, d = k - 1; // eliminate the last weight: y − p_k = Σ_{m<k} c_m (p_m − p_k)
  const G = Array.from({ length: d }, () => Array(d).fill(0)), h = Array(d).fill(0);
  for (const r of rows) { const u = ms.slice(0, d).map((m) => r.p[m] - r.p[ms[d]]), e = r.y - r.p[ms[d]];
    for (let a = 0; a < d; a++) { h[a] += r.v * u[a] * e; for (let b = 0; b < d; b++) G[a][b] += r.v * u[a] * u[b]; } }
  const tr = sum(G.map((r, i) => r[i])) / d; for (let a = 0; a < d; a++) G[a][a] += 1e-9 * tr; // ridge for stability
  const c = solve(G, h); return [...c, 1 - sum(c)];
}
function solve(A, b) { const n = b.length, M = A.map((r, i) => [...r, b[i]]);
  for (let c = 0; c < n; c++) { let p = c; for (let r = c + 1; r < n; r++) if (Math.abs(M[r][c]) > Math.abs(M[p][c])) p = r;
    [M[c], M[p]] = [M[p], M[c]]; for (let r = 0; r < n; r++) if (r !== c) { const f = M[r][c] / M[c][c]; for (let k = c; k <= n; k++) M[r][k] -= f * M[c][k]; } }
  return M.map((r, i) => r[n] / r[i]); }

const base = ['unsplit/years', 'fs+bal', 'split/years'];
const names = ['pool', 'unsplit/years', 'split/years', 'freq×sev', 'fs+bal', 'blend2', 'blend3'];
const acc = Object.fromEntries(names.map((n) => [n, { se: 0, ae: 0, pred: 0 }]));
const perEnt = ids.map(() => Object.fromEntries(names.map((n) => [n, { se: 0, ae: 0 }])));
const wts = [];
let actual = 0;
for (let h = 0; h < T; h++) {
  const train = ALL.filter((t) => t !== h), f = fits(train, Sclaims);
  // inner stack from the training years only
  const rows = [];
  for (const hi of train) {
    const tr2 = train.filter((t) => t !== hi), fi = fits(tr2, Sclaims);
    ids.forEach((_, j) => { const v = w[j][hi]; if (!(v > 0) || !(sum(tr2.map((t) => w[j][t])) > 0)) return;
      rows.push({ v, y: tot(loss[j][hi]) / v, p: Object.fromEntries(base.map((m) => [m, fi[m][j]])) }); });
  }
  const c2 = stack(rows, base.slice(0, 2)), c3 = stack(rows, base);
  wts.push([YEARS[h], c2, c3]);
  f.blend2 = ids.map((_, j) => c2[0] * f[base[0]][j] + c2[1] * f[base[1]][j]);
  f.blend3 = ids.map((_, j) => c3[0] * f[base[0]][j] + c3[1] * f[base[1]][j] + c3[2] * f[base[2]][j]);
  ids.forEach((_, j) => { const v = w[j][h]; if (!(v > 0) || !(sum(train.map((t) => w[j][t])) > 0)) return;
    const y = tot(loss[j][h]) / v; actual += v * y;
    for (const n of names) { const e = f[n][j] - y; acc[n].se += v * e * e; acc[n].ae += v * Math.abs(e); acc[n].pred += v * f[n][j];
      perEnt[j][n].se += v * e * e; perEnt[j][n].ae += v * Math.abs(e); } });
}
console.log('\nstack weights per held-out year (unsplit, fs+bal [, split]): blend2 | blend3');
for (const [y, c2, c3] of wts) console.log(`  ${y}: ${c2.map((x) => x.toFixed(2)).join(' ')} | ${c3.map((x) => x.toFixed(2)).join(' ')}`);
console.log('\nheld out (leave one year out), coverage-weighted, pool = 100:');
console.log('        ' + names.map((n) => n.padStart(14)).join(''));
console.log('MSE     ' + names.map((n) => (acc[n].se / acc.pool.se * 100).toFixed(1).padStart(14)).join(''));
console.log('MAE     ' + names.map((n) => (acc[n].ae / acc.pool.ae * 100).toFixed(1).padStart(14)).join(''));
console.log('pred/act' + names.map((n) => (acc[n].pred / actual).toFixed(3).padStart(14)).join(''));
const se1 = (n, b, key) => { const d = perEnt.map((r) => r[n][key] - r[b][key]), m = sum(d) / J;
  const sd = Math.sqrt(sum(d.map((x) => (x - m) * (x - m))) / (J - 1)); return [sum(d) / acc.pool[key] * 100, Math.sqrt(J) * sd / acc.pool[key] * 100]; };
for (const key of ['se', 'ae']) {
  console.log(`\n${key === 'se' ? 'MSE' : 'MAE'} difference, % of pool, ± entity-clustered SE:`);
  for (const [n, b] of [['split/years', 'unsplit/years'], ['freq×sev', 'unsplit/years'], ['fs+bal', 'unsplit/years'], ['blend2', 'unsplit/years'], ['blend3', 'unsplit/years'],
    ['blend2', 'fs+bal'], ['blend3', 'split/years']]) { const [d, e] = se1(n, b, key); console.log(`  ${n.padEnd(14)} vs ${b.padEnd(14)} ${d.toFixed(2).padStart(7)} ± ${e.toFixed(2)}`); }
}
