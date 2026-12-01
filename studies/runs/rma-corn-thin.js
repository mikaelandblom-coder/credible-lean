// S108 (exploration): S107's held-out frame on thin data, where Finding 65 says a noise correlation could pay.
// Counties: positive corn liability in every year 2001–2024, down to $1000 (RMA_MIN = 0.001 $M; S106/S107 kept
// the 977 with ≥ $1M every year). "small" = the counties S107 dropped (< $1M in some year), "large" = the rest.
// Per state (cohorts = all its counties, states with ≥ MINJ), fit on the WIN years before each held-out year
// (WIN = 0: leave one year out), predict each county's loss cost; liability-weighted squared error and Poisson
// deviance, pool = 100, by group (small / large / all), paired SE against BS with years as replicates.
// Fits from studies/runs/rma-corn-dist.js: pool, BS, corrBS with ρ = 0, RMA's circle rule, dist (the blend on the
// distance-structured K̂). 'rel' rescales each fit's rates to the held-out year's state total (over all counties).
// First, Finding 65's gate per state and window, on dist's K̂ as if it were true: the level share
//   share = M/(M + N), M the BLUP's liability-weighted level MSE, N a year's noise (σ̃ⱼ²/wⱼ per year);
//   bound = (M_ign − M)/(M_ign + N), the most any model of the noise correlation can gain held out over BS with
//   the true variances ("ignore", which drops the correlation; CrossFit.heldOut_gain_div_le).
// Computed with one inverse of K̂ (blupWeight = τ²K⁻¹eⱼ + (1 − τ²1ᵀK⁻¹eⱼ)·b, b = K⁻¹1/1ᵀK⁻¹1).
// Run: node studies/runs/rma-corn-thin.js [WIN=5] [MINJ=30]
'use strict';
process.env.RMA_MIN = process.env.RMA_MIN || '0.001';
const E = require('../../app/engine.js');
const D = require('./rma-corn.js');
const F = require('./rma-corn-dist.js');
const sum = (a) => a.reduce((s, x) => s + x, 0);
const WIN = +(process.argv[2] ?? 5), MINJ = +(process.argv[3] || 30), T = D.T, C = D.C;
const small = C.map((c) => c.w.some((x) => x < 1));

function inverse(A) {   // Gauss–Jordan, A symmetric positive definite
  const n = A.length, M = A.map((r, i) => [...r, ...r.map((_, k) => (i === k ? 1 : 0))]);
  for (let i = 0; i < n; i++) {
    let p = i; for (let r = i + 1; r < n; r++) if (Math.abs(M[r][i]) > Math.abs(M[p][i])) p = r;
    [M[i], M[p]] = [M[p], M[i]];
    const d = M[i][i]; for (let k = 0; k < 2 * n; k++) M[i][k] /= d;
    for (let r = 0; r < n; r++) if (r !== i && M[r][i] !== 0) { const f = M[r][i]; for (let k = 0; k < 2 * n; k++) M[r][k] -= f * M[i][k]; }
  }
  return M.map((r) => r.slice(n));
}
// Level MSE of every county's BLUP for covariance Kw (weights) evaluated under the true K (both with L = τ²I).
function blupMSE(K, Kw, t2) {
  const J = K.length, Ki = inverse(Kw), u = Ki.map((r) => sum(r)), tu = sum(u), b = u.map((x) => x / tu);
  return K.map((_, j) => {
    const l = Ki.map((r) => t2 * r[j]), s = sum(l), d = l.map((x, i) => x + (1 - s) * b[i]);
    const Kd = K.map((r) => sum(r.map((x, i) => x * d[i])));
    return sum(d.map((x, i) => x * Kd[i])) - 2 * t2 * d[j] + t2;
  });
}
function gate(df, js, n) {   // per group: share and bound, liability-weighted over the group's counties
  const Kd = df.K.map((r, i) => r.map((x, k) => (i === k ? x : 0)));
  const best = blupMSE(df.K, df.K, df.t2), ign = blupMSE(df.K, Kd, df.t2);
  const noise = df.sigma2.map((s, j) => s / (df.wt[j] / n));
  const out = {};
  for (const [gname, sel] of [['small', (j) => small[js[j]]], ['large', (j) => !small[js[j]]], ['all', () => true]]) {
    const ix = js.map((_, j) => j).filter(sel); if (!ix.length) continue;
    const ag = (a) => sum(ix.map((j) => df.wt[j] * a[j])) / sum(ix.map((j) => df.wt[j]));
    const M = ag(best), Mi = ag(ign), N = ag(noise);
    out[gname] = { share: M / (M + N), bound: (Mi - M) / (Mi + N) };
  }
  return out;
}

const names = ['pool', 'BS', 'cBS r=0', 'RMA', 'dist'];
const LOSS = { se: (p, y) => (p - y) ** 2, pd: (p, y) => 2 * ((y > 0 ? y * Math.log(y / Math.max(p, 1e-9)) : 0) - (y - p)) };
const big = D.states.map((s, i) => ({ s, js: D.sid.map((x, j) => (x === i ? j : -1)).filter((j) => j >= 0) })).filter((g) => g.js.length >= MINJ);
for (const g of big) g.dist = g.js.map((i) => g.js.map((k) => D.km(C[i], C[k])));
console.log(WIN ? `fit window: the ${WIN} years before each held-out year (held out ${D.Y0 + WIN}–${D.Y0 + T - 1})` : 'leave one year out (fit on the other 23)');
console.log(`${C.length} counties with corn liability ≥ $${process.env.RMA_MIN}M every year; ${small.filter(Boolean).length} small (< $1M in some year)`);
console.log(`states with ≥ ${MINJ} counties (small/all): ${big.map((g) => `${g.s} ${g.js.filter((j) => small[j]).length}/${g.js.length}`).join(', ')}`);
const lw = (sel) => sum(C.filter((_, j) => sel(j)).map((c) => sum(c.w)));
console.log(`liability share of the small counties in these states: ${(100 * lw((j) => small[j] && big.some((g) => g.s === C[j].st)) / lw((j) => big.some((g) => g.s === C[j].st))).toFixed(1)}%`);

const GROUPS = ['small', 'large', 'all'], KEYS = ['raw abs', 'raw rel', 'adj abs', 'adj rel'];
const mk = () => Object.fromEntries(['se', 'pd'].map((L) => [L, names.map(() => Array(T).fill(0))]));
const acc = {}, accGated = {}, gates = {};
for (const gr of GROUPS) for (const key of KEYS) { acc[`${gr} ${key}`] = mk(); accGated[`${gr} ${key}`] = mk(); }
for (let h = WIN; h < T; h++) {
  const keep = WIN ? [...Array(WIN).keys()].map((i) => h - WIN + i) : [...Array(T).keys()].filter((t) => t !== h);
  const Wall = C.map((c) => keep.map((t) => c.w[t]));
  const Xadj = F.adjustAll(keep), Xraw = C.map((c) => keep.map((t) => c.X[t]));
  for (const adj of [false, true]) {
    const Xall = adj ? Xadj : Xraw;
    for (const g of big) {
      const data = { X: g.js.map((j) => Xall[j]), w: g.js.map((j) => Wall[j]) };
      const y = g.js.map((j) => C[j].X[h]), w = g.js.map((j) => C[j].w[h]);
      const df = F.distFit(data, g.dist), gt = gate(df, g.js, keep.length);
      (gates[`${g.s} ${adj ? 'adj' : 'raw'}`] = gates[`${g.s} ${adj ? 'adj' : 'raw'}`] || []).push(gt);
      const R = [E.fitPool(data).rates, E.fitBS(data).rates, F.rhoZero(data), F.rmaRule(g.js, Xall, Wall), df.blend];
      for (const rel of [false, true]) {
        const key = `${adj ? 'adj' : 'raw'} ${rel ? 'rel' : 'abs'}`;
        R.forEach((r, i) => {
          const gsc = rel ? sum(w.map((x, j) => x * y[j])) / sum(w.map((x, j) => x * r[j])) : 1;
          for (const L of ['se', 'pd']) for (const gr of GROUPS) {
            const v = sum(r.map((x, j) => ((gr === 'all' || (gr === 'small') === small[g.js[j]]) ? w[j] * LOSS[L](gsc * x, y[j]) : 0)));
            acc[`${gr} ${key}`][L][i][h] += v;
            if (gt.all.share >= 0.1) accGated[`${gr} ${key}`][L][i][h] += v;
          }
        });
      }
    }
  }
}
const med = (a) => { const s = [...a].sort((x, y) => x - y); return s[s.length >> 1]; };
const pct = (x) => (100 * x).toFixed(1);
console.log('\nFinding 65\'s gate on dist\'s K̂ (median over windows): level share M/(M + N) and the bound on any held-out gain from the correlation, % of the held-out error');
console.log('  state  raw: share small/large, bound small/large | adj: share small/large, bound small/large');
for (const g of big) {
  const f = (k) => { const a = gates[`${g.s} ${k}`], q = (gr, f2) => (a[0][gr] ? pct(med(a.map((x) => x[gr][f2]))) : '–'); return `${q('small', 'share')}/${q('large', 'share')}  ${q('small', 'bound')}/${q('large', 'bound')}`; };
  console.log(`  ${g.s.padEnd(4)}  raw ${f('raw').padEnd(24)} | adj ${f('adj')}`);
}
const nGate = Object.values(gates).flat().length, nPass = Object.entries(gates).map(([k, a]) => [k, a.filter((x) => x.all.share >= 0.1).length]);
console.log(`state-windows with share (all counties) ≥ 10%: ${sum(nPass.map((x) => x[1]))} of ${nGate}: ${nPass.filter((x) => x[1]).map(([k, n]) => `${k} ${n}`).join(', ')}`);

const sd = (a) => { const m = sum(a) / a.length; return Math.sqrt(sum(a.map((x) => (x - m) ** 2)) / (a.length - 1)); };
const iBS = names.indexOf('BS');
function table(A, title) {
  for (const L of ['se', 'pd']) {
    console.log(`\n${title}: ${L === 'se' ? 'squared error' : 'Poisson deviance'}, liability-weighted, pool = 100 (± SE of the difference to BS, years as replicates)`);
    console.log('                     ' + names.map((n) => n.padStart(14)).join(''));
    for (const gr of GROUPS) for (const key of KEYS) {
      const a = A[`${gr} ${key}`][L], p = sum(a[0]); if (!p) continue;
      console.log(`  ${gr.padEnd(5)} ${key}    ` + names.map((n, i) => {
        const d = a[i].map((v, t) => v - a[iBS][t]).slice(WIN);
        return `${(100 * sum(a[i]) / p).toFixed(1)} ±${(100 * Math.sqrt(d.length) * sd(d) / p).toFixed(1)}`.padStart(14);
      }).join(''));
    }
  }
}
table(acc, 'all state-windows');
table(accGated, 'only state-windows passing the gate (share ≥ 10%)');
