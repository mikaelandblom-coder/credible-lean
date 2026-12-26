// S248. Should the app's jackknife be extended to the stated errors that have none? (studies/PLAN.md, Finding 144; package.)
//
// PROTOCOL (committed before any run that shows a score; only `--check`, which prints no score, was run before).
//
// Question. For each stated error below: is the plug-in figure far from the true error, and does the jackknife over years
// (the rule already in E.jackknifeMSEP: msep = max(g − c Σₜ(g₋ₜ − g) + c Σₜ(r₋ₜ − r)², 0), c = (T−1)/T, means and design
// kept, parameters re-estimated without year t) bring it closer?
//
// Errors (each as a squared error; "true" = the squared distance from the simulated truth in that data set):
//   bs        BS/1 rate level error (premium() on BS; the page's default fit)
//   bal-exp   BLUP rates balanced on exposures (balanceFit, plug-in levelMSE on the shifted weights)
//   bal-auto  BLUP rates balanced by rule (balanceAuto, the page's default switch); the on/off decision and the
//             cross-fitted level are those of the full data in every refit
//   port-fit  balanceAuto's errFit² (the portfolio level of the fit's own rates)
//   port-tgt  balanceAuto's errTarget² (the cross-fitted level; its level is held fixed, so only the bias correction acts)
//   grp       fitGroupLevels rate level error (group levels taken as given; the groups-or-none choice is not redone)
//   gfx       group effect error (fitGroupLevels().groupEffects[g].mse)
// Not studied: BLUP taper and leave-one-year-out blends (no one-line parameter transfer; ordered regions only), corrBS and
// BLUP unbalanced (they have the jackknife: S19), corrBS balanced (same rule as the BLUP's, not run), the modules
// ultimates.js, lines.js, monthly*.js (their errors were not listed).
//
// Worlds ("typical": unequal volumes spread 1, volumes of different shapes volNoise 0.2 and volTrend 0.05 as on the page,
// short histories, skewed claims). Seed 248000 + world index.
//   main (bs, bal-*, port-*): J 8, 20 × T 3, 5, 8 × volume 500, 4400 × noiseShape 2, 0.25 (skewness 1.4, 4) × rho 0, 0.3
//                             × noiseSpread 0, 1 (equal σⱼ, ×0.5–2) = 96 worlds
//   groups (grp, gfx):        J 8 (2 groups), 20 (4 groups) × T 3, 5, 8 × noiseShape 2, 0.25 × phi 0.2, 0.5 (volume 500,
//                             rho 0, noiseSpread 0) = 24 worlds
// Draws: 2000 per world (argument). Common draws for both figures.
//
// Scores per world and error, over cohorts j (groups for gfx; one "cohort" for port-*), s = stated, e² = true:
//   R   = mean Σⱼ uⱼsⱼ / mean Σⱼ uⱼeⱼ² (uⱼ volume shares; equal for gfx). Distance from the truth: |R − 1|.
//   D   = mean over draws of the average over j of ((sⱼ − eⱼ²)/Mⱼ)², Mⱼ = mean eⱼ² in that world: how far the figure is
//         from the error of the data set in hand (a proper score for E[eⱼ² | data], so less is better).
// Comparisons: jackknife against plug-in, paired over draws; |R − 1| by the delta method, D directly. "Beyond 2 SE" counts.
//
// Decision, per error, fixed now. Extend (under a new name, no default changed) only if all hold:
//   1. it is needed: the median over worlds of the plug-in's |R − 1| is above 0.10 (S19: the jackknife itself is about ±15 %);
//   2. R: the jackknife is closer beyond 2 SE in more than half of the worlds and farther beyond 2 SE in at most 1 in 5;
//   3. D: it is worse beyond 2 SE in at most 1 in 5 worlds, and the mean over worlds of D_jack/D_plug − 1 is at most +0.10;
//   4. no new extreme: its largest |R − 1| over worlds is not above the plug-in's largest.
// The rule is applied to all T and, separately, to T ≥ 5. Passing only on T ≥ 5: it may be added for five years or more,
// and says so. Anything else counts against extending that error. No other variant of the jackknife is tried.
// Also printed, not part of the rule: R by T, by skewness and by J; the share of cohort figures cut at 0.
//
// Already seen: S18, S19, S22 and studies/runs/msep.out.txt (corrBS, complete data: plug-in 0.50–0.87 of the true error,
// jackknife about ±15 %; its g₃ too large at T = 5). Nothing on the errors above.
//
// Run: node studies/runs/jackknife-errors.js [draws] [--jobs=k]     check: node studies/runs/jackknife-errors.js --check
'use strict';
const L = require('./lib.js'), { E } = L;

const sum = L.sum;
const dropYear = (d, t) => Object.assign({ X: d.X.map((r) => r.filter((_, u) => u !== t)), w: d.w.map((r) => r.filter((_, u) => u !== t)) }, d.grp ? { grp: d.grp } : {});

// ---- each fit on the FULL design and means, with the parameters of `d` (= data, or data without one year)
function bsOn(data, d) {
  const { wt, m } = E.cohortMeans(data), p = E.fitBS(d), tau2 = p.tau2;
  const K = wt.map((x, i) => wt.map((_, k) => (i === k ? p.sigma2 / x + tau2 : 0)));
  const { b, z: z0, s2 } = E.bestBlendWeights(K, tau2), z = tau2 > 0 ? z0 : z0.map(() => 0);
  return { rates: E.blend(m, z, b).rates, levelMSE: z.map((zj, j) => E.blendMSE(K, tau2, b, s2, j, zj)), z, b, K, tau2 };
}
function noiseTable(data, p) {
  const { wt } = E.cohortMeans(data), sd = p.s2.map(Math.sqrt);
  const S = data.w.map((ri) => data.w.map((rj) => sum(ri.map((x, t) => Math.sqrt(x * rj[t])))));
  return S.map((row, i) => row.map((x, k) => (i === k ? (p.s2d || p.s2)[i] / wt[i] : p.rho * sd[i] * sd[k] * x / (wt[i] * wt[k]))));
}
function blupOn(data, d) {
  const { m } = E.cohortMeans(data), p = E.vcEstimate(d), tau2 = p.t2;
  const K = noiseTable(data, p).map((row, i) => row.map((x, k) => x + (i === k ? tau2 : 0)));
  const D = E.blupRows(K, tau2), rates = D.map((r) => sum(r.map((x, i) => x * m[i])));
  return { rates, weights: D, c: D.map((r, j) => r[j]), K, tau2, levelMSE: D.map((r, j) => E.linMse(K, tau2, j, r)), flags: {}, warnings: [], notes: [], steps: [] };
}
function grpOn(data, d) {
  const { m } = E.cohortMeans(data), f = E.fitGroupLevels(d), p = E.vcEstimate(d), J = m.length, grp = data.grp;
  const Lm = grp.map((g, i) => grp.map((h, k) => (i === k ? f.lam + f.phiTau : g === h ? f.phiTau : 0)));
  const K = noiseTable(data, p).map((row, i) => row.map((x, k) => x + Lm[i][k]));
  const D = Array.from({ length: J }, (_, j) => E.blupWeightL(K, Lm, j));
  return { rates: D.map((r) => sum(r.map((x, i) => x * m[i]))), levelMSE: D.map((r, j) => E.linMseL(K, Lm, j, r)), gfx: E.groupEffects(K, grp, f.phiTau, m), K, L: Lm };
}

/** Plug-in figure `g` and estimate `r` (arrays) of `on(d)`, on all years and without each year in turn → jackknife. */
function jackknife(data, on) {
  const T = data.X[0].length, full = on(data), n = full.g.length, gD = Array(n).fill(0), rD = Array(n).fill(0);
  for (let t = 0; t < T; t++) {
    const o = on(dropYear(data, t));
    for (let j = 0; j < n; j++) { gD[j] += o.g[j] - full.g[j]; rD[j] += (o.r[j] - full.r[j]) ** 2; }
  }
  const c = (T - 1) / T;
  return { plug: full.g, jack: full.g.map((g, j) => Math.max(g - c * gD[j] + c * rD[j], 0)), r: full.r };
}

/** Every figure of one data set of the main worlds: { name: { plug, jack, e2, u } }. */
function mainFigures(data, levels) {
  const wt = data.w.map(sum), u = wt.map((x) => x / sum(wt)), port = sum(u.map((x, j) => x * levels[j]));
  const out = {}, sq = (r) => r.map((x, j) => (x - levels[j]) ** 2);
  const add = (name, k, uu, e2) => { out[name] = { plug: k.plug, jack: k.jack, e2: e2 || sq(k.r), u: uu || u }; };
  add('bs', jackknife(data, (d) => { const f = bsOn(data, d); return { g: f.levelMSE, r: f.rates }; }));
  add('bal-exp', jackknife(data, (d) => { const f = E.balanceFit(blupOn(data, d), data); return { g: f.levelMSE, r: f.rates }; }));
  const full = E.balanceAuto(blupOn(data, data), data), info = full.balanceAuto;
  const opts = { target: info.target === 'crossFit' ? 'crossFit' : 'exposure' };
  add('bal-auto', jackknife(data, (d) => { const b = blupOn(data, d), f = info.on ? E.balanceFit(b, data, opts) : b; return { g: f.levelMSE, r: f.rates }; }));
  const cf = E.crossFitLevel(data), tgt = cf ? cf.level : sum(u.map((x, j) => x * E.cohortMeans(data).m[j]));
  const fit = jackknife(data, (d) => { const f = blupOn(data, d), a = E.balanceAuto(f, data).balanceAuto; return { g: [a.errFit ** 2], r: [sum(u.map((x, j) => x * f.rates[j]))] }; });
  add('port-fit', fit, [1], [(fit.r[0] - port) ** 2]);
  add('port-tgt', jackknife(data, (d) => ({ g: [E.balanceAuto(blupOn(data, d), data).balanceAuto.errTarget ** 2], r: [tgt] })), [1], [(tgt - port) ** 2]);
  return out;
}
function groupFigures(data, levels, groupEffects) {
  const wt = data.w.map(sum), u = wt.map((x) => x / sum(wt));
  const a = jackknife(data, (d) => { const f = grpOn(data, d); return { g: f.levelMSE, r: f.rates }; });
  const b = jackknife(data, (d) => { const f = grpOn(data, d); return { g: f.gfx.map((x) => x.mse), r: f.gfx.map((x) => x.est) }; });
  return {
    grp: { plug: a.plug, jack: a.jack, e2: a.r.map((x, j) => (x - levels[j]) ** 2), u },
    gfx: { plug: b.plug, jack: b.jack, e2: b.r.map((x, g) => (x - groupEffects[g]) ** 2), u: groupEffects.map(() => 1 / groupEffects.length) },
  };
}

const PAGE = { spread: 1, volNoise: 0.2, volTrend: 0.05 };
const WORLDS = [
  ...L.grid({ J: [8, 20], T: [3, 5, 8], volume: [500, 4400], noiseShape: [2, 0.25], rho: [0, 0.3], noiseSpread: [0, 1] }).map((p) => ({ set: 'main', p: { ...PAGE, ...p } })),
  ...L.grid({ J: [8, 20], T: [3, 5, 8], noiseShape: [2, 0.25], phi: [0.2, 0.5] }).map((p) => ({ set: 'groups', p: { ...PAGE, ...p, groups: p.J === 8 ? 2 : 4 } })),
].map((w, i) => ({ ...w, seed: 248000 + i }));
const NAMES = { main: ['bs', 'bal-exp', 'bal-auto', 'port-fit', 'port-tgt'], groups: ['grp', 'gfx'] };

function figures(world, r) {
  const d = E.draw(world.w, r);
  return world.set === 'main' ? mainFigures(d.data, d.levels) : groupFigures(d.data, d.levels, d.groupEffects);
}

/** The scores of one world: per error { Rp, Rj, gap: |Rj−1|−|Rp−1| with se, Dp, Dj, dD with se, cut }. */
function runWorld(spec, N) {
  const world = { ...spec, w: E.makeWorld(spec.p) }, r = E.rng(spec.seed), all = {};
  for (let n = 0; n < N; n++) {
    const f = figures(world, r);
    for (const k of NAMES[spec.set]) (all[k] = all[k] || []).push(f[k]);
  }
  const out = {};
  for (const k of NAMES[spec.set]) {
    const xs = all[k], n = xs[0].e2.length, M = Array.from({ length: n }, (_, j) => L.meanSE(xs.map((x) => x.e2[j])).m);
    const tot = (key) => xs.map((x) => L.dot(x.u, x[key]));
    const a = tot('e2'), A = L.meanSE(a).m, arm = (key) => {
      const s = tot(key), R = L.meanSE(s).m / A, sgn = R >= 1 ? 1 : -1;
      return { R, psi: s.map((x, i) => sgn * (x - R * a[i]) / A), D: xs.map((x) => sum(x[key].map((v, j) => ((v - x.e2[j]) / M[j]) ** 2)) / n) };
    };
    const p = arm('plug'), j = arm('jack'), gap = L.meanSE(j.psi.map((x, i) => x - p.psi[i])), dD = L.paired(j.D, p.D);
    out[k] = {
      Rp: p.R, Rj: j.R, gap: { m: Math.abs(j.R - 1) - Math.abs(p.R - 1), se: gap.se },
      Dp: L.meanSE(p.D).m, Dj: L.meanSE(j.D).m, dD: { m: dD.m, se: dD.se },
      cut: sum(xs.map((x) => x.jack.filter((v) => v === 0).length)) / (xs.length * n),
    };
  }
  return out;
}

/** --check: the refit code reproduces the engine's own rates and plug-in figures on all years, and matches the engine's jackknife where there is one. */
function check() {
  let worst = 0;
  const same = (a, b, what) => a.forEach((x, i) => {
    const d = Math.abs(x - b[i]) / Math.max(Math.abs(b[i]), 1e-12);
    worst = Math.max(worst, d);
    if (!(d < 1e-8)) throw new Error(`${what}: ${x} against ${b[i]}`);
  });
  for (const spec of WORLDS) {
    const w = E.makeWorld(spec.p), { data } = E.draw(w, E.rng(1));
    if (spec.set === 'main') {
      const bs = E.fitBS(data), o = bsOn(data, data);
      same(o.rates, bs.rates, 'BS rates');
      same(o.levelMSE, E.premium(bs, data, data.w.map(() => 1)).level, 'BS level error');
      const b = E.fitBLUP(data), q = blupOn(data, data);
      same(q.rates, b.rates, 'BLUP rates'); same(q.levelMSE, b.levelMSE, 'BLUP level error');
      same(E.balanceAuto(q, data).levelMSE, E.balanceAuto(b, data).levelMSE, 'balanced level error');
      same(jackknife(data, (d) => { const f = blupOn(data, d); return { g: f.levelMSE, r: f.rates }; }).jack, E.jackknifeMSEPBlup(data).msep, 'BLUP jackknife');
    } else {
      const g = E.fitGroupLevels(data), o = grpOn(data, data);
      same(o.rates, g.rates, 'group rates'); same(o.levelMSE, g.levelMSE, 'group level error');
      same(o.gfx.map((x) => x.mse), g.groupEffects.map((x) => x.mse), 'group effect error');
    }
    figures({ ...spec, w }, E.rng(2));
  }
  console.log(`check passed on ${WORLDS.length} worlds (largest relative difference ${worst.toExponential(1)})`);
}

function report(rows, N) {
  const f = (x) => x.toFixed(2), med = (a) => L.quantile(a, 0.5), mean = (a) => sum(a) / a.length;
  console.log(`S248. Plug-in figure against its jackknife, ${N} draws per world. R = mean stated / mean true squared error; D = score of the figure against the data set's own error (less is better).`);
  console.log('\nWorlds. R plug → jack, change of |R−1| ± 2 SE, D jack/plug − 1, share cut at 0');
  rows.forEach(({ spec, r }) => {
    const p = spec.p, head = `${spec.set} J=${p.J} T=${p.T} ` + (spec.set === 'main' ? `vol=${p.volume} shape=${p.noiseShape} rho=${p.rho} spr=${p.noiseSpread}` : `shape=${p.noiseShape} phi=${p.phi}`);
    console.log(head);
    for (const k of NAMES[spec.set]) {
      const x = r[k];
      console.log(`  ${k.padEnd(9)} ${f(x.Rp)} → ${f(x.Rj)}   gap ${f(x.gap.m)} ± ${f(2 * x.gap.se)}   D ${f(x.Dj / x.Dp - 1)} (± ${f(2 * x.dD.se / x.Dp)})   cut ${f(x.cut)}`);
    }
  });
  console.log('\nThe rule (protocol). need: median plug |R−1| > 0.10 | closer / farther in R (of n) | D worse (of n), mean D ratio − 1 | worst |R−1| plug, jack | verdict');
  for (const k of [...NAMES.main, ...NAMES.groups]) {
    for (const [label, keep] of [['all T', () => true], ['T ≥ 5', (p) => p.T >= 5]]) {
      const x = rows.filter((q) => q.r[k] && keep(q.spec.p)).map((q) => q.r[k]), n = x.length;
      const need = med(x.map((q) => Math.abs(q.Rp - 1)));
      const closer = x.filter((q) => L.sig(q.gap) < 0).length, farther = x.filter((q) => L.sig(q.gap) > 0).length;
      const dWorse = x.filter((q) => L.sig(q.dD) > 0).length, dBetter = x.filter((q) => L.sig(q.dD) < 0).length, dMean = mean(x.map((q) => q.Dj / q.Dp - 1));
      const wp = Math.max(...x.map((q) => Math.abs(q.Rp - 1))), wj = Math.max(...x.map((q) => Math.abs(q.Rj - 1)));
      const pass = [need > 0.10, closer > n / 2 && farther <= n / 5, dWorse <= n / 5 && dMean <= 0.10, wj <= wp];
      console.log(`${k.padEnd(9)} ${label.padEnd(6)} need ${f(need)} | ${closer} / ${farther} of ${n} | D worse ${dWorse}, better ${dBetter}, mean ${f(dMean)} | ${f(wp)}, ${f(wj)} | ${pass.every(Boolean) ? 'PASS' : `fails ${pass.map((ok, i) => (ok ? null : i + 1)).filter(Boolean).join(', ')}`}`);
    }
  }
  console.log('\nMedian R over worlds, plug → jack');
  for (const k of [...NAMES.main, ...NAMES.groups]) {
    const of = rows.filter((q) => q.r[k]);
    const by = (key, v) => { const x = of.filter((q) => q.spec.p[key] === v).map((q) => q.r[k]); return `${key}=${v}: ${f(med(x.map((q) => q.Rp)))} → ${f(med(x.map((q) => q.Rj)))}`; };
    console.log(`${k.padEnd(9)} ${[['T', 3], ['T', 5], ['T', 8], ['noiseShape', 2], ['noiseShape', 0.25], ['J', 8], ['J', 20]].map(([a, b]) => by(a, b)).join(' | ')}`);
  }
}

if (process.argv.includes('--check')) { if (L.isMainThread) check(); }
else {
  const { N, jobs } = L.args({ N: 2000 });
  L.study({ S: 'S248', seed: 248000 }, async () => {
    const rows = await L.mapWorlds(__filename, WORLDS, (spec) => runWorld(spec, N), jobs, (s) => s.p.J * s.p.J * s.p.T);
    report(rows.map((r, i) => ({ spec: WORLDS[i], r })), N);
  });
}
