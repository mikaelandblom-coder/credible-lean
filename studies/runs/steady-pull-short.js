// S270. Question: corrBS/4 (S268) has a steady weight on the own noise variances but failed on accuracy, mainly with 3 years, where it pools the variances when the volumes do not tell. Does the
// opposite rule there, calling the excess spread true, stay steady and not lose to the default corrBS/3? And does S268's post hoc "4 years or more is fine" hold on fresh draws?
//
// PROTOCOL (written 2026-12-29, committed and pushed before any run that shows a result).
//   WHY ANOTHER RULE. With 2 or 3 equal-volume years nothing in the second moments tells true spread (beta^2) from kurtosis: any split of the excess spread M fits as well. corrBS/4 calls it all kurtosis.
//     A wrong call of "true" is bounded: the weight is at most 1/(1 + A), 1/2 with 3 equal years and 1/3 with 2. A wrong call of "kurtosis" cost up to 117 points in S268.
//   CANDIDATES (app/engine.js, pullSteady; nothing hand-set). Both ARE corrBS/4 when a cohort has 4 observed years. With fewer: beta^2 = f x (the volumes' answer) + (1 - f) x top, f = top^2/(top^2 + V), V the variance of the volumes' answer.
//     n5   corrBS/5, the main candidate ('within-true'): top = M, the whole excess spread. Volumes that do not tell: f = 0, all of it true.
//     s5   second ('within-skew'): top = M less the kurtosis that the skewness implies, kappa4 >= kappa3^2/sigma^2 (Cauchy-Schwarz for compound Poisson claims: an ASSUMPTION on the claims), kappa3^2 from products of
//          the third moments of different cohorts. Needs 3 years; with 2 it is n5. Meant for skewed claims with equal true variances, where n5 should cost most.
//   FITS: mq corrBS/3; n5; s5; n4 corrBS/4; BS/1; pool/1 (volume average); floor: true parameters.
//   PART 1, steadiness: as S268, T = 2, 3, 5 (100 portfolios each of 100 cohorts, levels 10 + 0.4 chi^2, noise chi^2, volumes in the log-range 0, 1e-6, 0.02, 0.2, 1, 2.3).
//     (i) values times 3, volumes times 7, reverse order: largest change of a weight, and of a rate in sd of the means. (ii) same claims, two draws of the volumes: change of the mean weight, largest and how often above 0.1.
//   PART 2, accuracy; fresh draws (new seed, every world its own). S268's blocks and draws (800 at J = 8 and 10, 300 at J = 30, 100 at J = 100 in B, 200 / 100 in F). Two halves, judged separately:
//     SHORT, 2 and 3 years (the new rule):
//       E  equal (0) or nearly equal (0.05) volumes: J = 8, 30 x T 2, 3 x normal, gamma, Lomax(3) x sigma_j spread 0, 1, 2, rho 0; and J = 8, gamma, rho 0.5, spread 0, 2.
//       A  volumes that differ: J = 8, app / thesis, T 2, 3 x three noises x spread 0, 2 x rho 0, 0.3.    C  J = 30, app / thesis x spread 0, 1, 2 x rho 0, 0.5, T = 3, gamma.
//       D  thesisShape (variances 1/16 to 16), J = 8, rho 0, 0.3, 0.6, 0.9 x T 2, 3.
//       B  claims, one kind of cohort, so the variance per claim is the same for all: J = 10, 30, 100 x T 2, 3 x 1, 4, 12 claims a year x light / rare law x volumes that differ (S254's generator) or all equal.
//       F  small credibility factors (S267's world), T = 3: J = 100, 200, h = 1, 2, volumes equal or 1:10, normal or skewed, true variances equal or 0.5 / 1.5.
//     LONG, 4 years or more (corrBS/4 and /5 are the same there): S268's worlds of E, A, C, D, B, F with T >= 4, unchanged.
//   PRIMARY SCORE: volume-weighted squared error of the rates against the true levels. PRIMARY COMPARISON: n5 - mq, paired, in % of the floor's error ("points"), +- 2 SE. Worse / better = beyond 2 SE.
//   RULE (S268's criteria and limits), for SHORT and for LONG separately. corrBS/5 is put forward to the owner only if all hold in both halves. The default is not changed here whatever comes out.
//     (0) part 1: in (i) no weight changes by more than 1e-6 and no rate by more than 1e-6 sd. In (ii) the mean weight never changes by more than 0.1 at log-range 0.2 or less, and by at most 1e-3 at 1e-6.
//     (1) E: better than mq in more worlds than worse, and mean difference below 0.
//     (2) A, B, C, D together: mean difference at most +1 point.
//     (3) no world of A to E worse by more than 5 points even at the lower end of the 2 SE interval. F is left out, as in S268, and reported as price over gain.
//     (4) real data: no table with the whole interval above 0, and not worse (point estimate) in more tables than better.
//     (5) new, SHORT only: over the worlds with skewed claims and equal true variances (E with gamma or Lomax noise, spread 0; all of B) the mean difference is at most +1 point.
//     s5 is judged by the same rule, second: two candidates, no correction, so a narrow pass is weak. If both pass, n5 is the one put forward (simpler, no assumption on the claims).
//   DESCRIBED, no verdict: s5 - n5, n5 - n4, n5 - BS, mq - BS; F: price over gain = 1 + (loss(fit) - loss(average)) / (loss(average) - loss(floor)); below 1 the fit beats the average.
//   REAL DATA, held out, S254's tables, split so that each half has only fits of its own kind. SHORT (ten tables): each year from the third on predicted from the last 3 years before it (2 for the first).
//     LONG (the six tables with 5 years or more): each year from the fifth on predicted from all before it. (S268 mixed the two: its first held-out years had 2 or 3 years to fit on.)
//     Rates scaled to the held-out year's total, 95 % interval from 2000 resamples of units. All tables used before, so they can veto, not confirm.
//   EXPECTED. SHORT: n5 gains where the variances truly differ and costs a few points in B with the rare law, equal volumes and J = 100; s5 repairs part of that and loses some gain. (3) is the criterion most at risk.
//     LONG: criterion (3) failed in two of S268's worlds (thesisShape rho 0.9 T 5: +17.7 +- 7.0; B J = 100 T = 9, 1 claim, rare: +17.6 +- 9.1). If those were real, LONG fails again, and with it corrBS/5.
//   AGAINST the idea: SHORT (1), (2), (3) or (5) fails. If n5 fails only (5) or in B, "true" is too bold with claims; if it loses to mq in E as well, no steady rule of this kind is worth having.
//   ALREADY SEEN: all of S268 (its T = 3 worlds with other draws: n4, mq, BS), S267, S254. n5 and s5 have been run only in unit tests of steadiness, unbiasedness of the third moments and identity with corrBS/4
//     (app/engine-noise.test.js), and in `selftest`, which prints no error of any fit. No other candidate was tried and dropped.
//   NOT COVERED: portfolios where some cohorts have 4 years and others fewer. One cohort with 4 years switches the rule for all (as in corrBS/4), so the weight can jump there.
//   TESTED BEFORE THE COMMIT: `selftest`, and the report once with 3 draws a world, every digit and verdict word masked, the unmasked text never written to a file or read. The minus signs were NOT hidden, by mistake: seen were
//     the signs of some 3-draw means (n5 - mq: E negative in both halves, A to D positive in SHORT and negative in LONG; s5 - mq: negative in all of these) and, on the real tables, n5 - mq negative for euC-n and positive for euC-l.
//     Nothing in the design was changed after that.
//   FAILURES: a draw where any fit throws or gives a rate that is not finite is left out for all, and counted per fit.
//   Anything looked at after the run beyond this is post hoc and logged as such.
// Run: python3 scripts/studies.py save steady-pull-short.js   (node studies/runs/steady-pull-short.js [draws, default 800; the others in proportion] [--jobs=k]; `selftest`)
'use strict';
const L = require('./lib.js'), { E, sum, range } = L, { N, jobs } = L.args({ N: 800 }), SEED = 270, SELF = process.argv.includes('selftest');
const on = (o) => (d) => E.onObserved(d, (x) => E.fitVC(x, o));
const RULE = { mq: 'kappa', n5: 'within-true', s5: 'within-skew', n4: 'within' };   // the rule behind the weights that are printed
const BASE = { mq: L.fit('corrBS/3'), n5: L.fit('corrBS/5'), s5: on({ vcW: 'within-skew', tau: 'minque' }), n4: L.fit('corrBS/4'), BS: L.fit('BS/1'), avg: L.fit('pool/1') };
const FITIDS = Object.keys(BASE), IDS = [...FITIDS, 'floor'], CAND = ['n5', 's5'];
const PAIRS = [['n5', 'mq'], ['s5', 'mq'], ['s5', 'n5'], ['n5', 'n4'], ['n5', 'BS'], ['mq', 'BS']], key = (x) => x.join(' - ');
function fitAll(d) { const f = {}; for (const id in BASE) f[id] = BASE[id](d); return f; }

// ---------------------------------------------------------------- worlds
const noises = { normal: { normal: true }, gamma: {}, lomax: { lomax: 3 } }, LAWS = {
  light: { x: (r) => Math.exp(r.normal()), m1: Math.exp(0.5), m2: Math.exp(2) },
  rare: { x: (r) => (r() < 0.02 ? 20 : 1), m1: 0.98 + 0.4, m2: 0.98 + 8 },
  capped: { x: (r) => Math.min(1 / Math.sqrt(1 - r()), 1000), m1: 2 - 1 / 1000, m2: 1 + 2 * Math.log(1000) },
}, TAU2 = 0.25;
const old = [   // S268's worlds
  ...L.grid({ spread: [0, 0.05], J: [8, 30], T: [3, 5, 10], noise: Object.keys(noises), noiseSpread: [0, 1, 2] }).map((p) => ({ block: 'E', regime: 'app', rho: 0, n: p.J === 8 ? 800 : 300, ...p })),
  ...L.grid({ spread: [0, 0.05], T: [5, 10], noiseSpread: [0, 2] }).map((p) => ({ block: 'E', regime: 'app', J: 8, noise: 'gamma', rho: 0.5, n: 800, ...p })),
  ...L.grid({ T: [5, 10] }).map((p) => ({ block: 'E', regime: 'app', J: 8, noise: 'gamma', rho: 0.5, n: 800, spread: 0, noiseSpread: 1, ...p })),
  ...L.grid({ regime: ['app', 'thesis'], T: [3, 5, 10], noise: Object.keys(noises), noiseSpread: [0, 2], rho: [0, 0.3] }).map((p) => ({ block: 'A', J: 8, spread: 1, n: 800, ...p })),
  ...L.grid({ regime: ['app', 'thesis'], noiseSpread: [0, 1, 2], rho: [0, 0.5], T: [4, 8] }).map((p) => ({ block: 'C', J: 30, n: 300, noise: 'gamma', ...p })),
  ...L.grid({ rho: [0, 0.3, 0.6, 0.9], T: [5, 10] }).map((p) => ({ block: 'D', regime: 'thesisShape', J: 8, n: 800, noise: 'gamma', ...p })),
  ...L.grid({ J: [10, 30, 100], T: [4, 9], lam: [1, 4, 12], law: ['light', 'rare'] }).map((p) => ({ block: 'B', kinds: 1, n: { 10: 800, 30: 300, 100: 100 }[p.J], ...p })),
  ...L.grid({ J: [100, 200], h: [1, 2], ratio: [1, 10], claims: [false, true], differ: [false, true] }).map((p) => ({ block: 'F', T: 5, n: p.J === 100 ? 200 : 100, ...p })),
];
const nJ = { 8: 800, 10: 800, 30: 300, 100: 100 };
const short = [
  ...L.grid({ spread: [0, 0.05], J: [8, 30], T: [2, 3], noise: Object.keys(noises), noiseSpread: [0, 1, 2] }).map((p) => ({ block: 'E', regime: 'app', rho: 0, n: nJ[p.J], ...p })),
  ...L.grid({ spread: [0, 0.05], T: [2, 3], noiseSpread: [0, 2] }).map((p) => ({ block: 'E', regime: 'app', J: 8, noise: 'gamma', rho: 0.5, n: 800, ...p })),
  ...L.grid({ regime: ['app', 'thesis'], T: [2, 3], noise: Object.keys(noises), noiseSpread: [0, 2], rho: [0, 0.3] }).map((p) => ({ block: 'A', J: 8, spread: 1, n: 800, ...p })),
  ...L.grid({ regime: ['app', 'thesis'], noiseSpread: [0, 1, 2], rho: [0, 0.5] }).map((p) => ({ block: 'C', J: 30, T: 3, n: 300, noise: 'gamma', ...p })),
  ...L.grid({ rho: [0, 0.3, 0.6, 0.9], T: [2, 3] }).map((p) => ({ block: 'D', regime: 'thesisShape', J: 8, n: 800, noise: 'gamma', ...p })),
  ...L.grid({ J: [10, 30, 100], T: [2, 3], lam: [1, 4, 12], law: ['light', 'rare'], even: [false, true] }).map((p) => ({ block: 'B', kinds: 1, n: nJ[p.J], ...p })),
  ...L.grid({ J: [100, 200], h: [1, 2], ratio: [1, 10], claims: [false, true], differ: [false, true] }).map((p) => ({ block: 'F', T: 3, n: p.J === 100 ? 200 : 100, ...p })),
];
const worlds = [...short, ...old.filter((p) => p.T >= 4)], half = (p) => (p.T <= 3 ? 'SHORT' : 'LONG'), HALVES = ['SHORT', 'LONG'];
const skewEqual = (p) => p.block === 'B' || (p.block === 'E' && p.noise !== 'normal' && p.noiseSpread === 0);   // criterion (5)
const nameOf = (w) => (w.block === 'B' ? `B J=${w.J} T=${w.T} claims ${w.lam} ${w.law}${w.even ? ' equal volumes' : ''}` : w.block === 'F' ? `F J=${w.J} T=${w.T} h=${w.h} volumes 1:${w.ratio} ${w.claims ? 'claims' : 'normal'} variances ${w.differ ? '0.5/1.5' : 'equal'}`
  : `${w.block} ${w.regime} J=${w.J} T=${w.T} ${w.noise} vol ${w.spread ?? '-'} spread ${w.noiseSpread ?? 2} rho ${w.rho}`);
const seedOf = (s) => [...s].reduce((h, c) => Math.imul(h ^ c.codePointAt(0), 16777619), 2166136261 ^ SEED) >>> 0;

function gammaDraw(r, k) { const d = k - 1 / 3, c = 1 / Math.sqrt(9 * d); for (;;) { const x = r.normal(), v = (1 + c * x) ** 3; if (v > 0 && Math.log(1 - r()) < 0.5 * x * x + d - d * v + d * Math.log(v)) return d * v; } }
function poisson(r, m) { let n = 0; while (m > 0) { const c = Math.min(m, 30), e = Math.exp(-c); let p = r(), k = 0; while (p > e) { p *= r(); k++; } n += k; m -= c; } return n; }
/** One portfolio of claims: { data, levels, noise: true noise variance of each own mean }. Volume = expected claims at level 1. */
function claims({ J, T, lam, law, kinds, even }, r) {
  const g = LAWS[law], X = [], w = [], levels = [], noise = [];
  for (let j = 0; j < J; j++) {
    const v = even ? lam : lam * Math.exp(r.normal() - 0.5), q = gammaDraw(r, 1 / TAU2) * TAU2, c = kinds === 2 && j % 2 ? 4 : 1, row = range(T).map(() => (even ? v : v * (0.7 + 0.6 * r())));
    X.push(row.map((u) => { let s = 0; for (let n = poisson(r, u * q / c); n > 0; n--) s += c * g.x(r); return s / (u * g.m1); }));
    w.push(row); levels.push(q); noise.push(c * g.m2 / (g.m1 * g.m1) / sum(row));
  }
  return { data: { X, w }, levels, noise };
}
/** S267's world (switch-pulled-noise.js): tau^2 = h x the actual sd s of BS's tau^2, by the formula of S266. */
function smallFactor({ J, T, h, ratio, claims: skew, differ }, r) {
  const w = range(J).map((j) => Math.exp(Math.log(ratio) * j / (J - 1))), W = sum(w), s2 = w.map((_, j) => (differ ? (j % 2 ? 0.5 : 1.5) : 1)), S2 = sum(w.map((x) => x * x)), S3 = sum(w.map((x) => x ** 3));
  const tP = W - S2 / W, tP2 = S2 - 2 * S3 / W + S2 * S2 / (W * W), c = tP / tP2 / (J * (T - 1)), sk = w.map((x) => 2.8 * Math.sqrt(W / J / x)), kl = skew ? 1.5 : 0;
  let t = 0;
  for (let i = 0; i < 300; i++) t = h * Math.sqrt(sum(w.map((x, j) => { const q = x * x / tP2, dz = q * s2[j] / x / T - c * s2[j] * (1 - 1 / T); return 2 * (q * q * (t + s2[j] / x) ** 2 + (c * s2[j]) ** 2 * (T - 1)) + kl * (q * t) ** 2 + (skew ? 1.5 * sk[j] ** 2 * T * dz * dz : 0); })));
  const g = (k) => (k >= 1 ? gammaDraw(r, k) : gammaDraw(r, k + 1) * Math.pow(1 - r(), 1 / k)), unit = (s) => { if (!skew) return r.normal(); const a = 4 / (s * s); return (g(a) - a) / Math.sqrt(a); };
  const z = w.map((x, j) => t / (t + s2[j] / x)), k = w.map((x, j) => 1 / (t + s2[j] / x));
  return { tau2: t, z: sum(z) / J, next: () => { const levels = w.map(() => 10 + Math.sqrt(t) * unit(1)); return { levels, data: { w: w.map((x) => Array(T).fill(x / T)), X: w.map((x, j) => range(T).map(() => levels[j] + Math.sqrt(s2[j] * T / x) * unit(sk[j]))) } }; },
    floor: (d) => { const m = E.cohortMeans(d.data).m, mu = L.wmean(m, k); return m.map((x, j) => mu + z[j] * (x - mu)); } };
}
function maker(p) {   // { next(): { data, levels }, floor(draw): rates of the best rule }
  const r = E.rng(seedOf(nameOf(p)));
  if (p.block === 'F') return smallFactor(p, r);
  if (p.block === 'B') return { next: () => claims(p, r), floor: (d) => { const m = E.cohortMeans(d.data).m, k = d.noise.map((v) => 1 / (TAU2 + v)), mu = L.wmean(m, k); return m.map((x, j) => mu + TAU2 * k[j] * (x - mu)); } };
  const q = { J: p.J, T: p.T, rho: p.rho, ...(p.spread !== undefined ? { spread: p.spread } : {}), ...(p.noiseSpread !== undefined ? { noiseSpread: p.noiseSpread } : {}) };
  const world = E.makeWorld({ ...L.regimes[p.regime], ...q, ...noises[p.noise] }), best = E.floorBlend(world);
  return { next: () => E.draw(world, r), floor: (d) => best.apply(d.data).rates };
}
function runWorld(p) {
  const M = maker(p), n = Math.max(3, Math.round(p.n * N / 800)), s = {}, fail = {}, zt = Object.fromEntries(Object.keys(RULE).map((id) => [id, 0])); let k = 0;
  for (const id of IDS) { s[id] = []; fail[id] = 0; }
  for (let i = 0; i < n; i++) {
    const d = M.next(), got = {}; let ok = true;
    try { Object.assign(got, fitAll(d.data)); } catch (e) { ok = false; fail.mq++; }
    if (!ok) continue;
    got.floor = { rates: M.floor(d) };
    for (const id of IDS) if (!got[id].rates.every(Number.isFinite)) { fail[id]++; ok = false; }
    if (!ok) continue;
    k++;
    for (const id of IDS) s[id].push(E.weightedSE(d.data, got[id].rates, d.levels));
    for (const [id, o] of Object.entries(RULE)) { const x = E.vcEstimate(E.observedPart(d.data).data, { vcW: o, tau: 'minque' }).zeta; zt[id] += sum(x) / x.length; }
  }
  const f = L.meanSE(s.floor).m, gain = L.meanSE(s.avg).m - f, zs = (id) => zt[id] / k;
  const over = (id) => { const v = s[id].map((x, i) => x - s.avg[i]), g = s.avg.map((x, i) => x - s.floor[i]), a = sum(v) / sum(g); return { v: 1 + a, se: Math.sqrt(sum(v.map((x, i) => (x - a * g[i]) ** 2))) / Math.abs(sum(g)) }; };
  return { p, n, k, fail, f, gain, z: M.z, rel: Object.fromEntries(IDS.map((id) => [id, 100 * L.meanSE(s[id]).m / f])), zeta: Object.keys(RULE).map(zs), over: p.block === 'F' ? Object.fromEntries(FITIDS.map((id) => [id, over(id)])) : null,
    d: Object.fromEntries(PAIRS.map((x) => [key(x), L.paired(s[x[0]], s[x[1]])])) };
}

// ---------------------------------------------------------------- real data (S254's tables and design)
function realSets() {
  const tab = (key, file, o, keep) => {
    const d = L.table(L.csv(file).filter(keep || (() => true)), o), ok = range(d.w.length).filter((j) => d.w[j].every((v) => v > 0)); return { key, X: ok.map((j) => d.X[j]), w: ok.map((j) => d.w[j]), dropped: d.w.length - ok.length };
  };
  const cas = (key, file) => tab(key, file, { unit: 'GRCODE', period: 'AY', w: (r) => Math.max(0, r.PREM), x: (r) => (r.PREM > 0 ? r.INCUR / r.PREM : 0) });
  const out = [tab('wc', 'workerscomp.csv', { unit: 'CL', period: 'YR', w: (r) => r.PR / 1e6, x: (r) => (r.PR > 0 ? r.LOSS / r.PR : 0) }), cas('ca', 'cas-comauto.csv'), cas('ol', 'cas-othliab.csv'), cas('wk', 'cas-wkcomp.csv')];
  for (const [key, def] of [['euP', 'province'], ['euC', 'prov_gender_fuel']]) for (const [m, y] of [['n', 'N'], ['l', 'L']]) out.push(tab(`${key}-${m}`, 'eumtpl-cells.csv', { unit: 'cohort', period: 'year', w: (r) => r.W, x: (r) => r[y] / r.W }, (r) => r.def === def && r.type === 'all'));
  for (const [key, y] of [['fl-n', 'claims'], ['fl-l', 'paid_usd']]) out.push(tab(key, 'nfip/florida-county-year.csv', { unit: 'fips', period: 'year', w: (r) => r.policy_years, x: (r) => r[y] / r.policy_years }));
  return out;
}
const RIDS = ['mq', 'n5', 's5', 'n4', 'BS'];
function runReal(d, h) {   // SHORT: fit on the last 3 years before the held-out one; LONG: on all, 4 or more
  const T = d.X[0].length, J = d.X.length, err = Object.fromEntries(RIDS.map((id) => [id, []]));   // one job per table; the reference line must still name the files, so the main thread reads them too
  for (let t = h === 'SHORT' ? 2 : 4; t < T; t++) {
    const from = h === 'SHORT' ? Math.max(0, t - 3) : 0, tr = { X: d.X.map((r) => r.slice(from, t)), w: d.w.map((r) => r.slice(from, t)) }, w = d.w.map((r) => r[t]), x = d.X.map((r) => r[t]), lx = L.wmean(x, w), f = fitAll(tr);
    for (const id of RIDS) { const g = f[id].rates, c = lx / L.wmean(g, w); if (!g.every(Number.isFinite)) throw new Error(`${d.key}: ${id} not finite in year ${t}`); err[id].push(g.map((v, j) => w[j] * (c * v - x[j]) ** 2 / (sum(w) * lx * lx))); }
  }
  const cmp = (id) => {
    const a = range(J).map((j) => sum(err[id].map((y) => y[j]))), b = range(J).map((j) => sum(err.mq.map((y) => y[j])));
    const iv = L.interval(L.bootstrap(range(J), 2000, SEED, (js) => 100 * (sum(js.map((j) => a[j])) / sum(js.map((j) => b[j])) - 1)));
    return { v: 100 * (sum(a) / sum(b) - 1), lo: iv.lo, hi: iv.hi, wins: err[id].filter((y, i) => sum(y) < sum(err.mq[i]) - 1e-12).length, years: err[id].length };
  };
  return { key: d.key, J, T, half: h, c: Object.fromEntries(RIDS.slice(1).map((id) => [id, cmp(id)])) };
}

// ---------------------------------------------------------------- part 1: steadiness
const RANGES = [0, 1e-6, 0.02, 0.2, 1, 2.3], ST = { mq: RULE.mq, n5: RULE.n5, s5: RULE.s5 };
function steady({ id, T, a }) {
  const r = E.rng(seedOf(`steady T=${T} range ${a}`)), J = 100, chi = () => r.normal() ** 2, top = (x) => Math.max(...x), out = { dz: 0, dr: 0, dm: 0, count: 0 };
  const one = (d) => ({ z: E.vcEstimate(d, { vcW: ST[id], tau: 'minque' }).zeta, r: BASE[id](d).rates }), vols = () => range(J).map(() => { const v = Math.exp(a * r()); return Array(T).fill(v); });
  for (let k = 0; k < Math.max(1, Math.round(N / 8)); k++) {   // 100 with the default draws
    const X = range(J).map(() => { const l = 10 + 0.4 * chi(); return range(T).map(() => l + chi()); }), w = vols(), w2 = vols(), p = one({ X, w }), m = E.cohortMeans({ X, w }).m, mm = sum(m) / J, sd = Math.sqrt(sum(m.map((x) => (x - mm) ** 2)) / J);
    for (const [d, c, back] of [[{ X: X.map((x) => x.map((y) => 3 * y)), w }, 3], [{ X, w: w.map((x) => x.map((v) => 7 * v)) }, 1], [{ X: X.slice().reverse(), w: w.slice().reverse() }, 1, true]]) {
      const q = one(d), at = (j) => (back ? J - 1 - j : j);
      out.dz = Math.max(out.dz, top(p.z.map((x, j) => Math.abs(x - q.z[at(j)])))); out.dr = Math.max(out.dr, top(p.r.map((x, j) => Math.abs(x - q.r[at(j)] / c))) / sd);
    }
    const g = Math.abs(sum(p.z) - sum(one({ X, w: w2 }).z)) / J; out.dm = Math.max(out.dm, g); if (g > 0.1) out.count++;
  }
  return { id, T, a, ...out };
}

// ---------------------------------------------------------------- self-test: no error of any fit, no weight and no comparison is printed
function selftest() {
  console.log(HALVES.map((h) => `${h}: ` + ['E', 'A', 'C', 'D', 'B', 'F'].map((b) => `${b} ${worlds.filter((w) => half(w) === h && w.block === b).length}`).join(', ')).join('; ') + `; criterion (5): ${short.filter(skewEqual).length}` + `; seeds differ: ${new Set(worlds.map((w) => seedOf(nameOf(w)))).size === worlds.length}`);
  for (const h of HALVES) for (const b of ['E', 'A', 'C', 'D', 'B', 'F']) { const ws = worlds.filter((w) => half(w) === h && w.block === b); for (const p of [ws[0], ws[ws.length - 1]]) { const M = maker(p), t0 = Date.now(), n = p.J >= 100 ? 2 : 10; let bad = 0;
    for (let i = 0; i < n; i++) { const d = M.next(), f = fitAll(d.data); if (!M.floor(d).every(Number.isFinite) || FITIDS.some((id) => !f[id].rates.every(Number.isFinite))) bad++; }
    console.log(`${nameOf(p)}: ${((Date.now() - t0) / n).toFixed(1)} ms a draw, not finite in ${bad} of ${n}`); } }
  for (const d of realSets()) { const t0 = Date.now(), f = fitAll({ X: d.X.map((r) => r.slice(0, 5)), w: d.w.map((r) => r.slice(0, 5)) }); console.log(`${d.key}: ${d.X.length} units, ${d.X[0].length} years; finite ${FITIDS.every((id) => f[id].rates.every(Number.isFinite))} (${Date.now() - t0} ms)`); }
}

// ---------------------------------------------------------------- report
const jobsAll = [...L.grid({ T: [2, 3, 5], a: RANGES, id: Object.keys(ST) }).map((p) => ({ part: 1, ...p })), ...worlds.map((p) => ({ part: 2, ...p })), ...range(10).map((i) => ({ part: 3, h: 'SHORT', i })), ...[0, 1, 2, 3, 8, 9].map((i) => ({ part: 3, h: 'LONG', i }))];
const runJob = (p) => (p.part === 1 ? steady(p) : p.part === 2 ? runWorld(p) : runReal(realSets()[p.i], p.h));
if (SELF) { if (L.isMainThread) selftest(); } else L.study({ S: 'S270', seed: SEED }, async () => {
  const all = await L.mapWorlds(__filename, jobsAll, runJob, jobs, (p) => (p.part === 1 ? 5e6 : p.part === 3 ? (p.i === 6 || p.i === 7 ? 1e9 : 1e7) : p.n * p.T * p.J * (p.J > 50 ? p.J * p.J / 2500 : 1))), P = console.log, st = all.filter((_, i) => jobsAll[i].part === 1), rows = all.filter((_, i) => jobsAll[i].part === 2), real = all.filter((_, i) => jobsAll[i].part === 3);
  P(`PART 1. ${Math.max(1, Math.round(N / 8))} portfolios of 100 cohorts. (i) other units, other volume units, reverse order: largest change of a weight | of a rate, in sd of the means. (ii) two draws of the volumes: largest change of the mean weight | portfolios above 0.1`);
  for (const r of st) P(`T=${r.T} log-range ${String(r.a).padEnd(5)} ${r.id.padEnd(3)}: (i) ${r.dz.toExponential(1)} | ${r.dr.toExponential(1)}   (ii) ${r.dm.toExponential(1)} | ${r.count}`);
  P(`\nPART 2. ${N} draws at J = 8, others in proportion. Error in % of the floor's; differences in points +- 2 SE, negative = the first is better. weight = mean weight on the own variance, ${Object.keys(RULE).join(' ')}`);
  P(`world | ${FITIDS.join(' ')} | ${PAIRS.map(key).join(' | ')} | weight | left out`);
  for (const r of rows) P([nameOf(r.p).padEnd(52), FITIDS.map((i) => r.rel[i].toFixed(0).padStart(4)).join(' '), ...PAIRS.map((x) => L.pm(r.d[key(x)], 100 / r.f).padEnd(13)), r.zeta.map((x) => x.toFixed(2)).join(' '), r.n - r.k].join(' | '));
  const T = (x, sel) => L.tally(rows.filter((r) => sel(r.p)).map((r) => ({ d: r.d[x], f: r.f }))), line = (t) => `worse in ${t.worse}, better in ${t.better}, even in ${t.even} of ${t.n}; mean ${t.mean.toFixed(2)}, range ${t.min.toFixed(1)} to ${t.max.toFixed(1)}`;
  const inHalf = (h, b) => (p) => half(p) === h && b.includes(p.block);
  for (const h of HALVES) { P(`\nSUMMARY ${h}`); for (const x of PAIRS.map(key)) { for (const b of ['E', 'A', 'B', 'C', 'D', 'ABCD', 'F']) P(`${x}, ${b.padEnd(4)}: ${line(T(x, inHalf(h, b)))}`); if (h === 'SHORT') P(`${x}, skewed claims with equal true variances: ${line(T(x, (p) => half(p) === h && skewEqual(p)))}`); } }
  P('\nSHORT by factor');
  for (const [b, ks] of [['E', ['spread', 'J', 'T', 'noise', 'noiseSpread', 'rho']], ['A', ['T', 'noiseSpread']], ['B', ['J', 'T', 'lam', 'law', 'even']]]) for (const k of ks) for (const v of [...new Set(short.filter((p) => p.block === b).map((p) => p[k]))]) for (const x of ['n5 - mq', 's5 - mq']) P(`${b} ${k} = ${v}, ${x}: ${line(T(x, (p) => half(p) === 'SHORT' && p.block === b && p[k] === v))}`);
  P('\nF: price over gain (SE); below 1 beats the volume average');
  for (const r of rows.filter((x) => x.p.block === 'F')) P(`${nameOf(r.p).padEnd(60)} mean factor ${r.z.toFixed(2)} | ` + FITIDS.filter((i) => i !== 'avg').map((i) => `${i} ${r.over[i].v.toFixed(2)} (${r.over[i].se.toFixed(2)})`).join(' '));
  P('\nDraws lost: ' + IDS.map((i) => `${i} ${sum(rows.map((r) => r.fail[i]))}`).join(', ') + ` of ${sum(rows.map((r) => r.n))}`);
  for (const h of ['LONG', 'SHORT']) {
    P(`\nREAL DATA, held out, fitted on ${h === 'LONG' ? 'all years before, 4 or more' : 'the last 3 years before'}: difference to mq (corrBS/3) in % of its error [95 % over units], years won\ntable | ${RIDS.slice(1).join(' | ')}`);
    for (const r of real.filter((x) => x.half === h)) P([`${r.key} (${r.J} x ${r.T})`.padEnd(16), ...RIDS.slice(1).map((c) => { const x = r.c[c]; return `${x.v.toFixed(2)} [${x.lo.toFixed(2)}, ${x.hi.toFixed(2)}] ${x.wins}/${x.years}`.padEnd(30); })].join(' | '));
  }
  realSets();
  P('\nTHE PROTOCOL\'S RULE');
  for (const c of CAND) { const verdict = HALVES.map((h) => {
    const x = `${c} - mq`, s1 = st.filter((r) => r.id === c && half(r) === h), e = T(x, inHalf(h, 'E')), o = T(x, inHalf(h, 'ABCD')), q = h === 'SHORT' ? T(x, (p) => half(p) === h && skewEqual(p)) : null;
    const far = rows.filter((r) => half(r.p) === h && r.p.block !== 'F' && 100 * (r.d[x].m - 2 * r.d[x].se) / r.f > 5), rl = real.filter((r) => r.half === h), sc = rl.map((r) => r.c[c]), up = sc.filter((v) => v.v > 0).length, dn = sc.filter((v) => v.v < 0).length, veto = rl.filter((r) => r.c[c].lo > 0);
    const ok = [s1.every((r) => r.dz <= 1e-6 && r.dr <= 1e-6 && (r.a > 0.2 || r.dm <= 0.1) && (r.a !== 1e-6 || r.dm <= 1e-3)), e.better > e.worse && e.mean < 0, o.mean <= 1, far.length === 0, veto.length === 0 && up <= dn, !q || q.mean <= 1], w = (i) => (ok[i] ? 'holds' : 'FAILS');
    P(`${c}, ${h}: (0) ${w(0)}; (1) ${w(1)} (E better ${e.better}, worse ${e.worse}, mean ${e.mean.toFixed(2)}); (2) ${w(2)} (A to D mean ${o.mean.toFixed(2)}); (3) ${w(3)} (${far.length} worlds: ${far.map((r) => nameOf(r.p)).join('; ') || 'none'}); (4) ${w(4)} (vetoed by ${veto.map((r) => r.key).join(', ') || 'none'}; worse in ${up}, better in ${dn})${q ? `; (5) ${w(5)} (skewed, equal variances: mean ${q.mean.toFixed(2)})` : ''}. ${ok.every(Boolean) ? 'PASSES' : 'DOES NOT PASS'}`);
    return ok.every(Boolean); });
    P(`${c}: ${verdict.every(Boolean) ? 'PASSES in both halves' : 'DOES NOT PASS in both halves'}`); }
});
