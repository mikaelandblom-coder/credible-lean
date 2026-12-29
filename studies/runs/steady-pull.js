// S268. Question: the default corrBS/3 decides from the volumes how far each cohort's noise variance is pulled to the pool. With equal volumes round-off decides, with nearly equal ones tiny
// volume differences (S267; notes/switch-estimated-noise.md 5g). Does a repaired rule (a) give a weight that depends on neither units, order nor tiny volume differences, and (b) keep the accuracy of the rates?
//
// PROTOCOL (written 2026-12-29, committed and pushed before any run that shows a result).
//   THE FAULT. The rule must split the spread of the own variances into true spread (beta^2) and kurtosis (kappa). corrBS/3 does it by a regression on two columns that differ only through the volumes.
//   CANDIDATES (app/engine.js, pullSteady; nothing hand-set, corrBS/3 unchanged):
//     n4   corrBS/4, the main candidate: kappa from the yearly terms INSIDE each cohort (unbiased from 4 years on, also with equal volumes), then beta^2 = the rest. Under 4 years everywhere: the rule of `vol`.
//     vol  volumes only: corrBS/3's regression, beta^2 multiplied by M^2/(M^2 + V), V its variance, M the whole excess spread; volumes that do not tell: V infinite, beta^2 = 0, the pooled variance (the cautious rule).
//   FITS: mq corrBS/3; n4; vol; BS/1; pool/1 (volume average). tau^2 by eq. (39): e3 (corrBS/2), e4 (corrBS/4 with eq. (39)). The total kept (E.keepTotal): mqk, n4k, e3k, e4k. floor: true parameters.
//   PART 1, steadiness: 100 portfolios each of 100 cohorts, T = 3 and T = 5, levels 10 + 0.4 chi^2, noise chi^2 (skewness 2.8). Volumes in the log-range 0, 1e-6, 0.02, 0.2, 1, 2.3.
//     (i) values times 3, volumes times 7, cohorts in reverse order: largest change of a weight, and of a rate in sd of the cohort means, over all portfolios.
//     (ii) same claims, two random draws of the volumes: change of the mean weight, its largest value and how often above 0.1.
//   PART 2, accuracy. Every world has its own seed. Draws in brackets.
//     E (118)  equal (0) or nearly equal (0.05) volumes: app regime, J = 8, 30 x T 3, 5, 10 x normal, gamma, Lomax(3) noise x sigma_j spread 0, 1, 2, rho 0 (108); and 10 with rho 0.5, gamma, J = 8, T = 5, 10. (800, 300)
//     A (72)   volumes that differ: J = 8, app / thesis, volume spread 1 x T 3, 5, 10 x three noises x sigma_j spread 0, 2 x rho 0, 0.3; (800)
//     C (24)   J = 30, app / thesis x sigma_j spread 0, 1, 2 x rho 0, 0.5 x T 4, 8, gamma. (300)
//     D (8)    thesisShape: the thesis's variances, 1/16 to 16, volumes sd 5 % on the log scale; J = 8, rho 0, 0.3, 0.6, 0.9 x T 5, 10. (800)
//     B (36)   claims: J = 10, 30, 100 x T 4, 9 x 1, 4 or 12 claims a year x rare / light law, one kind of cohort (S254's generator). (800, 300, 100)
//     F (32)   small credibility factors (S267's world): J = 100, 200, T = 5, h = 1, 2, volumes equal or 1:10, normal or skewed claims, true variances equal or 0.5 / 1.5. (200, 100)
//   PRIMARY SCORE: volume-weighted squared error of the rates against the true levels. PRIMARY COMPARISON: n4 - mq, paired, in % of the floor's error ("points"), +- 2 SE. Worse / better = beyond 2 SE.
//   RULE. corrBS/4 is put forward to the owner as a repair if all hold. The default is not changed here whatever comes out.
//     (0) part 1: in (i) no weight changes by more than 1e-6 and no rate by more than 1e-6 sd, T = 3 and 5, every range. In (ii) the mean weight never changes by more than 0.1 at log-range 0.2 or less, and by at most 1e-3 at 1e-6.
//     (1) E: better than mq in more worlds than worse, and mean difference below 0.
//     (2) A, B, C, D together: mean difference at most +1 point.
//     (3) no world of A to E worse by more than 5 points even at the lower end of the 2 SE interval. F is left out here: near h = 1 its error is a few points of a different scale; it is reported as price over gain.
//     (4) real data: no table with the whole interval above 0, and not worse (point estimate) in more tables than better.
//     The limits 1, 5 and 0.1 are conventions (S254's and S267's). `vol` is judged by the same rule, second: two candidates, no correction, so a narrow pass is weak. If both pass, n4 is the one put forward.
//   SECOND QUESTION (described, no verdict of its own): tau^2 by eq. (39) and the total kept. F: price over gain = 1 + (loss(fit) - loss(volume average)) / (loss(average) - loss(floor)); below 1 the fit beats the average.
//     Comparisons: e4k - n4, e4k - mq, e4k - BS and n4k - n4, in every block.
//   REAL DATA, held out: S254's ten tables and design (each year from the third on predicted from all before it; rates scaled to the held-out year's total; 95 % interval from 2000 resamples of units). All used before, so they can veto, not confirm.
//     In the first held-out years there are 2 or 3 years to fit on, so n4 = vol there.
//   EXPECTED: (0) holds by construction. n4 better than mq in E when claims are skewed and the true variances equal; `vol` clearly worse than n4 where the variances truly differ and volumes are equal (D, E with spread 2), as it pools.
//     n4 has a weak side: kappa needs fourth moments, noisy with 8 cohorts, and is then too low as often as not, so the weight is too high. In F with claims n4 is not cured by itself: the own average still leans (5b of the note).
//   AGAINST n4: (1) or (2) fails, or it is no better than `vol` in E: then the inside information is not worth its noise and the cautious rule is enough.
//   ALREADY SEEN: S267 (mq, BS, e3, mqk in F's worlds with volumes 1:10, other draws), S254 (mq, e3, BS in A to D and on the real tables), S231, S229. n4 and vol have been run only in unit tests of steadiness and unbiasedness
//     (app/engine-noise.test.js) and in this script's `selftest`, which prints no error of any fit. No other candidate was tried and dropped.
//   TESTED BEFORE THE COMMIT: `selftest`, and the report once with 3 draws a world, every digit, minus sign and verdict word masked, the unmasked text never written to a file or read.
//   FAILURES: a draw where any fit throws or gives a rate that is not finite is left out for all, and counted per fit.
//   Anything looked at after the run beyond this is post hoc and logged as such.
// Run: python3 scripts/studies.py save steady-pull.js   (node studies/runs/steady-pull.js [draws, default 800; the others in proportion] [--jobs=k]; `selftest`)
'use strict';
const L = require('./lib.js'), { E, sum, range } = L, { N, jobs } = L.args({ N: 800 }), SEED = 268, SELF = process.argv.includes('selftest');
const on = (o) => (d) => E.onObserved(d, (x) => E.fitVC(x, o));
const BASE = { mq: L.fit('corrBS/3'), n4: L.fit('corrBS/4'), vol: on({ vcW: 'volumes', tau: 'minque' }), e3: L.fit('corrBS/2'), e4: on({ vcW: 'within', tau: 'thesis' }), BS: L.fit('BS/1'), avg: L.fit('pool/1') };
const KEPT = { mqk: 'mq', n4k: 'n4', e3k: 'e3', e4k: 'e4' }, FITIDS = [...Object.keys(BASE), ...Object.keys(KEPT)], IDS = [...FITIDS, 'floor'];
const PAIRS = [['n4', 'mq'], ['vol', 'mq'], ['n4', 'vol'], ['n4', 'BS'], ['mq', 'BS'], ['e4k', 'n4'], ['e4k', 'mq'], ['e4k', 'BS'], ['n4k', 'n4'], ['e3k', 'mq']], key = (x) => x.join(' - ');
function fitAll(d) { const f = {}; for (const id in BASE) f[id] = BASE[id](d); for (const id in KEPT) f[id] = E.keepTotal(f[KEPT[id]], d); return f; }

// ---------------------------------------------------------------- worlds
const noises = { normal: { normal: true }, gamma: {}, lomax: { lomax: 3 } }, LAWS = {
  light: { x: (r) => Math.exp(r.normal()), m1: Math.exp(0.5), m2: Math.exp(2) },
  rare: { x: (r) => (r() < 0.02 ? 20 : 1), m1: 0.98 + 0.4, m2: 0.98 + 8 },
  capped: { x: (r) => Math.min(1 / Math.sqrt(1 - r()), 1000), m1: 2 - 1 / 1000, m2: 1 + 2 * Math.log(1000) },
}, TAU2 = 0.25;
const worlds = [
  ...L.grid({ spread: [0, 0.05], J: [8, 30], T: [3, 5, 10], noise: Object.keys(noises), noiseSpread: [0, 1, 2] }).map((p) => ({ block: 'E', regime: 'app', rho: 0, n: p.J === 8 ? 800 : 300, ...p })),
  ...L.grid({ spread: [0, 0.05], T: [5, 10], noiseSpread: [0, 2] }).map((p) => ({ block: 'E', regime: 'app', J: 8, noise: 'gamma', rho: 0.5, n: 800, ...p })),
  ...L.grid({ T: [5, 10] }).map((p) => ({ block: 'E', regime: 'app', J: 8, noise: 'gamma', rho: 0.5, n: 800, spread: 0, noiseSpread: 1, ...p })),
  ...L.grid({ regime: ['app', 'thesis'], T: [3, 5, 10], noise: Object.keys(noises), noiseSpread: [0, 2], rho: [0, 0.3] }).map((p) => ({ block: 'A', J: 8, spread: 1, n: 800, ...p })),
  ...L.grid({ regime: ['app', 'thesis'], noiseSpread: [0, 1, 2], rho: [0, 0.5], T: [4, 8] }).map((p) => ({ block: 'C', J: 30, n: 300, noise: 'gamma', ...p })),
  ...L.grid({ rho: [0, 0.3, 0.6, 0.9], T: [5, 10] }).map((p) => ({ block: 'D', regime: 'thesisShape', J: 8, n: 800, noise: 'gamma', ...p })),
  ...L.grid({ J: [10, 30, 100], T: [4, 9], lam: [1, 4, 12], law: ['light', 'rare'] }).map((p) => ({ block: 'B', kinds: 1, n: { 10: 800, 30: 300, 100: 100 }[p.J], ...p })),
  ...L.grid({ J: [100, 200], h: [1, 2], ratio: [1, 10], claims: [false, true], differ: [false, true] }).map((p) => ({ block: 'F', T: 5, n: p.J === 100 ? 200 : 100, ...p })),
];
const nameOf = (w) => (w.block === 'B' ? `B J=${w.J} T=${w.T} claims ${w.lam} ${w.law}` : w.block === 'F' ? `F J=${w.J} h=${w.h} volumes 1:${w.ratio} ${w.claims ? 'claims' : 'normal'} variances ${w.differ ? '0.5/1.5' : 'equal'}`
  : `${w.block} ${w.regime} J=${w.J} T=${w.T} ${w.noise} vol ${w.spread ?? '-'} spread ${w.noiseSpread ?? 2} rho ${w.rho}`);
const seedOf = (s) => [...s].reduce((h, c) => Math.imul(h ^ c.codePointAt(0), 16777619), 2166136261 ^ SEED) >>> 0;

function gammaDraw(r, k) { const d = k - 1 / 3, c = 1 / Math.sqrt(9 * d); for (;;) { const x = r.normal(), v = (1 + c * x) ** 3; if (v > 0 && Math.log(1 - r()) < 0.5 * x * x + d - d * v + d * Math.log(v)) return d * v; } }
function poisson(r, m) { let n = 0; while (m > 0) { const c = Math.min(m, 30), e = Math.exp(-c); let p = r(), k = 0; while (p > e) { p *= r(); k++; } n += k; m -= c; } return n; }
/** One portfolio of claims: { data, levels, noise: true noise variance of each own mean }. Volume = expected claims at level 1. */
function claims({ J, T, lam, law, kinds }, r) {
  const g = LAWS[law], X = [], w = [], levels = [], noise = [];
  for (let j = 0; j < J; j++) {
    const v = lam * Math.exp(r.normal() - 0.5), q = gammaDraw(r, 1 / TAU2) * TAU2, c = kinds === 2 && j % 2 ? 4 : 1, row = range(T).map(() => v * (0.7 + 0.6 * r()));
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
  const M = maker(p), n = Math.max(3, Math.round(p.n * N / 800)), s = {}, fail = {}, zt = { mq: 0, n4: 0, vol: 0 }; let k = 0;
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
    for (const [id, o] of [['mq', 'kappa'], ['n4', 'within'], ['vol', 'volumes']]) { const x = E.vcEstimate(E.observedPart(d.data).data, { vcW: o, tau: 'minque' }).zeta; zt[id] += sum(x) / x.length; }
  }
  const f = L.meanSE(s.floor).m, gain = L.meanSE(s.avg).m - f, zs = (id) => zt[id] / k;
  const over = (id) => { const v = s[id].map((x, i) => x - s.avg[i]), g = s.avg.map((x, i) => x - s.floor[i]), a = sum(v) / sum(g); return { v: 1 + a, se: Math.sqrt(sum(v.map((x, i) => (x - a * g[i]) ** 2))) / Math.abs(sum(g)) }; };
  return { p, n, k, fail, f, gain, z: M.z, rel: Object.fromEntries(IDS.map((id) => [id, 100 * L.meanSE(s[id]).m / f])), zeta: ['mq', 'n4', 'vol'].map(zs), over: p.block === 'F' ? Object.fromEntries(FITIDS.map((id) => [id, over(id)])) : null,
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
const RIDS = ['mq', 'n4', 'vol', 'e4k', 'BS'];
function runReal(d) {
  const T = d.X[0].length, J = d.X.length, err = Object.fromEntries(RIDS.map((id) => [id, []]));   // one job per table; the reference line must still name the files, so the main thread reads them too
  for (let t = 2; t < T; t++) {
    const tr = { X: d.X.map((r) => r.slice(0, t)), w: d.w.map((r) => r.slice(0, t)) }, w = d.w.map((r) => r[t]), x = d.X.map((r) => r[t]), lx = L.wmean(x, w), f = fitAll(tr);
    for (const id of RIDS) { const g = f[id].rates, c = lx / L.wmean(g, w); if (!g.every(Number.isFinite)) throw new Error(`${d.key}: ${id} not finite in year ${t}`); err[id].push(g.map((v, j) => w[j] * (c * v - x[j]) ** 2 / (sum(w) * lx * lx))); }
  }
  const cmp = (id) => {
    const a = range(J).map((j) => sum(err[id].map((y) => y[j]))), b = range(J).map((j) => sum(err.mq.map((y) => y[j])));
    const iv = L.interval(L.bootstrap(range(J), 2000, SEED, (js) => 100 * (sum(js.map((j) => a[j])) / sum(js.map((j) => b[j])) - 1)));
    return { v: 100 * (sum(a) / sum(b) - 1), lo: iv.lo, hi: iv.hi, wins: err[id].filter((y, i) => sum(y) < sum(err.mq[i]) - 1e-12).length, years: T - 2 };
  };
  return { key: d.key, J, T, c: Object.fromEntries(RIDS.slice(1).map((id) => [id, cmp(id)])) };
}

// ---------------------------------------------------------------- part 1: steadiness
const RANGES = [0, 1e-6, 0.02, 0.2, 1, 2.3], ST = { mq: 'kappa', n4: 'within', vol: 'volumes' };
function steady({ id, T, a }) {
  const r = E.rng(seedOf(`steady T=${T} range ${a}`)), J = 100, chi = () => r.normal() ** 2, top = (x) => Math.max(...x), out = { dz: 0, dr: 0, dm: 0, count: 0 };
  const one = (d) => ({ z: E.vcEstimate(d, { vcW: ST[id], tau: 'minque' }).zeta, r: BASE[id](d).rates }), vols = () => range(J).map(() => { const v = Math.exp(a * r()); return Array(T).fill(v); });
  for (let k = 0; k < 100; k++) {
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
  console.log('worlds: ' + ['E', 'A', 'C', 'D', 'B', 'F'].map((b) => `${b} ${worlds.filter((w) => w.block === b).length}`).join(', ') + `; seeds differ: ${new Set(worlds.map((w) => seedOf(nameOf(w)))).size === worlds.length}`);
  for (const b of ['E', 'A', 'C', 'D', 'B', 'F']) { const ws = worlds.filter((w) => w.block === b); for (const p of [ws[0], ws[ws.length - 1]]) { const M = maker(p), t0 = Date.now(), n = p.J >= 100 ? 2 : 10; let bad = 0;
    for (let i = 0; i < n; i++) { const d = M.next(), f = fitAll(d.data); if (!M.floor(d).every(Number.isFinite) || FITIDS.some((id) => !f[id].rates.every(Number.isFinite))) bad++; }
    console.log(`${nameOf(p)}: ${((Date.now() - t0) / n).toFixed(1)} ms a draw, not finite in ${bad} of ${n}`); } }
  for (const d of realSets()) { const t0 = Date.now(), f = fitAll({ X: d.X.map((r) => r.slice(0, 5)), w: d.w.map((r) => r.slice(0, 5)) }); console.log(`${d.key}: ${d.X.length} units, ${d.X[0].length} years; finite ${FITIDS.every((id) => f[id].rates.every(Number.isFinite))} (${Date.now() - t0} ms)`); }
}

// ---------------------------------------------------------------- report
const jobsAll = [...L.grid({ T: [3, 5], a: RANGES, id: Object.keys(ST) }).map((p) => ({ part: 1, ...p })), ...worlds.map((p) => ({ part: 2, ...p })), ...range(10).map((i) => ({ part: 3, i }))], runJob = (p) => (p.part === 1 ? steady(p) : p.part === 2 ? runWorld(p) : runReal(realSets()[p.i]));
if (SELF) { if (L.isMainThread) selftest(); } else L.study({ S: 'S268', seed: SEED }, async () => {
  const all = await L.mapWorlds(__filename, jobsAll, runJob, jobs, (p) => (p.part === 1 ? 5e6 : p.part === 3 ? 1e8 : p.n * p.T * p.J * (p.J > 50 ? p.J * p.J / 2500 : 1))), P = console.log, st = all.filter((_, i) => jobsAll[i].part === 1), rows = all.filter((_, i) => jobsAll[i].part === 2), real = all.filter((_, i) => jobsAll[i].part === 3);
  P('PART 1. 100 portfolios of 100 cohorts. (i) other units, other volume units, reverse order: largest change of a weight | of a rate, in sd of the means. (ii) two draws of the volumes: largest change of the mean weight | portfolios above 0.1');
  for (const r of st) P(`T=${r.T} log-range ${String(r.a).padEnd(5)} ${r.id.padEnd(3)}: (i) ${r.dz.toExponential(1)} | ${r.dr.toExponential(1)}   (ii) ${r.dm.toExponential(1)} | ${r.count}`);
  P(`\nPART 2. ${N} draws at J = 8, others in proportion. Error in % of the floor's; differences in points +- 2 SE, negative = the first is better. weight = mean weight on the own variance, mq n4 vol`);
  P(`world | ${FITIDS.join(' ')} | ${PAIRS.map(key).join(' | ')} | weight | left out`);
  for (const r of rows) P([nameOf(r.p).padEnd(52), FITIDS.map((i) => r.rel[i].toFixed(0).padStart(4)).join(' '), ...PAIRS.map((x) => L.pm(r.d[key(x)], 100 / r.f).padEnd(13)), r.zeta.map((x) => x.toFixed(2)).join(' '), r.n - r.k].join(' | '));
  const T = (x, sel) => L.tally(rows.filter(sel).map((r) => ({ d: r.d[x], f: r.f }))), line = (t) => `worse in ${t.worse}, better in ${t.better}, even in ${t.even} of ${t.n}; mean ${t.mean.toFixed(2)}, range ${t.min.toFixed(1)} to ${t.max.toFixed(1)}`, blk = (b) => (r) => b.includes(r.p.block);
  P('\nSUMMARY'); for (const x of PAIRS.map(key)) for (const b of ['E', 'A', 'B', 'C', 'D', 'ABCD', 'F']) P(`${x}, ${b.padEnd(4)}: ${line(T(x, blk(b)))}`);
  P('\nE by factor'); for (const k of ['spread', 'J', 'T', 'noise', 'noiseSpread', 'rho']) for (const v of [...new Set(rows.filter(blk('E')).map((r) => r.p[k]))]) for (const x of ['n4 - mq', 'vol - mq', 'n4 - vol']) P(`E ${k} = ${v}, ${x}: ${line(T(x, (r) => r.p.block === 'E' && r.p[k] === v))}`);
  P('\nF: price over gain (SE); below 1 beats the volume average');
  for (const r of rows.filter(blk('F'))) P(`${nameOf(r.p).padEnd(56)} mean factor ${r.z.toFixed(2)} | ` + FITIDS.filter((i) => i !== 'avg').map((i) => `${i} ${r.over[i].v.toFixed(2)} (${r.over[i].se.toFixed(2)})`).join(' '));
  P('\nDraws lost: ' + IDS.map((i) => `${i} ${sum(rows.map((r) => r.fail[i]))}`).join(', ') + ` of ${sum(rows.map((r) => r.n))}`);
  P(`\nREAL DATA, held out: difference to mq (corrBS/3) in % of its error [95 % over units], years won\ntable | ${RIDS.slice(1).join(' | ')}`);
  for (const r of real) P([`${r.key} (${r.J} x ${r.T})`.padEnd(16), ...RIDS.slice(1).map((c) => { const x = r.c[c]; return `${x.v.toFixed(2)} [${x.lo.toFixed(2)}, ${x.hi.toFixed(2)}] ${x.wins}/${x.years}`.padEnd(30); })].join(' | '));
  realSets();
  P('\nTHE PROTOCOL\'S RULE');
  for (const c of ['n4', 'vol']) {
    const x = `${c} - mq`, s1 = st.filter((r) => r.id === c), e = T(x, blk('E')), o = T(x, blk('ABCD')), far = rows.filter((r) => r.p.block !== 'F' && 100 * (r.d[x].m - 2 * r.d[x].se) / r.f > 5), sc = real.map((r) => r.c[c]), up = sc.filter((v) => v.v > 0).length, dn = sc.filter((v) => v.v < 0).length, veto = real.filter((r) => r.c[c].lo > 0);
    const ok = [s1.every((r) => r.dz <= 1e-6 && r.dr <= 1e-6 && (r.a > 0.2 || r.dm <= 0.1) && (r.a !== 1e-6 || r.dm <= 1e-3)), e.better > e.worse && e.mean < 0, o.mean <= 1, far.length === 0, veto.length === 0 && up <= dn], w = (i) => (ok[i] ? 'holds' : 'FAILS');
    P(`${c}: (0) ${w(0)}; (1) ${w(1)} (E better ${e.better}, worse ${e.worse}, mean ${e.mean.toFixed(2)}); (2) ${w(2)} (A to D mean ${o.mean.toFixed(2)}); (3) ${w(3)} (${far.length} worlds: ${far.map((r) => nameOf(r.p)).join('; ') || 'none'}); (4) ${w(4)} (vetoed by ${veto.map((r) => r.key).join(', ') || 'none'}; worse in ${up}, better in ${dn}). ${ok.every(Boolean) ? 'PASSES' : 'DOES NOT PASS'}`);
  }
});
