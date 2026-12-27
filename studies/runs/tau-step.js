// S254. Question: should the default fit (corrBS/3) estimate τ² in another way? Its one MINQUE step weighs each cohort by its own fitted (pulled) noise variance. Finding 202 proves,
// in an example, that this can turn a gain into a loss, and S253 (exploration) saw the default 41 to 56 % worse than Bühlmann–Straub with few claims, rare very large ones and many cohorts.
//
// PROTOCOL (written 2026-12-27 by the chat "Next work priorities", committed and pushed before any run that shows a comparison).
//   FITS, the same pulled noise variances and the same ρ̂ in all three; only τ̂² differs:
//     mq   corrBS/3, today's default: one MINQUE step from eq. (39), weights from the pulled variances;
//     e39  corrBS/2: eq. (39)'s τ̂², cut at 0 (the default until S167);
//     pw   the candidate: one MINQUE step from eq. (39), weights from a table with the POOLED noise variance for every cohort (same ρ̂), noise correction with the pulled table; cut at 0.
//     For scale only: BS/1, tk (the same fit with the true τ²), and the floor (true parameters: best blend; in block B the best linear rule on the own means).
//   WORLDS (332). Every world has its own seed.
//     A (156)  S167's grid, fresh draws: J = 8; app / thesis volumes x volume spread 1, 2 x T 3, 5, 10 x normal, gamma, Lomax(3) noise x σⱼ spread 0, 2 x ρ 0, 0.3; and 12 with unequal histories. 1000 draws.
//     B (144)  claims, no correlation: J = 10, 30, 100, 300 x T 4, 9 x 1, 4, 12 expected claims a year for a cohort of mean size x three claim-size laws x one kind of cohort or two.
//              Laws: light = lognormal(sd 1); rare = one claim in 50 is 20 times the usual; capped = Pareto(2) from 1, capped at 1000. Two kinds: in every second cohort claims come four at a time,
//              equal in size, so its noise per unit of volume is 4 times as large. Volumes lognormal(sd 1), new in each draw, years x U(0.7, 1.3); level gamma, mean 1, variance 0.25. 2000, 800, 250, 80 draws.
//     C (24)   correlated, more cohorts: J = 30, app / thesis x σⱼ spread 0, 1, 2 x ρ 0, 0.5 x T 4, 8, gamma noise. 500 draws.
//     D (8)    thesisShape (S229's worlds, fresh draws): J = 8, ρ 0, 0.3, 0.6, 0.9 x T 5, 10. 1000 draws.
//   PRIMARY SCORE: volume-weighted squared error of the rates against the true levels. PRIMARY COMPARISONS: pw − mq and e39 − mq, paired, in % of the floor's error ("points"), ± 2 SE.
//     "Worse / better in a world" = beyond 2 SE. Two candidates are compared with one baseline; no correction for that, so a narrow pass is weak.
//   REAL DATA, held out: S237's ten tables (121 workers' compensation classes; three CAS lines; Belgian motor, provinces and cells, claims and loss; Florida flood counties, claims and paid) and its design: each year from the
//     third on is predicted from all years before it. Rates scaled to the held-out year's total (primary) and as they are (secondary). Volume-weighted squared error over the year's squared level, summed over years;
//     candidate − mq in % of mq's, 95 % interval from 2000 resamples of units (rates not refitted; says nothing about other years). The outcome's own noise is in every error, so per cents look small.
//     These tables were all used before (S86–S91, S124, S126–S131, S215, S216, S237), so they can veto a candidate, not confirm it. The ten are not independent (same units with two measures, same years).
//     Left out: the US corn yields (not in the repo; S-entries on rma-corn: there MINQUE's default was already seen far worse than eq. (39), with a year effect shared by all counties) and pg15 (two years only).
//   RULE, for each candidate on its own. It passes if all hold; otherwise the default stays:
//     (1) B: better in more worlds than worse, and the mean difference below 0.
//     (2) MINQUE's home ground, A and D together: mean difference at most +1 point.
//     (3) no world of A, B, C or D where it is worse by more than 5 points even at the lower end of the 2 SE interval.
//     (4) real data, primary: no table with the whole interval above 0, and not worse (point estimate) in more tables than better.
//     The limits 1 and 5 are conventions (5 is S231's). No rule is changed after the run. If both pass, the one with the lower mean over B is put forward.
//   A pass is not a change of the default: that is the owner's decision, after the `sceptic` agent, and under a new name (corrBS/4).
//   EXPECTED: e39 fails (2): S167 found it 5.4 points worse on A's grid. So the real question is whether pw keeps MINQUE's gain there and loses the weak spot in B.
//   AGAINST pw: (2) or (3) fails (the gain in A comes from the very weights pw gives up); or B shows no gain, so that S253 was special to its worlds.
//   ALREADY SEEN: S167 (mq against e39 on A's grid, other draws), S229 (D's worlds), S231, S232, S253 (all three fits in 32 other claim worlds; pw was thought of there, after the results). S237 has mq and BS/1 on the
//     real tables; pw has never been run on real data or with correlation. No candidate was tried and dropped for this study.
//   FAILURES: a draw where any fit throws or gives a rate that is not finite is left out for all; failures are counted per fit and printed. A world that loses over 5 % of its draws is marked "!".
//     If a candidate fails in more draws than mq in total, say so beside the verdict.
//   SECONDARY (described, no verdict): plain mean over cohorts instead of volume weights; mean τ̂²/τ²; share of draws with τ̂² = 0; mean volume-weighted (rate − level); BS/1 and tk; B by J, claims, law, kinds, T.
//   Anything else looked at after the run is post hoc and is logged as such.
// TESTED BEFORE THE COMMIT: `selftest` (formulas, finiteness, speed; prints no error of any fit), and the report twice with 12 and 3 draws in A, every digit and minus sign masked, the unmasked text deleted unread.
//   The first of these crashed in the real-data table (median of no numbers) and that line was fixed. Masking leaves the NUMBER of digits visible: with 12 draws, B showed pw better in a two-digit and worse in a one-digit
//   number of worlds. Question, fits, worlds, scores and rule were written before that and not changed after it.
// Run: python3 scripts/studies.py save tau-step.js   (node studies/runs/tau-step.js [draws in A, default 1000; the others in proportion] [--jobs=k]; `selftest`)
'use strict';
const L = require('./lib.js'), { E, sum, range } = L, { N, jobs } = L.args({ N: 1000 }), SEED = 254, SELF = process.argv.includes('selftest');
const IDS = ['mq', 'pw', 'e39', 'BS', 'tk', 'floor'], CAND = ['pw', 'e39'];

// ---------------------------------------------------------------- the candidate's τ̂²
function tauPW(data, opts) {
  const p = E.vcEstimate(data, { vcW: 'kappa', tau: 'thesis', ...opts }), { m, wt, S, rho, pooled, Sig, t2 } = p, J = m.length;
  const K = S.map((r, i) => r.map((x, j) => (i === j ? pooled / wt[i] + t2 : rho * pooled * x / (wt[i] * wt[j]))));
  const [k1, ...Ki] = E.solveMany(K, [m.map(() => 1), ...m.map((_, j) => m.map((_, i) => (i === j ? 1 : 0)))]), d = sum(k1);
  const R = Ki.map((c, i) => Float64Array.from(c, (x, j) => x - k1[i] * k1[j] / d));   // symmetric
  let q = 0, tr = 0, trS = 0;
  for (let i = 0; i < J; i++) {
    let r = 0; for (let k = 0; k < J; k++) r += R[i][k] * m[k]; q += r * r;
    for (let j = 0; j <= i; j++) {
      if (j < i && rho === 0) continue;   // the table is diagonal
      let a = 0; for (let k = 0; k < J; k++) a += R[i][k] * R[j][k];
      if (i === j) { tr += a; trS += a * Sig[i][i]; } else trS += 2 * a * Sig[i][j];
    }
  }
  return Math.max((q - trS) / tr, 0);
}
const K3 = { vcW: 'kappa', tau: 'minque' }, FIT = {
  mq: L.fit('corrBS/3'), e39: L.fit('corrBS/2'), BS: L.fit('BS/1'),
  pw: (d) => E.onObserved ? E.onObserved(d, (x) => E.fitVC(x, { ...K3, tau: tauPW(x) })) : E.fitVC(d, { ...K3, tau: tauPW(d) }),
};

// ---------------------------------------------------------------- worlds
const noises = { normal: { normal: true }, gamma: {}, lomax: { lomax: 3 } }, LAWS = {
  light: { x: (r) => Math.exp(r.normal()), m1: Math.exp(0.5), m2: Math.exp(2) },
  rare: { x: (r) => (r() < 0.02 ? 20 : 1), m1: 0.98 + 0.4, m2: 0.98 + 8 },
  capped: { x: (r) => Math.min(1 / Math.sqrt(1 - r()), 1000), m1: 2 - 1 / 1000, m2: 1 + 2 * Math.log(1000) },
}, DRAWS = { 10: 2000, 30: 800, 100: 250, 300: 80 }, TAU2 = 0.25;
const worlds = [
  ...L.grid({ regime: ['app', 'thesis'], spread: [1, 2], T: [3, 5, 10], noise: Object.keys(noises), noiseSpread: [0, 2], rho: [0, 0.3] }).map((p) => ({ block: 'A', J: 8, n: 1000, ...p })),
  ...L.grid({ regime: ['app'], spread: [1, 2], T: [8], noise: Object.keys(noises), noiseSpread: [0, 2], rho: [0] }).map((p) => ({ block: 'A', J: 8, n: 1000, minT: 3, ...p })),
  ...L.grid({ J: [10, 30, 100, 300], T: [4, 9], lam: [1, 4, 12], law: Object.keys(LAWS), kinds: [1, 2] }).map((p) => ({ block: 'B', n: DRAWS[p.J], ...p })),
  ...L.grid({ regime: ['app', 'thesis'], noiseSpread: [0, 1, 2], rho: [0, 0.5], T: [4, 8] }).map((p) => ({ block: 'C', J: 30, n: 500, noise: 'gamma', ...p })),
  ...L.grid({ regime: ['thesisShape'], rho: [0, 0.3, 0.6, 0.9], T: [5, 10] }).map((p) => ({ block: 'D', J: 8, n: 1000, noise: 'gamma', ...p })),
];
const nameOf = (w) => (w.block === 'B' ? `B J=${w.J} T=${w.T} claims ${w.lam} ${w.law} kinds ${w.kinds}` : `${w.block} ${w.regime} J=${w.J} T=${w.T}${w.minT ? '/3' : ''} ${w.noise} vol ${w.spread ?? '-'} σ ${w.noiseSpread ?? 2} ρ ${w.rho}`);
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
function maker(p) {   // → { next(): { data, levels }, floor(draw): rates of the best rule, tau2 }
  const r = E.rng(seedOf(nameOf(p)));
  if (p.block === 'B') return { next: () => claims(p, r), tau2: TAU2, floor: (d) => {
    const m = E.cohortMeans(d.data).m, k = d.noise.map((v) => 1 / (TAU2 + v)), mu = L.wmean(m, k); return m.map((x, j) => mu + TAU2 * k[j] * (x - mu));
  } };
  const q = { J: p.J, T: p.T, rho: p.rho, ...(p.minT ? { minT: p.minT } : {}), ...(p.spread ? { spread: p.spread } : {}), ...(p.noiseSpread !== undefined ? { noiseSpread: p.noiseSpread } : {}) };
  const reg = { ...L.regimes[p.regime] }, world = E.makeWorld({ ...reg, ...q, ...noises[p.noise] }), best = E.floorBlend(world);
  return { next: () => E.draw(world, r), tau2: world.truth.tau2, floor: (d) => best.apply(d.data).rates };
}

function runWorld(p) {
  const M = maker(p), n = Math.max(3, Math.round(p.n * N / 1000)), s = {}, plain = {}, low = {}, t = {}, zero = {}, fail = {};
  for (const id of IDS) { s[id] = []; plain[id] = []; low[id] = 0; t[id] = 0; zero[id] = 0; fail[id] = 0; }
  let k = 0;
  for (let i = 0; i < n; i++) {
    const d = M.next(), got = {}; let ok = true;
    for (const id of IDS) {
      try {
        got[id] = id === 'floor' ? { rates: M.floor(d) } : id === 'tk' ? E.fitVC(d.data, { ...K3, tau: M.tau2 }) : FIT[id](d.data);
        if (!got[id].rates.every(Number.isFinite)) throw new Error('not finite');
      } catch (e) { fail[id]++; ok = false; }
    }
    if (!ok) continue;
    k++;
    const W = d.data.w.map(sum), tot = sum(W);
    for (const id of IDS) {
      const e = got[id].rates.map((x, j) => x - d.levels[j]);
      s[id].push(E.weightedSE(d.data, got[id].rates, d.levels)); plain[id].push(sum(e.map((x) => x * x)) / e.length); low[id] += L.dot(W, e) / tot;
      if (id !== 'floor') { t[id] += got[id].tau2 / M.tau2; if (!(got[id].tau2 > 0)) zero[id]++; }
    }
  }
  const f = L.meanSE(s.floor).m, fp = L.meanSE(plain.floor).m, each = (o) => Object.fromEntries(IDS.map((id) => [id, o[id] / k]));
  return { p, n, k, fail, f, fp, rel: Object.fromEntries(IDS.map((id) => [id, 100 * L.meanSE(s[id]).m / f])), low: each(low), t: each(t), zero: each(zero),
    d: Object.fromEntries(CAND.map((c) => [c, L.paired(s[c], s.mq)])), dp: Object.fromEntries(CAND.map((c) => [c, L.paired(plain[c], plain.mq)])) };
}

// ---------------------------------------------------------------- real data (S237's tables and design)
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
function runReal(d) {
  const T = d.X[0].length, J = d.X.length, ids = ['mq', 'pw', 'e39', 'BS'], e = { scaled: {}, raw: {} }, tau = {};
  for (const id of ids) { e.scaled[id] = []; e.raw[id] = []; tau[id] = []; }
  for (let t = 2; t < T; t++) {
    const tr = { X: d.X.map((r) => r.slice(0, t)), w: d.w.map((r) => r.slice(0, t)) }, w = d.w.map((r) => r[t]), x = d.X.map((r) => r[t]), lx = L.wmean(x, w);
    for (const id of ids) {
      const g = FIT[id](tr); if (!g.rates.every(Number.isFinite)) throw new Error(`${d.key}: ${id} not finite in year ${t}`);
      const c = lx / L.wmean(g.rates, w), err = (h) => g.rates.map((v, j) => w[j] * (h * v - x[j]) ** 2 / (sum(w) * lx * lx));
      e.scaled[id].push(err(c)); e.raw[id].push(err(1)); tau[id].push(g.tau2);
    }
  }
  const cmp = (E1, c) => {
    const a = range(J).map((j) => sum(E1[c].map((y) => y[j]))), b = range(J).map((j) => sum(E1.mq.map((y) => y[j])));
    const iv = L.interval(L.bootstrap(range(J), 2000, SEED, (js) => 100 * (sum(js.map((j) => a[j])) / sum(js.map((j) => b[j])) - 1))), wins = E1[c].filter((y, i) => sum(y) < sum(E1.mq[i]) - 1e-12).length;
    return { v: 100 * (sum(a) / sum(b) - 1), lo: iv.lo, hi: iv.hi, wins, years: T - 2 };
  };
  const med = (a) => L.quantile(a, 0.5);
  return { key: d.key, J, T, scaled: Object.fromEntries(['pw', 'e39', 'BS'].map((c) => [c, cmp(e.scaled, c)])), raw: Object.fromEntries(['pw', 'e39', 'BS'].map((c) => [c, cmp(e.raw, c)])), tr: CAND.map((c) => med(tau[c].map((v, i) => v / tau.mq[i]))), zero: tau.mq.filter((v) => !(v > 0)).length };
}

// ---------------------------------------------------------------- self-test: no error of any fit is printed
function selftest() {
  const near = (a, b) => Math.abs(a - b) <= 1e-8 * (Math.abs(a) + Math.abs(b) + 1e-12); let bad = 0;
  const check = (what, ok) => { if (!ok) bad++; console.log(`${ok ? 'ok  ' : 'FAIL'} ${what}`); };
  const some = (b, k) => worlds.filter((w) => w.block === b)[k];
  for (const p of [some('A', 0), some('A', 140), some('B', 0), some('B', 40), some('C', 23), some('D', 7)]) {
    const d = maker(p).next().data;
    // with one pooled variance for all cohorts the candidate's weights are MINQUE's own, so the two must agree
    check(`pooled case: candidate = MINQUE step, ${nameOf(p)}`, near(tauPW(d, { pooled: true }), Math.max(E.vcEstimate(d, { pooled: true, tau: 'minque' }).t2, 0)));
  }
  for (const law of Object.keys(LAWS)) {
    const r = E.rng(1), x = range(4e5).map(() => LAWS[law].x(r)), m = sum(x) / x.length, m2 = sum(x.map((v) => v * v)) / x.length; console.log(`     ${law}: E X ${m.toFixed(3)} (${LAWS[law].m1.toFixed(3)}), E X² ${m2.toFixed(2)} (${LAWS[law].m2.toFixed(2)})`);
  }
  for (const kinds of [1, 2]) {   // moments of the claims generator: mean, level variance and stated noise
    const r = E.rng(2), a = { m: 0, v: 0, u: 0, l: 0, n: 0 }; for (let i = 0; i < 300; i++) { const d = claims({ J: 100, T: 4, lam: 4, law: 'light', kinds }, r), m = E.cohortMeans(d.data).m; m.forEach((y, j) => { a.m += y; a.v += (y - d.levels[j]) ** 2 / d.noise[j]; a.l += (d.levels[j] - 1) ** 2; a.n++; }); }
    console.log(`     claims, kinds ${kinds}: mean ${(a.m / a.n).toFixed(3)} (1), noise over stated ${(a.v / a.n).toFixed(3)} (1), level variance ${(a.l / a.n).toFixed(3)} (${TAU2})`);
  }
  check('names are unique, so seeds differ', new Set(worlds.map((w) => seedOf(nameOf(w)))).size === worlds.length);
  console.log('     worlds: ' + ['A', 'B', 'C', 'D'].map((b) => `${b} ${worlds.filter((w) => w.block === b).length}`).join(', '));
  for (const p of [some('A', 143), some('A', 155), some('B', 0), some('B', 71), some('B', 107), some('B', 143), some('C', 0), some('D', 0)]) {
    const t0 = Date.now(), M = maker(p), bads = {}; const n = p.J >= 100 ? 2 : 20;
    for (let i = 0; i < n; i++) { const d = M.next(); for (const id of [...Object.keys(FIT), 'floor']) { let ok = true; try { ok = (id === 'floor' ? M.floor(d) : FIT[id](d.data).rates).every(Number.isFinite); } catch (e) { ok = false; } if (!ok) bads[id] = (bads[id] || 0) + 1; } }
    console.log(`     ${nameOf(p)}: ${((Date.now() - t0) / n).toFixed(1)} ms a draw, not finite ${JSON.stringify(bads)} of ${n}`);
  }
  for (const d of realSets()) { const t0 = Date.now(), tr = { X: d.X.map((r) => r.slice(0, 2)), w: d.w.map((r) => r.slice(0, 2)) }; const ok = Object.keys(FIT).every((id) => FIT[id](tr).rates.every(Number.isFinite)); check(`${d.key}: ${d.X.length} units, ${d.X[0].length} years, ${d.dropped} dropped; finite on two years (${Date.now() - t0} ms)`, ok); }
  console.log(bad ? `${bad} FAILED` : 'all checks passed');
}

// ---------------------------------------------------------------- report
const pts = (r, c, o = 'd', f = 'f') => L.pm(r[o][c], 100 / r[f]).padEnd(14), line = (t) => `worse in ${t.worse}, better in ${t.better}, even in ${t.even} of ${t.n}; mean ${t.mean.toFixed(2)}, range ${t.min.toFixed(1)} to ${t.max.toFixed(1)}`;
if (SELF) { if (L.isMainThread) selftest(); } else L.study({ S: 'S254', seed: SEED }, async () => {
  const rows = await L.mapWorlds(__filename, worlds, runWorld, jobs, (w) => w.n * w.T * w.J * (w.J > 50 ? w.J * w.J / 2500 : 1)), P = console.log;
  P(`${N} draws in A, others in proportion. Error in % of the floor's; differences to mq (corrBS/3) in points ± 2 SE, negative = better than the default. t = mean τ̂²/τ², 0 = share of draws with τ̂² = 0, low = mean (rate − level).`);
  P('world | mq pw e39 BS tk | pw − mq | e39 − mq | plain mean: pw − mq | e39 − mq | t mq pw e39 | 0 mq pw e39 | low mq pw e39 BS | left out');
  for (const r of rows) P([nameOf(r.p).padEnd(48), ['mq', 'pw', 'e39', 'BS', 'tk'].map((i) => r.rel[i].toFixed(0).padStart(4)).join(' '), ...CAND.map((c) => pts(r, c)), ...CAND.map((c) => pts(r, c, 'dp', 'fp')),
    ['mq', 'pw', 'e39'].map((i) => r.t[i].toFixed(2)).join(' '), ['mq', 'pw', 'e39'].map((i) => r.zero[i].toFixed(2)).join(' '), ['mq', 'pw', 'e39', 'BS'].map((i) => r.low[i].toFixed(3)).join(' '), `${r.n - r.k}${r.n - r.k > 0.05 * r.n ? ' !' : ''}`].join(' | '));
  const T = (c, sel, o = 'd', f = 'f') => L.tally(rows.filter(sel).map((r) => ({ d: r[o][c], f: r[f] }))), blk = (b) => (r) => b.includes(r.p.block);
  P('\nSUMMARY, volume-weighted (primary)');
  for (const c of CAND) for (const b of ['A', 'B', 'C', 'D', 'AD']) P(`${c} − mq, ${b.padEnd(2)}: ${line(T(c, blk(b)))}`);
  P('\nPlain mean over cohorts (secondary)');
  for (const c of CAND) for (const b of ['A', 'B', 'C', 'D']) P(`${c} − mq, ${b}: ${line(T(c, blk(b), 'dp', 'fp'))}`);
  P('\nB and A by factor (secondary)');
  for (const [b, ks] of [['B', ['J', 'T', 'lam', 'law', 'kinds']], ['A', ['regime', 'spread', 'T', 'noise', 'noiseSpread', 'rho']]]) for (const k of ks) for (const v of [...new Set(rows.filter(blk(b)).map((r) => r.p[k]))]) for (const c of CAND) P(`${b} ${k} = ${v}, ${c} − mq: ${line(T(c, (r) => r.p.block === b && r.p[k] === v))}`);
  P('\nMean over worlds, % of the floor: ' + ['A', 'B', 'C', 'D'].map((b) => { const q = rows.filter(blk(b)); return `${b} ` + ['mq', 'pw', 'e39', 'BS', 'tk'].map((i) => `${i} ${(sum(q.map((r) => r.rel[i])) / q.length).toFixed(1)}`).join(' '); }).join(' | '));
  P('Draws a fit failed in: ' + IDS.map((i) => `${i} ${sum(rows.map((r) => r.fail[i]))}`).join(', ') + ` of ${sum(rows.map((r) => r.n))}`);

  P('\nREAL DATA, held out: difference to mq in % of its error [95 % over units], years won. τ̂²/mq\'s: median over years.');
  const real = realSets().map(runReal), rc = (x) => `${x.v.toFixed(2)} [${x.lo.toFixed(2)}, ${x.hi.toFixed(2)}] ${x.wins}/${x.years}`.padEnd(32);
  P('table | scaled to the year\'s total (primary): pw | e39 | BS | as they are: pw | e39 | BS | τ̂² pw, e39 over mq | years mq has τ̂² = 0');
  for (const r of real) P([`${r.key} (${r.J} x ${r.T})`.padEnd(16), ...['pw', 'e39', 'BS'].map((c) => rc(r.scaled[c])), ...['pw', 'e39', 'BS'].map((c) => rc(r.raw[c])), r.tr.map((v) => (v === undefined ? '-' : v.toFixed(2))).join(', '), r.zero].join(' | '));

  P('\nTHE PROTOCOL\'S RULE');
  for (const c of CAND) {
    const b = T(c, blk('B')), h = T(c, blk('AD')), far = rows.filter((r) => 100 * (r.d[c].m - 2 * r.d[c].se) / r.f > 5), sc = real.map((r) => r.scaled[c]), veto = real.filter((r) => r.scaled[c].lo > 0), up = sc.filter((x) => x.v > 0).length, dn = sc.filter((x) => x.v < 0).length;
    const ok = [b.better > b.worse && b.mean < 0, h.mean <= 1, far.length === 0, veto.length === 0 && up <= dn];
    P(`${c}: (1) ${ok[0] ? 'holds' : 'FAILS'} (B better ${b.better}, worse ${b.worse}, mean ${b.mean.toFixed(2)}); (2) ${ok[1] ? 'holds' : 'FAILS'} (A and D mean ${h.mean.toFixed(2)}); (3) ${ok[2] ? 'holds' : 'FAILS'} (${far.length} worlds: ${far.map((r) => nameOf(r.p)).join('; ') || 'none'}); (4) ${ok[3] ? 'holds' : 'FAILS'} (vetoed by ${veto.map((r) => r.key).join(', ') || 'none'}; worse in ${up}, better in ${dn}) => ${ok.every(Boolean) ? 'PASSES' : 'DOES NOT PASS'}`);
  }
});
