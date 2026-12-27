// S253 (Finding 202). EXPLORATION, no protocol: what the default's pull of the noise variances does to the rates in the whole fit as cohorts become many.
//
// Seen before this script was committed: one run of the same worlds (seed 77; J = 10, 30, 100, 300; also claims of one size) and the many-cohort limit of a simplified
// copy of the fits (400 000 cohorts, two seeds). The worlds were not chosen after a result; the comparisons are the ones that run showed. This run has fresh draws.
// `poolw` was thought of after the first run (post hoc): a hypothesis, not a proposal.
//
// Worlds: J cohorts, T years of equal volume, expected claims a year lam * lognormal (sd 1, median exp(-1/2)); level gamma, mean 1, variance 0.2; Poisson claims;
//   (lam is the mean over cohorts, the median is 0.61 lam)
//   mild: one claim in ten is 5 times the usual size; heavy: one in a hundred is 30 times. No correlation.
// Score: volume-weighted squared error of the rates against the true levels, in % of Bühlmann–Straub's (fitBS), paired, +- 1 standard error.
// Fits: pooled = one noise variance, MINQUE; default = corrBS/3; eq39 = corrBS/3 with eq. (39)'s tau2; own39 = own variances mostly (corrBS/1's weights), eq. (39);
//   poolw = corrBS/3 with one MINQUE step whose weights use the pooled variance and whose noise correction uses the pulled ones.
// t = mean fitted tau2 / true; low = mean volume-weighted (rate - level), true level 1.
// Run: node studies/runs/whole-fit-tails.js   (about a minute, four processes; WORKERS=1 for one)
const { fork } = require('child_process');
const E = require('../../app/engine.js');
const SEED = 252;
const FITS = { pooled: { pooled: true }, default: {}, eq39: { tau: 'thesis' }, own39: { vcW: 'own', tau: 'thesis' } };
const NAMES = ['bs', ...Object.keys(FITS), 'poolw'];
const LAWS = { mild: [[1, 5], [0.9, 0.1]], heavy: [[1, 30], [0.99, 0.01]] };
const sum = (a) => a.reduce((s, x) => s + x, 0), mean = (a) => sum(a) / a.length;

function rng(seed) {   // mulberry32
  let a = seed >>> 0;
  const U = () => { a = (a + 0x6D2B79F5) | 0; let t = Math.imul(a ^ (a >>> 15), 1 | a); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
  const N = () => Math.sqrt(-2 * Math.log(1 - U())) * Math.cos(2 * Math.PI * U());
  const pois = (m) => { let n = 0; for (;;) { const c = Math.min(m, 30), L = Math.exp(-c); let p = 1, k = -1; do { p *= U(); k++; } while (p > L); n += k; m -= c; if (!(m > 0)) return n; } };
  const gam = (k) => { const d = k - 1 / 3, c = 1 / Math.sqrt(9 * d); for (;;) { const x = N(), v = (1 + c * x) ** 3; if (v > 0 && Math.log(1 - U()) < 0.5 * x * x + d - d * v + d * Math.log(v)) return d * v; } };
  return { N, pois, gam };
}

function poolwTau(d) {   // diagonal model
  const p = E.vcEstimate(d, { tau: 'thesis' }), t0 = p.t2, w = p.wt, x = p.m;
  const o = w.map((v) => 1 / (t0 + p.pooled / v)), D = sum(o), m1 = sum(o.map((a, j) => a * x[j])) / D, s2 = sum(o.map((a) => a * a));
  const rr = o.map((a) => a * a - 2 * a ** 3 / D + a * a * s2 / (D * D));   // diagonal of R^2
  return Math.max((sum(o.map((a, j) => (a * (x[j] - m1)) ** 2)) - sum(rr.map((r, j) => r * p.s2[j] / w[j]))) / sum(rr), 0);
}

function cell({ J, T, lam, law, reps }) {
  const id = [J, T, lam, law].join(), R = rng([...id].reduce((h, c) => Math.imul(h ^ c.charCodeAt(0), 16777619), SEED)), [size, prob] = LAWS[law], EX = sum(size.map((x, k) => x * prob[k]));
  const err = {}, t = {}, low = {}; for (const n of NAMES) { err[n] = []; t[n] = 0; low[n] = 0; }
  let fail = 0;
  for (let r = 0; r < reps; r++) {
    const w = [], X = [], mu = [];
    for (let j = 0; j < J; j++) {
      const v = lam * Math.exp(R.N() - 0.5), q = R.gam(5) / 5;
      mu.push(q); w.push(Array(T).fill(v));
      X.push(Array.from({ length: T }, () => sum(size.map((x, k) => x * R.pois(v * q * prob[k]))) / (v * EX)));
    }
    const d = { X, w }, W = sum(w.map((a) => a[0])), got = {};
    try {   // some fits fail (mostly own39, when a cohort without claims gets noise variance 0): the portfolio is left out for all fits, counted
      got.bs = E.fitBS(d);
      for (const n in FITS) got[n] = E.fitVC(d, FITS[n]);
      got.poolw = E.fitVC(d, { tau: poolwTau(d) });
      if (NAMES.some((n) => got[n].rates.some((z) => !Number.isFinite(z)))) throw new Error('not finite');
    } catch (e) { fail++; continue; }
    for (const n of NAMES) {
      const e = got[n].rates.map((z, j) => z - mu[j]);
      err[n].push(sum(e.map((z, j) => w[j][0] * z * z)) / W); low[n] += sum(e.map((z, j) => w[j][0] * z)) / W; t[n] += got[n].tau2 / 0.2;
    }
  }
  const k = err.bs.length, b0 = mean(err.bs);
  return `${law.padEnd(5)} T=${T} claims=${String(lam).padEnd(2)} J=${String(J).padEnd(3)} n=${k}${fail ? ` (left out ${fail})` : ''}  ` + NAMES.slice(1).map((n) => {
    const df = err[n].map((x, i) => x - err.bs[i]), m = mean(df), se = Math.sqrt(mean(df.map((x) => (x - m) ** 2)) / (k - 1));
    return `${n} ${(100 * (1 + m / b0)).toFixed(0)}±${(100 * se / b0).toFixed(1)} t${(t[n] / k).toFixed(2)} low${(low[n] / k).toFixed(3)}`;
  }).join(' | ');
}

const cells = [];
for (const law of ['heavy', 'mild']) for (const T of [3, 8]) for (const lam of [2, 20]) for (const [J, reps] of [[10, 1500], [30, 500], [100, 120], [200, 40]]) cells.push({ law, T, lam, J, reps });
if (process.send) process.on('message', (i) => { if (i === null) process.exit(); process.send([i, cell(cells[i])]); });
else {
  const out = [], n = Math.min(+process.env.WORKERS || 4, cells.length);
  const order = cells.map((_, i) => i).sort((a, b) => cells[b].J - cells[a].J);
  let done = 0;
  const finish = () => { console.log(`S253 seed ${SEED}; error in % of Bühlmann–Straub's, ±1 SE\n` + out.join('\n')); };
  for (let k = 0; k < n; k++) {
    const c = fork(__filename), next = () => c.send(order.length ? order.shift() : null);
    c.on('message', ([i, s]) => { out[i] = s; if (++done === cells.length) finish(); next(); });
    next();
  }
}
