// The studies' library: `const L = require('./lib.js')` is the one import a study needs. Guide: studies/ENGINE.md.
// The numbers come from the app's own files (L.E = app/engine.js, L.DataSets = app/data-sets.js), so a study and the page fit alike.
//
//   data    { X, w }: ratio X[j][t] and volume w[j][t] of unit j in period t, simulated or real. RULE for empty cells, here and in
//           every fit: w = 0 means "not observed", whatever number X holds (not NaN: write 0); a unit with no observed period gets the portfolio level
//           (Engine.onObserved), one with a single period the pooled noise variance (Engine.requireYears).
//   worlds  grid, regimes; Engine.makeWorld and draw
//   real    csv(file) rows of studies/data/<file>, table(rows, …) → data; cas(...) the Schedule P triangles, casLinks, casLatest
//   fits    fit(name): a fixed name from Engine.FITS ('BS/1', 'corrBS/3', ...) → data → { rates, z, mu, ... }
//   scores  meanSE, paired, sig, pm; msd(a, b, w); LOSS.se, LOSS.pd; relative(s, ref, base); quantile, interval; tally
//   runner  study(meta, main) prints the reference line; args; mapWorlds (parallel); holdOut (years); resample, bootstrap (units)
'use strict';
const fs = require('node:fs'), os = require('node:os'), path = require('node:path'), crypto = require('node:crypto');
const { execFileSync } = require('node:child_process');
const { Worker, isMainThread, parentPort, workerData } = require('node:worker_threads');
const E = require('../../app/engine.js'), DataSets = require('../../app/data-sets.js');

// ---------------------------------------------------------------- arithmetic
const sum = (a) => a.reduce((s, x) => s + x, 0);
const range = (n) => Array.from({ length: n }, (_, i) => i);
const dot = (a, b) => a.reduce((s, x, i) => s + x * b[i], 0);
const matVec = (A, x) => A.map((r) => dot(r, x));
/** Weighted mean of x (0 if there is no weight). */
const wmean = (x, w) => { const W = sum(w); return W > 0 ? dot(x, w) / W : 0; };

// ---------------------------------------------------------------- worlds
/** Every combination of the axes' values (a full factorial design). */
function grid(axes) {
  return Object.entries(axes).reduce((acc, [k, vals]) => acc.flatMap((o) => vals.map((v) => Object.assign({}, o, { [k]: v }))), [{}]);
}
/**
 * The credibility regimes every engine study should report (z of the floor): 'app' (volume 500: z ≈ 0.2–0.9, the app default),
 * 'thesis' (volume 4400: z ≈ 0.7–1.0, the regime of the thesis's expert-judgement study, §4 Table 4.1); 'thesisShape' adds that
 * table's shape: volumes nearly equal (wⱼ sd 1%) and σⱼ² spread like lognormal(16, √2) (noiseSpread 2: σⱼ² × 1/16–16).
 */
const regimes = { app: { volume: 500 }, thesis: { volume: 4400 }, thesisShape: { volume: 4400, spread: 0.05, noiseSpread: 2 } };

// ---------------------------------------------------------------- real data (files under studies/data/)
const files = new Map();   // file → hash of what was read, for the reference line
function read(file) {
  const text = fs.readFileSync(path.join(__dirname, '../data', file), 'utf8');
  files.set(file, crypto.createHash('sha256').update(text).digest('hex').slice(0, 8));
  return text;
}
/** Rows of a CSV with a header line as objects; `#` lines are comments. A field is a number if it is written
 *  as a plain decimal without leading zeros (codes stay text). Quoted fields with commas are refused. */
function csv(file) {
  const [head, ...rows] = read(file).split(/\r?\n/).filter((l) => l && !l.startsWith('#')).map((l) => l.split(','));
  const val = (s) => (/^-?(0|[1-9]\d*)?(\.\d*)?(e[-+]?\d+)?$/i.test(s) && /\d/.test(s) && Number.isFinite(+s) ? +s : s);
  const odd = rows.findIndex((r) => r.length !== head.length);
  if (odd >= 0) throw new Error(`${file}: data row ${odd + 1} has ${rows[odd].length} fields, the header ${head.length}`);
  return rows.map((r) => Object.fromEntries(head.map((h, i) => [h, val(r[i])])));
}
/**
 * Rows → data, one row per unit and one column per period, in order: table(rows, { unit: 'fips', period: 'year', w: (r) => r.policies,
 * x: (r) => r.paid / r.policies }). Rows of the same cell are pooled (volume-weighted); a cell without volume is not observed.
 */
function table(rows, { unit, period, w, x }) {
  const key = (k) => [...new Set(rows.map((r) => r[k]))].sort((a, b) => (a < b ? -1 : a > b ? 1 : 0)), units = key(unit), periods = key(period);
  const d = { X: units.map(() => periods.map(() => 0)), w: units.map(() => periods.map(() => 0)), units, periods };
  const U = new Map(units.map((u, j) => [u, j])), P = new Map(periods.map((u, t) => [u, t]));
  for (const r of rows) {
    const v = w(r), j = U.get(r[unit]), t = P.get(r[period]);
    if (v > 0) { d.X[j][t] = (d.w[j][t] * d.X[j][t] + v * x(r)) / (d.w[j][t] + v); d.w[j][t] += v; }
  }
  return d;
}

/**
 * CAS Schedule P by development year: ratios X[a][j][s] = cumulative paid (or incurred) / premium and volumes w[a][j][s] = premium
 * in $M of company j, accident year s, at lag a = 1…T. Cells with a premium under `floor` $M or a negative amount are not observed (w = 0).
 */
function cas({ file = 'cas-wkcomp-lags.csv', measure = 'paid', floor = 0.1 } = {}) {
  const ds = DataSets.casParse(read(file)), T = ds.S, blank = () => range(T + 1).map(() => ds.companies.map(() => Array(T).fill(0)));
  const X = blank(), w = blank();
  ds.companies.forEach((c, j) => c[measure].forEach((row, s) => row.forEach((v, a) => {
    if (c.prem[s] / 1000 >= floor && v >= 0) { w[a + 1][j][s] = c.prem[s] / 1000; X[a + 1][j][s] = v / c.prem[s]; }
  })));
  return { X, w, T, J: ds.companies.length, ay0: ds.ay0 };
}
/** Volume-weighted link ratios of the companies in `list` (repeats count again), from the latest triangle; returns F[a], lag a to lag T. */
function casLinks(d, list) {
  const { X, w, T } = d, F = Array(T + 2).fill(1);
  for (let a = T - 1; a >= 1; a--) {
    let n = 0, m = 0;
    for (const j of list) for (let s = 0; s <= T - 1 - a; s++) if (w[a][j][s] > 0 && w[a + 1][j][s] > 0) { n += w[a][j][s] * X[a + 1][j][s]; m += w[a][j][s] * X[a][j][s]; }
    F[a] = F[a + 1] * (n / m);
  }
  return F;
}
/** The latest diagonal of the companies in `list`, developed by F: { X, w, p, list }, p[s] = 1/F the share of year s paid so far. */
function casLatest(d, list, F) {
  const S = range(d.T), lag = (s) => d.T - s;
  return { list, p: S.map((s) => 1 / F[lag(s)]), w: list.map((j) => S.map((s) => d.w[lag(s)][j][s])), X: list.map((j) => S.map((s) => d.X[lag(s)][j][s] * F[lag(s)])) };
}
/** The same data with the periods where keep(t) is false set to "not observed". */
const keepYears = (d, keep) => Object.assign({}, d, { X: d.X.map((r) => r.map((x, t) => (keep(t) ? x : 0))), w: d.w.map((r) => r.map((x, t) => (keep(t) ? x : 0))) });

// ---------------------------------------------------------------- fits
/** The fit of that fixed name (Engine.FITS). */
function fit(name) {
  if (!E.FITS[name]) throw new Error(`no fit "${name}"; there are ${Object.keys(E.FITS).join(', ')}`);
  return E.FITS[name];
}
/** Quasi-Poisson regression with log link of y on the design rows (first column 1); returns the coefficients. */
function quasiPoisson(rows, y) {
  const q = rows[0].length, b = Array(q).fill(0);
  b[0] = Math.log(sum(y) / y.length);
  for (let it = 0; it < 60; it++) {
    const g = Array(q).fill(0), H = range(q).map(() => Array(q).fill(0));
    rows.forEach((r, i) => { const mu = Math.exp(dot(b, r)); for (let a = 0; a < q; a++) { g[a] += (y[i] - mu) * r[a]; for (let c = 0; c < q; c++) H[a][c] += mu * r[a] * r[c]; } });
    const d = E.solve(H, g);
    d.forEach((x, a) => { b[a] += x; });
    if (sum(d.map(Math.abs)) < 1e-12) break;
  }
  return b;
}

// ---------------------------------------------------------------- scores
/** Mean and its standard error. */
function meanSE(x) {
  const n = x.length, m = sum(x) / n, v = sum(x.map((y) => (y - m) ** 2)) / (n - 1);
  return { m, se: Math.sqrt(v / n), n };
}
/**
 * Mean squared difference of two fits' rates, S = Σ w (a − b)² / Σ w (w: the weights of the errors it stands beside, e.g.
 * data.w.map(sum) for E.weightedSE, or the held-out year's volumes). With M0, M1 the two squared errors in the same weights, the
 * plain average of the rates has error (M0 + M1)/2 − S/4: no worse than both iff |M0 − M1| ≤ S/2 (Finding 147). Squared error only.
 */
const msd = (a, b, w) => wmean(a.map((x, i) => (x - b[i]) ** 2), w);
/** Mean of a − b over the same draws, with its Monte Carlo SE (common random numbers). */
const paired = (a, b) => meanSE(a.map((x, i) => x - b[i]));
/** "m ± 2SE" scaled (e.g. to % of a floor). */
const pm = (r, scale) => `${(r.m * (scale || 1)).toFixed(1)} ± ${(2 * r.se * (scale || 1)).toFixed(1)}`;
/** +1 / −1 / 0: a paired difference beyond 2 SE, and beyond tol (float noise between identical fits, ~1e−16, is no win). */
const sig = (d, tol) => (Math.abs(d.m) <= (tol || 0) ? 0 : d.m - 2 * d.se > 0 ? 1 : d.m + 2 * d.se < 0 ? -1 : 0);
/** Paired differences over worlds, each { d: paired(...), f: its floor }: how often worse / better, and mean and range in % of the floor. */
function tally(xs) {
  const s = xs.map(({ d, f }) => sig(d, 1e-9 * f)), pts = xs.map(({ d, f }) => 100 * d.m / f);
  return { worse: s.filter((x) => x > 0).length, better: s.filter((x) => x < 0).length, even: s.filter((x) => !x).length, n: xs.length, mean: sum(pts) / pts.length, min: Math.min(...pts), max: Math.max(...pts) };
}
/** Loss of a prediction p for an outcome y: squared error, Poisson deviance (a prediction below 1e-9, negative ones too, counts as 1e-9). */
const LOSS = { se: (p, y) => (p - y) ** 2, pd: (p, y) => { const q = Math.max(p, 1e-9); return 2 * ((y > 0 ? y * Math.log(y / q) : 0) - (y - q)); } };
/** Total of s in % of the total of ref, and the SE of its difference to `base`, the entries (held-out years) as replicates. */
function relative(s, ref, base) {
  const p = sum(ref) / 100;
  return { v: sum(s) / p, se: s.length * paired(s, base).se / p };
}
/** The p-quantile of the finite values: the element at rank ⌊p·n⌋ (no interpolation). */
const quantile = (a, p) => { const x = a.filter(Number.isFinite).sort((u, v) => u - v); return x[Math.min(x.length - 1, Math.floor(p * x.length))]; };
/** Median and 95% percentile interval. */
const interval = (a) => ({ mid: quantile(a, 0.5), lo: quantile(a, 0.025), hi: quantile(a, 0.975) });

// ---------------------------------------------------------------- runner
/** Held-out years of 0…T−1: { held, fit: the years fitted on }. window 0: all others; k: the k years before (rolling origin). */
const holdOut = (T, window) => range(T).slice(window || 0).map((h) => ({ held: h, fit: range(T).filter((t) => (window ? t >= h - window && t < h : t !== h)) }));
/** As many draws from `list` as it is long, with replacement. */
const resample = (list, r) => list.map(() => list[Math.floor(r() * list.length)]);
/** fn(a resample of the units) B times, from its own seed. */
function bootstrap(units, B, seed, fn) { const r = E.rng(seed); return range(B).map(() => fn(resample(units, r))); }

/**
 * The command line: draws N (first number, default the given N or 400), --jobs=k (default: all cores),
 * --only=a,b (fit ids to run; empty = all).
 */
function args(defaults) {
  const a = process.argv.slice(2), num = a.find((x) => /^\d+$/.test(x));
  const opt = (k) => { const x = a.find((y) => y.startsWith(`--${k}=`)); return x ? x.slice(k.length + 3) : null; };
  const only = opt('only');
  return { N: num ? +num : (defaults && defaults.N) || 400, jobs: Math.max(1, +(opt('jobs') || os.cpus().length)), only: only ? only.split(',') : null };
}

/**
 * fn(world, index) for every world, on a pool of `jobs` worker threads (each runs `file`, the study itself; heaviest first by the
 * optional cost(world)); resolves to the results in order. fn must be deterministic per world (its own seed) and return plain
 * data. In a worker the promise never resolves, so the study's printing runs only in the main thread.
 */
function mapWorlds(file, worlds, fn, jobs, cost) {
  if (!isMainThread) {
    // a pool worker: compute the worlds the main thread sends, one at a time, until it sends null
    if (workerData && workerData.__mapWorlds) parentPort.on('message', (i) => { if (i === null) parentPort.close(); else parentPort.postMessage({ i, r: fn(worlds[i], i) }); });
    return new Promise(() => {});
  }
  const n = Math.min(jobs || 1, worlds.length);
  if (n <= 1) return Promise.resolve(worlds.map(fn));
  // heaviest first: a slow world started last would leave the other cores idle
  const order = range(worlds.length);
  if (cost) order.sort((a, b) => cost(worlds[b]) - cost(worlds[a]));
  const out = new Array(worlds.length);
  let nextI = 0, left = worlds.length;
  return new Promise((resolve, reject) => {
    for (let k = 0; k < n; k++) {
      const w = new Worker(file, { workerData: { __mapWorlds: true }, argv: process.argv.slice(2) });
      const feed = () => w.postMessage(nextI < worlds.length ? order[nextI++] : null);
      w.on('message', ({ i, r }) => { out[i] = r; if (--left === 0) resolve(out); feed(); });
      w.on('error', reject);
      feed();
    }
  });
}

/** The engine's commit: STUDY_COMMIT (set by scripts/studies.py), else git's, with "+" if the code a study runs has uncommitted changes. */
function engineCommit() {
  if (process.env.STUDY_COMMIT) return process.env.STUDY_COMMIT;
  const git = (...a) => execFileSync('git', ['-C', __dirname, ...a], { encoding: 'utf8', stdio: ['ignore', 'pipe', 'ignore'] }).trim();
  try {
    const root = path.join(__dirname, '../..'), loaded = Object.keys(require.cache).filter((f) => f.startsWith(root + path.sep));   // every file of the repo this run has loaded
    return git('rev-parse', '--short=7', 'HEAD') + (git('status', '--porcelain', '--', ...loaded) ? '+' : '');
  } catch (e) { return 'unknown'; }
}
/**
 * Run a study and end its output with the reference line, "Reference: S230, seed 2026, engine 968798e, args [400], data x.csv 1a2b3c4d":
 * enough to rerun it (scripts/studies.py rerun S230). meta: { S, seed }. --jobs is left out of the arguments (it does not change a number).
 */
async function study(meta, main) {
  await main();
  if (!isMainThread) return;
  const a = process.argv.slice(2).filter((x) => !x.startsWith('--jobs='));
  console.log(`Reference: ${meta.S}, seed ${[].concat(meta.seed).join(' and ')}, engine ${engineCommit()}${a.length ? `, args ${a.join(' ')}` : ''}${[...files].map(([f, h]) => `, data ${f} ${h}`).join('')}`);
}

module.exports = { E, DataSets, sum, range, dot, matVec, wmean, grid, regimes, read, csv, table, cas, casLinks, casLatest, keepYears, fit, quasiPoisson,
  meanSE, paired, pm, sig, msd, tally, LOSS, relative, quantile, interval, holdOut, resample, bootstrap, args, mapWorlds, study, isMainThread };
