// S267 PROTOCOL, part 2 of 2 (part 1: switch-pulled-noise.py, where the question stands). Committed before the first run with output shown.
// The package's own fits, everything estimated from the same claims, unequal volumes: does the default corrBS/3 (own noise variances pulled to the pool, one
// correlation fitted, tau^2 by one MINQUE step) beat the volume average above the same border as BS/1, at portfolio sizes that occur?
// World: independent cohorts, volumes 1:10 (log-even), 5 even years. Noise of a cell: variance sigma_j^2/w; 'normal', or 'claims': gamma with shape
// proportional to volume (skewness 2.8 at the mean volume), levels gamma with skewness 1. sigma_j^2: 1 for all, or 0.5 and 1.5 alternating.
// h = tau^2/s, s the actual sd of BS's tau^2 (formula of S266), h = 1, 2, 4. J = 30 (1000 draws), 100 (500), 200 (200).
// Score (primary): price/gain = 1 + E[loss(fit) - loss(volume average)] / E[loss(average) - loss(best rule, true variances)], loss = sum w (rate - level)^2; se by the delta method.
// Rows: BS/1; corrBS/3; corrBS/3 with the total kept; corrBS/2 (tau^2 by eq. (39)); test: corrBS/3 if BS's tau^2 passes 1.645 normal-formula standard errors, else the volume average.
// Expected: BS/1 below 1 at h = 1 everywhere; corrBS/3 the worse of the two with claims, more so with more cohorts. Against: corrBS/3 no worse than BS/1 (paired, 2 se) with claims at J = 200.
'use strict';
const { Worker, isMainThread, parentPort, workerData } = require('node:worker_threads');
const L = require('./lib.js'), E = L.E, QUICK = process.argv[2] === 'quick' || (workerData && workerData.quick);
function rng(seed) { let a = seed >>> 0; return () => { a = (a + 0x6D2B79F5) | 0; let t = Math.imul(a ^ (a >>> 15), 1 | a); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; }; }
const normal = (u) => Math.sqrt(-2 * Math.log(1 - u())) * Math.cos(2 * Math.PI * u());
function gamma(k, u) {                                                     // Marsaglia and Tsang; k < 1 by the power trick
  if (k < 1) return gamma(k + 1, u) * Math.pow(1 - u(), 1 / k);
  const d = k - 1 / 3, c = 1 / Math.sqrt(9 * d);
  for (;;) { const x = normal(u), v = (1 + c * x) ** 3; if (v > 0 && Math.log(1 - u()) < 0.5 * x * x + d - d * v + d * Math.log(v)) return d * v; }
}
const skewed = (sk, u) => { const a = 4 / (sk * sk); return (gamma(a, u) - a) / Math.sqrt(a); };
const sum = (a) => a.reduce((s, x) => s + x, 0), T = 5;
function one({ J, law, differ, h, reps, seed }) {
  const u = rng(seed), w = Array.from({ length: J }, (_, j) => Math.exp(Math.log(10) * j / (J - 1))), W = sum(w), s2 = w.map((_, j) => (differ ? (j % 2 ? 0.5 : 1.5) : 1));
  const S2 = sum(w.map((x) => x * x)), S3 = sum(w.map((x) => x ** 3)), tP = W - S2 / W, tP2 = S2 - 2 * S3 / W + S2 * S2 / (W * W), c = tP / tP2 / (J * (T - 1));
  const claims = law === 'claims', skc = w.map((x) => 2.8 * Math.sqrt(W / J / x)), kl = claims ? 1.5 : 0;
  let t = 0, s = 0;
  for (let i = 0; i < 300; i++) {
    s = Math.sqrt(sum(w.map((x, j) => { const q = x * x / tP2, dz = q * s2[j] / x / T - c * s2[j] * (1 - 1 / T);
      return 2 * (q * q * (t + s2[j] / x) ** 2 + (c * s2[j]) ** 2 * (T - 1)) + kl * (q * t) ** 2 + (claims ? 1.5 * skc[j] ** 2 * T * dz * dz : 0); }))); t = h * s;
  }
  const rows = [], vol = w.map((x) => Array(T).fill(x / T));
  for (let r = 0; r < reps; r++) {
    const lev = w.map(() => Math.sqrt(t) * (claims ? skewed(1, u) : normal(u)));
    const X = w.map((x, j) => Array.from({ length: T }, () => 10 + lev[j] + Math.sqrt(s2[j] * T / x) * (claims ? skewed(skc[j], u) : normal(u)))), data = { X, w: vol };
    const m = X.map((x) => sum(x) / T), av = sum(m.map((x, j) => x * w[j])) / W, g = w.map((x, j) => 1 / (t + s2[j] / x)), mu = sum(g.map((x, j) => x * m[j])) / sum(g);
    const loss = (f) => sum(w.map((x, j) => x * (f(j) - 10 - lev[j]) ** 2)), base = loss(() => av), gain = sum(w.map((x, j) => x * (av - mu - t * g[j] * (m[j] - mu)) ** 2));
    const bs = E.FITS['BS/1'](data), f3 = E.FITS['corrBS/3'](data), f2 = E.FITS['corrBS/2'](data), kept = E.keepTotal(f3, data);
    const sg = sum(X.map((x, j) => sum(x.map((y) => w[j] / T * (y - m[j]) ** 2)))) / (J * (T - 1)), th = (sum(w.map((x, j) => x * x * (m[j] - av) ** 2)) - sg * tP) / tP2, tt = Math.max(th, 0);
    const sn = Math.sqrt(2 * sum(w.map((x) => (x * x / tP2 * (tt + sg / x)) ** 2)) + 2 / (J * (T - 1)) * (sg * tP / tP2) ** 2);
    const l3 = loss((j) => f3.rates[j]);
    rows.push([loss((j) => bs.rates[j]) - base, l3 - base, loss((j) => kept.rates[j]) - base, loss((j) => f2.rates[j]) - base, th > 1.645 * sn ? l3 - base : 0, gain]);
  }
  const n = rows.length, mean = (k) => sum(rows.map((r) => r[k])) / n, G = mean(5);
  const est = (f) => { const a = sum(rows.map(f)) / n / G; return [a, Math.sqrt(sum(rows.map((r) => (f(r) - a * r[5]) ** 2)) / n / n) / G]; }, F = ([a, e], add) => `${(a + add).toFixed(2)} (${e.toFixed(2)})`;
  return `mean z ${(sum(w.map((x, j) => t / (t + s2[j] / x))) / J).toFixed(2)} | ` + ['BS/1', 'corrBS/3', 'kept', 'corrBS/2', 'test'].map((k, i) => `${k} ${F(est((r) => r[i]), 1)}`).join(' ') + ` | corrBS/3 - BS/1 ${F(est((r) => r[1] - r[0]), 0)}`;
}
if (isMainThread) {
  const jobs = [];
  for (const law of ['normal', 'claims']) for (const differ of [false, true]) for (const h of [1, 2, 4]) for (const [J, reps] of [[30, 1000], [100, 500], [200, 200]])
    jobs.push({ J, law, differ, h, reps: QUICK ? 2 : reps, seed: 26700 + jobs.length });
  const order = jobs.map((_, i) => i).sort((a, b) => jobs[b].J - jobs[a].J), out = [];
  let left = jobs.length;
  for (let k = 0; k < 4; k++) {
    const wk = new Worker(__filename, { workerData: { quick: QUICK } });
    const next = () => { if (order.length) wk.postMessage({ i: order.shift() }); else wk.terminate(); };
    wk.on('message', ({ i, line }) => { out[i] = line; if (!--left) print(); next(); }); wk.on('error', (e) => { throw e; });
    wk.jobs = jobs; next();
  }
  function print() { jobs.forEach((j, i) => console.log(`${j.law}, sigma^2 ${j.differ ? '0.5 / 1.5' : 'equal'}, h=${j.h}, J=${String(j.J).padStart(3)}: ${out[i]}`)); }
} else {
  const jobs = [];
  for (const law of ['normal', 'claims']) for (const differ of [false, true]) for (const h of [1, 2, 4]) for (const [J, reps] of [[30, 1000], [100, 500], [200, 200]])
    jobs.push({ J, law, differ, h, reps: QUICK ? 2 : reps, seed: 26700 + jobs.length });
  parentPort.on('message', ({ i }) => parentPort.postMessage({ i, line: one(jobs[i]) }));
}
