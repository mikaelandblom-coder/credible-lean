// S198. Does nested model selection work at the size of a card portfolio? (exploration / decide)
// node studies/runs/nested-selection.js [draws] [--jobs=k]
//
// World and fits of S197 (combine-features.js). Five fixed fits (id = trend fs layers dev):
//   00t0 totals, developed months (simplest)   00t1 + young months   10t1 + trend
//   01m1 all but the trend                     11m1 all features (full)
// Scores: rolling origin every 3 months from month 24; origin o forecasts claim cost per volume in [o, o+12) from
// what was reported before o; its window is usable at time t once ended and developed (o + 23 <= t). The choice at t
// is the fit with the least mean score over the usable origins. Nested score at time T: the mean over usable origins
// o of the score of the fit chosen at o. Score S = sum_j v_j (p_j - y_j)^2, level error L = the same against the true
// expected cost mu_j, common noise C = the same of y - mu, and S~ = S - C = L + xi (v = volume shares).
// Worlds: S197's base (trend 5 %/year); + a common frequency shock each calendar year (CV 0.10); + a break
// (frequency x 0.75 from 24 months before the end, or from 48: break, break4); and four worlds simulated from the models fitted to one base
// data set per size (plain: card levels in frequency only; trend; freq x sev; full), claim sizes resampled from that
// data, reporting pattern and every parameter estimated.
'use strict';
const E = require('../../app/engine.js');
const L = require('./lib.js');
const C = require('./combine-features.js');

const { D, F, THETA, ALPHA, CUTS } = C;
const sum = (a) => a.reduce((s, x) => s + x, 0);
const mean = (a) => sum(a) / a.length;
const FITS = [
  { trend: 0, fs: 0, layers: 'total', dev: 0 }, { trend: 0, fs: 0, layers: 'total', dev: 1 }, { trend: 1, fs: 0, layers: 'total', dev: 1 },
  { trend: 0, fs: 1, layers: 'matrix', dev: 1 }, { trend: 1, fs: 1, layers: 'matrix', dev: 1 },
];
const IDS = ['00t0', '00t1', '10t1', '01m1', '11m1'];
const K = FITS.length, BURN = 24, STEP = 3, GAP = 23;
const lvl = (r, cv) => (cv > 0.02 ? r.gamma(1 / (cv * cv)) * cv * cv : 1);

// ---------------------------------------------------------------- data

/** One data set of a world: months 0..T+11, cells by reporting delay, card levels. keep: also the claims. */
function draw(world, r, keep) {
  const { J, T, Y, w, wf } = world, M = T + 12;
  const cum = new Float64Array(J * M * D * 6), tri = Array.from({ length: M }, () => new Array(D).fill(0));
  const shock = Array.from({ length: Y + 1 }, () => lvl(r, world.yearCv || 0));
  const gS = Array.from({ length: M }, (_, s) => Math.exp((world.gamma * s) / 12));
  const gN = Array.from({ length: M }, (_, s) => Math.exp(((world.gammaN || 0) * s) / 12) * (world.brk && s >= T - world.brk.before ? world.brk.factor : 1));
  const Fd = world.F || F, pool = world.pool, claims = keep ? [] : null, A = [], B = [];
  const vol = (j, s) => (s < T ? w[j][s] : wf[j][s - T]);
  for (let j = 0; j < J; j++) {
    A.push(lvl(r, world.cvF)); B.push(lvl(r, world.cvS));
    for (let s = 0; s < M; s++) {
      const N = r.poisson((world.rate || 1) * A[j] * vol(j, s) * gN[s] * shock[(s / 12) | 0]), base = 6 * D * (j * M + s);
      for (let k = 0; k < N; k++) {
        const u = r(); let d = 0; while (d < D - 1 && u > Fd[d]) d++;
        const y = B[j] * gS[s] * (pool ? pool[(r() * pool.length) | 0] : THETA * (Math.pow(1 - r(), -1 / ALPHA) - 1));
        tri[s][d]++;
        const at = base + 6 * d;
        for (let l = 0; l < 3; l++) if (y > CUTS[l]) { cum[at + l]++; cum[at + 3 + l] += Math.min(y, CUTS[l + 1]) - CUTS[l]; }
        if (keep) claims.push({ j, s, d, y });
      }
      for (let d = 1; d < D; d++) for (let c = 0; c < 6; c++) cum[base + 6 * d + c] += cum[base + 6 * (d - 1) + c];
    }
  }
  return { cum, tri, A, B, claims, gS, gN };
}

/** What is known at time t, in the shape combine-features reads. */
function asOf(world, data, t) {
  const M = world.T + 12, cells = [];
  for (let j = 0; j < world.J; j++) {
    const row = [];
    for (let s = 0; s < t; s++) {
      const at = 6 * (D * (j * M + s) + Math.min(D - 1, t - 1 - s)), c = new Array(6);
      for (let k = 0; k < 6; k++) c[k] = data.cum[at + k];
      row.push(c);
    }
    cells.push(row);
  }
  return { cells, tri: data.tri.slice(0, t) };
}

/** Outcome, truth and volume shares of the window [t, t+12). */
function target(world, data, t, meanClaim) {
  const { J, T, w, wf } = world, M = T + 12, W = [], y = [], mu = [];
  for (let j = 0; j < J; j++) {
    let v = 0, a = 0, m = 0;
    for (let s = t; s < t + 12; s++) {
      const x = s < T ? w[j][s] : wf[j][s - T], at = 6 * (D * (j * M + s) + D - 1);
      v += x; a += data.cum[at + 3] + data.cum[at + 4] + data.cum[at + 5]; m += x * data.gN[s] * data.gS[s];
    }
    W.push(v); y.push(a / v); mu.push(data.A[j] * data.B[j] * (world.rate || 1) * meanClaim * m / v);
  }
  const Wt = sum(W);
  return { v: W.map((x) => x / Wt), y, mu };
}
const sq = (v, a, b) => sum(v.map((x, j) => x * (a[j] - b[j]) ** 2));

function fitsAt(world, data, t) {
  const { J, T, w, wf } = world;
  const view = { J, T: t, w: w.map((row) => row.slice(0, t)), wf: w.map((row, j) => Array.from({ length: 12 }, (_, i) => (t + i < T ? row[t + i] : wf[j][t + i - T]))) };
  const known = asOf(world, data, t), p = C.pattern(known.tri);
  return FITS.map((f) => C.fit(known, view, p, f));
}

// ---------------------------------------------------------------- one draw

function one(world, r, meanClaim) {
  const data = draw(world, r), T = world.T, orig = [];
  for (let o = BURN; o + GAP <= T; o += STEP) {
    const pred = fitsAt(world, data, o), tg = target(world, data, o, meanClaim), c = sq(tg.v, tg.y, tg.mu);
    orig.push({ o, L: pred.map((p) => sq(tg.v, p, tg.mu)), S: pred.map((p) => sq(tg.v, p, tg.y) - c), raw: pred.map((p) => sq(tg.v, p, tg.y)) });
  }
  const pred = fitsAt(world, data, T), tg = target(world, data, T, meanClaim);
  const LT = pred.map((p) => sq(tg.v, p, tg.mu));
  const avg = sq(tg.v, tg.mu.map((_, j) => mean(pred.map((p) => p[j]))), tg.mu);
  const best = (set) => { const m = FITS.map((_, k) => sum(set.map((u) => u.raw[k]))); return m.indexOf(Math.min(...m)); };
  const S = FITS.map((_, k) => mean(orig.map((u) => u.S[k]))), Lb = FITS.map((_, k) => mean(orig.map((u) => u.L[k])));
  const chosen = best(orig);
  // nested: at each origin with a usable earlier origin, the choice made then
  const outer = orig.map((u) => ({ u, past: orig.filter((q) => q.o + GAP <= u.o) })).filter((x) => x.past.length);
  const picks = outer.map((x) => best(x.past));
  // every fit's score and error on the nested origins too (the fixed-fit control for the optimism)
  const nested = outer.length ? { S: mean(outer.map((x, i) => x.u.S[picks[i]])), L: mean(outer.map((x, i) => x.u.L[picks[i]])), n: outer.length,
    Sk: FITS.map((_, k) => mean(outer.map((x) => x.u.S[k]))), Lk: FITS.map((_, k) => mean(outer.map((x) => x.u.L[k]))) } : null;
  return { LT, avg, S, Lb, chosen, nested, raw: mean(orig.map((u) => u.raw[chosen])), nU: orig.length };
}

// ---------------------------------------------------------------- the fitted worlds

const base = { gamma: 0.05, cvF: 0.25, cvS: 0.25, claims: 20, spread: 1.0 };

/** Estimate the four models from one base data set of this size. */
function fittedWorlds(q) {
  const world = C.makeWorld(Object.assign({}, base, q)), { J, T, w } = world;
  const data = draw(world, E.rng(5000 + 13 * J + q.Y), true), known = asOf(world, data, T), p = C.pattern(known.tri);
  const Fhat = Array.from({ length: D }, (_, a) => (a === D - 1 ? 1 : Math.min(1, p[T - 1 - a])));
  for (let a = D - 2; a >= 0; a--) Fhat[a] = Math.min(Fhat[a], Fhat[a + 1]);
  const v = w.map((row) => row.map((x, s) => x * p[s]));
  const n = known.cells.map((row) => row.map((c) => c[0])), tot = known.cells.map((row) => row.map((c) => c[3] + c[4] + c[5]));
  const deflate = (S, expo, g) => S.map((row, j) => row.map((x, s) => (expo[j][s] > 0 ? x / (expo[j][s] * Math.exp((g * s) / 12)) : 0)));
  const cv = (m) => Math.sqrt(Math.max(0, m.Lam[0][0])) / m.mean[0];
  const seen = data.claims.filter((c) => c.s < T && c.d <= T - 1 - c.s);
  const out = {};
  for (const [name, trend, fs] of [['plain', 0, 0], ['trend', 1, 0], ['fs', 0, 1], ['full', 1, 1]]) {
    const gNh = trend && fs ? C.slope(n, v) : 0, gSh = trend ? C.slope(tot, fs ? n : v) : 0;
    const freq = C.mbs([deflate(n, v, gNh)], v);
    let cvF, cvS = 0, sev = null, pool;
    if (fs) {
      cvF = cv(freq);
      sev = C.mbs([deflate(tot, n, gSh)], n);
      cvS = cv(sev);
      const lam = Math.max(0, sev.Lam[0][0]), bj = sev.W.map((W, j) => { const z = W > 0 && lam > 0 ? lam / (lam + sev.S[0][0] / W) : 0; return 1 + z * (sev.xbar[j][0] / sev.mean[0] - 1); });
      pool = seen.map((c) => c.y / Math.exp((gSh * c.s) / 12) / bj[c.j]);
    } else {
      cvF = cv(C.mbs([deflate(tot, v, gSh)], v));
      pool = seen.map((c) => c.y / Math.exp((gSh * c.s) / 12));
    }
    out[name] = { gamma: gSh, gammaN: gNh, cvF, cvS, rate: freq.mean[0], F: Fhat, pool: Float64Array.from(pool) };
  }
  return out;
}

// ---------------------------------------------------------------- run one world

const NAMES = ['base', 'shock', 'break', 'break4', 'plain', 'trend', 'fs', 'full'];

function run(q) {
  let over = {};
  if (q.name === 'shock') over = { yearCv: 0.10 };
  if (q.name === 'break') over = { brk: { before: 24, factor: 0.75 } };
  if (q.name === 'break4') over = { brk: { before: 48, factor: 0.75 } };
  if (['plain', 'trend', 'fs', 'full'].includes(q.name)) over = fittedWorlds({ J: q.J, Y: q.Y })[q.name];
  const world = Object.assign(C.makeWorld(Object.assign({}, base, { J: q.J, Y: q.Y })), over);
  const meanClaim = world.pool ? sum(Array.from(world.pool)) / world.pool.length : THETA / (ALPHA - 1);
  const r = E.rng(900 + 1000 * NAMES.indexOf(q.name) + 13 * q.J + q.Y);
  const draws = [];
  for (let d = 0; d < q.N; d++) draws.push(one(world, r, meanClaim));
  const est = world.pool ? { gamma: world.gamma, gammaN: world.gammaN, cvF: world.cvF, cvS: world.cvS, rate: world.rate, claim: meanClaim } : null;
  return { q, draws, est };
}

// ---------------------------------------------------------------- report

const J_ = [5, 20, 80], Y_ = [5, 8, 12];
const STRAT = ['simplest', 'full', 'average', 'chosen'];

function summary(res) {
  const d = res.draws, col = (f) => d.map(f), ms = (f) => L.meanSE(col(f));
  const fitL = IDS.map((_, k) => ms((x) => x.LT[k]).m), bestFit = Math.min(...fitL);
  const strat = [ms((x) => x.LT[0]), ms((x) => x.LT[4]), ms((x) => x.avg), ms((x) => x.LT[x.chosen])];
  // choosing on the scored periods: k* least expected error there
  const Lh = IDS.map((_, k) => ms((x) => x.Lb[k]).m), kStar = Lh.indexOf(Math.min(...Lh));
  const costH = ms((x) => x.Lb[x.chosen] - x.Lb[kStar]);
  const bound = Math.sqrt(sum(IDS.map((_, k) => (k === kStar ? 0 : mean(col((x) => ((x.S[k] - x.Lb[k]) - (x.S[kStar] - x.Lb[kStar])) ** 2))))));
  const kT = fitL.indexOf(bestFit), has = !!d[0].nested;
  // optimism of a chosen rule = E(xi of the rule - xi of the fixed fit k*) (selection) + E xi of k* (0 if noise is independent of the fits)
  const xi = (x, k) => x.S[k] - x.Lb[k];
  return {
    q: res.q, est: res.est, bestFit, kT, fitL, strat,
    share: IDS.map((_, k) => mean(col((x) => +(x.chosen === k)))),
    fixed: ms((x) => xi(x, kStar)),
    winSel: ms((x) => xi(x, x.chosen) - xi(x, kStar)),
    nestSel: has ? ms((x) => x.nested.S - x.nested.L - (x.nested.Sk[kStar] - x.nested.Lk[kStar])) : null,
    winNext: ms((x) => x.S[x.chosen] - x.LT[x.chosen]),
    nestNext: has ? ms((x) => x.nested.S - x.LT[x.chosen]) : null,
    winAbs: Math.sqrt(mean(col((x) => (x.S[x.chosen] - x.LT[x.chosen]) ** 2))),
    nestAbs: has ? Math.sqrt(mean(col((x) => (x.nested.S - x.LT[x.chosen]) ** 2))) : null,
    costH, costT: ms((x) => x.LT[x.chosen] - x.LT[kT]), bound,
    Lnext: ms((x) => x.LT[x.chosen]).m, Lhist: ms((x) => x.Lb[x.chosen]).m, noise: ms((x) => x.raw - x.S[x.chosen]).m, nU: d[0].nU, nO: has ? d[0].nested.n : 0,
  };
}

function report(all) {
  const res = all.map(summary), N = all[0].q.N;
  const tag = (r) => `${r.q.name.padEnd(6)}${String(r.q.J).padStart(3)}${String(r.q.Y).padStart(3)}`;
  const pc = (x, base_) => (100 * x / base_).toFixed(0);
  const pm = (m, base_, w = 11) => (m ? `${pc(m.m, base_)}±${pc(2 * m.se, base_)}` : '-').padStart(w);
  console.log(`nested-selection: draws=${N} per world. Unit: the level error of the best single fit in that world and size (= 100).`);
  console.log('fits: ' + IDS.join(' ') + '; strategies: simplest = 00t0, full = 11m1, average of the five, chosen = rolling origin\n');
  console.log('## The four fitted worlds: estimates from one base data set (truth: gamma .05, gammaN 0, cvF .25, cvS .25, rate 1, claim 1)');
  for (const r of res) if (r.est) { const e = r.est; console.log(`${tag(r)} | gamma ${e.gamma.toFixed(3)} gammaN ${e.gammaN.toFixed(3)} cvF ${e.cvF.toFixed(2)} cvS ${e.cvS.toFixed(2)} rate ${e.rate.toFixed(2)} claim ${e.claim.toFixed(2)}`); }
  console.log('\n## Level error on the next year: the five fits (best = 100), then the regret of each strategy (% above the best single fit)');
  console.log('world    J  Y |' + IDS.map((s) => s.padStart(7)).join('') + ' |' + STRAT.map((s) => s.padStart(11)).join('') + ' | best fit / chosen shares');
  for (const r of res) console.log(`${tag(r)} |${r.fitL.map((x) => pc(x, r.bestFit).padStart(7)).join('')} |${r.strat.map((s) => pm({ m: s.m - r.bestFit, se: s.se }, r.bestFit)).join('')} | ${IDS[r.kT]} ${r.share.map((s) => (100 * s).toFixed(0)).join('/')}`);
  console.log('\n## Regret table: worst and median over the eight worlds of each fit and strategy (% above the best single fit)');
  const rows = IDS.map((id, k) => [id, (r) => r.fitL[k]]).concat([['average', (r) => r.strat[2].m], ['chosen', (r) => r.strat[3].m]]);
  console.log('by size: worst (world) / median');
  console.log('strategy  ' + J_.flatMap((J) => Y_.map((Y) => `J=${J},Y=${Y}`.padStart(16))).join(''));
  for (const [id, f] of rows) console.log(id.padEnd(10) + J_.flatMap((J) => Y_.map((Y) => {
    const g = res.filter((r) => r.q.J === J && r.q.Y === Y).map((r) => [100 * (f(r) / r.bestFit - 1), r.q.name]).sort((a, b) => a[0] - b[0]);
    return `${g[g.length - 1][0].toFixed(0)}(${g[g.length - 1][1]})/${((g[3][0] + g[4][0]) / 2).toFixed(0)}`.padStart(16);
  })).join(''));
  console.log('\n## The reported number (score minus common noise) against the truth; unit: level error of the chosen fit on the next year');
  console.log('winner = the winning fit\'s own score; nested = score of the choices made at each origin. sel = optimism from choosing: its score-minus-');
  console.log('error less that of the best fixed fit on the same noise (negative = too good); fixed = score-minus-error of that fixed fit (0 if the noise is');
  console.log('independent of the fits); next = reported number minus the true error of the deployed fit on the next year; rms of that difference.');
  console.log('world    J  Y | origins nested |  winner sel  nested sel |    fixed |  winner next  rms |  nested next  rms | noise C / level error (raw score)');
  for (const r of res) console.log(`${tag(r)} | ${String(r.nU).padStart(3)} ${String(r.nO).padStart(3)} |${pm(r.winSel, r.Lnext)}${pm(r.nestSel, r.Lnext)} |${pm(r.fixed, r.Lnext, 9)} |${pm(r.winNext, r.Lnext, 13)}${pc(r.winAbs, r.Lnext).padStart(5)} |${pm(r.nestNext, r.Lnext, 13)}${(r.nestAbs == null ? '-' : pc(r.nestAbs, r.Lnext)).padStart(5)} | ${(r.noise / r.Lhist).toFixed(1)}`);
  const med = (a) => { const b = a.slice().sort((x, y) => x - y), n = b.length; return (b[(n - 1) >> 1] + b[n >> 1]) / 2; };
  console.log('\nmedian over the eight worlds (percent of the level error of the chosen fit on the next year)');
  console.log('  J  Y |  winner sel  nested sel | winner next  nested next |  rms winner  rms nested');
  for (const J of J_) for (const Y of Y_) {
    const g = res.filter((r) => r.q.J === J && r.q.Y === Y), m = (f) => (g[0].nestSel || !/nest/.test(f.toString()) ? (100 * med(g.map(f))).toFixed(0) : '-');
    console.log(`${String(J).padStart(3)}${String(Y).padStart(3)} |${m((r) => r.winSel.m / r.Lnext).padStart(12)}${m((r) => r.nestSel.m / r.Lnext).padStart(12)} |${m((r) => r.winNext.m / r.Lnext).padStart(12)}${m((r) => r.nestNext.m / r.Lnext).padStart(13)} |${m((r) => r.winAbs / r.Lnext).padStart(12)}${m((r) => r.nestAbs / r.Lnext).padStart(12)}`);
  }
  console.log('\n## Cost of choosing against the bound of notes/model-comparison.md §2 (unit: level error of the best fit on the scored periods / next year)');
  console.log('cost hist = error of the chosen fit minus the best, averaged over the scored periods (the bound covers this); next = on the next year');
  console.log('world    J  Y |  cost hist   bound  cost/bound |  cost next');
  for (const r of res) console.log(`${tag(r)} |${pm(r.costH, r.Lhist - r.costH.m)}${pc(r.bound, r.Lhist - r.costH.m).padStart(8)}${(r.costH.m / r.bound).toFixed(2).padStart(12)} |${pm(r.costT, r.bestFit)}`);
}

function main() {
  const a = L.args({ N: 200 });
  const worlds = L.grid({ name: NAMES, J: J_, Y: Y_ }).map((q) => Object.assign(q, { N: a.N }));
  L.mapWorlds(__filename, worlds, run, a.jobs, (q) => q.J * q.Y * q.Y).then(report);
}
if (require.main === module) main();
