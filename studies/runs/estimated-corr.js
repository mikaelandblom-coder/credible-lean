// S255. When does modelling a yearly shock that must be estimated from few years beat Bühlmann–Straub for the rates, and is the spread of the yearly totals an honest error for the total?
// Goal and derivations: notes/estimated-correlation.md. Simulation checks the by-hand results outside their assumptions (everything fitted, unequal volumes, skewed claims); it proves nothing.
//
// PROTOCOL (written 2026-12-28, committed and pushed before any run that shows a comparison).
//   DATA  X_jt = level_j + λ_j f_t + own noise; years independent; own variance 1/w_j a year, volumes w_j lognormal (sd 1), mean 1, the same every year, new in each draw. Level normal, variance τ².
//     τ² is set so that a cohort of mean volume has credibility z0 without the shock. ρ = Var(f)·E λ², the shock's yearly variance against own noise at mean volume.
//   WORLDS (360): J 10, 30, 100 x T 3, 5, 10 x z0 0.3, 0.7 x law (normal; skewed) x (ρ = 0, or ρ 0.1, 0.5, 2 with loadings equal / same sign (uniform 0.2 to 1.8) / mixed (normal, mean 0)).
//     skewed: own noise gamma with skewness 2 at mean volume (more for small cohorts); the shock is one bad year in ten (two values). Draws: 400, 300, 150 for J = 10, 30, 100. Every world its own seed.
//   FITS  BS = BS/1. BSy = BSy/1 (noise variance after a year effect). cBS = corrBS/3, BLUP = BLUP/3 (the package's one-correlation fits).
//     fac  one shock with a loading per cohort: main direction of the within-cohort residuals over the years, loadings = residuals along it, slope of the means on the loadings (corrected for their error),
//          that part taken out of the means, then credibility; rates shifted so that their volume-weighted total is own experience's (as BSy's differences, only the relativities are modelled).
//     see  fac if the shock is seen, else BSy: mean over pairs of the squared correlation of the residuals after cohort and year effects > (1 + 4/J)/(T − 1), i.e. about 2 standard errors above its mean without correlation.
//     two  fac if that mean > 2/(T − 1) (the border for a table of pairs), else BSy.
//   SCORES  PRIMARY: volume-weighted squared error of the relativities (rates minus their volume-weighted mean against levels minus theirs), in % of BS's; paired differences, "better / worse" = beyond 2 SE.
//     SECONDARY: the same for the rates themselves (level error with the average in it).
//     TOTAL: error of the own-experience total against the level's total. Stated: (a) spread of the yearly totals, s²/T; (b) BS's own, σ̂²/(T·volume). Mean stated over mean true error; share of draws where the stated error is
//     under half of the true mean error; share where the total's level lies above the 95 % one-sided t limit (T − 1 degrees of freedom).
//   EXPECTED, written before the run:
//     P1 equal loadings: BSy better than BS in most worlds with ρ >= 0.5; at ρ = 0 within 3 % of BS.
//     P2 loadings same sign or mixed, ρ >= 0.5, J >= 30, T >= 5: fac better than BSy in most worlds. At ρ = 0 or equal loadings, and with J = 10, fac no better or worse.
//     P3 `see` loses at most 3 % to BSy at ρ = 0 and keeps most of fac's gain where fac gains.
//     P4 (a) is right on average in every world within noise; (b) is far too small for equal and same-sign loadings. The t limit holds for normal data and fails for the skewed shock.
//   AGAINST THE IDEA: fac worse than BSy beyond 2 SE in more than one in ten of the 64 worlds of P2, or `see` worse than both BS and BSy
//     on average there; (a)'s mean ratio outside 1 by more than 3 SE in more than 2 % of the worlds.
//   ALREADY SEEN: a rough Python prototype of fac with equal volumes, normal data, against the rule with known parameters (J 30 to 5000, T 3 and 5): better from about J = 100, worse at J = 30. fac has been changed since
//     (balanced total, expected instead of realised size of the shock in the credibility factor, volume weights) and these changes have not been run in a comparison. S101, S158, S245 (package fits, other worlds).
//   FAILURES: a draw where a fit throws or is not finite is left out for all and counted. Anything looked at later is post hoc.
//   TESTED BEFORE THE COMMIT: `selftest` only (formulas finite, no comparison printed).
// Run: python3 scripts/studies.py save estimated-corr.js   (node studies/runs/estimated-corr.js [--jobs=k]; `selftest`)
'use strict';
const L = require('./lib.js'), { E, sum, range } = L, { jobs } = L.args({ N: 400 }), SEED = 255, SELF = process.argv.includes('selftest');
const DRAWS = { 10: 400, 30: 300, 100: 150 }, IDS = ['BS', 'BSy', 'cBS', 'BLUP', 'fac', 'see', 'two'];
const FIT = { BS: L.fit('BS/1'), BSy: L.fit('BSy/1'), cBS: L.fit('corrBS/3'), BLUP: L.fit('BLUP/3') };

// top eigenvector of a small symmetric matrix by Jacobi rotations
function top(S) {
  const n = S.length, A = S.map((r) => r.slice()), V = range(n).map((i) => range(n).map((j) => (i === j ? 1 : 0)));
  for (let it = 0; it < 60; it++) {
    let off = 0; for (let i = 0; i < n; i++) for (let j = 0; j < i; j++) off += A[i][j] ** 2;
    if (off < 1e-24 * sum(A.map((r, i) => r[i] ** 2))) break;
    for (let p = 0; p < n; p++) for (let q = p + 1; q < n; q++) {
      if (Math.abs(A[p][q]) < 1e-300) continue;
      const h = (A[q][q] - A[p][p]) / (2 * A[p][q]), t = (h >= 0 ? 1 : -1) / (Math.abs(h) + Math.sqrt(h * h + 1)), c = 1 / Math.sqrt(t * t + 1), s = t * c;
      for (let k = 0; k < n; k++) { const a = A[k][p], b = A[k][q]; A[k][p] = c * a - s * b; A[k][q] = s * a + c * b; }
      for (let k = 0; k < n; k++) { const a = A[p][k], b = A[q][k]; A[p][k] = c * a - s * b; A[q][k] = s * a + c * b; }
      for (let k = 0; k < n; k++) { const a = V[k][p], b = V[k][q]; V[k][p] = c * a - s * b; V[k][q] = s * a + c * b; }
    }
  }
  const e = A.map((r, i) => r[i]), i = e.indexOf(Math.max(...e));
  return { l: e[i], g: V.map((r) => r[i]) };
}
// one shock with a loading per cohort; volumes constant over the years
function fac(X, w, ySt) {
  const J = X.length, T = X[0].length, n = T - 1, Y = X.map((r) => sum(r) / T), R = X.map((r, j) => r.map((x) => x - Y[j])), W = sum(w);
  const S = range(T).map((s) => range(T).map((t) => sum(R.map((r, j) => w[j] * r[s] * r[t])))), { l, g } = top(S);
  const s2 = (sum(S.map((r, i) => r[i])) - l) / (J * (n - 1)), h = R.map((r) => L.dot(r, g)), nj = w.map((x) => s2 / x);   // loading times the shock's length, and its noise variance
  const om = ySt.tau2 > 0 ? ySt.z : w, mY = L.wmean(Y, om), mh = L.wmean(h, om);
  const c = L.wmean(Y.map((y, j) => (y - mY) * (h[j] - mh)), om), sl = Math.max(0, L.wmean(h.map((x) => (x - mh) ** 2), om) - L.wmean(nj, om));
  const Yc = Y.map((y, j) => y - c / (sl + nj[j]) * (h[j] - mh)), v = nj.map((x) => x / T + sl * x / (sl + x) / (T * n));
  const m = L.wmean(Yc, w), t2 = Math.max(0, (sum(Yc.map((y, j) => w[j] * (y - m) ** 2)) - sum(v.map((x, j) => w[j] * x * (1 - w[j] / W)))) / (W - sum(w.map((x) => x * x)) / W));
  const z = v.map((x) => t2 / (t2 + x)), mu = t2 > 0 ? L.wmean(Yc, z) : m, r = Yc.map((y, j) => mu + z[j] * (y - mu)), d = L.wmean(Y, w) - L.wmean(r, w);
  return r.map((x) => x + d);
}
// mean over pairs of the squared correlation of the residuals after cohort and year effects
function meanR2(X, w) {
  const J = X.length, T = X[0].length, M = range(T).map((t) => L.wmean(X.map((r) => r[t]), w)), Q = X.map((r) => { const y = r.map((x, t) => x - M[t]), a = sum(y) / T, q = y.map((x) => x - a), s = Math.sqrt(sum(q.map((x) => x * x))); return q.map((x) => x / s); });
  let s = 0; for (let i = 0; i < J; i++) for (let j = 0; j < i; j++) s += L.dot(Q[i], Q[j]) ** 2;
  return s / (J * (J - 1) / 2);
}
const TQ = { 2: 2.919986, 4: 2.131847, 9: 1.833113 };   // 95 % points of t

function runWorld(p, idx) {
  const r = E.rng(SEED * 1000 + idx), { J, T, z0, law, rho, load } = p, N = SELF ? 4 : DRAWS[J], tau2 = z0 / (1 - z0) / T, err = Object.fromEntries(IDS.map((k) => [k, []])), lev = Object.fromEntries(IDS.map((k) => [k, []]));
  const tot = [], stA = [], stB = [], over = []; let fail = 0, seen = 0, big = 0;
  const nrm = () => Math.sqrt(-2 * Math.log(1 - r())) * Math.cos(2 * Math.PI * r());
  const gam = (a) => { if (a < 1) return gam(a + 1) * Math.pow(1 - r(), 1 / a); const d = a - 1 / 3, c = 1 / Math.sqrt(9 * d); for (;;) { const x = nrm(), v = (1 + c * x) ** 3; if (v > 0 && Math.log(1 - r()) < x * x / 2 + d - d * v + d * Math.log(v)) return d * v; } };
  for (let k = 0; k < N; k++) {
    let w = range(J).map(() => Math.exp(nrm())); const mw = sum(w) / J; w = w.map((x) => x / mw);
    const th = w.map(() => Math.sqrt(tau2) * nrm()), lam = w.map(() => (load === 'equal' ? 1 : load === 'same' ? (0.2 + 1.6 * r()) / Math.sqrt(1 + 1.6 ** 2 / 12) : nrm()));
    const f = range(T).map(() => Math.sqrt(rho) * (law === 'normal' ? nrm() : ((r() < 0.1 ? 1 : 0) - 0.1) / 0.3));
    const X = w.map((x, j) => f.map((ft) => th[j] + lam[j] * ft + (law === 'normal' ? nrm() / Math.sqrt(x) : (gam(x) - x) / x))), data = { X, w: w.map((x) => Array(T).fill(x)) };
    try {
      const out = {}; for (const id in FIT) out[id] = FIT[id](data);
      const rate = Object.fromEntries(Object.entries(out).map(([id, o]) => [id, o.rates])), q = meanR2(X, w);
      rate.fac = fac(X, w, out.BSy);
      const s = q > (1 + 4 / J) / (T - 1), b = q > 2 / (T - 1); rate.see = s ? rate.fac : rate.BSy; rate.two = b ? rate.fac : rate.BSy;
      if (!IDS.every((id) => rate[id].every(Number.isFinite))) throw new Error('not finite');
      seen += s; big += b;
      const mt = L.wmean(th, w);
      for (const id of IDS) { const a = L.wmean(rate[id], w); err[id].push(L.wmean(rate[id].map((x, j) => (x - a - th[j] + mt) ** 2), w)); lev[id].push(L.wmean(rate[id].map((x, j) => (x - th[j]) ** 2), w)); }
      const R = f.map((_, t) => L.wmean(X.map((x) => x[t]), w)), mR = sum(R) / T, s2 = sum(R.map((x) => (x - mR) ** 2)) / (T - 1) / T;
      tot.push((mR - mt) ** 2); stA.push(s2); stB.push(out.BS.sigma2 / (T * sum(w))); over.push(mt > mR + TQ[T - 1] * Math.sqrt(s2) ? 1 : 0);
    } catch (e) { fail++; if (SELF) console.log('FAIL', JSON.stringify(p), e.message); }
  }
  const mse = (a) => L.meanSE(a), B = mse(err.BS).m, BL = mse(lev.BS).m, pr = {}, prL = {};
  for (const id of IDS) { pr[id] = { m: 100 * mse(err[id]).m / B, se: 0 }; prL[id] = 100 * mse(lev[id]).m / BL; }
  const d = (a, b) => { const x = L.paired(err[a], err[b]); return { m: 100 * x.m / B, se: 100 * x.se / B }; };
  const mt = mse(tot).m, gap = L.paired(stA, tot);
  return { p, n: tot.length, fail, pr, prL, yBS: d('BSy', 'BS'), fy: d('fac', 'BSy'), sy: d('see', 'BSy'), sf: d('see', 'fac'), ty: d('two', 'BSy'), cBS: d('cBS', 'BS'), bl: d('BLUP', 'BS'), seen: seen / N, big: big / N,
    a: mse(stA).m / mt, aZ: gap.m / gap.se, b: mse(stB).m / mt, half: sum(stA.map((x) => (x < mt / 2 ? 1 : 0))) / tot.length, over: mse(over).m };
}
const worlds = L.grid({ J: [10, 30, 100], T: [3, 5, 10], z0: [0.3, 0.7], law: ['normal', 'skewed'] }).flatMap((o) => [{ ...o, rho: 0, load: 'none' }, ...L.grid({ rho: [0.1, 0.5, 2], load: ['equal', 'same', 'mixed'] }).map((x) => ({ ...o, ...x }))]);

L.study({ S: 'S255', seed: SEED }, async () => {
  if (SELF) { for (let i = 0; i < worlds.length; i += 7) runWorld(worlds[i], i); console.log('selftest done, no comparison shown'); return; }
  const rows = await L.mapWorlds(__filename, worlds, runWorld, jobs, (p) => p.J * p.J * p.T), P = console.log, av = (rs, g) => sum(rs.map(g)) / rs.length, f0 = (x) => x.toFixed(0).padStart(5);
  const cnt = (rs, k) => { const s = rs.map((r) => L.sig(r[k], 1e-9)); return `${s.filter((x) => x < 0).length}/${s.filter((x) => x > 0).length}`; };
  P(`worlds ${rows.length}, draws left out ${sum(rows.map((r) => r.fail))}`);
  for (const [title, key] of [['PRIMARY: relativities, error in % of BS, mean over the worlds of a row (2 credibilities)', 'pr'], ['SECONDARY: rates with their average, % of BS', 'prL']]) {
    P(`\n${title}`); P('law     loadings  rho   J   T |' + IDS.slice(1).map((x) => x.padStart(5)).join(' ') + (key === 'pr' ? ' | better/worse of 2: BSy-BS fac-BSy see-BSy see-fac | seen  two' : ''));
    for (const law of ['normal', 'skewed']) for (const c of [{ rho: 0, load: 'none' }, ...L.grid({ load: ['equal', 'same', 'mixed'], rho: [0.1, 0.5, 2] })]) for (const J of [10, 30, 100]) for (const T of [3, 5, 10]) {
      const rs = rows.filter((r) => r.p.law === law && r.p.rho === c.rho && r.p.load === c.load && r.p.J === J && r.p.T === T);
      P(`${law.padEnd(7)} ${c.load.padEnd(6)} ${String(c.rho).padStart(5)} ${String(J).padStart(4)} ${String(T).padStart(3)} |` + IDS.slice(1).map((id) => f0(av(rs, (r) => (key === 'pr' ? r.pr[id].m : r.prL[id])))).join(' ') +
        (key === 'pr' ? ` | ${cnt(rs, 'yBS')} ${cnt(rs, 'fy')} ${cnt(rs, 'sy')} ${cnt(rs, 'sf')} | ${av(rs, (r) => r.seen).toFixed(2)} ${av(rs, (r) => r.big).toFixed(2)}` : ''));
    }
  }
  P('\nTOTAL of own experience: mean stated / true error by the yearly totals (a) and by BS (b); share of draws with (a) under half the true error; share above the 95 % t limit');
  for (const law of ['normal', 'skewed']) for (const c of [{ rho: 0, load: 'none' }, ...L.grid({ load: ['equal', 'same', 'mixed'], rho: [0.1, 0.5, 2] })]) for (const T of [3, 5, 10]) {
    const rs = rows.filter((r) => r.p.law === law && r.p.rho === c.rho && r.p.load === c.load && r.p.T === T);
    P(`${law.padEnd(7)} ${c.load.padEnd(6)} ${String(c.rho).padStart(4)} T=${String(T).padStart(2)} | a ${av(rs, (r) => r.a).toFixed(2)}  b ${range(3).map((i) => av(rs.filter((r) => r.p.J === [10, 30, 100][i]), (r) => r.b).toFixed(2)).join(' ')} (J 10 30 100) | half ${av(rs, (r) => r.half).toFixed(2)} | over ${av(rs, (r) => r.over).toFixed(3)}`);
  }
  P('\nVERDICTS');
  const on = (g) => rows.filter((r) => g(r.p)), say = (t, rs, k) => P(`${t}: better/worse ${cnt(rs, k)} of ${rs.length}, mean ${av(rs, (r) => r[k].m).toFixed(1)}, worst ${Math.max(...rs.map((r) => r[k].m)).toFixed(1)}`);
  const main = (p) => p.J >= 30 && p.T >= 5 && p.rho >= 0.5 && (p.load === 'same' || p.load === 'mixed');
  say('P1 BSy - BS, equal, rho >= 0.5', on((p) => p.load === 'equal' && p.rho >= 0.5), 'yBS'); say('P1 BSy - BS, rho 0', on((p) => p.rho === 0), 'yBS'); say('   BSy - BS, all', rows, 'yBS');
  say('P2 fac - BSy, main worlds', on(main), 'fy'); say('P2 fac - BSy, rho 0', on((p) => p.rho === 0), 'fy'); say('P2 fac - BSy, equal', on((p) => p.load === 'equal'), 'fy'); say('P2 fac - BSy, J 10', on((p) => p.J === 10), 'fy');
  say('   fac - BSy, varying loadings, T 3', on((p) => p.T === 3 && (p.load === 'same' || p.load === 'mixed')), 'fy');
  say('P3 see - BSy, rho 0', on((p) => p.rho === 0), 'sy'); say('P3 see - BSy, main worlds', on(main), 'sy'); say('P3 see - fac, main worlds', on(main), 'sf'); say('   see - BSy, all', rows, 'sy'); say('   two - BSy, all', rows, 'ty'); say('   two - BSy, main worlds', on(main), 'ty');
  say('   corrBS/3 - BS, all', rows, 'cBS'); say('   BLUP/3 - BS, all', rows, 'bl');
  P(`P4 (a): |z| > 3 in ${rows.filter((r) => Math.abs(r.aZ) > 3).length} of ${rows.length}`);
});
