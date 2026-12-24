// S237: how far do five real portfolios meet the assumptions of Findings 178-185, what do the gain tests of 179 and 185 say on their early
// years, and does credibility then beat own experience on the held-out later years?
//
// STATUS: EXPLORATION. The protocol below was written before any result, but NOT committed before the first one: on 2026-12-25 the run meant to be the self-test on simulated data ran on the real data
//   (the flag was read through L.args, which ignores it), so every table was seen before this file was committed. After that only the flag, this paragraph and the two sentences that promised otherwise were
//   changed; no data set, year, fit, score, seed or constant. Anything found here is unconfirmed until it holds on data not used before.
//
// PROTOCOL (2026-12-25), as written before the results were seen.
//   Data (studies/data), ALL used before, so nothing here is a fresh confirmation; what earlier studies saw:
//     wc      workerscomp.csv, 121 classes x 7 years: S86-S91 (own, BS, corrBS held out: BS 45.4 against own 46.2, pool = 100; year index 0.72 to 1.29)
//     ca, ol, wk  cas-comauto, cas-othliab, cas-wkcomp.csv, companies x accident years 1988-97, lag-10 incurred over net premium: S126-S131, articles 3 and 8 (year effects,
//             size and noise; held-out comparisons of BS and pool)
//     eu      eumtpl-cells.csv, type "all", 3 years, provinces (euP) and province x gender x fuel (euC): S124 (own loses to BS on totals by 2 to 25 % on loss per exposure);
//             here claims per exposure (n) and loss per exposure (l)
//     fl      nfip/florida-county-year.csv, 67 counties x 16 years: S215, S216 (county credibility does not beat the state rate); claims (n) and paid (l) per policy-year
//     pg15 is left out: two years, so nothing can be fitted on one and noise estimated.
//   New here: the descriptions 1-5 below side by side, the comparison with own experience over rolling origins, the index rule of Finding 184 on real data, both gain tests.
//   Units: those with volume in every year (number dropped is printed). Nothing else is dropped or capped.
//   DESCRIPTION, all years; z = x / year index (basket of all units, weights = the unit's smallest year volume, Finding 184):
//     1 volumes: largest over smallest total, and 90 % over 10 % quantile; share of units with a year above half of their volume; median over units and years of |log(w_t/w_t-1) less the portfolio's|
//     2 year effect: sd of the log index; is it added or multiplied: error of x_jt from the unit's mean of the other years (indexed) with the year put on by multiplying against by adding the same amount;
//       100 x (add - mult) / add, positive = multiplying fits better
//     3 own variances: rank correlation over units of the noise estimate per unit of volume from the first and from the second half of the years (0 if one variance; needs four years)
//     4 drift: mean of h(z_t - z_s)^2, h = w_t w_s / (w_t + w_s), over pairs at least half the period apart, over the same for neighbouring years (1 = no drift)
//     5 skewness of the standardised residuals
//   HELD OUT: rolling origin, every year from the third on predicted from all years before it. Fits: own/1, pool/1, BS/1, corrBS/3, and the rule of 184 (index; own experience on
//     that table; its rates). Rates are scaled to the held-out year's total, so only differences between units count. Error: volume-weighted squared error over the year's squared level; each year
//     counts once. PRIMARY score: BS/1's error over own/1's, per data set, in per cent; 95 % interval from 2000 resamples of units (seed 237; rates not refitted; years are not resampled, so it says
//     nothing about other years). Held-out errors contain the year's own claims noise, the same for every fit, so per cents look small. Secondary: the other fits; the last year alone; the
//     number of held-out years where BS/1 wins.
//   TESTS (5 %): 179's limit for the procedure on all years but the last, on the units in the window [W, 5W] that holds the most units (its constants need volumes within five to one; it also assumes
//     equal year volumes, one variance per unit of volume and no year effect, which 1-3 judge). 185's test on the last year, tables own/1 and BS/1 (total kept at the last year's volumes) from
//     the years before; units = policies, only where the file has policy-level squares or claims counts (eu, fl): kappa = twice the pooled ratio of squares to sum in the fit years (eu), 2 for fl counts;
//     evidence averaged over eta, eta/2 ... eta/16. kappa is an estimate times two, not a known bound, and a storm hits many policies at once (fl), so there the test is outside its conditions: shown, not trusted.
//   WHAT COUNTS AGAINST US: BS/1 not below own/1 (interval at or above 100) in half of the sets or more; a test that says yes where BS/1 loses in the last year; the rule of 184 above raw own/1 anywhere by
//     more than its interval; assumptions 1-4 broken so often that the theorems describe no set here.
//   Every set and every column is printed. `selftest` runs the code on one simulated table.
// Run: node studies/runs/real-gain.js [selftest]
'use strict';
const L = require('./lib.js');
const { sum, range, dot, wmean, quantile } = L, P = console.log, A = { selftest: process.argv.includes('selftest') }, med = (a) => quantile(a, 0.5);
const FITS = ['own/1', 'pool/1', 'BS/1', 'corrBS/3'], B = 2000;

// ---------------------------------------------------------------- data
const rows = (d, key) => { const ok = range(d.w.length).filter((j) => d.w[j].every((w) => w > 0)); return { key, X: ok.map((j) => d.X[j]), w: ok.map((j) => d.w[j]), units: ok.map((j) => d.units[j]), dropped: d.w.length - ok.length }; };
function sets() {
  if (A.selftest) {
    const r = L.E.rng(5), J = 200, T = 6, f = range(T).map(() => Math.exp(0.15 * r.normal())), d = { X: [], w: [], units: range(J) };
    for (let j = 0; j < J; j++) { const W = 20 * Math.exp(1.6 * r()), m = Math.max(0.05, 1 + 0.25 * r.normal()); d.w.push(range(T).map(() => W * (0.7 + 0.6 * r()))); d.X.push(d.w[j].map((w, t) => Math.max(0, m * f[t] + Math.sqrt(m / w) * r.normal()))); }
    const s = rows(d, 'self'); s.sq = s.w.map((r0, j) => r0.map((w, t) => w * s.X[j][t])); s.count = true; return [s];
  }
  const tab = (key, file, o, keep) => { const rs = L.csv(file).filter(keep || (() => true)), d = L.table(rs, o); return Object.assign(rows(d, key), { rs, periods: d.periods }); };
  const cas = (key, file) => tab(key, file, { unit: 'GRCODE', period: 'AY', w: (r) => Math.max(0, r.PREM), x: (r) => (r.PREM > 0 ? r.INCUR / r.PREM : 0) });
  const out = [tab('wc', 'workerscomp.csv', { unit: 'CL', period: 'YR', w: (r) => r.PR / 1e6, x: (r) => (r.PR > 0 ? r.LOSS / r.PR : 0) }), cas('ca', 'cas-comauto.csv'), cas('ol', 'cas-othliab.csv'), cas('wk', 'cas-wkcomp.csv')];
  for (const [key, def] of [['euP', 'province'], ['euC', 'prov_gender_fuel']]) {
    for (const [m, y, q] of [['n', 'N', 'SqN'], ['l', 'L', 'SqL']]) {
      const s = tab(key + '-' + m, 'eumtpl-cells.csv', { unit: 'cohort', period: 'year', w: (r) => r.W, x: (r) => r[y] / r.W }, (r) => r.def === def && r.type === 'all');
      const at = new Map(s.rs.map((r) => [r.cohort + '|' + r.year, r[q]])); s.sq = s.units.map((u) => s.periods.map((p) => at.get(u + '|' + p))); out.push(s);
    }
  }
  const fl = (key, y) => tab(key, 'nfip/florida-county-year.csv', { unit: 'fips', period: 'year', w: (r) => r.policy_years, x: (r) => r[y] / r.policy_years });
  const n = fl('fl-n', 'claims'); n.sq = n.w.map((r, j) => r.map((w, t) => w * n.X[j][t])); out.push(n, fl('fl-l', 'paid_usd'));
  return out;
}

// ---------------------------------------------------------------- the rule of Finding 184
function index(X, w) {
  const q = w.map((r) => Math.min(...r)), Q = sum(q), T = X[0].length, S = range(T).map((t) => dot(q, X.map((r) => r[t])) / Q), m = sum(S) / T;
  return S.map((s) => Math.max(s / m, 0.2));   // floor: a fifth of the mean year
}
function blocks(p) {   // three blocks of years, largest shares first into the lightest block
  const S = [0, 0, 0], g = []; range(p.length).sort((a, b) => p[b] - p[a]).forEach((t) => { const k = S.indexOf(Math.min(...S)); g[t] = k; S[k] += p[t]; }); return { S, g };
}
function noiseNumber(w, z) {
  const W = sum(w), p = w.map((x) => x / W), { S, g } = blocks(p), m = [0, 1, 2].map((k) => (S[k] > 0 ? sum(p.map((x, t) => (g[t] === k ? x * z[t] : 0))) / S[k] : 0));
  if (Math.max(...S) > 0.5 || p.length < 3) {   // two blocks, vectors shorter than one: a safe underestimate
    const a = Math.max(...S), b = 1 - a, k = S.indexOf(a), o = b > 0 ? sum([0, 1, 2].filter((i) => i !== k).map((i) => S[i] * m[i])) / b : 0; return W * b * b * (m[k] - o) ** 2;
  }
  const [a, b, c] = S, d1 = m[0] - m[2], d2 = m[1] - m[2]; return W * (a * a * d1 * d1 + b * b * d2 * d2 + (c * c - a * a - b * b) * d1 * d2);
}
function rule184(d) {
  const th = index(d.X, d.w), Z = d.X.map((r) => r.map((x, t) => x / th[t])), W = d.w.map(sum), tot = sum(W), y = Z.map((r, j) => wmean(r, d.w[j])), s = Z.map((r, j) => noiseNumber(d.w[j], r));
  const a = wmean(y, W), h = W.map((x) => x / tot), k0 = tot / W.length; let best = 0, at = null;
  for (let i = 0; i < 200; i++) { const p = (i / 200) / (i / 200 + (1 - i / 200) * k0), c = W.map((x) => (1 - p) / (1 - p + p * x)), sc = sum(c.map((v, j) => v * v * W[j] * (y[j] - a) ** 2 - 2 * v * s[j] * (1 - h[j]))); if (sc < best) { best = sc; at = c; } }
  const r = at ? y.map((v, j) => v - at[j] * (v - a)) : y.slice(), add = wmean(y.map((v, j) => v - r[j]), W);
  return { own: y, rates: r.map((v) => v + add) };
}

// ---------------------------------------------------------------- description
const ranks = (a) => { const o = range(a.length).sort((i, j) => a[i] - a[j]), r = []; o.forEach((i, k) => { r[i] = k; }); return r; };
const corr = (a, b) => { const ma = sum(a) / a.length, mb = sum(b) / b.length, c = (u, mu, v, mv) => sum(u.map((x, i) => (x - mu) * (v[i] - mv))); return c(a, ma, b, mb) / Math.sqrt(c(a, ma, a, ma) * c(b, mb, b, mb)); };
function describe(d) {
  const T = d.X[0].length, W = d.w.map(sum), tot = range(T).map((t) => sum(d.w.map((r) => r[t]))), th = index(d.X, d.w), Z = d.X.map((r) => r.map((x, t) => x / th[t])), moves = [];
  d.w.forEach((r) => { for (let t = 1; t < T; t++) moves.push(Math.abs(Math.log(r[t] / r[t - 1]) - Math.log(tot[t] / tot[t - 1]))); });
  const lt = th.map(Math.log), ml = sum(lt) / T, sdI = Math.sqrt(sum(lt.map((x) => (x - ml) ** 2)) / (T - 1));
  let add = 0, mult = 0;
  for (let t = 0; t < T; t++) {
    const m = Z.map((r, j) => wmean(r, r.map((_, s) => (s === t ? 0 : d.w[j][s])))), w = d.w.map((r) => r[t]), x = d.X.map((r) => r[t]), lx = wmean(x, w), lm = wmean(m, w), f = lx / lm;
    mult += dot(w, m.map((v, j) => (f * v - x[j]) ** 2)) / (tot[t] * lx * lx || 1); add += dot(w, m.map((v, j) => (v + lx - lm - x[j]) ** 2)) / (tot[t] * lx * lx || 1);
  }
  const noise = (r, w) => { const m = wmean(r, w); return sum(r.map((x, t) => w[t] * (x - m) ** 2)) / (r.length - 1); }, half = Math.floor(T / 2);
  const own = T >= 4 ? corr(ranks(Z.map((r, j) => noise(r.slice(0, half), d.w[j].slice(0, half)))), ranks(Z.map((r, j) => noise(r.slice(half), d.w[j].slice(half))))) : NaN;
  const lag = (ok) => { let a = 0, n = 0; Z.forEach((r, j) => { for (let t = 0; t < T; t++) for (let s = 0; s < t; s++) if (ok(t - s)) { const w = d.w[j]; a += (w[t] * w[s]) / (w[t] + w[s]) * (r[t] - r[s]) ** 2; n++; } }); return a / n; };
  const res = []; Z.forEach((r, j) => { const m = wmean(r, d.w[j]), s2 = noise(r, d.w[j]); if (s2 > 0) r.forEach((x, t) => res.push(Math.sqrt(d.w[j][t] / (s2 * (1 - d.w[j][t] / W[j]))) * (x - m))); });
  const m2 = sum(res.map((x) => x * x)) / res.length, m3 = sum(res.map((x) => x ** 3)) / res.length;
  return [W.length, d.dropped, T, Math.max(...W) / Math.min(...W), quantile(W, 0.9) / quantile(W, 0.1), 100 * sum(d.w.map((r, j) => (Math.max(...r) > W[j] / 2 ? 1 : 0))) / W.length, 100 * med(moves), 100 * sdI, 100 * (add - mult) / add, own, lag((k) => k >= T / 2) / lag((k) => k === 1), m3 / m2 ** 1.5];
}

// ---------------------------------------------------------------- held out
function heldOut(d) {
  const T = d.X[0].length, out = [];
  for (let t = 2; t < T; t++) {
    const tr = { X: d.X.map((r) => r.slice(0, t)), w: d.w.map((r) => r.slice(0, t)) }, w = d.w.map((r) => r[t]), x = d.X.map((r) => r[t]), lx = wmean(x, w), e = {}, rates = {};
    for (const id of FITS) rates[id] = L.fit(id)(tr).rates;
    const n = rule184(tr); rates['idx-own'] = n.own; rates['idx-184'] = n.rates;
    if (!(lx > 0)) throw new Error('year without claims');
    for (const id of Object.keys(rates)) { const g = lx / wmean(rates[id], w); e[id] = rates[id].map((p, j) => w[j] * (g * p - x[j]) ** 2 / (sum(w) * lx * lx)); }
    out.push({ e, rates, w, x, tr });
  }
  return out;
}
function ratio(hs, id, seed) {   // error over own/1's, per cent, with an interval over units
  const J = hs[0].w.length, a = range(J).map((j) => sum(hs.map((h) => h.e[id][j]))), b = range(J).map((j) => sum(hs.map((h) => h.e['own/1'][j])));
  const iv = L.interval(L.bootstrap(range(J), B, seed, (js) => 100 * sum(js.map((j) => a[j])) / sum(js.map((j) => b[j])))); return { v: 100 * sum(a) / sum(b), lo: iv.lo, hi: iv.hi };
}

// ---------------------------------------------------------------- the two tests
function test179(d) {   // notes/gain_chosen.py, `R = 5`
  const W0 = d.w.map(sum), ord = [...W0].sort((a, b) => a - b); let lo = ord[0], n = 0;
  for (const v of ord) { const k = W0.filter((x) => x >= v && x <= 5 * v).length; if (k > n) { n = k; lo = v; } }
  const js = range(W0.length).filter((j) => W0[j] >= lo && W0[j] <= 5 * lo), W = js.map((j) => W0[j] / lo), J = js.length, T = d.X[0].length, y = js.map((j) => wmean(d.X[j], d.w[j])), a = wmean(y, W), h = W.map((x) => x / sum(W));
  const s = js.map((j, i) => sum(d.X[j].map((x, t) => d.w[j][t] * (x - y[i]) ** 2)) / (T - 1) / lo * 1), eta = 0.2, f = (v) => sum(s.map((x) => Math.log1p(eta * (x / v - 1)))) - Math.log(40);
  let l = 1e-12 * wmean(s, s.map(() => 1)), u = 10 * wmean(s, s.map(() => 1)); for (let i = 0; i < 80; i++) { const m = (l + u) / 2; if (f(m) >= 0) l = m; else u = m; }
  const kap = 2 * T / (T - 1), C = (2 * (1 + Math.SQRT2) * Math.sqrt((2 - 0.2) * Math.log(19)) + 4 * Math.sqrt(kap)) * Math.sqrt(J) + 6, TT = Math.sqrt(2.5 / 0.025); let best = -Infinity;
  for (let i = 1; i < 100; i++) { const p = i / 100, c = W.map((x) => (1 - p) / (1 - p + p * x)), S = sum(c.map((v, j) => (2 * v - v * v) * (1 - h[j]))), X = sum(c.map((v, j) => v * v * W[j] * (y[j] - a) ** 2)); best = Math.max(best, l * (S - C) - (Math.sqrt(X) + TT * (1 - p) * Math.sqrt(l)) ** 2); }
  return { J, L: best / (l * J) };
}
function test185(d, h) {
  if (!d.sq) return null;
  const T = d.X[0].length, t = T - 1, cl = (j, s) => d.w[j][s] * d.X[j][s], fitY = range(t), J = d.w.length, sq = sum(range(J).map((j) => sum(fitY.map((s) => d.sq[j][s])))), tot = sum(range(J).map((j) => sum(fitY.map((s) => cl(j, s)))));
  const kap = 2 * sq / tot, q = sq / sum(h.tr.w.map(sum)), y = h.rates['own/1'], r0 = h.rates['BS/1'], add = wmean(y.map((v, j) => v - r0[j]), h.w), r = r0.map((v) => v + add), dd = y.map((v, j) => v - r[j]), mx = Math.max(...dd, 1e-300);
  const eta0 = Math.min(1 / (4 * q), 0.9 / (2 * kap * 2 * mx)), logs = range(5).map((k) => { const e = eta0 / 2 ** k; return sum(range(J).map((j) => { const b = 2 * e * dd[j], S = cl(j, t); return e * h.w[j] * (y[j] ** 2 - r[j] ** 2) + (b <= 0 ? Math.log1p(-b * S) : -S * (1 - Math.sqrt(1 - 2 * kap * b)) / kap); })); });
  const m = Math.max(...logs); return { kap, logE: m + Math.log(sum(logs.map((v) => Math.exp(v - m))) / 5) };
}

// ---------------------------------------------------------------- run
L.study({ S: 'S237', seed: 237 }, () => {
  const all = sets(), f = (x, n, k) => (Number.isFinite(x) ? x.toFixed(k) : '-').padStart(n), done = [];
  P('DESCRIPTION\nset      units dropped years  volume max/min  90/10 %   year>half %  move, %   index sd %   mult better, %  own var rank corr   drift ratio  skewness');
  for (const d of all) { const r = describe(d); P(d.key.padEnd(8) + f(r[0], 6, 0) + f(r[1], 8, 0) + f(r[2], 6, 0) + f(r[3], 16, 0) + f(r[4], 9, 0) + f(r[5], 14, 0) + f(r[6], 9, 0) + f(r[7], 13, 0) + f(r[8], 17, 1) + f(r[9], 19, 2) + f(r[10], 14, 2) + f(r[11], 10, 2)); }
  P('\nHELD OUT, every year from the third: error over raw own experience, per cent [95 % over units]\nset      years   BS/1 (primary)          corrBS/3                pool/1                  index, own means        index rule (184)        BS/1 wins');
  const show = (r) => `${r.v.toFixed(1)} [${r.lo.toFixed(1)}, ${r.hi.toFixed(1)}]`.padEnd(24);
  for (const d of all) {
    const hs = heldOut(d); done.push([d, hs]);
    P(d.key.padEnd(9) + String(hs.length).padEnd(8) + ['BS/1', 'corrBS/3', 'pool/1', 'idx-own', 'idx-184'].map((id) => show(ratio(hs, id, 237))).join('') + `${hs.filter((h) => sum(h.e['BS/1']) < sum(h.e['own/1'])).length} of ${hs.length}`);
  }
  P('\nLAST YEAR alone, and what the tests say (5 %)\nset      BS/1 over own           index rule over own     179 on the years before: units in window, limit (own noise per unit)   185: kappa, evidence (yes from 20)');
  for (const [d, hs] of done) {
    const h = hs[hs.length - 1], a = test179(h.tr), b = test185(d, h);
    P(d.key.padEnd(9) + show(ratio([h], 'BS/1', 237)) + show(ratio([h], 'idx-184', 237)) + `${String(a.J).padStart(5)}  ${a.L.toFixed(2).padStart(9)}  ${a.L > 0 ? 'yes' : 'no'}`.padEnd(70) + (b ? `${b.kap.toPrecision(3)}  ${Math.exp(b.logE).toPrecision(3)}  ${b.logE > Math.log(20) ? 'YES' : 'no'}` : 'no policy-level data'));
  }
});
