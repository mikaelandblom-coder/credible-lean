// S218: one noise level for all company sizes: which companies get a rate worse than no credibility at all? For article 8 (Findings 121, 133).
//
// PROTOCOL, written and committed before the first run (2026-12-23).
//   Theory being illustrated (second moments, known collective mean, year weights proportional to volume): with k_j = sigma_j^2 / tau^2 the right ratio of company j and k the rule's one
//     ratio, the rule is worse than the collective mean iff z > 2 z*_j (needs k < k_j / 2), and worse than the company's own mean iff z < 2 z*_j - 1 (needs k > 2 k_j).
//   Seen before writing it: S183-S191, all numbers of studies/runs/article3-sizecurve.out.txt. From its held-out scales c and mean z I expect: smallest third, volume rule
//     better than own experience in two splits and worse in one (1988-94); largest third, volume rule about equal to the collective mean. No count of companies has been seen.
//   Data and fits: S188's (CAS workers' compensation paid, chain-ladder ultimates of the 1997 triangle, volume w p). R1 = one noise level (E.fitBS on w p); R6 = noise level nu0 c^(1 - kB), c the
//     company's mean premium, year weights w p. Nothing hand-set.
//   PART 1 (fitted moments; a description, not a test). All ten years, R6's moments taken as true. For each of the companies: k ratio r_j = k / k_j, z of R1, z*_j, and the two exact
//     conditions. Reported: number worse than each simple rate, number with r_j outside [1/2, 2], by third; company bootstrap (refit, B = 1000).
//   PART 2 (held out). S188's three splits (train 1988-92, 1988-90, 1988-94). Rates: R1, R6, collective (R1's mean), own (volume-weighted training mean). PRIMARY: per-company held-out error of R1 against own in the
//     smallest third, and against the collective mean in the largest third, target as in S188 (premium-weighted mean of the held-out years' ultimates). SECONDARY: R6 against the same two; middle third;
//     the target replaced by the actual lag-10 paid ratios. Company bootstrap with refit (B = 1000). Against the claim that the border matters in practice: R1 not worse than either in its third.
//   PART 3 (year weights). For the one-exponent rule w^k p with S184's exponent: Nv / N* of each company, its ratio R of largest to smallest premium, and the bound (1 + R^(1-k))^2 / (4 R^(1-k)).
//   Check: R6 against R1 must reproduce S188's -7.0 / -1.1 / -21.5 % per company.
// Run: node studies/runs/article8-safe.js [B] (default 1000; output article8-safe.out.txt).
'use strict';
const E = require('../../app/engine.js');
const fs = require('fs'), path = require('path');
const sum = (x) => x.reduce((a, b) => a + b, 0), mean = (x) => sum(x) / x.length;
const out = []; const P = (s = '') => { out.push(s); console.log(s); };
const B = +process.argv[2] || 1000, TT = 10, T0 = 1988, FLOOR = 0.1;
const rows = fs.readFileSync(path.join(__dirname, '../data/cas-wkcomp-lags.csv'), 'utf8').split('\n').filter((l) => /^\d/.test(l)).map((l) => l.split(',').map(Number));
const ids = [...new Set(rows.map((r) => r[0]))], ix = new Map(ids.map((g, j) => [g, j]));
const Xl = ids.map(() => Array.from({ length: TT }, () => Array(TT + 1).fill(NaN))), Wl = ids.map(() => Array.from({ length: TT }, () => Array(TT + 1).fill(0)));
for (const [g, ay, lag, pr, , paid] of rows) if (pr / 1000 >= FLOOR && paid >= 0) { Xl[ix.get(g)][ay - T0][lag] = paid / pr; Wl[ix.get(g)][ay - T0][lag] = pr / 1000; }
const F = Array(TT + 2).fill(1);
{ const f = Array(TT + 1).fill(1); for (let b = 1; b < TT; b++) { let n = 0, d = 0; ids.forEach((_, j) => { for (let t = 0; t + b <= TT - 1; t++) if (Wl[j][t][b] > 0 && Wl[j][t][b + 1] > 0) { n += Wl[j][t][b] * Xl[j][t][b + 1]; d += Wl[j][t][b] * Xl[j][t][b]; } }); f[b] = n / d; }
  for (let a = TT - 1; a >= 1; a--) F[a] = F[a + 1] * f[a]; }
const lag = (t) => TT - t, w = (j, t) => Wl[j][t][lag(t)], p = (t) => 1 / F[lag(t)], U = (j, t) => Xl[j][t][lag(t)] * F[lag(t)];
const yrs = (n) => [...Array(n).keys()];
const companies = (n) => ids.map((_, j) => j).filter((j) => yrs(n).filter((t) => w(j, t) > 0).length >= 3);
// training data of a list of companies on years 0..n-1
const data = (list, n) => ({ list, X: list.map((j) => yrs(n).map((t) => (w(j, t) > 0 ? U(j, t) : 0))), w: list.map((j) => yrs(n).map((t) => w(j, t))), c: list.map((j) => mean(yrs(n).map((t) => w(j, t)).filter((x) => x > 0))) });
// quasi-Poisson slope of y on log size, log link
function slope(ls, y) { let a = Math.log(mean(y)), b = 0; for (let it = 0; it < 60; it++) { let g0 = 0, g1 = 0, h0 = 0, h1 = 0, h2 = 0; for (let i = 0; i < y.length; i++) { const m = Math.exp(a + b * ls[i]), r = y[i] - m; g0 += r; g1 += r * ls[i]; h0 += m; h1 += m * ls[i]; h2 += m * ls[i] * ls[i]; }
  const D = h0 * h2 - h1 * h1, da = (h2 * g0 - h1 * g1) / D, db = (h0 * g1 - h1 * g0) / D; a += da; b += db; if (Math.abs(da) + Math.abs(db) < 1e-12) break; } return b; }
function devs(D, v, size) { const y = [], ls = []; D.X.forEach((x, i) => { const V = sum(v[i]), m = sum(x.map((u, t) => u * v[i][t])) / V; x.forEach((u, t) => { const a = v[i][t] / V; if (v[i][t] > 0 && a < 0.9) { y.push(v[i][t] * (u - m) ** 2 / (1 - a)); ls.push(Math.log(size(i, t))); } }); }); return slope(ls, y); }
function exponent(D, vol, size) { let k = 1; for (let it = 0; it < 200; it++) { const s = devs(D, vol(k), size); k -= s; if (Math.abs(s) < 1e-9) break; } return k; }
const volB = (D, k) => D.w.map((r, i) => r.map((x, t) => (x > 0 ? Math.pow(D.c[i], k - 1) * x * p(t) : 0))), volC = (D, k) => D.w.map((r) => r.map((x, t) => (x > 0 ? Math.pow(x, k) * p(t) : 0)));
const kB = (D) => exponent(D, (k) => volB(D, k), (i) => D.c[i]), kOne = (D) => exponent(D, (k) => volC(D, k), (i, t) => D.w[i][t]);
function fit(D, v) { const f = E.fitBS({ X: D.X, w: v }), V = v.map(sum), xb = D.X.map((x, i) => sum(x.map((u, t) => u * v[i][t])) / V[i]), z = V.map((q) => f.tau2 / (f.tau2 + f.sigma2 / q)), mu = sum(z.map((q, i) => q * xb[i])) / sum(z);
  return { nu: f.sigma2, t2: f.tau2, V, xb, z, mu, m: xb.map((x, i) => z[i] * x + (1 - z[i]) * mu) }; }
const thirds = (c, ok) => { const i = c.map((_, k) => k).filter(ok).sort((a, b) => c[a] - c[b]), n = i.length; return [0, 1, 2].map((g) => i.slice(Math.floor(g * n / 3), Math.floor((g + 1) * n / 3))); };
function rng(a) { return () => { a |= 0; a = (a + 0x6D2B79F5) | 0; let t = Math.imul(a ^ (a >>> 15), 1 | a); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; }; }
const pct = (v, q) => { const s = v.filter(Number.isFinite).sort((a, b) => a - b); return s[Math.min(s.length - 1, Math.floor(q * s.length))]; };
const ci = (v, d = 1) => `[${pct(v, 0.025).toFixed(d)}, ${pct(v, 0.975).toFixed(d)}]`, dp = (a, b) => 100 * (a / b - 1);

// ---- Part 1
function part1(list) { const D = data(list, TT), k = kB(D), one = fit(D, volB(D, 1)), two = fit(D, volB(D, k)), T = thirds(D.c, () => true);
  // sigma_j^2 on the volume w p: nu0 c^(1 - k); N*_j = sigma_j^2 / sum w p
  const kj = D.c.map((c) => two.nu * Math.pow(c, 1 - k) / two.t2), k1 = one.nu / one.t2, r = kj.map((x) => k1 / x), zs = kj.map((x, i) => one.V[i] / (one.V[i] + x)), z = one.z;
  const coll = z.map((x, i) => x > 2 * zs[i]), own = z.map((x, i) => x < 2 * zs[i] - 1);
  const price = z.map((x, i) => (x - zs[i]) ** 2 / (zs[i] * (1 - zs[i]))); // factor price over the best error tau^2 (1 - z*), g = tau^2 / z*
  return { D, k, one, two, T, kj, k1, r, zs, z, coll, own, price, cstar: Math.pow(k1 * two.t2 / two.nu, 1 / (1 - k)), f: Math.pow(2, 1 / (1 - k)) }; }
const L0 = companies(5), A = part1(L0), cnt = (v, T) => [v.filter(Boolean).length, ...T.map((ii) => ii.filter((i) => v[i]).length)].join(' / ');
P(`S218: one noise level for all sizes against no credibility at all. CAS paid workers' compensation, ${L0.length} companies`);
P(`\nPART 1, ten years, size-in-the-factor moments taken as true: kB ${A.k.toFixed(3)}, nu0 ${A.two.nu.toFixed(4)}, tau^2 ${A.two.t2.toFixed(5)};  one noise level: nu ${A.one.nu.toFixed(4)}, tau^2 ${A.one.t2.toFixed(5)}, k ${A.k1.toFixed(2)} $M`);
P(`  the one k is right at mean premium ${A.cstar.toFixed(2)} $M; within a factor two between ${(A.cstar / A.f).toFixed(2)} and ${(A.cstar * A.f).toFixed(2)} $M (factor ${(A.f * A.f).toFixed(2)}); the companies run from ${Math.min(...A.D.c).toFixed(2)} to ${Math.max(...A.D.c).toFixed(1)} $M`);
P(`  counts all / smallest / middle / largest third (${A.T.map((x) => x.length).join(' / ')}):  k more than twice the right one ${cnt(A.r.map((x) => x > 2), A.T)};  less than half ${cnt(A.r.map((x) => x < 0.5), A.T)}`);
P(`  worse than the company's own mean ${cnt(A.own, A.T)};  worse than the collective mean ${cnt(A.coll, A.T)}`);
for (const [g, ii] of A.T.entries()) P(`  third ${g + 1}: median premium ${pct(ii.map((i) => A.D.c[i]), 0.5).toFixed(2)} $M, k/k_j ${pct(ii.map((i) => A.r[i]), 0.5).toFixed(2)}, z of the one-level rule ${pct(ii.map((i) => A.z[i]), 0.5).toFixed(3)}, right z ${pct(ii.map((i) => A.zs[i]), 0.5).toFixed(3)}, factor price over best error ${(100 * pct(ii.map((i) => A.price[i]), 0.5)).toFixed(1)} % (max ${(100 * Math.max(...ii.map((i) => A.price[i]))).toFixed(1)} %)`);
{ const r = rng(20261225), R = []; for (let b = 0; b < B; b++) { const a = part1(L0.map(() => L0[Math.floor(r() * L0.length)])); R.push([a.k, a.own.filter(Boolean).length, a.coll.filter(Boolean).length, a.r.filter((x) => x > 2).length, a.r.filter((x) => x < 0.5).length, a.two.t2 > 0 ? 1 : 0]); }
  P(`  bootstrap (B = ${B}): kB ${ci(R.map((x) => x[0]), 2)};  worse than own ${ci(R.map((x) => x[1]), 0)};  worse than collective ${ci(R.map((x) => x[2]), 0)};  k > 2k_j ${ci(R.map((x) => x[3]), 0)};  k < k_j/2 ${ci(R.map((x) => x[4]), 0)};  tau^2 > 0 in ${(100 * mean(R.map((x) => x[5]))).toFixed(1)} %`); }

// ---- Part 2
function part2(list, n) { const D = data(list, n), one = fit(D, volB(D, 1)), six = fit(D, volB(D, kB(D))); const T1 = [], T2 = [];
  list.forEach((j) => { let a = 0, b = 0, c = 0, d = 0; for (let t = n; t < TT; t++) if (w(j, t) > 0) { a += w(j, t) * U(j, t); b += w(j, t); if (Number.isFinite(Xl[j][t][TT])) { c += w(j, t) * Xl[j][t][TT]; d += w(j, t); } } T1.push(b > 0 ? a / b : NaN); T2.push(d > 0 ? c / d : NaN); });
  const R = { R1: one.m, R6: six.m, coll: one.m.map(() => one.mu), own: one.xb };
  const res = {}; for (const [nm, Y] of [['CL', T1], ['lag10', T2]]) { const ok = (i) => Number.isFinite(Y[i]), T = thirds(D.c, ok), S = [...T, T.flat()]; const e = (r, ii) => mean(ii.map((i) => (Y[i] - R[r][i]) ** 2)); res[nm] = S.map((ii) => ({ n: ii.length, R1: e('R1', ii), R6: e('R6', ii), coll: e('coll', ii), own: e('own', ii) })); }
  return res; }
P('\nPART 2, held out; per company; thirds smallest / middle / largest, then all. Change in error of the first rule against the second, % (negative: first is better), company bootstrap 95 %, share of replicates > 0');
for (const n of [5, 3, 7]) { const L = companies(n), a = part2(L, n), r = rng(20261226), bs = Array.from({ length: B }, () => part2(L.map(() => L[Math.floor(r() * L.length)]), n));
  P(`\n  train 1988-${88 + n - 1}: ${L.length} companies;  check R6 against R1 per company ${dp(a.CL[3].R6, a.CL[3].R1).toFixed(1)} %`);
  for (const [nm, lab] of [['CL', 'target: ultimates (primary)'], ['lag10', 'target: actual lag-10 ratios']]) { P(`   ${lab}`);
    for (const [u, v] of [['R1', 'own'], ['R1', 'coll'], ['R6', 'own'], ['R6', 'coll'], ['R6', 'R1']]) P(`     ${u} vs ${v.padEnd(4)}: ` + [0, 1, 2, 3].map((g) => { const x = bs.map((b) => dp(b[nm][g][u], b[nm][g][v])); return `${dp(a[nm][g][u], a[nm][g][v]).toFixed(1)} ${ci(x)} ${(100 * mean(x.map((q) => (q > 0 ? 1 : 0)))).toFixed(0)}%`; }).join('  |  ')); } }

// ---- Part 3
{ const D = data(L0, TT), k = kOne(D), v = volC(D, k), T = thirds(D.c, () => true), q = D.w.map((r, i) => { const V = sum(v[i]), wp = r.map((x, t) => x * p(t)); return sum(r.map((x, t) => (x > 0 ? v[i][t] ** 2 / wp[t] : 0))) / V ** 2 * sum(wp); }), Rr = D.w.map((r) => { const x = r.filter((u) => u > 0); return Math.max(...x) / Math.min(...x); });
  const bound = Rr.map((x) => (1 + Math.pow(x, 1 - k)) ** 2 / (4 * Math.pow(x, 1 - k)));
  P(`\nPART 3, ten years, one exponent k = ${k.toFixed(3)}: Nv/N* - 1 in %, premium ratio R = max/min over the years, bound; median (max) by third`);
  T.forEach((ii, g) => P(`  third ${g + 1}: ${(100 * (pct(ii.map((i) => q[i]), 0.5) - 1)).toFixed(1)} (${(100 * (Math.max(...ii.map((i) => q[i])) - 1)).toFixed(1)});  R ${pct(ii.map((i) => Rr[i]), 0.5).toFixed(2)} (${Math.max(...ii.map((i) => Rr[i])).toFixed(1)});  bound ${(100 * (pct(ii.map((i) => bound[i]), 0.5) - 1)).toFixed(1)}`));
  P(`  bound violated: ${q.filter((x, i) => x > bound[i] + 1e-12).length} of ${q.length}`);
  P(`  the bound at k = 1/3: R = 1.5, 2, 3, 5, 10: ${[1.5, 2, 3, 5, 10].map((x) => (100 * ((1 + Math.pow(x, 2 / 3)) ** 2 / (4 * Math.pow(x, 2 / 3)) - 1)).toFixed(2)).join(', ')} %`); }
fs.writeFileSync(path.join(__dirname, 'article8-safe.out.txt'), out.join('\n') + '\n');
