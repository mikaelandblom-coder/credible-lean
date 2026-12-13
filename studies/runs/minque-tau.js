// S167. Purpose: does a one-step MINQUE fit of τ² beat the app's moment fit (thesis eq. (39), engine fitVC) on the premium's MSE?
// Background: Finding 111 (MINQUE at the true K is variance-optimal with zero fourth cumulants; ANOVA-type forms cost up to 5× in g₃
// with unequal volumes, S166; with heavy tails no fit ranks first), S100 (the Fay–Herriot moment equation: better with few large
// cohorts, worse with many small ones). The candidate: Engine.minqueTau, fitVC(data, { tau: 'minque' }): started from the app's own
// τ̂² (eq. (39), truncated at 0; no hand-set prior, PLAN §1), on the app's own noise table Σ̂ (σ̃ⱼ², ρ̂ estimated), τ̂² = (mᵀR²m − tr(R²Σ̂))/tr(R²).
// Fits: vc = eq. (39); mq = one-step MINQUE; tk = τ² known (control: how much any τ̂² can gain with Σ̂ estimated); the floor
// (true K, τ²) is the oracle. Both the blend (fitVC) and the BLUP on its K̂ are scored.
// Worlds: regime app (volume 500) / thesis (4400); volume spread 1 / 2; T = 3, 5, 10 and ragged (T = 8, minT = 3); noise normal /
// gamma (shape 2, skew) / Lomax claims α = 3 (heavy: infinite fourth moment); σⱼ spread 0 / 2; ρ 0 / 0.3 (ragged: 0). J = 8.
// Scored vs the true levels, not balanced: MSE of the rates in % of the floor's, exposure-weighted and per cohort (cohort 0 smallest,
// J−1 largest); paired differences ± 2 SE (common random numbers). The forecast adds a term σⱼ²/w_next common to every fit,
// so the differences are the same; level MSE shows them undiluted.
// Run: node studies/runs/minque-tau.js [draws] [--jobs=k]
'use strict';
const E = require('../../app/engine.js');
const L = require('./lib.js');
const { N, jobs } = L.args({ N: 1000 });

const noises = { normal: { normal: true }, gamma: {}, lomax: { lomax: 3 } };
const base = L.grid({ regime: ['app', 'thesis'], spread: [1, 2], T: [3, 5, 10], noise: Object.keys(noises), noiseSpread: [0, 2], rho: [0, 0.3] }).map((p) => Object.assign(p, { minT: 0 }));
const ragged = L.grid({ regime: ['app'], spread: [1, 2], T: [8], noise: Object.keys(noises), noiseSpread: [0, 2], rho: [0] }).map((p) => Object.assign(p, { minT: 3 }));
const worlds = base.concat(ragged);
const IDS = ['vc', 'mq', 'tk', 'vcB', 'mqB', 'tkB'];
const J = 8;

function runWorld(p) {
  const world = E.makeWorld(Object.assign({ J, rho: p.rho, T: p.T, minT: p.minT, noiseSpread: p.noiseSpread, spread: p.spread }, L.regimes[p.regime], noises[p.noise]));
  const fl = E.floorBlend(world), r = E.rng(2027), t2 = world.truth.tau2;
  const wt = world.w.map((row) => row.reduce((s, x) => s + x, 0)), wall = L.sum(wt);
  const S = Object.fromEntries(IDS.map((k) => [k, []])), F = [], FJ = Array.from({ length: J }, () => []);
  const SJ = Object.fromEntries(IDS.map((k) => [k, Array.from({ length: J }, () => [])]));
  const tau = { vc: [], mq: [] }, zero = { vc: 0, mq: 0, prior0: 0 }, bias = { vc: [], mq: [] };
  for (let k = 0; k < N; k++) {
    const { levels, data } = E.draw(world, r);
    const fr = fl.apply(data).rates;
    F.push(E.weightedSE(data, fr, levels));
    const fitsV = { vc: E.fitVC(data), mq: E.fitVC(data, { tau: 'minque' }), tk: E.fitVC(data, { tau: t2 }) };
    const rates = { vc: fitsV.vc.rates, mq: fitsV.mq.rates, tk: fitsV.tk.rates };
    for (const id of ['vc', 'mq', 'tk']) rates[id + 'B'] = E.fitBLUP(data, id === 'vc' ? undefined : id === 'mq' ? { tau: 'minque' } : { tau: t2 }).rates;
    for (const id of IDS) {
      S[id].push(E.weightedSE(data, rates[id], levels));
      for (let j = 0; j < J; j++) SJ[id][j].push((rates[id][j] - levels[j]) ** 2);
    }
    for (let j = 0; j < J; j++) FJ[j].push((fr[j] - levels[j]) ** 2);
    tau.vc.push(fitsV.vc.tauRaw / t2); tau.mq.push(fitsV.mq.tauRaw / t2);
    if (!(fitsV.vc.tauRaw > 0)) zero.vc++;
    if (!(fitsV.mq.tauRaw > 0)) zero.mq++;
  }
  const f = L.meanSE(F).m, fj = FJ.map((x) => L.meanSE(x).m);
  const tr = (a) => a.map((x) => Math.max(x, 0));   // truncated at 0 as the fit does
  const rmse = (a) => Math.sqrt(L.sum(tr(a).map((x) => (x - 1) ** 2)) / a.length);
  return {
    p, f, fj, zr: [Math.min(...fl.z), Math.max(...fl.z)],
    rel: Object.fromEntries(IDS.map((id) => [id, L.meanSE(S[id]).m / f])),
    d: { blend: L.paired(S.mq, S.vc), blup: L.paired(S.mqB, S.vcB), tk: L.paired(S.tk, S.vc) },
    dj: SJ.mq.map((x, j) => L.paired(x, SJ.vc[j])), djB: SJ.mqB.map((x, j) => L.paired(x, SJ.vcB[j])), relJ: SJ.vc.map((x, j) => L.meanSE(x).m / fj[j]),
    tau: { vc: L.meanSE(tr(tau.vc)).m, mq: L.meanSE(tr(tau.mq)).m, vcR: rmse(tau.vc), mqR: rmse(tau.mq) },
    zero: { vc: zero.vc / N, mq: zero.mq / N },
  };
}

L.mapWorlds(__filename, worlds, runWorld, jobs, (w) => w.T).then((rows) => {
  const name = (p) => `${p.regime} ${p.noise} ρ=${p.rho} σⱼ×${p.noiseSpread} vol×${p.spread} T=${p.T}${p.minT ? '/' + p.minT : ''}`;
  console.log(`J = ${J}, ${N} draws per world, level MSE of the rates (not balanced) in % of the floor (true K, τ²); Δ = one-step MINQUE − eq. (39), paired ± 2 SE (negative = MINQUE better).`);
  console.log('tk = τ² known (control). τ̂²/τ²: mean of the truncated estimate; rmse: root mean square of (τ̂²/τ² − 1) truncated; τ̂² ≤ 0: share of draws (truncated to 0).');
  console.log('world                                      | z range   | (39)  MQ   tk | Δ blend       | Δ BLUP        | tk − (39)     | τ̂²/τ² (39) MQ | rmse (39) MQ | τ̂²≤0 (39) MQ');
  for (const r of rows) {
    const rel = (id) => (100 * r.rel[id]).toFixed(0).padStart(4), pm = (d) => L.pm(d, 100 / r.f).padEnd(13);
    console.log(`${name(r.p).padEnd(42)} | ${r.zr[0].toFixed(2)}–${r.zr[1].toFixed(2)} | ${rel('vc')} ${rel('mq')} ${rel('tk')} | ${pm(r.d.blend)} | ${pm(r.d.blup)} | ${pm(r.d.tk)} |  ${r.tau.vc.toFixed(2)}  ${r.tau.mq.toFixed(2)}   | ${r.tau.vcR.toFixed(2)} ${r.tau.mqR.toFixed(2)} | ${(100 * r.zero.vc).toFixed(0).padStart(3)}% ${(100 * r.zero.mq).toFixed(0).padStart(3)}%`);
  }
  const tally = (get, sel) => {
    const rs = rows.filter(sel || (() => true));
    let w = 0, b = 0;
    const pts = rs.map((r) => { const d = get(r), g = L.sig(d, 1e-9 * r.f); if (g > 0) w++; else if (g < 0) b++; return 100 * d.m / r.f; });
    return `worse in ${w}, better in ${b}, even in ${rs.length - w - b} of ${rs.length}; mean ${(L.sum(pts) / pts.length).toFixed(2)}, range ${Math.min(...pts).toFixed(1)} to ${Math.max(...pts).toFixed(1)} points of the floor`;
  };
  console.log('\nSummary, blend (MQ − (39), paired):');
  console.log(`  all: ${tally((r) => r.d.blend)}`);
  console.log(`  BLUP all: ${tally((r) => r.d.blup)}`);
  const by = (key, vals) => { for (const v of vals) console.log(`  ${key} = ${v}: blend ${tally((r) => r.d.blend, (r) => r.p[key] === v)}`); };
  by('regime', ['app', 'thesis']); by('noise', Object.keys(noises)); by('spread', [1, 2]); by('T', [3, 5, 8, 10]); by('noiseSpread', [0, 2]); by('rho', [0, 0.3]);
  console.log(`  ragged: blend ${tally((r) => r.d.blend, (r) => r.p.minT > 0)}`);
  console.log(`  control tk − (39): ${tally((r) => r.d.tk)}`);
  // per cohort size (0 smallest … J−1 largest): level MSE ratio MQ/(39) pooled over the worlds of a group (mean over worlds of Δ_j / floor_j)
  console.log('\nPer cohort (0 = smallest volume, 7 = largest): mean over worlds of (MQ − (39))_j in % of the world\'s mean cohort floor MSE; in brackets the (39) MSE of that cohort on the same scale (the floor\'s own is 100 on average).');
  const groups = [['σⱼ×0 app', (r) => r.p.noiseSpread === 0 && r.p.regime === 'app'], ['σⱼ×0 thes', (r) => r.p.noiseSpread === 0 && r.p.regime === 'thesis'], ['σⱼ×0 T=3', (r) => r.p.noiseSpread === 0 && r.p.T === 3 && !r.p.minT], ['σⱼ×0 T=10', (r) => r.p.noiseSpread === 0 && r.p.T === 10], ['σⱼ×0 lomax', (r) => r.p.noiseSpread === 0 && r.p.noise === 'lomax'], ['σⱼ×0 norm', (r) => r.p.noiseSpread === 0 && r.p.noise === 'normal'],
    ['app', (r) => r.p.regime === 'app'], ['thesis', (r) => r.p.regime === 'thesis'], ['T = 3', (r) => r.p.T === 3 && !r.p.minT], ['T = 5', (r) => r.p.T === 5], ['T = 10', (r) => r.p.T === 10], ['ragged', (r) => r.p.minT > 0],
    ['normal', (r) => r.p.noise === 'normal'], ['gamma', (r) => r.p.noise === 'gamma'], ['lomax', (r) => r.p.noise === 'lomax'], ['σⱼ×0', (r) => r.p.noiseSpread === 0], ['σⱼ×2', (r) => r.p.noiseSpread === 2], ['vol×1', (r) => r.p.spread === 1], ['vol×2', (r) => r.p.spread === 2]];
  for (const [g, sel] of groups) {
    const rs = rows.filter(sel);
    const cells = Array.from({ length: J }, (_, j) => {
      // normalised by the world's mean cohort floor (a cohort with a tiny floor, e.g. a low-σⱼ region, would otherwise dominate the ratio)
      const mf = (r) => L.sum(r.fj) / J, d = L.sum(rs.map((r) => 100 * r.dj[j].m / mf(r))) / rs.length, v = L.sum(rs.map((r) => 100 * (r.relJ[j] * r.fj[j]) / mf(r))) / rs.length;
      return `${d.toFixed(1).padStart(5)} [${v.toFixed(0)}]`.padEnd(13);
    });
    console.log(`  ${g.padEnd(8)} (${String(rs.length).padStart(3)} worlds) ${cells.join('')}`);
  }
});
