// S89 (fits in vc-kappa-lib.js): the variance blend with a volume-aware noise of σ̂ⱼ², on workers' comp and in
// simulated compound-Poisson worlds. Run: node studies/runs/vc-kappa.js [draws]
'use strict';
const fs = require('fs'), path = require('path');
const E = require('../../app/engine.js');
const N = +(process.argv[2] || 300);
const sum = (a) => a.reduce((s, x) => s + x, 0);
const q = (a, p) => { const s = [...a].sort((x, y) => x - y); return s[Math.min(s.length - 1, Math.floor(p * s.length))]; };
const qs = (a, d = 2) => [0, 0.1, 0.5, 0.9, 1].map((p) => q(a, p).toFixed(d)).join(' / ');
const { classStats, kappaFit, blendOn, FITS } = require('./vc-kappa-lib.js');
const names = Object.keys(FITS);

// ---- workers' comp
const rows = fs.readFileSync(path.join(__dirname, '../data/workerscomp.csv'), 'utf8').split('\n')
  .filter((l) => l && !l.startsWith('#') && !l.startsWith('CL')).map((l) => l.split(',').map(Number));
const cls = [...new Set(rows.map((r) => r[0]))].sort((a, b) => a - b), T = 7;
const X = cls.map(() => Array(T).fill(0)), W = cls.map(() => Array(T).fill(0));
for (const [cl, yr, pr, loss] of rows) { const j = cls.indexOf(cl); W[j][yr - 1] = pr / 1e6; X[j][yr - 1] = pr > 0 ? 100 * loss / pr : 0; }
const cut = (a, t0, t1) => a.map((r) => r.slice(t0, t1));
{
  const data = { X, w: W }, wt = W.map(sum), m = E.cohortMeans(data).m, vc = E.vcEstimate(data);
  console.log("Workers' comp, all 7 years");
  for (const rel of [false, true]) {
    const f = kappaFit(data, rel);
    console.log(`  κ ${rel ? 'rel' : 'abs'}: level ${f.level.toPrecision(3)}${rel ? ` (φ̂ ${f.phi.toPrecision(3)})` : ''}, β² ${f.beta2.toPrecision(3)}, κ̄ ${f.kappa.toPrecision(3)}, ζⱼ ${qs(f.zeta)}`);
  }
  const fa = kappaFit(data, false), fr = kappaFit(data, true);
  console.log(`  own-W corrBS: β² ${vc.between.toPrecision(3)}, ζⱼ ${qs(vc.zeta)}`);
  console.log('  class   payroll   mean | σ̂ⱼ²   | ζ own  abs  rel | σ̃² own  abs  rel');
  const order = [...wt.keys()].sort((a, b) => wt[a] - wt[b]);
  for (const j of [...order.slice(0, 6), ...order.slice(57, 60), ...order.slice(-3)])
    console.log(`  ${String(cls[j]).padStart(4)} ${wt[j].toFixed(1).padStart(8)}M ${m[j].toFixed(2).padStart(6)} | ${vc.own[j].toFixed(1).padStart(6)} | ${vc.zeta[j].toFixed(2)} ${fa.zeta[j].toFixed(2)} ${fr.zeta[j].toFixed(2)} | ${vc.s2[j].toFixed(1).padStart(6)} ${fa.s2[j].toFixed(1).padStart(6)} ${fr.s2[j].toFixed(1).padStart(6)}`);
  const tot = names.map(() => [0, 0]);
  for (const k of [2, 3, 4, 5, 6]) {
    const fit = { X: cut(X, 0, k), w: cut(W, 0, k) }, wtk = fit.w.map(sum), med = q(wtk, 0.5), yk = X.map((r) => r[k]);
    names.forEach((n, i) => {
      const R = FITS[n](fit);
      [false, true].forEach((small, s) => {
        const w = W.map((r, j) => (!small || wtk[j] < med ? r[k] : 0));
        tot[i][s] += sum(R.map((x, j) => w[j] * (x - yk[j]) ** 2)) / sum(w);
      });
    });
  }
  console.log('  held out (fit years 1..k, predict k + 1, k = 2..6, summed), payroll-weighted MSE relative to BS: all | small');
  names.forEach((n, i) => console.log(`    ${n.padEnd(9)} ${(100 * tot[i][0] / tot[0][0]).toFixed(1).padStart(6)} | ${(100 * tot[i][1] / tot[0][1]).toFixed(1).padStart(6)}`));
}

// ---- simulated compound-Poisson worlds (truth known): Lomax claims α = 5 (finite κ), or gamma noise whose
// shape grows with the volume (shrink), unequal volumes; MSE of the rates against the true levels, relative to BS.
console.log(`\nSimulated worlds, ${N} draws; volume-weighted MSE of the rates against the true levels, relative to BS`);
console.log(`  ${'world'.padEnd(36)} ${names.map((n) => n.padStart(6)).join(' ')}`);
const worlds = [];
for (const [J, T2] of [[20, 3], [20, 5], [40, 5]]) for (const ns of [0, 1]) for (const kind of ['lomax', 'shrink'])
  worlds.push({ label: `J=${J} T=${T2} ${kind} σⱼ ×${ns ? '0.5–2' : '1'}`, params: { J, T: T2, spread: 2, noiseSpread: ns, volume: 200, [kind]: kind === 'lomax' ? 5 : true } });
// True κⱼ per unit volume: Lomax, κ₄(ε) = E Y⁴/(λⱼw (E Y²)²), so κⱼ = σⱼ⁴ E Y⁴/(λⱼ (E Y²)²); shrink, ε = (G − k)/√k
// with k = k₀w/500, κ₄(ε) = 6/k, so κⱼ = σⱼ⁴·3000/k₀. Oracle: ζⱼ from the true σ̄², β², κ̄ (population over classes).
function trueKappa(world) {
  const s = world.truth.sigmaj2, p = world.params;
  if (p.lomax) { const M = E.lomaxMoments(p.lomax), mu = world.truth.mu; return s.map((x) => x * x * M.m4 / ((mu * mu * (M.m2 / (M.m1 * M.m1)) / x) * M.m2 * M.m2)); }
  return s.map((x) => x * x * 3000 / p.noiseShape);
}
function oracleS2(data, world) {
  const s = world.truth.sigmaj2, J = s.length, sb = sum(s) / J, b2 = sum(s.map((x) => (x - sb) ** 2)) / J, kb = sum(trueKappa(world)) / J;
  return data.X.map((x, j) => {
    const st = classStats(x, data.w[j]), Wj = st.A * (sb * sb + b2) + st.C * kb, z = b2 > 0 ? b2 / (b2 + Wj) : 0;
    return z * st.s2 + (1 - z) * sb;
  });
}
console.log(`  ${''.padEnd(44)} (oracle: ζⱼ from the true σ̄², β², κ̄; κ̂ fit: median estimates against the truth)`);
for (const wd of worlds) {
  const world = E.makeWorld(wd.params), r = E.rng(11), acc = names.map(() => 0), kt = sum(trueKappa(world)) / wd.params.J;
  const s = world.truth.sigmaj2, sb = sum(s) / s.length, bt = sum(s.map((x) => (x - sb) ** 2)) / s.length;
  let orc = 0; const kh = [], bh = [], zh = [];
  for (let n = 0; n < N; n++) {
    const { levels, data } = E.draw(world, r);
    names.forEach((nm, i) => { acc[i] += E.weightedSE(data, FITS[nm](data), levels); });
    orc += E.weightedSE(data, blendOn(data, oracleS2(data, world)).rates, levels);
    const f = kappaFit(data, false); kh.push(f.kappa); bh.push(f.beta2); zh.push(f.zeta[0]);
  }
  console.log(`  ${wd.label.padEnd(36)} ${acc.map((x) => (100 * x / acc[0]).toFixed(1).padStart(6)).join(' ')} | oracle ${(100 * orc / acc[0]).toFixed(1)}` +
    ` | κ̄ ${kt.toPrecision(3)} → ${q(kh, 0.5).toPrecision(3)} (0 in ${(100 * kh.filter((x) => x === 0).length / N).toFixed(0)}%), β² ${bt.toPrecision(3)} → ${q(bh, 0.5).toPrecision(3)}, ζ smallest ${q(zh, 0.5).toFixed(2)}`);
}
