// S114: the joint blend of (μⱼ, σⱼ²) (notes/variance-blend.md §3–4) against S89's κ form, in three places:
//  (a) S89's worlds (σⱼ independent of μⱼ, so γ = 0: the joint blend should not lose),
//  (b) frequency-heterogeneity worlds (cohorts differ in claim rate λⱼ, common Lomax severity: σⱼ² ∝ μⱼ, ρ = 1,
//      the notes' §2 world; built here, not in the engine; labelled exploration),
//  (c) workers' comp held out (S89's protocol).
// Columns: BS, κ abs (S89), joint (σ̃ⱼ² from jointFit fed to corrBS), joint μ̃ (the joint blend's own μ̃ⱼ as the rate),
// oracle joint and oracle μ̃ (jointFit with the true population μ̄, τ², σ̄², β², γ, κ̄₃, κ̄₄) and oracle BS (known μ̄, τ², σ̄²):
// oracle μ̃ against oracle BS isolates what the joint structure adds to the mean; the oracle σ̃² is an oracle for σ², not for the rates. Also the MSE of σ̃ⱼ² against the true σⱼ² relative to κ abs.
// Run: node studies/runs/vc-joint.js [draws]
'use strict';
const fs = require('fs'), path = require('path');
const E = require('../../app/engine.js');
const N = +(process.argv[2] || 200);
const sum = (a) => a.reduce((s, x) => s + x, 0);
const q = (a, p) => { const s = [...a].sort((x, y) => x - y); return s[Math.min(s.length - 1, Math.floor(p * s.length))]; };
const { kappaFit, jointFit, blendOn } = require('./vc-kappa-lib.js');
const f1 = (x, d = 1) => x.toFixed(d).padStart(6);

// ---- (c) workers' comp
{
  const rows = fs.readFileSync(path.join(__dirname, '../data/workerscomp.csv'), 'utf8').split('\n')
    .filter((l) => l && !l.startsWith('#') && !l.startsWith('CL')).map((l) => l.split(',').map(Number));
  const cls = [...new Set(rows.map((r) => r[0]))].sort((a, b) => a - b), T = 7;
  const X = cls.map(() => Array(T).fill(0)), W = cls.map(() => Array(T).fill(0));
  for (const [cl, yr, pr, loss] of rows) { const j = cls.indexOf(cl); W[j][yr - 1] = pr / 1e6; X[j][yr - 1] = pr > 0 ? 100 * loss / pr : 0; }
  const cut = (a, t0, t1) => a.map((r) => r.slice(t0, t1));
  const data = { X, w: W }, f = jointFit(data), kf = kappaFit(data, false);
  console.log("Workers' comp, all 7 years");
  console.log(`  μ̄ ${f.level.toPrecision(3)}, τ² ${f.tau2.toPrecision(3)}, σ̄² ${f.sbar.toPrecision(3)}, β² ${f.beta2.toPrecision(3)}, κ̄₄ ${f.kappa4.toPrecision(3)}; γ ${f.gamma.toPrecision(3)}, κ̄₃ ${f.kappa3.toPrecision(3)}, ρ̂ ${f.rho.toFixed(2)}, σ̃² fallback to scalar in ${f.cut} classes`);
  const wt = W.map(sum), order = [...wt.keys()].sort((a, b) => wt[a] - wt[b]), m = E.cohortMeans(data).m;
  console.log('  class payroll   mean |  σ̂ⱼ²  | σ̃² κ abs  joint');
  for (const j of [...order.slice(0, 5), ...order.slice(28, 31), ...order.slice(-3)])
    console.log(`  ${String(cls[j]).padStart(4)} ${wt[j].toFixed(1).padStart(7)}M ${m[j].toFixed(2).padStart(6)} | ${f1(kappaFit(data, false).st[j].s2)} | ${f1(kf.s2[j])} ${f1(f.s2[j])}`);
  const names = ['BS', 'κ abs', 'joint', 'joint μ̃'], tot = names.map(() => [0, 0]), g = [];
  for (const k of [2, 3, 4, 5, 6]) {
    const fit = { X: cut(X, 0, k), w: cut(W, 0, k) }, wtk = fit.w.map(sum), med = q(wtk, 0.5), yk = X.map((r) => r[k]);
    const jf = jointFit(fit); g.push(`${jf.gamma.toFixed(1)}/${jf.kappa3.toFixed(0)}`);
    const R = [E.fitBS(fit).rates, blendOn(fit, kappaFit(fit, false).s2).rates, blendOn(fit, jf.s2).rates, jf.mu];
    R.forEach((rt, i) => [false, true].forEach((small, s) => {
      const w = W.map((r, j) => (!small || wtk[j] < med ? r[k] : 0));
      tot[i][s] += sum(rt.map((x, j) => w[j] * (x - yk[j]) ** 2)) / sum(w);
    }));
  }
  console.log(`  γ̂/κ̄₃ by fit years k = 2..6: ${g.join('  ')}`);
  console.log('  held out (k = 2..6), payroll-weighted MSE relative to BS: all | small');
  names.forEach((n, i) => console.log(`    ${n.padEnd(9)} ${(100 * tot[i][0] / tot[0][0]).toFixed(1).padStart(6)} | ${(100 * tot[i][1] / tot[0][1]).toFixed(1).padStart(6)}`));
}

// ---- simulated worlds
function lomaxK(alpha, lam) { const M = E.lomaxMoments(alpha); return { k2: lam * M.m2, k3: lam * M.m3, k4: lam * M.m4 }; }
/** S89's worlds: per-class true (σⱼ², κ₃ⱼ, κ₄ⱼ) per unit volume; μⱼ independent of σⱼ (γ = 0). */
function s89Truth(world) {
  const p = world.params, s = world.truth.sigmaj2;
  if (p.lomax) { const M = E.lomaxMoments(p.lomax);
    return s.map((x, j) => { const lam = E.claimRate(world, j); return { k3: x ** 1.5 * M.m3 / (Math.sqrt(lam) * M.m2 ** 1.5), k4: x * x * M.m4 / (lam * M.m2 ** 2) }; }); }
  return s.map((x) => ({ k3: 2 * x ** 1.5 * Math.sqrt(SHRINK / p.noiseShape), k4: x * x * 3000 / p.noiseShape }));
}
const SHRINK = E.SHRINK_W0;
function oracleOf(world) {
  const s = world.truth.sigmaj2, J = s.length, sb = sum(s) / J, b2 = sum(s.map((x) => (x - sb) ** 2)) / J, tr = s89Truth(world);
  return { mu: world.truth.mu, tau2: world.truth.tau2, sb, beta2: b2, gamma: 0, k3: sum(tr.map((x) => x.k3)) / J, k4: sum(tr.map((x) => x.k4)) / J };
}

/** (b) Frequency worlds: λⱼ ~ gamma(mean λ̄, CV c) per unit volume, common Lomax(α) severity (scale 1). */
function freqWorld(J, T, alpha, c, lbar, vol, spread, seed) {
  const base = E.makeWorld({ J, T, spread, volume: vol, growth: 0.03, tau: 0.1, sigma: 1 });   // volumes only
  return { J, T, alpha, c, lbar, w: base.w, M: E.lomaxMoments(alpha), seed };
}
function freqDraw(W, r) {
  const { J, T, alpha, c, lbar, M } = W, k = 1 / (c * c), lam = [], X = [], levels = [];
  for (let j = 0; j < J; j++) lam.push(lbar * r.gamma(k) / k);
  for (let j = 0; j < J; j++) {
    levels.push(M.m1 * lam[j]);
    X.push(W.w[j].map((w) => { const n = lam[j] * w; return w > 0 ? (n * M.m1 + Math.sqrt(n * M.m2) * E.claimNoise(r, n, alpha)) / w : 0; }));
  }
  return { levels, lam, data: { X, w: W.w } };
}
function freqOracle(W) {
  const { M, c, lbar } = W, v = c * c * lbar * lbar;
  return { mu: M.m1 * lbar, tau2: M.m1 ** 2 * v, sb: M.m2 * lbar, beta2: M.m2 ** 2 * v, gamma: M.m1 * M.m2 * v, k3: M.m3 * lbar, k4: M.m4 * lbar };
}
const sdist = (s2, tru) => sum(s2.map((x, j) => (x - tru[j]) ** 2)) / s2.length;

function run(label, makeDraw, orc, truthS2) {
  const names = ['BS', 'κ abs', 'joint', 'joint μ̃', 'oracle jt', 'oracle μ̃', 'oracle BS'], acc = names.map(() => 0), vs = [0, 0, 0, 0], rr = [], ww = [];
  const g = [], k3 = [], rh = [], gr = [], kr = []; let cutN = 0, tauZero = 0;
  const r = E.rng(11);
  for (let n = 0; n < N; n++) {
    const { levels, data, truth } = makeDraw(r), ts = truthS2(truth);
    const oc0 = Object.assign({}, orc(truth), E.cohortMeans(data)), kf = kappaFit(data, false), jf = jointFit(data), jo = jointFit(data, { oracle: orc(truth) });
    const R = [E.fitBS(data).rates, blendOn(data, kf.s2).rates, blendOn(data, jf.s2).rates, jf.mu, blendOn(data, jo.s2).rates, jo.mu, oc0.m.map((x, j) => oc0.mu + oc0.tau2 / (oc0.tau2 + oc0.sb / oc0.wt[j]) * (x - oc0.mu))];
    const se = R.map((rt) => E.weightedSE(data, rt, levels));
    se.forEach((x, i) => { acc[i] += x; }); rr.push(se[2] / se[1]); ww.push(se[3] / se[1]);
    [kf.s2, jf.s2, jo.s2].forEach((s2, i) => { vs[i] += sdist(s2, ts); });
    g.push(jf.gamma); k3.push(jf.kappa3); const oc = orc(truth); if (oc.gamma > 0) { gr.push(jf.gamma / oc.gamma); kr.push(jf.kappa3 / oc.k3); } rh.push(jf.rho); cutN += jf.cut; if (jf.tau2 === 0) tauZero++;
  }
  console.log(`  ${label.padEnd(34)} ${acc.map((x) => f1(100 * x / acc[0])).join('')} | vs κ abs per draw: joint median ${(100 * q(rr, 0.5)).toFixed(0)} P90 ${(100 * q(rr, 0.9)).toFixed(0)}, μ̃ median ${(100 * q(ww, 0.5)).toFixed(0)} | σ̃² MSE vs κ abs: joint ${(100 * vs[1] / vs[0]).toFixed(0)}, oracle ${(100 * vs[2] / vs[0]).toFixed(0)}`
    + (gr.length ? ` | γ̂/γ ${q(gr, 0.1).toFixed(1)} / ${q(gr, 0.5).toFixed(1)} / ${q(gr, 0.9).toFixed(1)}, κ̄̂₃/κ̄₃ ${q(kr, 0.1).toFixed(1)} / ${q(kr, 0.5).toFixed(1)} / ${q(kr, 0.9).toFixed(1)}` : '')
    + ` | ρ̂ med ${q(rh, 0.5).toFixed(2)} [${q(rh, 0.1).toFixed(2)}, ${q(rh, 0.9).toFixed(2)}], κ̄₃=0 in ${(100 * k3.filter((x) => x === 0).length / N).toFixed(0)}%, τ̂²=0 in ${(100 * tauZero / N).toFixed(0)}%, fallback ${(cutN / N).toFixed(1)} classes/draw`);
}

console.log(`\n(a) S89's worlds (γ = 0), ${N} draws: rate MSE against the true levels relative to BS; columns BS, κ abs, joint, joint μ̃, oracle joint, oracle μ̃, oracle BS (true μ̄, τ², σ̄²: the fair reference for oracle μ̃)`);
for (const [J, T2] of [[20, 3], [20, 5], [40, 5]]) for (const ns of [0, 1]) for (const kind of ['lomax', 'shrink']) {
  const params = { J, T: T2, spread: 2, noiseSpread: ns, volume: 200, [kind]: kind === 'lomax' ? 5 : true }, world = E.makeWorld(params);
  run(`J=${J} T=${T2} ${kind} σⱼ ×${ns ? '0.5–2' : '1'}`, (r) => { const d = E.draw(world, r); return Object.assign(d, { truth: world }); }, (w) => oracleOf(w), (w) => w.truth.sigmaj2);
}

console.log(`\n(b) frequency worlds (σⱼ² ∝ μⱼ, ρ = 1; exploration), ${N} draws, volume 200 middle, spread 2, λ̄ = 0.05 per unit volume`);
for (const [J, T2, alpha, c] of [[20, 3, 5, 0.5], [20, 5, 5, 0.5], [40, 5, 5, 0.5], [40, 5, 8, 0.5], [40, 5, 5, 1], [40, 5, 8, 1], [40, 8, 5, 0.5]]) {
  const W = freqWorld(J, T2, alpha, c, 0.05, 200, 2, 1);
  run(`J=${J} T=${T2} α=${alpha} CV(λ)=${c}`, (r) => { const d = freqDraw(W, r); return Object.assign(d, { truth: d }); }, () => freqOracle(W), (d) => d.lam.map((l) => W.M.m2 * l));
}
