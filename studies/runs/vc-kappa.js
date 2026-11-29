// The variance blend with a volume-aware noise (S89; PLAN "The variance blend's root issue").
// Bühlmann one level up: the statistic is σ̂ⱼ² = Σₜ wⱼₜ rⱼₜ²/(nⱼ − 1), the class parameters (σⱼ², κⱼ) are
// exchangeable, with σⱼ² the noise variance per unit volume and κⱼ the fourth cumulant per unit volume of a
// cell: Var Xⱼₜ = σⱼ²/wⱼₜ, κ₄(Xⱼₜ) = κⱼ/wⱼₜ³ (the compound-Poisson profile: a cell of volume w is a sum of
// claims from w independent units). Then, exactly (VcW.variance_sigHat, with G the form of σ̂ⱼ²),
//   Var(σ̂ⱼ² | σⱼ², κⱼ) = Aⱼ σⱼ⁴ + Cⱼ κⱼ,  Aⱼ = 2 Σₛᵣ Gₛᵣ²/(wₛwᵣ),  Cⱼ = Σₜ Gₜₜ²/wₜ³
// (equal volumes: Aⱼ = 2/(n − 1), Cⱼ = 1/(n w)). Credibility for σⱼ²: ζⱼ = β²/(β² + Wⱼ) with
//   Wⱼ = E Var(σ̂ⱼ² | ·) = Aⱼ(σ̄⁴ + β²) + Cⱼ κ̄,
// σ̄² = E σⱼ², β² = Var σⱼ², κ̄ = E κⱼ. Moment equations: E σ̂ⱼ² = σ̄², E(σ̂ⱼ² − σ̄²)² = β²(1 + Aⱼ) + Aⱼσ̄⁴ + Cⱼκ̄,
// linear in (β², κ̄): a weighted regression of the squared deviations on (1 + Aⱼ, Cⱼ) across classes, weights
// 1/(β² + Wⱼ)², iterated; σ̄² weighted by 1/(β² + Wⱼ). Truncation at 0 as for τ² (eq. (40)). No floors, no
// rule for zero classes: a small class has a large Cⱼ, so a small ζⱼ whatever its own σ̂ⱼ².
// Variant 'rel': target gⱼ = φ̂·rⱼ (rⱼ the BS rate; σ² ∝ μ is the compound-Poisson variance function with a
// common severity, p = 1), σⱼ² = gⱼθⱼ, E θ = 1, Var θ = b, E κⱼ = s·gⱼ; the same regression on σ̂ⱼ²/gⱼ.
// Compared with corrBS (own-data Wⱼ) and S88's model Wⱼ, on workers' comp held out and in simulated
// compound-Poisson worlds. Run: node studies/runs/vc-kappa.js [draws]
'use strict';
const fs = require('fs'), path = require('path');
const E = require('../../app/engine.js');
const N = +(process.argv[2] || 300);
const sum = (a) => a.reduce((s, x) => s + x, 0);
const q = (a, p) => { const s = [...a].sort((x, y) => x - y); return s[Math.min(s.length - 1, Math.floor(p * s.length))]; };
const qs = (a, d = 2) => [0, 0.1, 0.5, 0.9, 1].map((p) => q(a, p).toFixed(d)).join(' / ');

/** σ̂² of one class and its exact coefficients A, C (years with w = 0 dropped). */
function classStats(x, w) {
  const idx = w.map((v, t) => t).filter((t) => w[t] > 0), n = idx.length, ws = idx.map((t) => w[t]), xs = idx.map((t) => x[t]);
  const W = sum(ws), a = ws.map((v) => v / W), m = sum(xs.map((v, i) => a[i] * v));
  const s2 = n > 1 ? sum(xs.map((v, i) => ws[i] * (v - m) ** 2)) / (n - 1) : NaN;
  // G = Mᵀ D M/(n − 1), M = I − 1aᵀ: G_sr = Σₜ wₜ (δₜₛ − aₛ)(δₜᵣ − aᵣ)/(n − 1)
  const G = (s, r) => (ws[s] * (s === r ? 1 : 0) - ws[s] * a[r] - ws[r] * a[s] + W * a[s] * a[r]) / (n - 1);
  let A = 0, C = 0;
  for (let s = 0; s < n; s++) { C += G(s, s) ** 2 / ws[s] ** 3; for (let r = 0; r < n; r++) A += 2 * G(s, r) ** 2 / (ws[s] * ws[r]); }
  return { s2, A, C, n };
}

/** The moment fit: own σ̂ⱼ², target gⱼ (null: one σ̄²), returns σ̃ⱼ², ζⱼ, β², κ̄. */
function kappaFit(data, rel) {
  const st = data.X.map((x, j) => classStats(x, data.w[j])), J = st.length;
  const ok = st.map((s, j) => j).filter((j) => st[j].n > 1);
  let g = st.map(() => 1), phi = 1;
  if (rel) { const r = E.fitBS(data).rates, wt = data.w.map(sum); phi = sum(ok.map((j) => wt[j] * st[j].s2)) / sum(ok.map((j) => wt[j] * r[j])); g = r.map((x) => phi * x); }
  // relative statistics yⱼ = σ̂ⱼ²/gⱼ: E yⱼ = c (c = σ̄² absolute, 1 relative), Var = b(1 + Aⱼ) + Aⱼc² + Cⱼκ/gⱼ
  const y = st.map((s, j) => s.s2 / g[j]), Cg = st.map((s, j) => s.C / g[j]);
  let b = 0, kap = 0, c = rel ? 1 : sum(ok.map((j) => y[j])) / ok.length, Wv = st.map((s) => s.A * c * c);
  for (let it = 0; it < 50; it++) {
    const pi = ok.map((j) => 1 / Math.max(b + Wv[j], 1e-300));
    if (!rel) c = sum(ok.map((j, i) => pi[i] * y[j])) / sum(pi);
    // weighted LS of dⱼ = (yⱼ − c)² − Aⱼc² on [1 + Aⱼ, Cgⱼ], weights πⱼ²
    let s11 = 0, s12 = 0, s22 = 0, t1 = 0, t2 = 0;
    ok.forEach((j, i) => {
      const w2 = pi[i] * pi[i], d = (y[j] - c) ** 2 - st[j].A * c * c, x1 = 1 + st[j].A, x2 = Cg[j];
      s11 += w2 * x1 * x1; s12 += w2 * x1 * x2; s22 += w2 * x2 * x2; t1 += w2 * x1 * d; t2 += w2 * x2 * d;
    });
    const det = s11 * s22 - s12 * s12;
    let nb = (s22 * t1 - s12 * t2) / det, nk = (s11 * t2 - s12 * t1) / det;
    if (nk < 0) { nk = 0; nb = t1 / s11; }
    if (nb < 0) { nb = 0; nk = Math.max(0, t2 / s22); }
    const done = Math.abs(nb - b) <= 1e-10 * (1 + nb) && Math.abs(nk - kap) <= 1e-10 * (1 + nk);
    b = nb; kap = nk; Wv = st.map((s, j) => s.A * (c * c + b) + Cg[j] * kap);
    if (done) break;
  }
  const zeta = st.map((s, j) => (s.n > 1 && b > 0 ? b / (b + Wv[j]) : 0));
  const s2 = st.map((s, j) => g[j] * (zeta[j] * (s.n > 1 ? y[j] : c) + (1 - zeta[j]) * c));
  return { s2, zeta, beta2: b, kappa: kap, level: c, phi, st };
}

// corrBS on given σ̃ⱼ² (ρ̂ by the pooled moment equation, τ̂² by the thesis estimator on Σ̂), as workerscomp-varW.js.
function blendOn(data, s2, rho0) {
  const { m, wt } = E.cohortMeans(data), J = m.length, T = data.X[0].length, sd = s2.map(Math.sqrt);
  let qn = 0, qa = 0; const S = [];
  for (let i = 0; i < J; i++) { S.push([]); for (let j = 0; j < J; j++) {
    let s = 0, qq = 0;
    for (let t = 0; t < T; t++) { const cc = Math.sqrt(data.w[i][t] * data.w[j][t]); s += cc; qq += cc * (data.X[i][t] - m[i]) * (data.X[j][t] - m[j]); }
    S[i].push(s); if (j > i) { qn += qq; qa += sd[i] * sd[j] * ((T - 2) + s * s / (wt[i] * wt[j])); }
  } }
  const rho = rho0 ? 0 : Math.min(Math.max(qn / qa, 0), 1 - 1e-9);
  const Sig = S.map((row, i) => row.map((x, j) => (i === j ? s2[i] / wt[i] : rho * sd[i] * sd[j] * x / (wt[i] * wt[j]))));
  const t2 = Math.max(E.thesisTau(m, wt, Sig).tau2, 0);
  const K = Sig.map((row, i) => row.map((x, j) => (i === j ? x + t2 : x)));
  const { b, z } = E.bestBlendWeights(K, t2);
  return { rates: E.blend(m, t2 > 0 ? z : z.map(() => 0), b).rates, z, rho };
}
function modelW(data) { // S88: Wⱼ = σ̂⁴·2/(T − 1), the same for all
  const p = E.vcEstimate(data), T = data.X[0].length, J = p.own.length, Wm = p.pooled ** 2 * 2 / (T - 1);
  const b2 = Math.max(0, sum(p.own.map((x) => (x - p.pooled) ** 2)) / (J - 1) - Wm), z = b2 > 0 ? b2 / (b2 + Wm) : 0;
  return p.own.map((x) => z * x + (1 - z) * p.pooled);
}
const FITS = {
  BS: (d) => E.fitBS(d).rates, cBS: (d) => E.fitVC(d).rates, 'pooled σ': (d) => E.fitVC(d, { pooled: true }).rates,
  'model W': (d) => blendOn(d, modelW(d)).rates, 'κ abs': (d) => blendOn(d, kappaFit(d, false).s2).rates,
  'κ rel': (d) => blendOn(d, kappaFit(d, true).s2).rates,
};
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
