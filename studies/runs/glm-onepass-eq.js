// S214, closed forms. Run: node studies/runs/glm-onepass-eq.js > studies/runs/glm-onepass-eq.out.txt
// Columns: n per cell; naive τ̂²/τ² simulated; its closed form; corrected τ̂²/τ² simulated.
// naive vs corrected tau2 with EXACTLY equal volumes, known sigma2, additive residuals (e = ybar - cell mean, m = 1): closed forms
const E = require('../../app/engine.js');
const C = 20, tau2 = 0.25, v = 0.25, g = E.rng(5);
for (const n of [2, 5, 10]) { let a = 0, b = 0; const R = 40000, K = C * n;
  for (let r = 0; r < R; r++) { let Q = 0; for (let c = 0; c < C; c++) { const x = Array.from({ length: n }, () => Math.sqrt(tau2 + v) * g.skewed(4)); const m = x.reduce((s, y) => s + y, 0) / n; for (const y of x) Q += (y - m) ** 2; }
    a += Q / (K - 1) - v; b += (Q - (K - C) * v) / (K - C); }
  console.log(n, (a / R / tau2).toFixed(3), ((tau2 * (K - C) - v * (C - 1)) / (K - 1) / tau2).toFixed(3), (b / R / tau2).toFixed(3)); }
