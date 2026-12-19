// Monthly tab UI: the world, the draw, the fits, the many-draws panel, the rolling-origin comparison and the
// "Estimated ultimates" card. Moved out of index.html (PLAN-ultimates R2). The page passes its helpers once
// through init and gets back { start, redraw } for its WORLDS table; the maths lives in monthly.js and monthly-ultimates.js.
'use strict';
(function (root) {
  function init(ctx) {
    const { $, el, cssVar, niceTicks, legend, download, esc, pct, lean, showTip, hideTip, warnBlock } = ctx;
  // ---------- monthly cohorts (app/monthly.js: world, then the fit from the data alone)
  const MO = window.Monthly;
  const ms = { J: 4, Y: 2, phi: 0.6, volume: 'seasonal', method: 'profile', seed: 1, indexYears: 0, indexNoise: 1, psd: true };
  const M_SLIDERS = [
    { key: 'J', label: 'Cohorts', min: 2, max: 6, step: 1, fmt: (v) => v },
    { key: 'Y', label: 'Years of monthly data', min: 1, max: 4, step: 1, fmt: (v) => v },
    { key: 'phi', label: 'Factor persistence φ <span class="sub">(AR(1), per month)</span>', min: 0, max: 0.95, step: 0.05, fmt: (v) => v.toFixed(2) },
  ];
  const M_INDEX = [
    { key: 'indexYears', label: 'Index years before the data', min: 0, max: 20, step: 1, fmt: (v) => (v ? v : 'none') },
    { key: 'indexNoise', label: 'Index noise <span class="sub">(variance ÷ factor variance γ)</span>', min: 0.25, max: 4, step: 0.25, fmt: (v) => '×' + v.toFixed(2) },
  ];
  for (const s of M_SLIDERS.concat(M_INDEX)) {
    const row = document.createElement('div'); row.className = 'row';
    const id = 'ms-' + s.key;
    row.innerHTML = `<label for="${id}">${s.label}</label><input type="range" id="${id}" min="${s.min}" max="${s.max}" step="${s.step}" value="${ms[s.key]}"><output></output>`;
    $(M_INDEX.includes(s) ? 'm-index-sliders' : 'm-sliders').appendChild(row);
    const inp = row.querySelector('input'), out = row.querySelector('output');
    const show = () => { out.textContent = s.fmt(+inp.value); };
    show();
    inp.addEventListener('input', () => { ms[s.key] = +inp.value; show(); mUpdate(); });
  }
  $('m-volume').addEventListener('change', (e) => { ms.volume = e.target.value; mUpdate(); });
  $('m-method').addEventListener('change', (e) => { ms.method = e.target.value; mUpdate(); });
  $('m-psd').addEventListener('change', (e) => { ms.psd = e.target.value === 'psd'; mRenderDraw(); });
  const mSeed = $('m-seed');
  $('m-draw').addEventListener('click', () => { ms.seed++; mSeed.value = ms.seed; mRenderDraw(); });
  mSeed.addEventListener('change', () => {
    const v = Math.floor(+mSeed.value);
    ms.seed = Number.isFinite(v) && v >= 0 ? v : 1; mSeed.value = ms.seed; mRenderDraw();
  });
  let mWorld = null, mData = null, mFloor = null;
  const trueTab = (w) => ({ phi: w.truth.phi, A: w.truth.A, C: w.truth.C, s2: w.truth.s2 });
  const fitTab = (w, f) => (f.singular ? null : MO.predictor(w.J, w.Y, w.w, { phi: f.phi, A: f.A, C: f.C, s2: f.s2 }));
  const futW = (w) => w.wFuture.map((row) => row.reduce((a, x) => a + x, 0));
  $('m-csv').addEventListener('click', () => { if (mData) download(`credibility-monthly-seed${ms.seed}.csv`, MO.toCSV(mData)); });
  const mOpts = (w) => Object.assign(ms.method === 'given' ? { phi: w.truth.phi } : { phiMethod: ms.method }, { psd: ms.psd });
  const f3 = (x) => (Number.isFinite(x) ? (Math.abs(x) >= 1 ? x.toFixed(1) : x.toPrecision(2)) : '–');
  const leanLink = (name) => (name ? lean(name) : '');

  function mRenderDraw() {
    const w = mWorld, drawn = MO.drawFuture(w, MO.rng(ms.seed)), d = drawn.data, J = w.J;
    mData = d;
    const f = MO.fit(d, mOpts(w));
    const prof = ms.method === 'profile' ? { phi: f.phi, curve: f.curve } : (w.Y > 1 ? MO.phiProfile(d) : { phi: NaN, curve: [] });
    const mom = w.Y > 1 ? MO.phiHat(d).phi : NaN, idx = d.index ? MO.phiIndex(d).phi : NaN;
    const ph = (x) => (Number.isFinite(x) ? x.toFixed(2) : '–');
    $('m-phi').innerHTML = `<p class="sub" style="margin:8px 0 0">True φ = <b>${w.truth.phi.toFixed(2)}</b> · profile φ̂ = <b>${ph(prof.phi)}</b> · year-on-year φ̂ = <b>${ph(mom)}</b>${d.index ? ` · index φ̂ = <b>${ph(idx)}</b> (${d.index.length} months)` : ''}. ${J} cohorts × ${12 * w.Y} months = ${J * 12 * w.Y} cells. The curve: the share of the centred cross-products that MINQUE given φ explains; the profile φ̂ is its maximum.</p>`;
    // profile curve
    const C = { truth: cssVar('--truth'), fit: cssVar('--fit'), ref: cssVar('--ref'), surface: cssVar('--surface') };
    const svg = $('m-curve'); svg.innerHTML = '';
    const pts = prof.curve.filter((c) => Number.isFinite(c.share));
    const cIdx = cssVar('--floor');
    legend($('m-legend-curve'), pts.length ? [['Explained share', C.fit, 'bar'], ['True φ', C.truth, 'ring'], ['Profile φ̂', C.fit], ['Year-on-year φ̂', C.ref]].concat(d.index ? [['Index φ̂', cIdx]] : []) : []);
    if (pts.length) {
      const W = svg.clientWidth || 360, H = 150, left = 40, right = 10, top = 10, bot = 22;
      svg.setAttribute('viewBox', `0 0 ${W} ${H}`); svg.setAttribute('height', H);
      let lo = Math.min(...pts.map((c) => c.share)), hi = Math.max(...pts.map((c) => c.share));
      const pad = 0.08 * (hi - lo || 0.01); lo -= pad; hi += pad;
      const x = (v) => left + v * (W - left - right), y = (v) => top + (hi - v) / (hi - lo) * (H - top - bot);
      for (const t of niceTicks(lo, hi, 3)) {
        el('line', { x1: left, x2: W - right, y1: y(t), y2: y(t), class: 'gridline' }, svg);
        const tx = el('text', { x: left - 4, y: y(t) + 4, 'text-anchor': 'end' }, svg); tx.textContent = pct(t, hi - lo < 0.05 ? 1 : 0);
      }
      for (const t of [0, 0.25, 0.5, 0.75, 1]) { const tx = el('text', { x: x(t), y: H - 6, 'text-anchor': 'middle' }, svg); tx.textContent = t; }
      el('line', { x1: x(w.truth.phi), x2: x(w.truth.phi), y1: top, y2: H - bot, stroke: C.truth, 'stroke-dasharray': '3 3' }, svg);
      el('path', { d: pts.map((c, k) => `${k ? 'L' : 'M'}${x(c.phi).toFixed(1)},${y(c.share).toFixed(1)}`).join(''), fill: 'none', stroke: C.fit, 'stroke-width': 2 }, svg);
      const at = (phi) => { // the curve at φ, by linear interpolation
        const k = pts.findIndex((c) => c.phi >= phi);
        if (k < 0) return pts[pts.length - 1].share;
        if (k === 0) return pts[0].share;
        const a = pts[k - 1], b = pts[k]; return a.share + (b.share - a.share) * (phi - a.phi) / (b.phi - a.phi);
      };
      if (Number.isFinite(idx)) el('circle', { cx: x(idx), cy: y(at(idx)), r: 5, fill: cIdx, stroke: C.surface, 'stroke-width': 2 }, svg);
      if (Number.isFinite(mom)) el('circle', { cx: x(mom), cy: y(at(mom)), r: 5, fill: C.ref, stroke: C.surface, 'stroke-width': 2 }, svg);
      if (Number.isFinite(prof.phi)) el('circle', { cx: x(prof.phi), cy: y(at(prof.phi)), r: 5, fill: C.fit, stroke: C.surface, 'stroke-width': 2 }, svg);
    } else { svg.setAttribute('height', 0); }
    // warnings
    warnBlock($('m-warn'), f.warnings.map((m) => `${esc(m.text)} ${leanLink(m.lean)}`));
    // fitted tables against the truth
    const t = w.truth;
    const mat = (title, F, T, note) => {
      let h = `<p class="sub" style="margin:10px 0 4px"><b>${title}</b> ${note || ''}</p><div class="tablewrap"><table class="mtab"><thead><tr><th></th>${F.map((_, j) => `<th>${j + 1}</th>`).join('')}</tr></thead><tbody>`;
      for (let i = 0; i < J; i++) {
        h += `<tr><td>${i + 1}</td>`;
        for (let j = 0; j < J; j++) h += j < i ? '<td></td>' : `<td>${f3(F[i][j])}<span class="sub">${f3(T[i][j])}</span></td>`;
        h += '</tr>';
      }
      return h + '</tbody></table></div>';
    };
    $('m-tables').innerHTML = (f.singular ? '' :
      mat('Factor γλλᵀ', f.A, t.A, '(fit; true value below, cohort × cohort)') +
      mat('Shock C', f.C, t.C, '(the month’s common shock)') +
      `<p class="sub" style="margin:10px 0 4px"><b>Process noise s²</b> (per unit volume)</p><div class="tablewrap"><table class="mtab"><thead><tr><th>Cohort</th>${f.s2.map((_, j) => `<th>${j + 1}</th>`).join('')}</tr></thead><tbody>` +
      `<tr><td>Fit</td>${f.s2.map((x) => `<td>${f3(x)}</td>`).join('')}</tr><tr><td>True</td>${t.s2.map((x) => `<td>${f3(x)}</td>`).join('')}</tr></tbody></table></div>` +
      `<p class="sub" style="margin:6px 0 0">${ms.psd ? 'Constrained: the unbiased MINQUE projected onto valid tables (γλλᵀ and C positive semidefinite, s² ≥ 0) in its own least-squares metric. Biased, but far smaller errors (see Many draws).' : 'MINQUE is unbiased, not constrained: a fitted variance can come out negative in one draw.'} The loadings λⱼ = ${t.load.map((x) => x.toFixed(2)).join(', ')} and γ = ${t.gamma} are the truth behind γλλᵀ; τ² = ${t.tau2} is not estimated.</p>`);
    const hc = ms.psd ? MO.hNormCheck(w, f) : null, g3 = (x) => x.toPrecision(3);
    if (hc) $('m-tables').insertAdjacentHTML('beforeend', `<div class="expect"><b>Check, this draw</b> (uses the truth): distance to the true parameters in the fit's own metric ‖v‖²<sub>H</sub> = vᵀHv. Unbiased ‖θ̂ − θ‖²<sub>H</sub> = ${g3(hc.unbiased)}; projected ‖p − θ‖²<sub>H</sub> = ${g3(hc.projected)} (×${(hc.projected / hc.unbiased).toFixed(2)}); moved ‖θ̂ − p‖²<sub>H</sub> = ${g3(hc.moved)}. Projected + moved ≤ unbiased holds in every draw ${hc.slack >= -1e-6 * hc.unbiased ? '✓' : '✗ (solver tolerance)'} <span class="badge proved">proved</span> ${lean('ConeProjection.hsq_proj_add_le')}: the valid tables are convex and contain the truth.</div>`);
    $('m-steps').innerHTML = '<p class="sub" style="margin:10px 0 2px"><b>Fitting steps</b></p>' + f.steps.map((s) => {
      const badge = s.badge === 'proved' ? '<span class="badge proved">proved</span>' : '<span class="badge open">not proved yet</span>';
      return `<div class="step"><div class="step-head"><span class="step-name">${esc(s.name)}${s.value !== undefined && Number.isFinite(s.value) ? ': ' + s.value.toFixed(2) : ''}</span>${badge}</div>${s.lean ? `<div class="sub">${leanLink(s.lean)}</div>` : ''}</div>`;
    }).join('') + '<p class="sub" style="margin:4px 0 0">The MINQUE step is proved unbiased for the true φ; with φ̂ plugged in it is not (φ̂ is a nonlinear function of the data).</p>';
    mRenderPremium(w, drawn, f);
  }

  // premium for the next 12 months: the best linear unbiased predictor with the fitted tables
  function mRenderPremium(w, drawn, f) {
    if (w.Y < 2) { $('m-prem').innerHTML = ''; return; }
    const P = fitTab(w, f), pr = P ? P.predict(drawn.data.X) : null, fl = mFloor.predict(drawn.data.X), last = MO.lastYear(drawn.data);
    const wt = futW(w), W = wt.reduce((a, x) => a + x, 0), err = (v) => (v ? pct(Math.sqrt(v.reduce((a, x, j) => a + wt[j] * (x - drawn.target[j]) ** 2, 0) / W), 1) : '–');
    $('m-prem').innerHTML = `<p class="sub" style="margin:14px 0 4px"><b>Premium: the next 12 months</b> <span class="badge proved">proved</span> ${lean('Factor.blup_season_optimal')}: the best linear unbiased predictor of each cohort's mean over the next 12 months, with the season as fixed effects, for the fitted tables (τ² drops out: the cohort level is part of the season). The world then draws those months.</p>` +
      `<table><thead><tr><th>Cohort</th><th>Next 12 months</th><th>Fit</th><th>Floor</th><th>Last year</th><th>Floor typ. err.</th></tr></thead><tbody>` +
      drawn.target.map((y, j) => `<tr><td>${j + 1}</td><td>${y.toFixed(3)}</td><td>${pr ? pr[j].toFixed(3) : '–'}</td><td>${fl[j].toFixed(3)}</td><td>${last[j].toFixed(3)}</td><td>${pct(Math.sqrt(mFloor.mse[j]), 1)}</td></tr>`).join('') +
      `<tr><td>Error</td><td></td><td>${err(pr)}</td><td>${err(fl)}</td><td>${err(last)}</td><td></td></tr></tbody></table>` +
      `<p class="sub" style="margin:6px 0 0">${P ? '' : '<b>No fitted premium:</b> the fitted table K̂ is not positive definite (unbiased tables usually are not; choose valid tables). '}${ms.psd && !f.singular && MO.sZeroCohorts(f).length ? `ŝⱼ² clipped to 0 for cohort ${MO.sZeroCohorts(f).map((j) => j + 1).join(', ')}: K̂ ≻ 0 is then not guaranteed${P ? ', but here it is positive definite' : ''}. ` : ''}Floor: the same predictor with the true tables, a benchmark, never a fit; its typical error √(dᵀKd − 2dᵀℓ + v) is exact (${lean('Factor.predMse_blup')}). Last year: each cohort's mean over its last 12 months, also unbiased, so never better than the floor in expectation. Error row: this draw, root of the volume-weighted mean square, in % of the rate.</p>`;
  }

  // many draws: φ̂ by both methods, and the fitted tables with φ̂ against the oracle φ
  const MN = 200, MCHUNK = 8;
  let mJob = 0;
  function mRenderMany() {
    const my = ++mJob, w = mWorld, r = MO.rng((ms.seed * 7919 + 17) >>> 0);
    const acc = { prof: [], mom: [], idx: [], err: {}, prem: {}, notPD: {}, hc: {}, sZero: {} };
    const wt = futW(w), W = wt.reduce((a, x) => a + x, 0);
    const score = (key, pr, tg) => { (acc.prem[key] = acc.prem[key] || []).push(pr ? pr.reduce((a, x, j) => a + wt[j] * (x - tg[j]) ** 2, 0) / W : NaN); };
    const push = (key, f) => { if (!f.singular) (acc.err[key] = acc.err[key] || []).push(relErr(f)); };
    if (w.Y < 2) {
      $('m-hist').innerHTML = ''; $('m-hist').setAttribute('height', 0); $('m-legend-hist').innerHTML = '';
      $('m-many-sub').textContent = 'With one year no second moment is estimable under a cohort season: add a year.';
      $('m-many').innerHTML = ''; $('m-prem-many').innerHTML = ''; return;
    }
    const relErr = (f) => { // relative RMS error of γλλᵀ, C and s² in one draw (entries on and above the diagonal)
      const out = {};
      for (const k of ['A', 'C']) {
        let se = 0, ss = 0;
        for (let i = 0; i < w.J; i++) for (let j = i; j < w.J; j++) { se += (f[k][i][j] - w.truth[k][i][j]) ** 2; ss += w.truth[k][i][j] ** 2; }
        out[k] = Math.sqrt(se / ss);
      }
      out.s = Math.sqrt(f.s2.reduce((a, x, j) => a + (x - w.truth.s2[j]) ** 2, 0) / w.truth.s2.reduce((a, x) => a + x * x, 0));
      return out;
    };
    let done = 0;
    $('m-many-sub').textContent = `Computing ${MN} draws…`;
    const step = () => {
      if (my !== mJob) return;
      for (let k = 0; k < MCHUNK && done < MN; k++, done++) {
        const drawn = MO.drawFuture(w, r), d = drawn.data, fp = MO.fit(d);
        score('floor', mFloor.predict(d.X), drawn.target); score('last', MO.lastYear(d), drawn.target);
        acc.prof.push(fp.phi); acc.mom.push(MO.phiHat(d).phi);
        const phis = [['prof', fp.phi], ['oracle', w.truth.phi]];
        if (d.index) { const pi = MO.phiIndex(d).phi; acc.idx.push(pi); phis.splice(1, 0, ['idx', pi]); }
        for (const [key, phi] of phis) if (Number.isFinite(phi)) {
          for (const [suf, psd] of [['U', false], ['P', true]]) {
            const f = MO.fit(d, { phi, psd }), P = fitTab(w, f);
            push(key + suf, f);
            if (psd) { const c = MO.hNormCheck(w, f); if (c) (acc.hc[key] = acc.hc[key] || []).push(c); }
            if (!P) acc.notPD[key + suf] = (acc.notPD[key + suf] || 0) + 1;
            if (psd && !f.singular && MO.sZeroCohorts(f).length) acc.sZero[key] = (acc.sZero[key] || 0) + 1;
            score(key + suf, P ? P.predict(d.X) : null, drawn.target);
          }
        }
      }
      $('m-many-sub').textContent = `Computing ${done} / ${MN} draws…`;
      if (done < MN) { setTimeout(step, 0); return; }
      mDrawMany(acc);
    };
    setTimeout(step, 0);
  }
  function mDrawMany(acc) {
    const w = mWorld, phi = w.truth.phi, C = { fit: cssVar('--fit'), ref: cssVar('--ref'), truth: cssVar('--truth') };
    const q = (a, p) => { const s = a.filter(Number.isFinite).sort((x, y) => x - y); return s.length ? s[Math.floor(p * (s.length - 1))] : NaN; };
    const rmse = (a) => { const s = a.filter(Number.isFinite); return Math.sqrt(s.reduce((t, x) => t + (x - phi) ** 2, 0) / s.length); };
    const rows = [{ label: 'Profile', color: C.fit, v: acc.prof }, { label: 'Year-on-year', color: C.ref, v: acc.mom }]
      .concat(acc.idx.length ? [{ label: 'Index', color: cssVar('--floor'), v: acc.idx }] : []);
    $('m-many-sub').innerHTML = `${MN} draws of this world, true φ = ${phi.toFixed(2)} (dashed). Bins of width 0.05.`;
    legend($('m-legend-hist'), rows.map((row) => [row.label + ' φ̂', row.color, 'bar']));
    const svg = $('m-hist'); svg.innerHTML = '';
    const W = svg.clientWidth || 360, left = 84, right = 10, rowH = 64, top = 6, H = top + rows.length * rowH + 20, nb = 20;
    svg.setAttribute('viewBox', `0 0 ${W} ${H}`); svg.setAttribute('height', H);
    const x = (v) => left + v * (W - left - right), bw = (W - left - right) / nb;
    const counts = rows.map((row) => { const c = new Array(nb).fill(0); row.v.forEach((v) => { if (Number.isFinite(v)) c[Math.min(nb - 1, Math.max(0, Math.floor(v * nb)))]++; }); return c; });
    const cmax = Math.max(...counts.flat(), 1);
    rows.forEach((row, k) => {
      const base = top + (k + 1) * rowH - 6;
      el('line', { x1: left, x2: W - right, y1: base, y2: base, class: 'axis' }, svg);
      const lab = el('text', { x: 0, y: base - rowH / 2 + 8 }, svg); lab.textContent = row.label;
      counts[k].forEach((c, b) => {
        if (!c) return;
        const h = c / cmax * (rowH - 14);
        const bar = el('rect', { x: x(b / nb) + 1, y: base - h, width: Math.max(bw - 2, 1), height: h, rx: 2, fill: row.color }, svg);
        const html = `<b>${row.label} φ̂</b> in [${(b / nb).toFixed(2)}, ${((b + 1) / nb).toFixed(2)}): ${c} of ${row.v.length} draws`;
        bar.addEventListener('pointerenter', (e) => showTip(html, e));
        bar.addEventListener('pointermove', (e) => showTip(html, e));
        bar.addEventListener('pointerdown', (e) => showTip(html, e));
        bar.addEventListener('pointerleave', hideTip);
      });
    });
    el('line', { x1: x(phi), x2: x(phi), y1: top, y2: H - 20, stroke: C.truth, 'stroke-dasharray': '3 3' }, svg);
    for (const t of [0, 0.25, 0.5, 0.75, 1]) { const tx = el('text', { x: x(t), y: H - 4, 'text-anchor': 'middle' }, svg); tx.textContent = t; }
    const mErr = (list, k) => (list.length ? pct(q(list.map((e) => e[k]), 0.5), 0) : '–');
    $('m-many').innerHTML = `<table><thead><tr><th>φ̂</th><th>Quartiles</th><th>RMSE</th></tr></thead><tbody>` +
      rows.map((row) => `<tr><td>${row.label}</td><td>${[0.25, 0.5, 0.75].map((p) => q(row.v, p).toFixed(2)).join(' / ')}</td><td>${rmse(row.v).toFixed(2)}</td></tr>`).join('') +
      `</tbody></table><p class="sub" style="margin:10px 0 4px"><b>The price of estimating φ</b>: relative error of the fitted tables (root mean square over the entries, relative to the true entries; median over draws), MINQUE given each φ̂ against MINQUE given the true φ, unbiased and constrained to valid tables. φ̂ near 0 or 1 makes the system nearly singular, and those draws explode, hence the median.</p>` +
      `<table><thead><tr><th>MINQUE given</th><th>Tables</th><th>γλλᵀ</th><th>C</th><th>s²</th></tr></thead><tbody>` +
      [['Profile φ̂', 'prof']].concat(acc.idx.length ? [['Index φ̂', 'idx']] : []).concat([['True φ (oracle)', 'oracle']]).flatMap(([lab, key]) =>
        [['unbiased', key + 'U'], ['valid', key + 'P']].map(([t, k], n) => { const l = acc.err[k] || []; return `<tr><td>${n ? '' : lab}</td><td>${t}</td><td>${mErr(l, 'A')}</td><td>${mErr(l, 'C')}</td><td>${mErr(l, 's')}</td></tr>`; })).join('') +
      `</tbody></table><p class="sub" style="margin:6px 0 0">Why φ̂ is so noisy with two years: the factor is one series shared by all cohorts, and the season takes one mean per calendar month, so two years leave about 12 year-on-year differences of that one series. Even with the factor path observed without noise, φ̂ then has RMSE about 0.26 at φ = 0.6 (0.17 with three years, 0.12 with five). More cohorts do not help; more years, or φ from a longer external index, do: with a 10-year index (noise ×1) φ̂ has RMSE about 0.19 and the error of γλλᵀ comes close to the oracle's.</p>`;
    // the H-norm check over many draws (ConeProjection.hsq_proj_add_le)
    const hcLine = [['profile φ̂', 'prof'], ['index φ̂', 'idx'], ['true φ', 'oracle']].filter(([, k]) => acc.hc[k]).map(([lab, k]) => {
      const L = acc.hc[k], ok = L.filter((c) => c.slack >= -1e-6 * c.unbiased).length;
      return `${lab}: ${ok} of ${L.length} draws, median ratio ${q(L.map((c) => c.projected / c.unbiased), 0.5).toFixed(2)}`;
    }).join('; ');
    $('m-many').insertAdjacentHTML('beforeend', `<div class="expect"><b>Check over these draws</b>: projected tables no further from the truth than the unbiased ones in the H-norm, ‖p − θ‖²<sub>H</sub> + ‖θ̂ − p‖²<sub>H</sub> ≤ ‖θ̂ − θ‖²<sub>H</sub> (<span class="badge proved">proved</span> ${lean('ConeProjection.hsq_proj_add_le')}; its mean is ${lean('ConeProjection.integral_hsq_proj_le')}). ${hcLine}. The ratio is ‖p − θ‖²<sub>H</sub> / ‖θ̂ − θ‖²<sub>H</sub>. The H-norm is the fit's own metric, so a table entry can still get worse; the table error above is the plain relative one.</div>`);
    // premium over many draws: typical error against the world's next 12 months
    const typ = (key) => {
      const v = (acc.prem[key] || []).filter(Number.isFinite);
      if (!v.length) return { r: NaN, e: NaN, n: 0 };
      const m = v.reduce((a, x) => a + x, 0) / v.length, sd = Math.sqrt(v.reduce((a, x) => a + (x - m) ** 2, 0) / v.length) / Math.sqrt(v.length);
      return { r: Math.sqrt(m), e: sd / Math.sqrt(m), n: v.length }; // ±1 SE of the root (delta method)
    };
    const wt = futW(w), WT = wt.reduce((a, x) => a + x, 0);
    const theory = Math.sqrt(mFloor.mse.reduce((a, x, j) => a + wt[j] * x, 0) / WT);
    const excess = (key) => { // paired: mean of (MSE − floor MSE) over the same draws, relative to the floor's MSE
      const a = acc.prem[key] || [], f = acc.prem.floor, dd = [], ff = [];
      a.forEach((x, k) => { if (Number.isFinite(x)) { dd.push(x - f[k]); ff.push(f[k]); } });
      if (!dd.length) return '';
      const mf = ff.reduce((s, x) => s + x, 0) / ff.length, md = dd.reduce((s, x) => s + x, 0) / dd.length;
      const se = Math.sqrt(dd.reduce((s, x) => s + (x - md) ** 2, 0) / dd.length / dd.length);
      return `${md >= 0 ? '+' : ''}${pct(md / mf, 1)} ± ${pct(2 * se / mf, 1)}`;
    };
    const row = (lab, key, note) => { const t = typ(key); return `<tr><td>${lab}</td><td>${Number.isFinite(t.r) ? pct(t.r, 2) : '–'}</td><td>${key === 'floor' ? '—' : excess(key)}</td><td>${note || ''}</td></tr>`; };
    const na = (key) => {
      const parts = [];
      if (acc.notPD[key]) parts.push(`no premium (K̂ not PD) in ${pct(acc.notPD[key] / MN, 0)}`);
      else if (key.endsWith('P')) parts.push('no premium in 0%');
      if (key.endsWith('P')) parts.push(`some ŝⱼ² = 0 in ${pct((acc.sZero[key.slice(0, -1)] || 0) / MN, 0)}`);
      return parts.join('; ');
    };
    $('m-prem-many').innerHTML = `<p class="sub" style="margin:14px 0 4px"><b>Premium over many draws</b>: typical error of the predicted next-12-month mean against the world's outcome (root of the volume-weighted mean square, % of the rate), ${MN} draws, and its mean squared error above the floor's on the same draws (paired, ±2 SE). A row with K̂ not positive definite scores only its other draws.</p>` +
      `<table><thead><tr><th>Predictor</th><th>Typ. error</th><th>MSE above floor</th><th></th></tr></thead><tbody>` +
      row('Floor (true tables)', 'floor', `theory ${pct(theory, 2)} (±${pct(2 * typ('floor').e, 2)})`) +
      [['Profile φ̂', 'prof']].concat(acc.idx.length ? [['Index φ̂', 'idx']] : []).concat([['True φ, fitted tables', 'oracle']]).flatMap(([lab, key]) =>
        [row(lab + ', valid', key + 'P', na(key + 'P')), row(lab + ', unbiased', key + 'U', na(key + 'U'))]).join('') +
      row('Last-year mean', 'last') +
      `</tbody></table><p class="sub" style="margin:6px 0 0">Most of the error is next year's own noise, which no premium removes; compare the rows with the floor. Unbiased tables rarely give a positive definite K̂, so the premium needs valid tables. Valid tables give K̂ ≻ 0 when every ŝⱼ² > 0 (<span class="badge proved">proved</span> ${lean('Factor.tableK_posDef')}); the projection often clips some ŝⱼ² to 0 (s² is seen only through volume variation), and then K̂ ≻ 0 is no longer guaranteed, singular for sure only if that cohort's Âⱼⱼ and Ĉⱼⱼ are 0 too (${lean('Factor.tableK_not_posDef')}). The two counts show how often that bites. With them, the price of estimation is almost all in φ: given the true φ (or φ̂ from a 10-year index) the fitted tables lose only 1–2% MSE to the floor, while the profile φ̂ from two years loses about as much as the last-year mean (+20–50%). Switch the index on to see it.</p>`;
  }

  // ---------- comparing fits on data: rolling origin, Diebold–Mariano (card-data Step 7b)
  const rs = { Y: 8, burn: 3, a: 'moment', b: 'last' };
  const R_SLIDERS = [
    { key: 'Y', label: 'Years of monthly history', min: 5, max: 12, step: 1, fmt: (v) => v },
    { key: 'burn', label: 'Burn-in <span class="sub">(years before the first origin)</span>', min: 2, max: 5, step: 1, fmt: (v) => v },
  ];
  for (const s of R_SLIDERS) {
    const row = document.createElement('div'); row.className = 'row';
    const id = 'rs-' + s.key;
    row.innerHTML = `<label for="${id}">${s.label}</label><input type="range" id="${id}" min="${s.min}" max="${s.max}" step="${s.step}" value="${rs[s.key]}"><output></output>`;
    $('r-sliders').appendChild(row);
    const inp = row.querySelector('input'), out = row.querySelector('output');
    const show = () => { out.textContent = s.fmt(+inp.value); };
    show();
    inp.addEventListener('input', () => { rs[s.key] = +inp.value; show(); rReset(); });
  }
  for (const id of ['r-a', 'r-b']) {
    $(id).innerHTML = Object.entries(MO.ROLL_FITS).map(([k, lab]) => `<option value="${k}">${esc(lab)}</option>`).join('');
    $(id).value = id === 'r-a' ? rs.a : rs.b;
    $(id).addEventListener('change', (e) => { rs[id === 'r-a' ? 'a' : 'b'] = e.target.value; rReset(); });
  }
  const rWorld = () => MO.makeWorld({ J: ms.J, Y: rs.Y, phi: ms.phi, volume: ms.volume, indexYears: ms.indexYears, indexNoise: ms.indexNoise });
  const rOrigins = () => 12 * (rs.Y - rs.burn) - 11;
  const rLab = (k) => MO.ROLL_FITS[k];
  let rJob = 0;
  function rReset() {
    rJob++;
    const on = ms.indexYears > 0;
    for (const id of ['r-a', 'r-b']) {
      const opt = $(id).querySelector('option[value="index"]'); opt.disabled = !on;
      if (!on && $(id).value === 'index') { $(id).value = id === 'r-a' ? 'moment' : 'last'; rs[id === 'r-a' ? 'a' : 'b'] = $(id).value; }
    }
    const n = rOrigins(), slow = rs.a === 'profile' || rs.b === 'profile';
    $('r-cost').innerHTML = `${n} origins per data set, ${ms.J} cohorts.${n <= 24 ? ' <b>Too few origins for the test</b> (needs more than 24): add years or shorten the burn-in.' : ''}${slow ? ' The profile φ̂ is slow (about 70 MINQUE fits per origin).' : ''}${rs.a === rs.b ? ' Choose two different fits.' : ''}`;
    $('r-one-out').innerHTML = ''; $('r-many-out').innerHTML = ''; $('r-legend').innerHTML = '';
    $('r-chart').innerHTML = ''; $('r-chart').setAttribute('height', 0);
  }
  const rVerdict = (v) => (v === 'A' ? `A (${esc(rLab(rs.a))}) is better` : v === 'B' ? `B (${esc(rLab(rs.b))}) is better` : 'no evidence of a difference');
  const pv = (x) => (x && Number.isFinite(x.p) ? (x.p < 0.001 ? '< 0.001' : x.p.toFixed(3)) : '–');

  $('r-one').addEventListener('click', () => {
    if (rs.a === rs.b) return;
    const my = ++rJob;
    $('r-one-out').innerHTML = '<p class="sub">Computing…</p>';
    setTimeout(() => {
      if (my !== rJob) return;
      const w = rWorld(), d = MO.draw(w, MO.rng(ms.seed));
      const ro = MO.rollingOrigin(d, { fits: [rs.a, rs.b], burn: 12 * rs.burn, world: w }), c = MO.compareFits(ro, rs.a, rs.b);
      const fb = [rs.a, rs.b].filter((k) => ro.fallback[k]).map((k) => `${esc(rLab(k))}: fell back to the last-12-month mean at ${ro.fallback[k]} origins (fit singular or K̂ not positive definite)`).join('; ');
      const rel = c.meanB > 0 ? pct((c.meanA - c.meanB) / c.meanB, 1) : '–';
      $('r-one-out').innerHTML = `<p class="sub" style="margin:8px 0 4px"><b>Data set with seed ${ms.seed}</b>: mean loss A ${c.meanA.toPrecision(3)}, B ${c.meanB.toPrecision(3)} (A − B ${rel} of B) over ${ro.origins.length} origins. ` +
        `DM–HLN statistic ${c.dm ? c.dm.stat.toFixed(2) : '–'}, p = ${pv(c.dm)}${c.dm && c.dm.bartlett ? ' (Bartlett weights: the uniform long-run variance was not positive)' : ''}: <b>${rVerdict(c.verdict)}</b>. Weighted periodogram p = ${pv(c.wpe)}: ${rVerdict(c.verdictWpe)}.${fb ? ' ' + fb + '.' : ''}</p>`;
      rChart(ro);
    }, 0);
  });
  function rChart(ro) {
    const C = { a: cssVar('--fit'), b: cssVar('--ref') }, svg = $('r-chart'); svg.innerHTML = '';
    legend($('r-legend'), [['A: ' + rLab(rs.a), C.a], ['B: ' + rLab(rs.b), C.b]]);
    const W = svg.clientWidth || 360, H = 160, left = 48, right = 10, top = 10, bot = 22;
    svg.setAttribute('viewBox', `0 0 ${W} ${H}`); svg.setAttribute('height', H);
    const la = ro.loss[rs.a], lb = ro.loss[rs.b], o = ro.origins, hi = Math.max(...la, ...lb) * 1.05 || 1;
    const x = (t) => left + (t - o[0]) / Math.max(o[o.length - 1] - o[0], 1) * (W - left - right), y = (v) => top + (hi - v) / hi * (H - top - bot);
    for (const t of niceTicks(0, hi, 3)) {
      el('line', { x1: left, x2: W - right, y1: y(t), y2: y(t), class: 'gridline' }, svg);
      const tx = el('text', { x: left - 4, y: y(t) + 4, 'text-anchor': 'end' }, svg); tx.textContent = t.toPrecision(2);
    }
    for (let yr = Math.ceil(o[0] / 12); yr * 12 <= o[o.length - 1]; yr++) { const tx = el('text', { x: x(12 * yr), y: H - 6, 'text-anchor': 'middle' }, svg); tx.textContent = 'yr ' + (yr + 1); }
    for (const [L, col] of [[lb, C.b], [la, C.a]]) el('path', { d: L.map((v, k) => `${k ? 'L' : 'M'}${x(o[k]).toFixed(1)},${y(v).toFixed(1)}`).join(''), fill: 'none', stroke: col, 'stroke-width': 2 }, svg);
  }

  $('r-many').addEventListener('click', () => {
    if (rs.a === rs.b || rOrigins() <= 24) return;
    const my = ++rJob, w = rWorld(), r = MO.rng((ms.seed * 104729 + 3) >>> 0), N = +$('r-n').value, out = [];
    const t0 = Date.now();
    const step = () => {
      if (my !== rJob) return;
      const d = MO.draw(w, r);
      out.push(MO.compareFits(MO.rollingOrigin(d, { fits: [rs.a, rs.b], burn: 12 * rs.burn, world: w }), rs.a, rs.b));
      const per = (Date.now() - t0) / out.length;
      $('r-many-out').innerHTML = `<p class="sub">Draw ${out.length} / ${N}, about ${Math.ceil(per * (N - out.length) / 1000)} s left…</p>`;
      if (out.length < N) { setTimeout(step, 0); return; }
      rMany(out, w);
    };
    $('r-many-out').innerHTML = '<p class="sub">Computing…</p>';
    setTimeout(step, 0);
  });
  function rMany(out, w) {
    const N = out.length, n = out[0].d.length;
    // The truth, estimated: the mean loss difference over all draws (each draw's mean over its origins), with its SE.
    const dm = out.map((c) => c.meanA - c.meanB), m = dm.reduce((a, x) => a + x, 0) / N;
    const se = Math.sqrt(dm.reduce((a, x) => a + (x - m) ** 2, 0) / (N - 1) / N), mB = out.reduce((a, c) => a + c.meanB, 0) / N;
    const clear = Math.abs(m) > 2 * se, better = m < 0 ? 'A' : 'B';
    const share = (f) => pct(out.filter(f).length / N, 0);
    const size = MO.dmSize(n, 2000, MO.rng(7));
    const right = (v) => (clear ? v === better : false);
    const row = (lab, key) => `<tr><td>${lab}</td><td>${share((c) => c[key] === 'A')}</td><td>${share((c) => c[key] === 'none')}</td><td>${share((c) => c[key] === 'B')}</td><td>${clear ? share((c) => right(c[key])) : '–'}</td></tr>`;
    const raw = (c) => (c.meanA < c.meanB ? 'A' : 'B');
    $('r-many-out').innerHTML =
      `<p class="sub" style="margin:10px 0 4px"><b>${N} draws</b> of ${rs.Y} years, ${n} origins each. <b>Truth</b> (uses the world: the mean loss difference over all ${N} draws): ` +
      (clear ? `<b>${better} (${esc(rLab(better === 'A' ? rs.a : rs.b))})</b> is better, A − B = ${pct(m / mB, 1)} ± ${pct(2 * se / mB, 1)} of B's loss.`
        : `no clear difference at this many draws (A − B = ${pct(m / mB, 1)} ± ${pct(2 * se / mB, 1)} of B's loss): any pick below is noise.`) + '</p>' +
      `<table><thead><tr><th>Test (5%)</th><th>Picks A</th><th>No evidence</th><th>Picks B</th><th>Picks the better</th></tr></thead><tbody>` +
      row('DM–HLN, lag 11', 'verdict') + row('Weighted periodogram', 'verdictWpe') +
      `<tr><td>Lower mean loss, no test</td><td>${share((c) => raw(c) === 'A')}</td><td>—</td><td>${share((c) => raw(c) === 'B')}</td><td>${clear ? share((c) => raw(c) === better) : '–'}</td></tr>` +
      `</tbody></table><div class="expect"><b>False alarms</b> when two fits are equally good, at ${n} origins (synthetic loss differences with the 11-month overlap, 2000 series): DM–HLN rejects in ${pct(size.dm, 0)}, the weighted periodogram in ${pct(size.wpe, 0)}, at a nominal 5%. ` +
      `Overlapping 12-month targets leave about ${(n / 12).toFixed(1)} independent comparisons, so the long-run variance is poorly estimated and both tests over-reject with few years (Harvey, Leybourne &amp; Whitehouse 2017). Read a rejection with a size this far above 5% as weak evidence, and "no evidence of a difference" as the usual answer with a few years of data.</div>`;
  }

  let mPending = null;
  function mUpdate() {
    mWorld = MO.makeWorld({ J: ms.J, Y: ms.Y, phi: ms.phi, volume: ms.volume, indexYears: ms.indexYears, indexNoise: ms.indexNoise });
    mFloor = mWorld.Y > 1 ? MO.predictor(mWorld.J, mWorld.Y, mWorld.w, trueTab(mWorld), mWorld.wFuture) : null;
    const opt = $('m-opt-index'), on = ms.indexYears > 0;
    if (opt.disabled === on) { // switching the index on selects it; off falls back to the profile
      opt.disabled = !on; opt.textContent = on ? 'External index (quasi-likelihood)' : 'External index (switch it on above)';
      ms.method = on ? 'index' : ms.method === 'index' ? 'profile' : ms.method; $('m-method').value = ms.method;
    }
    $('ms-indexNoise').closest('.row').hidden = !on;
    rReset();
    mRenderDraw();
    clearTimeout(mPending); mPending = setTimeout(mRenderMany, 150);
    clearTimeout(mupending); mupending = setTimeout(mRenderUlt, 600);
  }

  // ---------- Estimated ultimates in the Monthly tab (PLAN-ultimates U5; app/monthly-ultimates.js): chain-ladder ultimates as pricing data
  let mupending = null, mujob = 0;
  function mRenderUlt() {
    const on = $('mu-on').checked; $('mu-body').hidden = !on;
    if (!on || !mWorld) return;
    const my = ++mujob, world = mWorld;
    if (world.Y < 2) { $('mu-lede').textContent = 'Needs at least two years of monthly data.'; $('mu-table').innerHTML = ''; return; }
    const theta = +$('mu-theta').value, kEarned = +$('mu-k').value, N = 30, CH = 5, parts = [], base = ms.seed * 1009;
    let done = 0;
    $('mu-table').style.opacity = 0.5;
    const step = () => {
      if (my !== mujob) return;
      parts.push(kEarned ? window.MonthlyUltimates.collectYear(world, { n: CH, seed: base + done + 1, theta, k: kEarned }) : window.MonthlyUltimates.collect(world, { n: CH, seed: base + done + 1, theta }));
      done += CH;
      if (done < N) { $('mu-lede').textContent = `Computing… ${done} of ${N} draws`; setTimeout(step, 0); return; }
      if (kEarned) {
        const MU = window.MonthlyUltimates, c = MU.summarizeYear(world, MU.mergeYear(parts)), ex = c.exact.full, hasIx = !!world.index; const bf = MU.currentYearBF(world, kEarned, theta);
        const rows = [['Unconditional: earned months’ CL ratios + earlier years’ season mean', c.uncond, ex.uncondMean], ['BLUP, φ̂ fitted from the data', c.estimated, null],
          ['Middle predictor (no φ)', c.middle, ex.middleMean]];
        if (hasIx) rows.splice(2, 0, ['BLUP, φ̂ from the index', c.estimatedIndex, null]);
        const fbn = c.fallback.estimated + (hasIx ? c.fallback.estimatedIndex : 0) + c.fallback.middle;
        $('mu-lede').innerHTML = `Current year, ${kEarned} month${kEarned > 1 ? 's' : ''} in: the year’s loss ratio (earned months, ${pct(c.maturityEarned, 0)} developed on average, plus the months still to earn). Typical error of each cohort’s prediction, ${c.n} draws.${fbn ? ` (${fbn} fits fell back to the unconditional predictor.)` : ''}`;
        const sq = (v) => (v / c.uncond - 1) * 100;
        $('mu-table').innerHTML = '<table><thead><tr><th>Predictor</th><th class="num">Typical error</th><th class="num">Squared error vs unconditional</th></tr></thead><tbody>' +
          rows.map(([n, v]) => `<tr><td>${n}</td><td class="num">${pct(Math.sqrt(v), 1)}</td><td class="num">${v === c.uncond ? '–' : (sq(v) > 0 ? '+' : '') + sq(v).toFixed(0) + '%'}</td></tr>`).join('') +
          `<tr><td>Ideal (all months developed): unconditional / BLUP</td><td class="num">${pct(Math.sqrt(c.uncondIdeal), 1)} / ${pct(Math.sqrt(c.ideal), 1)}</td><td class="num">–</td></tr></tbody></table>` +
          `<p class="sub" style="margin:8px 0 0">Exact, true tables, no simulation (gain of conditioning on the earned months = unconditional minus BLUP, as % of the unconditional squared error): developed data ${(100 * c.gap.exactFull / ex.uncondMean).toFixed(0)}%, chain-ladder data with the pattern known ${(100 * c.gap.exactKnownPattern / c.exact.knownPattern.uncondMean).toFixed(0)}%. A fitted φ̂ gives some of that back; with two years of data the unconditional predictor is the safer default.</p>` +
          `<p class="sub" style="margin:8px 0 0">The BLUP reads as <b>reported + (1 − P)·credibility level</b>: the earned months’ reported claims count with weight P = ${pct(bf.P, 0)} of the year, the rest of the year at the level the BLUP infers from all cells (the year’s own chain-ladder ratios included). Plain Bornhuetter–Ferguson, the same reported part with the level taken from the earlier years only, has squared error ${(100 * bf.excess / bf.blup).toFixed(0)}% above the BLUP (exact, chain-ladder data with the pattern known; Finding 113).</p>`;
        $('mu-table').style.opacity = 1; return;
      }
      const c = window.MonthlyUltimates.summarize(world, window.MonthlyUltimates.merge(parts)), fb = c.fallback;
      const row = (name, v, k) => `<tr><td>${name}</td><td class="num">${pct(Math.sqrt(v.mse), 1)}</td><td class="num">${k ? '+' + pct(v.excess, 0) : '–'}</td></tr>`;
      const nfb = fb.ideal + fb.asExact + fb.estimated;
      $('mu-lede').innerHTML = `${pct(c.young, 0)} of the volume is in months less than 95% developed; the latest 12 months are on average ${pct(c.maturityLast12, 0)} developed. Typical error of each cohort’s next-12-month mean, ${c.n} draws.${nfb ? ` (${nfb} fits fell back to the last-12-month mean.)` : ''}`;
      $('mu-table').innerHTML = '<table><thead><tr><th>Treatment</th><th class="num">Typical error</th><th class="num">Squared error above ideal</th></tr></thead><tbody>' +
        `<tr><td>Floor: true tables, exact data</td><td class="num">${pct(Math.sqrt(c.floor), 1)}</td><td class="num">–</td></tr>` +
        row('Ideal: all months developed', c.ideal, false) + row('As exact', c.asExact, true) + row('Estimated: volume w·p̂ + pattern covariance', c.estimated, true) + '</tbody></table>';
      $('mu-table').style.opacity = 1;
    };
    setTimeout(step, 0);
  }
  $('mu-on').addEventListener('change', mRenderUlt); $('mu-theta').addEventListener('change', mRenderUlt); $('mu-k').addEventListener('change', mRenderUlt);
    return { start: mUpdate, redraw: mUpdate };
  }
  root.UIMonthly = { init };
})(typeof window !== 'undefined' ? window : globalThis);
