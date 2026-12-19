// Development tab UI: the draw, the ultimates table, the Monte Carlo panels and the slice-fitting panel.
// Moved out of index.html (PLAN-ultimates R1). The page passes its helpers once through init and gets back
// { start, redraw } for its WORLDS table; the maths lives in development.js and slices.js.
'use strict';
(function (root) {
  function init(ctx) {
    const { E, $, el, cssVar, niceTicks, legend, floorBars, download } = ctx;
  // ---------- development: cumulative incurred per development month up to today (app/development.js)
    const DV = window.Development, DSets = window.DataSets;
    const dvs = { S: 18, volume: 100, levelSd: 0.15, noise: 0.3, noiseRho: 0, seed: 1, gran: 'total', slice: 0, perVol: false, coupled: false, slCoupled: false, slNoise: 'within', slShape: false };
    const DV_SLIDERS = [
      { key: 'S', label: 'Accident months observed <span class="sub">(today is the last)</span>', min: 3, max: 36, step: 1, fmt: (v) => v },
      { key: 'levelSd', label: 'Level shock per accident month and cover <span class="sub">(log-SD)</span>', min: 0, max: 0.5, step: 0.05, fmt: (v) => v.toFixed(2) },
      { key: 'noise', label: 'Noise of the increments', min: 0, max: 1, step: 0.05, fmt: (v) => v.toFixed(2) },
      { key: 'noiseRho', label: 'Noise correlation between a cover’s layers <span class="sub">(a claim hits several layers in the same month)</span>', min: 0, max: 0.9, step: 0.1, fmt: (v) => v.toFixed(1) },
      { key: 'volume', label: 'Volume per accident month', min: 20, max: 1000, step: 10, fmt: (v) => v },
    ];
    for (const s of DV_SLIDERS) {
      const row = document.createElement('div'); row.className = 'row';
      const id = 'dvs-' + s.key;
      row.innerHTML = `<label for="${id}">${s.label}</label><input type="range" id="${id}" min="${s.min}" max="${s.max}" step="${s.step}" value="${dvs[s.key]}"><output></output>`;
      $('dv-sliders').appendChild(row);
      const inp = row.querySelector('input'), out = row.querySelector('output');
      const show = () => { out.innerHTML = s.fmt(+inp.value); };
      show();
      inp.addEventListener('input', () => { dvs[s.key] = +inp.value; show(); dvDraw(true); });
    }
    let dvData = null;
    // Public data (PLAN-ultimates U1a): on = the triangle comes from a data file, not from the simulated world.
    const dvr = { on: false, ds: null, company: 'all', measure: 'incur' };
    let dvReal = null;
    const dvUnit = () => (dvr.on ? 'year' : 'month'), dvLab = (s) => (dvr.on ? dvReal.ay0 + s : s + 1);
    function dvDraw(many) {
      if (dvr.on) { dvReal = DSets.casTriangle(dvr.ds, { company: dvr.company, measure: dvr.measure }); dvReal.ay0 = dvr.ds.ay0; dvRender(); dvUltimates(); dvRealMany(); return; }
      dvData = DV.draw(DV.makeWorld({ S: dvs.S, volume: dvs.volume, levelSd: dvs.levelSd, noise: dvs.noise, noiseRho: dvs.noiseRho }), E.rng(dvs.seed)); dvRender(); if (many) dvRefit(); else dvUltimates(); slPanel(many); }
    function dvSlices() { return DV.aggregate(dvData, dvs.gran, dvs.perVol); }
    function dvFillSlice() {
      const names = DV.aggregate({ S: 1, w: [1], cells: [] }, dvs.gran).map((x) => x.name);
      $('dv-slice').innerHTML = names.map((n, i) => `<option value="${i}">${n}</option>`).join('');
      $('dv-slice').disabled = names.length === 1;
      dvs.slice = Math.min(dvs.slice, names.length - 1); $('dv-slice').value = dvs.slice;
    }
    function dvRender() {
      if (!dvData && !dvr.on) return;
      const R = dvr.on, un = dvUnit(), sl = R ? { name: dvReal.name, tri: dvs.perVol ? dvReal.tri.map((row, s) => row.map((v) => (v === null ? null : v / dvReal.w[s]))) : dvReal.tri } : dvSlices()[dvs.slice], S = R ? dvReal.S : dvData.S, tri = sl.tri, fmtv = (v) => dvs.perVol ? v.toFixed(3) : v.toFixed(1);
      // Table: rows are accident months, columns development months; blank where not yet seen.
      const step = S > 18 ? Math.ceil(S / 18) : 1, cols = Array.from({ length: S }, (_, a) => a).filter((a) => a % step === 0);
      $('dv-table').innerHTML = `<table><thead><tr><th>Accident ${un}</th>${cols.map((a) => `<th>${a + 1}</th>`).join('')}</tr></thead><tbody>` +
        tri.map((row, s) => `<tr><td>${dvLab(s)}${s === S - 1 ? (R ? ' (latest)' : ' (today)') : ''}</td>${cols.map((a) => `<td>${row[a] == null ? '' : fmtv(row[a])}</td>`).join('')}</tr>`).join('') +
        `</tbody></table><p class="sub" style="margin:4px 0 0">Columns are development ${R ? 'years' : 'months'}${step > 1 ? ` (every ${step}th shown)` : ''}; ${R ? 'cell (s, a) was reported in calendar year s + a.' : 'cell (s, a) was reported in calendar month s + a.'}</p>`;
      // Check your data (Venter 2006): the two assumptions the chain-ladder ultimates lean on, tested on the triangle shown.
      { const ck = DV.triangleChecks(tri), lab = (a) => `${a + 1}→${a + 2}`, sg = (x, d) => (x >= 0 ? '+' : '−') + Math.abs(x).toFixed(d);
        const cr = ck.corr.filter((c) => c.flag), dg = ck.diag.filter((d) => d.flag), last = ck.diag.slice(-6);
        $('dv-checks').innerHTML = ck.corrPairs + ck.diagCount === 0 ? '<p class="sub">Too few observed cells to check.</p>' :
          `<p class="sub" style="margin:4px 0">Two cheap checks of what chain ladder and the accident-${un} independence behind the ultimates assume (distribution-free; about 1 test in 20 flags by chance alone).</p>` +
          `<p class="sub" style="margin:4px 0"><b>Consecutive factors</b> should be uncorrelated: ${ck.corrFlagged} of ${ck.corrPairs} adjacent pairs of age-to-age factors flagged${cr.length ? ' (' + cr.slice(0, 6).map((c) => `${lab(c.a)} with ${lab(c.a + 1)}: r = ${sg(c.r, 2)}, n = ${c.n}`).join('; ') + (cr.length > 6 ? '; …' : '') + ')' : ''}. A run of flags of one sign says the next step is predictable from the last (negative: a high factor is followed by a low one, the case Venter finds in the BBMW triangle).</p>` +
          `<p class="sub" style="margin:4px 0"><b>Calendar diagonals</b> should not lean one way: ${ck.diagFlagged} of ${ck.diagCount} flagged. Latest diagonals (mean standardised residual of the step, share positive, t):</p>` +
          '<div class="tablewrap"><table><thead><tr><th>Diagonal</th><th class="num">Cells</th><th class="num">Mean residual</th><th class="num">Share positive</th><th class="num">t</th></tr></thead><tbody>' +
          last.map((d) => `<tr><td>${dvLab(d.k)}${d.flag ? ' ⚑' : ''}</td><td class="num">${d.n}</td><td class="num">${sg(d.mean, 2)}</td><td class="num">${(100 * d.share).toFixed(0)}%</td><td class="num">${sg(d.t, 1)}</td></tr>`).join('') + '</tbody></table></div>' +
          `<p class="sub" style="margin:4px 0 0">A flagged diagonal with the same sign in its recent neighbours is a calendar-year effect (inflation, a change in claims handling): accident ${un}s are then not independent and the factors drift with the calendar, which the Benktander family and its standard errors do not model.${dg.length ? '' : ' None here.'}</p>`; }
      // Chart: one line per accident month, older months darker; the dot at the end of each line is its latest value (today).
      const C = cssVar('--fit'), svg = $('dv-chart'); svg.innerHTML = '';
      legend($('dv-legend'), [[`${sl.name}: cumulative incurred${dvs.perVol ? ' per unit of volume' : ''}, one line per accident ${un} (darker = older); dots = ${R ? 'the latest diagonal' : 'today'}`, C]]);
      const W = svg.clientWidth || 360, H = 232, left = 48, right = 10, top = 10, bot = 38;
      svg.setAttribute('viewBox', `0 0 ${W} ${H}`); svg.setAttribute('height', H);
      let hi = 0, lo = 0; for (const row of tri) for (const v of row) if (v != null) { hi = Math.max(hi, v); lo = Math.min(lo, v); }
      hi = (hi - lo) * 1.05 || 1;
      const x = (a) => left + a / Math.max(S - 1, 1) * (W - left - right), y = (v) => top + (hi + lo - v) / hi * (H - top - bot);
      for (const t of niceTicks(lo, lo + hi, 4)) {
        el('line', { x1: left, x2: W - right, y1: y(t), y2: y(t), class: 'gridline' }, svg);
        const tx = el('text', { x: left - 4, y: y(t) + 4, 'text-anchor': 'end' }, svg); tx.textContent = t.toPrecision(2);
      }
      for (const a of niceTicks(1, S, 5)) { if (a < 1 || a > S || a !== Math.round(a)) continue; const tx = el('text', { x: x(a - 1), y: H - 22, 'text-anchor': 'middle' }, svg); tx.textContent = a; }
      const lb = el('text', { x: (left + W - right) / 2, y: H - 6, 'text-anchor': 'middle' }, svg); lb.textContent = R ? 'development year' : 'development month';
      tri.forEach((row, s) => {
        const n = S - s, pts = row.slice(0, n), op = 0.25 + 0.75 * (S - 1 - s) / Math.max(S - 1, 1);
        if (n > 1) el('path', { d: pts.map((v, a) => `${a ? 'L' : 'M'}${x(a).toFixed(1)},${y(v).toFixed(1)}`).join(''), fill: 'none', stroke: C, 'stroke-width': 1.5, opacity: op.toFixed(2) }, svg);
        el('circle', { cx: x(n - 1).toFixed(1), cy: y(pts[n - 1]).toFixed(1), r: 2.5, fill: C, opacity: Math.max(op, 0.5).toFixed(2) }, svg);
      });
      if (R) { $('dv-note').textContent = `${dvReal.name}: ${S} accident years ${dvReal.ay0}–${dvReal.ay0 + S - 1}, cut at the latest diagonal (the newest year has one point, the oldest ${S}). Cells are $000 (net of reinsurance); the volume is the year’s premium.`; return; }
      $('dv-note').textContent = `Today is accident month ${S}: ${S === 1 ? 'one data point' : 'one data point; the month before it has two, the oldest has ' + S}. ${dvData.cells.length.toLocaleString('en')} cells in all (${DV.COVERS.length} covers × ${DV.LAYERS.length} layers).`;
    }

    // Ultimates and accuracy of the Benktander family on the slice picked above (app/development.js: estimate, collect, summarize).
    const dvf = { fitZ: false, clip: false }, DVN = 200, DV_NAMES = { bf: 'BF', gb: 'Benktander (Z = p̂)', cl: 'Chain ladder', zh: 'Pooled Ẑ (φ told, not fitted)' };
    const dvFmt = (v) => (Math.abs(v) >= 1000 ? v.toFixed(0) : v.toFixed(1));
    function dvUltimates() {
      const R = dvr.on, un = dvUnit(), sl = R ? { tri: dvReal.tri } : DV.aggregate(dvData, dvs.gran, false)[dvs.slice], w = R ? null : DV.makeWorld({ S: dvs.S, volume: dvs.volume, levelSd: dvs.levelSd, noise: dvs.noise, noiseRho: dvs.noiseRho });
      const est = DV.estimate(sl.tri, R ? dvReal.w : dvData.w, { fitZ: dvf.fitZ, clip: dvf.clip }), z = (r) => {
        if (r.zStatus === 'off') return '';
        if (r.zStatus !== 'ok') return '<td title="fitted Var(seen) ≤ 0: Ẑ undefined, the blend uses BF (Z = 0)">n/a</td><td>' + dvFmt(r.zh) + '</td>';
        const flag = r.z > 1 ? ' ▲' : r.z < 0 ? ' ▼' : '';
        return `<td${flag ? ' style="font-weight:600" title="outside [0, 1]' + (dvf.clip ? ': clipped in the blend' : ': used as fitted') + '"' : ''}>${r.z.toFixed(2)}${flag}</td><td>${dvFmt(r.zh)}</td>`;
      };
      const head = `<tr><th>Acc. ${un}</th><th>${R ? 'Latest' : 'Today'}</th><th>p̂</th><th>BF</th><th>Benktander</th><th>CL</th>${dvf.fitZ ? '<th>Ẑ</th><th>Blend at Ẑ</th>' : ''}<th>${R ? '10-year value' : 'True'}</th></tr>`;
      $('dv-ult').innerHTML = `<table><thead>${head}</thead><tbody>` + est.rows.map((r) => `<tr><td>${dvLab(r.s)}</td><td>${dvFmt(r.x)}</td><td>${r.p.toFixed(3)}</td><td>${dvFmt(r.bf)}</td><td>${dvFmt(r.gb)}</td><td>${dvFmt(r.cl)}</td>${dvf.fitZ ? z(r) : ''}<td>${dvFmt(R ? dvReal.final[r.s] : DV.truth(w, dvs.gran, dvs.slice, r.s))}</td></tr>`).join('') + '</tbody></table>';
      if (!R) dvYears(est, sl, w); else dvPaidInc();
      dvSE(sl, w);
    const f = est.fit, nb = est.rows.filter((r) => r.zStatus === 'ok' && (r.z > 1 || r.z < 0)).length;
      $('dv-ult-note').textContent = `${(R ? dvReal.S : dvData.S) - 1} accident ${un}s still developing (the oldest is complete by definition${R ? ', here: its lag-10 value is used as is' : ''}). Prior: Cape Cod loss rate ${est.rho.toFixed(3)} per unit of ${R ? 'premium' : 'volume'}${est.pattern.flat ? `; ${est.pattern.flat} development factor(s) not positive, set to 1` : ''}.` +
        (dvf.fitZ ? (f && f.ok ? ` Fitted moments (γ̂, ĉ, ŝ², τ̂²) = ${f.theta.map((x) => x.toPrecision(3)).join(', ')}${f.theta.some((x) => x < 0) ? ' (a negative variance estimate is possible: the estimator is unbiased, not constrained)' : ''}. ${nb} of ${est.rows.length} Ẑ outside [0, 1]${dvf.clip ? ' (clipped in the blend)' : ' (used as fitted)'}.` : ' The pooled fit is singular for this triangle: Ẑ not available.') : '');
    }
    // Ultimate ± standard error (PLAN-ultimates U4; app/development.js: ultimateSE, S136, Finding 88).
    const SE_M = ['cl', 'bf', 'gb'], SE_NAMES = { cl: 'CL', bf: 'BF', gb: 'Benktander' };
    const pm = (v, se) => `${dvFmt(v)} <span class="sub">± ${dvFmt(se)}</span>`;
    function dvSE(sl, world) {
      const R = dvr.on, un = dvUnit(), note = $('dv-se-note'), covEl = $('dv-se-cov'); covEl.innerHTML = '';
      let r = null, why = '';
      if (R && dvr.company === 'all') why = 'The spread is fitted one company at a time (a mixed total undercovers, Finding 88). Pick one company above to see it.';
      else {
        try {
          r = R ? DV.ultimateSE(dvReal.tri, dvReal.w) : DV.ultimateSESlice(dvData, dvs.gran, dvs.slice);
          if (!r.est.rows.every((x) => SE_M.every((M) => Number.isFinite(x[M]) && r.cov[M][x.s - 1][x.s - 1] > 0))) { r = null; why = 'The spread is not available for this triangle (a first-development value is not positive, or the fit is degenerate).'; }
        } catch (e) { r = null; why = 'The spread is not available for this triangle.'; }
      }
      if (!r) { $('dv-se').innerHTML = ''; $('dv-se-yr').innerHTML = ''; note.textContent = why; return; }
      const se = (M, i) => Math.sqrt(r.cov[M][i][i]), truthOf = R ? (x) => dvReal.final[x.s] : (x) => DV.truth(world, dvs.gran, dvs.slice, x.s);
      const head = `<tr><th>Acc. ${un}</th>${SE_M.map((M) => `<th>${SE_NAMES[M]} ± SE</th>`).join('')}<th>${R ? '10-year value' : 'True'}</th></tr>`;
      $('dv-se').innerHTML = `<table><thead>${head}</thead><tbody>` + r.est.rows.map((x, i) => `<tr><td>${dvLab(x.s)}</td>${SE_M.map((M) => `<td>${pm(x[M], se(M, i))}</td>`).join('')}<td>${dvFmt(truthOf(x))}</td></tr>`).join('') + '</tbody></table>';
      let yearTxt = '';
      if (R) {   // the company's total over its accident years, from the full covariance
        const t = DV.totalSE(r.cov), sum = (M) => r.est.rows.reduce((a, x) => a + x[M], 0), tr = r.est.rows.reduce((a, x) => a + truthOf(x), 0);
        $('dv-se-yr').innerHTML = `<table><thead><tr><th>All ${dvReal.S - 1} developing years</th>${SE_M.map((M) => `<th>${SE_NAMES[M]} ± SE</th>`).join('')}<th>10-year value</th></tr></thead><tbody><tr><td>Sum</td>${SE_M.map((M) => `<td>${pm(sum(M), t[M])}</td>`).join('')}<td>${dvFmt(tr)}</td></tr></tbody></table>`;
        const cv = DV.SE_CAS[dvr.measure], c = (v) => `${v[0]}% / ${v[1]}%`;
        covEl.innerHTML = `<p style="margin:8px 0 2px"><b>Not calibrated on this data.</b> How often the 10-year value fell within ±1 SE / ±2 SE, ${cv.n} CAS companies, each cut at the latest diagonal (S136; a calibrated SE gives 68% / 95%):</p>` +
          `<table><thead><tr><th>Seen lag</th>${SE_M.map((M) => `<th>${SE_NAMES[M]}</th>`).join('')}<th>Error ÷ SE (typical)</th></tr></thead><tbody>` +
          cv.bands.map(([lab, v]) => `<tr><td>${lab}</td>${v.map((x) => `<td>${c(x)}</td>`).join('')}<td>${Math.min(...v.map((x) => x[2])).toFixed(2)}–${Math.max(...v.map((x) => x[2])).toFixed(2)}</td></tr>`).join('') + '</tbody></table>' +
          `<p class="sub" style="margin:4px 0 0">${dvr.measure === 'paid' ? '<b>Paid: about 1.8× too narrow</b> (error ÷ SE 1.7–1.9, the realized correlation between years is about twice the model’s). Read ± SE as a floor, not a 68% band.' : 'Incurred: about right for young lags, too wide for mature ones (error ÷ SE below 1); the company total is near 71% / 94%.'} The target is the 10-year value, which is not final.</p>`;
        yearTxt = `Accident years are the rows; the total’s SE uses the covariance between years.`;
      } else {
        const yv = DV.yearView(world, dvs.gran, dvs.slice, sl.tri, r.est), ys = DV.yearSE(r.cov, dvs.S), u = yv.unexpired;
        $('dv-se-yr').innerHTML = `<table><thead><tr><th>Year</th><th>Months</th>${SE_M.map((M) => `<th>${SE_NAMES[M]} ± SE</th>`).join('')}<th>True</th></tr></thead><tbody>` +
          yv.rows.map((x, i) => `<tr><td>Year ${x.y + 1}${i === yv.Y - 1 ? (u ? ' (earned part)' : ' (latest)') : ''}</td><td>${x.months}</td>${SE_M.map((M) => `<td>${pm(x[M], ys[i][M])}</td>`).join('')}<td>${dvFmt(x.truth)}</td></tr>`).join('') + '</tbody></table>';
        yearTxt = `An accident year’s SE comes from the summed covariance of its months, not from adding the months’ SEs.${u ? ` <b>The unexpired part of the current year (${u.months} month${u.months === 1 ? '' : 's'}, an expectation with no data) has no SE here</b>: the year in progress shows its earned part only.` : ''}`;
        covEl.innerHTML = `<p class="sub" style="margin:8px 0 0">Calibrated in this world (S136, 1000 draws, ${r.parts > 1 ? 'each cover fitted and added' : 'this slice fitted as it is'}): ±1 SE covers 64–69% and ±2 SE 93–95% of the realized ultimates, per month and per accident year. A different world (heavier tails, unequal volumes) is not covered by that check.</p>`;
      }
      note.innerHTML = `${R ? 'Real data: ' : ''}Each cell is ultimate ± one standard error, error = estimate − what the ${R ? 'year’s 10-year value turns out to be' : 'period finally reaches (the realized cumulative)'}. ${yearTxt}${!R && r.parts > 1 ? ' The total is fitted cover by cover, so its ultimates are the sums of the covers’ and differ slightly from the table above.' : ''}`;
    }
    // Public data, accident-year card (PLAN-ultimates U6): the Benktander ultimate from the incurred and from the paid triangle of one company,
    // each ± its SE, flagged when they differ by more than the combined SE. Paid's SE is known to be about 1.8× too narrow (S136): labelled, not hidden.
    function dvPaidInc() {
      const out = $('dv-yr'), note = $('dv-yr-note');
      $('h-dv-yr').innerHTML = 'Accident years <span class="sub">paid against incurred, one company</span>';
      out.innerHTML = '';
      if (dvr.company === 'all') { note.textContent = 'Pick one company above: paid and incurred are compared company by company (the spread is fitted one company at a time, Finding 88).'; return; }
      let rs;
      try {
        rs = ['incur', 'paid'].map((m) => { const t = DSets.casTriangle(dvr.ds, { company: dvr.company, measure: m }); return { t, r: DV.ultimateSE(t.tri, t.w) }; });
        if (!rs.every(({ r }) => r.est.rows.every((x, i) => Number.isFinite(x.gb) && r.cov.gb[i][i] > 0))) throw new Error('degenerate');
      } catch (e) { note.textContent = 'Paid against incurred is not available for this company (a triangle is degenerate).'; return; }
      const [I, Pd] = rs, sd = (q, i) => Math.sqrt(q.r.cov.gb[i][i]), R0 = DV.levelRatio(I.t.tri, Pd.t.tri);
      if (!Number.isFinite(R0)) { note.textContent = 'Paid against incurred is not available for this company (the oldest year’s paid value is not positive).'; return; }
      let fl = 0, body = '';
      I.r.est.rows.forEach((x, i) => {
        const pv = DV.rescale({ v: Pd.r.est.rows[i].gb, se: sd(Pd, i) }, R0), d = DV.disagree({ v: x.gb, se: sd(I, i) }, pv);
        if (d.flag) fl++;
        body += `<tr><td>${dvLab(x.s)}</td><td>${pm(x.gb, sd(I, i))}</td><td>${pm(pv.v, pv.se)}<span class="sub"> *</span></td><td>${dvFmt(d.diff)}</td>` +
          `<td${d.flag ? ' style="font-weight:600"' : ''} title="difference ÷ √(SE² + SE²): ${d.z.toFixed(2)}">${d.flag ? '⚑ differ' : 'agree'}</td></tr>`;
      });
      out.innerHTML = `<table><thead><tr><th>Acc. year</th><th>Incurred ± SE</th><th>Paid × ${R0.toFixed(2)} ± SE *</th><th>Inc − paid</th><th>Flag</th></tr></thead><tbody>${body}</tbody></table>`;
      note.innerHTML = `Benktander ultimate of each year from the company’s incurred and from its paid triangle. Paid is moved to the incurred level by the oldest year’s ratio of 10-year values (×${R0.toFixed(2)}, taken as known), so both aim at the same quantity. ⚑ = they differ by more than √(SE² + SE²) (errors taken as independent, so the flag is a little quiet). ${fl} of ${I.r.est.rows.length} years flagged. ` +
        '<b>* Paid’s SE is about 1.8× too narrow on this data (S136), so a flag involving it fires too often.</b> First reading, not a result.';
    }
    // Accident years (PLAN-ultimates U2): the months added up, and the year in progress = earned part + unexpired part (an expectation).
    function dvYears(est, sl, world) {
      $('h-dv-yr').innerHTML = 'Accident years <span class="sub">the months added up, and the year in progress</span>';
      const yv = DV.yearView(world, dvs.gran, dvs.slice, sl.tri, est), P = 12, u = yv.unexpired, c = yv.current;
      // Counts × severity (U6): the product fit's earned part per year, beside Benktander. No SE for it, so no flag: shown as a reading only.
      let prod = null; try { prod = DV.productYears(sl, world.w); } catch (e) { prod = null; }
      const pc = (i) => (prod ? `<td>${cell(prod[i].product)}</td>` : '<td>–</td>');
      const cell = (v) => dvFmt(v), err = (v, t) => (t > 0 ? ((100 * (v - t)) / t).toFixed(1) + '%' : '–');
      const us = (r) => `<td title="seen so far: ${dvFmt(r.seen)}">${Number.isFinite(r.unseen) ? (100 * r.unseen).toFixed(0) + '%' : '–'}</td>`;
      let body = '';
      yv.rows.forEach((r, i) => {
        const cur = i === yv.Y - 1 && u;
        body += `<tr><td>Year ${r.y + 1}${i === yv.Y - 1 ? (u ? " (now)" : " (latest)") : ""}</td><td>${r.months}</td>` +
          (cur ? `<td colspan="3" class="sub">earned part: ${cell(r.cl)} / ${cell(r.bf)} / ${cell(r.gb)}</td>${pc(i)}${us(r)}<td>${cell(r.truth)}</td></tr>` +
            `<tr><td>&nbsp;&nbsp;unexpired part</td><td>${u.months}</td><td colspan="3" class="sub">${u.months} × ${dvFmt(u.volume)} × ${u.rho.toFixed(3)} = ${cell(u.ult)} <em>(expectation)</em></td><td></td><td></td><td>${cell(u.truth)}</td></tr>` +
            `<tr><td><b>Year ${r.y + 1} ultimate</b></td><td></td><td><b>${cell(c.cl)}</b></td><td><b>${cell(c.bf)}</b></td><td><b>${cell(c.gb)}</b></td><td></td><td></td><td><b>${cell(c.truth)}</b></td></tr>`
            : `<td>${cell(r.cl)}</td><td>${cell(r.bf)}</td><td>${cell(r.gb)}</td>${pc(i)}${us(r)}<td>${cell(r.truth)}</td></tr>`);
      });
      $('dv-yr').innerHTML = `<table><thead><tr><th>Year</th><th>Months</th><th>CL</th><th>BF</th><th>Benktander</th><th>Counts × sev.</th><th title="1 − seen ÷ chain-ladder ultimate: how much of the year is still a forecast">Not yet seen</th><th>True</th></tr></thead><tbody>${body}</tbody></table>`;
      const last = yv.rows[yv.Y - 1], tt = u ? c.truth : last.truth, tot = (M) => (u ? c[M] : last[M]);
      $('dv-yr-note').textContent = `Counts × severity (earned part, no SE: a product SE is not derived, so no flag) is a second reading of the same year. ${dvs.S} months observed = ${yv.Y - 1} full year${yv.Y === 2 ? '' : 's'} + ${yv.m} month${yv.m === 1 ? '' : 's'} of the current one. Current year against true: BF ${err(tot('bf'), tt)}, Benktander ${err(tot('gb'), tt)}, CL ${err(tot('cl'), tt)} (this draw only). ${u ? 'The unexpired part is an expectation at uniform writing, not a development.' : 'The current year is complete (twelve months earned).'}`;
    }
    let dvJob = 0, dvPending = null;
    function dvMany() {
      const my = ++dvJob, acc = [], world = DV.makeWorld({ S: dvs.S, volume: dvs.volume, levelSd: dvs.levelSd, noise: dvs.noise, noiseRho: dvs.noiseRho }), rng = E.rng(9000), gran = dvs.gran, k = dvs.slice, chunk = dvf.fitZ && dvs.S > 24 ? 10 : 25;
      const step = () => {
        if (my !== dvJob) return;
        acc.push(...DV.collect(world, gran, k, rng, chunk, { fitZ: dvf.fitZ, clip: dvf.clip }));
        if (acc.length < DVN) { $('dv-many-sub').textContent = `Computing… ${acc.length} of ${DVN} draws`; setTimeout(step, 0); return; }
        dvManyShow(DV.summarize(acc), world);
      };
      setTimeout(step, 0);
    }
    function dvManyShow(s, world) {
      const ms = ['bf', 'gb', 'cl'].concat(dvf.fitZ ? ['zh'] : []), best = Math.min(...ms.map((m) => s.all[m].rms)), pc = (v, d = 1) => (100 * v).toFixed(d) + '%';
      $('dv-many-sub').innerHTML = `${s.draws} draws from this world, slice <b>${DV.aggregate({ S: 1, w: [1], cells: [] }, dvs.gran)[dvs.slice].name}</b>. Relative error of the ultimate (estimate − true) / true, root-mean-square over the accident months still developing; the best method = 100. The true ultimate is the expected cumulative incurred at the last development month, so the level shock and noise of the real outcome are part of the error.`;
      floorBars($('dv-many-chart'), ms.map((m) => ({ label: DV_NAMES[m], v: 100 * s.all[m].rms / best, kind: m === 'gb' ? 'fit' : m === 'zh' ? 'other' : 'ref' })));
      $('dv-many').innerHTML = `<table><thead><tr><th>Method</th><th>Typical error</th><th>Bias</th></tr></thead><tbody>` +
        ms.map((m) => `<tr><td>${DV_NAMES[m]}</td><td>${pc(s.all[m].rms)}</td><td>${(100 * s.all[m].bias).toFixed(2)}%</td></tr>`).join('') + '</tbody></table>' +
        (dvf.fitZ ? `<p class="sub" style="margin:4px 0 0">Ẑ above 1 in ${pc(s.all.z.gt1, 0)} of the fits, below 0 in ${pc(s.all.z.lt0, 0)}, undefined (fitted Var ≤ 0, blend = BF) in ${pc(s.all.z.undef, 0)}${dvf.clip ? '; clipped to [0, 1] in the blend' : '; none of this is clipped in the blend'}. A ranking in the worlds visited, not a theorem.</p>` : '');
      $('dv-many-month').innerHTML = `<table><thead><tr><th>Acc. month</th><th>p̂</th><th>BF</th><th>Benk.</th><th>CL</th>${dvf.fitZ ? '<th>Ẑ</th><th>Ẑ med (q10–q90)</th><th>Ẑ&gt;1</th><th>Ẑ&lt;0</th><th>n/a</th>' : ''}</tr></thead><tbody>` +
        s.byMonth.map((r) => `<tr><td>${r.s + 1}</td><td>${r.p.toFixed(2)}</td><td>${pc(r.bf.rms)}</td><td>${pc(r.gb.rms)}</td><td>${pc(r.cl.rms)}</td>${dvf.fitZ ? `<td>${pc(r.zh.rms)}</td><td>${Number.isFinite(r.z.med) ? r.z.med.toFixed(2) + ' (' + r.z.q10.toFixed(2) + ' – ' + r.z.q90.toFixed(2) + ')' : 'n/a'}</td><td>${pc(r.z.gt1, 0)}</td><td>${pc(r.z.lt0, 0)}</td><td>${pc(r.z.undef, 0)}</td>` : ''}</tr>`).join('') +
        '</tbody></table><p class="sub" style="margin:4px 0 0">Typical error = root-mean-square relative error in that month, over the draws.</p>';
    }
    // Frequency × severity on the same slice: direct z on the incurred rate against the product (app/development.js: fitProduct, collectProduct).
    const DV_FS = { bf: 'BF (z = 0)', direct: 'Direct: one z on the incurred rate', product: 'Product: z on claim rate × z on mean claim' };
    let dvFsJob = 0;
    function dvFS() {
      const my = ++dvFsJob, acc = [], world = DV.makeWorld({ S: dvs.S, volume: dvs.volume, levelSd: dvs.levelSd, noise: dvs.noise, noiseRho: dvs.noiseRho }), rng = E.rng(9100), gran = dvs.gran, k = dvs.slice, opts = dvs.coupled ? { coupled: true } : undefined;
      const step = () => {
        if (my !== dvFsJob) return;
        acc.push(...DV.collectProduct(world, gran, k, rng, 25, opts));
        if (acc.length < DVN) { $('dv-fs-sub').textContent = `Computing… ${acc.length} of ${DVN} draws`; setTimeout(step, 0); return; }
        dvFSShow(DV.summarizeProduct(acc));
      };
      setTimeout(step, 0);
    }
    function dvFSShow(s) {
      const ms = ['bf', 'direct', 'product'], best = Math.min(...ms.map((m) => s.all[m].rms)), pc = (v, d = 1) => (100 * v).toFixed(d) + '%';
      $('dv-fs-sub').innerHTML = `${s.draws} draws (each with claim counts${dvs.coupled ? ', the incurred generated from them' : ''}), slice <b>${DV.aggregate({ S: 1, w: [1], cells: [] }, dvs.gran)[dvs.slice].name}</b>. Relative error of the ultimate against the true one, root-mean-square over the accident months still developing; the best method = 100. Product ÷ direct = <b>${s.ratio.toFixed(3)}</b> (below 1: the product wins); it has the smaller error in ${pc(s.wins, 0)} of the (draw, month) pairs. Mean z: incurred rate ${s.z.direct.toFixed(2)}, claim rate ${s.z.freq.toFixed(2)}, mean claim ${s.z.sev.toFixed(2)}.`;
      floorBars($('dv-fs-chart'), ms.map((m) => ({ label: DV_FS[m], v: 100 * s.all[m].rms / best, kind: m === 'product' ? 'fit' : m === 'direct' ? 'other' : 'ref' })));
      $('dv-fs').innerHTML = '<table><thead><tr><th>Method</th><th>Typical error</th><th>Bias</th></tr></thead><tbody>' +
        ms.map((m) => `<tr><td>${DV_FS[m]}</td><td>${pc(s.all[m].rms)}</td><td>${(100 * s.all[m].bias).toFixed(2)}%</td></tr>`).join('') + '</tbody></table>';
      $('dv-fs-month').innerHTML = '<table><thead><tr><th>Acc. month</th><th>BF</th><th>Direct</th><th>Product</th><th>Product ÷ direct</th></tr></thead><tbody>' +
        s.byMonth.map((r) => `<tr><td>${r.s + 1}</td><td>${pc(r.bf.rms)}</td><td>${pc(r.direct.rms)}</td><td>${pc(r.product.rms)}</td><td>${r.ratio.toFixed(2)}</td></tr>`).join('') + '</tbody></table>';
    }
    let dvFsPending = null;
    // ---------- fit each slice alone or jointly (app/slices.js, Finding 83)
    const SL = window.Slices, SLN = 200, SL_SDS = [0, 0.01, 0.02, 0.03, 0.05, 0.075, 0.1, 0.15, 0.2, 0.3, 0.4, 0.5];
    const SL_SHORT = { split: 'Split', cover: 'Per cover', joint: 'Joint' };
    let slJob = 0, slTrue = null, slMC = null;
    const slWorld = () => DV.makeWorld({ S: dvs.S, volume: dvs.volume, levelSd: dvs.levelSd, noise: dvs.noise, noiseRho: dvs.noiseRho });
    const slJs = (x) => (Number.isFinite(x) ? Math.ceil(x).toString() : '∞');
    const slBe = (x) => (x <= 1 ? 'any (its price is no higher than split’s)' : `J* = ${slJs(x)}`);
    const slRel = (risk, m) => `${(100 * Math.sqrt(Math.max(risk, 0)) / m.reduce((a, b) => a + b, 0)).toFixed(1)}%`;
    // Fitted power γ per slice (noise ∝ p^γ over maturity; Finding 87): this draw's, and the limit's (large-sample value).
    function slGamma(f, lim) {
      const names = DV.COVERS.flatMap((c) => DV.LAYERS.map((l) => `${c} · ${l}`)), g = f.across && f.across.gamma;
      if (!g) return '<p class="sub" style="margin:0 0 6px">Noise shape: this draw did not pass the persistence test, so the within-month noise was used and no γ was fitted.</p>';
      return '<details class="more"><summary>Fitted noise shape γ per slice (noise ∝ pᵞ; 0 = the default shape)</summary><div class="tablewrap"><table><thead><tr><th>Slice</th><th>This draw</th><th>Limit</th></tr></thead><tbody>' +
        names.map((n, k) => `<tr><td>${n}</td><td>${g[k].toFixed(2)}</td><td>${lim ? lim[k].toFixed(2) : '–'}</td></tr>`).join('') + '</tbody></table></div></details>';
    }
    function slPanel(many) {
      const data = dvs.slCoupled ? DV.draw(slWorld(), E.rng(dvs.seed), { coupled: true }) : dvData;
      const shapeOk = dvs.slCoupled && dvs.slNoise === 'auto', shape = shapeOk && dvs.slShape ? 'power' : undefined;
      $('dv-sl-shape-row').hidden = !shapeOk;
      const f = SL.fit(data, { noise: dvs.slNoise, shape }), vf = SL.verdict(SL.fittedMoments(f, data.w));
      if (many || !slTrue) {
        // Coupled draw with the across noise: the fit's limit, scored against the actual moments (SL.coupledMoments); the floor is
        // the joint fit with the actual moments. Coupled with the within noise: no prediction (its misspecified price is not derived).
        const across = dvs.slCoupled && dvs.slNoise === 'auto', mom = across ? SL.coupledMoments(slWorld(), { shape }) : SL.trueMoments(slWorld());
        slTrue = { mom, v: SL.verdict(mom), floor: across ? SL.risk(mom.oracle, 'joint').err : null, predict: !dvs.slCoupled || across, power: !!shape, gamma: shape ? mom.gamma : null }; slMC = null;
      }
      const vt = slTrue.v, nm = (id) => SL.FITS.find((x) => x.id === id).name, J = vf.J;
      const why = vf.best === 'split' ? 'the fitted level shock is too small, next to the noise, to be worth estimating its covariances' : vf.best === 'cover' ? 'a cover’s layers move together, and the 3 × 3 blocks capture that for less than the full 9 × 9' : 'the slices move together across covers too';
      $('dv-sl-verdict').innerHTML = `<p style="margin:0 0 6px">Recommendation from this draw’s data: <b>${nm(vf.best)}</b> (${why}). Break-even against split (accident months needed): per cover ${slBe(vf.Jstar.cover)}, jointly ${slBe(vf.Jstar.joint)}; this triangle has J = ${J}. <span class="sub">Truth: ${SL_SHORT[vt.best].toLowerCase()} best, J* = ${slJs(vt.Jstar.cover)} and ${slJs(vt.Jstar.joint)}. Fitted J* is noisy with few months (press New draw to see it move). Λ̂ had ${f.clipped} of 9 eigenvalues clipped.</span></p>` +
        `<p class="sub" style="margin:0 0 6px">Does the noise persist across a month’s development months? Pooled lag-one test of the within-month residuals: <b>z = ${f.persistZ.toFixed(1)}</b> (≈ N(0, 1) when it does not; above 2 the auto setting fits the noise from the spread across accident months). This fit used the <b>${f.useAcross ? 'across-month' : 'within-month'}</b> noise.</p>` +
        (shape ? slGamma(f, slTrue.gamma) : '') +
        (dvs.slCoupled ? `<p class="sub" style="margin:0 0 6px"><b>Coupled draw:</b> the incurred is generated from the claim counts, so a month’s noise persists across its development months and the within-month σ̂ misses most of it (17–180 × too small in the default world, Finding 84). ${dvs.slNoise === 'auto' ? 'The across-month noise sees it (Finding 85): the fits fall towards the Cape-Cod prior. The predicted column is the fit’s limit (which misses the noise’s 2–3× trend over maturity, so even it is above the floor) plus the first-order price of the across fit; with this triangle’s ${J} months the first-order price overstates the draws by several times (Λ̂ is clipped at zero, so the loss is bounded; Finding 86).' : 'The three fits then stay close to the chain ladder, and the Cape-Cod prior alone does far better; switch the noise estimate to auto. No prediction for the within fit on this draw.'}</p>` : '');
      slShow();
      if (!many && slMC) return;
      const my = ++slJob, world = slWorld(), acc = [];
      $('dv-sl-table').innerHTML = '<p class="sub">Computing…</p>';
      const step = () => {
        if (my !== slJob) return;
        acc.push(SL.simulate(world, 20, 7000 + acc.length, null, { draw: dvs.slCoupled ? { coupled: true } : {}, fit: { noise: dvs.slNoise, shape } }));
        if (acc.length * 20 < SLN) { $('dv-sl-table').innerHTML = `<p class="sub">Computing… ${acc.length * 20} of ${SLN} draws</p>`; setTimeout(step, 0); return; }
        slMC = {};
        for (const id of ['split', 'cover', 'joint', 'own', 'pool']) {
          const m = acc.reduce((a, r) => a + r[id].mse, 0) / acc.length, v2 = acc.reduce((a, r) => a + r[id].se ** 2, 0) / acc.length ** 2;
          slMC[id] = { mse: m, se: Math.sqrt(v2) };
        }
        slShow();
        slSweep();
      };
      setTimeout(step, 0);
    }
    function slShow() {
      const vt = slTrue.v, fl = slTrue.floor !== null ? slTrue.floor : vt.fits.joint.err, m = slTrue.mom.m, ids = ['split', 'cover', 'joint'], pc = (x) => (fl > 0 ? (100 * x / fl).toFixed(0) : '–');
      if (!slMC) return;
      if (fl > 0) floorBars($('dv-sl-chart'), ids.map((id) => ({ label: SL_SHORT[id], v: 100 * slMC[id].mse / fl, e: 100 * slMC[id].se / fl, kind: id === vt.best ? 'fit' : 'other' })).concat([{ label: 'Chain ladder alone', v: 100 * slMC.own.mse / fl, e: 100 * slMC.own.se / fl, kind: 'ref' }]));
      else $('dv-sl-chart').innerHTML = '';
      $('dv-sl-table').innerHTML = `<table><thead><tr><th>Fit</th><th>Predicted</th><th>${SLN} draws</th><th>Typical error</th></tr></thead><tbody>` +
        ids.map((id) => `<tr><td>${id === vt.best ? '<b>' : ''}${SL.FITS.find((x) => x.id === id).name}${id === vt.best ? '</b>' : ''}</td><td>${slTrue.predict ? pc(slTrue.power ? vt.fits[id].err : vt.fits[id].risk) : '–'}</td><td>${pc(slMC[id].mse)}</td><td>${slRel(slMC[id].mse, m)}</td></tr>`).join('') +
        `<tr><td>Chain ladder alone (Z = I)</td><td></td><td>${pc(slMC.own.mse)}</td><td>${slRel(slMC.own.mse, m)}</td></tr><tr><td>Cape Cod alone (Z = 0)</td><td></td><td>${pc(slMC.pool.mse)}</td><td>${slRel(slMC.pool.mse, m)}</td></tr></tbody></table>` +
        `<p class="sub" style="margin:4px 0 0">Mean squared error of an accident month’s total ultimate per volume (all months, volume-weighted), as % of the joint fit with the true moments (the floor = 100); predicted = floor + split’s or per cover’s bias + the first-order price of fitting${slTrue.power ? ' — with the power shape the price is left out: the predicted column is the limit’s error alone (the floor to about 10%, Finding 87), since the first-order price is 3.7–7.7 against an actual excess of 0.06–0.15 there; read the draws column for the cost of fitting' : ''}. Typical error: root mean square, relative to the expected total. The draws include what the prediction leaves out: the fitted pattern and the Cape-Cod prior.</p>`;
    }
    function slSweep() {
      const sw = SL.sweep({ S: dvs.S, volume: dvs.volume, noise: dvs.noise, noiseRho: dvs.noiseRho }, SL_SDS), m = slTrue.mom.m;
      const flip = sw.findIndex((r, i) => i > 0 && r.best !== sw[i - 1].best);
      $('dv-sl-sweep').innerHTML = `<table><thead><tr><th>Level shock (log-SD)</th><th>Split</th><th>Per cover</th><th>Joint</th><th>J* cover / joint</th></tr></thead><tbody>` +
        sw.map((r) => `<tr${Math.abs(r.levelSd - dvs.levelSd) < 1e-9 ? ' class="hl"' : ''}><td>${r.levelSd}</td>${['split', 'cover', 'joint'].map((id) => `<td>${id === r.best ? '<b>' : ''}${slRel(r.risk[id], m)}${id === r.best ? '</b>' : ''}</td>`).join('')}<td>${slJs(r.Jstar.cover)} / ${slJs(r.Jstar.joint)}</td></tr>`).join('') +
        `</tbody></table><p class="sub" style="margin:4px 0 0">Predicted typical error of each fit (bold: the best), all else as set above. ${flip > 0 ? `The verdict flips between ${sw[flip - 1].levelSd} and ${sw[flip].levelSd}: below, the shared level is too small to pay for its covariances.` : 'No flip in this range.'} More noise or fewer accident months moves the flip to larger shocks. Per cover beats the joint fit in this world at every level: the shock is shared within a cover only, so the cross-cover covariances the joint fit estimates are zero.</p>`;
    }
    // Public data: accuracy over companies, not draws. Every usable company is cut at the latest diagonal and its estimates are scored
    // against its own lag-10 value (not final). The data were not generated by the fitted model.
    function dvRealMany() {
      const sc = DSets.casScore(dvr.ds, (tri, w) => DV.estimate(tri, w, { fitZ: false }), { measure: dvr.measure }), ms = ['bf', 'gb', 'cl'];
      const best = Math.min(...ms.map((m) => sc.methods[m].rms)), pc = (v, d = 1) => (100 * v).toFixed(d) + '%';
      $('dv-many-sub').innerHTML = `${sc.n} companies (of ${dvr.ds.companies.length}; the others have a zero or negative premium in some year${sc.skipped ? `, and ${sc.skipped} could not be fitted` : ''}), each cut at the latest diagonal. Relative error of each ultimate against the company’s <b>10-year value (not final)</b>, root-mean-square over companies and the ${dvr.ds.S - 1} accident years still developing; the best method = 100. These data were not generated by the fitted model, and the companies are not independent draws: a ranking on this data set, not a theorem.`;
      floorBars($('dv-many-chart'), ms.map((m) => ({ label: DV_NAMES[m], v: 100 * sc.methods[m].rms / best, kind: m === 'gb' ? 'fit' : 'ref' })));
      $('dv-many').innerHTML = '<table><thead><tr><th>Method</th><th>Typical error</th><th>Bias</th></tr></thead><tbody>' +
        ms.map((m) => `<tr><td>${DV_NAMES[m]}</td><td>${pc(sc.methods[m].rms)}</td><td>${(100 * sc.methods[m].bias).toFixed(2)}%</td></tr>`).join('') + '</tbody></table>';
      $('dv-many-month').innerHTML = '<table><thead><tr><th>Acc. year</th><th>BF</th><th>Benk.</th><th>CL</th></tr></thead><tbody>' +
        sc.byYear.map((r) => `<tr><td>${dvr.ds.ay0 + r.s}</td>${ms.map((m) => `<td>${pc(r.methods[m].rms)}</td>`).join('')}</tr>`).join('') +
        '</tbody></table><p class="sub" style="margin:4px 0 0">Typical error = root-mean-square relative error in that accident year, over companies.</p>';
    }
    // Switch between the simulated world and the public data set.
    function dvSetSource(src) {
      dvr.on = src === 'cas' && !!dvr.ds;
      dvJob++; dvFsJob++; slJob++; clearTimeout(dvPending); clearTimeout(dvFsPending);
      for (const id of ['dv-world-card', 'dv-fs-card', 'dv-sl-card', 'dv-gran-row', 'dv-btnrow']) $(id).hidden = dvr.on;
      $('dv-yr-card').hidden = false;
      $('dv-cas-co').hidden = $('dv-cas-me').hidden = $('dv-real-note').hidden = !dvr.on;
      $('dv-draw-sub').textContent = dvr.on ? 'public data set' : 'one draw';
      $('dv-many-h').textContent = dvr.on ? 'companies' : 'many draws';
      $('dv-fitz-row').hidden = $('dv-clip-row').hidden = dvr.on;
      if (dvr.on) {
        dvf.fitZ = false; $('dv-fitz').checked = false; $('dv-clip').disabled = true;
        $('dv-real-note').innerHTML = 'Source: CAS Loss Reserving Data (NAIC Schedule P), workers’ compensation, 1988–1997, $000, net of reinsurance (Meyers and Shi 2011). The fit sees the triangle cut at the latest diagonal and nothing else; the 10-year value stands in for the ultimate and is <b>not final</b>.';
        dvDraw(true);
      } else { dvFillSlice(); dvDraw(true); }
    }
    // The public data file is optional: without it (not deployed, or offline) the choice stays hidden. A file that is there but bad says so.
    function dvLoadData() {
      if (typeof fetch !== 'function' || !DSets || !/^https?:$/.test(location.protocol)) return;
      fetch('data/cas-wkcomp-lags.csv').then((r) => { if (!r.ok) throw new Error('absent'); return r.text(); }).then((t) => {
        try { dvr.ds = DSets.casParse(t); } catch (e) { $('dv-src-row').hidden = false; $('dv-src').disabled = true; $('dv-real-note').hidden = false; $('dv-real-note').textContent = 'Public data set not loaded: ' + e.message; return; }
        $('dv-co').innerHTML = '<option value="all">All companies (the sum)</option>' + DSets.usable(dvr.ds).map((c) => c.code).sort((a, b) => a - b).map((c) => `<option value="${c}">Company ${c}</option>`).join('');
        $('dv-src-row').hidden = false;
      }).catch(() => {});
    }
    $('dv-src').addEventListener('change', () => dvSetSource($('dv-src').value));
    $('dv-co').addEventListener('change', () => { dvr.company = $('dv-co').value; dvDraw(true); });
    $('dv-me').addEventListener('change', () => { dvr.measure = $('dv-me').value; dvDraw(true); });
    dvLoadData();
    const dvRefit = () => { if (dvr.on) { dvUltimates(); dvRealMany(); return; } dvUltimates(); clearTimeout(dvPending); $('dv-many-sub').textContent = 'Computing…'; dvPending = setTimeout(dvMany, 150); clearTimeout(dvFsPending); $('dv-fs-sub').textContent = 'Computing…'; dvFsPending = setTimeout(dvFS, 300); };
    $('dv-fitz').addEventListener('change', () => { dvf.fitZ = $('dv-fitz').checked; $('dv-clip').disabled = !dvf.fitZ; dvRefit(); });
    $('dv-clip').addEventListener('change', () => { dvf.clip = $('dv-clip').checked; dvRefit(); });
    $('dv-gran').addEventListener('change', () => { dvs.gran = $('dv-gran').value; dvs.slice = 0; dvFillSlice(); dvRender(); dvRefit(); });
    $('dv-slice').addEventListener('change', () => { dvs.slice = +$('dv-slice').value; dvRender(); dvRefit(); });
    $('dv-fs-coupled').addEventListener('change', () => { dvs.coupled = $('dv-fs-coupled').checked; clearTimeout(dvFsPending); $('dv-fs-sub').textContent = 'Computing…'; dvFsPending = setTimeout(dvFS, 50); });
    $('dv-sl-coupled').addEventListener('change', () => { dvs.slCoupled = $('dv-sl-coupled').checked; slPanel(true); });
    $('dv-sl-noise').addEventListener('change', () => { dvs.slNoise = $('dv-sl-noise').value; slPanel(true); });
    $('dv-sl-shape').addEventListener('change', () => { dvs.slShape = $('dv-sl-shape').checked; slPanel(true); });
    $('dv-pervol').addEventListener('change', () => { dvs.perVol = $('dv-pervol').checked; dvRender(); });
    $('dv-draw').addEventListener('click', () => { dvs.seed++; $('dv-seed').value = dvs.seed; dvDraw(); });
    $('dv-seed').addEventListener('change', () => { const v = Math.floor(+$('dv-seed').value); dvs.seed = Number.isFinite(v) && v >= 0 ? v : 1; $('dv-seed').value = dvs.seed; dvDraw(); });
    $('dv-csv').addEventListener('click', () => { if (dvData) download(`credibility-development-seed${dvs.seed}.csv`, DV.toCSV(dvData)); });
    return { start: () => { dvFillSlice(); dvDraw(true); }, redraw: dvRender };
  }
  root.UIDevelopment = { init };
})(typeof window !== 'undefined' ? window : globalThis);
