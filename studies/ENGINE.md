# The study engine

How to write, run and cite a study. One import gives everything a study needs, for simulated and for
real data: `const L = require('./lib.js')` (`studies/runs/lib.js`; its header lists the parts). The fits
are the app's own (`L.E` = `app/engine.js`), so a study and the page always agree.

## The one shape of data

`{ X, w }`: `X[j][t]` is the ratio (claims per volume) of unit j in period t, `w[j][t]` its volume.
**`w = 0` means "not observed"**, whatever number `X` holds (write 0, not NaN); a year with volume and no claims is `w > 0, X = 0`.
Every named fit takes this and returns at least `{ rates, z, mu }` (`z` is null for the BLUPs, `mu` for the fit without a collective, `own/1`). A unit with no observed year gets the
portfolio level; one with a single year gets the others' pooled noise variance.

**Named fits** (`L.fit(name)`): `own/1` (own mean), `pool/1` (one level), `BS/1`, `BSy/1` (see below), `thesis/1` (the thesis's full
covariance table), `corrBS/1` to `/5` and `BLUP/1` to `/5`; the app shows `corrBS/3` and `BLUP/3`. What the numbers mean:
the comment above `FITS` in `app/engine.js`.

### `BSy/1`: Bühlmann–Straub with a year-centred noise variance (opt-in, `E.fitBSYear`)

`BS/1` with one change: `σ̂²` is the weighted residual variance after a cohort effect *and a year effect*
(`Xⱼₜ = aⱼ + eₜ`, observed cells), so a bad year for everyone is not booked as noise. Means, `τ̂²` (cut at 0),
`z`, `b` and rates are `BS/1`'s. Not on the page and no default. `app/bs-year.test.js`.

| Data | What holds |
|---|---|
| Complete, `wⱼₜ = vⱼuₜ` (same share of volume per year) | Proved (Finding 143): `σ̂²` is `(J−1)(T−1)`-degrees-of-freedom centred residuals, `τ̂²` that of eq. (39); a year effect moves neither, moves every rate by its average, and leaves all differences |
| Other volumes, or a cell missing | `σ̂²` still does not move under a year effect (the two-way fit absorbs it; computed in the tests, not in Lean). The means, `τ̂²`, `z` and the differences **can** move; the fit's `notes` say so and give the departure from proportion (`profileGap`) |
| Groups of cohorts with no year in common | A warning: a year effect goes into the differences between the groups |
| A cohort without any year; with one year | Left out and given the portfolio level (`onObserved`, named fit only); a single year adds a mean but nothing to `σ̂²` |
| One cohort, no cohort with two years, or no degree of freedom | An error that says which |

The rates are on the average level of the years fitted on, and `σ̂²` leaves out the shared yearly swings, so a stated
error for next year from this fit's `K` lacks them.

**No gain shown on data (S245).** On county corn loss costs with large common year effects it cut `τ̂²` to 0 far
less often than `BS/1` but did not predict better (relativities 103.8 against 99.8, pool = 100, ± 2.6, 5 fit
years; level with `BS/1` with 23 years), and did not beat the pool. Do not offer it as a remedy.

## A simulated study

```js
// S999. Question: how much does corrBS gain over BS when rho = 0.6? (Example, not a logged study.)
// PROTOCOL: score = volume-weighted MSE in % of the best blend; paired 2 SE; against the idea: BS equal or better.
// Run: node studies/runs/example.js [draws]
'use strict';
const L = require('./lib.js'), { E } = L, { N } = L.args({ N: 200 }), SEED = 2026;
const bs = L.fit('BS/1'), corr = L.fit('corrBS/3');
L.study({ S: 'S999', seed: SEED }, () => {
  for (const p of L.grid({ regime: ['app', 'thesis'], T: [5, 10] })) {
    const world = E.makeWorld({ J: 8, T: p.T, rho: 0.6, ...L.regimes[p.regime] }), best = E.floorBlend(world), r = E.rng(SEED);
    const s = { best: [], bs: [], corr: [], S: [] };
    for (let k = 0; k < N; k++) {
      const { data, levels } = E.draw(world, r), se = (f) => E.weightedSE(data, f.rates, levels);   // levels = the truth
      const a = bs(data).rates, b = corr(data).rates;
      s.best.push(se(best.apply(data))); s.bs.push(se({ rates: a })); s.corr.push(se({ rates: b })); s.S.push(L.msd(a, b, data.w.map(L.sum)));
    }
    const m = L.meanSE(s.best).m;
    console.log(`${p.regime} T=${p.T}: BS ${(100 * L.meanSE(s.bs).m / m).toFixed(0)}, corrBS ${(100 * L.meanSE(s.corr).m / m).toFixed(0)}; corrBS - BS ${L.pm(L.paired(s.corr, s.bs), 100 / m)}; apart S ${L.pm(L.meanSE(s.S), 100 / m)}`);
  }
});
```

A fit never sees `levels` or `world.truth`; only the score does. `best` is the floor: the best blend with the
true parameters. The options of a world and their defaults: the comments at `DEFAULTS` in `app/engine.js`
(`rho`, `noiseSpread`, `spread`, `minT`, ...). Report the three regimes (`L.regimes`), not one; `thesisShape` sets
`noiseSpread` and `spread` itself, so spread it last and don't cross it with those axes.

Many worlds, on all cores:

```js
function runWorld(p) { /* its own E.rng(seed); returns plain data, no functions */ return { d: L.paired(a, b), f: floor }; }
L.study({ S: 'S999', seed: SEED }, async () => {
  const rows = await L.mapWorlds(__filename, worlds, runWorld, jobs);   // jobs from L.args; print only after this line
  const t = L.tally(rows);   // { worse, better, even, n, mean, min, max }: beyond 2 SE, in % of each floor
});
```

`runWorld` stands at the top level of the file. One seed for all worlds makes the worlds dependent: a ± for a
mean over worlds then has to be computed draw by draw. Models: `gain-price-app.js` (simple, with a full protocol),
`blup-verdict.js`. Check with `grep -l 2026 studies/runs/*.js` whether your seed has been used on the same worlds.

## Two fits side by side

Beside the errors `M0`, `M1` of two fits report `S = L.msd(ratesA, ratesB, w)`, the mean squared difference of
their rates, in the same weights (`data.w.map(L.sum)` beside `E.weightedSE`, the held-out volumes on real data).
It needs no truth. For squared error (Finding 147, `Selection/ChooseOrAverage.lean`; not for the Poisson deviance):

- The plain average of the two rates has error `(M0 + M1)/2 − S/4`. It is no worse than both iff
  `|M0 − M1| ≤ S/2`. Fits that are close are not for that reason worth averaging: `M1 − M0` is then usually of
  first order in their distance and `S` of second.
- Any data-driven choice between them has `√M ≤ √M0 + √S`.

**When a fit is chosen by a score, say what the choice can cost** (Finding 153):

- Always: the chosen rule loses at most the difference of the scores' errors (score minus true error) at the
  chosen and at the compared rule.
- If `D` is an unbiased estimate of `M1 − M0` with variance `V`, from data the two rates do not use, taking the
  sign of `D` costs on average at most `√V/2` over the better rule. With bias `b`: `√V/2 + |b|`. A cutoff other
  than zero gives the bound up.
- A held-out-year score with refits, or a rule decided on the data it is applied to ("balance by rule",
  "groups or none"), has only the first statement.

## A study on real data

```js
// S998. Question: does credibility beat the class's own mean on next year's loss ratio? (Example.)
'use strict';
const L = require('./lib.js');
const data = L.table(L.csv('workerscomp.csv'), { unit: 'CL', period: 'YR', w: (r) => r.PR / 1e6, x: (r) => r.LOSS / r.PR });
L.study({ S: 'S998', seed: 'none' }, () => {
  const T = data.periods.length, loss = {}, ids = ['own/1', 'pool/1', 'BS/1', 'corrBS/3'];
  for (const { held, fit } of L.holdOut(T, 3)) {   // fit on the 3 years before the held-out one
    const train = L.keepYears(data, (t) => fit.includes(t));
    for (const id of ids) {
      const { rates } = L.fit(id)(train), w = data.w.map((r) => r[held]);
      (loss[id] = loss[id] || []).push(L.dot(w, rates.map((p, j) => L.LOSS.se(p, data.X[j][held]))));
    }
  }
  for (const id of ids) { const r = L.relative(loss[id], loss['pool/1'], loss['BS/1']); console.log(`${id}: ${r.v.toFixed(1)}% of pool; difference to BS ± ${(2 * r.se).toFixed(1)} (2 SE, ${T - 3} years)`); }
});
```

Models: `nfip-zone.js` (held-out years), `article3-sizecurve.js` (triangles, bootstrap over companies).
Few held-out years make the SE itself uncertain: say how many there were.

## Which error a fit reports, and what the default rests on

- *Errors.* `L.E.jackknifeMSEP` (corrBS) and `jackknifeMSEPBlup` give `msep`, the error to report: it adds both parts that the plug-in error misses, the price of
  fitting and the shortfall of the stated error itself. `naive` in the same object, `premium()` without its last argument and the portfolio errors in `balanceAuto` are plug-in figures:
  too small on average for the best linear predictor on unbiased moments with `K̂ ≻ 0` (Finding 144). With a `τ̂²` cut at zero they can also be too large. In a study with a known truth, score against the truth, never a stated error.
- *The default `corrBS/3`* shrinks each cohort's noise variance by a weight from the volumes. It was chosen by simulation (S92) and is not proved best: with variances up to 256 times apart it
  lost to the own-data weight in 8 of 8 worlds (S229), and no fixed weight is safe in every portfolio (Finding 150). Compare with `thesis/1` when the variances may differ that much. Today's weight is `β̂²/(β̂² + Wⱼ)`: the fitted spread `β̂²` enters,
  but `Wⱼ` knows the cohort's volumes and years, not its own scale.
  *Weak spot: few claims a cohort, 30 cohorts or more.* There the default had on average more error than `BS/1` (125 against 106 % of the floor in S254, seen after the run; S253). Fit `BS/1` beside it, and limit large claims first.
  What is safe is not a weight but a bound on the factor by which `σ̂ⱼ²` may be changed (Finding 155; one cohort, known mean and `τ²`).
- *Equal or nearly equal volumes: the default's weight is not steady* (S267, S268). With exactly equal volumes round-off decides it, so the same data in other units can get other rates; with nearly equal ones tiny volume differences do.
  `L.fit('corrBS/4')` and `L.fit('corrBS/5')` (not on the page; the same fit when a cohort has 4 years) do not depend on units or order and much less on tiny volume differences (S270: above 0.1 in about 1 of 100 portfolios with 5 years, `corrBS/3` in half).
  From 4 years on they were better than `corrBS/3` with equal volumes and level elsewhere on average, but lost 14 to 18 points in two kinds of worlds, twice (S268, S270: the thesis's variances with rho 0.9; many cohorts with rare large claims).
  With 2 or 3 years the data do not tell true spread from kurtosis: `corrBS/4` pools (lost up to 117 points where the variances differ), `corrBS/5` does not (lost up to 39 with skewed claims and equal variances). **Neither passed its protocol, so the default stays.** With few or rare claims and equal volumes fit `BS/1` beside it.
- *Small credibility factors (about 0.1 to 0.2), 100 cohorts or more, skewed claims:* `corrBS/3` can lose to the plain volume average (S267, S268). Use `BS/1`, or eq. (39) with the total kept, `E.keepTotal(L.fit('corrBS/2')(d), d)`; elsewhere the latter was mostly much worse than the default.
- *A bounded pull, experimental:* `L.E.fitVC(data, { vcW: 'kappa', tau: 'minque', pull: true })` keeps `σ̃ⱼ²` within `1 + √(relative variance of σ̂ⱼ²)` times `σ̂ⱼ²`, up or down; no bound where `σ̂ⱼ² = 0`
  (that keeps Finding 51's protection, so the theorem does not cover those cohorts). It is no default and no named fit. S231 (56 worlds): better than `corrBS/3` in 37, worse in 11, mean −9.3 points of the floor; it costs up to 21 points with equal variances and 3–5 years, and gains most where the variances differ much.
  Whether shrinking pays for the rates cannot be read from the noise variances alone: the sign also depends on `τ²` and the volumes (Finding 163). `opts.oneWeight` (one fitted weight for the portfolio, `oneWeight: max(τ̂², 0)` of a first `corrBS/3` fit), experimental and no named fit: S232 (40 worlds) found it better than `corrBS/3` in 21, worse in 4 (at most 3.2 points of the floor), mean −1.6 points, and behind `pull` and the own-data weight where the variances differ much.
  The default stays by the protocol's rule. If you know that the noise variances differ a lot, try it, and report it as an experimental option.

### Every stated error, and how often the price is in it

The truth-based errors of a simulation (`E.weightedSE`, `E.runMany`) are not listed: a fit cannot state them.
"Price" is what estimating the parameters adds, `g₃ = E B²`. A stated error from fitted moments lacks it and a
second term, about as large by a heuristic (Finding 144), so the target is the plug-in plus about `2g₃`.

| Error (`app/engine.js`) | From | How often the price is in |
|---|---|---|
| `levelMSE` | `fitBLUP` and the fits built on it (taper, auto, loyo), `fitGroupLevels`, `fitGroups` | not at all (plug-in) |
| `levelMSE` of balanced rates | `balanceFit`, `balanceAuto` | not at all (plug-in, on the shifted weights) |
| `premium(fit, …).level`, `.mse`, `.typical` with no `levelMSE` passed | any fit with a `K̂`: `BS`, the thesis fits, `corrBS`, `BLUP`, groups | not at all |
| the same with `levelMSE` = a jackknife's `msep` | the caller passes it (the page: unbalanced `corrBS` and `BLUP`) | twice, as below; the noise part `σ̂²/w_next` is added as is |
| `msep`, `typical` | `jackknifeMSEP`, `jackknifeMSEPBlup` (`MODELS.vc.msep`, `.blup.msep`) | **twice**: `g₃` once as the jackknife spread of the rates, and the second term as the bias correction of the plug-in |
| `naive`, `g3` | the same calls | `naive`: not at all; `g3`: the price alone |
| group effects `mse` | `groupEffects` (in `fitGroups`) | not at all |
| balance readout `errTarget`, `errFit` | `balanceAuto` | not at all |
| `floor` and `gain.*` | `gainPrice`, `blupBlendSpread` | not at all. `gainPrice(…).price.*` are first-order prices, reported on their own, never added to an error |
| `loyoLoss` | a held-out-year score, not an error of the rates | carried empirically by refitting on `T − 1` years, plus the held-out cell's noise |

Not errors of rates (standard errors of parameters or diagnostics, where the price does not apply): `bsSE` and
`gainPrice(…).se`, `noiseShape`'s `skewSE` and `kurtSE`, the size-curve SEs, `balanceAuto`'s `seD`.

How far this goes:

- No default was changed. The level errors are too small on average (S18: 0.50–0.87 of the true error for `corrBS`
  as it was then; S248, median over worlds: BS 0.70, balanced BLUP 0.80–0.88 by skewness). *Corrected 2026-12-26:* this said the
  plug-ins are too small "wherever they were measured". S248 found the portfolio readouts and the group effects too
  large in many worlds (group effects in 12 of 24).
- **The jackknife was not extended (S248, rule fixed beforehand): all seven errors without one failed.** For BS it
  removes the bias (0.70 → 0.94, closer in 93 of 96 worlds) but is worse for the data set in hand in 34 of 96 (limit 19).
  For balanced BLUP, the fit's portfolio readout and group levels it overshoots and is worse for the data set in hand
  in almost every world. So read a plug-in level error as usually too low (BS: typically about 30 % too small in
  squared error, at `T` = 3 to 8), not as a safe one.
- Finding 144's proof of the sign needs unbiased moments, `K̂ ≻ 0` and a fixed class of rules. The app's `ρ̂`,
  `σ̃ⱼ²` and `τ̂²` are clipped, shrunk or truncated, and a blend re-estimates its average `b` on `K̂`: for these
  fits it is **not proved**. With no level differences and a truncated `τ̂²` the plug-in can be too large; for a cut `τ̂²` or a refitted average alone Finding 158 bounds by how much.
  With the Fay–Herriot `τ̂²`, normal noise and a known `σ²` there is a stated total error (volume weights, levels given) that is on average not too small, with cut and average together: `σ²(J + 4 − 2Σpull)` plus the
  weighted squared adjustments `Σwⱼ(rateⱼ − yⱼ)²`, on average at most `4σ²` too large (Finding 165). No fit reports it. For one portfolio it is noisy and can be negative; for skewed claims, or `σ̂²` with few degrees of freedom, it can be too small on average. For an estimated `σ̂²` under normal noise and independent cohorts, average the pull over smaller noise estimates (Finding 172, partly by hand): then it is safe on average again.
  Do not state an error with moments from *other years of the same cohorts* and call it safe: the levels are shared (counterexample in Finding 158).
- The two halves of the jackknife's addition are not equal in the saved run: over the 27 worlds of
  `msep.out.txt` the bias correction is 0.1 to 1.2 times `g₃`, median 0.5 (*post hoc*, 2026-12-24, arithmetic on
  its rounded columns; the fits of that time). Both are estimates, so this does not measure the true second term. The jackknife was right within about ±15 % (S19), its `g₃` up to
  2.7 times too large at `T = 5` (S22), and it has no cross term for a blend (S23).
- **The total's error from the yearly totals** (opt-in `E.totalSpread`, next section) is not in the table: it is not built from the fit's moments, so the price of fitting does not apply to it.
- **Young years in the ultimates steps** (Finding 201; checked 2026-12-27, code read): `ultimates.js` and `monthly-ultimates.js` use volume `w·p̂` with one noise level and fit no part belonging to the accident year or month. `BSy/1` does not either: it takes out an effect shared by all cohorts in a year. With such a part the volume `w·p̂` gives large, mature years too much weight and can be worse than `w` (Findings 123, 201); no fit for it is in the package.
- Only `engine.js` was checked. The errors of `ultimates.js`, `lines.js`, `monthly*.js` and the other modules
  were not.

## The portfolio total's error from its yearly totals (opt-in, `E.totalSpread`)

`E.totalSpread(fit, data)` states the error of the total's **level** from the spread of the portfolio's yearly rates (Finding 204 (a), `Ŝ`): no correlation between cohorts is estimated, and no rate, fit or default changes.
`fit`'s total must be own experience's: `BS/1` as it is, any other fit through `E.keepTotal(fit, data)`.

```js
const fit = E.keepTotal(L.fit('corrBS/3')(data), data);
const r = E.totalSpread(fit, data);   // { total, variance, se, years, outside, text }
console.log(r.text.join('\n'));       // the number with its limits: print all of it, not r.se alone
```

`total` is the volume-weighted rate, `se = √variance`, `years` the number of years it rests on, `outside` the sentences on conditions that fail (also in `text`).

| Data | What comes out |
|---|---|
| Shares constant, every year under half of all volume | `Ŝ`; right on average (Lean, `TotalSpread.integral_spreadError_shifted`) |
| All years of equal total volume, two or more | `s²/T` (Lean, `integral_sampleVar_div`) |
| Cohorts' shares change, or a cohort is missing in some years | `Ŝ`, with "Outside the proof" and the largest change in points. The yearly totals then also move with the mix: too large on average if the levels are fixed and volumes do not react to results (by hand, not in Lean) |
| A year with half the volume or more (unequal years), two unequal years, one year | no number (`variance`, `se` null) and the reason |
| The fit's total is not own experience's | no number; the message names `E.keepTotal` |
| Years without any volume | left out, not counted in `years` |

Changed shares give a number because real volumes are never in exact proportion, and the error then goes to the safe side under the condition above; how far is not estimated, and the other limits below still hold.
The others give none because the formula is then undefined or about another total.

**Limits** (printed with the number). Right on average, not with a kept probability: with rare bad years the true total lay above its 95 % limit far more often than 5 % (Finding 204 (d), S255). Too small when years move together
(stated 66, 31, 10 % of the true squared error with AR(1) noise of 0.2, 0.5, 0.8 over 5 years, by hand; on US murder counts, S257, not insurance, the error built on it was still too small), too large with a trend. It is not the
error of next year's outcome, and not of any cohort's rate. From few years it is itself very uncertain (relative standard deviation 71 % at 5 normal years with a shock equal for all, Finding 204 (c)), and more cohorts do not help.

## Cautions when fitting

- **An invalid table of the levels: which projection** (Finding 200, S250, protocol first; simulated worlds only). `E.projectPSD` (Frobenius) and `E.projectPSDNoise(A, S)` (in units of the noise). Both fits (`slices.js`, `layers.js`) keep Frobenius; `{ project: 'noise' }` tries the other. Layers: the noise version was worse for the total premium, mostly at 10 and 30 cohorts. Slices: about 1 % better on independent increments, but on coupled draws with a fitted noise shape the error was three times as large (the noise blocks are then presumably close to singular; not checked). Being nearer to the true table does not decide this.

- **No guarantee for the default's `τ̂²`** (Findings 164, 186; proved for the full `corrBS/3`, with its correlations and own variances). With one small cohort far out among large ones, Bühlmann–Straub's `τ̂²` and one step of MINQUE (the default's) fall
  towards zero as the other volumes grow, and that cohort is pulled in: the total error has no ceiling beyond the levels' own weighted square `Σwⱼ(μⱼ − μ̄)²`, which holds for every `τ̂²`. The Fay–Herriot `τ̂²` has one, less than four times own
  experience's, for any volumes, levels and noise law if the noise is not overestimated on average. Proved for rates with one common `σ̂²` and no correlations; for `fitVC(d, { tau: 'fh' })` with its fitted table only the adjustments are bounded,
  in the fitted noise units, and with own noise variances the total can be far above four times own experience's (Finding 170: 6.8 times at 10 cohorts, 41 times at 50, computed, normal noise, one noisy cohort far out). A cap, not a gain: in ordinary worlds Fay–Herriot was behind the default in 32 of 48 (S100), and with 50 cohorts and a small one 5 to 7 standard errors out it was also the worse one. So this is no reason to switch;
  it tells which portfolios to look at: a small cohort far out beside much larger ones that agree closely (ten cohorts, 100 against 10,000 expected claims, the small one three times worse: 6.7 times own experience's error, 1.9 with the budget below; `notes/default_no_guarantee.js`). Taking the larger of the two `τ̂²` was tried and dropped (S233): it
  protected a far-out cohort as Fay–Herriot does, but cost up to 6.6 points of own experience's error against the default in ordinary worlds (the largest with no real differences between cohorts and unequal volumes; limit set beforehand: 5).
- **Two limits with a guarantee for any fit** (Findings 170, 171; the first is opt-in in the package, the second is not in it; no default changed). For the total (`E.budgetLimit(fit, data)`, `app/budget-limit.test.js`; a line in the fit's `notes` when it binds; the fit's stated errors are dropped, since they are not those of the limited rates): with `G = Σwⱼ(rateⱼ − yⱼ)²` and `B` the sum of the cohorts' own unshrunk noise estimates, multiply every
  adjustment by `min(1, √(B/G))`; the total error is then on average at most four times own experience's, whatever the fit, if `B` is right on average or below (uncorrelated years, variance inversely proportional to volume). For each cohort: move it at most `c` of its own standard errors;
  its error is then at most `(1 + c)²` times own experience's. If both `E.keepTotal` and the budget are wanted, keep the total first: the budget then leaves it kept, and its guarantee holds for any rates. Both cap losses and show no gain. Their cost in ordinary portfolios (S234, 48 ordinary worlds): the budget at most 1.3 points of own experience's error, on average nothing; the limit per cohort at `c = 2` up to 10 points, most where the cohorts do not differ. Do not use the limit per cohort as a general rule.
- **Average level or next year's** (Finding 187). Simulated errors against the level behind the data carry over to next year only if levels stay or drift without regard to the past. If cohorts move 10 % further from the average, credibility's error went from 81 to 97 % of own experience's in a computed example (500 cohorts, five years, `notes/next_level.py`); if they move closer, to 66 %. Say which target a study scores.
- **Opt-in: `E.gainShown(data, { k, error })`** (Findings 173, 178, 179; `app/gain-shown.test.js`). What the data show, with a stated error (5 %) and for any claims law, of the mean gain over own experience at this portfolio's levels, for one common `k`. `atK`: a fixed `k`
  equal to the one used (default: the one with the smallest own score; or pass a fit's `σ̂²/τ̂²`), any volumes and years; `procedure`: the whole method, choice of `k` included, only for the same number of equal-volume years in every cohort and cohort volumes within 5 to 1. `text` is the report in three lines and says when it is silent and why.
  It assumes one `σ²` per unit of volume and no year effect, and is not about `corrBS`'s own rates. Silent is the usual answer below about 1000 cohorts of equal volume, and does not mean "no gain".
- **Opt-in: `E.keepTotal(fit, data)`** (Findings 178, 181, 184): one constant added to all rates so that the volume-weighted total is own experience's; the same as `E.balanceFit` with exposures. Off by default. The proofs need it, under yearly shocks too; what it buys in ordinary worlds is almost nothing (S236: −0.6 to +0.1 points
  for the score's fit). A shift common to all data moves the default's rates by just that shift anyway. With correlations in the fit it can cost (up to about 40 % more error at strong correlation, S27–S29), so keep it off for `corrBS` and `BLUP` unless the total must hold.
  Without a fitted correlation, a fit with own noise variances (`E.fitVC`) says in its `notes` when its total is more than 1 % off own experience's, and names this option (Finding 198: the gap is exactly what one constant gives back).
- **A gain shown by the next year** (Finding 185; not in the package, `notes/next_year_test.py`). A table made from the years before can be judged against own experience by the year that followed, with a finite-sample guarantee under any year shock or drift, if claims come in independent units and those in lowered
  cohorts have a known largest amount. About 500 cohorts for claims counts, 1000 for capped amounts, 100 to 200 with three years in a row. A plain normal test on the held-out year needs about 200, but was wrong in up to 10 % of the portfolios at a stated 5 %, and in 15 to 22 % when claims cluster by cohort and year.
- **Volumes that change from year to year and a new year factor every year** (Finding 184; not in the package, `notes/robust_table.py` shows the steps). Divide each cell by a basket of all cohorts with weights that are the same in every year, estimate each cohort's noise from its separate years
  on that table (three blocks of years, none with more than half of the volume), choose `k` by the score and keep the total. Then the price of choosing `k` is at most of order `√J` cohorts' noise for any claims with four moments. Do not leave the cohort out of its own index in a small portfolio: in the
  worlds computed that made the rates worse than raw own means at 20 to 30 cohorts. The bound itself is below own experience's noise only from thousands of cohorts.
- **Showing a gain** (Findings 173, 174; not in the package). For a `k` fixed before looking at the data and one noise variance per unit of volume there is a lower limit for the mean gain over own experience that holds for any claims law (`notes/gain_shown.py` computes it): about 100 cohorts are
  needed for a quarter of the right `k`, 300 to 1000 or more for the right one, and a year effect must be removed first. For the `k` fitted on the same data there is a limit too, from separate years (Finding 179, `notes/gain_chosen.py`), but it speaks only from about 1000 cohorts at equal volumes and 10,000 at volumes 1 to 5; from the own means alone none can exist (Finding 180). That credibility gained *in this portfolio*, or beats the average, no number can show without an outside limit on how heavy the claims' tail is.
- **Choosing `k` by a score** (Findings 167–169; no named fit does it). The unbiased score is within a constant times `√J` cohorts' noise of the best `k`, for independent cohorts with one noise variance per unit of volume; no rule that chooses one `k` has a better order in the worst portfolio. With unequal noise
  variances and a pooled `σ̂²` it can cost `J/4`; with each cohort's own unshrunk estimate in the score the order `√J` is back, for any claims law with a variance if the volumes stay within a fixed factor (Findings 175, 178; independent years of equal volume). With a common added year shock take each year's *volume-weighted* average off first: each cohort's residual estimate then keeps the order (Finding 182, with a fitted average; not the plain average, and not the spread between years, whose price grows like `J`). (Corrected 2026-12-24: this line said that under a year shock only a pooled estimate has the bound.) Trials: with own noise estimates the score was 0.7 points better on average than with a pooled one (almost only with very skewed claims) but behind the default in 22 of 24 worlds with unequal noise (S235); under a 20 % yearly shock residual estimates won in the 8 worlds where cohorts differ (4.5 to 16.7 points) and lost in the 8 where they do not (0.9 to 3.4) (S236). A shock that multiplies all claims alike (inflation, weather) can make the choice of `k` cost much more if volumes differ; adding one constant to all rates, so that the total stays own experience's, limits that to `2√2·φ·√(AV)` (Finding 181; `φ` the shock's size, `A` the levels' spread, `V` own experience's noise). Search the whole curve: the score can have two valleys.
- **The Fay–Herriot `τ̂²`** (`fhTau`, `fitVC(d, { tau: 'fh' })`, not a default; Finding 145). Its mean is at
  least as large on unbiased *estimated* noise variances as on the true ones, when the estimates are unbiased
  given the cohort means and positive definite (normal noise, or variances from other data). With skewed claims
  and variances from the same cells it can be lower (simulated, small `τ²`). The comparison is with the same
  estimator, not with `τ²`; the engine's clipped and shrunk `Σ̂` is not covered.
- **A trend or another column** (Finding 146): report `γ̂² − 2 Var γ̂`, an unbiased estimate of what the column is
  worth, not a test at two standard errors. Its sign changes at `√2` standard errors. It says nothing about a
  rule that *selects* by that sign, and not about a `τ̂²` refitted without the column. No fit in the package
  adds or tests a tariff column yet.
- **A tariff fit** (none yet; Finding 151): never iterate a Tweedie or gamma GLM (`p ≠ 1`) with entity levels as
  offset and then credibility; it underprices every class of a one-way tariff. Refit without offset in the
  weights `w(1 − z)`, or rescale per class. `p = 1` balances.

### Rankings behind the defaults (simulation only)

Moved here from the paper on 2026-12-25 (owner's rule: no claim there rests on simulation alone; list in `notes/simulation-claims.md`). Every line is a ranking in the worlds of `studies/LOG.md`, not a theorem and not advice for a portfolio.
Points are per cent of the floor (the best blend with known moments) unless the line says otherwise. The questions still open stand in the paper, "Open questions from simulation".

- **The default fit.** `corrBS`, with the variance step of the time, was best or near best in most of 45 worlds (S17). Without correlation it was 0.8 to 2.8 points better than `BS/1` in 8 of 8 worlds, and `ρ̂`, cut at zero, cost at most 0.4 (S101).
  In other worlds without correlation the thesis's full table lost to `BS`, 114 against 111, because of its separate variances (S6).
- **Best linear predictor or blend on the same `K̂`.** Unshifted, `BLUP/3` was better than `corrBS/3` in 24 of 56 worlds and worse in 5, by at most 1.3 points (S72, S74); shifted to balance, better in 34 and worse in 3, by at most 0.5 (S72). With noise variances over a factor 256 it lost to `thesis/1` in 4 of 8 worlds, by up to 11, and won in 2, by up to 16 (S229).
- **Choosing the variances by gain against price** (`E.fitVCGP`): 3.4 ± 0.4 points worse than `corrBS/3` over 24 worlds, up to 18.9, better in none (S228); its price is that of unshrunk variances. Keep the shrunken ones.
- **Balance.** `balanceAuto` lost at most 9 points against the better of always and never balancing (never: up to 15; a held-out choice: up to 83), but about 1 more than never on average (S76, S84). The cross-fitted level (`balanceFit` with `target: 'crossFit'`) cost at most one point more than exposure balance without
  correlation and 2 to 46 points less at `ρ = 0.6` (S63); with noise variances far apart it is a poor level (S75), so let `balanceAuto` decide.
- **Clipping `ẑ` to [0, 1]**: at most 0.1 points of difference (S83, S95), so the package keeps `ẑ` and warns. A true factor of 1.74 clipped to 1 costs 30 % (Finding 36, exact).
- **A mix of blend and predictor chosen on one held-out year** cost 5 to 14 times what it could gain with independent years, 2 to 5 times with persistent shocks (S64): take the predictor as it is. `b ≥ 0` cost up to 161 points against damping `K̂` in short histories (S145).
- **Damping a full table** (144 portfolios, normal cells, proportional volumes, predictor form; S208). Mean squared error above the best fixed `θ`: leaving out one period at a time 0.3 to 0.7 % on average, at most 4 %; `dampRule` 0 to 2 % with no or positive correlations and 6 % (at most 20 %) with mixed signs. S14 found leaving out a year no help
  in the app's blend. The exact variance of the covariances in place of the correlation's noise did worse at `ρ = 0.9` and about the same up to 0.6 (S39).
- **Tapering** (`fitBLUPAuto`, `taperSignal`): only for the predictor and about 20 ordered cohorts; where it helps most the signal tapered too seldom (S36, S46, S47). For the blend it gave nothing over damping (S33).
- **Crossed tables** (`app/crossed.js`, `method: 'reml'`, the default there): against the pools cut at zero better in 49 of 96 worlds, worse in 16, by at most 2.9 points (S71); in 128 small tables better in 72, worse in 27, by at most 6.1 (S70).
- **Groups or none.** `fitGroups` uses one GLS pass on the pairs; a second did not pay (S69). On 48 worlds with eight regions choosing on held-out years, always and never using groups were within 0.2 points on average; never cost up to 10, the other two 5 to 6 (S77).
  *Grouping by the cohorts' own estimates* is not in the package: a cut chosen on held-out years lost to one group in 56 of 72 worlds (S96).
- **Choosing between fits by a rolling origin** (S198): at 5 to 80 cards the full fit was the better default when its structure held, choosing helped when it did not; a nested score needed about 70 months.
- **Tariff first, then credibility** (S214). One pass read 11, 51, 72 and 89 % of `τ²` at 2, 5, 10 and 30 entities per cell (`z` = 0.5), 92 to 98 % with the leverage correction; against Campo and Antonio's (2022) form of the loop it lost 3, 9, 5 and 2 points (known tariff = 100). With one or two entities per cell and low `z` the correction itself cost up to 11 (`p = 1`) or 21 (`p = 1.5`).
- **A range for the fitted `k`** (Finding 141, opt-in): `E.kRange(data, { B, level, seed })` resamples cohorts and gives, per cohort, the share of the gain that would be lost if the true `k` were at either end. Too narrow with few cohorts (S225); never report it as a safe interval.
- **No range for `k` is known to hold on skewed claims** (S271): `E.kRange` was below 93 % in all 96 worlds compared (nominal 95), and the exact normal-theory interval (not in the package) fails too, mostly more so with many cohorts.
- **Price of a fitted `k` with skewed claims** (S222): in 27 of 27 designs with even yearly volumes the portfolio lost less than the normal formula says; single cohorts can lose more. Resampled 95 % ranges for `k` from 20 cohorts held it in 81 to 87 % of cases (S225).
- **Fitted span pricer** (S120, S121): with coefficients stacked on held-out years it lost to the product by 10 to 49 points of the totals' error in skewed zero-inflated worlds (200 cohorts, 5 years). The closed form (S121) showed no difference beyond noise there and won by 8 points with 1000 cohorts and 10 years. At ordinary sizes use the product.
- **One step of MINQUE for `τ̂²`** (the default's `tau: 'minque'`, against eq. (39); S167): better on the premium's error in 143 of 156 worlds and worse in none, by 5.4 points on average (9 with spread in `σⱼ`, 1.8 with equal `σⱼ`), heavy tails included.
  With equal `σⱼ` the smallest cohorts lose 3 to 4 points while the large ones gain. On claims data mixed (S126, S127).
  **Not on claim counts** (S254): in 144 worlds with 1 to 12 expected claims a year the same step with pooled weights was better in 143 and eq. (39) in 135, by 16 points on average; in S167's kind of world both lose about 5. Neither passed the protocol, so the default stays.
- **A data-chosen cut with unequal volumes** (S163): a within credibility per cohort had a smaller excess error than one common factor (up to 0.27σ² against 0.82σ² per cohort, normal levels, 4000 cohorts).
- **Slices of a triangle** (Findings 83 to 87). Fit a cover's layers jointly unless the level spread is tiny. `noise: 'auto'` switches to the across-month noise when the residuals' lag-one test exceeds 2; with `shape: 'power'` the error halved on incurred built from claims. Never force either on: where the noise does not persist the error rose several times.
- **Current year, `k` months in** (S140, S141). With `φ̂` from two years of months the conditional predictor lost up to 44 % early in the year; price unearned months at the season mean, or use the `middle` predictor. With an index, condition; with three years only from the fourth month (at `k = 1` it still lost 11 to 14 %).

## Adding something

- **A world**: new arguments of `E.makeWorld` (see its comment), or change the object it returns
  (`world.w`, `world.truth`) in the study. Move it into the engine when a third study needs it.
- **A data set**: the file in `studies/data/` with its source and licence in `#` lines at the top or a
  `README.md`; read it with `L.csv` (its hash then appears in the reference). `L.table` makes `{ X, w }`;
  `L.cas()` reads the Schedule P triangles. A file that may not be redistributed stays out of git.
- **A fit**: a function data → `{ rates }`. In one study: write it there. For several: a named entry in
  `FITS` (`app/engine.js`), `name/1`. A change that alters any number is a **new** name (`corrBS/4`); the
  old entry stays as it is. Add nothing to a page's `MODELS` without the owner.
- **A score**: a function of (prediction, outcome) in `L.LOSS`, or pass your own array of losses, one
  per draw or held-out year, to `L.meanSE`, `L.paired`, `L.relative`.

`L.fit('corrBS')` without a number does not exist: name the version. `E.fitVC` and `E.fitBLUP` called
without options use the default of the day, which has changed twice. With every option written out they are fine:
`E.fitVC(d, { vcW: 'kappa', tau: 'minque', pooled: true })` is `corrBS/3` with one pooled variance. Other fits of the page
(`E.fitVCGP`, `E.fitGroups`, `E.gainPrice`, the `MODELS` entries) also call the default inside: give the one you study a name in
`FITS`, or check on every draw that it equals the named fit it builds on. Some of them need complete histories.

## Running, saving, citing

1. Commit and push the script with its `PROTOCOL` (`CLAUDE.md`, "Truth first") before the first run that
   shows results.
2. `python3 scripts/studies.py save example.js 400` runs the committed script in a clean copy, writes
   `example.out.txt` and its row in `studies/manifest.json`. It never overwrites an output; another
   setting gets `--as other-name`, and flags for the study go after `--`: `save example.js -- 400 --only=a`.
3. The last line of the output is the reference. Cite it like this:
   `S230, seed 2026, engine 968798e` (plus the arguments, if any). `+` after the commit means uncommitted code: not citable.
4. The log entry goes in `studies/LOG.md` (index row and text).

To repeat any study: `python3 scripts/studies.py show S230` prints where it ran,
`python3 scripts/studies.py rerun S230` repeats it there and compares, `--at HEAD` repeats it on today's
engine. The manifest says per output whether its commit is **verified** (rerun, identical), **saved** (by
`save`) or **inferred** (from git history, not confirmed).

## Guard

CI runs `python3 scripts/studies.py ci`: the rows marked `"ci": true` must print their saved numbers on the
current engine. `reference.js` prints every named fit on eight small data sets, to 10 digits (6 where ρ̂ is capped and `K̂` nearly singular), and checks that the page's corrBS and BLUP are the
names `corrBS/3` and `BLUP/3`. If it fails, a name
changed its meaning: undo it, or give the new behaviour a new name. A new name makes the output longer:
save it under a new `--as` name, mark that row `ci` and unmark the old one. Never edit a saved output.
Not guarded: changes that touch none of the eight data sets, worlds' options and fits outside `FITS` (the app's tests cover part of them).

## What must stay separate

Scripts that check another one independently (`article1-sim.js`, `article2-price.py`, `price-formula.js`
and any whose header says it shares no code) do not use this library. Studies from before 2026-12-23 are
converted only when they are reused.
