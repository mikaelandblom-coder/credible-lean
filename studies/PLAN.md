# From theorems to practice: the credibility app

Written 2026-11-13, revised the same day (an interactive app instead of
written simulation studies). Status: steps 1–3 built 2026-11-14 (`app/`,
live at `/app/`). Tick items off as they are done.
The shared study and app engine has its own plan: `studies/PLAN-engine.md` (2026-12-23).
**Priority (owner, 2026-12-23, for the time being):** the simulation package and its guide `ENGINE.md` come before the app page.

**Aim.** Give a practitioner clear examples of what each result buys. One
page, usable on a phone: choose how complex the *world* is, choose how
complex the *fitted model* is, and see what happens when they differ.

## 1. Principles

1. **The fit never sees the truth.** A fitted model gets the data and
   nothing else: every parameter it uses is estimated. In the code the
   fitting functions take only the data table, so this cannot be broken by
   accident.
2. **A theorem is practical only when it ends in a recipe from data.**
   Results that assume known parameters are building blocks, not results
   for the app (section 5).
3. **One world, two models, side by side.** The fitted model is always
   shown against a reference model the user picks.
4. **Short and visual.** No study to read: a few switches, one chart, one
   number.
5. **No tuning.** A fit is determined by its data alone: no hyperparameters
   (owner, 2026-11-14). A choice such as a damping θ must itself be
   estimated from the data, or the model changed so it is not needed.
6. **Every new extension gets a place in the shared frame, not a new card**
   (owner, 2026-11-30). The page is one world at a time, picked at the top
   (Regions, Monthly, Table, Layers, Trend lines), each with the same panels:
   **World** (the truth), **Fit** (options, if any), **Data** (one draw),
   **Accuracy** (many draws: fit, reference, floor), **Decide** (where there
   is a choice) and **How it's computed**. An extension is a switch or fit in
   an existing world, or a new world with these panels. Text on the page is
   one "use it" and one "watch out" line per control; the rest goes behind
   "More" and, in time, into the handbook or paper. Adding one stays a small,
   local change (section 6).

### Study conventions (2026-11-24, after `studies/runs/taper-signal.js`)

**General results first (owner, 2026-11-26).** A result that holds for every world (a theorem, or a
statement with its conditions) is worth far more than a ranking in the worlds a study visits. Simulations
illustrate and build hypotheses; a study's winner is a provisional default, and its next step is the
general statement that explains it (a Lean target, or a Finding when it fails). Report a study's
outcome as a hypothesis with its conditions, never as settled.

The simulation studies (`studies/runs/*.js`, numbered observations S1, S2, … in `LOG.md`, indexed at its top) are cheap
(seconds to minutes) but answer only for the worlds they visit. Each study states its purpose in its
header, since the rules differ (of S1–S48: 43 numerical, 12 exact, 6 hypotheses):
- **Decide** (most of them): which fit or rule the app recommends (S3's θ̂, corrBS, the taper signal).
  Needs realistic regimes and honest error bars: rules 1–3 below. Outcome: a recipe or default, and its
  conditions (the worlds where it loses).
- **Conjecture** (pre-step for Lean): find a statement and try to break it. Extreme and adversarial
  worlds are welcome, regimes are not needed, exact computation beats simulation (rule 4), and a
  counterexample is worth more than an average. Outcome: a candidate theorem or a Finding with its
  counterexample.
- **Illustrate**: the app's pages simulate live, so they need no study script. A script is needed only
  to check that the page's message holds beyond its default world.
Rules (new studies are written with the library `studies/runs/lib.js`; guide, examples and how to cite a run: `studies/ENGINE.md`):
1. **Three regimes** (`lib.regimes`). The app default (volume 500, z ≈ 0.2–0.9); "thesis" (volume 4400,
   z ≈ 0.7–1.0: the credibility level of the thesis simulation, §4 Table 4.1: τ = 0.6, σⱼ²
   lognormal(16, √2), wⱼ ≈ 3·10⁷); and "thesisShape" (the same, plus that table's nearly equal volumes
   and σⱼ² × 1/16–16, which brings the noisiest cohorts back to z ≈ 0.3). Volume alone shrinks the gaps
   between fits about threefold and can flip a ranking (S48). The thesis's σⱼ spread restores them (S51).
2. **Paired standard errors.** Same draws for every fit (common random numbers), and report
   differences as `m ± 2SE` of the paired difference (`lib.paired`), not two means side by side.
   "About even" needs an SE: at 600 draws it is ±1–6 points of the floor.
3. **A factorial design**, not hand-picked cells (`lib.grid`): every combination of the axes, so a
   conclusion is a statement over the grid and its edge is visible. Name the ranges in the output.
4. **Exact where possible.** Oracle MSEs, restricted predictors and floors come from the formulas
   (as `runs/ewma-decay.js` Part A), and simulation only for what depends on fitted parameters.
5. **Say where the ranges come from.** Engine worlds: anchored by the thesis regime above. The
   monthly card world (`app/monthly.js`: γ, s², w0) has no anchor yet; its ratios s²/(wγ) and φ should
   be set from the owner's card data (summary moments only) before its studies are cited as practice.
6. **Keep runs short (2026-11-27, S71: 27 min → 48 s).** Run worlds in parallel on all cores
   (`lib.mapWorlds`, heaviest first; `lib.args` gives `--jobs`), rerun only the fits that changed (`--only=a,b`:
   same seed, so the other rows are unchanged), and profile before a long run (`node --prof`). In the
   engines, factor a matrix once per fit and reuse it, never one solve per column or per cell (n³, not n⁴).
   Write long runs' output to the scratchpad and copy it in when done. Count a paired difference as a
   win or loss only beyond float noise (`lib.sig(d, tol)`): identical fits differ by ~10⁻¹⁶.

## 2. What the user sees

**World** (the truth; a switch or slider per feature):

| Feature | Off | On |
|---|---|---|
| Correlation between cohorts within a year | `ρ = 0` | slider `ρ` |
| Unequal lengths | all cohorts 10 years | some start late |
| Group levels | cohorts unrelated | a shared level within groups, slider `φ` |
| Size | sliders for the number of cohorts and years, and how unequal the volumes are | |

**Fitted model** and **reference model**: the same list of features, each
on or off. Presets for the reference: Bühlmann–Straub (default), and the
thesis model with correlation.

**The mismatch is the point.** For each feature there are four cases:

| | not in the fit | in the fit |
|---|---|---|
| **not in the world** | baseline | cost of estimating something that is not there |
| **in the world** | cost of ignoring it | gain from modelling it |

**Output**, top to bottom:

1. *One draw.* Per cohort: the true level, the cohort's own mean, the rate
   from the fitted model and from the reference. "New draw" button.
2. *Many draws.* Total error (exposure-weighted MSE of the rates) of fit
   and reference over a few thousand draws of the same world, computed
   live, with a third line as the floor: the best possible if the
   parameters were known. The floor is a benchmark, never a fit. The gap
   between fit and floor is the price of estimation.
3. *The fitting steps*, on the current draw: data → cohort means → `σ̂²` →
   correlations → `τ̂²` → damped `K̂` → weights `b` → `z` → rates. Each
   step shows its formula, its numbers and a badge:
   **proved** (link to the handbook result and the Lean theorem) or
   **not proved yet** (a heuristic step; these are the gaps of section 5).
4. *Warnings* when they occur: `τ̂² < 0` (truncated), `z > 1`, negative
   `b`, off-balance.
5. *Recipe* (added 2026-11-19, owner's request), at the bottom: for the fit or the
   reference, every formula and rule in order (truncations, the choice of `θ`, the
   jackknife), the notation it needs and the badges, with "Copy as text", so the model
   can be applied outside the app. Built from `RECIPES` in `engine.js`, which shares the
   formula table `F` with the fits; a test checks that recipe and fit agree step by step
   and that every symbol is defined. A new fit model needs its recipe entry.

## 3. The world's story

Generic and textbook: **motor insurance, claim cost per vehicle-year by
region, regions grouped in countries, 10 years.** (The classical
credibility datasets look like this, e.g. Hachemeister's states by
quarter.)

- A cohort is a region; its volume is vehicle-years; its level `μⱼ` is how
  expensive the region really is relative to the tariff (`μ = 1`).
- Correlation: a hard winter raises claims in all regions that year, most
  within the same country.
- Unequal lengths: regions the company entered recently.
- Groups: regions of one country resemble each other.

Purely simulated, so the truth is known. Skewed distributions, since the
theory is distribution-free.

## 4. Technology

- **One self-contained page** `app/index.html`, no external libraries or
  network requests after loading. Published by the existing CI next to the
  blueprint: `https://mikaelandblom-coder.github.io/credible-lean/app/`.
- **Offline**: a small service worker and manifest, so the page can be
  added to the phone's home screen and opened without a connection.
- **The engine is JavaScript, not Python.** Reason: the app must compute
  on the phone, and Python in a browser means a download of about 10 MB
  and a slow start. The math is small (12 × 12 matrices), so plain
  JavaScript does thousands of draws in a blink. To keep a single source of
  truth, the same engine file `app/engine.js` is run by CI under Node for
  the tests. (Owner: say so if you prefer Python despite this; the
  alternative is Pyodide.) *Decided 2026-11-14: JavaScript; the floor line
  stays.*
- **Tests are the proved identities**, to machine precision: BS at
  `ρ = 0`; balance; `b₁ = z₁/(z₁+z₂)`; the equal-covariance closed form;
  eq. (26) minimises the MSE; `K̂ ≻ 0` after damping; estimators unbiased
  on average. Plus one structural test: no fitting function receives the
  world's parameters.

## 5. What is practical today

Revised with principle 2. A step is in the app as **proved** only if it is
a recipe from data.

| Fit feature | Recipe from data | Proved | Missing |
|---|---|---|---|
| Bühlmann–Straub | yes | `bs_z`, `bs_balance`, `σ̂ⱼ²` (`sigRhoHat_self`), `τ̂²` of eq. (13) (`tauHatBS_unbiased`) | |
| Correlation, full `K̂` | yes: eqs. (37)–(41), damping | `Unequal.KHat_unbiasedMean`, `dampedK_posDef` | choice of the damping `θ` (G2) |
| Correlated BS, credibility-weighted variances (`fitVC`, default reference) | yes: σ̃ⱼ², ρ̂, τ̂² by moment equations, no damping | `K_posDef` (common ρ̂ ∈ [0, 1)), GLS `b`, `z`, `ρ̂` unbiased with true σ (`rhoPooled_unbiased`) | `ρ̂` biased up through σ̃'s level, kept (Finding 48, S81); `Wⱼ` biased low, kept (Finding 47, S80); jackknife MSEP is numerical only |
| Correlation, one common covariance (not recommended, finding S4) | average of the pairwise estimators | closed form for `z` (`bestZ_of_equalCov`), `ĉ` unbiased (`Unequal.commonCovHat_unbiasedMean_of`) | — (`ĉⱼ`, `τ̂²` on `ĉ`: `tauHatCommon_unbiased`) |
| Unequal lengths | yes | `Unequal.KHat_unbiasedMean`, count `nᵢⱼ` | |
| Group levels | `φτ²` from pairs, one GLS pass; groups or none on held-out years (fit "BLUP groups", 2026-11-27) | `phiTauPooled_unbiasedG`, best weights `phiTauPool_blue_optimal`, choice `CrossFit.integral_heldOutScore_sub` | the GLS pass with plug-in `V̂` (λ̂ 20–40% high) |
| `z > 1`, negative `b` | clip (thesis eq. (34)) | diagnosis only; clipping harmless iff true `z ∈ [0, 1]` (`errVar_clipZ_le_iff`) | estimated `ẑ` (G3) |
| Choosing cohorts | groups from known labels only (fit "BLUP groups"); a cut chosen from the data loses to one group (S96) | `merge_iff`, `pool_optimal_contiguous`, `CrossFit.integral_heldOutScore` | — (G5b not built, S96) |

Known-parameter results (optimal `z`, GLS weights, true MSE) appear only as
the floor line and in the tests.

**Gaps: candidate theorems.** Closed gaps are one line each (details in the
commit log, `FINDINGS.md` and the blueprint); open ones carry the plan to
close them (agreed with the owner 2026-11-28), in the order of work below.

*Closed:*
- **G0. Classical BS `τ̂²`** (eq. 13) unbiased when `ρ = 0`: `Model.tauHatBS_unbiased` (2026-11-15).
- **G4. Pooled pair estimator of `φτ²`**: unbiased for any weights (`Model.phiTauPooled_unbiasedG`),
  best weights by Gauss–Markov (`Model.phiTauPool_blue_optimal`, `GroupPoolWeights.lean`); plug-in GLS
  pass in the app's step 4 (S69).
- **G6. Forecasting**: same `z`, MSE + next year's noise (`Core.Estimates.mse_forecast`,
  `bestZ_forecast_optimal`); the app's premium step.
- **G7. Balance under correlation**: best balanced blend and best correction (`Core.bestBalanced_optimal`,
  `bestCorrection_optimal`, `commonShift_optimal`; Findings 15–16); the app keeps the common shift
  (`balance: 'auto'`, `BalanceCost.lean`, Finding 46).

*Partly closed* (what is proved):
- **G1.** `ĉ`, `ĉⱼ`, `τ̂²` on the common `ĉ`, and `ρ̂` with the **true** `σⱼ` are unbiased
  (`Unequal.qHat_unbiasedMean`, `commonCovHat_unbiasedMean_of`, `rhoPooled_unbiasedMean`, `cHatCommon_unbiasedMean`,
  `tauHatCommon_unbiasedMean`). `E Wⱼ` exactly and `β̂²` unbiased given the corrected `W̃` (`VcW.lean`, Finding 47; it worsens the rates against the raw `Wⱼ`, S80, S227; the default since S92 is the volume-based `Wⱼ`). `ρ̂` with `σ̃ⱼ` plugged in: biased up through σ̃'s level (Finding 48). Open, low value: `σ̃ⱼ²` as `bestZ`, `τ̂²` on the common-ρ `Σ̂`.
- **G2.** `θ* = Σs²/(Σs² + ΣV)` optimal for the table loss, safe range `safe_iff` (`Damping.lean`);
  exact `V` and κ̂₄ tried and closed (S38–S42: S3 stays); `K̂ ≻ 0` by theorem in every draw (step 1, done).
  Open: the rates' MSE.
- **G3.** For a fixed `z`, clipping is harmless iff `z* ∈ [0, 1]` (`BlendMoments.errVar_clipZ_le_iff`,
  Finding 36); the same for a held-out `ẑ` (`integral_sq_blend_clip_le_iff`); `z*` is unknown, so the app keeps `ẑ` (S83).
- **G5.** The math of the choice is in place: `Merging.merge_iff`, intervals are optimal
  (`KMeansBridge.lean`: `pool_optimal_contiguous`, `group_optimal_contiguous`, Finding 41), held-out scoring
  (`CrossFit.integral_heldOutScore(_sub)`, winner's curse `integral_min_score_le`), never merge by the
  observed gap (`PreTestNormal`, Finding 43). Study done (S96: a data-chosen cut loses); the app step is not built.

*Plan, in order of work* (each step about one chat; env = cloud environment):

1. **G2a. `K̂ ≻ 0` always by theorem.** *Done 2026-11-28 (S78):* the corr fits build `K̂` on `Σ̂⁺`, the
   nearest PSD table (`Engine.projectPSD`, `ConeProjection.existsUnique_proj_posSemidef`); the damped `K̂` is
   "proved" in every draw, the tapered one when `τ̂² > 0`. The error moves ≤ 0.5 points. `Σ̂` fails to be PSD
   only with volumes of different shapes and short histories (`T = 3`, `J > T`: every draw); with one shape
   (`wᵢₜ = aᵢgₜ`, all of the app's worlds) it is PSD by construction, a candidate lemma (S78). Not done: one
   common covariance (`corrC`, not recommended) keeps the numerical check.
2. **G1a. `E Wⱼ` exactly** — *Done 2026-11-28* (`VcW.lean`, Finding 47, S80): low by a relative O(1/T);
   the unbiased `W̃` (`opts.corrW`) worsens the rates, so the app kept the raw `Wⱼ` (until S92: volume-based).
3. **G1b. `β²` and `σ̃ⱼ²`** — *`β²` done 2026-11-28* (`VcW.integral_betaHat`, `integral_betaHat_equal`):
   unbiased with the corrected `W̃` for uncorrelated regions; with `ρ ≠ 0` it needs cross terms `Ŵᵢⱼ`
   (logged in Finding 47, not chased: S80 says unbiased inputs do not help the rates). `σ̃ⱼ²` as `bestZ` stays
   open but is low value for the same reason.
4. **G1c. `ρ̂` with `σ̃ⱼ` plugged in** — *Done 2026-11-28* (`VcW.sum_shrink_le_iff`, `rhoPooled_ge_levelMatched`, Finding 48,
   S81): `ρ̂` is biased up (+0.06 to +0.13) through σ̃'s low level, which is exact and pointwise; neither `ρ̂` from
   the own σ̂ⱼ nor a rescaled σ̃ helps the rates, so no app change. `τ̂²` on the common-ρ `Σ̂` not pursued (same reason).
5. **G3b. Clipping an estimated `ẑ`** — *Done 2026-11-28* (`ClipHeldOut.lean`, S83): a held-out `ẑ` can be clipped
   safely iff `z* ∈ [0, 1]` (`integral_sq_blend_clip_le_iff`), but `z*` is unknown and a true `z* > 1` makes clipping
   costly (+30% in Finding 36's two-cohort example); in sample clipping can hurt slightly even with `z* ∈ [0, 1]` (S83; older variance step, not seen with today's).
   The app keeps `ẑ` and warns; a held-out "clip or keep" choice changes nothing (S95).
6. **G2b. Damping for the rates' MSE** (*exploration*; study first). S12: the rates want less damping
   than S3. Does any first-order `θ*` for the rates' loss beat S3 by more than 2 points? If not, park
   it with that result.
7. **G5a. Study: cross-fitted cut against one group** — *Done 2026-11-30 (S96):* no. Cuts chosen on held-out years
   lose to one group in every world without strong structure (+10 to +64%); comparing two whole procedures
   (one group against a cut re-chosen in each fold) halves the loss (+3 to +20%) and wins only with two
   clusters ≥ 3τ apart (up to −12%).
8. **G5b. App step "group the cohorts"** — not built (S96). Groups come from known labels (the "BLUP groups" fit).

Not planned: the jackknife MSEP of corrBS stays numerical (labelled so in the app).
After each step: update its gap above, the app badge (`gap:` in `engine.js`) and the documents as in
`CLAUDE.md` ("When you close a `sorry` or log a finding").

The app itself decides the priority: a gap that makes no visible
difference on the screen is dropped.

## 6. Built for expansion

A feature is one entry in a list in `engine.js`:

- its name and controls;
- its recipe (`RECIPES`: formulas from `F`, rules, badges);
- how it changes the world (generator);
- how it changes the fit (which estimation steps it adds);
- per step: formula, handbook result, Lean theorem, proved or not.

The page is drawn from that list. So a new extension (serial correlation,
trends, crossed levels) means: prove it, add one entry, add its test.
`CLAUDE.md` asks the question for every new result, as it does for the
handbook.

## 7. Order of work

One chat per step; none needs Lean except step 5.

- [x] 1. `engine.js`: world generator, BS fit, floor; identity tests under
  Node in CI (`app/engine.test.js`, run by the `docs` job).
- [x] 2. `app/index.html`: world and fit switches, the one-draw chart, the
  many-draws bars. Published on the site. First usable version. Notes:
  references are "own mean" (z = 1) and "one tariff" (z = 0) until step 3
  adds a second real fit; correlation is one common `ρ` for now (the
  country structure comes with group levels); the fitting-steps panel data
  is already in `fitBS(...).steps`, the panel itself is step 3. Not yet
  tested from the Node side: damping (`K̂ ≻ 0`), which arrives with `K̂`.
- [x] 3. Correlation fit (full `K̂` damped, and common covariance), the
  fitting-steps panel with badges, warnings. Notes: `fitCorr` in
  `engine.js`; reference preset is now the correlation fit. Damping: `θ =
  0.95`, lowered in steps until `K̂ ≻ 0` (badge "proved" only when `Σ̂ ⪰ 0`,
  by `posDef_shrinkOffDiag`; otherwise a numerical check, G2). The common
  variant takes `ĉ` = mean of the pairwise `σ²ᵢⱼρᵢⱼ^`, uses it in `ĉⱼ` and
  `τ̂²` too (G1), and the closed form `zⱼ = τ̂²/(τ̂² + v̂ⱼ − θĉ)`. Seen on
  screen: with unequal volumes and `ρ > 0` the common variant gives `z > 1`
  in most draws (true covariances shrink with volume, so `ĉ` exceeds the
  large regions' `vⱼ`), and an error many times the floor: a common
  *correlation* may be the better one-parameter model (candidate for G1).
  The full fit is not balanced (off-balance warning above 1%); at `θ = 0` it
  is BS with one `σ̂ⱼ²` per region (tested). A seed field (default 12345)
  fixes the one draw and the many draws. A Node test checks that every step
  marked proved names a declaration in `progress.py --proved`.
- [x] 3b. No-tuning fit and its error (2026-11-15; `studies/LOG.md`, findings
  S15–S26). `fitVC` in `engine.js`: correlated BS with credibility-weighted variances
  (`runs/variance-credibility.js`, mode `cred`), every parameter by a moment equation, no `θ`;
  the default reference. The common-covariance fit stays in the list, marked not recommended
  (finding S4). `jackknifeMSEP` (`runs/msep.js`) gives each region a "typical error" of the `vc`
  rate, shown in the one-draw chart and table as an average-case error, not an interval
  (finding S26). Tests: `K̂ ≻ 0` on every draw; equal to BS when `ρ̂ = 0` and `β² = 0`;
  identical to the study scripts; jackknife MSEP within 25% of the actual MSE on average in
  one fixed-seed world (ratio 1.00).
  World switch "spread of noise across regions" (`noiseSpread`, 2026-11-15): σⱼ = σ·4^(s((j mod 4)/3 − ½)),
  s = 1 is the ×0.5–2 spread world of `runs/variance-credibility.js` and `runs/msep.js` (σⱼ column in the
  one-draw table). Checked in the app's own world (gamma noise, 1000 draws, % of floor): at ρ = 0.6
  BS / corrBS / corr = 151 / 113 / 118 (J=8 T=10), 167 / 135 / 144 (T=5), 183 / 114 / 118 (J=20);
  jackknife predicted/actual 0.81, 0.89, 0.86 (finding S19: 0.85–0.90). At ρ = 0 and T = 5 the three
  tie (≈150). Tests: σⱼ and true `K` equal the studies'; draws have Var σⱼ²/w and corr ρ; corrBS
  beats BS and corr, and the jackknife ratio is in (0.75, 0.95), in one fixed-seed spread world.
  Expected flags (2026-11-15, `studies/runs/vc-balance.js`, findings S27–S29): the floor (true K) has
  negative b and is off exposure balance too; forcing balance costs up to about 40% more error, so no
  balance switch (the floor's costs are exact: `studies/runs/exact-balance.js`, pinned by a test).
  corrBS returns `notes` (shown as ℹ, not ⚠) for negative b, z > 1 and off-balance
  when ρ̂ > 0 (off-balance also when β² > 0); `simulate` reports their share as `expected`. Tests:
  the floor's b < 0, z < 1 and balance in bⱼ/(1 − zⱼ); notes ↔ expected flags; balancing costs > 5%.
- [x] 3c. Findings 17–20 in the app (2026-11-17). Cohort "Is correlation worth modelling?":
  from the draw, `δ̂₋`, `δ̂₊` (eigenvalues of corrBS's noise correlation, one `ρ̂`) and the
  bound `(a + A)²/(4aA)` for ignoring it and for each model's `θ` (BS 0, corr `θ̂`, corrBS and
  BLUP 1; `Engine.correlationIndicator`, `dampedBound`); in the world, exact MSE of the BLUP,
  the best blend (+ price of the blend, Finding 18) and BS with true variances (+ price of
  ignoring, Finding 19), per region in a table (`Engine.worldPrice`). New fit "BLUP": the
  plug-in BLUP on corrBS's `K̂` (`fitBLUP`); a second floor, the BLUP with true `K`, in the
  Many draws table. `z < 0` is a warning with the Finding 17 text; the draw table shows the
  own-data weight `cⱼ`. Tests: BLUP optimality and Pythagoras, diagonal case, two-cohort
  equality, the Finding 18–19 example pinned (2.8/3.1/0.1%, 14.3/9.2/0.4%), equal-correlation
  `δ±` and closed form, bound never violated in 40 app worlds (also damped), floor BLUP
  matches its exact MSE. **Seen (2000 draws, typical error in % of the blend floor; BS /
  corrBS / BLUP / BLUP floor):** `ρ = 0`: 104 / 105 / 105 / 100; `ρ = 0.3`: 108 / 104 / 103 / 99;
  `ρ = 0.6`: 115 / 103 / 98 / 93; with noise spread 121 / 105 / 102 / 94; `T = 5`:
  119 / 106 / 102 / 93; `J = 20`: 119 / 103 / 91 / 87; `J = 4`: 110 / 104 / 101 / 97. So the
  plug-in BLUP survives estimation on corrBS's few-parameter `K̂` and beats the blend
  under correlation, often below the blend's own floor; it costs nothing at `ρ = 0`.
  Owner: make BLUP the default reference? (Not done: the blend is the thesis's object.)
  *Pair-specific correlation (2026-11-17, `runs/blup-pairs.js`, S30–S32 in `LOG.md`):* with
  countries or heterogeneous loadings (corrBS's one-ρ̂ `K̂` misspecified) the BLUP on it is never
  more than 1 point worse than corrBS and up to 23 better; the blend form costs 22–73% over the
  BLUP with true parameters in country worlds; the BLUP on the full damped `K̂` wins only with
  J = 20 and strong structure, and is worst at T = 5 (rerun 2026-12-23, today's defaults: never worse, up to 20 better; at T = 5 still behind the one-ρ̂ BLUP). For step 4: a group-structured `K̂` (ρ within
  and between) with a BLUP on it, and a world switch for countries.
- [ ] 4. Unequal lengths and group levels (world and fit). Offline support. *(Engine done; page switches and offline open.)*
  *Group levels done 2026-11-27:* world switch (G groups, region j in group j mod G, slider `φ`), group-aware
  floors (`bestBlendWeightsL`, BLUP with `L`), fit "BLUP groups" (`fitGroupLevels`: pairs with the eq. (39)
  noise estimates, volume-weighted first pass, one GLS pass, BLUP with `L̂`; `fitGroups`: groups or none by
  leave-one-year-out score), tests.
  *Unequal lengths and group sizes done 2026-12-03 (engine; page switches and offline support added the same day):* world params `minT` (histories
  from `minT` ≥ 3 to `T` years, the earliest years missing: `w = 0`, lags cycling over 4 regions so length is not tied to
  volume) and `groupSizes` (blocks like `[5, 2, 1]`). Fits read "observed" as `w > 0`: BS pools `σ̂²` by `Tⱼ − 1`;
  `sigmaHat`, corrBS (`vcEstimate`), `ρ̂` use the per-pair count `nᵢⱼ` of `Unequal.count` instead of `T − 2` (`pairCounts`);
  corr, taper and groups use the average history in their `(T − 1)` variance rules (approximate). Next year's volume is
  `wⱼ*/Tⱼ`. Supported: bs, vc, blup, blupPool, corr, corrC, taper, grp, own, pool, jackknife MSEP, floors (exact, with
  groups too). Refused with an error (full table needed): skew bias, corrBS g/p (cross-fitting and balance since the same day, see below).
  Tests: `engine-ragged.test.js` (fit equals BS at `ρ̂ = 0`, `β² = 0`; `σ̂ᵢⱼρᵢⱼ^` unbiased; true-`K` floor exact by simulation).
  Page: switches "Unequal histories" (shortest history `minT`) and, with groups, "Unequal group sizes" (blocks falling like
  1/g, `groupSizesFor`); the corrBS g/p fit leaves the menu, and the
  gain-against-price panel says "not defined yet" (three means, total and spread work since 2026-12-04); the fit panel notes the average history in the θ/taper
  rules. Offline: `app/sw.js` (network first, cache fallback; the shell precached), copied by CI. Tests: `page.test.js`.
  Balance and the cross-fitted level work on ragged data (2026-12-03): year s's weights `c̄⁽ˢ⁾` go to the regions observed
  that year, renormalised (unrenormalised, the `X = 0` cells pulled the level 13% of the tariff low; test in `engine-ragged.test.js`).
  Noise diagnostics work on ragged data (2026-12-04): `noiseShape` (via `noiseCumulants`, per region) and `noiseDiagnostics`
  sum over each region's `Tⱼ` observed cells (`M` is `Tⱼ × Tⱼ`, trace `Tⱼ − 1`, so the same moment identities hold with
  `T → Tⱼ`); `σ̂ⱼ²`, `κ̂₃ⱼ`, `σ̂⁴ⱼ`, `κ̂₄ⱼ` unbiased by simulation (4000 draws, histories 3–8, ρ = 0.5, gamma shape 2; test in
  `engine-ragged.test.js`). Third moments need `Tⱼ ≥ 3`, fourth `Tⱼ ≥ 4`: at `Tⱼ = 3` the σ⁴/κ₄ system is singular for
  equal volumes (three residuals summing to 0 have `Σr⁴ = (Σr²)²/2`), near-singular otherwise, so those regions are left
  out of γ̂N (also for equal histories with `T = 3`, where `noiseShape` now returns null). Cross-fitted power over the
  regions with ≥ 2 observed years in each half. The page's noise panel is on for ragged data.
  `crossSkew`, `crossThird`, `levelThird` and so `skewBias` use the years all regions of a term were observed (`thirdCoef`;
  a triple with no common year: K̂ = NaN, replaced by γ̂σ̂σ̂σ̂); K̂ unbiased by simulation, the predicted bias tracks the
  simulated one as for equal histories (`engine-ragged.test.js`).
  `blupThreeMeans` and `totalNoise` work on ragged data (2026-12-04): K̂'s `Sᵢⱼ` already counts only the years both regions
  were observed, so `totalNoise` is exact on K̂ (mean K̂ total noise within 10% of the simulated variance of Σⱼ wⱼ*(μ̂ⱼ − μⱼ),
  ratio < 1 + ρ̂(n_eff − 1) strictly); the three means are the stable-share approximation (`drift > 0`, `ragged`; exact when
  all regions share one observed window), 5% of the exact BLUP's simulated MSE (`engine-ragged.test.js`). The page panels
  now show for ragged draws.
  Open: `gainPrice`, `covTheta`, `corrTheta` (`requireFull`).
- [ ] 5. Prove the gaps the app shows to matter (Lean chats); badges turn
  to "proved".
- [ ] 6. Link the app from the README and handbook; screenshots of a few
  telling settings as the handbook's worked examples.
  - [x] README: linked as a preview (2026-11-16, v2.0.0).
  - [ ] Handbook link and screenshots.

## Pending
(Results or findings that may need a switch, step or message in the app.)
Finished items are in `studies/PLAN-done.md`.

- [ ] (2026-12-24, Finding 181; package) A switch that adds one constant to all rates so that the total is own experience's. No default changed. **decided 2026-12-24, by Claude; the owner left the choice to Claude**: build it only as an opt-in switch, off by default, and only if S236 does not count against it; compare the default's own handling of a common shock (a shift) first.
- [ ] (2026-12-24, Finding 179; package) The report line of Finding 173 for the `k` actually fitted (`notes/gain_chosen.py`). Silent below about 1000 cohorts, so of use only for large portfolios. **decided 2026-12-24, by Claude; the owner left the choice to Claude**: build it as an opt-in report line in the package (not the app page) that also says when it is silent and why.
- [ ] (2026-12-24, Finding 173; package) A report line "gain the data show at this `k`" (`notes/gain_shown.py`), with its two conditions. Nothing built; the owner decides.
- [ ] (2026-12-25, Findings 170, 186, S234; package, **the owner decides**) Should the default get the budget (all adjustments times `min(1, √(B/G))`)? *For:* `corrBS/3` has no guarantee for any claims law (proved); with the budget its mean error is at most four times own experience's (proved, if the noise estimates are not too low on average); the case that breaks it, one small cohort that truly differs from many large ones that agree, is one an actuary would be blamed for (6.7 against 1.9 times own experience's error); cost at most 1.3 points in 48 ordinary worlds (S234). *Against:* no difference was seen in ordinary portfolios, so few users gain; the guarantee is a weak cap and for the total, not for a cohort; the budget needs right noise estimates, not tested with wrong ones; a new default gets a new name and every study of the default would need a rerun; no real data show the case. *My view:* offer it as an option first, with a line in the report when it binds.
- [ ] (2026-12-24, Findings 170, 171; package) Two limits with a guarantee for any fit: a budget for the total, two standard errors per cohort. Trial: protocol S234 (`studies/runs/budget-guard.js`, run 2026-12-24: the budget passed (at most +1.3 points in ordinary worlds), the limit per cohort is dropped). No default changed.
- [ ] (2026-12-24, Finding 167; literature, *Default*) Read Kneip (1994) and Yilmaz & Heckel (2022) in full, then update N46, N48 in `studies/novelty.md`.
- [ ] (2026-12-24, Finding 144; package) The plug-in errors (`levelMSE`, `premium` without a jackknife, group effects, balance readout) add no price of fitting (`ENGINE.md`, "Every stated error, and how often the price is in it"). Whether to extend the jackknife to them is open; new numbers need a new name.
- [ ] (2026-12-23, Finding 150; package) Shrinkage of `Wⱼ`. Decided 2026-12-24 (the owner left it to Claude, with "be very careful"): **the default stays `corrBS/3`, described as chosen by simulation, not proved best.** It lost to the own-data `Wⱼ` in 8 of 8 worlds with variances up to 256 apart (S229) and won in 12 of 12 claim worlds (S92). A change needs both: a general reason (how far the variances must differ before shrinking hurts, in quantities the data show), then a study with its protocol committed first, on worlds not used in S92 or S229 and on real portfolios, with the largest regret as well as the mean. If neither rule wins, keep the default and print a warning when the fitted spread is large. *2026-12-24, night:* the general reason is Finding 155 (bound the pull, not the weight); the protocol is committed (S231, `studies/runs/pull-cap.js`, opt-in `opts.pull`), run 2026-12-24 (the owner left it to Claude): mixed (37 better, 11 worse of 56, up to +21 points with equal variances and short histories), so the default stays by the protocol's rule. The border (Finding 163, 2026-12-24): none in the noise variances alone; an unbiased one under normal noise, too noisy for one small portfolio. S232 (`studies/runs/one-weight.js`, run 2026-12-24; one fitted weight for the portfolio, opt-in `opts.oneWeight`): passes its three criteria (better than the default in 21 of 40 fresh worlds, worse in 4, at most +3.2 points), but gains little (mean −1.6 points) and where the variances differ most stays far behind the cap and the own-data weight. **The default stays.** A change still needs fresh worlds and held-out real portfolios; whether a gain this small is worth that test is the owner's call.
- [x] (2026-12-24, Findings 157, 162; package) The portfolio safety factor `(1 − N̂/S)⁺` as a fit: **dropped** (owner agreed 2026-12-24 with Claude's recommendation). One common factor cannot use the volumes, so it is no rival to `corrBS/3`, and the proved amount (16 cohorts' noise at five years) says little for the portfolio sizes in use. No fit, no study; it stays as a formula for whoever wants a ceiling.
- [x] (2026-12-24, Finding 164; package) The larger of MINQUE's and Fay–Herriot's `τ̂²` as a protected fit: **dropped** by protocol S233 (`studies/runs/spread-guard.js`, run 2026-12-24). Criterion (i) met (up to +6.6 ± 1.0 points against the default in ordinary worlds, all three over the limit of 5 having `τ` = 0 and volume spread 2); criterion (ii) not met (better in all 8 far-out worlds with spread 2, but there it is the Fay–Herriot fit). No fit added, no default changed.
- [ ] (2026-12-24, Finding 165; package) Report the safe stated portfolio error for a fit with the Fay–Herriot `τ̂²`? Only for normal-like noise; with few degrees of freedom in `σ̂²` use the version of Finding 172 (about 20 refits); noisy, can be negative for one portfolio; new number, new name.
- [ ] (2026-12-24, Findings 164, 165; literature, *Default*) Read Shinozaki & Chang (1993, 1996), then update N43, N44 in `studies/novelty.md`.
- [ ] (2026-12-24, Finding 160; literature, *Default*) Read Ohlsson (2008) and Taylor (2015), then update N39 in `studies/novelty.md`. Until then Finding 160 is a short step, not called new.
- [ ] (2026-12-23, Finding 146; package) Trend or other column: report `γ̂² − 2 Var γ̂`, an unbiased estimate of its worth, instead of a test at two standard errors. *2026-12-24:* rule written in `ENGINE.md`; no fit in the package tests a column, so nothing reports it yet.
- [ ] (2026-12-23, Finding 143) Bühlmann–Straub with the year-centred `σ̂²` (`YearShift.contrastVar_eq_centred`; prototype in `notes/year_effect_immune.js`) as a fit in the engine: run it on S144's crop data, and show a year effect in the app as the case where plain BS gives up and the one-`ρ̂` fit breaks down.
- [ ] (2026-12-23, Finding 141; handbook `res:shareLost`, `res:rangeK`, paper §5 "What a wrong `k` costs") Beside the fitted `k`: a range for it (leave one cohort out, or bootstrap) and what the ends of the range would cost, as a share of the gain over the average and over own experience: `(1 − ẑ/z)²`, `(1 − (1 − ẑ)/(1 − z))²`.

## Parked
(Threads set aside by the owner or until the app has what they need; not counted as Pending. Return to one
by moving it back above as `- [ ]`.)
- *Parked (2026-12-23, Lean work, not app work; S214; H1 and H2 proved 2026-12-23).* **Tariff and credibility fitted on the same data.** *Proved:* H1 (Finding 138, `Fitting/TariffTau2.lean`): exact bias of Bühlmann–Straub's `τ̂²` on the residuals for any design and volumes, sign (needs a base level in the tariff; counterexample without), leverage correction unbiased. H2 (Finding 139, `Core/TariffLoop.lean`): at fixed `κ` the fixed points are the GLM in the weights `w(1 − z)`, and exactly the maximizers of a negative binomial likelihood with shape `κ`; at most one; existence iff-condition.
  *Left, in this order:*
  - **Convergence at fixed `κ`: done** (Finding 160, `Core/TariffLoopConverges.lean`): any tariff, `1 ≤ p < 2`, whenever a fixed point exists; uniqueness for crossed tariffs too.
  - **H3, `p ≠ 1`: done** (Finding 151, `Core/TariffLoopPower.lean`): the loop underprices every class of a one-way tariff for `p > 1`; a refit without offset in the weights `w(1 − z)` balances. One-way tariffs have exactly one fixed point for `1 ≤ p < 2` (`Core/TariffLoopUnique.lean`). Crossed tariffs: Finding 160. *Refactoring, open:* `TariffLoop.loopFixed_unique` (139) is now the case `p = 1`, one row per entity, of `loopFixedPow_unique`; derive it or drop it.
  - **`κ` re-estimated in each round** (what is published): degenerate solutions of the 2008 loop (S214). No approach yet; a counterexample with one dominant entity comes first.
  - **Log-link ratios in H1:** they divide by the random fitted level (S214: 5–30 % second-order error with 2–5 per cell). Open whether a useful bound exists.
  App: nothing fits a tariff today; if it ever does, use the leverage-corrected `τ̂²` and, for claim counts, the negative binomial fit instead of the loop.
- *Parked (2026-12-23, app catch-up; Finding 132, study).* Choosing the damping `θ` by leaving out one period, for the app's *blend*: S208 used the BLUP form and `notes/worth-damped-table.md` shows it unbiased there only, so the default stays `dampRule` until a study of the blend says otherwise. The app now warns when the correlations cancel in sign. Who uses it: a portfolio with correlations of both signs (not the common case). Sonnet, *Default*.
- *Parked (2026-12-22, owner, exploration).* The card-feature thread (S197 → S199, proposal sec. "Combining extensions"): one common inflation trend for the card total, a layer's own trend for the bottom and middle layers. Not done: better shrinkage of the layer slopes (S199 shrinks with one between-layer variance; *unverified idea*: the noisy top layer drives it to 0, try a weighted moment estimator, literature §10cm first). Sonnet, *Default*; simulated worlds only. Also open: worlds with a policy limit, common shocks, or delays that depend on claim size.
- (2026-12-21, S198; parked by the owner; exploration.) The rolling-origin choice misses a recent break and lets old origins outvote an older one. To try: a choice on recent origins only, and an average of the chosen and the full fit, in S198's eight worlds, no hand-set tuning; search the literature on estimation windows under breaks first.
- *Parked (2026-12-21, owner).* The shared-term price thread (S195 → S196, Finding 124): the price is refitted on CAS paid and the remedy (a mean per accident year) costed. Not done: next year's level under an autocorrelated effect (the target loads its next value), size-dependent noise `ν/w^κ` with the common effect, another line.
- *Parked (2026-12-21, owner).* The year-effect price thread (S191 → S192, Finding 123): S192 gave the descriptive prices by size tercile and articles 3 and 8 are updated. Not done: company-bootstrap intervals for the S192 prices (refit M2, M3, M6 per resample), other lines and cutoffs, a year effect in the *fitted* model (correlated-row `K` with the year deviation as a random effect), a calendar-year (diagonal) reading. Least robust number: the five-year drop price (65–92 % against 51 %), which depends on the assumed law for `A`.
- *Parked (2026-12-19, exploration; from the literature check in `studies/literature.md` §10cc).* **Choosing cohorts from data by data thinning** (Neufeld et al. 2024 JMLR; Dharamshi et al. 2025 JASA). Goal: pick groups of cohorts on one fold of each cell `X_jt`, estimate the blend on an independent fold, so the grouping cut (S61, S96, S163, Findings 60, 65, 99–101) has no selection bias and does not need a held-out year. **Needs a noise family (Poisson, or normal/gamma/NB with known dispersion), so it belongs in the distribution layer: its own file and docstring ("under Poisson noise"), nothing in the core depends on it.** Plan: (1) *Question, Opus, lean:* is the thinned fold 2 independent of a cut made on fold 1 when cells share a calendar-year shock (a mixed-Poisson cell is independent only given the shock), and what does the held-out score then say; the general target is a one-line conditional-independence statement for any selection rule on fold 1, not a Poisson-only result. (2) *Study, Sonnet, Default:* rerun S96's 72 worlds with Poisson-thinned folds against the held-out-year choice and one group; sweep the split `ε`; add a world with a common shock (Finding 65). Decision rule: continue only if thinning beats one group in clearly more worlds than the 16 of 72 of S96. (3) Only then a Finding and, if the app gets a grouping card, the thinning rule; no such card exists (see Findings 99–101 above). Who uses it: a pricing actuary with count data and a handful of years who wants cohort groups; fixed-dispersion Poisson counts are common, overdispersed claims are not covered. *Verdict (2026-12-20, S178; stopped).* Step (2) done: Poisson-thinned folds (ε = 0.3 / 0.5 / 0.7) on S96's 72 worlds plus two common-shock worlds. Thinning beats one group in 0 of 72 worlds when the blend is fitted on fold 2, and in 5 / 5 / 7 when the chosen groups are refitted on all counts (S96: 16 = 7 + 9; none under no structure or a trend), so it does not clearly beat 16 of 72; the cut of noisy means, not its selection bias, is what costs. Step (3) not done; step (1) (the conditional-independence statement under a shared shock) is no longer needed for this use and stays a side question. Untried: a penalised or tested cut on fold 1, overdispersed counts.
- *Parked (2026-12-19, exploration).* Finding 117's first-order size `E μ̂ − μ ≈ −p ζ E[Σⱼ aⱼ(1 − zⱼ)] Cov(ln μ, μ)` (`ζ` = credibility of the per-cohort variances): argued, not proved; S176 shows it right at p = 0.5 and 40–80 % too large at p ≥ 1.5 (saturation). A Lean version needs a remainder bound for `ln g` in `ln σ²` (a Taylor step, distribution layer), and the estimated-variance arm through the exact tilt formula is not simulated. Return only if the app needs a correction factor rather than the pooled variance.
- *Parked (triage 2026-12-13: no LINEX card is planned).* Finding 107 (2026-12-12, S161): a LINEX/safety-loading card, if built, needs a warning when the fitted levels look heavy-tailed (lognormal-like loss ratios: the expected exponential loss of any shrunk premium is infinite) and, for count data with gamma-like levels, the multiplicative loading `g(a zD/μ̂)`.
- *Parked (triage 2026-12-13: no safety-loading card is planned).* Finding 106 (2026-12-12, S160): if the app shows a safety loading, use `(a/2)·`average MSE (or the `Φ⁻¹(α)√MSE` quantile loading) and say the underpricing rate of an outlying cohort is far above `1 − α` (86% at `ξ = 2.5`, `z = 0.385`, `α = 0.9`); a loading that grows with `|x̄ⱼ − μ̂|` only when the fitted levels look skewed (S160: with normal levels it loses everywhere, with lognormal levels it wins by far). Amends Finding 105's "likely underpriced" flag: flag, but do not reload. Sonnet, `app/`.
- *Parked (triage 2026-12-13: no per-cohort interval card is planned).* Finding 105 (2026-12-12, S159, review lead L4): a per-cohort interval card must say it is an average over cohorts, or show the conditional width `√(z²D + (1 − z)²(x̄ⱼ − μ̂)² − …)` (SURE bias, noisy: at `J = 30` it fixes the extreme cohorts and breaks the rest); show instead the blend's distance from the collective in level-sd (`ξ̂`) and flag cohorts beyond 1.5 as "likely underpriced". Sonnet, `app/`.
- *Parked (triage 2026-12-13: no card needs the Kalman form).* Finding 103 (2026-12-12, `Credibility/Models/Kalman.lean`): the app can compute a one-series AR(1)/random-walk predictor by the Kalman recursion (no `K` inverse), and show the per-year weights `k_sΦ(s,T)Π(1 − k_u)`; a "weights by year" card would show they stay `≥ 0` for `φ ≥ 0`. Not started; no card needs it yet.
- *Parked (triage 2026-12-13: log only, not chased).* Review lead L3, next steps after Finding 103 (2026-12-12; log only, not chased): (a) unknown mean, BLUP with `X = 1` (augmented/diffuse filter) — Lean, Opus; (b) vector state: several cohorts or level + AR(1) per series (`Factor`'s `τ²` + `Γ`); conjecture from 20 000 random worlds: level + AR(1), `φ ≥ 0`, one series keeps weights `≥ 0`; (c) Riegel (2026) external prior on a calendar-year effect as a prior on `θ₀` (`p₀`); (d) estimating `φ̂`, `q̂` with guarantees (paper ~l. 3815: the quasi-ML profile is only consistent); (e) a reserving study with calendar-year AR(1) (reviewer: separate paper).
- *Parked (triage 2026-12-13: no card needs the unknown-mean Kalman form).* Finding 104 (2026-12-12, `Credibility/Models/KalmanMean.lean`): step (a) above done: unknown mean by the known-mean filter run on the data and on the constant 1, `d*ᵀx = g_Nᵀx + (1 − Σg_N)μ̂`, `μ̂` the regression of innovations. The app's Kalman card (if built) can price with an unknown mean in one pass. Not started.
- *Parked (triage 2026-12-13: no card shows a total, not needed for rates).* S158 (2026-12-10, review lead L2): a "risk of the total" card should state the total's noise variance under the fitted distance `K̂`, not under diagonal BS (which is 3–7 times too low in same-sign-shock worlds); no card shows a total today. Not needed for rates.
- *Parked (triage 2026-12-13: no grouping card exists).* Finding 101 (2026-12-09, S157): if a cohort-grouping card is built (Finding 100's item), its fitted rule is the held-out-year choice or the selection-adjusted blend `Ẑ_G = 1 − σ²(df − 1)/B*`; the bootstrap df costs ~40 refits. No current card needs it. Use the truncated `max(0, Ẑ_G)`: under normal noise the untruncated ratio has no mean (2026-12-10, `CutCurseNormal`).
- *Parked (triage 2026-12-13: no grouping card exists).* Finding 100 (2026-12-09, S156): a cohort-grouping card would show BS against the cut on a continuous spread and on two clusters (the cut wins only on the second). No current card needs it.
- *Parked (triage 2026-12-13: no data-chosen groups in the app).* Finding 99 (2026-12-09, S155): if the app ever offers data-chosen groups, show next to the cut its null floor `(2/π)(n − 1)` noise units (or the held-out comparison) and a warning that the fitted group credibility is near 1 even without groups. No current card needs it.
- *Parked (triage 2026-12-13: C1, C3 done; the rest is low priority, log only).* Review leads (2026-12-07, `paper/reviews/2026-12-07-deep-review.md` part C): C1 and C3 are done (S144; S145, Finding 93: `b ≥ 0` is not a cure for negative `z`; damping is better); the rest of part C remains. Candidate Lean target: Finding 93's `bestZ_nonneg` for the `b ≥ 0` GLS (low priority).
- *Parked (triage 2026-12-13: only if the owner wants a pooled-pattern option).* Finding 91 (2026-12-07, S143): the Estimated ultimates cards fit a pattern per cohort; a "pooled pattern" option would need the factor term `m mᵀ ⊗ Γ` in `K` (not in `C`) and a note that a fitted shock on CL ratios partly reads pattern error. Only if the owner wants the pooled option.
- *Parked (triage 2026-12-13: part of the parked pooled-reserving thread (Findings 78-81)).* Finding 81 / S134 (2026-12-06): a fixed-`k` shrunken `Ẑ` in the Development tab's Benktander panel is *not* supported: the best `k` is 0 (`Z* ≲ p`) or 1 (`Z* ≥ 1`) and `k = 0.5` is worse than `Z = p` in the first case and keeps only 25-40% of the gain in the second. If the panel shows `Ẑ`, show it with its `V̂` (delta method, `Finding 81`) next to `Z = p` and CL, no blend of the two.
- *Parked (triage 2026-12-13: part of the parked pooled-reserving thread (Findings 78-81)).* Finding 80 / S132 (2026-12-06): a reserving view should show Benktander (`Z = p`) as the default next to BF and CL, and `Ẑ` only with its spread: in the simulated pooled worlds `Ẑ` from a triangle of `N ≤ 8` never beats `Z = p` and its `Var R` estimate is non-positive in up to 38% (MINQUE, `N = 5`). S133: when `Z* ≥ 1` (dominant level, persistent factor) `Ẑ` beats `Z = p` by far; the view should not clip `Ẑ` silently at 1 but flag a `Ẑ` above 1 (CL or beyond).
- *Parked (triage 2026-12-13: hypothesis, not needed by any app step; general statement is Finding 68's thread).* S126 target (2026-12-06, hypothesis, not settled): when does the shock form beat independent BS? With flat shock `c` and noise `s²/w`, a cohort's mean error carries `c Σₜ aₜ²` (does not shrink with volume), so the shock changes `z` only when `c` is comparable to `s²/w*`, i.e. for cohorts that already have `z ≈ 1`. Target: a bound on the rate difference between the shock-form and the independent blend in terms of `c w*/s²`; check it against S126 (shock ties BS, +0.0 ± 0.8). Also the per-company variance gain on small cohorts (S86, S126: -7 ± 2%) as a general statement is Finding 68's thread. (Corrected 2026-12-23: S126's gain needs eq. (39)'s τ̂²; with today's MINQUE it is +1.4 ± 3.3.)
- *Parked (triage 2026-12-13: no app change unless the app shows split against totals).* Finding 73 (2026-12-06): no app change needed unless the app shows split vs totals; then a note that the loss is capped by the frequency's excess over Bayes (corner: CV(ψ) large, σ/m_Y small).
- *Parked (triage 2026-12-13: only if the app shows development lags with loadings).* Loadings per cell (2026-12-06, `Factor.blupL_optimal`): if the app ever shows development lags, a per-lag loading `Lₐ` in the factor step is now covered by the proofs (`KL_posDef`); fitting `Lₐ/L₁₀` needs lag-a and lag-10 cells of the same AY (not in a ten-AY triangle).
- *Parked (triage 2026-12-13: only if the app shows several development lags).* Finding 74 (2026-12-06): if the app shows several development lags, rescale each cell by its loading (`Factor.blupL_eq_rescale`) rather than scaling a single-lag forecast.
- *Parked (triage 2026-12-13: only if the app shows several development lags).* Finding 75 (2026-12-06): if the app shows lags, a diagnostic "cost of ignoring loadings ≤ Σ (w/s²) g²" (`Factor.predMseL_naive_sub_le`), flagging large offsetting naive weights across lags.
- *Parked (triage 2026-12-13: `γ̂` not stable at typical `J`; revisit only on new data or a new form).* Finding 68 / 82 (2026-12-06, S135): the joint `(μⱼ, σⱼ²)` blend is **not** an app option: `γ̂` is not stable (sd/mean 1.3–2.7 at `J ≤ 20` even where variances follow means, `P(γ̂ ≤ 0)` 35–69%). Revisit only if a log or power-`p` form, a prior on `ρ`, or `J > 50` data changes that; the −7 ± 2% per-company variance gain (S86, S126) is already in the κ and own-variance fits. (Corrected 2026-12-23: not S126's part with today's τ̂², see `LOG.md` S126.)
- *Parked (owner, 2026-12-06).* Pooled-reserving thread, Findings 78 → 80 (S132, S133). Gained: pooled MINQUE is a usable fit on a paid triangle and the hand-picked rank-one forms are provably level-dependent (T1, T2 in Lean); the plug-in `Ẑ` pays only when `Z*` is far from `p` (e.g. `Z* ≥ 1`). Open if resumed: shrinking `Ẑ` towards `p`, REML iteration, both-sided-invariant rank-two forms, loadings estimated. Next in the main thread: handbook catch-up (Findings 78–80).
- *Parked (owner, 2026-12-05; exploration, no study yet).* Nil claims (reported with 0 incurred) in the frequency × severity
  product (`freqSevFit`, Findings 71–72). Setup 1: count them in N, zeros in the severity mean (point mass at 0 raises the
  per-claim variance σ², so lowers severity credibility). Setup 2: drop them from N and the severity. Both are consistent;
  mixing them (nils in N, severity over positive claims only) biases the premium. Question: does 1 or 2 give the lower
  MSE when the nil share varies by cohort (reporting practice), or is the nil share a second frequency statistic (as Z
  in the zero-inflated case)? The app currently follows whatever N the data hold (setup 1 if nils are in N).
- *Parked (owner, 2026-12-05: extra zeros add little to accuracy, and claim-free counts are often not in the data).* The
  span pricer of Finding 72's fix (S119; regression of the pure premium on 1, T, ψ̂, Zψ̂) and a per-policy world with
  zero-inflated counts. Evidence: S118 losses of split with (N, Z) only at CV(λ) 3, π 0.9 (none at CV(λ) ≤ 1); the span's
  gain over the better of split and totals peaks at 11% there. For (a, b, 0) counts N is sufficient (Finding 72), which the app's
  product fit already covers. Return only if real data carry policy-level counts with excess zeros.
  *Real data checked (S123, 2026-12-06):* LGPIF has one policy per entity-year (no Z) and its excess zeros are entity heterogeneity, not zero-inflation; the stacked totals/product blend never lost to the totals and gained nothing, the product alone lost on MSE (+2.2 ± 1.1). *Real data with `Z` (S124, 2026-12-06):* euMTPL (3 years, 108 and 862 cohorts, candidates in literature §10at): the span's `Z` column adds nothing out of sample (province +4.1 ± 4.1% against the totals, the α-blend of product and totals −6.4 ± 1.7%; fine cohorts: no signal in the in-sample ceiling); the gain comes from the frequency × severity split. Stays parked. *Second real portfolio (S125, 2026-12-06):* pg15training (2 years, 471 SubGroup2 cohorts of ~90 policies, both directions): product and α-blend beat BS on the totals by 15% (level-matched, −10.7 and −18.8 by direction) and `Z` adds nothing again (span − blend2 +0.7 ± 1.3; in-sample ceiling +0.2 ± 0.4; coefficient sign flips by direction). Two real portfolios agree, so the span-with-`Z` thread is closed; only a counts-only `Z` test on `fremotor2freq9907b` is untried, and it needs no severity key.
  *Tried 2026-12-05 (S120):* the zero-inflated world is in the app (`ZI_WORLD`, table with Z) and `spanFit` (held-out-year
  stacking) is in `app/layers.js` but not in the fit list: it ties the product in ordinary worlds and loses to it by
  10–50% in the skewed zero-inflated ones; the product beats the totals there. *Tried (S121):* the closed form with
  counts-only targets (`studies/runs/span-fitted.js`, not in the app) ties or trails the product at J 200, T 5 and beats it
  only at 10 years (J 1000: 0.82 vs 0.90). Stays parked.
- *Parked (2026-12-02, leads from an external review of the paper; none checked yet, each needs a literature
  search first).* (1) *Done 2026-12-02* (`RatioUnits.lean`; it is Ohlsson & Johansson 2006, §3; open: a tariff
  fitted on the same data).
  (2) *Done 2026-12-02* (`BalanceShift.lean`, Finding 16 bound). (3) *Done 2026-12-02* (`Equicorr.lean`, Handbook `res:blup_equicorr`).
  (4) *Done 2026-12-02* (S113, Finding 67). Wrong in the review: the J = 2 Kantorovich
  ratio is 4/3, matching 1/(1 − ρ²); the normal-theory split does need "unbiased", not "even".
- *Parked (2026-12-01, after S108: the crop thread S106–S108 and Findings 64–65 is complete; totals done 2026-12-02,
  S113, Finding 67).* A noise correlation
  between counties is real in crop data but cannot pay on next year's county rates (level share ≤ 14% even with 5
  years and small counties; Finding 65's bound ≤ 1.7%). Return only for totals over neighbouring cohorts (a
  reinsurance or fund-allocation question), where the correlation adds up: `Var(Σ)` with and without `C`.
- *Parked (owner, 2026-11-25: a size trend is niche; tariffs usually carry size already).* Volume trend as a
  design column (S62): the offset `E μⱼ = α + γ log wⱼ`, a fit "BLUP with log volume" (`res:blup`,
  X = `[1, log w]`). Build only if real data show a slope: regress `μ̂ⱼ` on `log wⱼ` with weights `1/(τ̂² + D̂ⱼ)`
  and compare `γ̂` with `τ̂`. Then switch it on by gain against price (S57; no longer pays for the variances, S228), which needs the price of an extra
  column in `Engine.gainPrice`. A known `γ` (from a tariff factor) is a plain offset: subtract it, BS, no price.
  `runs/obp-mean.js` has `fitTrendX` and the trend world.
- *Parked (app catch-up, 2026-11-30: the app has no covariates; the GLM case is answered by S97–S99 and
  Finding 55, `TariffBlend.lean`: tariff shrunk by γ, then Bühlmann's z on the relativities, is the joint BLUP).*
  Any learner as the collective mean (2026-11-25, literature §10p, "Small area learning"): the
  correction weight `a*` there is `bestZ` on the learner's residuals, estimable from their spread
  (Bühlmann–Straub on residuals). A possible later fit "learner + credibility". It needs cross-fitting or a
  bias term for fitting the learner on the same data (Finding 35). Not now: the app has no covariates.
- *Parked (owner, 2026-11-29: "needs a lot of back and forth"; return to it as theory, not as rules).*
  **The variance blend's root issue** (S85–S88, `runs/hachemeister.js`, `runs/workerscomp*.js`, `runs/vc-few-years.js`).
  What the studies found: corrBS's σ̃ⱼ² = ζⱼσ̂ⱼ² + (1 − ζⱼ)σ̂² trusts a cohort's own variance almost always, because
  Wⱼ (the noise of σ̂ⱼ²) comes from the cohort's own spread: 0 at T = 2 with equal volumes, and 0 for a loss-free
  cohort. A model Wⱼ = σ̂⁴·2/(T − 1) is better in 27 of 45 worlds (S88); pooled-model Wⱼ and a variance-function
  target leave ζ ≈ 0.99 on workers' comp (S87). Owner's direction: (i) the σ blend should use the exposures, as
  the mean blend does (the precision of σ̂ⱼ² grows with the cohort's volume and claim count, not only with T);
  (ii) when the mean blend gives a cohort high credibility, so should the σ blend (one notion of how informative
  a cohort's data are); (iii) no clipping or stacked rules (floors, "zero counts as missing"): understand the
  root issue and put it into the theory. A starting point: under a compound-Poisson cell the fourth cumulant of
  Xⱼₜ is ∝ 1/wⱼₜ², so Var σ̂ⱼ² has a volume term that a credibility for σⱼ² built from second and fourth moments
  (the moment layer, `Cumulants`, `VcW`) would carry; check the literature on credibility for variances first
  (`studies/literature.md`). Also queued with it: Hachemeister with per-state trends (`CoreVector`), real data
  sets as app examples.
  *2026-11-29 (S89, `runs/vc-kappa.js`):* the exact noise Var σ̂ⱼ² = Aⱼσⱼ⁴ + Cⱼκⱼ (compound-Poisson profile,
  Cⱼ ∝ 1/volume) in a Bühlmann ζⱼ is safe with the true κ̄ (oracle 93–106 against BS 100), but κ̄ estimated from
  aggregate data is 0 in most draws and on workers' comp. The own-data Wⱼ default is 1.3–3.3× BS's error in claim
  worlds. Next: (a) switch the default to S89's form with κ̄ truncated (never worse than model Wⱼ by much: 92–101);
  (b) κ̄ from claim counts and sizes where the data have them (a study with claim-level data); (c) Lean, in the
  lean environment: Aⱼ, Cⱼ as a corollary of `VcW.variance_sigHat`, and ζⱼ as Bühlmann's z for the statistic σ̂ⱼ².
  *(a) done 2026-11-29 (S92):* the κ form (σ̄² = σ̂², κ̄ truncated) is corrBS's default; `opts.vcW = 'own'` keeps the old step.
  *(b) data, 2026-11-29:* Wisconsin Local Government Property Insurance Fund (Frees, *Loss Data Analytics*,
  open textbook; `raw.githubusercontent.com/OpenActTexts/Loss-Data-Analytics/master/Data/`): `PropertyFundInsample.csv`
  (1,227 entities, 2006–2010, coverage `BCcov` as the volume, `Freq`, `y`) and `CLAIMLEVEL.csv` (6,258 building-and-
  contents claims, entity type, county, year); the claim file reproduces `y` and `Freq` in 5,633 of 5,639 entity-years.
  No license file in that repo, so a study downloads it at run time rather than committing it (ask the owner).
  First look: κ̂ = ΣY⁴/Σcoverage per entity type spans five orders of magnitude, and one $12.9M school claim is
  93% of all ΣY⁴: on property data a claim-based κ̂ is unbiased but a one-claim statistic. Candidate remedy from
  the literature, unread: trimming large claims at an MSE-optimal threshold (Gisler 1980; robust credibility,
  Künsch 1992, Gisler & Reinhard 1993), the excess priced separately.
  *S93 (2026-11-29, step 3, `runs/lgpif-layers.js`):* on LGPIF split beats unsplit on MAE (−2.3% of pool ± 0.8), matrix no better than split (Λ̂ ≈ 0 above layer 1), MSE separates nothing; freq×sev under-prices 9%, its moment bias correction fails, rescaled it is no better than unsplit.
  *Root issue, theory (2026-12-03, Finding 68, `notes/variance-blend.md`, literature §10an):* `σ̂ⱼ²` alone has
  relative noise ≥ 2/(T − 1) at any volume, so the volume reaches `σⱼ²` only through the mean. Remedy: blend
  `(μⱼ, σⱼ²)` jointly from `(X̄ⱼ, σ̂ⱼ²)` (`CoreVector`), noise `[[σ̄²/W, κ̄₃/W], [κ̄₃/W, A(σ̄⁴+β²)+Cκ̄₄]]`; new
  parameter `γ = Cov(μⱼ, σⱼ²)` from a third-moment equation. Next: Lean (a)–(d) of the note's §7 (lean env,
  Opus); study of the joint blend against the κ form (Sonnet); check Yong, Zeng & Zhang (2025) for priority.
  *(c) plan, owner 2026-11-30: does it beat the standard approach on LGPIF?* S93 compared credibility variants
  without covariates; on MSE nothing separates from the pool, on MAE the layer/band split beats unsplit BS by
  ~2% of pool (3 SE). The fair benchmark is a GLM with covariates, as in Frees' textbook on these data.
  1. *Literature first:* how LGPIF is modelled and scored (Frees, *Loss Data Analytics*; Frees, Lee & Yang
     2016, multivariate frequency–severity on LGPIF, to check; Gini index for ranking, Frees, Meyers & Cummings
     2011); GLM + credibility on residuals (Ohlsson & Johansson 2010; B&G ch. 8). Note in `literature.md`.
  2. *Benchmark GLM, fitted per held-out fold:* Tweedie (or Poisson frequency × gamma severity) on entity-year
     pure premium, offset log coverage, covariates entity type, log deductible, Fire5, alarm credit, no-claim
     credit; the covariates are in `PropertyFundInsample.csv`. No hand-set hyperparameters: the Tweedie power by
     profile likelihood or fixed at a documented default with a sensitivity line.
  3. *Credibility on top:* each entity's experience relative to its GLM prediction (multiplicative,
     `X_jt / μ̂_jt`, volume `μ̂_jt · w_jt`), blended unsplit, per layer, per size band and matrix, with the same
     moment estimates as S93; the prediction is GLM × blended relativity.
  4. *Scoring:* leave one year out (2006–2010) as in S93, plus 2011 out of sample if the file is found (not at the
     guessed paths in the textbook repo; ask the owner). Metrics: Gini index of the held-out losses ordered by
     prediction/premium (ranking), MAE and MSE, pred/act (level); entity-clustered SEs for paired differences.
  5. *Correlated cohorts (the thesis's core):* test whether entities in the same county or of the same type
     share year shocks (cross-entity residual correlation); if so, the correlated blend (`fitVC`) on the
     relativities as one more column.
  6. *General target:* turn whatever ranks into a statement (e.g. credibility on GLM relativities is the
     blend on a `K` scaled by μ̂, so Findings 52–54 carry over), Lean if it is new.
  Output: `runs/lgpif-glm.js`, S97 (S94–S96 were taken by parallel chats); answer for the owner: GLM vs GLM + credibility vs GLM + split credibility.
  *Steps 1–4 done 2026-11-30 (S97):* the Tweedie GLM is no better than the pool held out (deviance 101.9, Gini 11);
  split credibility on its relativities gains most (deviance −1.4 ± 0.65, Gini +4.6 ± 2.6), BS without covariates is
  best (98.2, Gini 23); MAE rewards under-pricing (scores now also by Poisson deviance); no 2011 file in the textbook
  repo. Open: 5 (correlated cohorts); 6, and a regularized GLM (shrunk covariate effects) as the fair standard.
  *2026-11-30 (S98):* GLM shrunk by γ CV (0.10–0.40) is the only GLM better than the pool (deviance 99.8); with
  split credibility 98.4, a tie with BS split alone (98.2), Gini lower (19 vs 23). Item 5 parked: no shared year
  shock within entity type or county (ρ ≤ 0.01). Open: 6 (two-level blend: tariff shrink, then experience).
  *Step 6, 2026-11-30 (S99, Finding 55):* tariff-then-experience is the joint BLUP; Copas' γ = its moment estimator;
  cell-level year shocks need γ_Q = 1 − Q/((T − 1)χ²) (LGPIF: 0.36–0.75, deviance 100.2, × split 98.9). (A)–(D)
  proved 2026-11-30 (`TariffBlend.lean`).
  *(c) closed 2026-11-30 (owner):* the paper's LGPIF subsection is final ("What the fund shows"). Left open there:
  layer bounds from a rule, the sign of Finding 61's cross term (answered by Finding 62), trimming large claims.
  *(b) direction, owner 2026-11-29: claim-size layers, each blended.* Split each claim into layers, a pure
  premium per cohort, year and layer, and blend the layer vector (`CoreVector`, literature §10af: Clark 2011,
  Robbin 2013). Steps: (1) layer moments from claims (within-cell covariance `λE[Y_ℓY_m]`, capped fourth moments)
  as a vector `VcKappa`; (2) Finding candidate: the matrix blend beats split and unsplit for the total in every
  world (corollary of `bestZ_optimal_dotProduct`), while split vs unsplit has no fixed order (Robbin); (3) study on
  LGPIF, held-out year. Layer bounds must come from a rule (claim-size quantiles or a cross-fit), not by hand (§1).
  Steps 2–3 and the app card are done (Findings 52–54, S93; PLAN-done: claim-size layers). Open: bounds from a rule.
  *Finding 51 done 2026-11-29:* `VcKappa.coefA_eq`, `zeta_le`/`zeta_lt` (strict needs σ̄² ≠ 0), `coefC_smul`.
  *(c) done 2026-11-29:* `VcKappa.variance_sigHat_kappa`, `coefA_const`, `coefC_const`, `zeta_eq` (via `Core.bestZ_of_diag`).
  *2026-11-29 (S91, `runs/workerscomp-varfn.js`):* a variance function σⱼ² = φ̂·(BS rate)ᵖ̂ (p̂ = 1.75) is no
  substitute: small classes' rates are near the collective, so their σⱼ² is near the pooled one; held out it is
  ≥ BS (small classes 104.7 [100.5, 109.2]). No app change.
