# Monthly card data: a toolbox of models, then a thesis

Planning note, 2026-11-20 (owner). Not in the thesis. Aim: build in the repo
the theory for **every** reasonable alternative below, so that a master
student can test them on the owner's monthly travel-insurance card data and
choose what works. The repo proves "if model X, then these weights, this MSE,
these unbiased estimators"; the student decides from the data which X holds,
and checks our statements by hand (the human review; the repo is guidance,
not to be trusted blindly). After the theory: one focused thesis proposal
that cites Lean names (`studies/thesis-topics/`: rewritten as one proposal, draft v2,
2026-11-21).

## The data and the questions

In the Lean files and the docs a card product is a **cohort** `j` (renamed 2026-11-21):
nothing in the results is specific to cards, e.g. `Factor.cohortSeason`, per-cohort dynamics.

Monthly aggregates per card product `j` and month `t`: cards in force `wⱼₜ`,
claim counts `Nⱼₜ`, paid amounts `Sⱼₜ`, claim type, reporting dates; counts and amounts also by
cover and by claim-size layer (owner, 2026-12-03), with cards in force the one volume. Cardholders
are known only as the total in force per card and month, not who is new. Cards
start and stop within the window. Travel demand varies strongly from year to
year, with the pandemic as the extreme case.

- **Q1. Form of the correlation.** It may shrink with volume (thesis eq. (16)), or come from a
  common shock that does not (Finding 23).
- **Q2. Trends.** A persistent common demand factor.
- **Q3. Seasonality.** Aggregate to years, or model the months, with the season *estimated*?
- **Q4. Frequency and severity.** Model them separately, combined, or jointly?
- **Q5. New and decommissioned cards.**

**Target (owner):** the next underwriting year, i.e. card `j`'s total over the
next 12 months.

## The toolbox: every alternative is a switch

| Switch | Alternatives | Theory step |
|---|---|---|
| Correlation form | thesis `σσρ`, shock + process noise, common factor | 3 (thesis: `Unequal`; shock: `Shock`) |
| Demand | latent factor; known signal `Dₜ` with card-specific sensitivity `λⱼ`; both; known signal with equal sensitivity (an exposure adjustment) | 3b (signal), 3 (latent) |
| Latent factor over time | independent months, AR(1) (mean-reverting: no long-term trend), random walk, break at known dates, level + season, general `Γ ⪰ 0` | 3 (general `Γ`, others are instances) |
| Loadings | equal, card-specific `λⱼ` | 3, 4 |
| Season | none, known index, estimated fixed effects | 1 |
| Aggregation | monthly, annual totals | 1 (annual = restricted weights) |
| Frequency × severity | combined burning cost, separate, joint (vector) | 6 |
| Card set | balanced, entry and exit (`obs j ⊆ T`) | 3 (built in) |
| Predictor form | thesis blend `zμ̂ⱼ + (1-z)μ̂`, full best linear unbiased predictor | 2 |

Theory gives each switch its `K`, its predictor and its unbiased estimators.
The app (Step 7) offers each as a fit option. The student chooses by
out-of-sample prediction on the real data.

## Already in the repo (reuse, don't redo)

| Need | Result | Gap for this data |
|---|---|---|
| Shock that does not shrink with volume | `Shock.lean`: `K_apply`, `K_posDef`, `crossHat_unbiasedMean`, `s2Hat_unbiasedMean`, `tauHat_unbiasedMean` | Shocks independent between months (`δₜₛ`); every card in every month (`w > 0`) |
| Cards observed in different months | `Unequal` (`obs j ⊆ T`) | Not combined with the shock |
| Known common trend | `Trend.lean` (`scale`, `detrend`, `bestZ_detrend`) | One factor `(1+g)^t`, not one per month |
| Estimated trend moves relativities | Finding 21 | Counterexample only |
| Best linear unbiased predictor | `Core.blupWeight_optimal`, `Core.linMse` | Target is row `j` of `L` (a level), and one common mean (`Σ dᵢ = 1`) |
| Several fixed means | `CoreVector`: unbiasedness `(stack J P)ᵀ A = 1`, `blupW_optimal` | Design is "one mean per component", not a general design |
| Frequency × severity | `CoreVector.lean`, `CoreVectorMoments.lean`, Finding 22 | No shock model per component |
| Moment layer | `Core.Estimates` | Requires `cov(level, est) = cov(level, level)`: the noise uncorrelated with the target. A persistent factor breaks this |

## Steps

Prove each fact once at the most general level that still reads as
actuarial math (CLAUDE.md, Architecture). Statements are the spec. A
false expectation below is a finding, not something to weaken.

### Step 0. Literature (Default, docs, before any Lean)
Record the results in `studies/literature.md` (new section). Search:
- **BLUP with fixed effects and a general target:** Goldberger 1962, Henderson,
  Harville 1976; universal kriging.
- **Dynamic factor models:** Stock & Watson; common factor with loadings, §9 of the literature file.
- **Evolutionary and state-space credibility:** Gerber & Jones 1975, Sundt 1981,
  Bühlmann & Gisler ch. 9.
- **Seasonality in credibility and ratemaking.**
- **Regression credibility with a covariate, and random-coefficient models:**
  Hachemeister 1975, Swamy 1970. Also look for public travel demand indices.
- **Panels with entry and exit:** Frees.

Question: is credibility with a common AR(1) factor, or with estimated seasonal
effects, already done?

**Done (2026-11-20), `studies/literature.md` §10.** Credibility with a common AR(1)
factor: not found (dynamic models evolve each risk's own level; common-effect models have one
permanent effect). Seasonal credibility: Ledolter, Klugman & Lee (1991), independent groups,
log scale, heuristic shrinkage. Step 1 is Goldberger (1962) / Harville (1976) / universal
kriging. Step 3b is mostly in the repo already (see there).

### Step 1. Core: general target and fixed effects (Lean, Core level)
**Status (2026-11-20):** done in `Credibility/Core/Blup.lean`: `Core.unbiased_iff`,
`Core.blup_optimal` (with `predMse_eq_blup_add`, `blup_unique`), `Core.predMse_blup`;
`Core.blupWeight_optimal` and `CoreVector.blupW_optimal` are now corollaries
(`blupWeight_eq_blup`, `blupW_mulVec_eq_blup`). Restricted predictors: aggregated data
(`predMse_blup_le_aggregate`, exact loss `predMse_aggregate_eq_blup_add`), nested designs
(`blup_eq_blup_iff_of_nested`: the Kruskal-type iff for Step 2; `predMse_blup_nested`: the
price of a finer design when the coarse one is right); the thesis blend was already
`Core.errVar_eq_blupWeight_add`. Moment layer: `Credibility/Moments/BlupMoments.lean`
(`Core.Target`, `Target.mse_portLin`, `blup_mse_optimal`, `mse_blup`); `Core.Estimates` is its
case `X = 1` (`Estimates.toTarget`). **Step 1 done.**
A generalization of `Core.linMse` and `Core.blupWeight`, with the data
indexed by observed cells.
- **General target:** predict a random `Y`, given `K = Cov(x)`, `ℓ = Cov(x, Y)`
  and `v = Var Y`. Then `MSE(d) = dᵀKd − 2dᵀℓ + v`.
- **Fixed effects:** `E x = Xβ` and `E Y = x₀ᵀβ` for unknown `β` (season: one
  `β` per calendar month; a design matrix `X`). Unbiased for every `β` iff
  `Xᵀd = x₀`.
- **Optimal weights:** `d* = K⁻¹ℓ + K⁻¹X(XᵀK⁻¹X)⁻¹(x₀ − XᵀK⁻¹ℓ)`, the
  universal-kriging / Goldberger weights. `MSE(d) = MSE(d*) + (d − d*)ᵀK(d − d*)`.
  The error from estimating `β` is included. The main theorem is Goldberger's (1962) and
  Harville's (1976) predictor of `x₀ᵀβ + random part`; the formula for `d*` is theirs, the
  MSE identity in this form and the corollaries are ours to prove.
- **Corollaries:** `X = 1`, `x₀ = 1`, `ℓ = Lⱼ`, `v = Lⱼⱼ` gives
  `Core.blupWeight_optimal`. `CoreVector.blupW_optimal` should be the case
  `X = stack`. Rule of three: scalar, vector and seasonal designs.
- **Restricted predictors:**
  - **Annual aggregation:** weights constant within a card-year. Corollary:
    never better than `d*` with known covariances (Q3, known parameters).
  - **Thesis blend:** a restricted form; keep it as the readable predictor.
- **Moment layer:** a generalization of `Core.Estimates` that drops
  `cov(level, est) = cov(level, level)`. True MSE for any random variables
  with these moments.

### Step 2. The season and the 12-month target (Lean)
**Status (2026-11-20): done** in `Credibility/Models/Season.lean`, additive season on the rate.
`Season.blup_eq_iff` (the iff), `Season.blup_eq_of_interchangeable` (sufficient: months
interchangeable, via `Core.blup_comp_equiv`), `Season.blup_ne_of_volume` (Finding 24: whole
years and independent noise, but seasonal volume; the season matters),
`Core.Target.integral_bias` (bias `Σₘ (Sₘ(d) - cₘ)βₘ` of ignoring it), `Unequal.a_eq_of_volume`
(known index, Poisson-type: weights `cₜwⱼₜ`).
Mean `E Xⱼₜ = β_{m(t)}`, or multiplicative on exposure, with the effective
volume `wⱼₜ` times the season. Settle the form in the chat: additive on the
rate is linear; multiplicative needs a plug-in or a log scale, so say which.
- **Expected:** the predictor never depends on the value of `β`, but the season design can
  change the *weights*. With one column per calendar month, unbiasedness asks each month's
  weights to sum to 1. The seasonal and one-mean predictors coincide iff the one-mean `d*`
  already satisfies these month-wise constraints (a Kruskal-type condition). Sufficient: cards
  observed in whole years with `K` and `ℓ` invariant under shifting the calendar. That is rare:
  the noise `sᵢ²/wᵢₜ` changes with seasonal volume, and an AR(1) factor favours recent months.
  So prove the iff, and expect an easy counterexample to "the season drops out". The iff
  in general form is `Core.blup_eq_blup_iff_of_nested` (`X₁ = X₂M`, here `M` = column of
  ones over months); Step 2 only instantiates it and gives the counterexample.
- **Form:** Lean takes the season additive on the rate (linear). Ledolter, Klugman & Lee
  (1991) use a multiplicative season on the log scale; that is an app option.
- **Known index `cₜ`:** a corollary of `Unequal` (divide by `cₜ`). This is the
  oracle fit for the app. Under Poisson-type variance the weight is expected
  claims `cₜwⱼₜ`, not exposures.

### Step 3. The common factor model (Lean, main step; maybe two chats)
**Status (2026-11-20): done** in `Credibility/Models/Factor.lean` (cells: any injective
`c : n → J × T`). `Factor.K_posDef`; instances `obsCov_eq_shock` (`Γ = 0`),
`obsCov_eq_shock_loadings` (`C = 0`, `Γ = I`), `ar1_posSemidef` (via `Γ = LDLᵀ`),
`block_posSemidef`, `regime_posSemidef`; target `ell`, `var` with `ell_apply_of_future`,
`var_eq`; Step 1/2 as corollaries `blup_optimal`, `predMse_blup`, `blup_season_optimal`.
Finding 25 (`blup_neg_of_ar1`): a negative weight with `φ = 1/2`, balanced panel. Per-card
dynamics (`δᵢⱼGᵢ`, e.g. per-card AR(1)): `Factor.KG_posDef`, `ellG_eq`, `varG_eq`,
`blupG_optimal`. Moment layer `Credibility/Moments/FactorMoments.lean`: `Factor.Cells` (any random
cells with a covariance table and means `Dβ`), `Cells.toTarget`, true MSE
`Cells.blup_mse_optimal`, `Cells.mse_blup`, `Cells.blupG_mse_optimal`. Open: the Kalman form (one series with a scalar shock done: `Kalman`, Finding 103; vector state open)
(app only) and the estimation of `Γ`, `λ` (Step 4).
One table that generalizes `Shock` and covers the factor-over-time switch:

`cov(Xᵢₜ, Xⱼₛ) = λᵢλⱼ Γₜₛ + δₜₛ Cᵢⱼ + δₜₛ δᵢⱼ sᵢ²/wᵢₜ + τ²δᵢⱼ`,

for observed cells only (`t ∈ obs i`, `s ∈ obs j`). Here `Γ ⪰ 0` is the
factor's autocovariance over all months, past and future. Instances:
- `Γ = 0`: `Shock`;
- `C = 0`, `Γ = I`: `Shock` with rank-one `C = λλᵀ`;
- AR(1): `Γₜₛ = γφ^|t−s|`;
- a break at known dates: a block `Γ`.

To prove:
- **`K ≻ 0`:** from `Γ ⪰ 0`, `C ⪰ 0`, `s² > 0`, `τ² > 0`, with the
  `posSemidef_weightedSum` pattern of `Shock`.
- **`ℓ` and `v` for the 12-month target:** they involve `Γ` between past and
  future months. That is the reason for Step 1's general target.
- **Step 1 applied:** the predictor and its MSE as one-line corollaries.
- **Expected finding:** per-month weights can be negative, but not for an AR(1) `Γ` with `φ ≥ 0`
  (Pinquet 2020 gives sufficient conditions, nonnegative generalized partial autocorrelations, for
  nonnegative weights, for one stationary scalar effect with unequal exposures; he does not impose
  nonnegativity, and does not treat several cohorts or a vector state; see `studies/literature.md`
  §10bs, Finding 103). The negative case needs `φ < 0`, a negative AR(p) coefficient, or several
  cohorts.
- **For the app:** the predictor has a Kalman-filter form (Zehnwirth 1985, valid without
  normality), so the app need not invert `K` over all cells. The Lean statement stays the
  closed form.
- **Per-card AR(1)** (Rao & Yu 1994; Pinquet): each card's own deviation evolves, cards
  independent in it. A further value of the "latent factor over time" switch: a `Γ` block per
  card instead of `λλᵀ ⊗ Γ`; the same `K ⪰ 0` pattern covers it.

- **Loadings that depend on the development lag** (2026-12-06, from S128-S130 on CAS workers' comp): a cell seen at lag `a` loads on the
  year-`s` shock with `λₐ`, the target (lag 10) with `λ₁₀`: `cov = λₐλ_b Γₛₜ` for cells at lags `a`, `b`, the level part `τ²δᵢⱼ` still per
  company. Data: `λ₁/λ₁₀ ≈ 1/2.3` (S129, slope of the lag-10 on the lag-1 portfolio residual), and the BLUP then rescales the immature
  residual by `λ₁₀/λ₁` by itself (the "scale b" of S129/S130). Done in `Factor.lean` (2026-12-06): loadings per cell `L j t`
  (`obsCovL`), `factorPartL = diag(λ) Γc diag(λ) ⪰ 0` by the same `BᵀΓB` argument, `KL_posDef`, `ellL`/`varL` with the target cell's own loading, `blupL_optimal`. Identifying
  `λₐ/λ₁₀` needs lag-a and lag-10 cells of the same AY, i.e. AYs at least 10 years old: not possible in the ten-AY CAS file (S130's
  leak-free slopes are the shortfall); `studies/runs/cas-realtime.js` has the pair data.
- **Estimating the development pattern in the same fit** (2026-12-06, owner question: a monthly triangle, accident month `s` × development
  month `a`, calendar month `s+a`). The loadings above *are* a development pattern, so one fit can estimate it. Cell model
  `x_{j,s,a} = m_a + λ_a e_s + [κ_{s+a}] + u_j + ε`: `m_a` the **level pattern** (the chain-ladder factors in additive/ratio form: a fixed
  effect per lag, GLS), `λ_a` the **amplitude pattern** (one-factor loadings, read off the cross-lag covariance inside an accident month;
  pair `(a,b)` is seen together for `s ≤ T − max(a,b)`), `u_j` the company level (`τ²`), `κ` an optional calendar-diagonal shock (a second
  factor; not built). Classical chain ladder is the special case `λ_a ∝ m_a` (multiplicative `X = d_a(μ + θ_s)`); S129 says it can fail
  (level ratio lag 10 / lag a 0.92-0.98 but amplitude 1/2.3 at lag 1), so keep two patterns and test the proportionality.
  Fit: alternate GLS for `m` given `K` and a moment/variogram fit of `(λ, τ², σ², φ)` from the residuals (REML-like; no hand-set values);
  credibility enters by shrinking a risk's own pattern towards the pooled one. Monthly cells give many more rows for the early lags; the late
  amplitudes still need old accident months (same limit as S130). **Gaps:** Lean has only the BLUP given `K` (`Factor.blupL_optimal`), no joint
  estimator or its bias; chain ladder is a ratio (nonlinear in `f`), the BLUP is linear: compare on a triangle; no monthly data in the repo.
  Related: Mack 1993, Gisler & Wüthrich 2008, Happ, Maier & Merz 2014 (`studies/literature.md`).
- **Bornhuetter-Ferguson (BF) and the unearned part** (2026-12-06, owner question; the repo had no BF at all). In the cell model above the
  predictor of an unseen cell is `m_a·(prior) + Cov(unseen, seen)·K⁻¹·(seen − mean)`. **BF** is the case with the second term switched off
  (unseen increment uncorrelated with the seen ones: prior loss ratio × premium × share still to come); **chain ladder** is the case where the
  shock multiplies the whole ultimate (`λ_a ∝ m_a`, seen cells scale the rest); the **BLUP** weights between them by the fitted `λ, τ², σ²`
  (the BF-vs-CL credibility of Benktander / Neuhaus / Mack 2000 / Hürlimann 2009, `studies/literature.md` §10ax). The BF
  prior is not hand-set here: it is the company's Bühlmann-Straub estimate from mature years (S128's baseline). **Unearned part of the current
  year:** premium not yet earned is future exposure `w` of the same accident period, i.e. more unseen cells of the target (prior rate × `w`
  plus the same shock term if the shock is a calendar-year effect, as in the Goldberger form `Cov(x, e_k) = c φ^(k−s)`); no new theory, only
  the target as a sum of seen, unseen-earned and unearned cells. BF vs CL vs Benktander (with a fitted BS prior) is S131 (`studies/runs/cas-bf.js`). One row, moments only, is now Lean (`Benktander.lean`, Finding 76): `Z* = p Cov(V,R)/((1−p) Var R)`, BF iff `Cov = 0`, CL iff `R = pU`, a prior bias pulls towards CL. Still open: the multi-cell form (seen/unseen as sums of `Factor` cells); BLUP from the joint fit on the same triangle (needs
  the joint estimator), and the unearned part (needs premium by month, which the CAS file lacks).

Cell-level data `xⱼₜ` are rates `Nⱼₜ/wⱼₜ` (or `Sⱼₜ/wⱼₜ`).

### Step 3b. A known demand signal with unknown sensitivities (Lean)
The actuary observes overall travel demand `Dₜ`, for example passenger
volumes by year from official statistics. Model:

`E[Xⱼₜ | card] = μⱼ + λⱼ Dₜ`, with `λⱼ = λ̄ + (λⱼ − λ̄)`.

- **Fixed effects:** the portfolio sensitivity `λ̄` and the mean are in
  Step 1's design (`X` gets a `Dₜ` column next to the season).
- **Random effects:** the card's deviations `(μⱼ − μ, λⱼ − λ̄)` have a 2 × 2
  covariance. They give `K` the term `Dₜ Dₛ cov(λᵢ, λⱼ)` and the cross terms.
  This is Hachemeister's regression credibility with `Dₜ` as the covariate
  instead of `t`. **Already covered** for any noise `Φ ≻ 0` over cards × months:
  `CoreVector.hachemeister_bestZ` with design `Yⱼ = [1, Dₜ]`, and
  `CoreVector.blupW_optimal_dotProduct` with `a = (1, D_{T+1})` for the target
  `μⱼ + λⱼD_{T+1}`. New are only the common season columns and a latent factor that also
  enters the target (both via Step 1). Estimator of `cov(λᵢ, λⱼ)`: Swamy (1970), as in Step 5.
- **Combination:** the signal and a latent factor (Step 3) can be combined. A
  signal never captures the whole shock. Either part can be switched off.
- **Expected finding:** conditional on `Dₜ`, the remaining cross-card
  correlation may be small. That is the data question for the student.
- **Forecast:** the 12-month target needs `D_{T+1}`, so `x₀` contains `D_{T+1}`.
  Price as a function of the demand assumption (scenarios), or plug in a
  forecast and add its variance, which is common to all cards. State which.
- **Equal sensitivity** (`λⱼ = λ̄`, known): `Dₜ` is an exposure adjustment, as
  in the known season index of Step 2.
- **Time resolution:** with annual `Dₜ` and monthly data, `Dₜ` is constant
  within a year, so the season carries the within-year shape.

### Step 4. When does the factor cancel? (Lean; Q2, loadings)
Expected: with **equal loadings** and cards observed in the same months, the
factor drops out of card relativities, so ranking cards needs no trend model.
Otherwise there is an exact extra error term.
- **To find:** the exact term, and counterexamples with unequal loadings and
  with a card entering mid-window.
- **Payoff:** the theorem behind "credibility for relativities, a separate
  forecast for the portfolio level".
**Done (2026-11-21, `FactorRelativity.lean`):** exact term `gᵀΓg`, `gₜ = Σⱼ λⱼaⱼₜ`, for any
linear statistic or predictor error (`Factor.quadTab_eq`, true variance `Cells.variance_lin_eq`);
relativities cancel with equal loadings and the same month weights (`Factor.relCoef_factor_free`,
`Cells.variance_relCoef`), not with the same months alone (Finding 31: `extra_profile`,
`extra_entry`, `extra_loadings`).

### Step 5. Estimators (Lean)
**Literature (2026-11-20):** `studies/literature.md` §10h. Lagged cross-moments (`i ≠ j`,
lag ≥ 1) contain only `λᵢλⱼΓ`, so they separate the factor from `C`, `s²`, `τ²` and a per-card
AR(1); lag 0 confounds `C` with `γλλᵀ`, harmlessly for the BLUP when `Γₜₜ` is constant;
individual loadings need three cards; normalise the mean loading to 1. Plan there: unbiased
year-on-year lag moments and Henderson III / MINQUE given `φ` (Lean, after extending `Ecov`
to means `Dβ`); `φ̂`, `λ̂` and Kalman quasi-ML only consistent (app); statements I1–I5.
Distribution-free, unbiased where possible, via `Core.UnbiasedMean` (one mean: `oneMean`) for
the table of Step 3.
**Done (2026-11-20, `FactorEstimation.lean`):** `Model.UnbiasedMean` (now `Core.UnbiasedMean`; means `Dβ`;
`ecovMean_eq_iff`: unbiased for all `β` iff `Σ QC = θ` and `Dᵀ(Q + Qᵀ)D = 0`), I1
(`blup_rescale`), I2 (`blup_eq_of_lag0`), I3 (`obsCovG_of_ne`, `factor_eq_of_obsCovG_eq`), and
the year-on-year cross-product (`yoy_unbiased_factor`, pooled `yoyPooled_unbiased`, true
expectation `Cells.integral_yoy`) under a per-card calendar-month season. 2026-11-21: I4
(`load_sq_of_three`, `two_cohorts_not_identified`), I5 (`ar1_identified`, `ar1_zero_eq_shock`),
the shock fit's `Ĉ` under a factor (Finding 26, `crossHat_factor_unbiased`). Next: Henderson III
given `φ`, the bias of `tauHat` and the diagonal estimators under a factor. 2026-11-21 (later):
the between-cohort spread under a factor (`between_factor_unbiased`, `between_factor_equal_weights`);
the diagonal `Ĉⱼⱼ`, `ŝⱼ²` and `τ̂²` under a factor (`CdiagHat_factor_unbiased`,
`s2Hat_factor_unbiased`, `tauHat_factor_unbiased`; independent months: `CdiagHat_s2Hat_indep`);
Henderson III / MINQUE given the shape `Γ₀` (`Model.henderson_unbiased`, `Model.minque_unbiased`,
`Factor.henderson_factor_unbiased`). Later: when `H` is nonsingular: iff the basis tables are
independent (`Model.exists_hendersonMat_det_ne_zero_iff`); singular for every choice of forms at
a constant volume (`Factor.hendersonMat_shock_det_eq_zero`) and for `Γ₀ = I`, where no estimator
separates `A` from `C` (`Factor.not_unbiased_factor_of_indep`); per-card dynamics of known shape
`Gⱼ = gⱼG₀` (`Factor.henderson_factorG_unbiased`; `G₀ = I` singular). MINQUE is nonsingular
iff the projected tables `RVₖR` are independent (`Model.minque_det_ne_zero_iff`); an independent
basis with a full-rank design is not enough: under a card season `τ²` is never estimable
(Finding 27, `Factor.hendersonMat_cohortSeason_det_eq_zero`). Without `τ²`, further collapses
under a card season (Finding 28): one year identifies nothing
(`Factor.unbiasedMean_cohortSeason_eq_zero`); shapes `Γ₀` or `G₀` of the form `aI + g(mon, mon)`
(AR(1) at `φ ∈ {0, 1}`) are singular. Sufficient condition (2026-11-21,
`Factor.minque_cohortSeason_det_ne_zero`): one nonzero year-on-year double difference of `Γ₀` and,
per card, `1/wⱼₜ + 1/wⱼᵤ` varying over same-calendar-month pairs; two years, AR(1),
`0 < φ < 1`: nonsingular and unbiased for `(γλλᵀ, C, s²)` whatever `τ²`
(`Factor.minque_ar1_two_years_unbiased`). With two years the volume condition is needed
(Finding 29, `Factor.minque_cohortSeason_det_eq_zero_of_volume`). Profiling over `φ` is only
consistent.
**Plug-in (2026-11-21, distribution layer, `PlugInSymmetric.lean`):** the plug-in BLUP with even,
translation-invariant `K̂`, `ℓ̂` (quadratic fits on residuals) is unbiased under symmetric noise
(`Core.Target.blup_plugIn_unbiased_of_symmetric`, Kackar & Harville 1981). Distribution-free it need
not be. Its MSE (2026-11-22): `mse(d*) + E B² + 2E[AB]` for any distribution
(`Core.Target.integral_sq_plugIn`); under normal noise and a translation-invariant fit the cross
term vanishes, so the plug-in costs exactly `E(EBLUP − BLUP)² ≥ 0` (`plugIn_mse_of_normal`).
Open: a distribution-free bound on the cross term.
- **Lagged cross-products:** for `i ≠ j` they estimate `λᵢλⱼΓ(h)`, which
  generalizes `Shock.crossHat_unbiasedMean`.
- **`s²`:** needs volume variation (`Shock.not_unbiased_s2_of_const`).
- **`τ̂²`:** as `Shock.tauHat`.
- **Identification:** what can be estimated from what. With equal loadings
  only `Γ` matters; `λ` and the scale of `Γ` are confounded. Expect findings.
- **Season `β̂`:** comes from Step 1's GLS (feasible GLS with plug-in `K̂`).
  Its extra cost is for the app.
- **Exited cards (Q5):** keep all their past cells in the fit; they inform the mean, the
  season, `K̂` and, through `K`, the other cards, and only lack a target. The exact
  guarantees treat `obs j` as fixed, so they assume the exit date is independent of the
  claims. Exit driven by results (an optional stopping time) makes them approximate (Frees
  2004). State it as an assumption.

### Step 6. Frequency × severity (Lean, corollary of `CoreVector`)
- **Two tables:** the Step 3 table per component, frequency weighted by
  cards and severity by claim counts, with loadings `λ_F`, `λ_Y` on a common
  or separate factor.
- **Joint `K`:** over cards × {F, Y}.
- **Q4 in theory:** separate equals joint iff no cross-component covariance
  (`CoreVector.blupW_eq_sepW_of_componentBlockDiag`), so the data question is
  "do the residuals cross-correlate?". The combined burning cost is the third
  switch.
- **Optional:** the bias of the product `φ̂ψ̂` as a covariance term (delta
  method), labelled as an approximation.
**Done (2026-11-21, `FreqSev.lean`):** a `Factor` table per component plus any cross-component
covariance (`FreqSev`), joint `K`, `L` over cohorts × components, component blocks `≻ 0`
(`FreqSev.component_K_posDef`), joint `K ≻ 0` when separate (`K_posDef_of_separate`), joint =
separate (`FreqSev.blupW_eq_separate`). The "iff" is false (Finding 32,
`CoreVector.blupW_kronecker`). The product's bias is exact, no delta method (Finding 33,
`CoreVector.VecEstimates.integral_mul_pred_sub`, `FreqSev.prodBias_sepW_eq_zero`); its MSE needs
higher moments (distribution layer).

### MSE of the pure premium (2026-12-04, `FreqSevMse.lean`, Finding 71)

Severity volumes are the counts `N`, so condition on the frequency side `m` (counts, `φ`). Assume
given `m`: severity cells and level have second moments `K_Y(N) + m_Y²`, `L_Y + m_Y²` (severity
levels independent of frequency). Write `F̂ = φ̂`, `F = φⱼ`, `Ŝ = ψ̂ = a(N)ᵀȲ`, `S = ψⱼ`.
- Algebra: `F̂Ŝ − FS = F̂(Ŝ − S) + S(F̂ − F)`. Square; `F̂`, `F` come out of `E[· | m]`.
- `M(N) = E[(Ŝ − S)² | m] = linMse(K_Y(N), L_Y)(a(N))`, `c(N) = E[S(Ŝ − S) | m] = a(N)ᵀL_Yⱼ − τ_Y²`,
  `E[S² | m] = τ_Y² + m_Y²` (the prodBias identity `E[XY] = cov + means`, conditionally).
- Result: `E(φ̂ψ̂ − φψ)² = E[φ̂²M(N)] + 2E[φ̂(φ̂ − φ)c(N)] + (τ_Y² + m_Y²)·linMse(K_F)(a_F)`.
- Known collectives (`ψ̂ = m_Y + z_Y(N)(Ȳ − m_Y)`, `c = −M = −τ_Y²(1 − z_Y(N))`):
  `τ_Y² E[(1 − z_Y(N))(φ² − (φ̂ − φ)²)] + (τ_Y² + m_Y²)τ_F²(1 − z_F)`, with `1 − z_Y(N) = σ²/(Nτ_Y² + σ²)`.
- BS on totals `S/w`: level `φψ`, `τ_P² = (τ_F² + λ̄²)(τ_Y² + m_Y²) − λ̄²m_Y²`, noise `λ̄(σ² + τ_Y² + m_Y²)/W`
  (Poisson counts, per-claim variance `σ²`), MSE `τ_P²(1 − z_P)`.
- Comparison (scratch script, Poisson–gamma, exact sums over `N`; 324 worlds): ratio 0.09–1.00, never > 1;
  exactly 1 when CV(φ) = 1 and per-claim CV = CV(ψ). A general ranking needs the law of `N` (open).
- **Why it never lost (2026-12-04, `FreqSevConjugate.lean`, Finding 72).** Both pricers are
  `f(N) + g(N)·T`. Given `N`, `φ` is independent of the severity side, so the best such pricer is
  `E[φ | N] · ψ̂(N)` (ψ̂: BS severity, the best affine-in-`T` predictor of `ψ` given `N` claims).
  Under Poisson–gamma, BS frequency is `E[φ | N] = (α + N)/(β + W)`, so `φ̂ψ̂` is that best pricer:
  `MSE(totals) = MSE(φ̂ψ̂) + E(φ̂ψ̂ − totals)²`. With `k = σ²/τ_Y²`,
  `φ̂ψ̂ = (α + N)(k m_Y + T)/((β + W)(N + k))`, affine in `T` iff `k = α`
  (`CV(ψ) = CV(φ)·σ/m_Y`; checked numerically off the sweep's grid too): then it *is* the totals
  pricer. The identity needs only `Var(N | φ) = Wφ` and any prior; the ranking needs conjugacy.
  Counterexamples (scratch script, exact sums over `N`): two-point prior, Poisson counts (5% at
  5.4× the mean rate, CV(φ) 1, CV(ψ) 1, σ/m_Y 0.3, `λ̄W = 1`): 1.027 (1.086 at CV(ψ) 4); NB counts
  given φ (size 2), gamma prior: up to 1.003 (864 worlds, 9 above 1). Not formalized: the
  conjugacy `E[φ | N] = (α + N)/(β + W)` (a hypothesis in Lean).

### Step 7. App: a world like the card data (Default, app)
The world uses the optional distribution layer: Poisson counts, gamma
amounts. It has:
- a monthly season,
- an AR(1) demand factor with an optional break, and an observed demand index `Dₜ` (a noisy
  view of the factor) with card-specific sensitivities,
- equal or unequal loadings,
- cards entering and leaving, with an option for exit driven by results.

The fits are every switch in the toolbox table. They are fitted from
simulated data only, never true parameters; the oracle uses the true ones.
Studies:
- monthly against annual with estimated parameters (Q3);
- the price of estimating the season and the factor;
- separate against joint frequency and severity (Q4);
- what the equal-loadings fit costs when loadings differ.

### Step 7b. Comparing fits on data (proposal 2026-11-21; owner: "a good start", 2026-11-21)
Earlier pieces: leave-one-year-out CV judged too noisy for *tuning* a shrinkage
(`studies/LOG.md` S14); the jackknife MSEP (Jiang–Lahiri–Wan) for one fit's own
error (S19–S23). Neither is a protocol for *choosing between* switches. Proposal (literature
§10i):
- **Rolling origin, no look-ahead.** For each origin `t₀` (monthly, after a burn-in of at
  least 5 years), refit every switch on months `< t₀` only (parameters, season, `K̂`), predict
  each card's next 12 months, score against what happened. Same rule as the app: the fit
  never sees its future.
- **Loss:** squared error of the 12-month claim cost per card, exposure-weighted (the target
  is a mean, so squared error is the right score, Gneiting 2011); report per card and pooled.
- **Paired, not separate.** Compare switches by the *difference* of losses on the same
  targets: the common shock of the target year hits all fits alike and largely cancels.
  Monthly origins with 12-month targets overlap, so the differences are autocorrelated: a
  Diebold–Mariano test with HAC lag 11 and the Harvey–Leybourne–Newbold correction; with few
  years expect low power and say "no evidence of a difference" rather than a ranking.
- **Not K-fold.** Shuffled CV is valid only for well-specified autoregressions with white
  errors (Bergmeir, Hyndman & Koo 2018); a common factor makes held-out months correlated with
  the training months, so it would be optimistic.
- **The app checks the protocol:** in the simulated world the true MSEP of each fit is
  known, so the app can show how often the rolling-origin comparison picks the truly better
  fit at the student's sample size (power), before it is trusted on the real data.

**Built (2026-11-21), app.** `app/monthly.js`: `truncate`, `rollingOrigin` (every month after
the burn-in; each fit refitted on months `< t₀`; exposure-weighted squared error of each cohort's
next-12-month mean), `dmTest` (DM, uniform HAC to lag 11, Bartlett if not positive, HLN factor,
`t(n−1)`), `wpeTest` (Coroneo–Iacone weighted periodogram), `dmSize` (false alarms on MA(11)
differentials), `compareFits`. Fits: last-12-month mean, BLUP with φ by year-on-year / profile /
index, oracle. The fit code now accepts any number of months (`prepare` centres each calendar
month on its own count). Page: "Comparing fits on data" under Monthly cohorts: one data set (loss
per origin, both tests) and power over many draws (share picking A / none / B, share picking the
truly better, false-alarm rate at the same `n`). **Seen** (4 cohorts, φ = 0.6, burn-in 3 years, 40
draws, BLUP year-on-year against last-year mean, truth −29% to −31% MSE): 6 years (25 origins)
DM–HLN picks the BLUP in 15% and the last-year mean in 7.5%, false alarms 25%; 8 years (49 origins)
picks the BLUP in 22.5%, never the other, false alarms 16%; 12 years (97 origins, truth −36%)
picks it in 42.5%, false alarms 11%; the plain lower mean loss is right in 85–98%. The oracle
against the fitted BLUP (truth −10%, the price of estimating, 8 years): DM–HLN picks the oracle
in 2.5%. So with a few years the test says "no evidence" even for a 30% gap, and its rejections are
inflated: report the paired mean difference with the false-alarm rate, not a ranking. Dropped: a
"no factor" fit (Â = 0) whose BLUP, with a rank-one Ĉ and some ŝⱼ² = 0, regresses one cohort on
another with coefficients near 700 and explodes.

### Step 8. Documents, then the proposal
**Status (2026-11-23):** draft for discussion in TeX (`studies/thesis-topics/proposal.tex`, built by CI after the
handbook, whose result numbers it cites): the 2023 model on one page, extensions E1–E9 to derive
(E9 cards nested in countries: tiers are not comparable across countries, owner 2026-11-23), results to review, the card data as the application.
Earlier: draft v2 (`make_pdf.py`, removed): the
student's main document, with extensions A–H to test on data and a guide to the repo. Steps 4, 6
and 7b appear there as planned (4 and 6 now done: update D and F); update its items D, F and C when they are done. Handbook and paper
entries still pending.
Each proved step gets its handbook entry and paper paragraph, or a "Pending"
line, as usual. Then rewrite `studies/thesis-topics/` as one topic,
"Correlation structure of claims across card products":
- research questions Q1–Q5;
- the toolbox as the student's starting point, with Lean names;
- check our statements by hand;
- choose among the switches by out-of-sample prediction.

## Left to the student
- **Number of factors.** One factor or several.
- **Loadings.** Whether they are equal.
- **The pandemic.** As a break, an exclusion, or a large draw.
- **Reporting delay.** For recent months, the easiest scope is developed months only.
- **Grain.** The total, by cover, by layer, or both (A7 in the proposal).
- **New cardholders.** Not observable (only totals in force); the net change in force is at most a rough proxy.
- **Data access.** Public text, with aggregated or anonymized company data by
  agreement.

## Decisions (owner, 2026-11-20)
1. **Target:** the next underwriting year (12 months).
2. **Loadings:** card-specific in the theory; equal loadings as the special case.
3. **The pandemic:** general `Γ`, covering a stationary factor and a break at
   known dates; the data decide.
4. **Seasonality:** estimated, not given.
5. **Tools for all alternatives:** the student explores which works best.
6. **Demand:** a known demand signal with unknown card sensitivities is a
   switch next to the latent factor (Step 3b). AR(1) is kept as the
   mean-reverting latent option.

## Order of chats
- Step 0 (Default).
- Then, in **lean**, one chat per step: 1, 2, 3 (maybe two chats), 3b, 4, 5, 6.
- Step 7 (Default) can start after Step 3.
- Step 8 comes last.
