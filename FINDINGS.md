# Findings

Gaps, extra hypotheses and new results found while formalizing.

The entries below are in the order they were found; their numbers are cited by the paper, the
handbook, the blueprint and the app, so they never change. This index groups them by topic (as the
paper's sections). Status: **proved** (Lean, the whole claim), **partly** (Lean for the main
statement, the rest numerical or argued, as the entry says), **numerical** (exact computation or
simulation, not in Lean), **remark** (modelling or discussion). "→ n": read together with Finding n.
**Evidence**: where to check the claim. A Lean name opens the statement at its source line (CI
checks that it is proved, with no `sorry` and no extra axioms); `Sn` links the study script (run
command and output in the index of `studies/LOG.md`); a note or app test is linked as a file.
Each row cites the main result; the entry lists the rest. `scripts/findings_check.py` (CI) checks
that every Finding has a row and its links resolve.
**Credit** (a line in the entry, from Finding 202 on; older ones are being filled in): who was first, as far as we know. All of
it by result: [prior work](https://mikaelandblom-coder.github.io/credible-lean/prior-work/). Rules: `scripts/credit_check.py`.
**~~Struck~~ ⊂ n**: still true, but a special case of Finding n, whose Lean statement is linked: cite
that one. Only the struck part is contained. (Not a retraction: a wrong claim is corrected in words.)
"General form" links a Lean statement more general than the claim that has no Finding of its own.

**Thesis gaps and the model**

| # | Part | Claim | Status | Evidence |
|---|---|---|---|---|
| 1 | A | ~~`K ≻ 0` needs `τ² > 0` and `ρ ⪰ 0`~~ ⊂ 8 ([`Unequal.K_posDef`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Unequal.K_posDef): any observation pattern); the thesis's reason, "covariance matrix", is not enough | proved | [`Model.K_posDef`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Model.K_posDef) |
| 2 | B | The thesis needs `J ≥ 2` (eq. (26) is `0/0` at `J = 1`) | proved | [`bs_z`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.bs_z) |
| 3 | B | ~~Below the singularity, `z₁ > 1` iff `σ₁ < σ₂ρ`~~ ⊂ 130 ([`Core.one_lt_portMoments_bestZ_iff`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.one_lt_portMoments_bestZ_iff): any `J`, any `K ≻ 0`) | proved | [`TwoCohorts.z1_gt_one_iff`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.TwoCohorts.z1_gt_one_iff) |
| 7 | D | Estimators need `T ≥ 2`, `J ≥ 2` (with unequal periods one shared period can do → 9); eq. (13) has `1/T` for `1/J` | proved | [`Unequal.sigRhoHat_unbiasedMean`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Unequal.sigRhoHat_unbiasedMean) |
| 11 | C | ~~Results are distribution-free; `ρ ⪰ 0` holds whenever the model is consistent~~ ⊂ 12 ([`Unequal.Noise.mse_blend`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Unequal.Noise.mse_blend), [`Unequal.exists_noise_iff`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Unequal.exists_noise_iff): any observation pattern) | proved | [`Model.Noise.mse_blend`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Model.Noise.mse_blend) |
| 12 | A | The same for unequal lengths, with the per-period condition of Finding 8 | proved | [`Unequal.Noise.mse_blend`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Unequal.Noise.mse_blend) |

**Weights, the factor and the blend**

| # | Part | Claim | Status | Evidence |
|---|---|---|---|---|
| 154 | B | The best rule of any class is not more sensitive to the noise when the noise is larger; so with weights volume × `λ^age` the noisier of two otherwise equal cohorts wants the longer memory (that step by hand); false for plain `λ^age` when volumes differ by year | partly | [`Core.param_le_of_isMinOn_of_lt`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.param_le_of_isMinOn_of_lt) |
| 4 | B | ~~`b₁ = z₁/(z₁ + z₂)` for two cohorts~~ ⊂ 5 ([`Model.b_eq_of_equalCov`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Model.b_eq_of_equalCov): any `J` with equal covariances); fails from three in general | proved | [`TwoCohorts.b1_eq_z`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.TwoCohorts.b1_eq_z) |
| 5 | B | Equal covariances give `bⱼ = zⱼ/z_*` for any `J`; converse for `J = 3` | partly | [`Model.b_eq_of_equalCov`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Model.b_eq_of_equalCov), [S168](studies/runs/equalcov-converse.js) |
| 17 | B | The blend is smooth through the singularity; report `cⱼ = bⱼ + zⱼ(1 − bⱼ)` | proved | [`TwoCohorts.bestZ_mul_one_sub_b1`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.TwoCohorts.bestZ_mul_one_sub_b1) |
| 36 | B | Clipping `z` is harmless iff the best `z` is in `[0, 1]` | proved | [`BlendMoments.errVar_clipZ_le_iff`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.BlendMoments.errVar_clipZ_le_iff) |
| 130 | B | Any number of cohorts, any `K ≻ 0` and portfolio weights `b` with `bⱼ ≠ 1`: the own-data weight `cⱼ = bⱼ + zⱼ(1 − bⱼ)` exceeds 1 iff the noise the cohort shares with the rest of the portfolio `R` exceeds its own, `cov(εⱼ, R) > vⱼ`; `cⱼ < 0` iff `cov(εⱼ, R) > E(R − μⱼ)²`; `zⱼ` also flips where `bⱼ` passes 1. Six-moment form, for any two estimates of one target: [`BlendMoments.one_lt_bestZ_iff`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.BlendMoments.one_lt_bestZ_iff), [`BlendMoments.bestZ_neg_iff`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.BlendMoments.bestZ_neg_iff) → 17, 36 | proved | [`Core.one_lt_ownWeight_iff`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.one_lt_ownWeight_iff) · [`Core.ownWeight_neg_iff`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.ownWeight_neg_iff) |
| 118 | B | A client blended with a market that contains it (Parodi & Bonche): with true moments, for exposure share `s`, ~~`Z < 1`, and `Z < 0` iff `σ_h² + (1 − s)²σ₋² < s(1 − s)σ_c²`~~ ⊂ 130 ([`BlendMoments.bestZ_neg_iff`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.BlendMoments.bestZ_neg_iff): any six moments); `Z ≥ −s/(1 − s)`; against the market without the client `Z₋ = s + (1 − s)Z ∈ [0, 1)`, same premium → 36, 3 | proved | [`BlendMoments.bestZ_clientMarket_neg_iff`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.BlendMoments.bestZ_clientMarket_neg_iff) |
| 18 | B | Exact price of the blend against the BLUP; when they coincide. General form: any data, design and target, [`Core.predMse_eq_blup_add`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.predMse_eq_blup_add) | proved | [`Core.blupWeight_optimal`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.blupWeight_optimal) |
| 209 | B | One collective figure can serve every cohort with unequal covariances; exact condition, and it is in general not the best estimate of the mean. By hand → 18 | remark | [book, chapter 3](book/chapters/ch03.tex) |
| 210 | B | `K`, `ℓ` and `Var m` must be moments of the same variables: with a singular `K` put together from separate numbers there may be no best rule. For actual moments there always is one, if any rule is unbiased → 1, 18 | proved | [`Core.Target.exists_isBest`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.Target.exists_isBest) · [`Core.no_minimum_example`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.no_minimum_example) |
| 211 | B | Variances wrong by up to 20 %, correlations right: the 4 % bound on the loss needs uncorrelated errors (or one factor for all). With correlation 0.95 to 0.99 the loss is 14 %, 35 %, ×2.03 → 133, 210 | remark | [book numbers](book/numbers/ch04.py) |
| 212 | B | Leaving groups out costs at most the factor `(1 + ψ)/(1 − ψ)`, whatever the sizes of the groups (`ψ` the groups' share of the level variance, uncorrelated errors); sharp for a new cohort By hand → 211 | remark | [book, chapter 5](book/chapters/ch05.tex) · [book numbers](book/numbers/ch05.py) |
| 45 | E | On a fitted `K̂`, the BLUP's extra price has no sign against the blend's. General form of the weight error: any total, [`Core.totalWeight_sub_eq`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.totalWeight_sub_eq) → 102 | proved | [`Core.blupWeight_sub_eq`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.blupWeight_sub_eq) |
| 92 | B | ~~Cohort means lose nothing against the `J·T` cells when `σᵢₜ/σⱼₜ` is constant in `t` for correlated pairs (proportional volumes, or `ρᵢⱼ = 0`)~~ ⊂ 120 ([`Core.blup_cells_eq_cohortAgg_mulVec_forall_iff`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.blup_cells_eq_cohortAgg_mulVec_forall_iff): iff, any `K̄ ≻ 0`); otherwise an exact quadratic price, under 1% for realistic share drift | partly | [`Model.predMse_cohortMeans_eq_cells_add`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Model.predMse_cohortMeans_eq_cells_add), [S170](studies/runs/cohortmeans-cost.js) |
| 119 | B | Under a common shock the cohort means are lossless iff each cohort's weighted cell variance `aⱼₜ(Cⱼⱼ + sⱼ²/wⱼₜ)` is flat in `t` and shared-shock cohorts have flat weights; with volume shares that needs constant volumes, so proportional volumes (lossless under fixed `ρ`) are not enough → 92, 23 | proved | [`Shock.cellCov_mul_cohortAgg_const_iff`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Shock.cellCov_mul_cohortAgg_const_iff), [S179](studies/runs/article3-numbers.js) |
| 120 | B | Cohort means lose nothing for **every** target iff `K̄A` is constant over each cohort's periods, for any `K̄ ≻ 0`: the sufficient condition of 92/119 is necessary; so under fixed `ρ` (inverse-variance weights) iff `σᵢₜ/σⱼₜ` is flat for correlated pairs, under a common shock iff 119's conditions. One target is not enough in general (4-cell counterexample) → 92, 119. General form: any compression and design, [`Core.blup_eq_mulVec_blup_aggregate_forall_iff`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.blup_eq_mulVec_blup_aggregate_forall_iff) | partly | [`Core.blup_cells_eq_cohortAgg_mulVec_forall_iff`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.blup_cells_eq_cohortAgg_mulVec_forall_iff) |

**Ignoring or fitting correlation**

| # | Part | Claim | Status | Evidence |
|---|---|---|---|---|
| 19 | B | ~~Ignoring correlation costs at most `1/(1 − δ²)`~~ ⊂ 20 ([`Core.linMse_ignoreCorr_le_two_sided`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.linMse_ignoreCorr_le_two_sided): lower and upper eigenvalue apart, `δ₋ = δ₊ = δ` here); the stated MSE is off at first order | proved | [`Core.linMse_blupWeight_working_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.linMse_blupWeight_working_le) |
| 20 | B | Sharp two-eigenvalue bound; damping halfway cuts the worst case | proved | [`Core.linMse_damped_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.linMse_damped_le) |
| 49 | E | Fitted BS on correlated cohorts: `τ̂²` biased; two cohorts still ≤ `1/(1 − ρ²)` at the expected `τ̂²` (corrected 2026-12-25) → 50, 194 | partly | [`Model.tauHatBS_unbiased_corr`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Model.tauHatBS_unbiased_corr) · [S94](studies/runs/bs-tau-bias.js) |
| 50 | E | Equal noise covariances: fitted BS under-weights own data, ≤ `vⱼ/(vⱼ − c)`; any `J` | proved | [`Core.blupWeight_shift_self_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.blupWeight_shift_self_le) |
| 194 | E | BS at the expected `τ̂²` (cut at 0) on correlated cohorts, any `J`: at most `A/a` times the best, the eigenvalue range of the noise correlation matrix, when the average noise covariance is `≥ 0`; false without that; must grow with `J`; not sharp → 20, 49, 50 | proved | [`Core.predMse_expectedFit_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.predMse_expectedFit_le) · [`Model.expectedFit_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Model.expectedFit_le) · [S239](studies/runs/expected-fit-check.py) |
| 195 | E | BS with its own random `τ̂²` (cut at 0) against the best rule. Any claims law: under 4 times own experience (two cohorts; equal volumes, in total), so at most `4/ρ` times the best at one correlation `ρ > 0`. Normal claims: two cohorts with noise covariance from 0 to the own noise variance, at most own experience or twice the best, whichever is larger; equal volumes, `0 ≤ ρ ≤ 1`, in total at most `3 + ρ` times the best. No constant for very unequal volumes; the normal bound can fail for skewed claims → 49, 50, 164, 194 | proved | [`FittedBest.two_fitted_le_anyLaw`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.FittedBest.two_fitted_le_anyLaw) · [`FittedBest.equal_fitted_le_anyLaw_inv`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.FittedBest.equal_fitted_le_anyLaw_inv) · [`FittedBest.two_fitted_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.FittedBest.two_fitted_le) · [`FittedBest.equal_normal_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.FittedBest.equal_normal_le) · [`FittedBest.no_bound_unequal`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.FittedBest.no_bound_unequal) · [S240](studies/runs/random-fit-check.py) |
| 196 | E | The blend (one factor per cohort) on a wrong table: the factor-two condition of 132 protects it if the average is weighted by credibility, `aⱼ ∝ zⱼ`, and for no other average: then a table that gives every difference its true variance does not protect it. Damping halfway does not always protect the app's blend, even for independent cohorts, but there the losses found are under half a percent; the protected average is often dearer → 132, 18, 133 | proved | [`Core.weightedMse_blendAround_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.weightedMse_blendAround_le) · [`Core.exists_lt_weightedMse_blendAround`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.exists_lt_weightedMse_blendAround) · [S241](studies/runs/blend-damped-check.py) |
| 200 | E | What does replacing an invalid (not positive semidefinite) level table by the nearest valid one do to the rates? With a known tariff and uncorrelated noise of the same size everywhere it never hurts their summed error. Otherwise it can: with a fitted mean, or with unequal noise. What never hurts is to project the table of the contrasts in units of the noise; any valid table also bounds the loss → 30, 36, 149, 152 | proved | [`Core.volLoss_le_of_isPosPart`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.volLoss_le_of_isPosPart) · [`Core.volLoss_le_of_proj`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.volLoss_le_of_proj) · [`Core.lt_volLoss_fitted_mean`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.lt_volLoss_fitted_mean) · [`Core.lt_volLoss_unequal`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.lt_volLoss_unequal) |
| 198 | E | Do right-skewed claims always make a fit with own noise variances under-price (35)? Not because of the skew: a skewed three-point law makes it over-price. But for frequency–severity claims (Poisson number, any sizes, a level that moves the number of claims and not their sizes) with even yearly volumes and `τ²` known, no cohort's rate is above the portfolio mean on average. In every draw the fit's total falls short of own experience's by the covariance of the noise variances used and the means → 35, 117 | proved | [`FreqSev.integral_rate_own_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.FreqSev.integral_rate_own_le) · [`WeightSign.RightSkewed.overprices`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.WeightSign.RightSkewed.overprices) · [S243](studies/runs/own-variance-sign.js), [S244](studies/runs/own-variance-sizes.py) |
| 197 | E | How skewed may claims be for BS with its own random `τ̂²` (195)? No limit on skewness helps: symmetric claims with rare large deviations break `max(own, 2·best)`. But if the own noise has mean zero given everything else (`E[X given Θ] = μ(Θ)`, independent cohorts, `σ²` not estimated from the same claims), two cohorts: under 5/2 times own experience instead of 4, for any skewness and tails → 195, 164 | proved | [`FittedBest.two_fitted_le_unbiased`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.FittedBest.two_fitted_le_unbiased) · [`FittedBest.two_fitted_lt_indep`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.FittedBest.two_fitted_lt_indep) · [`FittedBest.HeavyTails.skewness_free_failure`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.FittedBest.HeavyTails.skewness_free_failure) · [S242](studies/runs/random-fit-tails.py) |
| 56 | B | One common covariance needs nearly equal volumes | proved | [`CommonCov.avgCov_gt_iff`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.CommonCov.avgCov_gt_iff) |
| 57 | E | A zero correlation costs `1/(JT − 1)` of BS's price (equal volumes) → 58 | proved | [`Cumulants.corrPrice_of_balanced`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Cumulants.corrPrice_of_balanced) |
| 58 | E | With a volume spread that share can be 9–15 times larger | numerical | [S102](studies/runs/zero-corr-unequal.py) |
| 67 | A | A noise correlation too weak to move any rate still adds up in a total over the cohorts: variance `Σσ²(1 + r(n_eff − 1))` for one common `r` → 65 | proved | [`ProbabilityTheory.variance_sum_ge_of_correlation_ge`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/ProbabilityTheory.variance_sum_ge_of_correlation_ge) |
| 203 | E | When does modelling a correlation from few years beat Bühlmann–Straub for the rates? Ignoring a known one costs exactly `zⱼ²·EⱼᵀK⁻¹Eⱼ` (second moments): own credibility times the squared correlations, each weighted by `1 − zᵢ`. Average squared correlation and `T` give no border. A shock equal for all: an exact border near zero, which turns round when `τ̂²` is cut at zero and levels are close. The exact cost and its bounds in Lean, the rest by hand; everything fitted: simulated only → 19, 49, 57, 131, 143 | partly | [`Core.Estimates.mse_knownRate`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.Estimates.mse_knownRate) · [`Core.ignoredShare_bounds_of_eigenvalues`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.ignoredShare_bounds_of_eigenvalues) · [note](notes/estimated-correlation-proofs.md) · [S255](studies/runs/estimated-corr.js) · [S256](studies/runs/estimated-corr-checkA.py) |

**Balance and portfolio level**

| # | Part | Claim | Status | Evidence |
|---|---|---|---|---|
| 204 | E | An honest error for the total from the years alone: the weighted spread of the yearly totals is unbiased for the squared error of own experience's total, any claims law and any correlation between cohorts, years independent and shares constant. Right on average, not with a kept probability; dependence between years makes it too small. The unbiased error in Lean, the rest by hand → 67, 102 | partly | [`TotalSpread.integral_spreadError_shifted`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.TotalSpread.integral_spreadError_shifted) · [note](notes/estimated-correlation-proofs.md) · [S255](studies/runs/estimated-corr.js) · [S256](studies/runs/estimated-corr-checkC.py) · [S257](studies/runs/total-spread-murders.js) |
| 205 | E | What `T` years cannot show, however many cohorts: no finite upper limit for a total's mean or variance without an assumption on the claims law; with kurtosis at most `κ` about `3(κ + 1.5)` years are necessary at 95 %. With equal loadings and a normal shock the level's error has the floor `λ²φ/T`; more cohorts help only if loadings differ and levels do not follow them. By hand → 204, 173 | numerical | [note](notes/estimated-correlation-proofs.md) · [S256](studies/runs/estimated-corr-checkC.py) |
| 15 | B | Best balanced blend: closed form, poor way to balance | proved | [`Core.bestBalanced_optimal`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.bestBalanced_optimal) |
| 16 | B | The common shift is the best balanced correction only without correlation | proved | [`Core.bestCorrection_optimal`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.bestCorrection_optimal) |
| 35 | G | Under skewed claims, estimated variances under-price; balance removes it | partly | [`Core.Target.blup_plugIn_unbiased_of_symmetric`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.Target.blup_plugIn_unbiased_of_symmetric) · [S92](studies/runs/variance-credibility.js) |
| 46 | B | Balancing swaps the fit's portfolio level for the target's | proved | [`integral_sum_sq_shift`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.integral_sum_sq_shift) |
| 93 | B | Constraining the portfolio weights to `b ≥ 0` does not remove negative `z`; it confines it to the excluded cohorts | proved | [`Core.bestZ_nonneg_of_nnGLS`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.bestZ_nonneg_of_nnGLS) |

**Fitting the second moments**

| # | Part | Claim | Status | Evidence |
|---|---|---|---|---|
| 37 | E | `B` is uncorrelated with `P`, `Qn` only under three conditions | proved | [`Cumulants.covariance_statB_eq`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Cumulants.covariance_statB_eq) |
| 38 | E | Estimating the noise variance flips the sign of its kurtosis term → 39 | proved | [`Cumulants.crossTerm_of_balanced_cumulants`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Cumulants.crossTerm_of_balanced_cumulants) |
| 39 | E | Heavy-tailed noise can raise BS's plug-in MSE (volume in one year) | proved | [`Cumulants.crossTerm_bs_pos_example`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Cumulants.crossTerm_bs_pos_example) |
| 40 | E | The level part of the cross term has no sign for the BLUP | numerical | [blup-level-sign.py](studies/runs/blup-level-sign.py) |
| 47 | D | The app's `Wⱼ` underestimates `Var σ̂ⱼ²`; correcting it worsens the rates | proved | [`VcW.integral_vcW`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.VcW.integral_vcW) |
| 48 | D | corrBS's `ρ̂` is biased up by the `σ̃ⱼ²`; fixing it changes nothing for the rates | proved | [`VcW.sum_shrink_le_iff`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.VcW.sum_shrink_le_iff) |
| 51 | D | Volume-based variance credibility caps `ζⱼ` at `(Tⱼ − 1)/(Tⱼ + 1)` | proved | [`VcKappa.coefA_eq`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.VcKappa.coefA_eq) |
| 68 | G | A cohort's variance gains precision from volume only through its mean: blend `(μⱼ, σⱼ²)` jointly; `ζⱼ < Zⱼ` under a common severity → 51 | proved | [`Cumulants.covariance_resVar_mean`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Cumulants.covariance_resVar_mean) |
| 69 | G | A variance that depends on the level (`σⱼ² = f(μⱼ)`) leaves BS's weights the best linear ones: only `E σⱼ²` enters (S115) → 35, 68 | proved | [`VarianceBlend.mse_affine_of_levelNoise`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.VarianceBlend.mse_affine_of_levelNoise) |
| 70 | G | The variance helps the mean only where the total is not sufficient (the joint blend of 68; frequency and counts) → 68 | proved | [`VarianceBlend.errVar_bestZ_fin_two_zero_eq_bs_sub`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.VarianceBlend.errVar_bestZ_fin_two_zero_eq_bs_sub) |
| 121 | B | Size belongs in `z`, not in the within-company weights: with company noise `σⱼ²/wⱼₜ` (any given `σⱼ²`, e.g. growing with size) a rule with year weights `v` and factor `z` ~~has error `τ²N*/(τ²+N*) + (τ²+N*)(z−z*)² + z²(Nᵛ−N*)`~~ ⊂ 122 ([`VarianceBlend.LevelNoisePortfolio.mse_vRule_drift`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.VarianceBlend.LevelNoisePortfolio.mse_vRule_drift): a drifting level, `ρ = 1` here), `Nᵛ ≥ N*` with equality iff `v ∝ w`; the second term peaks at moderate credibility, the third grows like `z²` → 69, 66 | proved | [`LevelNoisePortfolio.mse_vRule`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.VarianceBlend.LevelNoisePortfolio.mse_vRule), [S189](studies/runs/sizeexp-theory.js) |
| 122 | B | A level that moves between the fitted and the scored years moves the best factor from `z*` to `ρz*` (`ρτ²` = covariance of the scored level with the fitted one): Finding 121's split holds with `ρz*`, so a rule that raises the factor from `z₁` to the right `z*` loses iff `z₁ > (2ρ − 1)z*`; exposed where `z₁` is already moderately close to `z*` (middle sizes), safe where it is far below (small) → 121 | proved | [`LevelNoisePortfolio.mse_vRule_drift`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.VarianceBlend.LevelNoisePortfolio.mse_vRule_drift) · [S190](studies/runs/article3-midtercile.js) |
| 201 | B | Young years by premium `w` or by `w·p`? For the company's mean: an exact border for any premiums, and none (never `w`) when the volumes `w·p` are spread as evenly as `w`, as in a growing company. For the whole rate with one noise level (equal premiums, same years for all): `w·p` always gives more credibility, and `w` is at least as good for companies of at least average size above their border; no border in `A·w/φ` and the pattern alone. `A/φ` unknown: neither is safer in every sense, but any too low guess of it is never worse than `w·p` for the mean → 123, 89 | proved | [`VolumeRule.rateErr_volume_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.VolumeRule.rateErr_volume_le) · [`VolumeRule.meanVar_volume_lt_iff`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.VolumeRule.meanVar_volume_lt_iff) · [`VolumeRule.meanVar_lowGuess_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.VolumeRule.meanVar_lowGuess_le) |
| 123 | B | A young ultimate's noise splits as `A + B/p`: a deviation of the accident year's own level (`A`, carried whole by the chain-ladder projection) plus undeveloped cell noise (`B/p`); rescaled by `w p` it is `w(Ap + B)`, so the lag-1 over mature ratio is `(Ap + B)/(A + B) ∈ [p, 1]` and a young year's best weight relative to a mature one is `1/(s + (1−s)/p)`, `s = A/(A+B)`, equal to `p` iff `A = 0`. Any law in which `p` cancels (e.g. `ν₀/(w^κ p)`) predicts no lag gap. On the CAS triangle the gap is in the largest companies: not composition, not a power law in size, not accident year 1997. **Corrected 2026-12-23:** "carried whole" fails there (S217): the lag-1 projection carries about 65 % of a year's deviation, so `s ≈ 0.99` is withdrawn → 121 | numerical | [S191](studies/runs/article3-yeareffect.js) · [S217](studies/runs/article8-lag-year.js) |
| 124 | B | A term the cells share through a few columns (periods, calendar years, crossed columns, groups) and the model leaves out costs the best weights exactly a quadratic problem in the number of columns, through the contrasts of the predictor's column totals (any design; a target that loads the term shifts the totals by its loading); zero with a mean per column. On CAS paid a common accident-year effect is real (`ĉ ≈ τ²`); refitted with `ν`, `τ²`, ignoring it costs median 1–10 % and at most 3–24 % of the MSE depending on the noise model and on autocorrelation, and a mean per accident year removes it → 23, 91, 123 | partly | [`Core.isGreatest_predMse_sub_blup_add_sandwich`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.isGreatest_predMse_sub_blup_add_sandwich) · [S195](studies/runs/shared-term-price.js) · [S196](studies/runs/shared-term-refit.js) |
| 116 | D | Judged by its own variance a zero-heavy cohort is never far above the portfolio: a nonnegative series with `k` nonzero values of `n` has `n x̄²/s² ≤ k(n − 1)/(n − k)`, so per-cohort variances read level differences as noise (`τ̂² → 0`); a level index from uncensored data keeps them as level (S173, S174) → 69, 35 | partly | [`Fin.sq_mean_div_sampleVar_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Fin.sq_mean_div_sampleVar_le) |
| 117 | D | With a noise variance that grows with the level (`σⱼ² ∝ μⱼ^p`), weights that see the cohort's own variance put the portfolio level below `E μ`: with noise centred given what the weights see, the bias is `Σⱼ Cov(bⱼ, μⱼ)` = the expected Chebyshev pair sum of the tilt against the pooled weights, `< 0` unless the tilt is flat (Finding 69's case); corrBS is 8–18 % low (S175) → 69, 116 | partly | [`Core.Estimates.integral_randomLin_tilt_sub_nonpos`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.Estimates.integral_randomLin_tilt_sub_nonpos) |
| 60 | F | Held-out years rarely choose between two good fits | proved | [`CrossFit.integral_heldOutScore_sub`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.CrossFit.integral_heldOutScore_sub) |
| 64 | D | Removing a year effect forces the pooled `ρ̂` to about `−1/(J − 1)`, whatever `Σ` (S106) | proved | [`YearEffect.removed_cov_weighted`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.YearEffect.removed_cov_weighted) |
| 143 | D | A common year effect, any size, same year profile of volumes for all cohorts: eq. (39)'s `τ̂²`, MINQUE on the pair table and the predicted *differences* between cohorts are immune; eq. (39)'s `τ̂²` is Bühlmann–Straub's with a year-centred `σ̂²`. Plain Bühlmann–Straub gives up (`τ̂² → −∞`, cut at 0); one `ρ̂` with own variances breaks down (weights unbounded); a loading by the level removes the differences. Different year profiles: no table helps → 64, 124 | proved | [`YearShift.tauHat_addYear`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.YearShift.tauHat_addYear) · [`YearShift.tauHat_eq_contrastVar`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.YearShift.tauHat_eq_contrastVar) · [`YearShift.blup_shift_sub`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.YearShift.blup_shift_sub) · [`YearShift.tauHatBS_addYear_tendsto`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.YearShift.tauHatBS_addYear_tendsto) · [`YearShift.tendsto_sum_abs_glsWeight_oneRho`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.YearShift.tendsto_sum_abs_glsWeight_oneRho) · [check](notes/year_effect_immune.js) |
| 144 | E | The error a fitted rate states about itself is on average at most the best rule's, any design, target and law, for unbiased moments with `K̂ ≻ 0`; with a fit on the same data the gap is exactly `E B² + 2E[AB] + E ΔᵀK̂Δ`. Fails for a truncated `τ̂²` without level differences and for a blend whose average is refitted under correlation → 133, 126 | proved | [`Core.integral_stated_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.integral_stated_le) · [`Core.Target.integral_sq_plugIn_sub_stated`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.Target.integral_sq_plugIn_sub_stated) |
| 145 | D | Fay–Herriot's / Paule–Mandel's `τ̂²` is on average at least as large on unbiased estimated noise variances as on the true ones, for every data set; the sign can reverse for skewed claims with variances from the same cells (simulated) | proved | [`Core.le_integral_tau2`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.le_integral_tau2) · [`Core.card_sub_le_integral_quad_residK`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.card_sub_le_integral_quad_residK) |
| 147 | F | The average of two rates beats both iff their errors differ by at most half their mean squared disagreement; if the better one is unknown, its regret is at most half that of the wrong choice. It does not follow from the two being close | proved | [`integral_sq_average_le_min_iff`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.integral_sq_average_le_min_iff) · [`half_worst_excess_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.half_worst_excess_le) · [`integral_sq_select_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.integral_sq_select_le) |
| 148 | E | A truly zero covariance parameter never pays against the *best* fit without it (first order, zero fourth cumulants, every target); an ordinary fit of the small model can still lose → 111 | proved | [`Core.g3_submodel_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.g3_submodel_le) |
| 149 | D | No rule that sees only the error of the estimated covariances finds the right damping for the rates: two worlds with the same loss, best `θ = 1` in one, `θ = 4/5` better in the other → 132 | proved | [`Damping.no_theta_from_table_loss`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Damping.no_theta_from_table_loss) · [`Damping.bestTheta_common_error`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Damping.bestTheta_common_error) |
| 150 | E | Shrinking a cohort's noise variance: never hurts if the pool is exactly right, but no fixed weight below one on the own estimate is safe: its average cost can be any multiple of the own estimate's → 51, 95 | proved | [`NoiseMisstated.exists_integral_price_lt_shrink`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.NoiseMisstated.exists_integral_price_lt_shrink) · [`NoiseMisstated.price_shrink_le_of_equal`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.NoiseMisstated.price_shrink_le_of_equal) |
| 152 | E | BLUP on a wrong table against any given rule: at most `(a + A)²/(4aA)` times the best error, any design and target, when true variances lie within `[a, A]` of the working ones; so it is no worse than any rule that is that far from the best → 45, 133 | proved | [`Core.predMse_blup_working_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.predMse_blup_working_le) · [`Core.predMse_blup_working_le_of_gap`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.predMse_blup_working_le_of_gap) |
| 153 | F | Choosing between two rules by the sign of an unbiased estimate of the difference of their errors costs on average at most half its standard deviation; by any score, at most the difference of the scoring errors → 125, 60 | proved | [`integral_two_le_sd`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.integral_two_le_sd) · [`integral_loss_le_of_score_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.integral_loss_le_of_score_le) |
| 155 | E | Shrinking a cohort's noise variance has bounded regret against the own estimate iff the factor by which it may change that estimate is bounded (one cohort, known mean and `τ²`); and a border, first order for the rate, for when shrinking to a given pool pays → 150, 51 | proved | [`NoiseMisstated.bounded_pull_iff`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.NoiseMisstated.bounded_pull_iff) · [`NoiseMisstated.shrink_lt_iff_data`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.NoiseMisstated.shrink_lt_iff_data) |
| 156 | E | The weight error of any fit lies between `a²` and `A²` times one quadratic form in its mismatch at the best rule, any design and target; sufficient for a comparison of two fits, seldom decisive when variances differ, and the form alone ranks nothing → 102, 152 | proved | [`Core.excess_le_sq_mul_mismatch`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.excess_le_sq_mul_mismatch) · [`Core.sq_mul_mismatch_le_excess`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.sq_mul_mismatch_le_excess) |
| 157 | F | One factor chosen by an unbiased error estimate loses to own experience and to the reference at most a stated amount, in every data set; as a fixed *factor* of the reference no such guarantee exists → 135, 153 | proved | [`SafetyMultiplier.truncated_regret_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.SafetyMultiplier.truncated_regret_le) · [`SafetyMultiplier.integral_truncated_regret_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.SafetyMultiplier.integral_truncated_regret_le) · [`SafetyMultiplier.mse_eq_sq_level_of_exact_at_reference`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.SafetyMultiplier.mse_eq_sq_level_of_exact_at_reference) |
| 158 | E | How far too large the stated error can be with a `τ̂²` cut at zero or, separately, a refitted average; never too small on average when stated with moments independent of the weights (another portfolio, not other years of the same cohorts) → 144 | proved | [`Core.integral_stated_truncated_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.integral_stated_truncated_le) · [`Core.integral_stated_refitted_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.integral_stated_refitted_le) · [`Core.integral_crossfitted_ge`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.integral_crossfitted_ge) |
| 159 | E | Finding 137 for two crossed factors and *every* target with weights `≥ 0` (cell, row, total), any set of cells; with three crossed factors false, already for one cell (loss 0.1 % in the example) → 137 | proved | [`Crossed.predMse_blup_crossed_le_tariff`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Crossed.predMse_blup_crossed_le_tariff) · [`Core.lt_predMse_three_factors`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.lt_predMse_three_factors) |
| 160 | B | The loop "Poisson or Tweedie GLM (`1 ≤ p < 2`) with offset, then credibility", variance ratio fixed, is alternating minimization of one GLM: any full-rank tariff has at most one fixed point, and the loop converges to it from any start if it exists → 139, 151 | proved | [`TariffLoop.loopFixedPow_unique`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.TariffLoop.loopFixedPow_unique) · [`TariffLoop.tendsto_loop`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.TariffLoop.tendsto_loop) · [`TariffLoop.tendsto_loop_oneWay`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.TariffLoop.tendsto_loop_oneWay) |
| 161 | E | Average estimated from the same data, any number of level variances misjudged separately: the *portfolio's* error in volume (noise) weights is never above the volume-weighted average's if no level is overstated by more than twice as much as the noise is (left-out levels do no harm, invented ones do); a *single cohort* has no safe margin that holds for all portfolios, but its own margin can be computed → 136, 137, 152 | proved | [`Core.sum_predMse_blup_le_volume_average`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.sum_predMse_blup_le_volume_average) · [`Core.portLoss_ruleMat_sub`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.portLoss_ruleMat_sub) · [`Core.exists_lt_predMse_two_levels`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.exists_lt_predMse_two_levels) |
| 162 | F | The fitted portfolio factor's price has a ceiling that does not grow with the levels: with a reference and a noise estimate from the same data, for independent cohorts, volume weights and noise `σ²/wⱼ` on average at most a number of cohorts' noise that only the noise's kurtosis and the years set (16 for normal data and five years; crude), whatever the levels, the volumes and the number of cohorts → 157 | proved | [`SafetyMultiplier.integral_loss_factor_le_of_indep`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.SafetyMultiplier.integral_loss_factor_le_of_indep) · [`SafetyMultiplier.integral_loss_factor_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.SafetyMultiplier.integral_loss_factor_le) · [`SafetyMultiplier.loss_factor_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.SafetyMultiplier.loss_factor_le) |
| 163 | E | When shrinking noise variances pays, pool and weight from the same data: a border in means of observable numbers if the estimates' relative variances are known (pool fitted), a bound on what a fitted weight can lose to either extreme (for the variances; crude), no border in the noise variances alone (the sign turns twice with `τ²`), and under normal noise an unbiased error estimate for the whole fit, too noisy for one small portfolio → 150, 155 | proved | [`NoiseMisstated.shrink_pool_lt_iff_data`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.NoiseMisstated.shrink_pool_lt_iff_data) · [`NoiseMisstated.integral_fitted_variances_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.NoiseMisstated.integral_fitted_variances_le) · [`NoiseMisstated.shrink_sign_changes`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.NoiseMisstated.shrink_sign_changes) · [`ErrorEstimate.integral_sq_error_eq`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.ErrorEstimate.integral_sq_error_eq) |
| 191 | E | When pulling a noise variance towards the pool lowers the error of the *rate* (known mean and `τ²`): no condition on `τ²`, volumes, years and spread suffices for every claims law, even if the pool is exactly right, and two years per cohort need not show which side one is on; if the own estimate is independent of the own mean, any pull is safe once the pool is within a factor set by the own estimate's lower semivariance; for every claims law, full pooling within a factor `H` costs at most `(H − 1)²/(4H)` of the best linear rule's error → 150, 155, 163 | proved | [`NoiseMisstated.integral_price_pull_le_of_band`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.NoiseMisstated.integral_price_pull_le_of_band) · [`NoiseMisstated.price_le_of_within`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.NoiseMisstated.price_le_of_within) · [`NoiseMisstated.exact_pool_unbounded`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.NoiseMisstated.exact_pool_unbounded) · [`NoiseMisstated.same_data_opposite_sign`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.NoiseMisstated.same_data_opposite_sign) · [`NoiseMisstated.covariance_mean_sq_sigHat`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.NoiseMisstated.covariance_mean_sq_sigHat) |
| 192 | E | When claim counts grow with the cohort's level (known mean and `τ²`, pool exactly right): whether a *small* trust in the own noise variance beats full pooling is decided by the skewness of the level against that of the claims, in closed form; the claims' side wins for every level no more skewed than a gamma law, a more skewed level can reverse it. Nothing is said about larger trust → 150, 191 | proved | [`NoiseMisstated.pull_near_pool`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.NoiseMisstated.pull_near_pool) · [`NoiseMisstated.skewBalance_pos`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.NoiseMisstated.skewBalance_pos) · [`NoiseMisstated.skewBalance_neg_iff`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.NoiseMisstated.skewBalance_neg_iff) · [`NoiseMisstated.slope_proportional`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.NoiseMisstated.slope_proportional) · [`ShrinkPoisson.full_pooling_not_best`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.ShrinkPoisson.full_pooling_not_best) |
| 193 | E | Setting of 192, a fixed pull such as half or the own variance alone, pool exactly right: a condition in the same moments exists under which it beats full pooling (nearly all the noise variance from rare claims of about one, very large, size), and Poisson claims can meet it; but no condition in these moments decides every case, for half or none: two cohorts with equal moments give opposite answers. The condition is a limit, without a usable threshold → 191, 192 | proved | [`NoiseMisstated.pull_beats_pool_of_large`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.NoiseMisstated.pull_beats_pool_of_large) · [`NoiseMisstated.TwoWorlds.same_moments_opposite_sign`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.NoiseMisstated.TwoWorlds.same_moments_opposite_sign) · [`ShrinkPoisson.exists_claims_pull_beats`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.ShrinkPoisson.exists_claims_pull_beats) · [`NoiseMisstated.sqrt_pullErr_proportional_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.NoiseMisstated.sqrt_pullErr_proportional_le) |
| 202 | E | Pulling noise variances in the whole fit, with `τ̂²`, average and pool from the same claims, many uncorrelated cohorts: full pooling reaches the best linear rule for any claims law if noise per unit of volume is the same on average at every volume, and keeps 191's ceiling (12.5 % at a factor 2) if it differs. For a fixed pull the answer with known `τ²` can turn round: with rare large years it wins there and loses in the whole fit with one MINQUE step, whose `τ̂²` falls to zero, but not with eq. (39)'s → 191, 192, 193, 111 | proved | [`WholeFit.pooled_fit_best`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.WholeFit.pooled_fit_best) · [`WholeFit.pooled_fit_ceiling`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.WholeFit.pooled_fit_ceiling) · [`WholeFit.pull_reverses`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.WholeFit.pull_reverses) · [S253](studies/runs/whole-fit-tails.js) |
| 164 | F | Credibility with its own fitted `k̂`: with Bühlmann–Straub's `τ̂²`, or one step of MINQUE from it, no guarantee exists (one small cohort far out among large ones makes the price as large as one likes, any noise law); with the Fay–Herriot `τ̂²`, or anything larger, the total error is less than four times own experience's for all volumes, levels and noise laws, if the noise is not overestimated on average. For any `τ̂²` the loss to own experience is at most the levels' own weighted square. Caps for any number of cohorts; they never show a gain → 157, 162 | proved | [`SpreadPrice.rateAt_loss_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.SpreadPrice.rateAt_loss_le) · [`SpreadPrice.exists_blendRate_error_gt`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.SpreadPrice.exists_blendRate_error_gt) · [`SpreadPrice.integral_rate_le_any`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.SpreadPrice.integral_rate_le_any) · [`SpreadPrice.adjustment_le_spread`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.SpreadPrice.adjustment_le_spread) · [`SpreadPrice.integral_error_le_and_adjustment_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.SpreadPrice.integral_error_le_and_adjustment_le) |
| 165 | F | The same under normal noise: fitting the Fay–Herriot `τ̂²` costs between 0 and 4 cohorts' noise beyond a part the data show, so the total error is at most `2J + 1` where own experience has `J` (average fitted, `ν = J − 1`), and with `σ²` known a stated portfolio error exists that is on average not too small and at most 4 too large, levels given, `τ̂²` cut at zero; useful only when the true error is well above 4 → 144, 158, 164 | proved | [`SpreadPrice.IsFamily.integral_loss_eq`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.SpreadPrice.IsFamily.integral_loss_eq) · [`SpreadPrice.IsFamily.stated_error`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.SpreadPrice.IsFamily.stated_error) · [`SpreadPrice.integral_rate_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.SpreadPrice.integral_rate_le) · [`SpreadPrice.integral_rate_add_pull_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.SpreadPrice.integral_rate_add_pull_le) |
| 166 | E | Three or more crossed factors, one cell against the known tariff: no range of wrong variances is safe, however narrow; but with the noise right and each true variance between the working one and twice it, the loss is at most 1/8 of the tariff's error, for any number of factors, and with many factors 1/8 is approached (Lean for (a): exactly three factors) → 152, 159 | proved | [`Core.exists_lt_predMse_three_factors`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.exists_lt_predMse_three_factors) · [`Core.predMse_shared_le_tariff`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.predMse_shared_le_tariff) · [`Core.exists_lt_predMse_many_factors`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.exists_lt_predMse_many_factors) |
| 167 | F | Choosing `k` by the unbiased score costs at most a constant times `√J` cohorts' noise against the best `k` for the portfolio, the average and own experience included: independent cohorts, one noise variance per unit of volume, any claims law with a bounded fourth moment, average and noise variance from the same data. The constant is set by the kurtosis; as a number it helps only from about 530 cohorts. Caps a loss, shows no gain → 153, 157, 162, 164 | proved | [`KPrice.integral_volScore_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.KPrice.integral_volScore_le) · [`KPrice.integral_tariffScore_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.KPrice.integral_tariffScore_le) |
| 199 | F | Can the price of a score-chosen `k` (167) be capped by a constant times the root of the best `k`'s own total error, plus a constant, as Kneip (1994) has for light tails? No, not with a bound on the kurtosis alone: with all cohorts at a given tariff the best `k` loses nothing, yet the score's choice loses at least a constant times `log J` cohorts' noise in a portfolio built for it (blocks of very different volumes, a different claims law per block). Small in size; it settles the form of the bound, not a practical danger → 167 | proved | [`KPrice.exists_log_price`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.KPrice.exists_log_price) |
| 168 | F | Floors. Choosing *one* `k` costs at least of order `√J` cohorts' noise under normal noise (in some portfolio, known `σ²`, given tariff), so 167's order cannot be beaten by such a rule. Over all claims laws together no rule that sees only the cohorts' own means has a smaller guaranteed price than own experience: `J`, or `J − 1` with a fitted average → 162, 164, 167 | proved | [`KPrice.exists_normal_floor`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.KPrice.exists_normal_floor) · [`KPrice.exists_floor`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.KPrice.exists_floor) · [`KPrice.exists_tariff_price_ge`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.KPrice.exists_tariff_price_ge) · [`KPrice.exists_average_price_ge`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.KPrice.exists_average_price_ge) |
| 169 | F | The mean total error has one valley in `k` for all levels when the largest volume is at most four times the smallest; for every larger ratio some portfolio has two (given tariff). About the mean error: one data set's score can have two valleys below four too, so search the whole curve → 167, 168 | proved | [`OneValley.error_le_max`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.OneValley.error_le_max) · [`OneValley.exists_two_valleys`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.OneValley.exists_two_valleys) |
| 170 | F | Own noise variances per cohort break Fay–Herriot's factor 4 for the total (from 11 cohorts with noise ±1, 7 with normal noise); each cohort is still moved at most `√(J − 1)` of its working standard errors. Scaling all adjustments to a budget, own experience's estimated error, restores the factor 4 for any fit, claims law and correlation. Caps a loss, shows no gain → 164, 165 | proved | [`SpreadPrice.integral_pullBack_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.SpreadPrice.integral_pullBack_le) · [`SpreadPrice.pullBack_loss_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.SpreadPrice.pullBack_loss_le) · [`SpreadPrice.sq_adjustment_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.SpreadPrice.sq_adjustment_le) · [`SpreadPrice.rateAt_le_of_isRoot`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.SpreadPrice.rateAt_le_of_isRoot) |
| 171 | F | One cohort: with the Fay–Herriot `τ̂²` it can be moved `√(J − 1) − 1` of its standard errors, all the way to the average. Moving no cohort more than `c` standard errors keeps each within `(1 + c)²` of its own experience's error, for any fit and claims law, and costs only when its own noise exceeds the limit. `c` is a choice, not an estimate → 164, 170 | proved | [`SpreadPrice.integral_clamp_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.SpreadPrice.integral_clamp_le) · [`SpreadPrice.clamp_sq_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.SpreadPrice.clamp_sq_le) · [`SpreadPrice.rateAt_le_of_isRoot`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.SpreadPrice.rateAt_le_of_isRoot) |
| 172 | F | Finding 165's bound `2J + 1` is false for some skewed laws with independent cohorts and very unequal volumes (excess at least of order `log J`, first seen at 56 cohorts); and under normal noise a modified stated error is safe on average with `σ²` estimated: the pull averaged over smaller noise estimates (that identity in Lean, the rest by hand) → 164, 165 | partly | [`SpreadPrice.integral_mul_average`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.SpreadPrice.integral_mul_average) |
| 173 | F | A gain the data can show: from the volumes, the own means and the cohorts' own noise estimates, a number that exceeds credibility's mean gain over own experience with at most a stated probability, for any claims law, one noise variance per unit of volume, `k` fixed beforehand. Says yes from about 100 cohorts for a cautious `k`, 300 to 1000 or more for the right one (computed). With a bound on the kurtosis also for the gain in this one portfolio and against the average → 164, 165, 167, 174 | proved | [`GainShown.vol_gain_shown_own`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.GainShown.vol_gain_shown_own) · [`GainShown.vol_gain_shown`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.GainShown.vol_gain_shown) · [`GainShown.lower_limit`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.GainShown.lower_limit) · [`GainShown.vol_gain_shown_kurt`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.GainShown.vol_gain_shown_kurt) · [`GainShown.vol_realised_shown`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.GainShown.vol_realised_shown) · [`GainShown.vol_average_shown`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.GainShown.vol_average_shown) · [`GainShown.gain_smaller`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.GainShown.gain_smaller) · [example](notes/gain_shown.py) |
| 174 | F | What no data can show when the claims law is free: that a rule beat own experience in this portfolio, or that credibility beats the average; and from the own means no honest bound on the mean gain exceeds the gain if all seen differences were real. For a rare claim of kurtosis `B²` at least `(B² − 1)ln(1/α)` cohorts are needed → 168, 173 | proved | [`GainShown.realised_never`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.GainShown.realised_never) · [`GainShown.average_never`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.GainShown.average_never) · [`GainShown.ceiling`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.GainShown.ceiling) · [`GainShown.realised_floor_card`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.GainShown.realised_floor_card) · [`GainShown.exists_world`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.GainShown.exists_world) |
| 175 | F | 167 repaired for own noise variances: `k` chosen by the score with each cohort's own noise estimate costs at most `2√(72 + 8κ)·√(V·v_max)` plus a few `v_max` against the best `k`, any volumes, levels and claims law with four moments; from independent years of equal volume `κ = 2T/(T − 1)` for every law. Caps a loss; below own experience's error only from about 500 cohorts with normal noise, 2000 or more with rare claims → 167, 170 | proved | [`KPrice.integral_ownScore_years_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.KPrice.integral_ownScore_years_le) · [`KPrice.integral_ownScore_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.KPrice.integral_ownScore_le) · [`KPrice.integral_loss_own_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.KPrice.integral_loss_own_le) · [`KPrice.years_sq`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.KPrice.years_sq) |
| 176 | F | A rule that reads two or more separate years has a smaller guaranteed price than own experience for every claims law with a variance: at most 0.93 of it for one cohort with a given tariff and known variance of its mean (largest seen 0.83), and the same for any sum of cohorts. The worst regret falls, not every cohort's error; shows no gain → 168 | proved | [`KPrice.years_guard`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.KPrice.years_guard) · [`KPrice.years_guard_sum`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.KPrice.years_guard_sum) |
| 177 | F | An added year shock common to all cohorts, independent of the rest, adds the same to every rule's mean loss when the average is fitted, so the bounds on the price of choosing `k` (167, 175) stand, if the noise estimates are free of the shock; with a shock each year the usual own estimates are not right on average, a pooled two-way one is (residual ones keep the bound all the same: 182). With a given tariff the price is at least `Jτ²/(1 + τ)`. Equal correlation with unequal volumes, shocks that multiply and unproportional year volumes bring order `J` back (by hand, computed) → 167, 170, 171, 175 | partly | [`KPrice.ownScore_shock_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.KPrice.ownScore_shock_le) · [`KPrice.volScore_shock_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.KPrice.volScore_shock_le) · [`KPrice.shock_loss`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.KPrice.shock_loss) · [`KPrice.tariff_shock_ge`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.KPrice.tariff_shock_ge) |
| 178 | F | Choosing `k` by the score with own noise estimates costs at most `C·√(V·v_max) + 6v_max` against the best `k` for every claims law with a variance, no fourth moment; `C` is 17 to 19 with volumes 1 to 5 and grows like the root of the log of the volumes' spread; `6√J + 2` cohorts' noise at equal volumes. Caps a loss; below own experience's error from 36 to 380 cohorts, for rare claims too → 167, 175 | proved | [`KPrice.integral_ownScore_years_law_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.KPrice.integral_ownScore_years_law_le) · [`KPrice.integral_ownScore_law_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.KPrice.integral_ownScore_law_le) · [`KPrice.integral_ownScore_law_equal_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.KPrice.integral_ownScore_law_equal_le) · [`KPrice.integral_loss_law_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.KPrice.integral_loss_law_le) |
| 179 | F | A lower limit for the mean gain of credibility with `k` fitted on the same data, for any claims law, from separate years: says yes from about 1000 cohorts at equal volumes, 10,000 at volumes 1 to 5 (computed). For the gain a fixed `k` equal to the chosen one would have, choosing costs nothing in the sign and a larger `t` in the size → 173, 178, 180 | proved | [`GainShown.procedure_shown_five`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.GainShown.procedure_shown_five) · [`GainShown.procedure_shown_equal`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.GainShown.procedure_shown_equal) · [`GainShown.procedure_shown`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.GainShown.procedure_shown) · [`GainShown.vol_gain_shown_five`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.GainShown.vol_gain_shown_five) · [`GainShown.gain_shown_all`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.GainShown.gain_shown_all) · [`GainShown.first_stop`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.GainShown.first_stop) · [example](notes/gain_chosen.py) |
| 180 | F | From the own means only no honest law-free test can show a mean gain for a rule with bounded adjustments, such as credibility with a fitted `k`; for a fixed common `c` 173's bound is the best possible if the cohorts are only known to be uncorrelated, and with independence `√ln(1/α)` cannot be beaten → 173, 174, 179 | proved | [`GainShown.procedure_never`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.GainShown.procedure_never) · [`GainShown.shifted_lt_joint`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.GainShown.shifted_lt_joint) · [`GainShown.shifted_lt`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.GainShown.shifted_lt) · [`GainShown.gain_pos_of_yes`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.GainShown.gain_pos_of_yes) |
| 181 | F | A year shock that multiplies the claims: with one constant added so that the rates pay for the same total, `k` chosen by the score costs at most the price without a shock plus `2√2·φ·√(AV)` against own experience, given any shock; the balanced mean gain at a fixed `k` is on average not lowered by the shock; 173's test holds with its middle term over `(1 − g)²`. Order `√J` does not come back. A new shock each year is computed only → 173, 177, 178 | proved | [`KPrice.balanced_price_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.KPrice.balanced_price_le) · [`KPrice.mean_abs_shock_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.KPrice.mean_abs_shock_le) · [`KPrice.balanced_gain_mean_ge`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.KPrice.balanced_gain_mean_ge) · [`KPrice.balanced_gain_shown`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.KPrice.balanced_gain_shown) |
| 182 | F | Own noise estimates under a year shock common to all cohorts: none is right on average for each cohort (proved), but residuals after each year's volume-weighted average keep the cap of 178, raised by 18 times the noisiest cohort's noise, whatever the shocks, any claims law with a variance; equal year volumes. Without a shock unequal years allow a kurtosis-free estimate iff no year holds more than half the volume (by hand) → 175, 177, 178 | proved | [`KPrice.twoWay_price_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.KPrice.twoWay_price_le) · [`KPrice.twoWay_shock_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.KPrice.twoWay_shock_le) · [`KPrice.exists_twoWay_bound`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.KPrice.exists_twoWay_bound) · [`KPrice.no_own_estimate`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.KPrice.no_own_estimate) · [`KPrice.sum_twoWay`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.KPrice.sum_twoWay) |
| 183 | F | The guard of 176 without knowing the noise variance, given tariff: impossible with two years (no rule's guaranteed price is below own experience's); from three independent years on a rule with price at most `0.982v` for every level and every claims law with a variance; sharpened in 188 → 168, 176, 188 | proved | [`KPrice.years_unknown`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.KPrice.years_unknown) · [`KPrice.two_years_never`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.KPrice.two_years_never) · [`KPrice.block_facts`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.KPrice.block_facts) |
| 184 | F | One rule for a realistic portfolio: divide by a fixed-basket year index, noise from separate years, `k` by the score, total kept. With volumes that change by cohort and year, a new multiplying shock every year, own variances and any claims law with a variance its price over own experience is at most of order `√J`; put every cohort in the basket, leaving the cohort out costs more than it saves below about 50 cohorts (computed) → 178, 181, 182 | proved | [`KPrice.index_price_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.KPrice.index_price_le) · [`KPrice.robust_balanced_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.KPrice.robust_balanced_le) · [`KPrice.robust_price_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.KPrice.robust_price_le) · [`KPrice.all_error_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.KPrice.all_error_le) · [`KPrice.exists_unit_vectors`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.KPrice.exists_unit_vectors) |
| 185 | F | Next year's claims can show that last year's credibility table beat own experience, any year shock or drift, any claims law with a known largest amount: from about 500 cohorts for counts, 100 to 200 with three years in a row (computed). Raised rates need no cap; with a lowered rate and none, no honest test exists → 173, 174, 179, 180 | proved | [`GainShown.gain_limit`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.GainShown.gain_limit) · [`GainShown.no_gain_test`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.GainShown.no_gain_test) · [`GainShown.rolling_le_one`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.GainShown.rolling_le_one) · [`GainShown.cap_needed`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.GainShown.cap_needed) |
| 186 | F | The package's default `corrBS/3` has no guarantee against own experience, for any claims law: one small cohort apart from many large ones that agree. The budget of 170 gives one (at most four times own experience's error); in ordinary portfolios no difference seen → 164, 170 | proved | [`SpreadPrice.default_no_guarantee`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.SpreadPrice.default_no_guarantee) · [`SpreadPrice.exists_blendRate_error_gt`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.SpreadPrice.exists_blendRate_error_gt) |
| 187 | F | Next year's level instead of the average one: a drift with mean zero, independent of the data, changes no comparison between rate tables; one that moves cohorts away from the average by a share `λ` costs at most `λ(4R + 2√(2R))` times own experience's error, however far apart they are; a gain shown for the average level need not reach next year → 173, 179, 184, 185 | proved | [`KPrice.next_loss_indep`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.KPrice.next_loss_indep) · [`KPrice.integral_next_loss_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.KPrice.integral_next_loss_le) · [`KPrice.robust_balanced_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.KPrice.robust_balanced_le) |
| 188 | F | The guard of 183 with a larger share `η ≤ 1/2` of its step: price at most `(1 − η/3 + η²T/(12⌊T/3⌋))v` and mean error at most `(1 + η + η²T/(12⌊T/3⌋))v`, any claims law with a variance; also with a tariff fitted on the other cohorts → 183, 176 | proved | [`KPrice.years_unknown`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.KPrice.years_unknown) · [`KPrice.fitted_tariff`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.KPrice.fitted_tariff) · [`KPrice.three_facts`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.KPrice.three_facts) |
| 189 | F | 188 for the volume-weighted mean, years cut into three blocks whose volume shares are within `ε/3` of a third: price at most `v − η(1/3 − ε − η/4)V` for `η ≤ (1 − ε)²/2`, any claims law with a variance; useful to about `ε` = 0.1 → 183, 188 | proved | [`KPrice.weighted_unknown`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.KPrice.weighted_unknown) |
| 190 | F | One guard for any volumes and any number of years from three on: own experience less a weighted list of steps, one for each cut of some or all years into three blocks; the guaranteed price is below own experience's by a number computed from the volumes alone, for any claims law with a variance; a bound for a given tariff carries over to one fitted on other cohorts, for any rule → 183, 188, 189 | proved | [`KPrice.cuts_price`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.KPrice.cuts_price) · [`KPrice.cuts_unknown`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.KPrice.cuts_unknown) · [`KPrice.fitted_tariff`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.KPrice.fitted_tariff) |
| 108 | D | Henderson III / MINQUE: `Cov(θ̂) = H⁻¹ΓH⁻ᵀ`, `Γₖₖ' = 2 tr(QₖCQₖ'C) + Σ QₖQₖ'κ₄`, for any data with four moments; no `β`, no skewness → 38 | proved | [`Cumulants.covariance_henderson`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Cumulants.covariance_henderson) |
| 109 | E | The plug-in's first-order cross term `2E[AB]` for any `K` linear in its parameters, fitted by Henderson III / MINQUE; for the BLUP only `κ₄` enters (no skewness, zero when Gaussian) → 38, 108 | partly | [`Cumulants.crossTerm_henderson`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Cumulants.crossTerm_henderson) · [S164](studies/runs/yearshock-cross.js) |
| 110 | E | The cross term depends on the fit, not only the model: `2E[AB] = 2Σₗ⟨𝒬ₗ, Fₗ⟩` in the estimator matrices; unbiased invariant fits reach every value unless `Fₗ` lies in the model's span; year shocks, unequal volumes: ANOVA forms and MINQUE differ up to 3× → 109 | partly | [`Core.Target.crossTerm_fit_eq`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.Target.crossTerm_fit_eq) · [S165](studies/runs/yearshock-forms.js) |
| 126 | E | Under joint normality the plug-in's cross term `E[AB]` is zero for the best rule on **all the data the fit reads**; for the best rule on cohort means with a fit on the cells it also needs, for correlated cohorts, the same periods and proportional volumes under (M2), constant volumes under a shock. Otherwise nonzero, usually small, either sign → 37, 92, 115, 119, 120 | partly | [`Core.Target.plugIn_mse_of_normal`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.Target.plugIn_mse_of_normal) · [S200](studies/runs/article2-price.py) |
| 127 | E | Balanced BS on normal data: the exact price of the untruncated fit is the first-order price times `(J − 1)/(J − 3)` (infinite for `J ≤ 3`); truncating `τ̂²` at 0 makes it smaller, so the first order over- or understates the fit in use → 38, 57. The same price holds with one correlation or a common shock, `T` counted differently → 128 | numerical | [S200](studies/runs/article2-price.py) |
| 128 | E | Normal data: a fitted rate beats the portfolio average iff its mean squared distance to the best predictor is below the average's (any `K`, any invariant fit). Balanced, untruncated, `J > 3`: iff `τ²/v' > √(2c/(J − 3))`, `v'` the noise variance cohorts do not share; so equal correlation or a common shock changes nothing if the fit removes the shared part → 127, 126 | numerical | [S201](studies/runs/article2-worth.py) |
| 129 | E | Small `τ²`, known noise covariance (or known up to scale), normal data: price/gain of the truncated fit tends to one function of `h = τ²/sd(τ̂²)` for every cohort, volume and correlation, if no direction dominates (`‖P‖²/tr P² → 0`); the fit beats the average iff `h > 0.84`. Skewed claims: true on average (squared distances), false for every cohort. Switching to the average on an estimated `h` never dominates always fitting, which loses at most `½ sd²` → 128, 126, 43 | partly | [`SwitchNormal.existsUnique_switch`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.SwitchNormal.existsUnique_switch) · [`SwitchNormal.hStar_mem`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.SwitchNormal.hStar_mem) · [note](notes/worth-any-k.md) · [S203](studies/runs/worth-limit.py) |
| 207 | E | Skewed claims, many independent cohorts, known noise variances: summed by volume, fitting, testing first and the average have the same limits as for normal data, so 0.84 and "a test at `c` helps only below `c/2`" hold for the portfolio; skewness enters only through `sd(τ̂²)` → 129 | numerical | [proof by hand](notes/switch-skewed.md) · [S262](studies/runs/switch-skewed.py) |
| 208 | E | Always fit, or test first, when the noise variances are estimated from the same skewed claims? One pooled scale: as for known variances, border 0.84. One variance per cohort: no; with normal data and nine years or fewer the average wins at every fixed `h`, with skewed claims for any number of years. Pulled to the pool: not in general either; keeping the total and eq. (39) remove the fixed errors, but rare losses can leave no border → 207, 202, 35 | numerical | [by hand](notes/switch-estimated-noise.md) · [S266](studies/runs/switch-estimated-noise.py) · [S267](studies/runs/switch-pulled-noise.py) |
| 131 | E | Normal data, the whole noise table estimated from `n = T − 1` periods, any `Σ`: the fitted correction has slope `n/(n − J)` times the right one, exactly; an average with the table's weights costs `(J − 1)/(n − J)` more; weighting the spread by the table makes `τ̂²` find differences that do not exist. Many equal independent cohorts: the fit loses to the average for small differences with fewer than 3.4 periods per cohort, and below `z = 1/3` with one, however many cohorts → 129, 128 | numerical | [note](notes/worth-estimated-table.md) · [S207](studies/runs/worth-table.py) |
| 132 | E | Any working table, any noise covariance: the fitted rate beats any average if no difference between cohorts has more than `2τ²/τ̂²` times the variance the working model gives it. So with known variances a table damped at least halfway never loses for independent cohorts; at `θ > 1/2` the border is at most `z = 1 − 1/(2θ)`. The best `θ` is not a function of `J/n`, `z` and the size of the correlations; the app's rule fails for mixed signs; leaving out one period estimates it without bias (normal data) → 131, 129, 20 | partly | [`Core.sumMse_damped_indep_le_of_half`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.sumMse_damped_indep_le_of_half) · [note](notes/worth-damped-table.md) · [S208](studies/runs/worth-damped.py) |
| 133 | E | `k` within a factor two of the right one, noise and level patterns right: the credibility rate is never worse than the tariff (`k̂ ≥ k/2`) nor than own experience (`k̂ ≤ 2k`), for every cohort, total, design and correlation; over all portfolios both bounds are exact. General form: safe for every target iff no contrast has more than `2/λ` times its working variance. One cohort can lose against an average *fitted* with the working weights. The true MSE is at most `κ` times the stated one if no combination of data and target has more than `κ` times its working variance → 132, 20, 95 | proved | [`Core.forall_predMse_tariff_le_iff`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.forall_predMse_tariff_le_iff) · [`Core.forall_predMse_blup_le_own_iff`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.forall_predMse_blup_le_own_iff) · [S210](studies/runs/safe-factor-two.py) |
| 134 | E | Finding 133 model by model. Against the tariff only the levels' pattern must be right, against own experience only the noise's (several level variances may each be off, none understated by more than two). Never worse than the *volume-weighted* average, cohort by cohort. Fails: a group share overstated by more than two, against the tariff; `σ²/τ²` within two, against BF (Mack's `t` is the right `k`) → 133, 76, 103 | proved | [`Core.predMse_blup_le_noise_gls`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.predMse_blup_le_noise_gls) · [`Core.predMse_blup_le_own_of_level`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.predMse_blup_le_own_of_level) · [S211](studies/runs/safe-models.py) |
| 135 | E | A credibility factor fitted on the same portfolio without the cohort itself, any claims law: no worse than the tariff **iff** its root mean square error about the right factor `z*` is at most `z*`, than own experience iff at most `1 − z*`; the tariff's condition is also enough against an average of the other cohorts. Correlated cohorts: the formula misses `cov(ẑ², ε²)` and can have the wrong sign, both ways (one common shock, any two variances); a factor fitted where the shocks cancel (differences between the others) repairs it exactly → 133, 129, 36 | proved | [`FittedZ.mse_blend_le_ref_iff`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.FittedZ.mse_blend_le_ref_iff) · [`FittedZ.exists_shock_lt`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.FittedZ.exists_shock_lt) · [S212](studies/runs/safe-fitted.py) |
| 136 | E | One cohort against the average fitted with the rule's own working weights, independent cohorts, `r = k̂/k`: no worse **iff** `vⱼ(1 − 2r + 2(1 − r)H) ≤ τ² + ρ` (`H` the concentration, `ρ` the variance of the average of the others). So `k̂ ≥ ¾k` is always enough, exactly over all portfolios; below that only noisy cohorts lose. Correlated noise: an exact formula in the weights, but no such border, even `k̂ = 2k` can lose → 133, 134 | proved | [`Core.predMse_blup_le_fitted_average_iff`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.predMse_blup_le_fitted_average_iff) · [`Core.forall_predMse_blup_le_fitted_average_iff`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.forall_predMse_blup_le_fitted_average_iff) · [S213](studies/runs/safe-shapes.py) |
| 137 | E | Several level variances misjudged separately, against the tariff, independent working noise: safe if all of them, true over working, lie within a factor two *of each other* and the noise is not understated by more than twice the smallest of these ratios: any cohort and total with weights `≥ 0` in groups, next year in Kalman. Each within two of the truth is not enough, not even summed over cohorts; nor is `L̂ ⪯ L ⪯ 2L̂` → 133, 134 | proved | [`Model.predMse_blup_groups_le_tariff`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Model.predMse_blup_groups_le_tariff) · [`Core.lt_sumMse_two_levels`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.lt_sumMse_two_levels) · [S213](studies/runs/safe-shapes.py) |
| 138 | D | Tariff and credibility fitted on the same data: Bühlmann–Straub's `τ̂²` on the residuals of a least-squares tariff that contains the constant is too low, by an exact amount, for any design and volumes (equal volumes: `E τ̂² = (τ²(n − q) − (σ²/v)(q − 1))/(n − 1)`, only the number `q` of tariff parameters counts); the leverage correction is exactly unbiased. Without the constant it can be too high → 55 | proved | [`TariffTau2.integral_tau2BS_resid`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.TariffTau2.integral_tau2BS_resid) · [`TariffTau2.integral_tau2Lev`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.TariffTau2.integral_tau2Lev) · [`TariffTau2.integral_tau2BS_resid_noConst`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.TariffTau2.integral_tau2BS_resid_noConst) · [S214](studies/runs/glm-onepass.js) |
| 139 | B | The loop "Poisson GLM with the entity levels as offset, then credibility", variance ratio `κ` fixed: its fixed points are the GLM fitted in the weights `w(1 − z)`, and exactly the maximizers of a negative binomial likelihood with shape `κ`. At most one; there is one iff (one parameter per class) every class has a claim → 55, 138 | proved | [`TariffLoop.loopFixed_iff_weights`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.TariffLoop.loopFixed_iff_weights) · [`TariffLoop.loopFixed_iff_isMax`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.TariffLoop.loopFixed_iff_isMax) · [`TariffLoop.exists_loopFixed_iff`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.TariffLoop.exists_loopFixed_iff) · [S214](studies/runs/glm-onepass.js) |
| 140 | G | Ratios to a known multiplicative tariff: noise correlated `ρ` between two cells carries over as `ρ` times `E[(UU')^(p/2)]/E[Uᵖ]`, at most `ρ`, and `ρ` itself only for cells sharing their level | proved | [`RatioUnits.covariance_ratio_powerVariance`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.RatioUnits.covariance_ratio_powerVariance) · [`RatioUnits.sq_integral_rpow_mul_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.RatioUnits.sq_integral_rpow_mul_le) |
| 141 | E | What a wrong `k` costs as a share of the gain over a simple rate: `(1 − ẑ/z)²` against the average, `(1 − (1 − ẑ)/(1 − z))²` against own experience, averaged over single cohorts, for every cohort, total, design and correlation with known patterns, average estimated; at most `(k/k̂ − 1)²` and `(k̂/k − 1)²`, best possible. In Lean: the shares and bounds and the case of any wrong covariance; by hand: a range for `k` and the plain average under shared noise → 133, 134 | partly | [`Core.exists_share_eq_mean`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.exists_share_eq_mean) · [`Core.forall_predMse_blup_sub_le_average_iff`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.forall_predMse_blup_sub_le_average_iff) · [S224](studies/runs/article10-numbers.py) · [claim sheet and refutation](paper/journal/a10/claims.md) |
| 142 | E | `k` fitted on the same data, the cohort included, normal data, any volumes and known correlation pattern: the same shares, exactly, with the squared standardized contrast inside the mean; Bühlmann–Straub, ML and REML qualify. By hand, not in Lean → 135, 129, 141 | numerical | [S222](studies/runs/article10-same-data.py) · [S224](studies/runs/article10-numbers.py) |
| 111 | E | Which fit minimizes the plug-in's first-order excess: MINQUE at the true `K` when the fourth cumulants vanish; with heavy tails no fit ranks first everywhere (S166) → 108, 109, 110 | partly | [`Core.minque_hendersonEst_g3_min`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.minque_hendersonEst_g3_min) · [S166](studies/runs/yearshock-excess.js) |
| 112 | A | Where the journal article states more than its listed Lean declarations (statement review, 2026-12-13) | remark | [`Core.bestZ_of_equalCov`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.bestZ_of_equalCov) |
| 65 | F | A fit's held-out gain is at most its level-MSE gain times the level share; correlation: `δ²` of it (S107) → 19, 60 | proved | [`CrossFit.heldOut_gain_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.CrossFit.heldOut_gain_le) · [`CrossFit.heldOut_blup_bs`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.CrossFit.heldOut_blup_bs) |
| 125 | F | Choosing among any set of rules on held-out data costs at most twice the noise in the directions the rules differ, `√L(p̂) ≤ √L(p*) + 2\|P(X − m)\|` in every data set; in mean own noise `r s²/(Wn)`, common shock `c\|P1\|²/n`, change `\|P(μ − m)\|²`. Rules with equal volume-weighted means: a common shift never changes the choice → 60, 65 | proved | [`ModelChoice.sqrt_wdist_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.ModelChoice.sqrt_wdist_le), [`ModelChoice.integral_wdist_choice_le_periods`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.ModelChoice.integral_wdist_choice_le_periods), [`ModelChoice.forall_wdist_le_add_const_iff`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.ModelChoice.forall_wdist_le_add_const_iff) |
| 82 | D | The joint blend's `γ̂` is not stable at typical `J` (`sd/mean` above 1 at `J ≤ 20`; S135) → 68 | numerical | [S135](studies/runs/gamma-stability.js) |
| 94 | E | In-sample shock cancellation is false for equal volumes: the common shock never enters the plug-in cross term, negative for every damping `θ` (S146, S147) | partly | [`Core.Target.integral_sq_plugIn`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.Target.integral_sq_plugIn) · [S147](studies/runs/shock-cross-unequal.js) |
| 95 | E | Misstating the noise variance costs the rates asymmetrically; which side is worse depends on `z` → 47 | proved | [`NoiseMisstated.sq_zOf_sub_lt_add`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.NoiseMisstated.sq_zOf_sub_lt_add) |
| 102 | E | The plug-in BLUP of a total: exact excess, exact weight error, and a gate that must use the plug-in weights (S158) | proved | [`Core.totalWeight_eq_blup`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.totalWeight_eq_blup) |

**Cohorts observed over different periods**

| # | Part | Claim | Status | Evidence |
|---|---|---|---|---|
| 8 | A | `K ≻ 0` for any overlap pattern under a per-period condition | proved | [`Unequal.K_posDef`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Unequal.K_posDef) |
| 9 | D | Eq. (39)'s `T − 2` becomes a volume-weighted per-pair count | proved | [`Unequal.den_of_overlap_singleton`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Unequal.den_of_overlap_singleton) |
| 10 | B | Balance survives unequal lengths | proved | [`Unequal.balance`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Unequal.balance) |

**Groups, crossed levels and choosing the cohorts**

| # | Part | Claim | Status | Evidence |
|---|---|---|---|---|
| 13 | D | With group levels, `τ̂²` is biased by the within-group pairs | proved | [`Model.tauHat_unbiasedG`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Model.tauHat_unbiasedG) |
| 42 | D | Crossed ANOVA estimators are biased under correlated noise | proved | [`Model.anovaStat_row_unbiasedMean`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Model.anovaStat_row_unbiasedMean) |
| 44 | D | A 2×2 crossed table cannot estimate its variances | proved | [`CrossedSmall.sq_le_trace_row`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.CrossedSmall.sq_le_trace_row) |
| 6 | B | Equal credibility is not grouping; when merging pays → 43 | partly | [`Merging.merge_iff`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Merging.merge_iff) · [note](notes/merging-cohorts.md) |
| 14 | B | Optimal cohorts are intervals for pooling and a common variance, not in general | partly | [`pool_optimal_contiguous`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.pool_optimal_contiguous) · [note](notes/kmeans-bridge.md) |
| 41 | B | With its own `τ²` per group, optimal groups need not be intervals | partly | [`kmeans_contiguous`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.kmeans_contiguous) · [S61](studies/runs/obp-mean.js) |
| 43 | G | Merging when the gap looks small loses to both fixed rules (normal noise) | proved | [`PreTest.integral_sq_pretest`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.PreTest.integral_sq_pretest) |
| 99 | F | A data-chosen cut gains at least the squared mean absolute deviation; with no groups about `(2/π)(n − 1)` noise units, against 1 (S155) → 43, 60 | proved | [`CutCurse.sq_sum_abs_le_cutGain`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.CutCurse.sq_sum_abs_le_cutGain) |
| 100 | F | Neither soft (Bühlmann–Straub) nor a data-chosen hard cut wins in every world; the cut costs ≥ `0.23(τ² + σ²)` per cohort at normal levels, BS ≈ `σ²` against `≈ 0` for clusters far apart (S156) → 99 | numerical | [S156](studies/runs/soft-vs-cut.js) |
| 101 | F | Step or spread, chosen from the data: a held-out year, a covariance penalty or the Engelman–Hartigan test come within 0.01–0.04 noise units of the oracle; a selection-adjusted hierarchical blend needs no choice (S157) → 100 | partly | [`CutCurse.cutGain_eq_sum_mul`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.CutCurse.cutGain_eq_sum_mul) · [S157](studies/runs/cut-select.js) |

**Monthly data: shocks, season, common factor**

| # | Part | Claim | Status | Evidence |
|---|---|---|---|---|
| 23 | A | A common shock does not shrink with volume; fixed `ρᵢⱼ` makes it | remark | [`Shock.K_apply`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Shock.K_apply) |
| 114 | A | Two cohorts under a shock with loadings: ~~`z > 1` iff the shared noise exceeds the cohort's own (below the singularity)~~ ⊂ 130 ([`Core.one_lt_portMoments_bestZ_iff`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.one_lt_portMoments_bestZ_iff): any `J`, any weights), which needs unequal loadings; equal loadings keep every `z` in `(0, 1)` → 23, 3 | proved | [`TwoCohorts.one_lt_bestZ_iff`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.TwoCohorts.one_lt_bestZ_iff) |
| 24 | A | The season does not drop out of the 12-month predictor | proved | [`Season.blup_eq_iff`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Season.blup_eq_iff) |
| 25 | B | Positive autocorrelation does not keep the weights positive | proved | [`Factor.K_posDef`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Factor.K_posDef) |
| 26 | E | The shock fit absorbs only part of a persistent factor | proved | [`Factor.res_unbiased`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Factor.res_unbiased) |
| 27 | D | Cohort-specific means hide the cohort level from invariant estimators | proved | [`Factor.henderson_factor_unbiased`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Factor.henderson_factor_unbiased) |
| 28 | D | Under a cohort season the covariance is seen only through repeated months | proved | [`Model.hendersonMat_det_eq_zero_of_mod_design`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Model.hendersonMat_det_eq_zero_of_mod_design) |
| 29 | D | With two years, `s²` needs volumes that vary over the calendar | proved | [`Factor.minque_cohortSeason_det_ne_zero`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Factor.minque_cohortSeason_det_ne_zero) |
| 30 | D | Valid fitted tables need `ŝ² > 0` for `K̂ ≻ 0` | proved | [`Factor.K_posDef`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Factor.K_posDef) |
| 31 | B | The factor drops out of relativities only with matching month weights | proved | [`Factor.quadTab_eq`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Factor.quadTab_eq) |
| 34 | D | `K̂ ≻ 0` iff `(Â + Ĉ)_ZZ ≻ 0` needs `Φ ≻ 0` and a common month | proved | [`Factor.tableK_posDef_iff`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Factor.tableK_posDef_iff) |
| 103 | B | The Kalman recursion for a one-dimensional persistent shock (AR(1), random walk) is the closed-form BLP with error `P_N`; weights `k_sΦ(s,T)Π(1 − k_u)`, `≥ 0` when `φ ≥ 0` → 25 | proved | [`Kalman.stateCovMat_eq_ar1`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Kalman.stateCovMat_eq_ar1) |
| 104 | B | With an unknown mean the Kalman form still gives the closed-form predictor (`X = 1`): the known-mean filter run on the data and on the constant 1, leftover weight `1 − Σg_N` on the GLS mean `Σe_t(1)e_t(x)/F_t / Σe_t(1)²/F_t`; no extra hypothesis; its error is `P_N + (1 − Σg_N)²/I` → 103 | proved | [`Kalman.innovMat_mul_K_mul_transpose`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Kalman.innovMat_mul_K_mul_transpose) |
| 105 | B | Per cohort, the blend's error given its level is `z + (1 − z)ξ²` times the average error (second moments); the naive interval covers central cohorts at 96% and cohorts above 1.5 level-sd at 50–56%, bootstrap and conformal fix only the average (S159) → 95 | partly | [`Core.integral_sq_blend_given_level`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.integral_sq_blend_given_level) · [S159](studies/runs/cohort-intervals.js) |
| 106 | G | Under normal noise the best LINEX loading for one cohort is its own bias `(1 − z)(θ − μ)` plus `(a/2)z²D`; with normal levels the average-case premium `blend + (a/2)zD` is the best linear one on average, its excess at a level is `linex₁(a(1 − z)(θ − μ − (a/2)zD))`; a loading that grows with `|x̄ − μ̂|` pays only under skewed levels (S160) → 105 | partly | [`LinexNormal.integral_linex_given_level`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.LinexNormal.integral_linex_given_level) · [S160](studies/runs/cohort-linex.js) |
| 107 | G | Under LINEX loss a linear premium has finite expected loss iff the levels have an exponential moment at `a(1 − w)`: with lognormal or Pareto levels every shrunk premium's is infinite; with gamma levels and Poisson-type noise the Bayes LINEX premium is `blend·g(a zD/μ)`, `g(c) = −log(1 − c)/c`, Bayes risk `aμ(g − 1)` (S161) → 106 | proved | [`LinexMgf.integral_exp_shortfall`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.LinexMgf.integral_exp_shortfall) |
| 115 | G | "Normal noise" is more than zero third and fourth cumulants: only the crossed pool's `Var(D²) = 2(ED²)²` follows from moments to order four; BLUP = `E[Y|x]`, the plug-in's zero cross term, the pre-test result (43), the LINEX formulas (106), interval coverage (105) and `E[1/B*] = ∞` (101) fail for laws with Gaussian moments to order four → 43, 105, 106 | partly | [`Model.variance_sq_muHat_sub`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Model.variance_sq_muHat_sub) |
| 90 | E | A fitted market factor in the pricing BLUP: the local level gains where the market drifts and loses in a cycle; no ranking for every world (counterexample), a fitted trend is a bet → 89 | numerical | [S138](studies/runs/ultimates-persist.js) · [S139](studies/runs/ultimates-market.js) |
| 91 | C | A pattern pooled over cohorts is a common factor in their CL loss ratios (loadings = levels, nested `Γ`, largest in the newest years); the shock fit reads part of it as `Ĉ > 0` with no shock (additive increments; `Ĉ < 0` under the chain-ladder mean, (v)), the BLUP's weights do not see it under equal loadings; a price's MSE carries `m²aᵀΓ^CLa` under the chain-ladder mean (vi); the volume rule `w p` survives a pooled fitted pattern up to one period tilt common to all companies (vii) → 23, 26, 89; the price behind (vii) for any omitted shared term → 124 | partly | [`Factor.crossHat_factor_unbiased`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Factor.crossHat_factor_unbiased) · [`Core.isGreatest_predMse_sub_blup_add_sandwich`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.isGreatest_predMse_sub_blup_add_sandwich) · [S152](studies/runs/pattern-shock-mult.js) |
| 74 | B | With past cells at two loadings the `b'/a` split fails; the rescaled form survives | proved | [`Factor.blupL_ne_smul_add`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Factor.blupL_ne_smul_add) |
| 75 | B | Ignoring the lag loadings costs at most `Σ (w/s²) g²`, `g` the covariance misfit on the naive weights; not bounded by `max |aₚ − 1|` alone | proved | [`Factor.predMseL_naive_sub_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Factor.predMseL_naive_sub_le) |
| 76 | B | BF, chain ladder and Benktander are one blend; the BLUP's CL weight is `Z* = p Cov(V,R)/((1−p) Var R)`, `≤ 1` under uncorrelated noise; a prior bias pulls it to CL | proved | [`Benktander.bestZ_eq`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Benktander.bestZ_eq) |
| 77 | D | On a paid triangle Henderson III given the shape is singular: the newest year's one cell hides `C`, `s²` (and `γλ²`); `Z*` for that year is not identified | proved | [`Factor.hendersonMat_triangle_det_eq_zero`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Factor.hendersonMat_triangle_det_eq_zero) |
| 78 | D | Pooled (`λ` given, `C = cI`, common `s²`, `τ²`), Henderson III on a paid triangle is nonsingular for `N ≥ 2` under level × pattern means; the plug-in `Z*` reads only the triangle | proved | [`Factor.hendersonMat_pool_triangle_det_ne_zero`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Factor.hendersonMat_pool_triangle_det_ne_zero) |
| 79 | D | Pooled MINQUE on a paid triangle is nonsingular for any prior, but never reads the newest cell: `γ` needs the oldest year's loading; Finding 78's conditions alone fail (`λ = (0,1,1)`) | proved | [`Factor.minque_pool_obs_det_ne_zero`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Factor.minque_pool_obs_det_ne_zero) |
| 80 | D | Study S132 (T1 proved, `Factor.benktanderZHatPool_add_mulVec`): Finding 78's rank-one forms against pooled MINQUE: the rank-one estimates' variance grows with the level, MINQUE's does not; in the worlds visited the plug-in `Ẑ` never beats `Z = p`; Lean target T2 (level growth) | numerical | [S132](studies/runs/pooled-minque.js) |
| 81 | E | Study S134: shrinking the pooled plug-in `Ẑ` towards `p` along `Z_k = p + k(Ẑ − p)`: best `k` is mostly 0 or 1 in these worlds (not a law: an unbiased independent `Ẑ` has an interior best `k`); no single `k` serves both `Z* ≈ p` and `Z* ≥ 1`; Lean target T3 (`k_opt`) | numerical | [S134](studies/runs/pooled-zhat-shrink.js) |
| 88 | E | A standard error for every ultimate: calibrated within one segment, too small on a mixed slice and on real paid data (S136) → 97 | partly | [`Benktander.errVar_noise_add`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Benktander.errVar_noise_add) · [S136](studies/runs/ultimate-se.js) |
| 89 | B | Estimated ultimates as pricing data: chain ladder enters with volume `w·p`; BF and Benktander are recodes of it → 76. General form of "loses nothing": [`Core.blup_eq_mulVec_blup_aggregate_forall_iff`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.blup_eq_mulVec_blup_aggregate_forall_iff) → 120 | partly | [`Core.predMse_aggregate_eq_blup_add`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.predMse_aggregate_eq_blup_add) · [S138](studies/runs/ultimates-persist.js) |
| 97 | C | The delta-method covariance of ultimates needs uncorrelated targets across accident years; exact for affine estimators → 88 | proved | [`UltimateSE.cov_err_affine`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.UltimateSE.cov_err_affine) |
| 113 | B | A year's ultimate: the best predictor is Bornhuetter–Ferguson with the credibility estimate of the year's level as prior, Mack's (2000) credible reserve exactly, for any level covariance → 76, 89 | proved | [`UltimatesPricing.blup_trueRatio_eq_bf`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.UltimatesPricing.blup_trueRatio_eq_bf) |

**Several quantities: trend, frequency × severity, layers, tariff**

| # | Part | Claim | Status | Evidence |
|---|---|---|---|---|
| 151 | B | The loop "Tweedie or gamma GLM with entity levels as offset, then credibility" underprices every class of a one-way tariff (each entity in one class) at its fixed point for `p > 1`, balances for `p = 1`, overprices for `p < 1`; a multiplicative tariff's plain total has no sign; for `1 ≤ p < 2` a one-way tariff has exactly one fixed point → 139 | proved | [`TariffLoop.oneWay_premium_le`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.TariffLoop.oneWay_premium_le) · [`TariffLoop.gap_eq`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.TariffLoop.gap_eq) · [`TariffLoop.crossed_overprices`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.TariffLoop.crossed_overprices) · [`TariffLoop.existsUnique_oneWay_fixed`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.TariffLoop.existsUnique_oneWay_fixed) |
| 206 | B | At the limit of the loop of 151 (`1 < p ≤ 2`) the tariff itself is too low: by the factor `1 − (p − 1)τ²` to first order when `τ²` is equal and `κ` right; for one class a bound for any claims law (`p = 2`: at most `τ²/(1 − z)`, sharp). With unequal `τ²` or a wrong `p` the relativities are wrong too and a cell can be too high. The refit in the weights `w(1 − z)` has the right limit for any tariff (known, Ma & Jørgensen) → 139, 151, 160 | numerical | [proofs by hand](notes/tariff-factor-proofs.md) · [S260](studies/runs/tariff-factor.py) |
| 146 | B | A tariff column (trend, factor) is worth its price iff `γ² > Var γ̂`: one border for every cohort, volume and year it touches, credibility included | proved | [`Core.Target.mse_drop_le_mse_keep_iff`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.Target.mse_drop_le_mse_keep_iff) · [`Core.forall_drop_le_iff`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Core.forall_drop_le_iff) |
| 21 | A | A known trend moves no weight; an estimated one moves relativities | proved | [`Unequal.K_detrend`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Unequal.K_detrend) |
| 22 | B | Vector beats separate credibility only as a predictor, not as a blend → 52 | proved | [`CoreVector.blupW_optimal`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.CoreVector.blupW_optimal) |
| 32 | B | Separate equals joint frequency × severity without block diagonality | proved | [`CoreVector.blupW_eq_sepW_of_componentBlockDiag`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.CoreVector.blupW_eq_sepW_of_componentBlockDiag) |
| 33 | B | The bias of the pure premium `φ̂ψ̂` is exact | proved | [`CoreVector.VecEstimates.integral_mul_pred_sub`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.CoreVector.VecEstimates.integral_mul_pred_sub) |
| 71 | B | The MSE of `φ̂ψ̂` needs only the severity's second moments given the counts; against BS on totals it never lost in a Poisson–gamma sweep → 33, 70 | partly | [`FreqSev.mse_purePremium`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.FreqSev.mse_purePremium), [S169](studies/runs/freqsev-sweep324.js) |
| 72 | G | Split frequency × severity never loses to BS on the totals under conjugate frequency, Poisson–gamma and any one-statistic exponential family → 71, 73 | partly | [`FreqSev.integral_sq_sub_eq_add_of_condMean`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.FreqSev.integral_sq_sub_eq_add_of_condMean) · [S121](studies/runs/span-fitted.js) |
| 73 | G | Split loses to BS on totals by at most τ_Y² E[z_Y(φ̂ − E[φ|N])²], any count law; mixed Poisson: ranking only for gamma, Poisson–lognormal counterexample → 72 | partly | [`FreqSev.split_le_totals_add`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.FreqSev.split_le_totals_add) · [S122](studies/runs/freqsev-mixed-poisson.py) |
| 52 | B | Layers: the matrix blend beats split and unsplit (common collective) → 22 | proved | [`Layers.matrix_le_split`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Layers.matrix_le_split) |
| 53 | C | Size bands of one cell are uncorrelated iff the count is equidispersed | proved | [`LayerMoments.covariance_csum`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.LayerMoments.covariance_csum) |
| 54 | C | With a claim stream per band, only shared shocks correlate bands | proved | [`LayerMoments.covariance_csum_streams`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.LayerMoments.covariance_csum_streams) |
| 59 | D | Layer moments are unbiased only with one volume per cell | partly | [`LayerEstimation.Cells.withinS_unbiased`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.LayerEstimation.Cells.withinS_unbiased) · [S93](studies/runs/lgpif-layers.js) |
| 61 | E | At a diagonal truth, fitting cross-layer moments costs the matrix blend | proved | [`Layers.tendsto_plugInPrice`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Layers.tendsto_plugInPrice) |
| 62 | E | Finding 61's cross term: zero for independent bands; layer slices are never diagonal → 61 | proved | [`Layers.integral_matrixPrice_sub_splitPrice`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Layers.integral_matrixPrice_sub_splitPrice) |
| 63 | E | The fitted matrix blend's price in closed form; it beats split once `J − 1 > (P + 1)q/β` → 62 | partly | [`Layers.plugInPrice_moment`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Layers.plugInPrice_moment) · [S105](studies/runs/layer-breakeven.js) |
| 83 | B | Slices of a run-off triangle: the chain ladder is a BS mean over development months; split, per cover or joint, and the break-even `J*` → 63 | numerical | [slices.test.js](app/slices.test.js) |
| 84 | D | Noise shared by a cover's layers: estimate its covariance with Finding 59's per-pair count, or per cover loses up to 35%; on claim-count (coupled) data the within-month noise is 17–180 × too small → 83 | numerical | [slices.test.js](app/slices.test.js) |
| 85 | D | A noise estimate that sees claim noise persisting across development months (app `slices.js`, no Lean) → 84 | numerical | [slices.test.js](app/slices.test.js) |
| 86 | E | The price of the across-month noise fit (app, no Lean) → 85 | numerical | [slices.test.js](app/slices.test.js) |
| 87 | D | A noise shape fitted over maturity for the across-month noise: a power law (app, no Lean) → 86 | numerical | [slices.test.js](app/slices.test.js) |
| 96 | D | Cards whose sums insured differ: pooled `Λ̂` reads the spread of their layer means as level variance; the matrix blend is unit-free (amounts or shares) → 52, 59 | proved | [`VecBlendMoments.bestZ_conj`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.VecBlendMoments.bestZ_conj) |
| 98 | G | A severity family does not help the layer blend's mean when it is an exponential family of known shape (`(N, T)` sufficient); layers matter only for uncertain or heavy tails; a scale family (rank-1/2 `Λ`) gains at most a point at `P = 3` and costs 5–200 × when frequency or tail shape also vary (S153); `P ≥ 6` open → 52, 63, 72 | numerical | [S153](studies/runs/layers-lowrank.js) |
| 66 | B | Where to put a large-loss cap: the count above the cut decides (first-order condition; S112) → 52, 60 | partly | [`Layers.mse_diagonal`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Credibility.Layers.mse_diagonal) · [S112](studies/runs/lgpif-cap.js) |
| 55 | B | Tariff then experience is the joint BLUP; Copas' shrinkage; year spread | proved | [`Matrix.hendersonMME`](https://mikaelandblom-coder.github.io/credible-lean/find/#doc/Matrix.hendersonMME) |

**Terms used below.** *corrBS*: the app's correlated fit (the thesis blend on `K̂`, with blended
cohort variances `σ̃ⱼ²` and one pooled `ρ̂`). *Floor*: the MSE of the best blend with known parameters;
"points of the floor" are percent of it. *Law (a)*: the first-order price of Bühlmann–Straub's fitted
`ẑ = 1 − v̂/S²` in the balanced world (`Cumulants.bsPrice_of_balanced`, S56). *S1, S2, …*: studies in
`studies/LOG.md`. *G1, G3, G7*: items of the app plan, `studies/PLAN.md`. *Bridge 3*: a section of
`Credibility/Models/Hierarchical.lean` (the §2.8 estimators with a shared level).

1. **Positive-definiteness of `K`.** After eq. (20) the thesis says "since
   `K` is a covariance matrix it is positive definite". A covariance matrix
   is only positive *semi*definite; `K` is positive definite here because
   `τ² > 0` and the correlations `ρ` form a positive-semidefinite matrix
   (`Model.K_posDef`).
   *Contained in Finding 8* (2026-12-22): `Model` is `Unequal` with every period observed, and `Model.K_posDef` is proved from it.
   *Credit:* short step (Schur (1911): the entrywise product of positive semidefinite matrices is positive semidefinite, and `τ²I` is added).
2. **At least two cohorts.** With `J = 1` we get `b = 1` and `s² = τ² + σ²`,
   so eq. (26) is `0/0`. The thesis never assumes `J ≥ 2`, but the reduction
   to Bühlmann–Straub (`bs_z`, end of §2.6) needs it.
3. **Credibility above one (sharpened).** The thesis (§2.7) notes that
   `z₁ > 1` can happen and clips it in eq. (34), without saying when. In the
   two-cohort case `z₁ = τ² / (τ² + σ₁² - σ₁σ₂ρ)`, so below the singularity
   `z₁ > 1` exactly when `σ₁ < σ₂ρ` (`TwoCohorts.z1_gt_one_iff`).
   *Proved.* Below the singularity the denominator `τ² + σ₁² - σ₁σ₂ρ` is
   positive, so `z₁ > 1` iff `σ₁² < σ₁σ₂ρ`. The proof never uses `τ² > 0`:
   the condition is independent of the between-cohort variance.
   *Contained in Finding 130* (2026-12-22; its two-cohort form is Finding 114 (i)): any `K ≻ 0`, no correlation or square
   roots; here `K₁₂ = σ₁σ₂ρ`.
   *Credit:* short step (Boor (1992): the best weight between two estimates with correlated errors, negative included, with the portfolio estimate as the second; `studies/literature.md` §10ej).
4. **Weights from credibility factors (new, two cohorts only).** For two
   cohorts the GLS weight is `b₁ = z₁ / (z₁ + z₂)` (`TwoCohorts.b1_eq_z`,
   *proved*), the same form as Bühlmann–Straub's `b_j = z_j / z_*`. This is
   on the defence slides but not in the published thesis. So any binary
   split of a portfolio (two segments of a rating factor) keeps the classical
   weight formula under correlation. It fails for `J ≥ 3`: numerically with
   random `σⱼ`, `ρᵢⱼ` (e.g. `b = (0.536, 0.226, 0.238)` against
   `z/z_* = (0.564, 0.177, 0.259)`), and exactly for `τ² = 1`, one period,
   `σⱼ = 1`, `ρ₁₂ = 1/4`, `ρ₁₃ = ρ₂₃ = 0` (`Model.exists_b_ne_z`, *proved*).
   It also fails for equal correlations `ρᵢⱼ = ρ` when the `σⱼ` differ:
   `ρᵢⱼ = 1/2`, `σ = (1, 1, 2)` (`Model.exists_b_ne_z_equalCorr`, *proved*).
   Both via the converse of Finding 5. For `J ≥ 3` the right condition is
   Finding 5.
   *The formula is contained in Finding 5* (2026-12-22): two cohorts have one covariance, `c = σ₁σ₂ρ`.
5. **Equal covariances (new, any `J`).** If all cohort pairs have the same
   covariance `σ²ᵢⱼρᵢⱼ = c`, then `bⱼ = zⱼ/z_*` and the proposed factor is
   `zⱼ = τ²/(τ² + σ²ⱼⱼ - c)`, i.e. eq. (32) with `σ₁σ₂ρ` replaced by `c`
   (`Model.b_eq_of_equalCov`, `Model.bestZ_of_equalCov`, *proved*). Reason:
   `K = diag(dⱼ) + c·11ᵀ`, and a rank-one term along `u` does not change the
   direction of `K⁻¹u`. Bühlmann–Straub is `c = 0`, two cohorts are
   `c = σ₁σ₂ρ`. Extra hypotheses: `τ² + σ²ⱼⱼ ≠ c` (the singularity of
   Finding 3, now per cohort) and `bⱼ ≠ 1` (`0/0`, as in Finding 2).
   *Converse.* `bⱼ = zⱼ/z_*` for all `j` iff some `λ`
   gives `Σᵢ≠ⱼ (Kᵢⱼ + λ) bᵢ = 0` for every `j` (⇒ in Lean,
   `Core.exists_shift_of_b_eq_z`, with `λ = τ²/z_* − s²`; ⇐ on paper). For
   `J = 3` with all `bⱼ ≠ 0` this forces equal covariances: the three
   conditions are a linear system in the `Kᵢⱼ + λ` with determinant
   `2b₁b₂b₃` (`Model.equalCov_of_b_eq_z`, *proved*). For `J ≥ 4` it does not
   (on paper, not in Lean): with equal `σⱼ`,
   any correlation matrix with equal row sums gives `b = z/z_* = u/J`
   (e.g. `J = 4`, off-diagonal covariances `0.5, -0.1, 0.2, 0.2, -0.1, 0.5`).
   *Credit:* not assessed. Closest work logged: Wen, Wang & Yu (2009).
6. **Equal credibility is not grouping (discussion, no Lean).** Under
   equal covariances (Finding 5), `bⱼ = zⱼ/z_*`, so cohorts with the same `z`
   get the same weight. The collective estimate `μ̂ = Σ bⱼ μ̂ⱼ` then sees them
   only through the sum of their `μ̂ⱼ`: pooling them is lossless for `μ̂`.
   But this is not the grouping that clustering (e.g. arXiv:2611.07110) is
   after. (a) Equal `z` means equal reliability (`σ²ⱼⱼ`), not equal risk:
   cohorts with `μ̂ⱼ = 0.5` and `1.5` keep different premiums
   `zμ̂ⱼ + (1-z)μ̂`. (b) Putting `i`, `j` in one risk group means assuming
   `μᵢ = μⱼ`, so their covariance goes from `0` to `τ²`. That changes `K`,
   every `z` and `μ̂`. Open question: when does merging two cohorts
   lower the total MSE? Probably it depends on the data, not on `zᵢ = zⱼ`.
   Natural setting: two-level (hierarchical) credibility, cohorts nested in
   groups (Bühlmann & Gisler, ch. 6). See `notes/roadmap.md` §3.
   *Partly answered (`notes/merging-cohorts.md`; the pair-alone result is
   proved in `Credibility/Core/Merging.lean`, `merge_iff`).* With
   `d = E(μ₁-μ₂)²` and `V = Var(μ̂₁-μ̂₂) = σ₁² + σ₂² - 2σ₁σ₂ρ`, for a pair
   on its own (§2.7, `μ` estimated) merging lowers the total MSE iff
   `d < Vτ²/(V+τ²)`, i.e. `1/d > 1/V + 1/τ²`. Correlation enters only via
   `V`: `ρ > 0` makes merging harder. Equal `z` plays no role, and under
   the thesis model (`d = 2τ²`) merging never pays. Inside a large
   portfolio (`μ` known) the threshold is lower (equal `σ`, `ρ = 0`:
   merge iff the shared share of level variance `φ > (1+z²)/2`, against
   `1/(2-z)` for the pair alone); it has no simple general form. Deciding the
   merge from the same data (the winner's curse): Finding 43.
7. **Estimation needs `T ≥ 2` and `J ≥ 2`; a typo in eq. (13).** The
   §2.8 estimators (eq. (39)) are unbiased (`Unequal.sigRhoHat_unbiasedMean`,
   `tauHat_unbiasedMean`, `KHat_unbiasedMean`, *proved*), but the thesis never states
   the sample sizes they need. With `T = 1` the denominator of the
   `σ²ᵢⱼρᵢⱼ` estimator is `Sᵢⱼ - wᵢ*wⱼ*/Sᵢⱼ = 0` (`Sᵢⱼ = √(wᵢ₁wⱼ₁)`); with
   `J = 1` the denominator of `τ̂²` is `w** - w** = 0`. Bühlmann–Straub needs
   the same, so this is a gap in the statement, not in the method. On the
   diagonal the estimator is `σ̂ⱼ²/wⱼ*` (eq. (41), `sigRhoHat_self`).
   Unrelated typo: eq. (13) averages the Bühlmann–Straub `σ̂ⱼ²` with `1/T`,
   but there are `J` of them, so it should be `σ̂² = (1/J) Σⱼ σ̂ⱼ²`. Lean
   does not touch eq. (13); `sigRhoHat_self` only uses `σ̂ⱼ²`.
   *Credit:* known (unbiasedness of the pair estimators of eq. (39), equal histories: Poon (2013), Thm 4.5; Poon and Lu (2015), Thm 3.5). The sample sizes and the typo are remarks on the thesis.

8. **Unequal lengths keep `K` positive definite (new).** With
   cohort `j` observed in `Tⱼ ⊆ T` (an open goal at the time; notes in
   `notes/unequal-lengths.md`), `Kᵢⱼ = σ²ᵢⱼρᵢⱼ + τ²δᵢⱼ` still holds with
   `σ²ᵢⱼ` summed over `Tᵢ ∩ Tⱼ`, and `K ≻ 0` for any overlap pattern as soon
   as, for each period `t`, the correlations of the cohorts observed at `t`
   form a PSD block (`Unequal.K_posDef`). That is weaker than `ρ ⪰ 0`: with
   `T₁ = {1}`, `T₂ = {1,2}`, `T₃ = {2}`, `ρ₁₂ = ρ₂₃ = 0.9`, `ρ₁₃ = −0.9`,
   `ρ` is not PSD but `K` is PD. *Proved* (`K_posDef`, `K_posDef_of_posSemidef`).
   *Correction 2026-12-27:* this entry said "new"; see the credit line.
   *Credit:* short step (Schur (1911), block by block over the periods, plus `τ²I`; Oppenheim (1930) for the strict form).
9. **The `T − 2` of eq. (39) becomes a volume-weighted per-pair count
   (new).** With unequal lengths the unbiased denominator of the
   `σ²ᵢⱼρᵢⱼ` estimator is `Sᵢⱼ + nᵢⱼwᵢ*wⱼ*/Sᵢⱼ` (sums over `Tᵢⱼ = Tᵢ ∩ Tⱼ`)
   with `nᵢⱼ = |Tᵢⱼ| − ωᵢ − ωⱼ`, `ωᵢ = Σ_{Tᵢⱼ} wᵢₜ/wᵢ*` the share of cohort
   `i`'s volume inside the overlap. The naive `|Tᵢⱼ| − 2` is biased unless
   `Tᵢ = Tⱼ`. Checked exactly against the data covariance for a random
   3-cohort pattern. One shared period `t` suffices if both cohorts are also
   observed elsewhere: the denominator is then
   `(wᵢ*wⱼ*/Sᵢⱼ)(1 − ωᵢ)(1 − ωⱼ) > 0`, which sharpens the `T ≥ 2` of Finding 7
   (`Unequal.den_of_overlap_singleton`, `sigRhoHat_unbiasedMean`,
   `tauHat_unbiasedMean`, `KHat_unbiasedMean`, *proved*).
   *Corrected 2026-12-29:* "new" in the heading is too strong: about four lines, the proof of Poon's Theorem 4.5 with the sums over the shared periods (`studies/literature.md` §10fb).
   *Corrected again the same day:* it is in print. Andronov (2022, eq. (7), (10)), read in full, has the unbiased divisor for two regressions with any overlap; with the data multiplied by `√w` it is ours. The form in volumes, the condition for a positive divisor and `τ̂²` are not there.
   *Credit:* known (the count: Andronov (2022), eq. (10), after scaling by `√w`; register N6); short step (Poon (2013), Thm 4.5; Poon and Lu (2015); Cai & Zhang (2016) have the factor for equal volumes inside a proof); closest work logged: Schmidt (1977).

10. **Balance survives unequal lengths (new).** In the Bühlmann–Straub case
   (`σⱼₜ = σ/√wⱼₜ`, `ρᵢⱼ = δᵢⱼ`) with cohort `j` observed in `Tⱼ`, the
   proposed factor is `zⱼ = wⱼ*/(wⱼ* + σ²/τ²)` with `wⱼ* = Σ_{t∈Tⱼ} wⱼₜ`,
   `bⱼ = zⱼ/z*`, and `Σⱼ wⱼ*(1 − zⱼ)(μ̂ⱼ − μ̂) = 0` for all data: the
   thesis proof (§2.9) only uses `wⱼ*(1 − zⱼ) = κzⱼ` cohort by cohort.
   Equivalently, `Σⱼ Σ_{t∈Tⱼ} wⱼₜμⱼₜ = Σⱼ Σ_{t∈Tⱼ} wⱼₜμ̂ⱼᵇ`. Also, Finding 5
   for unequal lengths: equal covariances with one disjoint pair force
   `c = 0` (`Unequal.balance`, `balance_total`, `equalCov_eq_zero`,
   `bestZ_of_equalCov`, *proved*).

11. **The results are distribution-free, and `ρ ⪰ 0` is free too.**
   For any probability space and any square-integrable `ηⱼ`, `εⱼₜ` with
   the moments of eq. (15), eqs. (16) and (21) are the actual covariances,
   the weights (23)–(24) are optimal in actual variance, and `zⱼ` of eq.
   (7)/(26) minimises the actual mean squared error of the blend. Such
   random variables exist iff `ρ` is positive semidefinite, so the
   hypothesis Finding 1 adds for `K ≻ 0` is not an extra assumption: it
   holds whenever the model is consistent at all (`Model.Noise.mse_blend`,
   `bestZ_mse_optimal`, `exists_noise_iff`, *proved*).
   *Contained in Finding 12* (2026-12-22): `Model.Noise` results are proved from `Unequal.Noise`.
   *Correction 2026-12-27:* this entry said "new"; it is a short step from Wen and Wu 2011.
   *Credit:* short step (Wen and Wu 2011, Lemma 2.1, after Goldberger: the homogeneous projection for any covariance matrix, which gives the weights without a law). That such variables exist iff `ρ ⪰ 0` is textbook.

12. **Unequal lengths: distribution-free, and the block condition is free.**
   With cohort `j` observed in `Tⱼ` and moments assumed only on observed
   cells, `K` (on `Tⱼ`) is the actual covariance of the `μ̂ⱼ`, the weights
   are optimal in actual variance, and `zⱼ` minimises the actual mean
   squared error. Such random variables exist iff, for every period `t`,
   the correlations of the cohorts observed at `t` are positive
   semidefinite: exactly the hypothesis of Finding 8. So `K ≻ 0` comes for
   free whenever the model is consistent, and correlations of cohorts that
   never share a period are unconstrained (Finding 8's example with
   `ρ₁₃ = −0.9` is realisable) (`Unequal.Noise.mse_blend`,
   `bestZ_mse_optimal`, `Unequal.exists_noise_iff`, *proved*).
   *Correction 2026-12-27:* this entry said "new"; it is a short step from Wen and Wu 2011.
   *Credit:* short step (Wen and Wu 2011, Lemma 2.1, on the observed cells). The block condition for existence is elementary.

13. **With group levels, `τ̂²` is biased by the within-group pairs.**
   Let the cohort levels share `φτ²` within groups and nothing across them
   (`cov(μᵢ, μⱼ) = τ²`, `φτ²` or `0`). Then the thesis estimator (39) has
   `E τ̂² = τ² − φτ²π`, with `π` the share of same-group pairs among pairs of
   distinct cohorts, weighted by `wᵢ*wⱼ*`. It lands between the non-shared
   part `(1−φ)τ²` (one group, `π = 1`) and `τ²` (singleton groups, `π = 0`).
   So the plug-in `K̂` estimates the `K` the within-group weights need
   exactly when there is one group (`φ ≠ 0`). With two or more groups it
   overstates the within-group level variance by `φτ²(1−π)`. Pairs fix it:
   `(μ̂ᵢ − μ̂ⱼ)²` minus its noise estimate is unbiased for `2(1−φ)τ²` within a
   group and `2τ²` across groups, so `φτ²` is identifiable from one pair of
   each kind. The one-group case is the shared level of Bridge 3, where `φ`
   is not identifiable (`tauHat_unbiasedG`, `KHat_unbiasedG_iff`,
   `pairHat_unbiasedG`, `phiTauHat_unbiasedG`, *proved*). Distribution-free:
   `Noise.integral_quad` makes `Unbiased` the actual expectation.
   *Correction 2026-12-28:* this entry said "new". The model is in print and the rest is a line each.
   <!-- novelty: N2 2026-12-28 -->
   *Credit:* short step (Pustejovsky & Tipton 2022 for the model, correlation inside a group; Poon (2013) for the pair estimators, Thm 4.5; `studies/literature.md` §10ev); also near: Jackson, White & Riley (2013).

14. **Optimal cohorts are intervals for pooling, and for the blend with a
   common variance, but not in general (positive halves proved:
   `pool_optimal_contiguous`, `blend_optimal_contiguous`).** Units with fixed levels `xᵢ` and uncorrelated estimates of
   variance `vᵢ` are grouped into at most `k` cohorts, each pooled by inverse
   variance. The exposure-weighted total MSE `Σ wᵢ MSEᵢ` (`wᵢ = 1/vᵢ`, the precision: it is the exposure only when `vᵢ = σ²/exposureᵢ` with one `σ²`) is
   exactly the weighted k-means cost of the levels plus the number of
   cohorts, so by `kmeans_contiguous` the optimal cohorts are intervals of
   the sorted levels, for any `vᵢ`. Common variance is the special case. With
   unequal `vᵢ` this fails for the unweighted MSE (`x = (-1, 0, 0.2, 0.25,
   1.5)`, `v = (16, 1/16, ½, 4, 2)`: optimum `{1,2,4}{3,5}`, with or without
   a cap on `k`) and for a credibility blend towards a known `μ`, weighted or
   not (`x = (-½, 0, ½)`, `μ = 0`, `τ² = ½`, `v = (16, ½, 16)`, at most two
   cohorts: `{1,3}{2}` has MSE 0.680, the best intervals 0.742). The noisy
   middle cohort sits at `μ` and is better served by the collective than by
   a neighbour. With a common variance the blend's optimal cohorts are
   intervals again (`blend_optimal_contiguous`, a swap argument: the loss
   depends on a cohort only through its size `n` and sum `S`, as
   `-f_n S² + z_n²V` with `f_n > 0`). Details: `notes/kmeans-bridge.md`.
   *Correction 2026-12-28:* this entry said "new" for both halves. Pooling as weighted k-means is a short step.
   <!-- novelty: N7 2026-12-28 -->
   *Credit:* short step (pooling half: the risk of a projection estimator, intervals by Fisher (1958)); not found (the blend, register N7); closest work logged: W. D. Fisher (1953), Eubank (1988), van Rijn, Weber & Merz (2026); `studies/literature.md` §10ew.
15. **The best balanced blend: closed form, but a poor way to balance (new;
   `Core.bestBalanced_optimal`, `bestBalanced_cost`,
   `Estimates.bestBalanced_mse_optimal`).** Keep the GLS weights `b` and ask
   for the factors `z` that minimise `Σⱼ φⱼ MSEⱼ` subject to exposure balance
   `Σⱼ uⱼ(μ̂ⱼ − μ̂ⱼᵇ) = 0` (PLAN G7). By `balanced_iff` the balanced blends are
   the line `zⱼ = 1 − c·bⱼ/uⱼ`, and each `MSEⱼ` is the parabola
   `MSEⱼ(zⱼ*) + gⱼ(zⱼ − zⱼ*)²` (`gⱼ = Var(μ̂ⱼ − μ̂)`), so the optimum is a
   one-number weighted least squares: `c* = Σφg(1 − z*)a / Σφga²` with
   `aⱼ = bⱼ/uⱼ`, at a cost `S₀ − S₁²/S₂` over the unconstrained blend (zero iff
   that blend is already balanced). It needs no sign on `b`, so it covers
   correlation, and holds in true MSE for any distribution. But the line
   fixes the *shape* `1 − zⱼ ∝ bⱼ/uⱼ`: big cohorts are forced to `z ≈ 1`, small
   ones far from `zⱼ*` (even `z < 0`). In the 19 worlds of the app's study
   (`studies/runs/vc-balance.js`) it costs up to 96% more error than the floor,
   where shifting all rates by the same amount (Wang–Fuller–Qu 2008) costs at
   most 41%; both cost nothing at `ρ = 0` with equal `σⱼ`. These numbers are
   exact, not simulated: both corrections are linear rules with the true `K`,
   so their MSE is a formula in the second moments (`studies/runs/exact-balance.js`,
   tested in `app/engine.test.js`; the simulation gave 103% and 46%). They
   still depend on the worlds chosen. Balance should be
   restored by a common shift, not by bending `z`: the shift is outside the
   blend class.

16. **The common shift is the best balanced correction only without
   correlation (title too strong, see "Corrected" below) (new; `Core.bestCorrection_optimal`, `commonShift_optimal`,
   `imbalanceCov_of_diag`, `Estimates.commonShift_mse_optimal`).** PLAN G7b
   asked whether shifting every blend by `D/Σuᵢ`, with imbalance
   `D = Σuᵢ(μ̂ᵢ − μ̂ᵢᵇ)`, is the best balanced correction of the form
   `θ̂ⱼ = μ̂ⱼᵇ + cⱼD` (balanced iff `Σuⱼcⱼ = 1`) for the loss `Σⱼ uⱼ MSE(θ̂ⱼ)`, as in
   Wang–Fuller–Qu. As stated it is false. `MSE(θ̂ⱼ) = MSEⱼ + 2cⱼκⱼ + cⱼ²V` with
   `κⱼ = cov(μ̂ⱼᵇ − μⱼ, D)` and `V = Var D`. The best `c` is
   `cⱼ* = (λuⱼ/φⱼ − κⱼ)/V`, and for `φ = u` it is the shift exactly when `κⱼ`
   is the same for all `j`. WFQ get this from `κ = 0`, which holds when the
   base predictor is the BLUP. Our blend is the BLUP for independent
   cohorts (`K` diagonal, `L = τ²I`), and then `κ = 0` (`imbalanceCov_of_diag`);
   in general only under the column condition of Finding 18.
   Counterexample under correlation: three cohorts, `τ² = 1`,
   `v = (0.5, 1, 3)`, `ρ = 0.5`, `u = (3, 2, 1)`, optimal `z`. Then
   `κ = (0.099, 0.183, 0.026)`, `c* = (0.177, 0.121, 0.227)` against `1/6`,
   loss `5.237` against `5.249` for the shift (checked by simulation). So the
   theorem is proved with the hypothesis "`κⱼ` constant". In 2000 random
   worlds (3–7 cohorts, `ρ ≤ 0.95`) the shift was never more than 2.2% worse
   than `c*`, and `c*` needs `κ`, i.e. fitted `K` and `L`. The shift stays the
   app's balance step.
   *Bound (2026-12-02, `Core.commonShift_le_add_blendPrice`,
   `Estimates.commonShift_mse_le_add`, `BalanceShift.lean`).* For any `K`, `L`, factors `z`
   and exposures `u ≥ 0`, the shift loses against every balanced correction at most
   `Σⱼ uⱼ(wⱼ − d*ⱼ)ᵀK(wⱼ − d*ⱼ)`, the blends' price against the BLUP (Finding 18): the BLUP's
   error is uncorrelated with every zero-sum imbalance, so `κⱼ = (wⱼ − d*ⱼ)ᵀKw` and
   `κⱼ² ≤ V·priceⱼ` (Cauchy–Schwarz). The exact excess over `c*` is `Σⱼ uⱼ(κⱼ − κ̄)²/V`
   (`commonShift_le_add` with `k = κ̄`). In the example above: excess `0.012`, bound `0.095`.
   *The 2.2% does not generalize (2026-12-08, `studies/runs/shift-excess.py`).* The relative excess
   `Σⱼ uⱼ(κⱼ − κ̄)²/(V · loss(c*))` has no small world-free bound. With `σⱼ² = 1/uⱼ` and one large cohort,
   `J = 7`, `u = (10, 0.1, …, 0.1)`, `ρ = 0.95`, `τ² = 10`: the shift is 12.8% worse than `c*` (excess 0.73,
   loss 5.71). Hill-climbing with `σⱼ² ∝ 1/uⱼ` and common `ρ`: at most 1.6% (volume spread 10×, `ρ ≤ 0.5`),
   6% (10×, `ρ ≤ 0.95`), 13.5% (100×, `ρ ≤ 0.95`); with `σⱼ` free of `uⱼ` (σ² spread 100×) up to 40%. So the
   shift is near-optimal for moderate correlation and volume spread; the proved bound above is the general
   statement, and a relative bound would need such limits as hypotheses.
   *Prior art, read 2026-12-28 (`literature.md` §10ef, §10eh):* Wang, Fuller & Qu (2008, Theorem 1), first in Wang (2000, thesis, Theorem 4.1): from the BLUP, independent
   areas, the correction with weights `∝ uⱼ/φⱼ` is the unique best among *all* linear unbiased rules that keep the total. A base that is not the BLUP is not treated.
   Bell, Datta & Ghosh (2013, Theorem 2; §10ei) have the same for **any** covariance matrices and several totals: so from the BLUP the shift is best with correlation too (Neuhaus (1995, §5) had it in credibility; §10fi).
   *Corrected 2026-12-28:* "only without correlation" is too strong, and so was "iff the blend is the BLUP" (register, paper's appendix). With correlation the shift is still best wherever the blend is
   the BLUP (two cohorts, equal covariances; Finding 18), and also where `κⱼ` happens to be equal without that. Example [numerical]: four cohorts, `τ² = 1`, noise variances 1, correlation 0.5 between cohorts 1 and 2,
   −0.3 between 3 and 4, 0.1 otherwise, `u = (2, 2, 1, 1)`, best `z`: every `κⱼ` is 0.0925, the shift is best, and the blend's weights differ from the BLUP's by up to 0.09.
   The proved statement (constant `κⱼ`) and article 1 are right as they stand.
   *Credit:* short step (Bell, Datta & Ghosh (2013), Theorem 2, and Neuhaus (1995, 1996): the best estimator that keeps a total, from the best predictor, in 1995 also with an estimated mean; `studies/literature.md` §10fb, §10fd; register N5, N92). For independent levels the full premium keeps the total on the volumes: Bühlmann and Gisler (2005), Theorem 6.7, read (§10fv).

17. **The blend is continuous through the two-cohort singularity
   (Lean: `TwoCohorts.bestZ_mul_one_sub_b1`,
   `Core.abs_bestZ_mul_norm_le`, `Core.abs_bestZ_mul_one_sub_le`).** Finding 3 and the thesis (§2.7,
   eq. (34)) treat the sign flip of `z₁` at `ρ* = (τ² + σ₁²)/(σ₁σ₂)` as a
   breakdown and clip `z₁` to `[0, 1]`. But the gap is
   `μ̂₁ − μ̂ = (1 − b₁)(μ̂₁ − μ̂₂)` and `τ² + σ₁² − s² = Var(μ̂₁ − μ̂) =
   (1 − b₁)²D` with `D = Var(μ̂₁ − μ̂₂) = σ₁² + σ₂² + 2τ² − 2σ₁σ₂ρ > 0`, so
   `z₁(μ̂₁ − μ̂) = (τ²/D)(μ̂₁ − μ̂₂)` and the best blend is
   `μ̂₁ᵇ = (b₁ + τ²/D) μ̂₁ + (b₂ − τ²/D) μ̂₂`, smooth in `ρ` on all of
   `|ρ| < 1`. At `ρ*` the GLS weight `b₁` passes through 1 (so `μ̂ = μ̂₁`)
   and the gap changes sign; `z₁` flips with it. Only at `ρ*` itself the blend
   family degenerates (every `z` gives `μ̂₁`), and the limit from both sides
   is not reached. Example (thesis §2.7.2: `κ₁ = 1`, `κ₂ = 16`, `τ² = 1`):
   `ρ = 0.49`, `0.51` give `z₁ = 25`, `−25` but coefficients on
   `(μ̂₁, μ̂₂)` of `(1.064, −0.064)`, `(1.070, −0.070)`; `ρ = 0.75` gives
   `z₁ = −1`, coefficients `(1.154, −0.154)`. So with the true parameters a
   negative `z₁` is the best blend, not an error; clipping it to 0 charges
   `μ̂`, which past `ρ*` already overshoots `μ̂₁`. In a fitted model an
   extreme `z` still signals a near-singular `K̂`. In Lean:
   `TwoCohorts.bestZ_mul_one_sub_b1`, `z₁(1 − b₁) = τ²/D` away from `ρ*`.
   *Reporting without the singularity (owner, 2026-11-16).* Keep `z` (the
   classical quantity, all results stated in it) and report next to it the
   own-data weight `cⱼ = bⱼ + zⱼ(1 − bⱼ)`, the coefficient of `μ̂ⱼ` in the
   blend. It is bounded for any `J`: `zⱼ(eⱼ − b)` has norm at most
   `τ²/λ_min(K)`, since `zⱼ = (1 − bⱼ)τ²/Var(gap)`, `|1 − bⱼ| ≤ |eⱼ − b|` and
   `Var(gap) = (eⱼ − b)ᵀK(eⱼ − b) ≥ λ_min|eⱼ − b|²` (checked in 20000 random
   worlds, `J = 2..6`: worst ratio 0.91). In Lean, with `xᵀKx ≥ m‖x‖²` for a
   given `m > 0` in place of `λ_min`: `Core.abs_bestZ_mul_norm_le`, and
   `|cⱼ − bⱼ| ≤ τ²/m` as `Core.abs_bestZ_mul_one_sub_le`; with `m = λ_min(K)`
   (Rayleigh bound from the spectral theorem):
   `Core.abs_bestZ_mul_norm_le_eigenvalues`, `Core.abs_bestZ_mul_one_sub_le_eigenvalues`. Example above:
   `c₁ = 1.000, 1.038, 1.064, 1.070, 1.154` at `ρ = 0.25, 0.4, 0.49, 0.51,
   0.75`. For `J = 2` also `ζ₁ = z₁(1 − b₁) = τ²/D`, the factor on
   `μ̂₁ − μ̂₂`; for `J ≥ 3` comparing with the reweighted rest
   `Σᵢ≠ⱼ bᵢμ̂ᵢ/(1 − bⱼ)` moves the singularity to `bⱼ = 1`, so `cⱼ` is the
   general choice. `zⱼ` is singular only at `b = eⱼ` (`K ≻ 0`), which for
   `J ≥ 3` needs all other weights zero. `cⱼ` differs from `zⱼ` in meaning:
   at `ρ = 0` in the example `z₁ = 0.5`, `c₁ = 0.947`. Restrict the blend,
   not `z`, if anything.
   *Credit:* short step for the factor outside `[0, 1]` (Boor (1992), `studies/literature.md` §10ej); known for the own-data weight itself with independent errors (Röver & Friede (2021), §10fd); its bound with correlation is a short step (three lines, register N91).

18. **The blend against the best linear unbiased predictor (new;
   `Core.blupWeight_optimal`, `Core.errVar_eq_blupWeight_add`,
   `Core.exists_blendWeight_eq_blupWeight_iff`,
   `Core.Estimates.blup_mse_optimal`, `Core.Estimates.mse_blend_eq_blup_add`).**
   The thesis optimises `z` inside the family `z μ̂ⱼ + (1 − z) μ̂`. The
   classical benchmark is wider: all `Σᵢ dᵢ μ̂ᵢ` with `Σᵢ dᵢ = 1` (unbiased
   for any common mean), the homogeneous credibility estimator, i.e. the BLUP
   of Goldberger (1962). With `ℓᵢ = cov(μⱼ, μ̂ᵢ)` (row `j` of `L`) its weights
   are `d* = K⁻¹ℓ + (1 − 1ᵀK⁻¹ℓ) b`, and any unbiased weights `d` have
   `MSE(d) = MSE(d*) + (d − d*)ᵀK(d − d*)`. So the blend with weights
   `w = z eⱼ + (1 − z) b` pays exactly `(w − d*)ᵀK(w − d*)`. The blend *is*
   the BLUP iff `Lⱼᵢ − z Kᵢⱼ` is the same for every `i`
   (`Core.blendWeight_eq_blupWeight_iff`). For the thesis's `L = τ²I`: iff
   cohort `j` has the same covariance `c ≠ Kⱼⱼ` with every other cohort
   estimate, and then `z = τ²/(Kⱼⱼ − c)`. That holds always for two cohorts
   (so §2.7 loses nothing), for equal covariances (Finding 5) and for
   independent cohorts (Finding 16 uses this condition). Otherwise the blend is strictly worse. Example (as in
   Finding 16: `τ² = 1`, `v = (0.5, 1, 3)`, `ρ = 0.5`, optimal `z`): MSE of
   the blend `0.4961, 0.8668, 1.5492` against `0.4827, 0.8404, 1.5470` for
   the BLUP, i.e. 2.8%, 3.1%, 0.1% above. The BLUP weights for cohort 1 are
   `(0.974, 0.079, −0.052)` against the blend's `(0.960, 0.032, 0.008)`: it
   uses the other cohorts individually, some with negative weight. With the
   true `K` the price of the blend is small here; whether the BLUP survives
   estimation of `K` (it needs every `K̂ᵢⱼ`, the blend only `b̂` and `ẑ`) is
   a question for the app (PLAN, Pending). All statements are
   distribution-free, in true MSE.
   *Corrected 2026-12-28:* "new" in the heading is too strong. The price identity is classical, and "the blend is the BLUP iff the cohort covaries equally with all others" is two lines from the BLUP: set `d* = K⁻¹τ²eⱼ + (1 − τ²1ᵀK⁻¹eⱼ)b` equal to the blend's weights and multiply by `K`.
   *Credit:* short step (Goldberger (1962); Wen and Wu (2011), Lemma 2.1: the best unbiased predictor for any covariance matrix; Isotalo and Puntanen (2006): when two statistics keep it; in credibility the same square for other classes: Zehnwirth (1985), De Vylder & Ballegeer (1979); closest, for the price in any class closed under mixing: De Vylder (1976), Theorem 1, read in full; `studies/literature.md` §10el, §10ff, §10fg); short step (the common shift loses at most the blend's price, used with Finding 16: three lines from Bell, Datta & Ghosh (2013), Theorem 2; register N5, "not found" until 2026-12-29, §10fb).

19. **What ignoring correlation can cost (new; `Core.linMse_blupWeight_working_le`,
   `Core.linMse_ignoreCorr_le`, `Core.linMse_ignoreCorr_le_of_offDiag`,
   `Core.Estimates.ignoreCorr_mse_le`, `Core.linMse_ignoreCorr_stated`,
   `Core.linMse_ignoreCorr_stated_two_sided`).** Bühlmann–Straub on correlated cohorts
   is the best linear unbiased predictor of a wrong model, `K̃ = diag(τ² + vᵢ)`
   (`Core.blupWeight_diag_eq_blendWeight`: the blend with `z = τ²/(τ² + vⱼ)` and
   inverse-variance weights). With `K = τ²I + V`, `L = τ²I` and `δ` the spectral
   norm of the noise correlation matrix minus `I`
   (`|yᵀVy − Σ vᵢyᵢ²| ≤ δ Σ vᵢyᵢ²`), its mean squared error is at most
   `1/(1 − δ²)` times the smallest, whatever `τ²` and the `vᵢ`. The proof is
   Kantorovich's: the true and working variances of every `Σ dᵢμ̂ᵢ − tμⱼ`
   are within factors `1 ∓ δ`, and Wielandt's inequality turns that into
   `(a + A)²/(4aA)` for the predictor (`linMse_blupWeight_working_le`, any working
   model). If every correlation is at most `r`, `δ ≤ (J − 1)r`; for two cohorts
   the factor is `1/(1 − ρ²)` and nearly attained (`ρ = 0.5`: bound 1.333, worst
   of 20000 random worlds 1.316). Checked in 15689 random worlds with `δ < 1`
   (`J = 2..7`): never violated, worst ratio of excess to bound 0.81. The
   bound is weak for many equicorrelated cohorts (`J = 3`, `ρ = 0.5` gives
   `δ = 1`). Exact cost in the Finding 16 example (`τ² = 1`,
   `v = (0.5, 1, 3)`, `ρ = 0.5`): 14.3%, 9.2%, 0.4% above the minimum, against
   2.8%, 3.1%, 0.1% for the blend restriction (Finding 18). So with true
   parameters the correlation matters more than the blend form; whether
   estimating it pays is the fitted-model question of the studies (S6 in `studies/LOG.md`).
   *Stated MSE (2026-11-29, Stein 1999 §3.2 eq. (4), after Starks & Sparks 1987):* the MSE that
   Bühlmann–Straub states for itself is off by much more than its efficiency. For any weights the
   true MSE lies between `1 − δ₋` and `1 + δ₊` times the stated one
   (`Core.linMse_noiseWorking_stated`; `|true − stated| ≤ δ·stated`), first order, against the
   second-order efficiency loss above. Finding 16 example: true MSEs 34%, 36%, 35% above the stated ones (corrected 2026-12-25: said "stated MSEs too low" by these; they are 25–26 % too low),
   efficiency loss 14.3%, 9.2%, 0.4%. For practice: on correlated cohorts the classical premiums
   are nearly as good, but their quoted precision is not.
   *The bound is contained in Finding 20* (2026-12-22): `linMse_ignoreCorr_le_two_sided` with `δ₋ = δ₊ = δ` gives `4/(4(1 − δ)(1 + δ))`. The
   stated-MSE part stands on its own.

20. **Equal correlations: the sharp price of ignoring or damping them (new;
   `Core.linMse_damped_le`, `Core.linMse_ignoreCorr_le_two_sided`,
   `Core.linMse_damped_equicorr_le`, `Core.linMse_ignoreCorr_equicorr_le`,
   `Core.Estimates.damped_mse_le`).** *Prior art (2026-11-29):* the bound `(a + A)²/(4aA)` with the two
   extreme variance ratios is Stein (1999, §3.2, Thm 1, after Cleveland 1971) for known means; new here are
   the estimated-mean (BLUP/blend) version, `a`, `A` from the noise correlations alone, and sharpness within
   credibility models (literature §10ae).
   Question (owner): the proof of Finding 19 only uses directions `(d̃* + uh, 1)`
   with `Σ hᵢ = 0`, so is the large eigenvalue `1 + (J − 1)r` of an equicorrelated
   noise correlation needed, or does `δ = r` (bound `1/(1 − r²)`) suffice? **No**:
   the correlation acts on `√vᵢ hᵢ`, which need not sum to zero, and as `τ² → 0`
   nothing else dampens it. Counterexample: `J = 3`, `r = 0.5`, `τ² = 0.001`,
   `v = (1, 1000, 30)`: ratio 1.561 > 4/3. What does hold, and is sharp: Kantorovich
   with the two eigenvalues separately, `a = 1 − δ₋`, `A = 1 + δ₊`, giving
   `(2 + δ₊ − δ₋)²/(4(1 − δ₋)(1 + δ₊))`; for equal correlations `δ₋ = r`,
   `δ₊ = (J − 1)r`, so `(2 + (J − 2)r)²/(4(1 − r)(1 + (J − 1)r))`, finite for every
   `r < 1` (`J = 3`, `r = 0.5`: 1.5625; `J = 2`: `1/(1 − r²)` again). Numerically the
   worst case over `τ²`, `v`, `j` equals this bound to four digits (`J = 2..7`,
   `r` up to 0.9; attained as `τ² → 0`). A working model that damps the noise
   correlations by `θ ∈ [0, 1]` (`shrinkOffDiag`) has `a = (1 − δ₋)/(1 − θδ₋)`,
   `A = (1 + δ₊)/(1 + θδ₊)`; checked on 80000 random cases (equicorrelated and
   general correlation matrices), never violated, attained. Halfway damping at
   `J = 3`, `r = 0.5` cuts the worst case from 56% to 12.5%.
   *Corrected 2026-12-28:* "new here are the estimated-mean version, `a`, `A` from the noise correlations alone" is too strong: with weights `d₀` summing to one, the BLUP is `d₀ᵀx` plus the best linear predictor of the rest from the contrasts, which have mean zero, so Stein's theorem applies as it stands.
   *Credit:* short step (Stein (1999), §3.2, after Cleveland (1971): the bound, known means; `studies/literature.md` §10eq).

21. **A known trend moves no weight, but an estimated one moves relativities (new;
   `Unequal.K_detrend`, `Unequal.bestZ_detrend`, `Unequal.Noise.relativity_detrend`).**
   Planning claim (`notes/time-trends.md` §1 step 2): "relativities `μ̂ⱼ/μ̂` do not
   depend on `g`, so `ĝ` only moves the overall level, never the ranking or `z`".
   True for the world's `g` when the data are restated with that same `g`
   (constant CV): `K̃ = (1+g)^(2n) K`, so `a`, `b`, `z` are unchanged and every
   estimate is `(1+g)^n` times the untrended one. **False for an estimate
   `ĝ ≠ g`**: the leftover factor `((1+g)/(1+ĝ))^t` varies with the year, so it
   reweights old against recent data within each cohort. Counterexample: two
   cohorts, two years, equal `σ`, `ρ = 0`, data `(2, 1)` and `(1, 2)`; restated
   with `r = 1+ĝ`, `μ̂₁/μ̂₂ = (2r+1)/(r+2)`: 1 at `ĝ = 0`, 1.032 at `ĝ = 10%`.
   What survives for any `ĝ`: `a`, `b`, `z` do not depend on it (`bestZ_detrend`
   holds for every `g`), and the target year never matters. `ĝ` is a pure level
   shift only when all cohorts' data have the same time profile.

22. **Vector credibility beats separate credibility only as a predictor, not as a blend
   (new; `CoreVector.blupW_optimal`, `CoreVector.errVar_eq_blupW_add`,
   `CoreVector.trace_linMse_blupW_le_separate`).** Planning target
   (`notes/time-trends.md` §2): "the vector blend's MSE ≤ the separate blends' (each is a
   restricted linear predictor), via `bestZ_optimal` restricted to diagonal `Z`". The route
   fails: separate blends use their own portfolio estimate per component (scalar GLS on
   `K_F`, `K_Y`), not the matrix GLS `μ̂` of the vector blend, so they are not a diagonal-`Z`
   vector blend. They coincide only if `K` has no covariance between components, and in the
   compound model `K = L + N` that forces `Λ` diagonal, where the two are equal anyway. **The
   statement is false with correlated cohorts.** Counterexample: three cohorts, independent
   levels `L = I ⊗ Λ`, `Λ = [[2, 1], [1, 4]]` (frequency, severity), compound noise
   (no frequency–severity covariance) correlated across cohorts,
   `N_F = [[5, 2, 1], [2, 1, 1], [1, 1, 5]]`, `N_Y = [[2, 1, 2], [1, 1, 1], [2, 1, 3]]`,
   `K = L + N`, cohort 2. Summed MSE: vector blend (matrix GLS, `Z*`)
   `819884/414757 ≈ 1.9768`, separate blends (scalar GLS and best `z` per component)
   `649/329 ≈ 1.9726`: the frequency MSE is `0.9768` against `0.9726`. What is true is the
   classical statement one level up: the matrix best linear unbiased predictor
   `A* = K⁻¹LEⱼ + W(I − UᵀK⁻¹LEⱼ)` beats every unbiased linear predictor in the Loewner
   order, so both blends (here `2455/1351 ≈ 1.8172`), and the matrix blend loses exactly
   `(A − A*)ᵀK(A − A*)` against it (the matrix Finding 18). Numerically (random search, not
   proved): with independent cohorts or two cohorts the vector blend never lost (there it is
   the predictor, as in Finding 18), so the gap needs correlated cohorts and three or more
   of them; with `L = I ⊗ Λ` it is small. As Bühlmann (1974) found for one risk, restricted
   predictors are not ordered: don't claim an order between the vector and separate blends.
   With one collective shared by the components the order holds (Finding 52).
   *Credit:* not assessed. Closest read: Bühlmann (1974), whose single-statistic predictors have no order.
   Closest since: Jeong (2024), the best linear premium for several coverages with one correlation (`studies/literature.md` §10fq).

23. **A common period shock does not shrink with volume; the thesis's fixed `ρᵢⱼ` makes it
   shrink (new; modelling remark, no Lean statement affected).** Eq. (16) gives
   `cov(μᵢₜ, μⱼₜ) = σᵢₜσⱼₜρᵢⱼ` with `ρᵢⱼ` fixed over periods, and §2.8 (eqs. (37)–(41)) takes
   `σⱼₜ² = σⱼ²/wⱼₜ`. Then the covariance between cohorts falls like `1/√(wᵢₜwⱼₜ)`: doubling
   both volumes halves it. The motivating shock (travel demand, thesis §2.2) hits a cohort's
   rate whatever its size, so its covariance should not fall. The natural model is a shock
   plus process noise, `cov(μᵢₜ, μⱼₛ) = δₜₛ(Cᵢⱼ + δᵢⱼ sᵢ²/wᵢₜ) + τ²δᵢⱼ`, with `C ⪰ 0` (rank one,
   `λᵢλⱼ`, for one shock with loadings); its correlation *rises* with volume. It equals eq. (16)
   only if the correlation may depend on the period, `ρᵢⱼₜ = Cᵢⱼ/(σᵢₜσⱼₜ)`, with
   `σⱼₜ² = Cⱼⱼ + sⱼ²/wⱼₜ`. Counterexample (no fixed `ρ` fits): two cohorts, two periods,
   `C = 11ᵀ`, `s = 1`, `w₁ = (1, 4)`, `w₂ = (1, 1)`: `σ₁ₜ² = (2, 1.25)`, `σ₂ₜ² = (2, 2)`,
   implied `ρ₁₂ₜ = (0.5, 0.632)`; and `σ₁₁²/σ₁₂² = 1.6`, not the `w₁₂/w₁₁ = 4` of §2.8.
   What is unaffected: every result stated for a general positive definite `K` (Core), and
   the Lean model, whose `σⱼₜ` are free numbers (only `ρᵢⱼ` is period-free). What changes:
   the §2.8 estimators assume `σⱼ²/wⱼₜ` with a fixed `ρ`, so with growing or shifting volumes
   they misweight the cross products. Equivalent if each cohort's volume is constant over
   time. The shock model is a new `obsCov` table: its `K`, positive definiteness
   (`C ⪰ 0` plus a positive diagonal) and unbiased estimators of `C` and `s²` are the work;
   the expectation layer (`Ecov`, `Core.UnbiasedMean` for a general table) already applies.
   Econometrics names it a common factor with loadings (`studies/literature.md` §9).
   **In Lean (2026-11-19, `Credibility/Models/Shock.lean`).** For any cohort weights summing to one,
   `Kᵢⱼ = (Σₜ aᵢₜaⱼₜ)Cᵢⱼ + δᵢⱼ(sᵢ²Σₜ aᵢₜ²/wᵢₜ + τ²)` and `K ≻ 0` (`Shock.K_apply`,
   `Shock.K_posDef`); `bestZ` is the Core formula (`Shock.bestZ_eq`). Same-period residual
   cross products estimate `Cᵢⱼ`, `i ≠ j`, without bias (`Shock.crossHat_unbiasedMean`). On the
   diagonal a squared residual mixes `Cⱼⱼ` and `sⱼ²`; two weightings of the squared residuals
   separate them by Cramer's rule (`Shock.CdiagHat_unbiasedMean`, `Shock.s2Hat_unbiasedMean`) when a
   2×2 determinant is nonzero. That needs volume variation: with a constant volume no
   estimator is unbiased for `sⱼ²` (`Shock.not_unbiased_s2_of_const`), and with `T = 2` the
   residuals of a cohort are proportional, so the determinant is `0` for any weightings.
   With exposure weights and weightings `1` and `w`, the determinant is negative once
   `T ≥ 3` and the volumes vary (`Shock.det_expo_neg`, 2026-11-20): `Δⱼwⱼ*² = -F`, and
   `2F = Σᵢₖ (wᵢ-wₖ)²/(wᵢwₖ)((W-wᵢ-wₖ)² + Q-wᵢ²-wₖ²)` is a sum of nonnegative terms
   (`two_mul_detGap_eq`, `detGap_pos`); comparing pair by pair fails, the identity does not.
   Moment layer (`Credibility/Moments/ShockMoments.lean`): for any random cells with this table, `K` is
   the actual covariance, `zⱼ` minimises the true MSE and `E K̂ = K` (`Shock.Cells.toEstimates`,
   `Shock.Cells.bestZ_mse_optimal`, `Shock.Cells.integral_KHat`).
   **The blend needs only `Σⱼⱼ` (2026-12-22).** `K̂` uses the diagonal only through
   `Σⱼⱼ = (Σₜaⱼₜ²)Cⱼⱼ + sⱼ²Σₜaⱼₜ²/wⱼₜ`, which a constant volume identifies although `sⱼ²` is not:
   `(Σₜaⱼₜ²)Σₜrⱼₜ²/Σₜdⱼⱼₜ` is unbiased for it (`Shock.errVar_unbiasedMean_of_const`), so `τ̂²` and
   `K̂`, unbiased for any entrywise unbiased `Σ̂` (`Shock.tauHat_unbiasedMean`,
   `Shock.KHat_unbiasedMean`), need only `T ≥ 2` there, like (M2). One common shock covariance
   `Cᵢⱼ = c mᵢⱼ` (`i ≠ j`) is pooled by `Shock.pooledShock_unbiasedMean`.
   **Two periods: a limit of own residuals, not of the data (2026-12-22, by hand; `studies/runs/article2-check.py`).** With `T = 2`
   and unequal volumes a cohort's own residuals do not separate `Cⱼⱼ` from `sⱼ²`, but another cohort `i` seen in both periods does:
   `E[(μⱼ₁ − μ̂ᵢ)² − (μⱼ₂ − μ̂ᵢ)²] = sⱼ²(1/wⱼ₁ − 1/wⱼ₂) − 2Cᵢⱼ(aᵢ₁ − aᵢ₂)`, and `Cᵢⱼ` is estimable. At a constant volume nothing does.

24. **The season does not drop out of the 12-month predictor, even with whole years (new;
   `notes/card-data.md` Step 2).** Expected at first: for a 12-month target and cohorts observed
   in whole years, an estimated additive season (one fixed effect per calendar month) leaves
   the predictor unchanged. False. The seasonal predictor equals the one-mean predictor iff the
   one-mean `d*` already puts weight `cₘ` (here `1`) on each month (`Season.blup_eq_iff`, from
   `Core.blup_eq_blup_iff_of_nested`). Counterexample (`Season.blup_ne_of_volume`): one cohort,
   two years of two months, independent noise with twice the volume in the first month,
   `K = diag(1, 2, 1, 2)`, `ℓ = 0`: the one-mean `d* = (2/3, 1/3, 2/3, 1/3)` puts `4/3` on the
   first month. With a real season `β` it is biased by `Σₘ (Sₘ(d*) - cₘ)βₘ = (β₁ - β₂)/3`
   (`Core.Target.integral_bias`). What holds: the season drops out when the months are
   interchangeable, some relabelling of the cells maps any month onto any other and leaves `K`
   and `ℓ` unchanged (`Season.blup_eq_of_interchangeable`); seasonal volume, an AR(1) factor
   that favours recent months, or a cohort entering mid-year all break that. So with a season,
   fit it (or a known index, `Unequal.a_eq_of_volume`); the one-mean predictor leans on the
   high-volume months.

25. **Positive autocorrelation does not keep the weights positive (new; `notes/card-data.md`
   Step 3).** Common factor model `cov(Xᵢₜ, Xⱼₛ) = λᵢλⱼΓₜₛ + δₜₛCᵢⱼ + δₜₛδᵢⱼsᵢ²/wᵢₜ + τ²δᵢⱼ`
   (`Credibility/Models/Factor.lean`, `K ≻ 0` for any observed cells: `Factor.K_posDef`). Expected:
   per-month weights can be negative under an AR(1) factor. True, and already with positive
   autocorrelation and a balanced panel (`Factor.blup_neg_of_ar1`): two cohorts observed in
   months `0, 1`, AR(1) `Γₜₛ = φ^|t-s|` with `φ = 1/2`, loadings `1`, `C = 0`, `s²/w = 1/2`,
   `τ² = 1`, one common mean. The best predictor of cohort 0 in month 2 has weights
   `(11/30, 8/15, -1/30, 2/15)` on `(0,0), (0,1), (1,0), (1,1)` (`Factor.blup_exAR1`). Why:
   cohort 1's change `X₁₁ - X₁₀` tracks the factor's latest value, which persists into month 2,
   without cohort 1's own level. With one cohort the weights stayed positive in our numerical
   checks (AR(1) plus noise, `φ = ±1/2`), so the negative weight comes from borrowing the
   factor from other cohorts. Pinquet (2020) gives nonnegative partial autocorrelations as
   sufficient for nonnegative weights for per-risk AR effects; with a common factor across
   cohorts that condition does not carry over. Practice: negative weights are a feature of the
   best predictor here, not a fitting error; a predictor restricted to nonnegative weights
   (like the thesis blend) gives this up.
   *Credit:* not assessed. Closest read: Pinquet (2020), one series only; closest work logged: Pinquet, Guillén & Bolancé (2001).
   Closest since: Ahn, Jeong and Lu (2021), negative and unordered weights under positive autocorrelation for one series
   (`studies/literature.md` §10fq).

26. **The shock fit absorbs only part of a persistent factor (new; `notes/card-data.md`
   Step 5, literature §10h item 3).** Fitting `Shock` (`Ĉ` from within-card residuals
   `rⱼₜ = Xⱼₜ - Σₛaⱼₛ Xⱼₛ`) to data from the factor model: each residual product picks up
   `λᵢλⱼ(eₜ - aᵢ)ᵀΓ(eₜ - aⱼ)` (`Factor.res_unbiased`), so for `i ≠ j` `Shock.crossHat` is
   unbiased for `Cᵢⱼ + λᵢλⱼΣₜ(eₜ - aᵢ)ᵀΓ(eₜ - aⱼ)/Σₜdᵢⱼₜ` (`Factor.crossHat_factor_unbiased`).
   Expected: biased for `C`. Found: also biased for the lag-0 covariance `C + γλλᵀ`
   whenever the factor persists. Two months, equal weights, AR(1) `γφ^|t-s|`: `Ĉᵢⱼ`
   estimates `Cᵢⱼ + (1 - φ)γλᵢλⱼ` (`Factor.crossHat_ar1_two`). The two ends: `φ = 0` gives
   `C + γλλᵀ` (the factor is a rank-one shock, as in `obsCov_eq_shock_loadings`), and a
   constant factor (`φ = 1`) gives `C` (demeaning removes it). Why: subtracting each cohort's
   own mean removes the part of the factor shared by all its months. Practice: a shock fit
   on data with a persistent demand factor gives a `K̂` that is neither the shock nor the
   lag-0 covariance, and its lagged covariances (`ℓ` for the next year) are `0` where the
   truth has `λλᵀΓ(h)`. Fit the factor (`FactorEstimation`, year-on-year cross-products)
   rather than reading it off the shock. The level estimate is affected too: the
   between-cohort spread gains `ΣⱼxⱼvⱼᵀΓvⱼ`, `vⱼ = λⱼaⱼ - Σᵢxᵢλᵢaᵢ`, which with equal weights
   `aⱼ = α` is `Σⱼxⱼ(λⱼ - λ̄)²·αᵀΓα` (`Factor.between_factor_equal_weights`): unequal loadings
   look like heterogeneity `τ²`, as do per-cohort dynamics (`Σₖxₖ(1 - xₖ)αᵀGₖα`).
   The diagonal (2026-11-21): each `Σₜuⱼₜrⱼₜ²` gains
   `Fⱼ(u) = Σₜuⱼₜ(λⱼ²(eₜ - aⱼ)ᵀΓ(eₜ - aⱼ) + (eₜ - aⱼ)ᵀGⱼ(eₜ - aⱼ))`, so `Ĉⱼⱼ` and `ŝⱼ²` are off by
   the Cramer combinations of `Fⱼ(u)`, `Fⱼ(v)` (`Factor.CdiagHat_factor_unbiased`,
   `s2Hat_factor_unbiased`), and `τ̂²` by the spread's term minus the plugged-in biases of `Σ̂`
   (`Factor.tauHat_factor_unbiased`). A persistent factor is not constant in `t` after
   demeaning, so it leaks into `ŝ²` too (it is told apart from the shock only by the
   volume pattern, which the factor does not follow). With independent months the factor is
   a rank-one shock: `Ĉⱼⱼ` reads `Cⱼⱼ + γλⱼ²`, `ŝⱼ²` stays unbiased (`Factor.CdiagHat_s2Hat_indep`).

27. **Cohort-specific means hide the cohort level from invariant estimators (new; `notes/card-data.md`
   Step 5).** Expected: Henderson III / MINQUE given the shape (`Factor.henderson_factor_unbiased`)
   estimates `τ²` with the other parameters whenever the basis tables are independent and the
   design has full rank. Found: no. The cohort-level table `I ⊗ 11ᵀ` is `DEDᵀ` for the cohort season
   `D` (`Factor.shapeBasis_tau_eq_cohortSeason`), and a table in the span of the design gets weight
   `0` from every form with `QD = 0` (`Model.hendersonMat_det_eq_zero_of_design`), so every
   invariant system is singular (`Factor.hendersonMat_cohortSeason_det_eq_zero`). The right
   condition for MINQUE is independence of the projected tables `RVₖR`
   (`Model.minque_det_ne_zero_iff`); minimal counterexample: one cohort, two months, a common mean,
   tables `I` and `11ᵀ` (`Factor.exists_independent_singular`). Practice: under cohort-specific
   means fit `(A, C, s², g)` without `τ²`; `τ²` is the spread of what the design already
   estimates, so it is not needed for prediction with those fixed effects.

28. **Under a cohort season the covariance is seen only through repeated calendar months (new;
   `notes/card-data.md` Step 5).** Expected: dropping `τ²` (Finding 27) leaves a nonsingular
   Henderson III / MINQUE system for `(A, C, s², g)` given volume variation and `Γ₀ ≠ I`.
   Found: further collapses. Invariant forms see tables only modulo `{YDᵀ}`
   (`Model.hendersonMat_det_eq_zero_of_mod_design`), and under the cohort season the tables that
   see only cohort and calendar month are `DFDᵀ` (`Factor.classTable_eq_cohortSeason`). (a) One
   year of data (one cell per cohort and calendar month): every unbiased quadratic estimator has
   expectation `0`, nothing is estimable (`Factor.unbiasedMean_cohortSeason_eq_zero`). (b) A
   factor shape `Γ₀ = aI + g(mon t, mon s)`, e.g. AR(1) at `φ = 1` (a constant factor, which
   demeaning removes, as in Finding 26) or at `φ = 0` (against `C`, as before), or any shape
   that repeats with the calendar: `A_z - aC_z` is invisible, singular for every invariant form
   (`Factor.hendersonMat_cohortSeason_det_eq_zero_of_shape`). (c) Per-card dynamics `G₀` of that
   form: `gⱼ` against `aCⱼⱼ` (`Factor.hendersonMat_cohortSeason_det_eq_zero_of_shapeG`). Practice:
   fit second moments under a cohort season only with at least two years per cohort, and with
   factor shapes that decay within the year; check the rank of the projected tables
   (`Model.minque_det_ne_zero_iff`) rather than hoping for a general condition. A general
   sufficient condition for nonsingularity: see Finding 29.

29. **With two years, `s²` needs volumes that vary over the calendar, not only across years
   (new; `notes/card-data.md` Step 5).** Expected: under a cohort season, two years, AR(1) with
   `0 < φ < 1` and volume variation make MINQUE for `(A, C, s²)` nonsingular. Found: true with
   the right kind of volume variation. Sufficient (`Factor.minque_cohortSeason_det_ne_zero`, any
   number of cohorts, any prior `W ≻ 0`): one nonzero year-on-year double difference of `Γ₀`
   (for AR(1): `2φ - φ¹¹ - φ¹³ > 0`, `Factor.minque_ar1_two_years_det_ne_zero`), and for every
   cohort `1/wⱼ,₍₀,ₘ₎ + 1/wⱼ,₍₁,ₘ₎` not constant over the calendar month `m`. The second condition
   is needed: if it is constant for one cohort (e.g. its volume changes only from one year to
   the next, or is the same each year in every month), `2Vₛⱼ - hV_Cⱼⱼ` is `YDᵀ + DYᵀ`, within
   each calendar month `diag(x, -x)`, and MINQUE is singular for every prior and every shape
   (`Factor.minque_cohortSeason_det_eq_zero_of_volume`). The reason: with two years the only
   contrasts are the year-on-year differences, which see the process noise only through
   `1/wⱼ,₍₀,ₘ₎ + 1/wⱼ,₍₁,ₘ₎`. With three or more years the diagonal `diag(1/wⱼ)` within a
   calendar month is no longer of the form `u1ᵀ + 1uᵀ` (argued, not formalized). Dropping `τ²`
   costs nothing: the estimators stay unbiased whatever `τ²` (`Factor.henderson_season_unbiased`,
   `Model.unbiasedMean_add_design`). Practice: with two years, check that each cohort's volume
   has a within-year pattern; otherwise report `Cⱼⱼ + sⱼ²h/2` for that cohort.
30. **Valid fitted tables need `ŝ² > 0` for `K̂ ≻ 0`, and are not a factor model (new;
   `studies/PLAN.md`, valid tables).** Expected: the app's constrained tables (`Â ⪰ 0`, `Ĉ ⪰ 0`,
   `ŝ² ≥ 0`) give `K̂ ≻ 0` by `Factor.K_posDef`. Found: that theorem does not apply, for two
   reasons. The projection of `γλλᵀ` onto the positive semidefinite cone need not be rank one,
   and the premium leaves `τ²` out. The general table `Aᵢⱼ Φₜₛ + δₜₛCᵢⱼ + δ sᵢ²/wᵢₜ` is positive
   definite for any `A ⪰ 0`, `Φ ⪰ 0`, `C ⪰ 0` and every `sⱼ² > 0`, without `τ²`
   (`Factor.tableK_posDef`, AR(1): `tableK_ar1_posDef`); `Factor.K_posDef` is now its corollary.
   But the projection only gives `ŝ² ≥ 0`: a cohort whose `Âⱼⱼ`, `Ĉⱼⱼ`, `ŝⱼ²` are all clipped to
   `0` has cells of variance zero and `K̂` is singular (`Factor.tableK_not_posDef`). Practice:
   check `ŝⱼ² > 0` after the projection (the app's Cholesky fails otherwise and gives no premium).

31. **Equal loadings and the same months do not make the factor drop out of relativities; the
   month weights must match (new; `notes/card-data.md` Step 4).** Expected: with equal loadings
   and cohorts observed in the same months the common factor cancels from cohort relativities.
   Found: any linear statistic (or predictor error) `Σ aX` has, under the factor model, the
   factor-free variance plus exactly `gᵀΓg`, `gₜ = Σⱼ λⱼaⱼₜ` (`Factor.quadTab_eq`; true variance:
   `Factor.Cells.variance_lin_eq`). For the relativity `z(μ̂ⱼ - Σᵢ bᵢμ̂ᵢ)` with `μ̂ᵢ = Σₜ αᵢₜXᵢₜ`,
   `gₜ = z(λⱼαⱼₜ - Σᵢ bᵢλᵢαᵢₜ)` (`Factor.quadTab_relCoef`). It vanishes for equal loadings **and the
   same weight profile** `αᵢₜ = αₜ` (`Factor.relCoef_factor_free`), e.g. exposure weights with
   proportional volumes (`Shock.expo_eq_of_proportional`). Same months with different weights do
   not suffice: two months, AR(1) `γφ^|t-s|`, weights `(3/4, 1/4)` against `(1/4, 3/4)` leave
   `γ(1 - φ)/2` (`Factor.extra_profile`), as does a cohort entering in month 2
   (`Factor.extra_entry`); unequal loadings `(1, 2)` leave `Γₜₜ` in one month
   (`Factor.extra_loadings`). Only a factor constant over the window (`φ = 1`) always cancels.
   Practice: rank cards on a common window with common month weights, or keep the factor in the
   fit; ignoring it understates the error (`Factor.quadTab_shock_le`).

32. **Separate equals joint frequency × severity without block diagonality (new;
   `notes/card-data.md` Step 6).** Expected: separate and joint prediction coincide iff there is
   no cross-component covariance. Found: only "if" holds
   (`CoreVector.blupW_eq_sepW_of_componentBlockDiag`; for a factor table per component:
   `FreqSev.blupW_eq_separate`). With the same cohort structure in both components, `K = K_c ⊗ S`,
   `L = L_c ⊗ S`, the best predictor is the separate one whatever the cross-covariance `S`
   (`CoreVector.blupW_kronecker`; Zellner's SUR with identical regressors). So cross-correlated
   residuals are necessary for a gain from joint prediction, not sufficient. With frequency
   weighted by cards and severity by claim counts the cohort structures differ, so the gain is
   expected in practice; measure it rather than infer it from the correlation.
   *Correction 2026-12-27:* this entry said "new"; see the credit line.
   *Credit:* short step (Zellner (1962) and Kruskal (1968): with identical regressors and `K = K_c ⊗ S` equation-by-equation prediction is the joint one, so cross-correlation alone gives no gain; Kruskal as recalled, not read).

33. **The bias of the product of frequency and severity predictions is exact, no delta method
   (new; `notes/card-data.md` Step 6).** Expected: the bias of `φ̂ψ̂` needs a delta-method
   approximation. Found: for unbiased linear predictions it is exactly
   `(AᵀKA)_FY - L₍ⱼF₎₍ⱼY₎`, the covariance of the two predictions minus that of the two levels,
   for every distribution (`CoreVector.VecEstimates.integral_mul_pred_sub`; only
   `E[XY] = EX·EY + cov(X, Y)`). For separate weights with no cross-component covariance it is `0`
   (`FreqSev.prodBias_sepW_eq_zero`); with cross-correlation separate predictions give
   `Σ a_Fᵢ a_Yₖ K₍ᵢF₎₍ₖY₎ - T_FY`, so ignoring a level correlation `T_FY > 0` underprices. The MSE
   of the product needs third and fourth moments (argued, not formalized): it lives in the
   optional distribution layer.

34. **`K̂ ≻ 0` iff `(Â + Ĉ)_ZZ ≻ 0` needs `Φ ≻ 0` and a common month (new; `studies/PLAN.md`,
   valid tables).** Expected: valid tables (`Â, Ĉ ⪰ 0`, `ŝ² ≥ 0`) give `K̂ ≻ 0` iff
   `Â_ZZ + Ĉ_ZZ ≻ 0`, `Z = {j : ŝⱼ² = 0}` (the app's `degenerateTable`). Found: true for distinct
   cells when `Φ ≻ 0` and the cohorts in `Z` share an observed month (`Factor.tableK_posDef_iff`;
   the directions separately: `tableK_posDef_of_zero`, `posDef_zero_of_tableK`), false without
   either. `Φ = 0`, `Â = I`, `Ĉ = 0`, `ŝ² = 0`: `(Â + Ĉ)_ZZ = I` but `K̂ = 0`
   (`Factor.tableK_counter_phi`; any singular `Φ` lets a month contrast escape the factor). Two
   cohorts with `ŝ² = 0` in different months, `Ĉ = (1, -1)(1, -1)ᵀ`, `Φ = I`: `K̂ = I ≻ 0` but `Ĉ` is
   singular (`Factor.tableK_counter_month`). The app meets both conditions (AR(1) with
   `φ̂ ∈ (0.001, 0.999)`, full panel), so its check is exact there (`Factor.tableK_ar1_posDef_iff`,
   with `Factor.ar1_posDef`); with entry and exit it is only
   sufficient.

35. **Under skewed claims, fits with region-specific estimated variances under-price (known in substance; app,
   `studies/PLAN.md` "Plug-in bias").** Expected: the plug-in BLUP on corrBS's `K̂` is unbiased, as
   under symmetric noise (`Core.Target.blup_plugIn_unbiased_of_symmetric`). Found (simulated,
   4000 draws, gamma noise): portfolio mean error −0.37% of the tariff in the default world
   (z ≈ −10), −2.4% with `T = 4` and shape 1; corrBS alike; BS, own, pool and the oracle (true `K`)
   0; all 0 under normal noise. With the pooled `σ̂²` in place of the region-specific `σ̃ⱼ²` the bias
   is gone (−0.06%, z −1.5); with `ρ = 0.6` a second channel through `ρ̂` remains (−0.5%).
   Why: (a) exact, any distribution (proved, `Core.Estimates.integral_randomLin_sub`): for
   square-integrable weights with `d̂ᵀ1 = 1`, `E(d̂ᵀμ̂ − μⱼ) = Σᵢ cov(d̂ᵢ, μ̂ᵢ)`, so the fit is biased
   exactly when its weights covary with the estimates they weight; fixed weights (the oracle) never
   are. (b) exact (proved, `Core.Estimates.integral_portfolio_sub_of_balanced`): an
   exposure-balanced fit (`Σⱼ wⱼ*rateⱼ = Σⱼ wⱼ*μ̂ⱼ` in every draw, `bs_balance`; the G7
   corrections, `Core.Estimates.correct_balanced`) has portfolio bias 0 in every world.
   (c) first order (argued; its ingredient proved): `d̂ = d(θ̂)` with `θ̂` quadratic in the data, so `cov(d̂ᵢ, μ̂ᵢ) ≈ Σₖ ∂ₖdᵢ·cov(θ̂ₖ, μ̂ᵢ)`,
   a third moment (exact for any weights, `Cumulants.covariance_resVar_mean`, 2026-11-23:
   `cov(Σₜcₜrₜ², μ̂) = Σₛ aₛκₛ Σₜ cₜ(δₜₛ − aₛ)²`; for iid cells `κ₃/T`): 0 under symmetry,
   and with right skew (`κ₃ > 0`, every claims world) a region with high draws gets a high mean
   and a high `σ̂ⱼ²` together, so less weight (`∂dᵢ/∂σᵢ² < 0`; in the app mostly through the GLS
   portfolio weights `bᵢ`, i.e. the other regions' terms of `Σᵢ cov`, not the own weight): under-pricing of order
   skewness × `σⱼ/√(T wⱼ*)` × the shrinkage `ζⱼ`. A common `σ̂²` dilutes this by `1/J`. Same
   kind of bias as inverse-variance weighting with estimated variances in meta-analysis: a weight correlated with the
   estimate it weights. There the correlation comes from the effect measure's variance formula containing the estimate
   (Hedges' `d`), under normal data and with no skew (Hamman et al. 2018; Doncaster and Spake 2018;
   `studies/literature.md` §10j, §10bz); the skew channel above is not theirs. The core (two moments) cannot exclude it: it
   promises unbiasedness for known `K` only. Remedies in the app (`blupPool`, the balance switch, on by default;
   `studies/PLAN.md`): without correlation the common shift to exposure balance removes the bias at
   no MSE cost, and the pooled `σ̂²` also removes it but gives up real variance differences; under
   correlation the shift costs about 20% more MSE, and the pooled `σ̂²` leaves the `ρ̂` channel. Adopted 2026-11-27 (owner; S63, app's balance switch):
   shift to the leave-one-year-out cross-fitted portfolio level instead of the exposure-balanced one: unbiased in every
   world studied, and under `ρ = 0.6` 2–46 MSE points cheaper than exposure balance; its bias is the level channel only
   (`Core.Estimates.integral_crossFit_sub`, 0 for weights blind to the levels: `integral_crossFit_sub_eq_zero`). Exposure
   balance stays the fallback when year shares differ by region.
   *2026-11-29 (S92):* the size depends on how much the variance step trusts each σ̂ⱼ² (the factor `ζⱼ` in (c)).
   With the app's new default `ζⱼ` (noise of σ̂ⱼ² from the volumes, `VcKappa`) the bias at `T = 4`, shape 1 is
   a quarter of what it was: corrBS −0.0053 (was −0.0214), BLUP −0.0054 (was −0.0234); the BLUP is then more
   accurate than the pooled BLUP there (MSE 5.63e-3 against 5.87e-3). The statement stands: still biased, still
   removed by balance or a pooled σ̂².
   *2026-12-23 (S82 rerun on today's engine):* the cut is seen only with similar noise variances (volumes varying by year, `ρ = 0`, `T = 5`:
   −94 → −22 bp). With a `σⱼ` spread of 2 there is none: −166 ± 41 → −216 ± 38 bp, at a lower MSE (209 → 158 × 10⁻⁴).
   *Prior art, found 2026-12-25 (`literature.md` §10do):* Wang (2000, thesis with Fuller, ch. 5) has this in small-area
   estimation: with non-symmetric sampling errors, the predictor using each area's own variance is biased, with a
   first-order formula in the third moment, and restricting the predictors to the direct total removes most of the bias
   in simulation. This finding was marked "new"; that is withdrawn. Not seen there: the exact identity (a), exact
   balance (b) in any design, the pooled variance as a remedy, the channel through `ρ̂` (chapters read in part; the
   journal version, Wang & Fuller 2003, read 2026-12-30, §10fj: the same bias and repair, nothing on these points).
   *2026-12-26 (Finding 198), correction to (c):* the sign was argued to first order for any right skew. That is not true in general: a skewed
   three-point law makes the fit over-price by 8.7 %, and so can Poisson counts with very uneven yearly volumes and hardly any difference between cohorts.
   For frequency–severity claims with even yearly volumes and `τ²` known the sign is now proved, at any size.
   *2026-12-28:* the mechanism and its direction are older still, in words: Cochran (1954, p. 117, repeating Yates & Cochran 1938) warns that when large
   responses also vary more, weights from the own variances favour the low ones and the mean is biased (`literature.md` §10ef).
   <!-- novelty: N8 2026-12-25 -->
36. **Clipping `z` to `[0, 1]` is harmless exactly when the best `z` lies in `[0, 1]` (new; PLAN G3;
   Lean: `BlendMoments.errVar_clipZ_le_iff`, `errVar_clipZ_le`, `errVar_clipZ_bestZ`).** The thesis
   clips in eq. (34) without saying what it costs. The error variance is the parabola
   `E(z) = E(z*) + g(z − z*)²`, `g = Var(μ̂ⱼ − μ̂) > 0`, and clipping moves any `z` towards every point
   of `[0, 1]`. So if `z* ∈ [0, 1]`, clipping never increases the error, whatever `z` was; if not, it
   already hurts at `z = z*`, by exactly `g·dist(z*, [0, 1])²`. With two cohorts `z₁* > 1` below the
   singularity iff `σ₁ < σ₂ρ` (Finding 3), and `z₁* < 0` past it (Finding 17): there clipping costs.
   Caveat: this is for a fixed `z` against the true error curve. *Extended 2026-11-28 (G3b):* for an estimated
   `ẑ` independent of the cohort's data (held out, cross-fitted) the same iff holds on average
   (`ClipHeldOut.integral_sq_blend_clip_le_iff`, since `E err(ẑ) = E errVar(ẑ)`). But `z*` is unknown, so the
   condition cannot be checked, and when it fails clipping can cost a lot: two cohorts, unit volumes, `τ² = 4`,
   `σ₁ = 1`, `σ₂ = 3`, `ρ = 0.9` give `z₁* = τ²/(τ² + σ₁² − σ₁σ₂ρ) = 1.74` and an error of 0.771 against 1.000 at
   `z = 1`: clipping costs +30%. For an in-sample `ẑ` the held-out result does not carry over: in S83's extreme
   worlds (ρ 0.8–0.95, σⱼ spread 2–3) clipping hurts beyond 2 SE in 7 worlds where every `z*` is in [0, 1], by
   at most 0.1 points of the floor. (That was the fit's variance step until 2026-11-29; with today's default 1 of 48 worlds, by 0.02: no effect seen.) The app's worlds never put `z*` above 1.01, so they cannot show the large
   cost either. Practice: the costs are lopsided (not clipping a noisy `ẑ > 1` costs ≤ 0.2 points in S83; clipping
   a true `z* > 1` costs `g(z* − 1)²`), so the app does not clip and only warns; to decide from data, score
   "clip" and "keep" on held-out years (`CrossFit.integral_heldOutScore`, unbiased for any rule).

37. **The spread of the means `B` is uncorrelated with `P` and `Qn` only under three conditions (new;
   `studies/LOG.md` S53; Lean: `Cumulants.covariance_statB_eq`, `covariance_statB_eq_zero`,
   `meanCoef_dotProduct_resCoef_eq_zero`, all in `FitStatistics.lean`).** Expected (S53, Lean candidate):
   `cov(B, P) = cov(B, Qn) = 0` when the third cumulants vanish. Found: exactly,
   `cov(B, R) = Σ A_B A_R κ₄` for `R = P` or `Qn` whenever (i) the cell means are constant within
   regions, (ii) there are no third cumulants, and (iii) the region means are uncorrelated with the
   residuals; so `0` needs also (iv) no fourth cumulants. Neither (iii) nor (iv) can be dropped.
   (iv): `J = T = 2`, unit volumes, independent cells with fourth cumulant `κ₄`: `cov(B, P) = κ₄/4`
   (checked by simulation with Exp(1) cells, `κ₄ = 6`: 1.505 against 1.5). (iii) holds for a level
   covariance plus year noise `Dₜ` with `aᵢₜDₜᵢⱼ` constant in `t`: uncorrelated regions with
   `Dₜᵢᵢ = σᵢ²/wᵢₜ`, or `Dₜᵢⱼ = Vᵢⱼ/√(wᵢₜwⱼₜ)` with proportional volumes `wᵢₜ = Wᵢvₜ`, as in every
   world of `studies/runs/price-formula.js` (so S53's numbers stand). With correlated regions and
   non-proportional volumes it fails: `ρ = 0.6`, app world with volumes × (1 + ½((j + t) mod 3)),
   normal cells: corr(P, B) = 0.007, corr(Qn, B) = 0.006 (0 at `ρ = 0`). Why: `P` and `Qn` are
   functions of the residuals, `B` of the region means; normal theory makes them independent only
   when the means and residuals are uncorrelated, and the fourth cumulant links any two quadratic
   forms sharing cells. Consequence for the price formula: the zero is exact in the study's worlds,
   small elsewhere, and under heavy tails the `κ₄` term is the one to add (`covariance_stat` gives it).
   In the balanced world it is exactly `cov(B, P) = κN(J − 1)/(JT)` for noise of fourth cumulant `κN/w²`;
   the levels' cumulant does not enter (`covariance_statB_statP_of_balanced_cumulants`, 2026-11-24).

38. **Estimating the noise variance flips the sign of the noise kurtosis in the plug-in's cross term
   (`studies/literature.md` §10m; Lean: `Cumulants.crossTerm_of_balanced_cumulants`,
   `crossTerm_of_balanced_cumulants_known`, in `FitCrossTerm.lean`).** Expected (Chen, Lahiri &
   Rao 2025, `D` known): the first-order cross term `2E[AB]` of the Bühlmann–Straub plug-in, relative
   to `(1 − z)τ²`, has the level part `−2z(1 − z)γL/J`. Found, balanced world, levels and noise with
   fourth cumulants `κL`, `κN/w²` (`γL = κL/τ⁴`, `γN = κN/σ⁴`), `ẑ = 1 − v̂/S²` linearized:
   - `D` estimated by `v̂`: `2E[AB] = −2(1 − 1/J) z(1 − z)(γL + γN/T)/J`.
   - `D` known: `2(1 − 1/J)(1 − z)/J · (−zγL + (1 − z)γN/T)`, their `2g₄` up to `1 − 1/J` (`κ_e = γN/T`).
   So the level part matches; the noise part changes sign and takes the form of the level part. Why:
   `A = (1 − z)m̄ − uⱼ` (`m` the centred region means, `uⱼ = Lⱼ − zmⱼ` uncorrelated with the data)
   meets `ẑ − z` only through fourth cumulants. Through `S²` the levels enter with `−(1 − z)` and the
   mean noise with `+z`; through `v̂` (only with `D` estimated) the noise enters again with `−z/s` times
   a larger weight, and the sum is negative. Consequence: adding law (a)'s kurtosis terms
   (`bsPrice_of_balanced_cumulants`, `+(1 − 1/J)z(1 − z)(γL + γN/T)/J` relative), the total first-order
   effect of kurtosis on the plug-in's MSE is `−(1 − 1/J)z(1 − z)(γL + γN/T)/J`: heavy tails of either
   kind *lower* it at this order, and law (a) with its kurtosis terms alone has the sign wrong. This
   agrees in sign with the app's simulations (`2E[AB]` −6% under gamma noise). Caveat: proved only for
   equal volumes `wⱼₜ = w` (the one case where `ẑ = 1 − v̂/S²` is the same for every region and the
   result has a closed form), first order in the delta method; no third cumulants enter at this order.
   *Unequal volumes, checked numerically (2026-11-24, `studies/runs/cross-term.js`, not proved):* the same
   first-order term for any `wⱼₜ`, exact from the moment tables (`integral_lin_lin_sumSq` holds for any
   weights), reproduces the closed form to all digits when balanced. With region sizes 16× apart and
   years 1–2×, it is negative in every world and every region, for levels and for noise, and the
   simulated exact `2E[AB]` (100 000 draws, fitBS with truncation) agrees: noise part −1.98% against
   −1.96 ± 0.16% (J = 8, T = 5), −0.58% against −0.61 ± 0.04% (J = 30). The level part's first order
   overstates at small J (−9.0% against −6.6 ± 0.2% at J = 8; −2.5% against −2.3% at J = 30), as a
   delta method should; gamma (skewed) and Laplace (symmetric) shapes of equal kurtosis give nearly
   the same. So the sign and the size carry over to unequal volumes. *Proved for any volumes
   (2026-11-25, `Cumulants.crossTerm_bs_of_cumulants`, with `bsAlpha_hasDerivAt`):* BS's weights depend
   on `(σ̂², τ̂²)` only through `k = σ²/τ²`, so the first-order error is `ε̂·(λ·x̄)`, `ε̂ = σ̂²/σ² − τ̂²/τ²`,
   `λ = dα/d log k`; then `2E[AB] = 2((1/σ² + (J − 1)/(cτ²))T_P − T_B/(cτ²))` with
   `T_P = κN/(J(T − 1)) Σᵢ αᵢλᵢ(1 − hᵢ)/Wᵢ`, `T_B = Σᵢ λᵢ(1 − Wᵢ/W)(κL Wᵢ(αᵢ − δᵢⱼ) + κN hᵢαᵢ/Wᵢ)`,
   `hᵢ = Σₜ aᵢₜ²`. It matches `firstOrder` in the study to all printed digits. The sign is not general
   (Finding 39). The balanced theorems are now its equal-volumes corollaries (2026-11-25).

   *Correction 2026-12-28:* this entry said "new". The term is in print as a special case.
   <!-- novelty: N9 2026-12-28 -->
   *Credit:* short step (Sugasawa & Kubokawa 2017, eq. (3.7), specialized to equal groups, two misprints repaired as we read it; `studies/literature.md` §10ex). Known sampling variances: Chen, Lahiri & Rao (2025).
39. **Heavy-tailed noise can raise the Bühlmann–Straub plug-in's MSE: Finding 38's sign fails when a
   region's volume sits in one year (new; Lean: `Cumulants.crossTerm_bs_pos_example`, with
   `crossTerm_bs_noise_pos_value`, in `FitCrossTerm.lean`; `studies/runs/cross-term.js` for the general
   term).** Expected (Finding 38, numerics with even years): the first-order cross term `2E[AB]` is
   ≤ 0 whenever `κL, κN ≥ 0`. Found: the *level* part is ≤ 0 in every world tried (random volumes,
   J = 2–11, T = 2–11, 300 000 worlds × regions; *proved 2026-11-25 for any volumes*,
   `Cumulants.crossTerm_bs_level_nonpos`: Chebyshev's sum inequality, as `mᵢzᵢ = Wᵢ(1 − Wᵢ/W)zᵢ`
   increases with `zᵢ`), but the *noise* part is not.
   Counterexample (proved): J = T = 2, volumes `(1, 8)` and `(10, 10)`, `τ² = 1`, `σ² = 20`
   (`z = 0.31, 0.5`), `κL = 0`: region 0's noise part is `+0.46(1 − z₀)τ²` per unit `γN`. Realistic
   size (J = 8, T = 5, region sizes ×4 apart, one region with 90% of its volume in one year, `z₀ = 0.5`,
   `γN = 3`): first order +19%, simulated exact `2E[A₀B₀]` **+7.5 ± 0.5%** with Laplace noise (0.0 ± 0.3%
   normal; 400 000 draws); with the year shares even (f = 0.2) it is −3.3% first order, −2.9 ± 0.4%
   simulated. Why: a region whose volume is concentrated in one year (`hᵢ = Σₜaᵢₜ²` near 1) has a mean
   that is nearly one cell, so its noise kurtosis passes in full to `S²`, while the pooled `σ̂²` hardly
   sees it (the residual weight of that cell is `w(1 − a)`, small). The negative channel through `σ̂²`
   then no longer outweighs the positive one through `S²`. With even years inside every region the
   noise part was ≤ 0 except at `z ≈ 0` (J = 2, `z < 0.01`), where the first order means little.
   Exposure-weighted portfolio totals can turn positive too (up to +2% at `z ≥ 0.5`, J = 8, T = 5,
   uneven years). Consequence: the sign of the kurtosis correction to the price of fitting BS depends
   on the volumes; use the general formula (`crossTerm_bs_of_cumulants`), not the balanced one.

   <!-- novelty: N85 2026-12-28 -->
   *Credit:* not found (register N85); closest work logged: Sugasawa & Kubokawa (2017).
40. **The level part of the cross term has no sign for the BLUP on corrBS's K̂ (new; exact check
   `studies/runs/blup-level-sign.py`, search `studies/runs/blup-level-sign.js`; not in Lean).** Expected: like BS
   (`Cumulants.crossTerm_bs_level_nonpos`), the level part of the first-order cross term `2E[AⱼBⱼ]` is ≤ 0
   when `κL ≥ 0`. Formula, for any pooled fit (data only through `P`, `Qn`, `B`): a level `Lₚ` enters only
   `B`, with weight `mₚ = Wₚ(1 − Wₚ/W)`, so the level part is `2κL Σₚ mₚ(dⱼₚ − δₚⱼ)∂dⱼₚ/∂B
   = (κL/c) d/dτ² ‖dⱼ − eⱼ‖²ₘ`. The sign asks whether more `τ̂²` pulls the weights towards the region's own
   mean in the `m`-norm. BS: always (Chebyshev). Found for the BLUP: ≤ 0 in 28 000 random cells
   (J = 2–10, T = 2–9, ρ < 0.95), and with J = 2 in every search, but not in general. Counterexample (exact,
   rational): J = 3, T = 2, σ² = 1, ρ = 0.99, τ² = 1/20, volumes `(0.2², 0.23²)`, `(0.13², 0.14²)`, `(35², 44²)`,
   region 1: `d/dτ² ‖d − e₁‖²ₘ = +0.0125`, level part `+0.12%` of the region's BLUP MSE per unit `γL`.
   Largest found: `+0.38%` (J = 10, T = 3, ρ = 0.9, sizes ≤ 16× apart, one region's volume 5× uneven over
   its years); with ρ ≤ 0.6 at most `+0.015%`, and none with ρ ≤ 0.9 when year shares are within 10×.
   Why: with strong cross-region correlation a large region's mean reveals a small region's noise, so the
   BLUP weight of a small region sits mostly on the large one (weights −0.04, 0.03, 1.02 above), and more
   `τ̂²` need not move it towards `eⱼ`. Consequence: for the BLUP plug-in the level part is negative for
   practical purposes but not a theorem; the per-region sign of BS does not carry over.
   *Where it holds (2026-11-25):* J = 2 always. The weights sum to 1, so `dⱼ − eⱼ = d₂(e₂ − e₁)` with
   `d₂ = (a − c)/(a + b − 2c + 2τ²)`, `a, b` the noise variances of the two means and `c` their covariance,
   and `d/dτ² 2m d₂² = −8m(a − c)²/Var(x̄₁ − x̄₂)³ ≤ 0`. No condition on ρ or the years suffices for J ≥ 3:
   with even year shares it fails at ρ = 0.1 (exact: J = 4, T = 3, per-year volumes
   `0.01², 37.1², 5.03², 5.01²`, τ² = 30, region 1: `+2.5·10⁻⁷` per unit γL), and the size grows with ρ
   (even years: at most `+0.002%` for ρ ≤ 0.5, `+0.2%` at 0.8, `+2.5%` at 0.999 with sizes 10⁶ apart).

   <!-- novelty: N85 2026-12-28 -->
   *Credit:* not found (register N85); closest work logged: Sugasawa & Kubokawa (2017).
41. **With its own `τ²` per group, optimal groups need not be intervals, even with equal volumes (new;
   numerical, `notes/group_variances.py`; not in Lean).** Question from the spatially clustered Fay–Herriot
   model (literature §10p): cohorts with fixed levels `θⱼ` and noise `Dⱼ` are split into groups, and each
   group gets its own collective mean and its own `τ²_g`. Counterexample, `D = 1`, two groups:
   `θ = (−5, −0.2, −0.1, 0, 0.1, 0.2, 5)`. The best grouping is `{−5, 5}{middle}`: oracle MSE 2.021 against
   4.663 for the best intervals, and normal likelihood −log L 10.70 against 13.18. Why: with equal `D` a group costs
   `n·D·s²/(s² + D)`, concave in its spread and at most `nD`. A group can stop shrinking, so it pays at most
   `D` per member and collects the outliers of both tails. Frequency (150 random cases, `n = 7`): 12 with
   heavy-tailed levels, 0–4 otherwise. With own means and **one common `τ²`** the groups are intervals for any volumes (0 of 300).
   For fixed `τ²` the loss is a weighted k-means cost with weights `uⱼ(1 − zⱼ)²`, so `kmeans_contiguous`
   applies (proved: `group_optimal_contiguous`, via `groupLoss_eq`). Consequence: a grouping should use a common `τ²`. But choosing the cut of
   the sorted *estimates* by SURE on the same data is 2–74% worse than one group (S61, `studies/LOG.md`):
   the fit needs a selection-aware criterion first. Details: `notes/group-variances.md`.
   *Credit:* not assessed. Closest work logged: Maranzano, Mattera & Sugasawa (2026).

42. **The analysis-of-variance estimators of crossed-classification credibility are biased when the
   noise is correlated across cells (proved: `Model.anovaStat_row_unbiasedMean`).** Goulet (1998,
   eqs. (67)–(69), from Dannenburg 1995) estimates the crossed variances from volume-weighted sums of
   squares of the cell means minus `(n − 1)ŝ²/U`. Exactly (`sum_mul_sq_sub_noise_eq_pairs`): such a
   statistic is the pool of the pairs `(μ̂ₖ − μ̂ₗ)² − v̂ₖ − v̂ₗ` with weights `uₖuₗ/(2U²)`. Its noise
   correction has each cell's own noise variance but not the cross term `+2σ²ₖₗρₖₗ` that the pair
   estimator `P̂ₖₗ` carries. For cells in one row (`anovaStat_row_unbiasedMean`):
   `E G = (β² + γ²)(1 − Σ(uₖ/U)²) − Σ_{k≠l} (uₖuₗ/U²) σ²ₖₗρₖₗ`. The first term is Goulet's (67) (exact,
   `anovaStat_row_unbiasedMean_of_uncorr`, when the noise is uncorrelated across the cells); the second is
   the bias. With positive correlation within a period, the classical estimators understate the
   variance components. Example: `n` cells of equal volume `u` in a row, noise variance `σ²/u` per cell
   estimate and correlation `ρ` between cells: `E G = (1 − 1/n)(β² + γ² − ρσ²/u)`, so Goulet's estimate
   of `β² + γ²` is short by `ρσ²/u`, a fraction `ρ` of a cell's noise variance.
   General form for any set of cells: `anovaStat_unbiasedMean`; about the grand mean
   (`anovaStat_grand_unbiasedMean`): `E G = α²(1 − Σ(U_a/U)²) + β²(1 − Σ(U_b/U)²) + γ²(1 − Σ(uₖ/U)²)` minus
   the same cross term, Goulet's (69) exactly when the noise is uncorrelated. So the whole two-way
   system (67)–(69) is reproduced, and each equation loses the same cross term. Use the pair estimators with the
   cross-covariance estimate (`crossed_unbiasedMean`) instead; they are unbiased for any correlations.
   *Correction 2026-12-27:* this entry said "new"; it is a short step from Goulet 1998.
   *Credit:* short step (Goulet 1998, eqs. (67)–(69), from Dannenburg 1995: the estimators, derived for uncorrelated noise; the bias is the expectation of the same statistic with the cross term kept).

43. **Merging when the gap looks small loses to both fixed rules, for every threshold (new; under
   normal noise; proved: `PreTest.integral_sq_pretest`, `PreTest.lt_gapRisk_of_tie`,
   `PreTest.pretest_mse_gt`).** Finding 6 and `Merging.merge_iff` rank
   merging against keeping two cohorts separate for a choice made in advance. The plug-in version,
   merge iff `(X₁ − X₂)² < c` (`notes/merging-cohorts.md` §4), decides with the same data. For fixed
   levels with gap `δ`, `D = X₁ − X₂ ~ N(δ, V)` and `a = (v₁ − c₁₂)/V`, every such rule's error is
   `u + a·G(D)` with `u` independent of `D`, so its MSE is `E u² + a²R`, where `R = E G(D)²` is the
   risk of estimating the gap by `0` (merged) or `(1 − k)D` (separate, `k = V/(V + 2τ²)` for the
   thesis blend, `0` for own estimates): the pre-test merge is hard thresholding of the gap (with
   shrinkage). Always merging has `R = δ²`, never merging `m²V + (1 − m)²δ²`, `m = 1 − k`; they tie at
   `δ²(2 − m) = mV`. **There the pre-test rule is strictly worse than both, for every `c > 0`**, in
   every cohort (the factor `a²` is common). So no threshold is safe; this is the classical pre-test
   result (Bancroft 1944, Judge & Bock 1978) in credibility form. Size (`studies/runs/pretest-merge.js`,
   S68): own estimates, `c = 2V`: `+0.20·a²V` at the tie (the separate rule's whole excess is `a²V`);
   the plug-in threshold of §4 with `τ²/V = 1`: `+0.04·a²V`; it loses to both on up to 14% of the gaps,
   and, at `c = 2V`, to the better of the two by up to `0.65·a²V`. Proof idea: with `p(x) = δ² − (mx − δ)²`,
   `R − δ² = −E[p(D); D² ≥ c]`, `E p(D) = 0` at the tie; folding `x ↦ −x`, the integrand on `x > 0`
   has the sign of `sinh y/(y cosh y) − mV/(2δ²)`, `y = δx/V` (`fold_eq`), strictly decreasing in `y`
   (`sinh_div_strictAntiOn`), so positive then negative. Remedy: choose on a held-out year,
   whose score is unbiased for the chosen rule's error for every distribution
   (`CrossFit.integral_heldOutScore`).
   *Credit:* not assessed. Probably classical pre-test theory: Bancroft (1944) and Judge and Bock (1978), both logged from memory, not read.

44. **A 2×2 crossed table cannot estimate its variances, at any volume (new; proved:
   `CrossedSmall.sq_le_trace_row`, `_col`, `_cell`, `two_mul_sq_le_variance_cell`).** The four cell means
   of a 2×2 table span the mean, one row contrast, one column contrast and one interaction contrast, so
   each of `α²`, `β²`, `γ²` has one degree of freedom. Every estimator `μ̂ᵀAμ̂ − c` that does not depend on
   the common mean (`A1 = 0`) and is unbiased for one of them whatever the three are (noise covariance
   `Σ ⪰ 0` known, any volumes, any correlations) has Gaussian variance `2 tr(AKAK) ≥ 2θ²`; with Gaussian
   third and fourth cumulants that is its actual variance. So its standard deviation is at least `√2`
   times its value, more exposure shrinks only `Σ` and never this bound, and the MSE-best multiple
   `θ²/(θ² + V)` is at most `1/3` (`bestMultiple_le_third`). Sharp: for `γ²` with `Σ = 0` the interaction
   contrast `D = v·μ̂/2` gives `D² − 0` with variance exactly `2γ⁴`. The pair pools of `crossed_unbiasedMean`
   with fixed weights are such estimators. Consequence: the raw estimates are negative in 20–65% of draws
   even with real effects (S70), clipping keeps most of the error, and only more rows or columns help;
   in practice merge small classifications or fit without the crossed layer, decided on held-out years.
   Not covered: estimated noise (adds its own variance under normal noise, independent of the means for
   noise independent over time; not proved) and kurtosis below the Gaussian.

45. **The price of the BLUP over the blend on the same `K̂` is not "none extra", and has no sign (new; proved:
   `Core.blupWeight_sub_eq`, `blendWeight_sub_eq`, `tendsto_blupPrice`, `tendsto_blendPrice`).** On a fitted
   `K'`, `L'` the BLUP's weights err by exactly `Q'(L'ⱼ − Lⱼ − (K' − K)d*)` and the blend's by
   `(z' − z)(eⱼ − b') − (1 − z)Q'((K' − K)b)`, with `Q r = K⁻¹r − (1ᵀK⁻¹r)b` the zero-sum solve. At first order
   the extra MSE (by `predMse_eq_blupWeight_add`, the squared weight error in the `K`-norm) is `rᵀQr`,
   `r = ΔLⱼ − ΔK d*`, against `Δz²·gap − 2Δz(1 − z)(eⱼ − b)ᵀΔK b + (1 − z)²(ΔK b)ᵀQ(ΔK b)`: Das, Jiang & Rao's `g₃`
   (2004, eq. (3.4)) for each family. The BLUP reads `ΔK` through the whole vector `ΔK d*`, the blend through
   `Δz` and `ΔK b` only. Neither dominates: for random positive definite `K` and symmetric `ΔK` the BLUP's
   price is the lower one in 11.7% of directions (S73), so the sign of the difference depends on `Var θ̂`.
   Size (S73, J = 8, T = 5, weights on corrBS's `K̂`): at app volume with σⱼ spread 2 and ρ = 0.3–0.6 the
   BLUP's extra price is +32 to +38 points of the floor against a gain of 3–12; with equal σⱼ it is at most
   +4. (Rerun 2026-12-23 on today's corrBS: +15 and +30; thesis volume up to +15; equal σⱼ at most +1.) So the app's former "none extra" for the BLUP's price (since removed from `Engine.gainPrice`) understated it
   exactly where S72 saw it lose (with the corrBS of the time; at most 0.5 points today).
   Not covered: the cross term `2E[AB]` of `PlugIn.lean`, and the second-order terms. These matter: under gamma noise the raw BLUP lost only +6 there (S74), so the cross term was about −25 points (with today's corrBS it gains 2 and 8 there), and a
   bootstrapped gain-against-price verdict picks no better than always-BLUP (S74). S72's loss of the
   balanced BLUP is mostly the balance switch's own cost (S74).
   *Correction 2026-12-27:* this entry said "new"; see the credit line.
   *Credit:* short step (Das, Jiang and Rao (2004), eq. (3.4), for the price of each family, after Prasad and Rao (1990); that the difference has no sign is our numerical check).

46. **Balancing trades the fit's portfolio level for the target's, and with unequal noise variances the
   app's target is the worse one (new; proved: `integral_sum_sq_shift`, `Core.Estimates.balance_blup_cost`).**
   A common shift `D = T − r̄` to a portfolio level `T` changes the exposure-weighted MSE by exactly
   `E(T − μ̄)² − E(r̄ − μ̄)²` (`μ̄`, `r̄` the exposure-weighted level and rate), for any rates, target and
   distribution; the regions' relative rates are untouched. So a constraint is not costly as such: balancing
   pays exactly when `T` estimates `μ̄` better than the fit does. With known moments the BLUP's `r̄ = cᵀμ̂`,
   `c = Σ uⱼd*ⱼ`, is the best unbiased linear estimate of `μ̄`, so balancing it to the exposure average costs
   `(u − c)ᵀK(u − c) ≥ 0`. In the fitted worlds (S75, corrBS, 56 worlds; identity exact to 3e-14 per draw):
   the cross-fitted level's `E(T − μ̄)²` is 0.82–1.10 times corrBS's own with equal σⱼ, 1.00–1.26 with
   spread 1, 1.17–2.21 with spread 2; the exposure average 0.86–2.01. Bias (Finding 35) is part of
   `E(r̄ − μ̄)²` and is small next to its variance there. Consequence for the app: the balance switch should
   be on only where its target is the better estimate of `μ̄`. Data-side (S76): the closed form for fixed
   weights (`balance_cost_portLin`) on corrBS's `K̂`, τ̂², "balance iff the plug-in cost is negative", has regret
   0.5 mean, 6.9 max (never: 0.4, 12.2; always: 22.2, 205.6; held-out scores: 10.3, 99.2). (Rerun 2026-12-23 on today's corrBS: 1.4 mean, 8.4 max; never 0.3, 13.2; always 23.4, 209.4; held-out 10.1, 82.9.) It ignores the
   portfolio bias, which the unbalanced fit keeps (down to −190 bp at app volume, σⱼ spread 2; −213 on today's fit).

47. **The app's `Wⱼ` underestimates `Var σ̂ⱼ²` by a relative `O(1/T)`, and correcting it worsens the
   rates (new; proved: `VcW.integral_vcW`, `integral_vcW_equal`, `integral_vcWCorr_equal`,
   `integral_vcWCorr`, `integral_betaHat`).** `Wⱼ = Σₜ(uⱼₜ − σ̂ⱼ²)²/(T(T−1))` estimates the variance of
   `σ̂ⱼ²` from the yearly terms, but `uⱼₜ` uses the fitted `μ̂ⱼ`, so the `uⱼₜ` are dependent. Exactly, for
   independent years with equal volumes, variance `σ²` and fourth cumulant `κ` per unit of volume, any
   level and any distribution with four moments:
   `E Wⱼ = 2σ⁴(T−2)/(T−1)² + κ(T−2)²/(T(T−1)²)` against `Var σ̂ⱼ² = 2σ⁴/(T−1) + κ/T`. So `Wⱼ` is low by
   the factors `(T−2)/(T−1)` (normal part) and `(T−2)²/(T−1)²` (kurtosis part): 50% at `T = 3`, 25% at
   `T = 5`, 11% at `T = 10` under normal noise; 62%, 35%, 17% under the app's gamma(2) noise (`κ = 3σ⁴`).
   The absolute bias is `O(1/T²)`, as expected, but `Var σ̂²` is itself `O(1/T)`. For any volumes the
   exact `E Wⱼ` is a sum over the forms of `uₜ − σ̂²` (`integral_vcW`). Correction:
   `W̃ = (T−1)³/(T(T−2)(T−3)) W − 2σ̂⁴/(T(T−3))` is unbiased for `T ≥ 4` (equal volumes); for any volumes,
   if variances and fourth cumulants are known up to two scales (fixed-shape noise: `∝ 1/wₜ`, `∝ 1/wₜ²`),
   two coefficients solved from the exact moments make `λW + μσ̂⁴` unbiased (`Engine.vcWCoef`). No
   unbiased quadratic correction exists at `T = 3` (the two equations are singular). Then `β̂²` (G1b) is
   unbiased as Bühlmann–Straub's `τ̂²` one level up (`integral_betaHat`), but only for uncorrelated regions:
   correlated noise (`ρ ≠ 0`) correlates the `σ̂ⱼ²` and needs the cross terms `Ŵᵢⱼ` (S80: with `ρ = 0.6` and
   equal σⱼ the corrected `β̂²` is still low by 0.2–0.5 σ⁴). In the fitted worlds (S80, 36 worlds) the
   correction fixes its own targets (`W̃/Var σ̂² ≈ 1.0` from `T = 5`; `β̂²` bias ≈ 0 at `ρ = 0`) but raises
   corrBS's rate error by 4 points of the floor on average (up to 44 at `T = 3`, σⱼ spread 2); it gains
   only with equal σⱼ and short histories (−5 to −9 at app volume). Unbiased inputs to `ζⱼ = β²/(β² + Wⱼ)`
   do not give the better `ζⱼ` for the rates: the downward bias of `Wⱼ` shrinks the σⱼ² less, which pays
   when they differ. The app kept the raw `Wⱼ` (corrected one: `opts.corrW`); since S92 its default is the volume-based `Wⱼ` of
   Finding 51, against which the corrected one shows no difference on average (S227, which also confirms S80 on fresh draws). Open (hypothesis): the
   rates' loss is asymmetric in `ζ`, so the target for `ζ` is not `β²/(β² + Var σ̂²)`. *The asymmetry is
   proved (Finding 95); its direction depends on `zⱼ`.*

48. **corrBS's `ρ̂` is biased up by the low level of the `σ̃ⱼ²`, and fixing either changes nothing for the rates
   (new; proved: `VcW.sum_shrink_le_iff`, `sum_shrink_le`, `sum_sigTilde_le`, `rhoPooled_smul`, `rhoPooled_ge_levelMatched`).** With the true
   σⱼ the pooled `ρ̂` is unbiased (`Unequal.rhoPooled_unbiasedMean`); the app plugs in `σ̃ⱼ² = ζⱼσ̂ⱼ² + (1 − ζⱼ)σ̄²`. Two exact
   facts, in every draw: (a) `Σⱼ σ̃ⱼ² ≤ Σⱼ σ̂ⱼ²` iff `Σⱼ (1 − ζⱼ)(σ̂ⱼ² − σ̄²) ≥ 0` (the regions shrunk more are, on
   balance, the higher ones); it holds whenever `Wⱼ` is ordered like `σ̂ⱼ²` (Chebyshev's sum inequality), as the
   normal-theory `Wⱼ ∝ σ̂ⱼ⁴` is; (b) scaling every `σ̃ⱼ` by `λ` divides `ρ̂` by `λ²` and leaves every off-diagonal
   `ρ̂σ̃ᵢσ̃ⱼ` of `K̂` unchanged. So the level bias of `σ̃` goes into `ρ̂` and `K̂`'s diagonal, never into its
   off-diagonal. In the app's worlds (S81) the exact condition holds in 100% of draws (the ordering only in
   2–42%), the σ̃ level is 0.63–0.97 of the σ̂ level (lowest with a σⱼ spread), and `E ρ̂ − ρ` at `ρ = 0.6` is
   +0.06 to +0.13 with a σⱼ spread (sd of `ρ̂` 0.2–0.4); the own σ̂ⱼ give −0.03 to −0.06 (the O(1/T) part), the
   pooled σ̄ −0.05 to −0.35 (shrinkage, by concavity of `√`). Fixes, corrBS's MSE in points of the floor
   (24 worlds): `ρ̂` from the own σ̂ⱼ +0.4 mean (−1.1 to +5.1), σ̃ⱼ² rescaled to the σ̂ level +0.3 mean (−39 to
   +14). Neither is a default; the app keeps `ρ̂` on `σ̃` (`opts.rhoOwn`, `opts.sigLevel` for the others). With
   Finding 47 this closes the G1 thread on the plug-in variances: their biases are exact and large, but the
   rates do not follow them.

49. **Bühlmann–Straub fitted on correlated cohorts misses twice, and for two cohorts still costs at most
   `1/(1 − ρ²)` (new; proved: `Model.tauHatBS_unbiased_corr`, `Core.quad_blupWeight_shift`,
   `TwoCohorts.linMse_pseudoTrue_le`).**
   Findings 19–20 price ignoring correlation with the *true* `τ²`. A fitted Bühlmann–Straub also gets `τ²`
   wrong: with a common base variance and noise covariances `Cᵢₖ` between cohort means, `E Σⱼ wⱼ(μ̂ⱼ − μ̂)²`
   loses `Σᵢ≠ₖ wᵢwₖCᵢₖ/w`, so `τ̂²` (eq. 13) is unbiased for `τ̃² = τ² − c̄`,
   `c̄ = Σᵢ≠ₖ wᵢwₖCᵢₖ / Σᵢ≠ₖ wᵢwₖ` (volume-weighted average noise covariance; proved for any distribution
   with these moments, `Model.tauHatBS_unbiased_corr`; for any `σⱼ`, `Model.tauHatBS_unbiased_general`, where
   unequal `σⱼ` add `Σⱼ σⱼ²(1/J − wⱼ/w)/D`). The fit is then the best predictor of the working model
   `K̃ = diag(τ̃² + vᵢ)`, `L̃ = τ̃²I`. **Two cohorts** (one covariance `c = σ₁σ₂ρ`, `c̄ = c` for any
   volumes): `K̃ = K − c·11ᵀ`, `L̃ = L − cI`, and for any such shift the excess is `hᵀKh = −c·hⱼ`,
   `h = d̃* − d*` (`quad_blupWeight_shift`, any `J`). Hence exactly
   `MSE(fit)/MSE(best) = 1 + ρ²σ₂²/(2τ² + (1 − ρ²)σ₂²) ≤ 1/(1 − ρ²)` for cohort 1, the bound of Finding 19,
   approached as `τ² → 0`; proved for every `τ² > 0`, `|ρ| < 1` with `τ̃² + σᵢ² > 0` (a negative `τ̃²` is
   allowed). Truncating `τ̂²` at 0 stays within the bound (numerical). **Three or more cohorts**: the two
   misses no longer combine, and the fit can do worse than Finding 20's bound for the true `τ²`. Equal
   correlations, `v` and `τ²` free (high-precision search, 60 digits): worst case 1.635 against 1.5625 at
   `r = 0.5` (a random-search value was 1.628), 1.097 against 1.080 at `r = 0.2`; attained as `τ̃² → 0`
   with one cohort's noise very large, the same with `τ̂²` truncated at 0. (Double precision gives spurious
   ratios up to 3 at volume ratios beyond 1e15.) Kantorovich (`Core.linMse_blupWeight_working_le`) is no
   route here: the true and working forms are not within constant factors (ratio of the two-cohort
   eigenvalue bound up to 40 at `r = 0.5`), so the proof uses the rank-one structure instead. A bound for
   general `J`: Finding 194 (`A/a`; the sharp constant is open); for equal covariances `c` (Finding 5) the shift lemma
   applies at any `J` and gives `hᵀKh = c²/(kⱼ + (Σᵢ≠ⱼ 1/kᵢ)⁻¹)`, `kᵢ = τ² + vᵢ − c` (derivation; the bound is proved in Finding 50).
   *Correction (2026-12-25).* "Still costs at most `1/(1 − ρ²)`" and "MSE(fit)" above, and Finding 50's bound, are for the fit with `τ̂²` put at its *expected value* `τ̃²`, a constant; that is
   what the Lean theorems say. The fit with the estimate itself costs more: two cohorts of equal volume, normal data, noise variance known, `τ̂²` cut at zero, `ρ = 0` (bound 1): 1.30, 1.23, 1.15, 1.10 times
   the best at `τ²/σ²` = 0.05, 0.25, 1, 9 (numerical integration, 2026-12-25). Nor is the second miss small in a given portfolio, though it leaves the two-cohort bound alone: Finding 16's
   example (`τ² = 1`, `v = (0.5, 1, 3)`, correlation 0.5, volumes ∝ `1/v`) has `τ̃² = 0.532`, and the costs go from 14.3, 9.2, 0.4 % to 24.4, 16.9, 2.0 % (computed; the paper had said that it "adds little"). Long histories do not remove it: two cohorts show one squared difference however many years. The paper, handbook,
   blueprint and article 1 (Remark 4.10, posted 2026-12-19) said "the fitted rule"; the first three are corrected, article 1 is frozen and carries the note in `paper/journal/concordance.md`.
   *Second correction (2026-12-25b).* "The fit with the estimate itself costs more" is true of the four examples just given, not in general. With correlated cohorts it can also cost less: normal data, noise
   variance known, equal correlations 0.5, `τ² = c̄` (so the expected `τ̂²` is 0): 1.06 against 1.14 times the best for two cohorts of equal volume, 1.95 against 3.33 for eleven, ten of them a tenth of the target's volume (S239, simulated). The random `τ̂²`, cut at
   zero, is often positive where its expected value is zero, and that helps. So these bounds are neither above nor below the real fit in general; no bound for it is proved.
   *(Since then: bounds for the random `τ̂²`, two cohorts or equal volumes, in Finding 195.)*
   *Credit:* not assessed. Closest read: Poon and Lu (2015), one simulation that shows the mechanism; closest work logged: Yang & Wang (2022), Sun & Stephens (2018).

50. **Under equal noise covariances the fitted Bühlmann–Straub under-weights own data and costs at most
   `vⱼ/(vⱼ − c)`, for any `J`; with unequal covariances neither holds (new; proved:
   `Core.blupWeight_shift_self_le`, `Core.linMse_shift_diagonal_le`).** Exploration from Finding 49. If
   every noise covariance is `c > 0` (Finding 5's case; e.g. a common shock with one volume profile), BS's
   `τ̂²` estimates `τ² − c` and its working model is `K − c·11ᵀ`, so by `quad_blupWeight_shift`
   `0 ≤ hᵀKh = −c·hⱼ`: the fit's own-data weight is below the BLUP's, by `−hⱼ ≤ c/kⱼ`, `kᵢ = τ² + vᵢ − c`.
   Its MSE is at most `vⱼ/(vⱼ − c)` times the best (proved, needs `vⱼ ≥ c`); exactly
   `1 + c²/(vⱼ(τ² + c + H) − c²)`, `H = (Σᵢ≠ⱼ 1/kᵢ)⁻¹` (derivation, checked to 1e-14 for `J = 2..6`). At
   `J = 2` this is Finding 49's formula and the sharper `1/(1 − ρ²)`. With equal *correlations* and unequal
   `vᵢ` the own-weight order fails: `v = (1, 1, 36)`, `r = 1/2`, `τ² = 1`, target cohort 3: `τ̃² = 7/19`,
   fit weights `(171/352, 171/352, 5/176)`, BLUP `(22/43, 22/43, −1/43)` (exact); the BLUP *subtracts* the
   noisy cohort's own estimate to cancel the noise it shares, and the fit loses 3.9%. In random worlds
   (`J = 3..6`) the BLUP's own weight is below the fit's in 18% of equicorrelated draws, 16% with positive
   correlations, 33% with any. So "BS under-weights own experience" is a statement for two segments or
   equal covariances only.
51. **The volume-based variance credibility caps the trust in a cohort's own variance at `(Tⱼ − 1)/(Tⱼ + 1)`,
   in every world and for any data (new; Lean: `VcKappa.coefA_eq`, `zeta_le`, `zeta_lt`, `coefC_smul`).** Owner's
   question after S92: what holds beyond the simulated worlds? For a cohort's weighted residual variance
   `σ̂ⱼ² = rᵀGr` (`G = MᵀDM/(Tⱼ − 1)`, `M = I − 1aᵀ`, `aₜ = wₜ/w*`, `D = diag w`):
   (i) `Aⱼ = 2 Σₛᵣ Gₛᵣ²/(wₛwᵣ) = 2/(Tⱼ − 1)` for *any* positive volumes, not only equal ones (`coefA_eq`; `coefA_const` is now its corollary):
   `D^(−1/2) G D^(−1/2) = P/(Tⱼ − 1)` with `P = D^(1/2) M D^(−1/2)` the orthogonal projection off `D^(1/2)1`, so
   `Aⱼ = 2 tr P²/(Tⱼ − 1)² = 2/(Tⱼ − 1)` (checked to 1e-15 on 2000 random volume sets). So the volumes enter the
   noise of `σ̂ⱼ²` only through the fourth-cumulant term `Cⱼκ̄`. (ii) With `β² ≥ 0`, `κ̄ ≥ 0` (as estimated, truncated),
   `Wⱼ = Aⱼ(σ̄⁴ + β²) + Cⱼκ̄ ≥ Aⱼβ²`, so `ζⱼ = β²/(β² + Wⱼ) ≤ 1/(1 + Aⱼ) = (Tⱼ − 1)/(Tⱼ + 1)`, strictly when
   `σ̄² > 0` or `κ̄Cⱼ > 0` (Lean: `zeta_le`; `zeta_lt` for `σ̄² ≠ 0`; with `σ̄² = κ̄ = 0` the cap is attained): below 1/3 at two years, 2/3 at five. Hence `σ̃ⱼ² = ζⱼσ̂ⱼ² + (1 − ζⱼ)σ̂² ≥ 2σ̂²/(Tⱼ + 1) > 0`
   whenever `σ̂² > 0`: no cohort, loss-free included, gets a zero noise variance or, with `τ̂² > 0`, `z = 1` from it.
   (300 random data sets, app engine: max `ζⱼ(Tⱼ + 1)/(Tⱼ − 1)` = 0.958.) The own-data `Wⱼ` of the old default
   allows `ζⱼ = 1` at any `T` (always at `T = 2` with equal volumes, S88; any loss-free cohort, S86). (iii) Scaling
   a cohort's volumes by `c` (same year shares) leaves `Aⱼ` and scales `Cⱼ` by `1/c`, so `ζⱼ` rises with volume.
   (iv) Argued, first order: the new `ζⱼ` depends on cohort `j`'s data only through `σ̂ⱼ²`'s place in the pooled
   `(σ̂², β², κ̄)`, weight `O(1/J)`, not through a per-cohort noise estimate; that removes the old step's own-residual
   channel of Finding 35 (c) (S92: the under-pricing falls to a quarter). Not claimed: a lower MSE in every world
   (S92: +5% in the S19 world); the new `ζⱼ` has the oracle's form (`VcKappa.zeta_eq`) with estimated inputs, the
   old one does not.

52. **Claim-size layers: the matrix blend beats both split and unsplit credibility in every world;
   split and unsplit have no fixed order (short step, see *Credit*; proved: `Layers.matrix_le_split`, `matrix_le_unsplit`,
   `split_lt_unsplit_example`, `unsplit_lt_split_example`).** Owner's idea (2026-11-29): cut claims into given
   layers and blend each. A cohort's level is then a vector (one pure premium per layer), and three blends of
   the total are: *unsplit*, one `z` on the total (`Z = zI`); *split*, one `zℓ` per layer (`Z = diag z`, the
   primary/excess plan, Robbin 2013); the *matrix blend* `Z* = Λ(Λ + S)⁻¹` (`CoreVector`; B&G ch. 7), where
   each layer's blend also reads the other layers. Both restricted blends are particular `Z` with the same
   collective, so `Z*` is at least as good for the total (any premium `aᵀμⱼ`), whatever the moments. (If each
   layer instead shrinks to its own GLS collective, as the separate blends of Finding 22 do, the order can fail.) Between the two restricted ones
   there is no order. Known collective, two layers: (i) levels sharing one cohort deviation (`Λ = 11ᵀ`) and
   comparable noise `S = [[1, ½], [½, 1]]`: each layer's own best `z` is ½, MSE 7/4, against 12/7 for one
   `z = 4/7` on the total (split loses 2%; 12.5% at `S = I`); (ii) independent levels (`Λ = I`) and a noisy top
   layer `S = [[1, ½], [½, 9]]`: split `(½, 1/10)` gives 29/20, every unsplit `z` at least 22/13. In random 2×2
   worlds with nonnegative covariances (as claim layers have), split with each layer's own `z` lost in 1.3%
   of draws, by at most 8.5%: split loses when the layers' levels move together and their noises are
   comparable, because the total then pools two noises on one signal. This answers Robbin's question (why
   split?) within linear credibility: not because split is better than unsplit, but because both are
   restrictions of the matrix blend, which is never worse; his negative or inverted split credibilities are
   the optimal *diagonal* `Z` for the total, a further restriction. Layers are taken as given here; where to
   cut them is a separate question (PLAN).
   *Credit:* short step (Bühlmann and Gisler (2005), ch. 7: the matrix blend is the best of its class, and both others are in it; no order between two restrictions, as in Bühlmann (1974) for counts and totals; the first half for thresholds instead of layers already in Jewell (1974, *The Credible Distribution*)); closest work logged: Clark (2011), Robbin (2013).

53. **Claim-size bands of one cell are uncorrelated iff the claim count is equidispersed; layer slices
   never are (new; proved: `LayerMoments.covariance_csum`, `covariance_csum_disjoint`, `bestZ_bands_of_equidispersed`).** Owner's question
   (2026-11-30): layers and frequency × severity at once, and which pieces can be blended separately. For a
   cell with `N` claims (count independent of the sizes, sizes independent; only moments, no count or size
   law) and band functions `g`, `h` of a claim's size, `cov(Σ_{i<N} g(Yᵢ), Σ_{k<N} h(Yₖ)) = E N · E[gh] +
   (Var N − E N) · E g · E h`. Disjoint size bands (`gh = 0`: counts or losses of claims below 25k, from 25k to
   250k, above) give `(Var N − E N) · E g · E h`: zero exactly when `Var N = E N` (Poisson, say), positive
   when the count is overdispersed. Layer slices of the same claims overlap (`g₁g₂ = 25k·(y − 25k) > 0` above
   25k), so they are positively correlated in every world, by `E N · E[g₁g₂]` at least. Consequence for
   blending: the coordinates in which separate blending can be optimal are size bands (per band, frequency
   and mean size), not layers; with an equidispersed count, disjoint bands and uncorrelated band levels the
   best credibility matrix is one Bühlmann `z` per band (`bestZ_bands_of_equidispersed`), and an overdispersed count (common in practice) brings
   back a cross-band term, rank one in the band means. The identity is classical compound-sum algebra
   (Loss Models); its use for when layered pieces may be blended apart is new here.

54. **With a claim stream per band, band noise is uncorrelated iff the band counts are: only shared shocks
   correlate bands (new; proved: `LayerMoments.covariance_csum_streams`, `Layers.bestZ_diagonal`).** From S93:
   on LGPIF the band counts are overdispersed 2–3× yet the bands' noise is uncorrelated (0.02), so Finding 53's
   sufficient condition `Var N = E N` fails while its conclusion holds. Weaker condition: each band has its own
   count `N_a` and sizes, the counts dependent in any way but independent of the sizes, sizes independent across
   bands. Then `cov(Σ_{i<N₁} g(Y₁ᵢ), Σ_{k<N₂} h(Y₂ₖ)) = cov(N₁, N₂) · E g · E h`: overdispersion *within* a band
   (storms, many small claims at once) does not correlate bands; a shock shared by the bands does (Lindskog &
   McNeil 2003's common Poisson shocks). Finding 53's one stream with sizes split by band is the shared case,
   `cov(N_a, N_b) = (Var N − E N)p_a p_b`. Practical check: the within-cohort correlation of band claim counts
   (S93: 0.019 / −0.004 / −0.005). With uncorrelated noise and levels, the best blend is one Bühlmann `z` per band
   (`bestZ_diagonal`).
   *Correction 2026-12-27:* this entry said "new"; see the credit line.
   *Credit:* short step (Lindskog and McNeil (2003), Prop. 7: for common Poisson shocks the band covariance is the count covariance times the sizes' moment; other count laws by the law of total covariance).

55. **Tariff first, then experience, is the joint BLUP; Copas' shrinkage is its moment estimator; a tariff cell
   that shares year shocks needs the year-to-year spread (combination of known pieces, the last part too *(corrected 2026-12-29; it was called new)*;
   checked exactly in `runs/two-level-exact.js`; proved in `Credibility/Core/TariffBlend.lean`, (A)–(C) as corollaries of
   `Matrix.hendersonMME`: `Core.blup_eq_tariff_add(_z)`, `Core.ridgeTariff_zellner`, `Core.integral_glsSlope_quad`
   (any fixed design `F`, not only the intercept); (D): `Core.integral_yearSpread`,
   `Core.integral_yearChi2_eq_signal_add`, for any linear per-year statistic and metric).** From S97–S99 (owner, 2026-11-30: is "shrink the tariff, then blend the experience"
   what the joint BLUP does?). Entity means `y_j = μ + x_jᵀδ + U_j + ε_j` with covariate effects `δ ~ (0, Γ)`,
   entity levels `U_j ~ (0, τ²)`, noise `ε_j ~ (0, σ²/w_j)`, uncorrelated, `μ` unknown; target `μ + x_jᵀδ + U_j`;
   only moments. (A) The BLUP is: fit the tariff by ridge GLS in the *credibility* weights `1/(τ² + σ²/w_j) =
   z_j/τ²` with penalty `δᵀΓ⁻¹δ`, then blend each entity toward its own tariff with Bühlmann's `z_j` (Henderson's
   equations with the entity block absorbed; Hachemeister's collective in B&G ch. 8 is the `Γ⁻¹ = 0` case). So
   the order is the BLUP's; what can go wrong is the weights: a tariff fitted in volume weights then blended the
   same way costs 0.6% of MSE at the median and 4.8% at most in 200 random worlds (large `τ²w_j`). (B) Under
   Zellner's g-prior `Γ = g·A⁻¹`, `A = XᵀMX` (the GLS information off the intercept), the ridge step is the plain
   GLS slope times `γ = g/(1 + g)`: one factor for the whole tariff. (C) `E[δ̂ᵀAδ̂] = k(1 + g)` for the plain GLS
   slope (`k` covariates), so the moment estimator is `ĝ = χ²/k − 1` and `γ̂ = (1 − k/χ²)⁺`: Copas' (1983) and
   van Houwelingen & le Cessie's (1990) heuristic, here exact in expectation for `g` (George & Foster 2000 estimate
   `g` by empirical Bayes in the same way). It needs `Cov δ̂` for the year to be priced. (D) If the entities of a
   tariff cell share a year shock (`η_{c,t}` with covariance `Ω` per cell, independent across years), the pooled
   slope over `T` years carries `Ω/T` that does not fall with the number of entities, and an entity-clustered
   sandwich misses it (it sees no covariance between entities). Refitting per year: with equal per-year designs
   `E[Q] = (T − 1)·tr(V_t⁻¹(V_t + Ω))` for `Q = Σ_t (δ̂_t − δ̄)ᵀV_t⁻¹(δ̂_t − δ̄)`, and `E χ²` (pooled metric) is the
   signal plus `E[Q]/(T − 1)`, so `γ_Q = (1 − Q/((T − 1)χ²))⁺`: Bühlmann's `z = 1 − 1/F` with the coefficient vector
   as the level and the years as observations. On LGPIF (S99) `Q = 137` on 44 df (types 72 on 20, the rest 33 on
   24): the cell-level year shocks that S98 found negligible for single entities (`ρ ≤ 0.01`) dominate at the
   level of a cell of a hundred entities. Counterexample to using the sandwich `γ`: S98's `γ = 0.86` against a
   held-out optimum near 0.3. The year-to-year spread is the thesis' correlated noise one level up (Finding 49's
   `c̄` for a cell mean).
   *Correction 2026-12-29: `γ_Q` leaves the entity levels in the signal.* A level `U_j` is the same every year, so it cancels in `Q` but stays in `χ²`; the
   "signal" in `E χ²` is the effects' part **plus** `T·τ²·tr(V_t⁻¹LLᵀ)` (`L` the matrix that gives the slope from the entities' values). The Lean statement is right and
   its docstring for `Q` says that the levels cancel; what this entry and the handbook left out is that they then count as signal. So `γ_Q` is too large for the ridge step of (A). Exactly, with equal volumes, no year
   shock, known variances and expected values in place of `Q` and `χ²` (`notes/year_spread_levels.py`, by hand and checked in four cases): `γ_Q` is `(g + z)/(1 + g)` where `g/(1 + g)` is right; rating variables
   without any effect keep the factor `z` in place of 0. After the blend this costs `z(1 − z)/(1 + g)·k/J` of the best rule's error, at most `k/(4J)`: little with many entities per
   covariate, 5 % at most with five. Repair: `γ = (1 − (Q/(T − 1) + τ̂²·T·tr(V_t⁻¹LLᵀ))/χ²)⁺`, exact in expectation in the same sense; with estimated variances it is not tried. On LGPIF
   the levels are small (S148: `z` at most a few per cent for nearly all entities), so S99's factors should move little; not recomputed. *Recomputed 2026-12-29 (S269):* on LGPIF the estimated `τ̂²` is 0, so `γ_Q` is unchanged, and at S148's larger `τ̂²` (positive only through a projection) no factor falls by more than 0.03. S99 takes `χ²` and `Q` in two different sandwich metrics (both contain levels within a year), while (D) uses one noise-only `V_t`; S269 put the term in the metric of `χ²`. Found through Petersen's (2006 draft) warning about firm effects.
   *Prior art, read 2026-12-28 (`literature.md` §10ei):* Piepho, Williams & Ogutu (2013, Proposition 1), from field trials: subtract the full model's estimates of some effects, fit the rest alone, and the full BLUP comes out. (A) is a short step from it.
   <!-- novelty: N10 2026-12-28; novelty: N83 2026-12-29 -->
   *Credit:* short step (Piepho, Williams & Ogutu 2013) for (A), Copas (1983), read, and George & Foster (2000), by abstract, for (B) and (C); short step (Copas 1983) for (D), with the variance of a mean of independent years as the noise part (Fama & MacBeth 1973, Petersen 2009; `literature.md` §10fc; until 2026-12-29 "not found"); also near: Sundt (1987a), Kézdi (2004), who assumes units independent of each other.

56. **One common covariance needs nearly equal volumes (proved in `Credibility/Core/CommonCov.lean`:
   `CommonCov.avgCov_gt_iff`, `avgCov_le_of_ratio_le`, `avgCov_gt_of_dominant`, `avgCov_gt_iff_two`,
   `exists_bigZ`).** From S4 (2026-11-30). Noise `vⱼ = σ²/wⱼ`, one correlation `ρ`, so the true covariances are
   `ρσ²/√(wᵢwₖ)`; the equal-covariance fit (`res:equalcov`, `zⱼ = τ²/(τ² + vⱼ − c)`) uses their average `c̄`
   over the pairs `i ≠ k`. Then `c̄ > vⱼ` iff `ρ · avg_{i≠k} wⱼ/√(wᵢwₖ) > 1`; the largest cohort has the
   smallest `vⱼ` and fails first. A volume ratio `w_max/w_min ≤ 1/ρ` rules it out for every cohort; a largest
   cohort more than `1/ρ²` times every other forces it, and for two cohorts `ρ²w₁ > w₂` is exact. Once
   `c̄ > vⱼ`, the denominator vanishes at `τ² = c̄ − vⱼ` and `zⱼ` is unbounded near it. Counterexample to "one
   common covariance is a harmless one-parameter model": `ρ = 0.6`, volumes 3 and 1 (`3 > 1/ρ² = 2.78`), so
   `c̄ = 0.6σ²/√3 = 0.35σ² > v₁ = 0.33σ²`; `z = τ²/(τ² + v₁ − c̄)` is unbounded near `τ² = c̄ − v₁ ≈ 0.013σ²`. Equal covariances
   are the right one-parameter model only with equal volumes; one correlation is (`res:pooled`, S5).

57. **Fitting a correlation that is zero costs one part in `JT − 1` of Bühlmann–Straub's price (first order,
   balanced world; proved in `Credibility/Price/CorrPrice.lean`: `Cumulants.corrPrice_of_balanced`,
   `corrPrice_sub_bsPrice`, `corrPrice_sub_bsPrice_pos`).** From S6, S50 (2026-11-30: "is it safe to fit a
   correlation when there is none?"). Equal volumes, `J` regions, `T` years, true `ρ = 0`, normal-theory
   moments. corrBS with one pooled variance and one pooled `ρ̂` fits `ẑ = 1 − (v̂ − ĉ)/S²` (equal covariances,
   `res:equalcov`); `ĉ` averages `J(J − 1)/2` uncorrelated pair covariances of variance `v²/(T − 1)` each
   (`variance_sampleCov`), uncorrelated with `v̂` and `S²`. Its first-order price relative to `(1 − z)τ²` is law
   (a) times `JT/(JT − 1)`, so the extra is `2/(J²(T − 1))·(1 − z)/z > 0`. Simulated (normal cells, 400 000
   draws): the extra over BS is 2.2% of BS's price at `J = 10, T = 5, z = 0.8` (law: 2.0%), 1.0% at `J = 20`
   (1.0%), 4.0% at `J = T = 5` (4.2%). With `ρ̂` clipped at 0, as `Engine` does, corrBS is 2–10% of BS's price
   *better* than BS in these worlds (second order: the clip's upward shift offsets the downward bias of `ẑ`). So
   the 2–10 points of S6/S50 are not the price of `ρ̂`. S101: S50's were the own-data `Wⱼ` of the variance blend
   at the time (+11 points at app volume, `T = 5`); with the current `Wⱼ` (S89) corrBS is 0.5–2 points better
   than BS at `ρ = 0`, with equal or spread volumes, and the pooled `ρ̂` alone costs at most 0.4. (Corrected 2026-12-23: this said S6 too. S6's full fit has no `Wⱼ`; its gap comes from a separate variance per region and is still there today.)

58. **Finding 57's `1/(JT − 1)` needs equal volumes: with a volume spread the price of a zero correlation can be
   9–15 times that share (counterexample, numerical with an exact first-order computation; S102,
   `studies/runs/zero-corr-unequal.py`).** Owner (2026-11-30): does the pooled `ρ̂`'s first-order price at `ρ = 0`
   stay a small multiple of Bühlmann–Straub's when volumes differ? Same setting as Finding 57 (normal cells, one
   pooled variance, unclipped `ρ̂`), volumes of a common shape over the years. `Var ρ̂ = 2/(J(J − 1)(T − 1))` still,
   whatever the volumes; what changes is how strongly the rates react to `ρ̂`. Counterexample: `J = 20`, `T = 5`,
   three cohorts with 100 times the volume of the other 17, `τ² = 0.001`, `σ² = 36`, base volume 500 per year (`z`
   0.07 for the small cohorts, 0.87 for the big): first order, `ρ̂` costs 0.95 points of the floor against BS's
   10.6, a share 0.090 against `1/(JT − 1) = 0.010`; Monte Carlo 1.61 ± 0.13 against 18.3. Over "k cohorts R times
   the rest" the worst multiple of `BS/(JT − 1)` is about 3, 9, 15 at `R` = 10, 100, 1000. Mechanism: the
   big–small covariance `ρ√(v_big v_small)` is far above `v_big` (as in Finding 56), so `ρ̂` moves the big cohorts'
   `z` near 1, where the floor is small and the exposure weight large. What still holds: the share stays ≤ 0.2 of
   BS's price up to `R = 1000`, and Monte Carlo never puts it above BS (worst: 0.55 at `T = 2`, `R ≈ 10⁵`). And the
   app's `ρ̂`, clipped at 0, costs 0.0 ± 0.1 points in these worlds: fitting a zero correlation stays safe in
   practice; only the clean law is lost.

59. **The layer moments are estimated without bias only with one volume per cell (proved for one volume:
   `LayerEstimation.Cells.withinS_unbiased`, `lambdaHat_unbiased`; counterexample by direct computation for
   per-layer volumes).** S93 fitted `S` (within) and `Λ` (between) from the Wisconsin data with B&G's matrix
   (4.26) and a coverage-weighted collective. With one volume `vⱼₜ` per cell shared by the layers (B&G (7.31);
   the coverage), `cov(Xⱼₜ, Xᵢₛ) = δⱼᵢ(Λ + δₜₛS/vⱼₜ)`, the pooled
   `Ŝ = Σⱼ Σₜ vⱼₜ(Xⱼₜ − X̄ⱼ)(Xⱼₜ − X̄ⱼ)ᵀ / Σⱼ(Tⱼ − 1)` and `Λ̂ = c(J/(J − 1)·B − J·Ŝ/v)` are unbiased in every
   world with those moments, unequal volumes and lengths included (`Λ̂` is `CoreVector.correctedLambda` with
   weights `vⱼ/v`, nothing new). With a volume per layer and noise `Sₚᵣ/√(vⱼₜ⁽ᵖ⁾vⱼₜ⁽ʳ⁾)` (the thesis's eq. (39)
   convention) the weighted cross-products have mean `(Tⱼ − 2 + R²/(vⱼ⁽ᵖ⁾vⱼ⁽ʳ⁾))Sₚᵣ`,
   `R = Σₜ √(vⱼₜ⁽ᵖ⁾vⱼₜ⁽ʳ⁾)`, which is `(Tⱼ − 1)Sₚᵣ` iff the two layers' volumes are proportional in the cohort
   (Cauchy–Schwarz) and below it otherwise. Counterexample: two years, volumes `(1, 1)` and `(1, 4)`:
   `0.9·Sₚᵣ` instead of `Sₚᵣ`. Fix: divide by the per-pair count, as eq. (39) does. Edge case (layers of one
   policy share its volume); logged, not chased. Not covered: the plug-in blends' MSE, and the PSD projection,
   which gives up unbiasedness (De Vylder 1981: no unbiased estimator is PSD in every sample).

60. **Held-out years rarely choose between two credibility fits (proved).** On one held-out year
   with volumes `wⱼ`, `W = Σⱼ wⱼ`, two fits `A` and `B` fitted on the earlier years, true level MSEs `M_A`, `M_B`
   (volume-weighted) and the year's noise independent of the past with covariance `⪰ c·diag(σ²/wⱼ)` (`σ²` the
   smallest noise variance per unit volume, `c = 1 − ρ` with a year shock), the score difference `d` has
   `E d = M_A − M_B` (`CrossFit.integral_heldOutScore_sub`), `Var d ≥ 4c(σ²/W)·E D²` with
   `D² = Σⱼ wⱼ(p_A − p_B)²/W` (the year's noise, given the past; `CrossFit.le_variance_heldOutDiff`), and
   `|M_A − M_B| ≤ √(E D²)·√(2(M_A + M_B))` (Cauchy–Schwarz; `CrossFit.abs_mse_sub_le`). So one year's effect
   size is at most `√(M̄ / (cσ²/W))`, `M̄ = (M_A + M_B)/2`, for every distribution
   (`CrossFit.abs_integral_heldOutDiff_le`; fits and levels with fourth moments), and a paired test needs at
   least about `7.84·cσ²/(W M̄)` held-out years for 80% power at 5%.
   Why: two good fits differ in MSE only at second order in their distance `D`, while the held-out year's
   noise moves the score at first order (Shao's 1993 mechanism for cross-validation). The bound is loose
   (equality needs one fit to be exact): in the app's worlds (S103) measured effect sizes are 0.06–0.43 of it,
   the test picks a fit that is truly 14–48% better in 3–16% of draws with 3–17 held-out years (corrected 2026-12-23, was "1–15%"), and 80% power
   would take 37 to over 2000 years. For practice: a portfolio's own history does not choose the fit; take
   the one the theory recommends and use held-out scores only for big, structural choices.
61. **At a diagonal truth, fitting the cross-layer moments costs the matrix blend a first-order price the
   split does not pay, unless the diagonal and off-diagonal estimation errors are correlated (proved:
   `Layers.tendsto_plugInPrice`, `matrixPrice_sub_splitPrice`, `splitPrice_le_single`,
   `matrixPrice_lt_splitPrice_example`).** S93: with fitted moments the matrix blend was no better than split,
   and `Λ̂` was near diagonal. Exact: fitted `Λ'`, `S'` move `Z* = Λ(Λ + S)⁻¹` by
   `((I − Z*)(Λ' − Λ) − Z*(S' − S))(Λ' + S')⁻¹`; at first order the premium `aᵀμⱼ` pays `vᵀ(Λ + S)v`,
   `v = Dᵀa`, `D = ((I − Z*)ΔΛ − Z*ΔS)(Λ + S)⁻¹`. At a diagonal truth `Z*` is the split and the split's
   direction is the diagonal of `D`, so matrix − split `= Σₖ gₖ(oₖ² + 2aₖDₖₖoₖ)`, `oₖ = Σ_{i≠k} aᵢDᵢₖ`. For
   one layer's premium this is `≥ 0` for every estimation error (split never dearer). For the total it can be
   negative: `λ = s = 1`, `ΔΛ = [[1, −1], [−1, 1]]`, `ΔS = 0` gives `0` against `1/4`. In expectation the
   matrix blend pays more unless `E[Dₖₖoₖ]` is negative enough, a fourth-moment coupling between the fits of
   diagonal and off-diagonal moments; layer slices of the same claims have such a coupling (Finding 53), so
   its sign for real layers was open (answered in Finding 62). Not covered: a non-diagonal truth, where split also has a bias.
   On the Wisconsin data (S104, entity bootstrap; corrected rerun) the cross term is positive, about 0.6–0.8
   times the fitted-zeros term, for layers and for size bands: there the errors do not cooperate.

62. **Finding 61's cross term: zero for independent size bands, beside the point for layer slices (proved:
   `Layers.integral_matrixPrice_sub_splitPrice`, `integral_splitPrice_le`, `integral_mul_bilinear_eq_zero`,
   `integral_splitPrice_le_of_indep`,
   `diagonal_excess_pos`, `bestZ_two_apply`).** Question (from Finding 61): for layer slices of one
   compound-Poisson cell, is the coupling `E[Dₖₖoₖ]` negative enough for the fitted matrix blend to beat split?
   (a) *Layer slices never have the diagonal truth Finding 61 assumes.* Their noise covariance is at least
   `E N · E[g₁g₂] > 0` (Finding 53), and then `Z*₀₁ = −λ₀S₀₁/det(Λ + S) ≠ 0`, so every diagonal `Z`, the
   split's included, loses a fixed positive amount on a layer's premium even with known moments. The fitting
   price is of the order of the estimation variance (`1/n`), so with enough data the matrix blend beats split
   whatever the cross term's sign: for layers the trade-off is split's bias against the matrix blend's price
   (Finding 63; S104: on the Wisconsin layers the matrix blend wins in 92% of bootstrap refits, a tie in the
   mean). (b) *Where the truth is diagonal, the coupling is
   zero.* Size bands of a cell with a Poisson count are independent (Poisson thinning); with independent band
   levels too, every fitted off-diagonal moment (`Ŝᵢₖ`, `Λ̂ᵢₖ`) is a sum `Σₜ φₜ(Xₖ)ψₜ(Xᵢ)` with centered
   `ψₜ`, uncorrelated with any statistic of band `k` alone, so `E[Dₖₖoₖ] = 0` and
   `E[matrix − split] = Σₖ gₖ E[oₖ²] ≥ 0`: split is never dearer at first order, for the total too. The same
   holds for a claim stream per band with independent counts (Finding 54). An overdispersed common count
   correlates the bands (Finding 53) and puts them under (a). Counterexample to "the claims' coupling could
   rescue the fitted matrix blend at a diagonal truth": where the truth is diagonal, there is no coupling. So
   the rule is: split where the band noise is uncorrelated, the matrix blend for layer slices. Not covered: the
   size of split's bias against the fitted price for a given number of cohorts (a study), and diagonal truths
   whose pieces are uncorrelated but dependent (equidispersed, non-Poisson counts), an edge case.

63. **The fitted matrix blend's price in closed form, and when it beats split (proved:
   `Layers.plugInPrice_moment`, `integral_plugInPrice_moment`, `integral_plugInPrice_closed`; numerical: S105).**
   Owner's question (from Finding 62): for layer slices split is biased and the matrix blend pays for fitting;
   where is the break-even? Moment estimators `Λ̂ = B − Ŝ` (`B` the fitted covariance of the cohort means, `Ŝ`
   the fitted noise of a cohort mean, `G = Λ + S`): the first-order price for `aᵀμⱼ` is exactly `wᵀG⁻¹w`,
   `w = ΔB·u − ΔS·a`, `u = G⁻¹Sa` (`I − Z* = SG⁻¹`). Its expectation is a fixed combination of the fits' second
   moments, no distribution assumed. With the second moments of sample covariances (`n_B` and `n_S` degrees of
   freedom; balanced cohorts `n_B = J − 1`, `n_S = J(T − 1)`) plus fourth-cumulant parts `κ`:
   `E price = (P + 1)q/n_B + (q + tr(G⁻¹S)·aᵀSa)/n_S + K(κ)`, `q = (Sa)ᵀG⁻¹(Sa)`; `K = 0` under normal noise.
   So the matrix blend's price falls like `(P + 1)/J`, while split's bias `β = vᵀGv`, `v = (Z_split − Z*)ᵀa`
   (`diagonal_excess_pos`), does not fall at all. Rule (first order, `T` not tiny, `K` small): the matrix blend
   beats split once `J − 1 > (P + 1)q/β`. It is conservative, since split also pays to fit its diagonals. S105
   (layer slices, lognormal claims, `T = 5`): the rule says `J* = 63` and `20` at the two volumes; the Monte Carlo
   crossing is at about 25 and 15 (`Λ̂` projected to PSD). The closed form is within 10–25% of the Monte Carlo
   from `J ≈ 20` at the larger volume and about twice it at the smaller, where the PSD projection removes much
   of the error. Monte Carlo against the formula (normal cells, `P = 3`): agreement within 2% at `J = 400`, but
   50% above it at `J = 40` without projection (higher-order terms). For practice: compute `q` and `β` from the
   fitted moments; with well over `1 + (P + 1)q/β` cohorts use the matrix blend, with far fewer use split. The
   same check on the Wisconsin layers (S104) is a tie in the mean with the matrix blend usually ahead: the rule's
   region of doubt. Literature: the first-order price is Kackar–Harville / Prasad–Rao's `g₃` for the matrix
   blend; the `(P + 1)/n` is the Wishart second moment (Anderson). Not covered: unequal volumes (then `B` is
   weighted and `n_B` an effective count), and the PSD projection.
   *Correction 2026-12-28:* the price was claimed as not found in print. Under normal noise it is: Ito and Kubokawa
   (2021), Theorem 2, give the same closed form for the multivariate nested error regression model (our substitution
   for equal unit sizes; preprint read in part). The fourth-cumulant part and the border against split are short steps.
   <!-- novelty: N11 2026-12-28 -->
   *Credit:* short step (Ito and Kubokawa 2021); closest work logged: Prasad & Rao (1990).

64. **Removing a year effect forces the mean residual covariance (proved: `YearEffect.removed_cov_weighted`,
   `removed_offDiag_mean`, `pair_sum_removed`, `rhoPooled_removed`, `rhoPooled_removed_le`; S106 (a)).** A common
   year effect is often removed before reading off the cross-cohort correlation: each year's observations minus
   that year's index, estimated from the same cohorts. With index weights `aₖ` (`Σaₖ = 1`) this is
   `P = I − 1aᵀ`, and `aᵀP = 0`, so `aᵀ(PΣPᵀ)a = 0` for every noise covariance `Σ`: the weighted residual
   covariances between cohorts add up to minus the weighted residual variances. Equal weights:
   `1ᵀ(PΣP)1 = 0`, `P = I − 11ᵀ/J`, so the mean off-diagonal residual covariance is exactly `−1/(J − 1)` times
   the mean residual variance, whatever `Σ`. The same holds for the data, not only the moments: for the thesis's
   pair estimator `Qᵢⱼ` (`Model.qHat`), with volumes proportional across years (`wⱼₜ = vⱼuₜ`) and the index
   weighted by `v`, `Σᵢⱼ √(vᵢvⱼ)Qᵢⱼ = 0` for every outcome, so `Σ_{i≠j} √(vᵢvⱼ)Qᵢⱼ = −Σⱼ vⱼQⱼⱼ`. With
   equal volumes the pooled `ρ̂` (`Model.rhoPooled`, with the cohorts' own `σ̂ⱼ`) is exactly
   `−Σσ̂ⱼ²/Σ_{i≠j}σ̂ᵢσ̂ⱼ ≤ −1/(J − 1)` (Cauchy–Schwarz; equal when the `σ̂ⱼ` agree). Counterexample to "a pooled
   `ρ̂ ≈ 0` after detrending shows no correlation": S106's corn counties (per-state index removed) have
   neighbour correlation 0.48 within 50 km, yet the mean over all same-state pairs is −0.000, held there by
   far pairs at −0.13 to −0.26; S85's and S86's "`ρ̂ ≈ 0` detrended" (S86: −0.01 with `J = 121`, where
   `−1/(J − 1) = −0.008`) is this forced value and says nothing about local correlation. For practice: after
   removing a year index, read correlation by structure (distance, region) against a permutation baseline,
   never from the pooled `ρ̂`; compare it with `−1/(J − 1)`, not with 0. Not covered: unequal volume shares
   across years (`wⱼₜ ≠ vⱼuₜ`, as in RMA's liability) and a multiplicative index (dividing by it), where the
   identity holds only approximately (S106: baseline −0.008 with `J` per state 30–99); and the pooled `ρ̂` with
   unequal volumes, which weights pairs by `σ̂ᵢσ̂ⱼ` rather than `√(vᵢvⱼ)`. Literature: the same `−1/(n − 1)` is
   the mean correlation of deviations from a sample mean (the exchangeable correlation's lower bound), and in
   spatial statistics Moran's `I` has expectation `−1/(n − 1)` under no autocorrelation.

65. **A better level estimate gains little held out when the level error is a small share (proved:
   `CrossFit.heldOut_gain_le`, `heldOut_gain_div_le`, `one_sub_inv_kantorovich`; numerical: S107).** Owner's
   question after S107 (a strong local noise correlation between counties, modelled, gains nothing held out): is
   that a property of the data or of held-out scoring? Of scoring, for every distribution. A held-out year's mean
   score is the rule's level MSE `M` plus the year's noise price `N = Σⱼ wⱼ Var εⱼ` (`integral_heldOutScore`), and
   `N` is the same for every rule. So if rule `B`'s level MSE is at most `κ` times rule `A`'s, `A` beats `B` held out
   by at most `(1 − 1/κ)·M_B`, i.e. by at most the fraction `(1 − 1/κ)·M_B/(M_B + N)` of `B`'s score. For the BLUP
   against Bühlmann–Straub with the true variances (Finding 19's two-sided `κ`), `1 − 1/κ =
   ((δ₋ + δ₊)/(2 + δ₊ − δ₋))²`, `δ²` when the bounds agree. Counterexample to "a correlation strong enough to see
   should pay held out": S107's corn counties, neighbour correlation ≈ 1 at short distance and range ≈ 50 km, yet at
   the fitted `K̂` ignoring it costs only 3–17 % of the level MSE and the level MSE is about 3 % of one year's noise:
   at most ≈ 0.5 % of the held-out error, below the ±1 point that 23 held-out years resolve (Finding 60). For
   practice: before fitting a richer covariance, estimate the level share `M/(M + N)` (from the fitted `K̂`: the
   blend's level MSE against `σ̂ⱼ²/wⱼ`); with long histories it is small and no fit of the noise structure can pay
   on next year's rates. It pays where the share is large: short histories, small cohorts, and totals over
   correlated cohorts (where the noise does not average out). Not covered: `κ` estimated rather than known (the
   plug-in price, Findings 18, 39), and a held-out year whose noise depends on the fitted years (trends).
   **In one theorem (2026-12-26, `Selection/HeldOutBest.lean`):** `CrossFit.heldOut_blup_bs`, `heldOut_blup_bs_div`. The best linear unbiased rule's
   mean held-out score is no higher than that of Bühlmann–Straub with the true variances, and lower by at most `((δ₋ + δ₊)/(2 + δ₊ − δ₋))²`
   of the latter's level error, or that square times the level share. *Conditions:* common mean, levels uncorrelated with variance `τ² > 0`; `δ₋ < 1` and `δ₊`
   bound the noise's quadratic form against its diagonal (not the single correlations); held-out noise with mean zero and *uncorrelated* with estimates and
   levels, which is weaker than the independence used before, since both rules are linear. Both rules use the true moments.
   *Credit:* not found (register N15); closest work logged: Harville (1985), Afshartous & de Leeuw (2002).

66. **Where to put a large-loss cap: the count above the cut decides (Lean: the pathwise slope, the derivative
   and its moment form, the two-cut break-even, in `LayerCut.lean`; checked exactly on data, S112).** A cap at `c` is the layer split at `c` with the top layer at `z = 0`
   (Finding 52): experience on the capped losses `L(c) = Σᵢ min(Yᵢ, c)`, the excess at the collective. Question:
   how does its MSE move with `c`, for every world? Key fact, pathwise and distribution-free: `L(c)` is
   continuous and piecewise linear with slope `N(c) = #{Yᵢ > c}`, the count above the cut. So every second moment
   of the capped mean moves through it: `d/dc Var X̄_L = 2 Cov(X̄_L, N̄_c)`, `d/dc Cov(μⱼ, X̄_L) = Cov(μⱼ, N̄_c)`
   (`μⱼ` the cohort's total level, fixed in `c`). At a fixed cut nothing is new: the split cap
   (`z = λ_L/(λ_L + s_L/W)`) is `Layers.mse_diagonal` with `z = (z_L, 0)`; Gisler's (1980) semi-linear premium
   (`z_G = C/V`, `C = Cov(μⱼ, X̄_L) = λ_L + λ_LE`, `V = λ_L + s_L/W`, best linear in `X̄_L` for the total) is the
   BLUP from aggregated data (`Core.predMse_mulVec`, `Core.predMse_aggregate_eq_blup_add` in `Blup.lean`), and split cap − Gisler
   `= λ_LE²/V ≥ 0`. **New: the cut.** `MSE_G(c) = λ − C²/V`; the envelope argument gives
   `d MSE_G/dc = −2 z_G·Cov(μⱼ − Pⱼ, N̄_c) = −2 z_G(Cov(μⱼ, N̄_c) − z_G Cov(X̄_L, N̄_c))`.
   First-order condition: at the best cut the prediction error is uncorrelated with the count above the cut.
   Raise the cut while the count above it "predicts the level better than the current z": `Cov(μⱼ, N̄_c) >
   z_G Cov(X̄_L, N̄_c)`. The noise part of `Cov(X̄_L, N̄_c)` is `E N(c)·c/W` for a compound-Poisson cell (each claim
   above the cut adds `c` of noise), more with overdispersed counts. Between two given cuts `c₁ < c₂` (band
   loss `Δ`), exactly: raise iff `(C + Cov(μⱼ, Δ̄))²/(V + 2Cov(X̄_L, Δ̄) + Var Δ̄) > C²/V`, the break-even. For the
   split cap the derivative has extra `λ_LE` terms (its `z` ignores the excess level) and equals Gisler's where
   `λ_LE = 0` along `c`. Literature: Gisler (1980) minimises `MSE_G(c)` numerically ("ad hoc"); Cheung, Yam & Zhang
   (2022, EJOR 298, 752–768) give an explicit asymptotic optimum under regular variation (a distributional
   assumption); here the condition is exact, finite-sample and moment-only. **On the Wisconsin claims (S112):** the
   identity matches finite differences of the fitted curve to 3–4 digits (at 25k: −0.5024 vs −0.5025), but the
   moments the rule needs are not identified in five years: `λ̂_L(c) < 0` above 150k, `λ̂_LE < 0` at every cut
   ≥ 10k, `λ̂` of the total < 0. The raw rule jumps between 100k and ∞ across folds; with `λ_L⁺` it picks the
   lowest cut (5k). Held out every rule is within 0.1 points of pool on MSE (Finding 60); on Poisson deviance the
   split cap gains 1–2 points (cross-validated 97.9, given 25k 98.3, the rule 99.4–99.6). For practice: the cut
   question is whether the count above `c` says something about a risk's level beyond its capped losses; with a
   few years of a heavy tail it cannot be estimated, so cap where `λ̂_L` is still clearly positive and do not
   expect held-out data to choose. Lean (`LayerCut.lean`): `hasDerivWithinAt_cappedSum` (slope `N(c)`, pathwise),
   `hasDerivWithinAt_const_sub_sq_div` (the quotient), `hasDerivWithinAt_cov_capped`/`_var_capped` (`C'`, `V'` for
   any square-integrable claims, a fixed number of them; a random count up to a fixed maximum is covered by
   zero-size claims at `c ≥ 0`, an unbounded one is not),
   `hasDerivWithinAt_gislerMse` (right derivative, from right of `c` since `N` jumps at claim sizes),
   `gislerMse_lt_iff` (break-even). Not covered: the moments' estimation error as a function of `c` (Finding
   63's price, by cut), the split cap's derivative (extra `λ_LE` terms), and the overdispersed noise part of
   `Cov(X̄_L, N̄_c)` (argued, not in Lean).
   *Credit:* not assessed. Closest read: Gisler (1980), through Künsch (1992), who minimises the error over the cut numerically.

Equation numbers refer to `thesis/original/main.tex` as compiled.

67. **Correlation that rates can ignore, totals cannot (Lean: `ProbabilityTheory.variance_sum_ge_of_correlation_ge`,
   `variance_sum_eq_of_correlation_eq`; numerical: S113).** External review, lead 4, and the crop entry parked
   after S108: Finding 65 shows a noise correlation between counties cannot pay on next year's county rates. For a
   *total* over neighbouring cohorts (a reinsurance treaty, a fund's allocation, an insurer's book in one region)
   it does not average out: if every pair has correlation at least `r`, `Var(Σᵢ Xᵢ) ≥ (1 − r)Σ Var Xᵢ + r(Σ sd Xᵢ)²
   = Σ Var Xᵢ·(1 + r(n_eff − 1))`, `n_eff = (Σ sd)²/Σ Var ∈ [1, n]`, with equality at equal correlations; it holds
   for any variables (noise, prediction errors, losses). On the crop data (S113, 12 states, 789 clusters of a
   county and its same-state neighbours, median 6): next year's dollar prediction error of a cluster total has
   3.1 ± 0.1 (leave one year out; 3.0 with a 10-year window) times the squared error that uncorrelated errors
   would give once the state's year level is known, 4.8 including the state's year effect; the fitted distance
   correlation predicts 2.5 (cluster `r̄` 0.32, `n_eff` 5.4), so it understates the total's risk too. The point
   prediction of the total does not improve: dist BLUP against BS 96.8 ± 4.0 (93.4 ± 4.8 with 10 years). For
   practice: fit the noise correlation for the variance of totals (capital, reinsurance, a fund's reserve), not
   for the rates; independence understates a 6-county total's variance about threefold. Literature: Miranda &
   Glauber (1997) on crop insurers' systemic risk. Not covered: the variance of a fitted correlation and the
   predictive distribution (quantiles) of a total.
   *Credit:* short step (Kish 1965, the design effect `1 + (m − 1)ρ`; textbook, cited from memory and search abstracts, not read, `studies/literature.md` §10am). The measurement on the crop data is ours. Closest on real data: Frees and Shi (2026), working paper, flood tracts; closest work logged: Miranda & Glauber (1997).

68. **A cohort's variance gains precision from volume only through its mean (proved; Lean
   `Credibility/HigherMoments/VarianceBlend.lean`; `notes/variance-blend.md`, literature §10an).** Owner's direction 2026-11-29: the σ blend should use the
   exposures, should agree with the mean blend, and should need no floors. Compound-Poisson moment profile
   (cell cumulants `σ²/w`, `κ₃/w²`, `κ₄/w³`), any volumes `wₜ`, `W = Σwₜ`. (i) The noise of
   `(X̄ⱼ, σ̂ⱼ²)` given the cohort is `Var X̄ = σ²/W`, `Cov = κ₃/W` (exact for any volumes, from
   `Cumulants.covariance_resVar_mean`; `VarianceBlend.covariance_sigHat_mean`), and
   `Var σ̂² = 2σ⁴/(T − 1) + Cκ₄` with `C ≥ 1/W` (Cauchy–Schwarz, `VarianceBlend.coefC_ge`; equality for
   equal volumes, `VcKappa.coefC_const`; the converse is not formalized). The relative noise of `σ̂ⱼ²` is at least `2/(T − 1)` at any volume, so a blend
   of `σ̂ⱼ²` alone is capped by the years (Finding 51), whatever the exposure. That is the root issue.
   (ii) If cohorts differ only in claim rate (common severity), `ζⱼ < Zⱼ` for every cohort, any volumes and
   `T`. Both rise with the expected claim count, so they rank the cohorts the same way. The variance needs
   `r₄/r₂ = m₄m₁²/m₂³ ≥ 1` times as many claims (Lyapunov). Lean: `VarianceBlend.zeta_lt_bestZ`, with Lyapunov
   `m₂³ ≤ m₁²m₄` proved for any severity `Y ≥ 0` in `L⁴` (`zeta_lt_bestZ_of_severity`,
   `MeasureTheory.integral_sq_pow_three_le_of_nonneg`, two Cauchy–Schwarz steps rather than Hölder). (iii) The remedy is to blend the parameter pair
   `(μⱼ, σⱼ²)` from `(X̄ⱼ, σ̂ⱼ²)` by multidimensional credibility (`CoreVector`), with noise from (i). This is
   never worse than the scalar `ζⱼ` blend (an instance of `VecBlendMoments.bestZ_optimal_dotProduct`; not
   stated separately). If `Λ` is rank one (the world of (ii)), the blend's move `σ̃ⱼ² − σ̂²` is
   `(m₂/m₁)(μ̃ⱼ − μ̂)` (`VarianceBlend.bestZ_mulVec_rankOne`): the variance follows the mean's credibility.
   (That loss-free cohorts then get `σ̃ⱼ² > 0` also needs the collective in proportion; not formalized.) With
   a known collective, as `Wⱼ → ∞` the variance's MSE tends to `β²(1 − ρ²)W∞/(β²(1 − ρ²) + W∞)`
   (`ρ = corr(μⱼ, σⱼ²)`, `W∞ = A(σ̄⁴ + β²)`; `VarianceBlend.tendsto_mse_var`, `tendsto_mse_var_volume`). Exponential severity, CV of rates 0.3, `T = 3`, MSE/β²
   scalar vs joint: 0.93 vs 0.18 at 100 expected claims; the scalar `ζ` never exceeds 0.076 there.
   Checked by Monte Carlo (1.5M draws, unequal volumes): `Cov` 6.01 vs 6.00, `Var σ̂²` 152–153 vs 152.6.
   The new structural parameter `γ = Cov(μⱼ, σⱼ²)` comes from a third-moment equation, linear in `(γ, κ̄₃)`.
   **Edge cases:** with equal means and different severities, `ζⱼ > Zⱼ` is possible ((ii) needs the common
   severity; the joint blend has `ρ ≈ 0` there). With tail index `α ≤ 4`, `κ₄ = ∞` and the joint blend
   predicts `σⱼ²` from `X̄ⱼ` alone. **Prior art to check:** Yong, Zeng & Zhang (2025, NAAJ) blend the mean
   and the process variance jointly (abstract only). Not yet tested: whether `γ̂` is stable on data.
   *Credit:* not assessed. Closest work logged: Jewell & Schnieper (1985), Yong, Zeng & Zhang (2025), Wen & Liu (2026).
   Closest since: Chen, Cheung, Choi and Yam (2020), mean and noise variance predicted together for a moving level
   (`studies/literature.md` §10fq).
69. **A variance that depends on the level does not change the best linear weights (proved; Lean
   `VarianceBlend.mse_affine_of_levelNoise`, `VarianceBlend.bsZ_mse_optimal_of_levelNoise`; S115, `notes/variance-blend.md` §7).**
   Exploration, owner 2026-12-04. One class, cells `Xₜ = μⱼ + eₜ` with `E[eₜ | μⱼ, σⱼ²] = 0` and
   `E[eₜeₛ | μⱼ, σⱼ²] = δₜₛσⱼ²/wₜ` (in Lean: conditional expectations given any σ-algebra for which `μⱼ` is measurable),
   with `σⱼ²` **any** random variable, e.g. `φμⱼᵖ`. Then every affine predictor `a + Σcₜ Xₜ` of `μⱼ` has the MSE of
   the BS world with the constant variance `σ̄² = E σⱼ²`, so BS's `Z = τ²W/(τ²W + σ̄²)` with the weighted mean is the best
   linear predictor, with MSE `τ²σ̄²/(τ²W + σ̄²)`, whatever the dependence between `σⱼ²` and `μⱼ`. Why: conditionally
   centred noise is uncorrelated with every function of the level, so `Cov(Xₜ, Xₛ) = τ² + δₜₛσ̄²/wₜ`,
   `Cov(μⱼ, Xₜ) = τ²`. This is B&G's own BS assumption (`σ² = E σ²(Θ)`), now with a proof that it allows `σⱼ²` to depend on
   `μⱼ`. **Consequence (S115):** a weight built on the class's own `σⱼ²` (estimated, or even the true one) is
   not linear in the data and is not covered; where `σⱼ² = f(μⱼ)` it loses to BS (7–48 points), because the variance is
   information about the level and a noise weight uses it the wrong way (Finding 35's channel). The gain must come
   from a nonlinear use of `σ̂ⱼ²` as a signal (joint blend, Finding 68; Bayes in an exponential family).
   **Portfolio version (proved, same day):** classes `j` with `σⱼ²` any random variables, levels uncorrelated, noise
   conditionally uncorrelated across classes (independent classes give both). The weighted means `μ̂ⱼ` and levels are a
   `Core.Estimates` with `K = diag(τ² + E σⱼ²/Wⱼ)`, `L = τ²I` (`VarianceBlend.LevelNoisePortfolio.toEstimates`), so the
   GLS collective is the best unbiased linear portfolio estimate (`portEst_optimal_of_levelNoise`) and BS's blend
   with `zⱼ = τ²/(τ² + σ̄ⱼ²/Wⱼ)` the best linear unbiased predictor of `μⱼ` across classes
   (`bs_blend_optimal_of_levelNoise`), whatever `σⱼ²` does as a function of the levels. **All cells (proved, same day):**
   the blend also beats every unbiased linear predictor `Σᵢ Σₜ cᵢₜ Xᵢₜ` from the individual cells of all classes
   (`bs_blend_optimal_cells_of_levelNoise`). Why (`mse_cellLin`): such a predictor is the cohort predictor
   `Σᵢ dᵢ μ̂ᵢ` (`dᵢ = Σₜ cᵢₜ`) plus within-class noise contrasts `R = Σ (cᵢₜ − dᵢwᵢₜ/Wᵢ) eᵢₜ`, uncorrelated with
   every level and weighted mean, so its MSE is the cohort one plus `E R²`. For a linear pricer, the weighted
   means are sufficient however `σⱼ²` depends on `μⱼ`.
   *Credit:* known (Bühlmann and Straub (1970): the variance depends on the unobserved risk level and only its mean enters; Mack (2000), Thm 5, states it in that form).
70. **The variance helps the mean only where the total is not sufficient (proved for the joint blend; Lean
   `VarianceBlend.errVar_bestZ_fin_two_zero_eq_bs_sub`, `errVar_bestZ_fin_two_zero_lt_bs_iff`,
   `errVar_bestZ_lt_bs_frequency`, `bs_counts_lt_totals`; `notes/variance-blend.md` §8, literature §10ap).** Exploration, owner 2026-12-04.
   Single class, known collective, the joint blend of Finding 68 (`(μⱼ, σⱼ²)` from `(X̄ⱼ, σ̂ⱼ²)`). Its MSE for `μⱼ` is
   BS's `τ²s/(τ² + s)` minus `(γs − τ²k)²/((τ² + s)D)`, with `s = σ̄²/W`, `k = κ̄₃/W`, `D = det Var(X̄ⱼ, σ̂ⱼ²)`: a strict
   gain iff `γ/τ² ≠ κ̄₃/σ̄²` (slope of the variance on the level across classes against the slope of the noise covariance
   within a class). **Counterexample to "σⱼ² = φμⱼᵖ makes σ̂ⱼ² a signal":** in a Tweedie world (exponential dispersion
   family with known φ, incl. compound Poisson–gamma) the weighted mean is sufficient for μⱼ, so σ̂ⱼ² carries no
   information beyond X̄ⱼ for any prior; with the conjugate prior BS *is* the Bayes premium (Jewell 1974; Kaas et al.
   1997; Ohlsson & Johansson 2006), so no predictor beats it; with `p = 1` (`σ² = φμ`, `κ₃ = φ²μ`) the gain is zero for
   every prior. With a non-conjugate prior the joint blend can gain, but a function of X̄ⱼ alone gains at least as much
   (Rao–Blackwell). Monte Carlo (2M classes, `p = 2`, `φ = 1`, `w = 2`, `T = 5`, CV(μ) 0.6): conjugate (inverse-gamma)
   prior, joint = BS to 10⁻⁶ (coefficient on σ̂² ≈ 0); gamma prior, joint 98.7% of BS, `(X̄, X̄²)` 93.8%. So S115's
   hypothesis (information `½p²(T − 1)CV²` in σ̂ⱼ²) is false in Tweedie worlds: that information is already in X̄ⱼ.
   **Where the gain is real:** the total is not sufficient, e.g. claim-rate heterogeneity with a common severity (§2 of
   the note): `γs − τ²k ∝ m₂² − m₁m₃ < 0` for every non-degenerate severity, a strict gain; but small (exponential
   severity, CV(λ) 0.3–0.6, T = 3–5, 3–100 expected claims: joint 95–99.7% of BS's MSE, formula and Monte Carlo agree),
   while BS on the claim counts (frequency credibility) gives 51–89%. For practice: σ̂ⱼ² as a signal about the level is
   a weak proxy for the claim count; with counts in the data, split frequency and severity. Not formalized: the
   sufficiency / Rao–Blackwell step (measure-theoretic), the Tweedie identity `Cov(μ, μᵖ)Eμᵖ = p Var μ Eμ^(2p−1)`
   under the conjugate prior (checked for `p = 1, 2`), and (until 2026-12-08) `m₂² < m₁m₃` from Cauchy–Schwarz, now proved: `MeasureTheory.sq_integral_sq_lt_of_nonneg`
   (`L³`, `E Y > 0`) and `VarianceBlend.errVar_bestZ_lt_bs_frequency_of_severity`. **Non-degeneracy is needed and exact:**
   `m₁m₃ − m₂² = m₁·E[Y(Y − c)²]`, `c = m₂/m₁`, so equality holds iff `Y ∈ {0, c}` a.s. (e.g. a constant severity gives
   `m₂² = m₁m₃`, zero gain). "Strict for every non-degenerate severity" above means: not a.s. `0` or `c`; an a.s. positive,
   non-constant severity qualifies. The number-level `errVar_bestZ_lt_bs_frequency` keeps its hypothesis `m₂² ≠ m₁m₃`.
   Proved afterwards (`bs_counts_lt_totals`, any volumes, `J ≥ 2`, `m₁² < m₂`): BS on counts × m₁ has the totals' noise divided by
   `r₂ = m₂/m₁²`, so every cohort's `z` is strictly higher and the known-collective MSE is smaller by a factor in `(1, r₂]`.
   *Credit:* not assessed. Closest work logged: Jewell (1974).
71. **The MSE of the pure premium `φ̂ψ̂` needs the severity's moments only given the counts (proved
   formula; Lean `FreqSev.mse_purePremium`, `integral_sq_mul_sub_mul`, `condExp_sq_portLin_sub`;
   `notes/card-data.md` "MSE of the pure premium").** Refines Finding 33, which expected third and fourth moments
   of both blocks. Severity cells have the claim counts as volumes, so frequency and severity blocks are not
   independent; but given the frequency side `m` (counts, frequency levels), severity cells and level have
   second moments `K_Y(N) + m_Y²`, `L_Y + m_Y²` (severity levels independent of the frequency side). Then, for
   separate unbiased linear predictors `φ̂ = a_Fᵀφ̂ᵢ`, `ψ̂ = a(N)ᵀȲ` (weights from the counts, e.g. the BLUP of
   `K_Y(N)`), exactly
   `E(φ̂ψ̂ − φψ)² = E[φ̂² linMse(K_Y(N))(a(N))] + 2E[φ̂(φ̂ − φ)(a(N)ᵀL_Yⱼ − τ_Y²)] + (τ_Y² + m_Y²) linMse(K_F)(a_F)`.
   Only the frequency side's joint law with the counts enters beyond second moments (through `φ̂²` and the
   count-dependent severity MSE); the severity needs nothing beyond conditional second moments. With known
   collectives (`c = −M`): `τ_Y² E[(1 − z_Y(N))(φ² − (φ̂ − φ)²)] + (τ_Y² + m_Y²)τ_F²(1 − z_F)`.
   **Against BS on the totals** `S/w` (level `φψ`, `τ_P² = (τ_F² + λ̄²)(τ_Y² + m_Y²) − λ̄²m_Y²`, noise
   `λ̄(σ² + τ_Y² + m_Y²)/W`; numerical, known collectives, Poisson counts with a gamma prior on `φ`, 324 worlds:
   `λ̄` 0.05–1, CV(φ) 0.05–1, `W` 1–2000, CV(ψ) 0.05–1, per-claim CV 0.3–3): MSE ratio product/totals 0.09–1.00,
   never above 1. Equal to rounding exactly where CV(φ) = 1 and per-claim CV = CV(ψ) (edge case, logged, not
   chased). Not proved in general: a general ranking needs the law of `N` (the severity's `1 − z_Y(N)` is
   convex in `N`), so it is a distributional statement. Where `τ_Y = 0` it is `bs_counts_lt_totals` (Finding 70).
72. **Split frequency × severity never loses to BS on the totals under conjugate frequency, Poisson–gamma and any
   one-statistic exponential family (proved up to the conjugacy; Lean `FreqSev.integral_sq_sub_eq_add_of_condMean`, `integral_sq_mul_sub_mul_le_affine`;
   `notes/card-data.md` "MSE of the pure premium").** Exploration, 2026-12-04; explains Finding 71's sweep.
   Both pricers are `f(N) + g(N)·T` (`T` total claims). Given the count `N`, if the frequency predictor is
   `E[φ | N]` and `φ` is independent of the severity side, the best such pricer is `φ̂ψ̂` with ψ̂ the BS
   severity: `MSE(c₀ + c₁T) = MSE(φ̂ψ̂) + E(φ̂ψ̂ − c₀ − c₁T)²`. Poisson–gamma enters only through
   `φ̂_BS = E[φ | N] = (α + N)/(β + W)` (conjugacy; a hypothesis in Lean). **Equality:** with `k = σ²/τ_Y²`,
   `φ̂ψ̂ = (α + N)(k m_Y + T)/((β + W)(N + k))`, the totals pricer `(α m_Y + T)/(β + W)` iff `k = α`, i.e.
   `CV(ψ) = CV(φ)·σ/m_Y` (the sweep's CV(φ) = 1, σ/m_Y = CV(ψ) is one point of this surface; checked
   numerically at others). **Counterexamples (non-conjugate):** Poisson counts, two-point prior (5% of cohorts
   at 5.4× the mean rate, CV(φ) 1, CV(ψ) 1, σ/m_Y 0.3, `λ̄W = 1`): ratio product/totals 1.027 (1.086 at
   CV(ψ) 4); negative binomial counts given φ (size 2), gamma prior: up to 1.003 (9 of 864 worlds above 1).
   For practice: with roughly gamma-shaped heterogeneity, split; a heavy "few bad risks" mix can make the
   totals slightly better, by a few percent.
   **Extension to conjugate counts (2026-12-04; Lean `FreqSev.split_le_affine_of_condExp_affine`,
   `integral_sq_sub_le_affine_of_condExp`; file renamed `FreqSevConjugate.lean`).** If the frequency posterior mean
   is affine in `N`, it is the BS frequency (frequency-only case `S = 1`, `T = N`) and the split price beats every
   price affine in the totals; needed beside it: rate and severity uncorrelated given the counts. Diaconis &
   Ylvisaker (1979): in a one-statistic exponential family that linearity holds exactly under the conjugate prior,
   so the ranking covers Poisson–gamma, binomial–beta, negative binomial with size ∝ exposure and a beta prior on `p`,
   and COM-Poisson with `ν` known (Kadane et al. 2006). Sweeps: worst ratio 0.99994 (NB–beta) and 0.9994
   (binomial–beta) in the first sweep; S116 (exact sums, 630 conjugate worlds) never above 1, reaching 1.00000 at
   equality-type points. The 1.003 counterexample used a **non-conjugate** gamma prior on the NB mean (S116: 1.0024,
   2 of 162 worlds). Conjugacy: Poisson–gamma proved (2026-12-08, distribution layer `Credibility/Distribution/FreqSevPoissonGamma.lean`: from the joint law `P(N = k, φ ∈ A) = ∫_A gammaPDF(α, β, x) Po(Wx){k} dx`, `E[φ | σ(N)] = (α + N)/(β + W)` a.s., `FreqSev.condExp_rate_eq_poissonGamma`; `hpost` form `condExp_rate_eq_affine_poissonGamma`; Bühlmann–Straub frequency `integral_sq_sub_le_affine_of_poissonGamma`); binomial–beta and NB–beta proved (2026-12-08, `Credibility/Distribution/FreqSevConjugatePriors.lean`: `p ~ Beta(a, b)`, `N | p ~ Bin(m, p)`, `E[p | σ(N)] = (a + N)/(a + b + m)`, `FreqSev.condExp_eq_binomialBeta`; `N | p` negative binomial with size `rW`, rate `φ = r(1 - p)/p`, `E[φ | σ(N)] = r(b + N)/(a + rW - 1)` for `a > 1` (`a ≤ 1` gives `E φ = ∞`), `FreqSev.condExp_eq_negBinomialBeta`; the step from atoms to `E[· | N]` is the shared distribution-free `condExp_comap_nat_eq_of_setIntegral`); COM-Poisson still enters as the hypothesis `hpost`. Two-statistic families (zero-modified
   counts, COM-Poisson with uncertain `ν`) fall outside. S117 (exploration, zero-inflated Poisson, π known, gamma λ):
   split with two-statistic credibility on (N, claim-free policies) never lost (432 worlds); BS on N alone lost once
   by 0.0001; the two-statistic credibility is within 1% of E[φ | N, Z] at λ̄ ≤ 0.2 but up to 118% worse at λ̄ = 2
   (the Bayes premium uses N/(W − Z)). Logged, not chased.
   **Cross term settled (S118, 2026-12-04): split with the best affine frequency in (N, Z) can lose.** Exact identity,
   an instance of Lean `FreqSev.integral_sq_sub_eq_add_of_condMean` (`F̂ := E[φ | N, Z]`, `u = φ̂a`, `v = φ̂b`): for any
   frequency `φ̂(N, Z)`, `MSE(φ̂ψ̂) = MSE(E[φ | N, Z]·ψ̂) + E[ψ̂²(E[φ | N, Z] − φ̂)²]`, with `E[ψ̂² | N] = m_Y² + τ_Y² z_Y(N)`.
   The first term is ≤ totals (the theorem with n = σ(N, Z)); the second is the frequency's miss, weighted towards
   cohorts with many claims, and can exceed the margin. **Counterexample:** zero-inflated Poisson, π 0.9, gamma λ with
   mean 1 and CV 3, W = 40, CV(ψ) 4, σ/m_Y 10: ratio 1.016 (BS on N 1.022; Bayes 0.598). Not cured by fitting the
   affine frequency with weight `E[ψ̂² | N]` (up to 1.004, π 0.9, λ̄ 0.2, CV(λ) 3, W 40). Losses need heavy-tailed
   heterogeneity: none at CV(λ) ≤ 1 (6400-world sweep, CV(ψ) up to 4). Adding the claiming policies' mean
   `N/(W − Z)` as a third statistic brings the split within 1% of Bayes and it never lost (6400 worlds), but its
   posterior mean is not affine in (N, Z, N/(W − Z)) either, so no guarantee. For practice: split with (N, Z) is safe
   at ordinary heterogeneity; with very skewed rates add the ratio statistic.
   **Fix: credibility on a span containing both pricers (S119, 2026-12-05; Lean `FreqSev.span_le_split_and_totals`,
   `span_le_blend`, general `Core.integral_sq_portLin_sub_le_of_normal`).** The best linear predictor of φψ in
   `{1, T, ψ̂, Nψ̂, Zψ̂}` (normal equations of the raw second moments) beats the split price with every frequency affine in
   `(N, Z)`, every price affine in the totals and every blend `α·split + (1 − α)·totals`: a projection, no conjugacy or
   independence, only second moments. BS severity gives `(N + k)ψ̂ = k m_Y + T`, so `Nψ̂` is redundant and the span is
   `{1, T, ψ̂, Zψ̂}` (singular Gram matrix; the theorem allows it). S119 (S118's 486 worlds): span never above 1 (max 0.9984),
   up to 11% below the better of split and totals; the counterexample 1.016 → 0.927 (best blend 0.997, Bayes 0.598). For
   practice: price on the span (one regression of the pure premium on four columns) when the frequency side needs two
   statistics; it can't lose to either pricer. The remaining gap to Bayes needs a nonlinear statistic or a distribution.
   **Closed form of the span pricer (2026-12-05; Lean `FreqSev.condExp_mul_bsSev`).** Write `μ₂ = m_Y² + τ_Y²`,
   `k = σ²/τ_Y²`, `z_Y(N) = N/(N + k)`, `a(N) = m_Y² + τ_Y² z_Y(N)`. Given the counts (severity independent of the
   frequency side) every moment of `u = (1, T, ψ̂)` and `ψ` is closed form: `E[T | N] = N m_Y`, `E[T² | N] = Nσ² + N²μ₂`,
   `E[ψ̂ | N] = m_Y`, and the BS normal equations `E[Tψ̂ | N] = E[Tψ | N] = Nμ₂`, `E[ψ̂² | N] = E[ψ̂ψ | N] = a(N)`. The
   regressors are `r = L(N, Z)u` with rows `L = (1,0,0), (0,1,0), (0,0,1), (0,0,N), (0,0,Z)`, so
   `G = E[L M(N) Lᵀ]`, `M(N) = [[1, N m_Y, m_Y], [N m_Y, Nσ² + N²μ₂, Nμ₂], [m_Y, Nμ₂, a(N)]]`, and
   `h = E[r φψ] = (m_Y E φ, μ₂ E[Nφ], E[a(N)φ], E[N a(N)φ], E[Z a(N)φ])`, `E(φψ)² = μ₂ E φ²`. So the span pricer needs
   the severity's three numbers `(m_Y, τ_Y², σ²)`, moments of `(N, Z)`, and the rate only through `E[φ g(N, Z)]` for
   `g ∈ {1, N, a(N), N a(N), Z a(N)}` (h: estimable from next period's counts, `E[N′ g(N, Z)]/W′`; a Robbins-type
   identity for these is in `studies/literature.md` §10ar). Proved in Lean: `E[Tψ̂ | N] = N μ₂` (`condExp_mul_bsSev`), `E[ψ̂ | N] = m_Y` (`condExp_bsSev`) and
   `E[ψ̂² | N] = a(N)` (`condExp_sq_bsSev`), from the first two conditional moments of `T`; the entries with `ψ` itself
   (`E[ψ̂ψ | N]`, `E[Tψ | N]`) are not formalized: `FreqSevConjugate.lean` has no `ψ`.
   **Under zero-modified (a, b, 1) counts of fixed shape (a distributional assumption), (N, Z) is sufficient (2026-12-05; proved in Lean for finite priors, `Credibility/Distribution/FreqSevSufficiency.lean`: factorization `prod_zmPmf_eq`, sufficiency `postMean_eq_postMeanNZ` / `postMean_eq_of_stats_eq`, Poisson/NB/binomial as instances, and the uncertain-shape counterexample `postMean_ne_of_uncertain_shape`: NB, θ = 1/2, r ∈ {1, 2}, counts (1, 3) vs (2, 2), posterior means of r 5/3 vs 22/13).** Bridged to Mathlib's conditional expectation (`condExp_eq_postMean`: for a finite prior, `E[φ | counts] = postMean(counts)` a.s.), and so (`split_le_affine_of_zeroModified`) **under zero-modified counts of fixed shape, the split pricer with the Bayes frequency of (N, Z) never loses to Bühlmann–Straub on the totals, without conjugacy**; the losses above (S118) are of the best *affine* frequency. The span theorem itself is distribution-free; this only says why its statistics lose no information for that family. A cohort of
   `W` policies with iid counts from a zero-modified (a, b, 1) law: `P(0) = p₀ᴹ`, `P(k) = (1 − p₀ᴹ)p_k/(1 − p₀)` for
   `k ≥ 1`, with `p_k/p_{k−1} = a + b/k`. With the shape `b/a` fixed (NB and ETNB size `r = 1 + b/a`, binomial `m`) or
   `a = 0` (Poisson), `p_k ∝ c(k)θᵏ` on `k ≥ 1` (θ = a, resp. b), so the likelihood is
   `(p₀ᴹ)^Z · ((1 − p₀ᴹ)/B(θ))^(W − Z) · θ^N · Π c(N_i)`: by factorization `(N, Z)` is sufficient for `(p₀ᴹ, θ)`, so
   `E[φ | all counts] = E[φ | N, Z]` for every prior, and the span's frequency statistics lose no information (zero-
   inflated, zero-truncated, logarithmic, ETNB included). Not sufficient if the shape is uncertain (a third statistic,
   e.g. `Σ log Γ(N_i + r)`). The span is linear in `(N, Z)`, so what remains is S118's nonlinearity, not lost data.
   **Fitted from data, the span does not pay (S120, 2026-12-05; the app's layers world, `app/layers.js` `spanFit`).**
   Coefficients by held-out-year regression on the fitted pricers (stacking) tie the product in an ordinary world
   (Δ −0.010 ± 0.014 of the totals' MSE) but lose to it by 10–50% (2.3–3.2 SE) in zero-inflated worlds with CV(λ) 3
   (π 0.9, J 200 cohorts of 40 policy-years), the region where S119's known-coefficient span gains most. Even
   coefficients regressed on the true levels over 40 000 cohorts lose out of sample in 3 of 4 such worlds: a few extreme
   cohorts drive the projection (the forecast-combination puzzle). With fitted pricers S118's loss also disappears:
   the product beats the totals in all of them (0.72–0.93). For practice: price with the product; the span is
   a known-moment result.
   **By the closed form, it pays only on large portfolios (S121, 2026-12-05; `studies/runs/span-fitted.js`, column
   `closed`).** G from the fitted `(m_Y, τ_Y², σ²)` and each cohort's `(N, Z)`, h = `E[φ g(N, Z)]` from a held-out
   year's claim rate against g on the other years, fold prices averaged: better than stacking in 3 of S120's 4 skewed
   worlds (0.78–0.95 against 1.03–1.23 / totals; at severity CV 2, 1.29 against 1.01: a few draws blow up), but at J 200,
   T 5 never better than the product (Δ +0.02 to +0.49, all within 1.5 SE).
   With 10 years it is ahead: 0.72 against 0.86 (J 200), 0.82 against 0.90 at J 1000 (Δ −0.084 ± 0.022). With the true
   rates in h it beats the product at every size, so the gap is the noise of the counts target. For practice: the
   product on typical portfolios; the closed-form span only with thousands of cohort-years of policy-level counts.
   *Credit:* not found (register N12); closest work logged: Boucher & Denuit (2008), Oh et al. (2020), Frees (2003).
   Short step for the conjugacy it uses: Diaconis & Ylvisaker (1979).
   *Note 2026-12-28:* with a conjugate prior for the severity too, split is the Bayes premium and the ranking is
   immediate; what the statement adds is that two moments of the severity suffice. Whether that is a short step is
   open (§10ez). <!-- novelty: N12 2026-12-28 -->
73. **Split frequency × severity loses to BS on the totals by at most the severity's heterogeneity times the
   frequency credibility's miss of the Bayes frequency, for every count law (proved; Lean
   `FreqSev.split_le_totals_add`, `integral_sq_mul_bsSev_sub_le`, `integral_sq_sub_condExp_le_affine`, file
   `FreqSevLoss.lean`). For mixed Poisson counts no ranking beyond the gamma mixing law (numerical counterexample,
   S122).** 2026-12-06; settles Finding 72's open question for mixed Poisson counts.
   **Statement.** `φ̂` the BS (best affine) frequency in `N`, `φ̄ = E[φ | N]`, `ψ̂ = a + bT` a severity predictor with
   weights known to the counts, normal equations given `N` and `E[ψ̂ | N] = m_Y`, `E[T | N] = m_Y N`, rate and severity
   uncorrelated given the counts (Finding 72's conditions, with `φ̄`). Then for every price `c₀ + c₁T`:
   `E(φ̂ψ̂ − φψ)² ≤ E(c₀ + c₁T − φψ)² + E[(φ̂ − φ̄)²(ψ̂ − m_Y)²]`, and with BS severity the excess is
   `τ_Y² E[z_Y(N)(φ̂ − φ̄)²] ≤ τ_Y² E(φ̂ − φ̄)²`. **Why:** both prices pay their distance to `φ̄ψ̂` (Finding 72's
   identity); the split's is `m_Y² E(φ̂ − φ̄)²` plus the excess; the totals' is at least that of its mean given the
   counts, `c₀ + c₁m_Y N − m_Y φ̄`, an affine function of `N` against `m_Y φ̄`, hence at least `m_Y² E(φ̂ − φ̄)²` (the
   best affine predictor of `φ` is the best affine predictor of `φ̄`, Pythagoras). Special cases: conjugate
   frequency (`φ̂ = φ̄`, Finding 72) and homogeneous severity levels (`ψ̂ = m_Y`, `bs_counts_lt_totals`, Finding 70).
   **Ratio cap (derived, not formalized):** `MSE(totals) ≥ MSE(φ̄ψ̂) ≥ μ₂ E Var(φ | N)` (given `N`,
   `E[(φ̄ψ̂ − φψ)² | N] = μ₂ Var(φ | N) + φ̄²(μ₂ − a(N))`), so
   `ratio ≤ 1 + CV(ψ)²/(1 + CV(ψ)²) · E(φ̂ − φ̄)²/E Var(φ | N)`: the frequency credibility's relative excess over Bayes,
   damped. Poisson–lognormal with CV(φ) 0.5: excess 0.03–1.6%, cap ≤ 1.0033 at the worst point found.
   **Mixed Poisson.** `E[φ | N]` affine in `N` characterizes the gamma mixing law (Johnson 1957, 1967; literature
   §10as), so Finding 72's route covers Poisson–gamma only. With known collectives,
   `MSE(split) = μ₂τ_F²(1 − z_F) + τ_Y² ∫ h dG`, `h(φ) = E[k/(N + k)(2φφ̂(N) − φ̂(N)²) | φ]`, while `MSE(totals)` depends on
   the mixing law `G` only through its mean and variance: at fixed two moments the comparison is linear in `G`
   (losses come from its shape, not its spread). **Counterexamples (S122, exact sums):** two-point (Finding 72) 1.0278
   and 1.0863 (bounds hold: excess 0.034 against 0.160; cap 1.32); **Poisson–lognormal**, the standard smooth
   non-conjugate mix: CV(φ) 2, `λ̄W` 0.5, CV(ψ) 4, `σ/m_Y` 0.1: 1.045; CV(φ) 1.25: 1.027 (same corner). With
   CV(ψ) ≤ 1 and per-claim CV ≥ 1 it never exceeded 1.0000 (CV(φ) up to 2, `λ̄W` 0.2–20); ratio 1 exactly near
   Poisson–gamma's equality surface `k = 1/CV(φ)²`. Losses need heavy rate heterogeneity **and** `k = σ²/τ_Y²` small
   (claims within a cohort far more alike than cohorts' mean severities). For practice: with ordinary severity
   (per-claim CV ≥ 1, CV(ψ) ≤ 1) split; in the corner the loss is capped by the frequency's excess over Bayes, which a
   fitted mixing law (or Finding 72's span) can estimate.

74. **With past cells at two loadings the predictor no longer splits as `b'/a` times a single-loading factor
   predictor plus the level predictor; the split that survives is in rescaled data (proved; Lean
   `Factor.blupL_ne_smul_add`, `Factor.predMseL_rescale`, `Core.blup_eq_zero_iff`, `Core.predMse_congr`, files
   `Factor.lean`, `Blup.lean`).** 2026-12-06; S129-S130 thread.
   **One loading** (`blupL_eq_smul_add`): past at `a`, target at `b'`: `d* = (b'/a) d*(ℓᶠ_a, 0) + d*(ℓˡᵉᵛ, x₀)`, the
   factor predictor does not see the target's loading. **Two loadings, counterexample:** one unknown mean (`X = 1`),
   two cohorts observed in the same month `t₀` at lags with loadings `1` and `2`, target in later months with
   `(Γβ)_{t₀} ≠ 0`. With any common loading `a` the factor moves both cells alike, `ℓᶠ_a ∈ span(1)`, and the mean
   absorbs it: `d*(ℓᶠ_a, 0) = 0`. The true factor part `ℓᶠ = (1, 2)·(Γβ)_{t₀}` is not constant, so its predictor is
   not `0`: no `s`, `a` give `d* = s d*(ℓᶠ_a, 0) + d*(ℓˡᵉᵛ, x₀)`. The spread between lags identifies the factor.
   **What survives:** linearity in `b'` (trivial, `Core.blup_smul_add`) and the rescaled form: `x'ₚ = xₚ/aₚ` has unit
   factor loadings, `d* = E d'` (`blupL_eq_rescale`) and the same error,
   `mse(K, ℓ, v; d*) = mse(EKE, Eℓ, v; d')` (`predMseL_rescale`); noise, shock and level parts become `E(·)E`.
   **For practice:** with several development lags in the data, don't scale a single-lag factor forecast by
   `L_target/L_past`; rescale each cell by its own loading and run the ordinary predictor on that.

75. **Ignoring the lag loadings costs at most the covariance misfit on the naive weights, and no bound in
   `max |aₚ − 1|` alone holds (bound proved, counterexample numeric; Lean `Factor.predMseL_naive_sub_le`,
   `Core.predMse_sub_blup_le`, `Core.predMse_sub_blup_le_of_misspec`, files `Factor.lean`, `Blup.lean`).**
   2026-12-06; S129-S130 thread, after 74.
   **Bound (any design `X`, no observed cell in the target's months):** the naive predictor `d₁` (every loading `1` in
   `K` and `ℓ`), used where past cell `p` loads with `aₚ` and the target with `L_{j₀t}`, loses against `d*` at most
   `Σₚ (wₚ/sₚ²) gₚ²`, `g = (diag(a)Γ_c diag(a) − Γ_c)d₁ − (ℓᶠ(L) − ℓᶠ(1))`. In words: `gₚ` is how wrong the naive
   model is about the covariance of cell `p` with the naive prediction error, counted with the cell's volume over
   its within variance. Core form: any unbiased `d` loses at most `Σ gₚ²/Nₚ`, `g = Kd − ℓ − Xc`, any diagonal
   `0 < N ⪯ K`; for weights `d'` fitted under `(K', ℓ')`, `g = (K − K')d' − (ℓ − ℓ')`.
   **Counterexample to a bound in the loadings alone:** one cohort at months 1, 2, target month 3, `X` empty,
   factor `f₁ = z₁`, `f₂ = z₁ + εz₂`, `f₃ = f₂ + M(f₂ − f₁)` (`z` iid unit), `ε = 0.1/M`, process noise
   `10⁻³ε²` per cell, past loadings `(1.05, 1)`, target loading `1`. The naive weights are `≈ (−M, 1 + M)`: they
   extrapolate the month-to-month change. With `M = 100`: `d₁ ≈ (−99.8, 100.8)`, loss `≈ 24.6·Var Y`
   (`(0.05M)²·Var f₁`), while `mse(d*) ≈ 2·10⁻⁵·Var Y`. So the loss is `δ²` times the squared naive weights, not
   `δ²` times `Var Y`: no `C` gives loss `≤ C max|aₚ − 1|² Var Y`. Corner of parameter space (nearly singular
   `Γ` across the observed months, little noise), but it names the mechanism.
   **For practice:** if the naive weights are moderate (no big offsetting weights between lags), ignoring
   loadings within `±δ` costs `O(δ²)` times the factor variance on those weights; if the naive predictor uses
   large opposite-signed weights across lags, fit the loadings (or rescale, Finding 74) before trusting it.

76. **Bornhuetter–Ferguson, chain ladder and Benktander are one credibility blend; the BLUP of the ultimate
   weights CL by `Z* = p·Cov(V, R)/((1 − p)·Var R)` (proved; Lean `Benktander.bestZ_eq`, `bestZ_optimal`,
   `bestZ_bf`, `bestZ_cl`, `bestZ_noise`, `bestZ_noise_le_one`, `bestZ_mack`, `bestZ_biased`, file `Benktander.lean`).**
   2026-12-06; owner question after S131 (`notes/card-data.md`, "Bornhuetter-Ferguson and the unearned part").
   **Setup (one accident row, moments only):** reported `R`, unseen `V`, ultimate `U = R + V`, `E R = pμ`, `E U = μ`,
   `r = Var R`, `c = Cov(R, V)`. CL `R/p` and BF `R + (1 − p)μ` both have mean `μ`, so `Z·CL + (1 − Z)·BF` is the
   thesis's eq. (7) blend (CL as cohort estimate, BF as portfolio estimate, `U` as target). Every affine predictor with
   mean `μ` is such a blend (`Z = p(β − 1)/(1 − p)` for slope `β`), so the best `Z` is the BLUP with known prior mean.
   **Result:** `Z* = (Cov(V,R)/Var R) / ((1 − p)/p)`: the regression slope of unseen on seen against the slope CL
   implies. `c = 0` gives BF (`Z* = 0`, iff); `R = pU` gives CL (`Z* = 1`). With `R = pU + ε`, `Var U = τ²`,
   `Var ε = σ²`, `Cov(U, ε) = 0`: `Z* = p(p(1 − p)τ² − σ²)/((1 − p)(p²τ² + σ²))`, always `≤ 1`, `≥ 0` iff
   `σ² ≤ p(1 − p)τ²`. Mack (2000)'s scaling `σ² = p(1 − p)s²` gives `Z* = p(τ² − s²)/(pτ² + (1 − p)s²)`, his
   `p/(p + t)`, `t = s²/(τ² − s²)`. Benktander (GB) is the blend at `Z = p`.
   **Wrong prior:** with `μ̂ = μ + δ` the MSE gains `((1 − Z)(1 − p)δ)²` and the best weight becomes
   `(r·Z* + p²δ²·1)/(r + p²δ²)`: a credibility mix of `Z*` and CL, so prior bias pulls towards chain ladder.
   **Random prior (2026-12-09, `bestZ_randomPrior`):** a prior `U₀` independent of `R, V` with `E U₀ = E U`, `Var U₀ = v₀`
   gives the same weight with `δ² = v₀` (`randomPrior_eq_biased`): this is Mack (2000) Thm 2 and Hürlimann Thm 4.1
   (`studies/literature.md` §10bk), so the bias pull is known, as prior variance.
   **Against S131** (paid, ex post `Z*_a` = 0.13, 0.44, 0.76 at `p_a` = 0.24, 0.54, 0.71; ≈ 1 at lags 4-6, 1.08 at
   lag 5): the rise with `p` is what the formula gives. Under Mack's scaling with a constant `κ = s²/τ²` the formula
   says `Z*/p = (1 − κ)/(κ + p(1 − κ))` *falls* with `p`; the data's `Z*/p` rises (0.54, 0.81, 1.07). Backed out, the
   implied `κ` falls from 0.62 (lag 1) to 0.41 and 0.18. Two readings, not separated by one triangle: the noise of
   the reported share shrinks faster than `p(1 − p)`, or (S131's own reading) the BS prior missed the 1993-95
   downturn, and the bias term pulls the later lags to `Z ≈ 1`; a `Z* > 1` (lag 5) is impossible under uncorrelated
   noise without bias, so at least there the bias reading is needed (or noise correlated with the ultimate).
   **For practice:** the BF/CL weight is not a convention: it is a covariance ratio the cell model can estimate
   (`λ_a`, `τ²`, `σ²` of the joint fit, not built); Benktander's `Z = p` is right only on the curve
   `κ = (1 − p)/(2 − p)`; and a doubtful prior is a reason to move towards CL, by the amount above.
   **Moment layer (proved, `BenktanderMoments.lean`):** for any square-integrable `R`, `V` with these second moments
   the six blend moments are the actual covariances of `R/p`, `R + (1 − p)μ`, `U` (`var_cl` … `cov_bf_ult`, via
   `ProbabilityTheory.covariance_affine_affine`); with `E R = pμ`, `E V = (1 − p)μ`, `Z*` minimises the true MSE
   among blends and among all `μ + β(R − pμ)` (`bestZ_mse_optimal`, `bestZ_mse_le_affine`).
   **Multi-cell form (proved, `BenktanderCells.lean`):** in `Factor`'s cell model (loadings per cell), `R` = sum of
   row `j₀`'s observed cells (indicator `s = Factor.seen`), `V = Σₜ bₜX_{j₀t}`: `Z* = p·sᵀℓ/((1 − p)·sᵀKs)` with
   `K = KL`, `ℓ = ellL` (`Factor.benktander_bestZ`), `sᵀKs > 0` from `KL_posDef` (`seen_var_pos`), and for random
   cells with those covariances the blend at `Z*` minimises the true MSE (`Factor.Cells.benktander_mse_optimal`).
   **Plug-in (proved, `BenktanderEstimation.lean`, 2026-12-06):** `sᵀKs` and `sᵀℓ` are fixed linear combinations of
   table entries (`seen_KL_seen_eq`, `seen_ellL_eq`; `ℓ` on future cells `(j₀, t)`). Given the factor's shape
   `Γ = γΓ₀` and loadings per cohort, the table is linear in `(γλλᵀ, C, s², τ²)`, so Henderson III / MINQUE
   (`henderson_factor_unbiased`) plugged in gives unbiased `seenVarHat`, `seenCovHat` for every fixed effect (the
   development pattern goes in the design `D`, forms with `QD = 0`), via the general `Model.henderson_plugIn_unbiased`;
   `benktanderZHat = p·seenCovHat/((1 − p)·seenVarHat)` is `Z*` with each moment replaced by an unbiased estimate
   (`Factor.benktander_bestZ_plugIn`), and with forms supported on the observed cells it reads only the triangle
   (`benktanderZHat_eq_of_support`). Not covered: the ratio is not unbiased and its denominator can be `≤ 0`; loadings
   per development lag (`L j t`, as in `benktander_bestZ`) make the factor part quadratic in the loadings, so the
   plug-in is stated for loadings per cohort only; `p` is still given (from the pattern); Henderson's nonsingularity
   on a triangle fails (Finding 77).
   Literature (§10ax): Mack (2000) and Hürlimann (2009) give `Z` in closed form under their scaling; Saluz, Bühlmann &
   Gisler (2014) estimate still-to-come shares and a credibility CL/BF weight jointly; none checked for a
   distribution-free unbiased moment plug-in of this kind (abstracts only).
   *Correction 2026-12-27:* the weight `Z*` and the reading of BF, CL and Benktander as one blend are **not ours**. Mack (2000),
   Theorem 2, gives `c* = (p/q)(cov(C, R) + pq Var U₀)/(Var C + p² Var U₀)` from second moments only; with a fixed prior
   (`Var U₀ = 0`) that is `Z*`. The register had the whole blend as "not found" (N13), although our note on Mack of
   2026-12-09 (`studies/literature.md` §10bk) already gave the formula. What stays open as ours is the moment plug-in from a triangle.
   *Credit:* known (the weight `Z*`, and BF, CL and Benktander as cases of one blend: Mack (2000), Theorem 2 with `Var U₀ = 0`; Neuhaus (2026), eq. (8), for the Bühlmann–Straub case); not found (the unbiased moment plug-in from a triangle, register N13).

77. **On a paid triangle the plug-in `Z*` of Finding 76 has no nonsingular Henderson system (proved; Lean
   `Factor.hendersonMat_triangle_det_eq_zero`, `hendersonMat_shape_det_eq_zero_of_const_on`,
   `Model.hendersonMat_det_eq_zero_of_support`, file `BenktanderEstimation.lean`).** 2026-12-06.
   Expected: with means "accident-year level × pattern" (or row + column), shape `Γ₀` = AR(1) with known `φ`,
   cells `j + t ≤ N`, MINQUE / Henderson III on the triangle is nonsingular for a few years, as
   `Factor.benktander_bestZ_plugIn` assumes (`hH`). Found: never, for any `N`, `Γ₀`, volumes, design or forms reading
   only the triangle. **Counterexample:** the newest year `N` is observed in one cell `(N, 0)`. Restricted to the
   triangle its tables `Eₙₙ ⊗ I` (for `C_NN`) and `Eₙₙ ⊗ diag(1/w)` (for `s_N²`) are both the single entry at
   `((N,0),(N,0))`, so `c = e_{s_N²} − e_{C_NN}/w_{N0}` gives `Σ cₗVₗ = 0` on the triangle and `Hc = 0` for every
   form supported there. (`A_NN = γλ_N²` sits in the same entry, so it is lost too when `Γ₀(0,0) ≠ 0`.) More
   generally, any cohort observed at one volume only is singular (`…_of_const_on`, the triangle version of
   `hendersonMat_shape_det_eq_zero_of_const`). **Why it matters for `Z*`:** for the newest year
   `Var R = A_NN + C_NN + s_N²/w + τ²` is identified only as a sum, but `Cov(V, R) = Σ_{t ≥ 1} b_t(A_NN Γ₀(0,t) + τ²)`
   needs `A_NN` apart: the row where BF matters most is the one the triangle cannot fit with per-cohort parameters.
   **Design:** under the additive design (row + column) the row block `I ⊗ 11ᵀ` is `D_row D_rowᵀ`, so `τ²` is lost
   as well (the mechanism of Finding 27, `Model.hendersonMat_det_eq_zero_of_design`; not instantiated in Lean for this
   design). Under "level × known pattern" (`D` = row indicator × `pₜ`) `I ⊗ 11ᵀ` is not of that form unless `p` is
   flat; not pursued, since the newest-year dependence already decides the question.
   **For practice:** the per-cohort parametrization (`Par J`) is too rich for a triangle; a plug-in needs pooling
   (loadings or `C`, `s²` shared or structured across cohorts, or the newest year's loading taken from exposure),
   i.e. a smaller `Par`. Answered by Finding 78: four pooled parameters suffice.

78. **Pooled, the triangle is enough: Henderson III is nonsingular and the plug-in `Z*` is unbiased moment by
   moment (proved; Lean `Factor.hendersonMat_pool_triangle_det_ne_zero`, `…_ar1_det_ne_zero`,
   `Factor.benktander_bestZ_plugIn_pool_triangle`, file `BenktanderPooled.lean`).** 2026-12-06. Answers Finding 77's
   open question. **Pooled set:** loadings `λⱼ` given (exposure), `Γ = γΓ₀` with `Γ₀` known (AR(1), known `φ`),
   `C = c·I`, `sⱼ² = s²` for all years, and `τ²`: four parameters, table
   `γλᵢλⱼΓ₀(t,s) + δᵢⱼδₜₛ(c + s²/wᵢₜ) + τ²δᵢⱼ` (`covG_zero_eq_pool`). **Design:** `E X_{jt} = μⱼpₜ`, level per
   accident year × known pattern (`levelPattern`). **Result:** for every `N ≥ 2` four rank-one forms
   `Xₐ(p₁X_{j0} − p₀X_{j1})` (a cell times a within-year contrast, free of `μⱼ`, all cells on the triangle) give
   `det H ≠ 0` if `λ_{N−1}λ_N ≠ 0`, `Γ₀(0,0)p₁ ≠ Γ₀(0,1)p₀` (AR(1): `p₁ ≠ φp₀`), `p₁ ≠ p₀`, `p₁ ≠ 0`, and
   `w₀₀ ≠ w_{N−1,0}`. **Why it works:** the newest cell `(N,0)` against year `N−1`'s contrast sees only the
   factor (`γ`); cell `(0,2)` against year 0's contrast sees `τ²(p₁ − p₀)`; cells `(0,0)` and `(N−1,0)` against
   their own year's contrast see `p₁(c + s²/w)` at two volumes, separating `c` from `s²`. So volumes may be
   constant within a year (typical: one exposure per accident year) as long as they differ between years.
   **Plug-in:** with these forms `seenCovHatPool`, `seenVarHatPool` are unbiased for `Cov(V, R)`, `Var R` for every
   level `μⱼ`, and `benktanderZHatPool` is a function of the triangle alone. **Caveats:** the forms are a sufficient
   choice, not MINQUE (no efficiency claim); the ratio is not unbiased and its denominator can be `≤ 0`; pooling is
   an assumption (a year with its own `C` or `s²` biases the plug-in); a flat pattern loses `τ²` (Finding 27:
   then the design is a row indicator). **For practice:** a usable BF/CL weight from one triangle needs about four
   pooled moments, and the newest year's weight is then borrowed from its covariance with the year before.
   Not done: REML iteration and the variance of `Ẑ` (MINQUE: Finding 79), loadings estimated rather than given.

79. **Pooled MINQUE on a paid triangle: nonsingular for every prior, but on other conditions than Finding 78
   (proved; Lean `Factor.minque_pool_obs_det_ne_zero`, `Factor.minque_pool_triangle_det_ne_zero`,
   `Factor.minque_pool_triangle_unbiased`, file `BenktanderMinque.lean`).** 2026-12-06. Same pooled model and design
   as Finding 78, restricted to the cells `j + t ≤ N` (`obsTable`, `obsDesign`), any prior `W ≻ 0` there.
   **Mechanism:** MINQUE's forms `RVₖR` are invariant on both sides, so they see the table only through pairs of
   contrasts (`Model.dotProduct_mulVec_eq_zero_of_minqueR`); a contrast has `Σₜ pₜaⱼₜ = 0` in every year, so with
   `p₀ ≠ 0` the newest year's single cell `(N,0)` is in none. Finding 78's `γ` route (newest cell against year
   `N−1`'s contrast) is closed. **Result:** with `u = (p₁, −p₀)` on lags 0, 1, MINQUE is nonsingular (so unbiased
   for `γ, c, s², τ²` for every level `μⱼ`) if `p₀ ≠ 0`, `p₁ ≠ p₀`, `λ₀λ_{N−1} ≠ 0`, `uᵀΓ₀u ≠ 0` (AR(1) with
   `|φ| < 1`: always, as `p ≠ 0`) and `p₁²/w₀₀ + p₀²/w₀₁ ≠ p₁²/w_{N−1,0} + p₀²/w_{N−1,1}` (constant volume per
   year: `w₀ ≠ w_{N−1}`). **Why:** `u₀ᵀSu_{N−1}` crosses years, so only the factor: `γ`; `u₀ᵀSu₀ − u_{N−1}ᵀSu_{N−1}`
   is `s²` times the difference of `u`'s noise; the year-0 contrast `p × 1 = (p₁−p₂, p₂−p₀, p₀−p₁)` on lags 0–2 is
   orthogonal to `1`, so it sees `c` alone; then `u₀ᵀSu₀ = τ²(p₁−p₀)²`. **Counterexample to Finding 78's conditions
   for MINQUE:** `N = 2`, `λ = (0, 1, 1)`, AR(1) `φ = 0.5`, `p = (1, 0.6, 0.3)`, year-0 volumes all `2`, year 1
   `(5, 3)`: Finding 78's conditions hold, but year 0 (`λ₀ = 0`, constant volume) sees only `c + s²/2` and `τ²`,
   year 1 has one contrast, year 2 none, so at most 3 independent equations for 4 parameters: singular for every
   prior (numerically: smallest singular value of `H` 6·10⁻¹⁹ against 2·10⁻⁴ with `λ₀ = 1`). Not in Lean (an edge
   case: a zero loading). **For practice:** with positive loadings (exposure), a non-flat pattern and volumes
   that differ between two years, MINQUE on the triangle is unbiased for the four pooled moments, and the newest
   year then enters `Ẑ` only through the fitted table. Not done: REML iteration, the variance of `Ẑ` under normal
   noise. Comparison of MINQUE against the rank-one forms of Finding 78 by simulation: Finding 80 (S132).

80. **Rank-one forms against MINQUE, by simulation (study S132, `studies/runs/pooled-minque.js`; numerical; Lean targets T1, T2 proved).**
   2026-12-06, exploration. Pooled model of Finding 78, paid triangles `N = 5..10`, normal noise. **(i) Variance of the four estimates
   `(γ̂, ĉ, ŝ², τ̂²)`** (exact, `Cov(qₖ,q_l) = 2 tr(QₖΣQ_lΣ) + 4 mᵀQₖΣQ_l m`): Finding 78's rank-one forms are 20-400 times the true value in sd (up to 720 at noise ×1/4), MINQUE with
   `W = I` 0.9-26 times, with `W` at the true table 0.6-18 times; the order holds in all 13 worlds tried. Only MINQUE's variance is free of the level (scaling all four
   variances by `κ` leaves its relative sd unchanged; the rank-one forms get 2 x worse at `κ = 1/4`). **Why (a structural statement, in Lean as T1, T2):** `QD = 0` makes
   `quad Q X` free of `μ` in mean, but a rank-one `Q` has `DᵀQ ≠ 0`, so `quad Q (Dβ + ε) = quad Q ε + βᵀDᵀQε`: the extra term is the cell's own mean times a contrast
   of noise, of variance `βᵀDᵀQΣQᵀDβ` (exact under symmetric noise) and growing without bound in the level (now T2); with both-sided invariance (`QD = 0`, `DᵀQ = 0`, as `RVₖR`) the
   estimate is the same function of `ε` whatever `β` is. **(ii) The plug-in `Ẑ`:** `P(V̂ar R ≤ 0)` for the newest year is 49-52% with the rank-one forms, 38% (`N = 5`) to 0.7% (`N = 10`)
   with MINQUE(`I`), 33% to 0.3% with the true prior; `P(Ĉov ≤ 0)` is 40-55% with MINQUE(`I`). The blend at the (clipped) `Ẑ` is 7-35% above the best blend in MSE, and **never better than the
   fixed Benktander weight `Z = p`** (0.8-1.8%) in the worlds visited, where `Z* ≈ p`; with `φ = 0.9`, `Z* = 0.73 / 1.10` and CL is best (0.7-9%), the plug-in still not (23-36%).
   **Lean targets** (T1 proved 2026-12-06: `Model.quad_add_mulVec_of_invariant`, `Model.henderson_add_mulVec`, `Model.henderson_minque_add_mulVec`, `Factor.benktanderZHatPool_add_mulVec`; T2 proved 2026-12-06 in `BenktanderPooledMoments.lean`: `Factor.quad_rk1_add_mulVec`, `Factor.quadCovTable_rk1Sym`, `Factor.variance_quad_rk1_add_mulVec` (exact: `Var(quad Q X) = Var(quad Q ε) + mₓ²Var(uε_y - vε_{y'})` for noise with mean 0 and zero third moments, no fourth-moment assumption), `Factor.le_variance_quad_rk1_add_mulVec`, `Factor.tendsto_variance_quad_rk1_smul` (to ∞ as `|s| → ∞` at level `sβ` if `mₓ ≠ 0` and the contrast has positive variance)): (T1) for `QD = 0` and `DᵀQ = 0`, `quad Q (X + Dβ) = quad Q X`, hence `Model.henderson (minqueForms W D V) V` and
   `benktanderZHatPool` with these forms are level-free, pointwise, for every noise law (a few lines from `minqueR_mul` and its transpose; check `FactorHenderson.lean`);
   (T2) for a rank-one form `e_x(u e_y - v e_{y'})ᵀ` the level term is `m_x·(uε_y - vε_{y'})` with `m_x = μ_j p_t` the mean of the first cell: under symmetric noise
   its variance `m_x²Var(uε_y - vε_{y'})` adds to the level-free part, so the variance is at least that and grows like `μ_j²`. **Not proved and not claimed:** that MINQUE beats every both-sided-invariant set (only MIVQUE with the true `W` is optimal in that class,
   and only for one linear function of `θ` at a time); any size. **Tested (S133, `studies/runs/pooled-zhat-far.js`): "`Ẑ` never beats `Z = p`" is false when `Z* ≥ 1`** (level-dominated or a persistent strong factor: MINQUE(`I`) `Ẑ` 15-629% excess against `Z = p` 53-1318%) and holds when `Z* ≪ p` (noise-dominated: `Ẑ` 10-42% against `Z = p` and BF 0.1-4.8%). Clipped to `[0, 1]`, `Ẑ` can never beat CL when `Z* > 1` (projection: the clipped weight is never nearer `Z*` than the end of the interval); without the upper clip MINQUE(`I`) `Ẑ` beats every fixed weight in the level-dominated world at `N = 10` (58-75% against CL 214-624%). So the plug-in pays exactly when `Z*` is outside `[0, 1]`-ish and far from `p`, which a fixed rule cannot reach.
   **For practice:** under pooling the usable fit is MINQUE (any prior) and not the hand-picked forms; `Ẑ` from one triangle is too noisy to replace a fixed weight at `N ≤ 8` when `Z*` is near `p` or below it, but beats Benktander when `Z* ≥ 1` (S133): report the
   fixed rules (BF, `Z = p`, CL) next to it, read a `Ẑ` well above 1 as a sign for CL or beyond, and shrink or clip `Ẑ` (not studied). Shrinking `Ẑ` towards `p`: Finding 81 (S134). Not done: REML to convergence; both-sided-invariant rank-two forms; loadings estimated.

81. **Shrinking `Ẑ` towards `p`: no interior `k` in these worlds (study S134, `studies/runs/pooled-zhat-shrink.js`; numerical; Lean target T3 not proved).**
   2026-12-06, exploration. Pooled MINQUE (`W = I`) plug-in `Ẑ` of Finding 80, `Z_k = p + k(Ẑ − p)`, `k ∈ [0, 1]`; six worlds (S132 base, `φ = 0.9`, S133's four), `N = 5..10`, newest year and `N−1`,
   exact blend MSE, 4000 draws. **Proved: nothing new.** **Clean statement (Lean target T3, an Opus chat if wanted):** for any `Ẑ` with `E(Ẑ − p)² < ∞` the MSE of the blend over `k` is a parabola
   (`E(Z_k − Z*)²`, weight `r((1−p)/p)²`) with minimum at `k_opt = (Z* − p)·E(Ẑ − p)/E(Ẑ − p)²`; if `Ẑ` is unbiased for `Z*` with variance `V`, `k_opt = δ²/(δ² + V)`, `δ = Z* − p`: James-Stein with the true `δ`.
   Not applicable as stated to the plug-in: it is biased towards 0 (median 0.13 against `Z* = 0.27` at `N = 7`) and heavy-tailed. **Numerical.** (i) The best `k` on the grid is **0** where `Z* ≲ p` or below (base and noise-dominated worlds, every `N`),
   **1** where `Z* ≥ 1` (level-dominated, persistent factor), and 0.5-0.7 (`N ≤ 7`) then 1 only where `Z* − p = 0.4-1.0` (`φ = 0.9`): a switch in `Z* − p` (threshold between 0.15 and 0.4), `N` entering through the spread of `Ẑ`.
   (ii) A fixed `k = 0.5` is 2-5% against `Z = p` 0.0-1.8% in the base world and keeps 25-40% of `k = 1`'s gain at `Z* ≥ 1`: no single `k` works at both ends. (iii) `k̂ = d²/(d² + V̂)` (`V̂` from the same fit by the delta method and exact normal-theory `Cov(θ̂)`; stable, never negative)
   moves the right way (median 0.1-0.15 at `Z* ≲ p`, 0.9-0.97 at `Z* ≥ 1`) and costs 4-8 x `Z = p` where `Ẑ` does not pay; `V̂` matches the bulk of `Ẑ` (IQR-based), not the tail. A pretest `|d| > 2√V̂` is better in the null worlds, worse where `Ẑ` pays.
   (iv) One REML-style step: small and mixed (`P(V̂ar R ≤ 0)` 10 → 6% in the base world at `N = 7`, up 18 → 20% when noise-dominated; no change at `Z* ≥ 1`). (v) The unclipped mean square is dominated by rare huge `Ẑ` (up to `10⁴-10⁵ %`); clipped to `[0, 1]` is the only usable version.
   **Worlds:** six, normal noise, given loadings, `W = I`. **For practice:** do not ship a shrunken `Ẑ_k` with fixed `k`; report `Z = p` (and CL when `Z*` is believed ≥ 1) and `Ẑ` with `V̂` beside it, or use `k̂` as a compromise that never wins at either end.
   App: no change (PLAN Pending). Not done: REML to convergence; a rule choosing between `p` and `Ẑ` from a data-driven `δ` (pretest thresholds beyond `t = 1, 2`); loadings estimated.
   fixed rules (BF, `Z = p`, CL) next to it, read a `Ẑ` well above 1 as a sign for CL or beyond, and shrink or clip `Ẑ` (not studied). Not done: shrinking `Ẑ` towards `p`; REML iteration; both-sided-invariant rank-two forms; loadings estimated.
82. **The joint blend's γ̂ is not stable at typical J (study S135, `studies/runs/gamma-stability.js`; numerical).** 2026-12-06, exploration, the gate left by Finding 68 ("not yet tested:
   whether `γ̂` is stable on data", `notes/variance-blend.md` §7). `γ̂` (and `κ̄̂₃`) by S114's linear moment equation `E[(X̄ⱼ − μ̂)(σ̂ⱼ² − σ̄²)] = γ + κ̄₃/Wⱼ`, in the Regions world with
   variances that follow means (cohorts differ in claim rate, `σⱼ² ∝ μⱼ`, `γ > 0`: the best case), `J = 10..50`, `T = 3, 5`, volumes 50-1000, 1000 draws per cell: `sd(γ̂)/mean(γ̂)` is
   1.27-2.71 at `J ≤ 20` (every one of 12 cells above 1, the owner's threshold) and 0.91-1.95 at `J = 30..50`; `P(γ̂ ≤ 0)` is 35-69% at `J ≤ 20` and 27-47% at `J ≥ 30`; median `γ̂/γ`
   0-0.7: biased low (the clip `|γ̂| ≤ τ̂β̂` and `κ̄̂₃ ≥ 0` pull it down) and wide. More volume does not fix it: it is `γ`, a covariance of two small things (`τ²` and `β²` against the
   volume noise), that is estimated, and the per-cohort product `(X̄ⱼ − μ̂)(σ̂ⱼ² − σ̄²)` has relative noise of order one. Where `γ = 0` (the engine's Regions world, the Development world,
   which has no cohort-level heterogeneity) `γ̂ ≤ 0` in 48-86%: the fit sees nothing and says nothing. **For practice:** the joint blend with an estimated `γ` is not an app option at these
   `J`; the per-company variance gain on small cohorts (S86, S126, −7 ± 2%; S86's 9% is 3% with today's variance step) comes from the scalar κ form and own variances, which need no `γ`. (Corrected 2026-12-23: S126's part held with eq. (39)'s `τ̂²`; with the default since S167 it is gone in that data, +1.4 ± 3.3%. No `γ` is involved either way.) If someone needs the joint blend, fix `ρ` by
   a prior or use the scalar fallback (S114). **Not tried:** a log or power-`p` joint blend, `J > 50`, a shrunk `ρ̂`. Blueprint remark under Finding 70 (`20-cumulants.tex`).

83. **Fit each cover × layer slice of a triangle alone, per cover or jointly: the chain ladder as a Bühlmann–Straub mean, a
   cross-slice moment estimator, and the break-even (derivation; numerical: `app/slices.js`, `app/slices.test.js`; Lean: the
   estimators' unbiasedness, `SliceEstimation`).**
   2026-12-06, from the Development tab's blocked item (Finding 63's rule needs `T ≥ 2` repeats per cohort and noise
   `S/Wⱼ`; a triangle has one ultimate per accident month). **The bridge:** increment `t` of accident month `j` in slice `k`,
   divided by `wⱼΔpₜₖ`, estimates the month's ultimate per volume `θⱼₖ` with noise `σₖ²/(wⱼΔpₜₖ)` when increments have
   variance `σₖ²·w·ΔF` (the Development world; a Mack-type variance-function noise); their `wⱼΔp`-weighted mean is
   `xⱼₖ/(wⱼpⱼₖ)`, the chain ladder. So the development months are the "years" and the chain-ladder ultimates per volume
   `yⱼ` follow the multivariate Bühlmann–Straub model with per-cohort noise `S̄ⱼ = diag(σₖ²/(wⱼpⱼₖ))` (younger month,
   more noise), i.e. multivariate Fay–Herriot with known sampling covariances. **Estimators** (moments only, given the
   pattern): `σ̂ₖ²` pooled within months over `Σⱼ(nⱼ − 1) = S(S − 1)/2` degrees of freedom;
   `Λ̂ = [Σπⱼ(yⱼ − ȳ)(yⱼ − ȳ)ᵀ − Σπⱼ(1 − πⱼ)S̄ⱼ] / Σπⱼ(1 − πⱼ)`, `ȳ = Σπⱼyⱼ`, unbiased for any weights `Σπ = 1`
   (`E Σπⱼ(yⱼ − ȳ)(yⱼ − ȳ)ᵀ = Σπⱼ(1 − πⱼ)(Λ + S̄ⱼ)`; with `S̄ⱼ = S/Wⱼ`, `π ∝ W` it is B&G (4.26), `Layers.mbs`).
   Blend `ûⱼ = m̂ + Zⱼ(yⱼ − m̂)`, `m̂` the Cape-Cod rate per slice, `Zⱼ = Λ̂(Λ̂ + S̄ⱼ)⁻¹` (9 × 9), in 3 × 3 blocks per
   cover, or diagonal (split), blocks projected to PSD. **Price** (first order, normal fourth moments): for block
   structure `b`, cohort `i`, `H = blockdiag(G_b⁻¹)`, `M = HGᵢH`, `u = HS̄ᵢa`, `z = HΛ_b a`, the excess of the plug-in is
   `E[ωᵀMω]`, `ω = ΔΛ_b u − ΔS̄ᵢz`; by Isserlis, with `C_lm = π_lδ_lm − π_lπ_m`, `c = Σπ(1 − π)`, the between part is
   `Σ_lm C_lm² Σ_rs M_rs[G_l,rs u⁽ʳ⁾ᵀG_m u⁽ˢ⁾ + (G_l u⁽ˢ⁾)_r(G_m u⁽ʳ⁾)_s]/c²` (`u⁽ʳ⁾` = `u` on `r`'s block; O(J) since
   `C_lm² = π_l²π_m²` off the diagonal), which is Finding 63's `(P + 1)q/(J − 1)` for one block and equal cohorts
   (checked to 1e-9); the noise part is `Σₖ(2σₖ⁴/n_S)gₖ²Mₖₖ`, `gₖ = hₖuₖ + zₖ/(wᵢpᵢₖ)`, `hₖ = Σⱼπⱼ(1 − πⱼ)/(c wⱼpⱼₖ)`.
   **Break-even:** price falls like `1/(J − 1)`, a block fit's bias `β_b = err_split − err_b` does not, so
   `J*_b = 1 + (J − 1)(price_b − price_split)/β_b` (Finding 63's rule with split's own price and per-cohort noise, at the
   triangle's mix of maturities); `Layers.breakEvenMoments` now also takes a list of per-cohort `S̄ⱼ` (Layers results
   unchanged). **Checks:** `Λ̂`, `σ̂²` unbiased given the pattern (1200 draws, within 6% and 2%; proved 2026-12-08 for
   any `π` with `Σπ = 1`, `Σπ² ≠ 1`: `SliceEstimation.Slices.sigmaHat_unbiased`, `lambdaHat_unbiased`, `lambdaHat_eq`;
   `triangle_df` gives `Σⱼ(nⱼ − 1) = S(S − 1)/2`); the between part equals
   sampled `ΔΛ` within 6% for all three structures; the raw joint plug-in's Monte Carlo excess is 1.01 × the price at
   `J = 800` (1.08–1.28 at `J = 200–300`: higher order); default world (`S = 18`, levelSd 0.15, noise 0.3), error as % of
   the joint fit with true moments, predicted / 400 draws (pattern and Cape Cod fitted): split 122 / 126 ± 5, per cover
   103 / 109 ± 4, joint 106 / 111 ± 4; chain ladder alone 118, Cape Cod alone 1557. **In this world** the shock is shared
   within a cover only, so per cover is the joint BLUP with known moments and pays less (3 × 3 blocks): it is never
   beaten by the joint fit. Split wins only when the level shock is tiny: the verdict flips at levelSd 0.03–0.04 (noise
   0.3, `S = 18`), 0.05–0.075 (noise 0.6 or `S = 6`), 0.1–0.15 (noise 1); the Monte Carlo ranks the fits the same way at
   0.02 (split 147 < per cover 164 < joint 185) and 0.05/0.1. Counterexample to "split is safe": at the default it is
   worse than the chain ladder alone for the month's total (126 vs 118), since nine independent `z`s shrink a shared
   level nine times. **Not covered:** the PSD projection (the formula overstates the joint fit's price where `Λ̂` is clipped
   a lot: 311 predicted vs 185 at levelSd 0.02); pattern-estimation error; noise correlated across slices and the coupled
   (claim-count) draw: both in Finding 84. **For
   practice:** on a triangle by cover × layer, blend each cover's layers jointly (3 × 3) unless the fitted level spread is
   tiny next to the noise; the panel's `J*` says how many accident months the joint fit needs.
   *Credit:* not assessed. Closest read: Schmidt and Schnaus (1996), where the chain-ladder factor with weights inversely proportional to variance is the optimal predictor.

84. **Slices of a triangle with noise shared by a cover's layers, and with incurred built from claim counts
   (numerical: `app/slices.js`, `app/slices.test.js`; no Lean).** 2026-12-06, follow-up of Finding 83's "not covered".
   **Correlated noise.** A claim hits several layers in the same month, so increments of a cover's layers share noise:
   `Cov(Δxₜₖ, Δxₜₗ) = σₖₗ·w√(ΔpₜₖΔpₜₗ)` (the Development world's `noiseRho = ρ`: `σₖₗ = ρσₖσₗ`). In per-volume
   increments `uₜₖ = Δxₜₖ/(wΔpₜₖ)` that is eq. (39)'s convention with a volume `vₜₖ = wΔpₜₖ` per slice, so the
   chain-ladder ultimates get `S̄ⱼ,ₖₗ = σₖₗ·Σₜ√(ΔpₜₖΔpₜₗ)/(wⱼpⱼₖpⱼₗ)` (still PSD: a Schur product). The layers have
   different patterns, so the weighted cross-products are not `(nⱼ − 1)σₖₗ`: their mean is
   `(nⱼ − 2 + R²/(VₖVₗ))σₖₗ`, `R = Σₜ√(vₜₖvₜₗ)`, Finding 59's per-pair count with the development months as the
   years; `σ̂ₖₗ = ΣⱼQⱼₖₗ/ΣⱼNⱼₖₗ` is unbiased given the pattern (each cover's 3 × 3 `σ̂` projected to PSD).
   **Price:** `S̄ⱼ = σ̂ ∘ sfacⱼ` moves `S̄ᵢ` by `Δσₐᵦ·sfacᵢₐᵦ` and `Λ̂` by `−Δσₐᵦhₐᵦ`, `hₐᵦ = Σπⱼ(1 − πⱼ)sfacⱼₐᵦ/c`;
   the noise part is `Σ_qq' Cov(σ̂_q, σ̂_q')φ_qᵀMφ_q'`, `φ_q[a] = hₐᵦuᵦ + sfacᵢₐᵦzᵦ` (and symmetrically), with
   `Cov(σ̂)` exact given the pattern under normal noise (Isserlis on the within-month residuals; `2σ⁴/n_S` on the
   diagonal, so Finding 83's term is the case `ρ = 0`). Left out: `Cov(σ̂ₐᵦ, cohort means)`, zero unless two
   correlated slices have non-proportional patterns. **Checks** (`S = 12`, `ρ = 0.5`): `σ̂` unbiased within 2%
   (1500 draws), `Cov(σ̂)` within Monte Carlo error, the noise price 1.02–1.07 × the Monte Carlo excess from `σ̂`
   alone. Default world (`levelSd 0.15`, noise 0.3), % of the joint floor, predicted / 400 draws, cross terms fitted:
   `ρ = 0.5`: split 124 / 129, per cover 110 / 114, joint 123 / 120; `ρ = 0.8`: 171 / 181, 127 / 127, 161 / 143
   (joint: Finding 83's PSD gap). **Ignoring the cross terms** (diagonal `S̄`, Finding 83's fit) costs per cover
   132 vs 114 at `ρ = 0.5` and 196 vs 127 at `ρ = 0.8` (joint alike; split never uses them): the noise covariance
   then lands in `Λ̂`'s off-diagonal (`+Σπ(1 − π)S̄ⱼ,ₖₗ/c`), and the blend credits shared noise as a shared level.
   Fitting them when `ρ = 0` costs nothing visible (109 both ways). So the fit now estimates them by default.
   **Coupled draw** (`DV.draw(world, rng, { coupled: true })`: counts with a frequency shock, gamma sizes with a
   severity shock, each claim revealed along the incurred pattern; `data.level` = frequency × severity shock).
   Here the increment of month `a` is `(dF/G)·(sizes of the claims reported by a)`: once a month's claims are in,
   its increments move together, so the noise persists across development months and the within-month residuals
   barely see it. The fitted `S̄ⱼ` is 17–180 × smaller than the actual `Var(yⱼₖ − θⱼₖ)` (default world, 400 draws,
   true pattern), all three fits stay at 96–100% of the chain ladder's error, and Cape Cod alone is 30–50 × better.
   Cross-layer noise correlations come out ≈ 0 there (each layer has its own claim stream: Finding 54).
   **Not covered:** a noise estimate that sees persistent claim noise (from the counts, `Var ∝ N·E[Y²]` as in
   Findings 71–72, or from the spread across accident months with `S̄ⱼ ∝ 1/(wⱼpⱼ)` and an unknown scale, which the
   mix of maturities may identify); the misspecified fit's risk in closed form. **For practice:** on a triangle by
   cover × layer, estimate the noise covariance of a cover's layers (per-pair count) before blending them jointly;
   and check that increments within an accident month are not driven by one set of reported claims (case reserves
   set once), or the within-month noise estimate, and every credibility weight built on it, is far too optimistic.

85. **A noise estimate that sees claim noise persisting across development months (numerical: `app/slices.js`
   `persistence`, `acrossNoise`, `fit(…, { noise })`, `app/slices.test.js`; no Lean).** 2026-12-06, follow-up of Finding 84's
   "not covered". **The coupled draw's noise, exactly.** The increment of month `b` is `(ΔF_b/G_b)·(sizes reported by b)`,
   so `Xₙ = Σ_d T_d c_dn`, `T_d` the sizes reported at `d` (compound Poisson), `c_dn = Σ_{b=d..n} ΔF_b/G_b`; given the shocks
   `E Xₙ = w·rate·Fₙ` and `Var(yⱼₖ − θⱼₖ) = E[λψ²]·freq·E[Y²]·Σ_d ΔG_d c_dn² / (wⱼ pⱼₖ²)` (checked by Monte Carlo, 0.94–1.11).
   Times `wⱼpⱼₖ` it varies only 2–3× over the maturities (complete months highest), so the shape `1/(wⱼpⱼₖ)` of the default
   model is right to a factor 2–3 and only its scale is wrong (the within-month `σ̂²` sees 1/6 to 1/200 of it).
   **Across-month noise** (candidate (b) of Finding 84): keep `S̄ⱼ = Σ ∘ sfacⱼ` and fit `Σ` from the spread across accident
   months. With `eⱼ = yⱼ − ȳ`, `E[eⱼₐeⱼᵦ] = Λₐᵦcⱼ + Σₐᵦgⱼ` (`cⱼ = 1 − 2πⱼ + Σπ²`, `gⱼ = (1 − 2πⱼ)sfacⱼ + Σπₗ²sfacₗ`), so a weighted
   regression of the cross-products on `(c, g)` is unbiased for `(Λ, Σ)` for fixed weights: Fay–Herriot with sampling
   variances known up to a scale (a generalized variance function). **Does the mix of maturities separate the scale from
   `Λ`?** Only when the noise is not small next to `Λ`: on the coupled draw (noise 4–2000× `Λ`) fitted/actual `S̄` has
   median 0.96 (p10–p90 0.60–1.70, true pattern; 1.11, 0.67–2.55 with the fitted pattern; within: actual/fitted 6–200 and
   18–2200). On the default draw (noise 8% of `Λ` for Property primary, almost all months complete) the slope's SE is up to
   30σ²: unbiased, but the floor at the within estimate and the per-cover PSD projection turn its spread into a 2–12×
   upward bias, and the fits lose (% of the chain ladder's error, 200 draws, split/cover/joint: within 107/92/95, across
   484/368/354). **So switch on evidence of persistence:** the lag-one correlation of the within-month residuals
   `zₜ = √vₜ(uₜ − ūⱼ)`, centred at its null mean `−Σ√(vₜvₜ₊₁)/V / (n − 1)` with SE `1/√#pairs`, pooled over slices as
   `Σzₖ/√(Σₖₗρ̂ₖₗ²)` (Corr of two slices' statistics ≈ `ρ²` when their noise correlates), is N(0, 1) on the default draw
   (fitted pattern included; without the `ρ²` term ρ = 0.8 gave 7.5% false alarms) and 2.4–20 (median 8.4) on the coupled
   draw. `noise: 'auto'` uses the across noise when that z > 2 (false alarms 1–2% at ρ = 0, 0.5, 0.8, noise 1).
   **Result** (% of the chain ladder's error, 200 draws; Cape Cod in brackets): coupled, default world: within 98/99/98,
   auto 3.4/4.0/4.1 (1.6); levelSd 0.3: 100 → 0.3/0.5/3.1 (0.0); levelSd 0.05: 99 → 2.3/5.0/4.2 (0.4). Default draw: auto
   113/96/99 vs within 107/92/95, ρ = 0.8: 81/57/64 vs 81/57/64, noise 1: 69/63/65 vs 68/63/65. Cape Cod stays best on
   the coupled draw (there `Λ` is tiny next to the noise; `Λ̂ ≤ 0` in 30% of the slice fits, which then get `Z = 0`).
   **Tried, worse:** per slice the within estimate plus the excess shrunk by its MSE share `δ³/(δ² + SE²)` (the small-area
   composite estimator): default 217/208/198, coupled 4.4/4.8/7.1; one inflation factor for all slices (pooled by inverse
   variance): harmless on the default draw, but on the coupled draw the heavy-tailed claims make the SEs useless (94.5).
   Candidate (a), the noise from the counts (`Var ∝ N·E[Y²]`), is not built: in this world the sizes can be read back
   from the increments only through its reveal rule, and real case reserves follow none. **Not covered:** the price of the
   across fit (Finding 84's `risk` assumes the within estimate), a shape that also fits the 2–3× trend over maturity, and
   the pretest's threshold (2) is a convention. **For practice:** before trusting a within-month noise estimate on an
   incurred triangle, test whether a month's residuals are serially correlated; if they are, fit the noise scale from
   the spread across accident months (it needs a real mix of maturities and noise not much below the level variance),
   and expect the credibility weights to fall toward Cape Cod.

86. **The price of the across-month noise fit (numerical: `app/slices.js` `acrossAlpha`, `acrossCov`, `coupledMoments`,
   `risk` with `noiseFit: 'across'`; `app/slices.test.js`; no Lean).** 2026-12-06, follow-up of Finding 85's "not covered".
   **First order.** With the weights fixed, the across fit is linear in the cohort cross-products: `σ̂_q = Σⱼα_qj eⱼₐeⱼᵦ`,
   `α_qj = oⱼ(s₁₁gⱼ − s₁₂cⱼ)/det` (the Σ row of the WLS solve, `Σα_qjcⱼ = 0`, `Σα_qjgⱼ = 1`). So with
   `Γⱼₖ = Cov(eⱼ, eₖ) = δⱼₖGⱼ − πⱼGⱼ − πₖGₖ + Σπₗ²Gₗ` and normal fourth moments, `Cov(σ̂_q, σ̂_q') = Σⱼₖα_qjα_q'k(Γⱼₖ,ₐcΓⱼₖ,ᵦd + Γⱼₖ,ₐdΓⱼₖ,ᵦc)`
   replaces Finding 84's within `Cov(σ̂)` in the noise term, and, new, `σ̂` is built from the same `eⱼ` as `Λ̂`'s
   cross-products `A = Σπⱼeⱼeⱼᵀ`: `ω = (ΔA)_b u/c − Σ_q Δσ_q φ_q` gains the cross term `−(2/c)Σ_q v_qᵀMφ_q`,
   `v_q[r] = Σ_s κ_q[r][s]u_s`, `κ_q = Cov(A, σ̂_q)`. It is negative (an over-estimated noise also lowers `Λ̂`, and the two
   errors partly cancel in `Z`), about 5% of the noise term here. Checks: `risk`'s between + noise + cross equals a
   brute-force Isserlis `2Σ Mᵣₛ tr(QᵣĜQₛĜ)` on the stacked data to 1e-9 (J = 5, all three fits); `Cov(σ̂)` and `κ` match
   the Monte Carlo of the linear map (J = 60); the iterated (data-dependent) weights add 12–18% to `Var σ̂`.
   **Against the Monte Carlo** (normal, model right, generic `Λ`, joint/split, 40 draws): MC excess / first-order price
   2.0/1.27 at J = 100, 1.19/1.14 at J = 300, 1.07/1.01 at J = 800 (SE ≈ 0.09): exact to first order, slow to converge
   (the slope of a regression on `(c, g)` is a high-variance object). **On the coupled draw** (`coupledMoments`: the actual
   noise `e^{sevSd²}(1 + σ²)·FREQ·SEV²·Σ_d ΔG_d c_dn²/(wⱼpⱼₖ²)` matches the draws, median 0.99, p10–p90 0.79–1.21; the fit's
   limit is the WLS projection with the `1/(wp)` shape) the error splits into three parts, default world, true pattern,
   split/cover/joint: the floor (actual moments known) 0.054/0.050/0.050; the limit's shape miss, err 0.17/0.18/0.18 (the
   2–3× trend over maturity, Finding 85, triples the floor); the first-order price 0.42/0.86/0.89, while the draws give
   0.24/0.28/0.27 (100 draws, SE 0.02; Cape Cod 0.10, chain ladder 0.59). **So at J = 18 the first-order price overstates
   the across fit's cost 2.5–4×** (ratio MC/risk 0.41/0.27/0.25; 0.52/0.37/0.37 at S = 36; 0.96/0.68/0.68 at S = 72;
   0.27/0.16/0.15 at levelSd 0.3): the noise is 4–2000× `Λ`, `Var σ̂` is of the order `σ⁴`, and `Λ̂` is clipped at 0 (Z
   stays in [0, 1]), so the loss is bounded where the linearization is not. The ranking it gives (split cheapest) agrees with
   the draws, but its level does not. **Not covered:** a price that sees the clipping (second order, or `min` with the
   Cape-Cod error), the cross-product kurtosis of compound-Poisson noise, the floor at the within σ̂. **For practice:** on
   claim-count incurred the across fit's cost is mostly its shape (`1/(volume·p)` misses the noise's trend over maturity),
   not its estimation; at 18 months Cape Cod alone (0.10) still beats all three fits (0.24–0.28), so a noise shape fitted
   over maturity is the next lever, not a sharper price.


87. **A noise shape fitted over maturity for the across-month noise (numerical: `app/slices.js` `acrossNoise`,
   `fit(…, { shape: 'power' })`, `coupledMoments(…, { shape: 'power' })`; `app/slices.test.js`; no Lean).** 2026-12-06,
   follow-up of Finding 86's "for practice". **The actual shape is a power law.** On the coupled draw the actual noise
   times `wⱼpⱼₖ` (Finding 85's formula) is `∝ pⱼₖ^γₖ` to within 1.5% (log-log residual SD 0.003–0.015 per slice), with
   `γ` from 0.33 (Liability excess, slow) to 0.81 (Property primary, fast): `1/(wp)`'s miss is one exponent per slice.
   **The fit:** `S̄ⱼₖₖ = Σₖₖ·sfacⱼₖₖ·pⱼₖ^γₖ` (cross terms with `pₐ^{γₐ/2}pᵦ^{γᵦ/2}`), a log-linear generalized variance
   function in the maturity (Maples, Bell & Huang 2009 use one in the sample size), `γₖ` profiled by the weighted
   residual sum of squares of the same WLS on `(c, g(γ))`; moments only. **Bias:** its population limit recovers the
   actual `S̄` (limit/actual p10/50/90 0.86/1.03/1.08, was 0.13/0.26/0.50) and `γ` the log-log slopes (within 0.02); the
   limit's error drops from 0.17/0.18/0.18 to 0.054/0.051/0.051, the floor 0.050 (split/cover/joint, default world; same
   at levelSd 0.05, 0.3 and S = 36). **MSE** (`simulate(world, 200, seed, null, { draw: { coupled: true }, fit: { noise:
   'auto' } })`, fitted pattern unless said; volume shape → power shape; Cape Cod in brackets): default world, true
   pattern 0.24/0.27/0.27 → 0.11/0.14/0.15 (0.10); seed 7 0.19/0.21/0.22 → 0.11/0.16/0.21 (0.10); levelSd 0.05 0.20/0.22/0.26
   → 0.054/0.089/0.14 (0.033); levelSd 0.3 0.35/0.44/0.40 → 0.30/0.31/0.30 (0.34, now beaten); S = 36 0.22/0.25/0.25 →
   0.12/0.15/0.15 (0.09). So the shape halves every fit's error; split comes within 10–60% of Cape Cod, and beats it when
   the level spread is large. The rest is estimation at J = 18 (the limit is at the floor). **Where the default shape is
   right** (default draw, `γ = 0` true, noise 8% of `Λ`): behind the pretest the cost is small (`auto`, % of the chain
   ladder: 113/96/99 → 118/101/103, from the 1–2% false alarms), but forced on (`noise: 'across'`) the extra parameter is
   poorly identified (484/368/354 → 1009/822/948; noise 1: 89/84/82 → 110/98/95). So `shape: 'power'` is opt-in and
   belongs behind the persistence test. **Tried, no help:** keeping `γ` only when the RSS drop is significant (F > 4
   against `γ = 0`): forced-on default draw 961/761/732, coupled slightly worse; the F ratio is no test under heavy-tailed
   cross-products. **Not covered:** the price: `risk`'s first order at the power limit is 3.7/7.6/7.7 against an actual
   excess of 0.06–0.15 (`γ`'s estimation is not in it and `c`, `g(γ)` are nearly collinear once the shape bends), so it
   is no guide here; a shape for cross terms when the noise is correlated across layers (the coupled draw's is diagonal).
   **For practice:** on incurred built from reported claims, fit the noise variance over maturity as `scale·p^γ/(volume·p)`
   with one exponent per segment, not `1/(volume·p)`: the credibility fits then halve their error and get close to Cape
   Cod at 18 months, ahead of it when segments differ much in level.
   *Credit:* not assessed. Closest work logged: Maples, Bell & Huang (2009).
88. **A standard error for every ultimate: calibrated within one segment, too small on a mixed slice and on real paid
   data (study S136, `studies/runs/ultimate-se.js`, `notes/ultimate-se.md`; closed form exact, coverage numerical; Lean: T4 proved,
   `Benktander.errVar_noise_add`; the delta-method covariance exact for affine estimators, `UltimateSE.cov_err_affine`, → 97).** 2026-12-07, PLAN-ultimates U4. **Exact (moments only):** in the additive model `R = pU + ε`, future `V = (1 − p)U + η`
   (`Var U = τ²`, `Var ε = σ²`, `Var η = σ_V²`, uncorrelated), the blend `Z·CL + (1 − Z)·BF` with known `p` and prior mean has
   `MSE(Z) = (1 − Z)²(1 − p)²τ² + Z²((1 − p)/p)²σ² + σ_V²`: BF pays the prior error, CL the seen noise times `(1 − p)/p`, both the
   unseen noise (Benktander `Z = p`). It is `Benktander.moments` with `c = p(1 − p)τ²` (no `−σ²`: the noise adds to the ultimate).
   **Parameter error and the correlation between years** by one delta method for CL, BF and Benktander (Röhr 2016's route; Finding 81's
   step), with `σ²` (one GVF scale, variance ∝ pattern) and `τ² = ν²w²` (Bühlmann–Straub moment estimator) fitted from the triangle.
   **Numerical (S136):** within one cover of the Development world the delta SE covers 64–69% / 93–95% (±1 / ±2 SE) at every age and per
   accident year, and the model's correlation of neighbouring periods' errors matches the realized one within about 0.05; Mack (1993)
   does too up to age 9 but not in the tail (56% / 82%), where `σ_k²` rests on one or two pairs. **The failure mode:** on a slice that
   adds parts with different patterns and independent level shocks (the total of three covers), the chain-ladder SEs (Mack and delta)
   cover only 41–49% / 73–80% (23–33% when level shocks dominate): the mix of the parts makes a year's successive link ratios correlated,
   which both models assume away; BF (60–67%) suffers less, its error being the year's level, which the model has. Fitting each part and
   adding ultimates and covariances restores 65–69% / 94–95%. **On CAS workers' comp** (lag-10 value as target): paid SEs are about
   1.8 x too small (54–56% / 82–85%; company totals 23–39% / 61–65%) and the realized correlation of neighbouring years' errors
   (0.47–0.61) is about twice the model's: a factor common to accident years (trend, calendar effects; S131's 1993–95 downturn)
   that no model here has. **For practice:** compute the SE per homogeneous segment and add; on real data report it with its backtest
   coverage, not as a calibrated interval. **Not covered:** correlated parts (Braun 2004's cross terms); a data-driven inflation
   from the company's own past diagonals (U7); the unexpired part of the current year (U2) has no SE yet.
   *Credit:* not assessed. Closest read for the formulas: Buchwalder et al. (2006); Mack, Quarg and Braun (2006); Merz, Wüthrich and Hashorva (2013), Gaussian and Bayesian; closest work logged: Mack (2008), Röhr (2016), Delong & Szatkowski (2025).
89. **Estimated ultimates as pricing data: chain ladder enters with volume `w·p`; BF and Benktander are recodes of it
   (derivation `notes/ultimates-pricing.md`; exact under the additive model with a known pattern, first order with an
   estimated one; Core results already proved, `Core.predMse_aggregate_eq_blup_add`, `Core.blup_congr`; T5
   `Core.blup_eq_mulVec_blup_aggregate`, `Core.predMse_blup_aggregate_eq`; T6 `Benktander.cov_clErr_level`,
   `cov_clErr_ult`, `cov_bfErr_level`; T8 `UltimatesPricing.blup_cells_eq_clMat_mulVec_blup`,
   `predMse_blup_clRatios_eq_cells`).** 2026-12-07, PLAN-ultimates U5. **Setting:** a pricing step that weights accident years' ultimates
   is a linear predictor from the triangle's cells (`x = GD`), so the Core covers it. Its right moments are `G K_D Gᵀ`, not
   "true loss ratio + independent SE²", and it loses exactly `(Gᵀc − d*)ᵀK_D(Gᵀc − d*)` against the BLUP from the cells.
   **Exact (additive model `E[X_{s,k} | U] = U_s y_k`, variance `w_s s² y_k` proportional to the pattern, known pattern):**
   (i) the BLUP from all cells depends on each year only through its latest cumulative, i.e. its chain-ladder ultimate:
   `K_D A`, `ℓ` and `X` lie in "proportional to `y` within a year", so the aggregated BLUP lifts (T5). (ii) The CL loss
   ratio is the level plus noise of variance `s²/(w p)`, uncorrelated with every level: a credibility observation with
   volume `w·p`. Its error against the true ultimate has `Cov(e_CL, T) = ((1 − p)/p)σ² − σ_V² = 0`, so
   `s²/w + SE²_CL = s²/(wp)` exactly (T6). **(i)+(ii) as one theorem (T8, 2026-12-13,
   `Credibility/Reserving/UltimatesPricing.lean`):** for cells of any shape (annual or monthly, the current year's earned
   months included), per-year noise `s²_s`, **any** covariance `G ⪰ 0` of the years' levels, and any target with
   `cov(X_i, Y) = w y_i · l_{yr i}`, the cells' BLUP is the Core BLUP from the CL loss ratios with `K = G + diag(s²/(wp))`, `ℓ = l`,
   lifted, with the same error; a past or the current year's *true* ratio in the target (weight `b_s`) gives
   `l_s = Cov(level_s, Y) + b_s s²_s/w_s` (own noise at full volume in `ℓ`, at `w·p` in `K`). (iii) BF with an external prior is `p·CL + (1 − p)ρ`, its error correlated with
   the level (`−(1 − p)τ²`). Fed with its SE as an independent observation it shrinks twice: the data get weight `≈ Z·p`,
   *(Corrected 2026-12-30: this compared the factor with NCCI's `Z·D`; that `D` is the primary share of expected losses, not a reported share; `studies/literature.md` §10fi.)* (iv) BF with the Cape Cod prior from the same triangle is `M·CL`,
   `M = diag(p) + (1 − p)πᵀ` invertible with `M1 = 1`, so with the right `K` it gives the CL answer (`blup_congr`): using the
   data twice costs nothing. Benktander is BF with `p → 1 − (1 − p)²`; the current year's unexpired part (U2) adds nothing.
   **First order (estimated pattern):** `f̂_k − f_k` has a noise-only numerator, so CL errors stay level-free but are
   correlated across years through `p̂`: `K_x = K_level + Cov(L̂ − U/w)`, the delta covariance of Finding 88 against the
   level. **Numerical (closed form, §6 of the note; one portfolio, no year effects):** treating CL ultimates as exact
   (full volume) costs 5–13% of the best MSE on incurred patterns and 61–99% on paid. Naive BF with an external prior costs
   1–54%, most at high credibility. Naive Cape Cod BF costs 0–4% (its two errors nearly cancel; an observation, not a
   statement). **Not covered:** a factor common to accident years (calendar or trend; on CAS paid, twice the model's
   correlation) also moves next year's loss, so `Cov(error, Y) ≠ 0` even for CL, and the repo has no model of it; the
   reduction without proportional variance (the cell shape then carries information). **For practice:** feed the pricing
   step chain-ladder loss ratios with volume `w × (share developed)` and the pattern error's covariance; never treat young
   years' ultimates as exact; do not credibility-weight BF ultimates as if independent.
   **Qualified by S137 (2026-12-07, `studies/runs/ultimates-pricing.js`):** the numbers above are known-parameter, exchangeable-year statements (the simulation reproduces §6
   to 0.01). Fitted (pooled pattern, κ̂), the order is lost: CL with volume `w·p` is 1.03–1.30 of the oracle MSE at ten years and 1.4–2.1 at three years (τ̂² = 0 in
   25–77%), best of four treatments in 11 of 30 cases; on CAS workers' comp paid, BF costs 17–21%, but "as exact" is 1–2% *better* than `w·p` (−0.43 ± 0.18 ×10⁻³ on 32.4).
   Mechanism (closed form, AR(1) year effects φ = 0.9): the volume rule is exact for the noise, but an exchangeable price misses the recency tilt of the level covariance, and
   "as exact" tilts the right way by accident (7 of 9 cases).
   **Qualified again by S138 (2026-12-07, `studies/runs/ultimates-persist.js`, target T7):** pricing with the Core BLUP whose `K = K_level(φ̂) + diag(σ̂²/(w p̂))`, φ̂ fitted from the triangles (variogram, no hand-set number), beats both exchangeable CL `w·p` and "as exact"
   in only 5 of 27 simulated AR(1) worlds (ten-year histories, κ = 1, φ ≥ 0.5) and loses at κ = 10 and at three years (estimating ν², φ costs more than it saves). On CAS it more than closes the S137 gap (MSE ×10³ paid 32.4 → 21.7, incurred 48.9 → 28.5; −10.7 ± 8.0 and −20.4 ± 6.9 paired s.e.),
   but φ̂ = 0.98 in every fit: the gain is a common market movement (falling loss ratios; the last market level forecasts it as well, paid 15.9), not company-level year persistence, and the four cuts hold one market path. Read the "never treat young years as exact" advice as: right for the noise volume, silent on the level covariance.
   *Corrected 2026-12-29:* that ultimates lose nothing for any row covariance is in print as mathematics: Piepho, Möhring, Schulz-Streeck & Ogutu (2012, §§2.2–2.4), field trials, read in full. The reading on development rows, with its conditions, is ours.
   *Credit:* known (ultimates at `w·p` lose nothing: Piepho, Möhring, Schulz-Streeck & Ogutu (2012), §§2.2–2.4, with all rows in one block; register N71); short step (register N72: Garrick, Taylor & Fernando (2009), double shrinkage and deregression; `studies/literature.md` §10eo, §10fb); closest work logged: Saluz, Bühlmann & Gisler (2014), Neuhaus (2026), and De Vylder (1982), whose accident-year factor has the volume `p Σ y_s²` (§10fn).

90. **A market factor in the pricing BLUP: no fitted ranking for every world** (2026-12-07, study S139, `studies/runs/ultimates-market.js`; PLAN-ultimates U5 / T7 follow-up; → 89).
   *Question.* S138 found the CAS gain of a fitted year-persistence to be mostly a market movement common to companies. Does pricing with a fitted market term
   (`L_{r,s} = x_s'β + Θ_r + g_s + δ_{r,s} + ε_{r,s}`, `g` a local level or local linear trend common to companies, Ledolter & Lee 1993) beat the exchangeable
   price in general?
   **Exact (variances known):** the price is `Core.blup` (universal kriging, the initial level and slope as fixed effects) with
   `K = τ²(I_R ⊗ 11ᵀ) + (11ᵀ_R ⊗ G) + ν²Φ + diag(s²/(w p)) (+ the pooled pattern's error)`, `K ≻ 0` because a PSD sum plus a positive diagonal. It is optimal in every world with those moments, and a wrong `G` costs `(c − c*)ᵀΣ(c − c*)`
   (`Core.blup_optimal`, `Core.predMse_sub_blup_le_of_misspec`). No new theorem. The market's share of the error is common to every company, so it does not
   shrink with the number of companies `R`. A paired standard error over companies (S138, S139 on CAS) misses it, and one market history is one draw.
   **No ranking with fitted variances (counterexample).** Let `R → ∞`, so the market path `g_1..g_J` is seen without error. An unbiased market forecast is `aᵀg` with
   `Σa = 1`: the fitted local level tends to `a = e_J` (the last level) and the exchangeable price to `a = 1/J` (the mean). On a path that returns to its mean
   (`g_{J+1} = ḡ`) the exchangeable price is exact and the local level errs by `(g_J − ḡ)²`. On a random walk with `g_{J+1} = g_J` it is the other way. Ten years of one path
   do not identify which `G` holds: in an 8-year cycle (amplitude 0.10, random phase), REML fits a random walk (`q̂_η > 0` in 97–100% of draws). Simulated
   (R = 20, J = 10, τ = 0.1, ν = 0.15; MSE ratio to exchangeable CL `w·p`): local level 0.81–0.88 (random-walk market), 0.44–0.57 (trend market), 1.01–1.03
   (none), **1.04–1.23 (cycle), 1.07–1.14 (turn back to the mean)**. A fitted local linear trend: 0.42–0.54 in the trend world, **1.18–1.84 in the cycle**,
   1.36–1.54 at the turn. So no fitted market treatment beats the exchangeable price in every world, and none loses in every world.
   **CAS (S138's hold-out):** local level paid 18.2 vs 32.4 (cl), incurred 36.2 vs 48.9. At the one turn in the data (paid cut 9: the youngest year's market point jumps
   10 points and the next year does not follow) the trend doubles the exchangeable MSE (40.6 vs 19.7). Company φ̂ stays at the ceiling (0.98) after the market is
   removed, while the simulation gives φ̂ ≈ 0 when there is no company persistence. So on incurred the extra gain is company drift (market level + φ̂ 28.3, the same as S138's φ̂
   alone, 28.5), and on paid it is the market (level alone best). This corrects S138's reading for incurred.
   **For practice:** with peers' or segments' triangles, add the market as a fitted local level (the robust choice: −12% to −56% where the market drifts, +1% to +3%
   where there is none, +4% to +23% in an 8-year cycle). Add a company persistence when it fits at its ceiling. Do not extrapolate a fitted market trend from ten years
   (Venezian 1985: trend ratemaking produces cycles). Which of these wins is a statement about the market's covariance, which one history cannot settle.
   *Credit:* not assessed. Closest work logged: Ledolter & Lee (1993).

91. **A development pattern pooled over cohorts is a common factor in their chain-ladder loss ratios; a fitted `Ĉ` (or `ρ̂`) reads part of it** (2026-12-07, study S143, `studies/runs/pattern-shock.js`; derivation below and `notes/ultimates-pricing.md` §7; → 23, 26, 89).
   *Question* (paper, "What is not settled"): when cohorts' newest periods are CL loss ratios from one pattern fitted on the whole portfolio, does the pattern error act as a
   shock common to the cohorts, so that a fitted `ρ̂`, or the shock `C` of Handbook "Shock plus process noise", partly measures pattern error? Nothing in the repo or
   in the literature searched (`studies/literature.md` §10bd) treats the cross-cohort version: Finding 88 / S136 and Finding 89 §5 treat correlation across accident
   years *within* one triangle, and the app fits a pattern per cohort (`studies/PLAN-ultimates.md`, U5: "Not done: a pooled pattern across regions").
   **Setting.** Cohorts `j = 1..J` (regions), accident years `t = 1..T` (oldest first, ages `a_t`), each cohort its own triangle under Finding 89's additive model with
   variance proportional to the pattern (`Var X_{j,t,k} = w_{jt} s_j² y_k`, cells independent given the levels), level `m_j` (mean loss ratio). The pricing data are the CL
   loss ratios `μ̂_{jt} = C_{j,t,a_t}/(w_{jt} p̂_t)`, with `p̂` from link ratios `f̂_k` **pooled** over every cohort, or fitted **per cohort**.
   **(i) First order: the pattern error is a factor with known `Γ` (derivation, not in Lean; exact version (iv)).** Write `δ_t = (p̂_t − p_t)/p_t ≈ −Σ_{k≥a_t}(f̂_k − f_k)/f_k`. Then
   `μ̂_{jt} − L_{jt} ≈ ε_{jt}/(w_{jt}p_t) − m_j δ_t`, with `ε` the year's own noise (variance `w s² p`, Finding 89). Three exact facts about the numerators
   `N_k = Σ (C_{k+1} − f_k C_k)` make the rest clean: (a) their level part is `0` (Finding 89 §5); (b) under proportional variance `Cov(N_k, C_{t,a})` = `w s²(y_{k+1} − (f_k − 1)Y_k)` = `0`
   for every year's latest cumulative (`f_k − 1 = y_{k+1}/Y_k`), so the CL ratios' own noise is uncorrelated with every `δ`; (c) `Cov(N_k, N_l) = 0` for `k ≠ l` (Mack's
   uncorrelated factors, the same identity). With the denominators at their means this gives
   `Cov(μ̂_{it}, μ̂_{js}) = δ_{ij}δ_{ts} s_j²/(w_{jt}p_t) + m_i m_j Γ_{ts}`, `Γ_{ts} = v_{min(t,s)}`, `v_t = Σ_{k≥a_t} (S_k/M_k²)(1/Y_k − 1/Y_{k+1})`,
   `S_k = Σ w s²`, `M_k = Σ m w` over the cells that enter `f̂_k` (all cohorts if pooled, cohort `j` alone if not). With equal volumes `W` per factor, `m²v_t = s²(1/p_t − 1)/W`.
   So the **pooled** pattern adds the factor term of the factor model (Handbook "The factor model") with loadings `λ_j = m_j` and a nested `Γ`: zero for developed years,
   growing to the newest year, the same draw for every cohort. **Per-cohort** patterns add the same shape cohort by cohort (the per-cohort part `G_j` of that model, about `J` times
   larger) and **no** cross-cohort term. Checked by Monte Carlo (S143): simulated cross-cohort covariances match `m_i m_j Γ_{ts}` within noise (e.g. newest year 7.44 vs 7.58 ×10⁻⁴); per-cohort patterns give −0.11 ×10⁻⁴ (first order 0).
   **(ii) The shock fit reads it (proved given (i)).** By `Factor.crossHat_factor_unbiased` (blueprint `thm:Factor_shock_bias`), for `i ≠ j`
   `E Ĉ_{ij} = C_{ij} + m_i m_j Σ_t (e_t − a_i)ᵀΓ(e_t − a_j)/Σ_t d_{ijt}`. **Counterexample to "Ĉ measures a market shock":** `C = 0`, two cohorts, two ages (`p = 0.4` for the
   newest year), equal weights: `E Ĉ_{12} = m² v_T/2 > 0` (S143: 3.83 ± 0.11 vs 3.75 ×10⁻⁴). Per-cohort patterns give `E Ĉ_{ij} = 0` (S143: 0.01 ± 0.08), and their error lands in
   `Ĉ_jj` and `ŝ_j²`. Size (S143, `w = 1000`, `s² = 1`, `m = 0.7`, `T = 10`): the spurious `Ĉ_{12}` is 0.11 of a developed year's noise `s²/w` on a paid pattern with `J = 2`,
   0.02 with `J = 10` or on incurred, 0.38 with two ages: small at many cohorts, not small for two or three cohorts on paid data. **The shock fit sees only part of it:** demeaning
   each cohort removes the part of `Γ` its years share (Finding 26's mechanism), so over ten years the shock table books `(aᵀa)·m²B` = 14% of the pattern's true covariance
   of the cohort means `m² aᵀΓa` (paid and incurred alike; 100% with two ages and one undeveloped year).
   **(iii) What it costs the BLUP (proved, `Core.blup_add_rankOne_of_mem_range`, `predMse_blup_add_rankOne_of_mem_range`, `blup_add_rankOne_one`; blueprint `thm:Blup_rankOne`, `cor:Blup_rankOne_one`).** If the loadings are equal (`m_j = m`) and every cohort has the same period weights `a`, the pooled pattern adds
   `c·11ᵀ`, `c = m² aᵀΓa`, to the covariance of the cohort means. With the collective mean estimated (design `1`, `Σc = 1`), `K c* − ℓ = 1γ` gives `(K + c11ᵀ)c* − ℓ = 1(γ + c)`,
   so the BLUP is unchanged (Finding 5's mechanism: `zⱼ = τ²/(τ² + σⱼⱼ − c)` sees only differences), and every cohort's MSE rises by the full `c`: the pattern error
   does not average out over cohorts, it shrinks only with the pooled volume. (The condition `m_j = m` is refined in (iv): in the credibility model's own moments the loadings are the prior means.)
   **(iv) Exact, when the pattern comes from independent data (proved, `Factor.integral_mul_mul_of_indepFun`, `integral_crossHat_pattern`, `integral_crossHat_pooled`,
   `integral_crossHat_perCohort`, via `crossHat_cross_unbiased` = `crossHat_factor_unbiased` for `ofCross`; blueprint `thm:crossHat_pattern`; 2026-12-07).** Write
   `μ̂_{jt} = U_{jt}ρ_{jt}` exactly: `U = C/(w p)` the year's ratio with the true pattern, `ρ_{jt} = p_t/p̂_t` the relative pattern error (pooled: `ρ_{jt} = ρ_t`).
   If the family `ρ` is independent of the family `U` (pattern fitted on accident years outside the pricing cells, another book, a benchmark), raw second moments multiply:
   `E[μ̂_pμ̂_q] = E[U_pU_q]·R_pq`, `R = E[ρρᵀ] = Γ + ππᵀ` (`Γ = Cov ρ`, `π = E ρ`), hence
   `Cov(μ̂_p, μ̂_q) = Cov(U_p, U_q)·R_pq + E U_p·E U_q·Γ_pq`, with no linearisation. **Pooled:** across cohorts with no market shock this is
   `λ_iλ_jΓ_ts`, `λ_j = E U_{jt}`; a market shock enters as `δ_ts C_ij R_tt` (scaled by `E ρ_t²`). **Per cohort** (patterns independent across cohorts): `Γ` has no
   cross-cohort part and `R_{(i,t)(j,s)} = π^i_t π^j_s`, so the cross-cohort covariance is `Cov(U_it, U_js)π^i_tπ^j_s`: exactly `0` with no shock.
   *Which `λ`:* conditionally on the cohorts' levels (the triangle model of (i)) `λ_j = m_j`; in the credibility model's own moments (levels random, independent, common
   collective mean `m`, independent of the pattern data) `λ_j = m` for every cohort, and the level spread moves to the cohort's own block `τ²R`.
   *When `Ĉ` (and `ρ̂`) are biased:* with no shock, `E Ĉ_ij = λ_iλ_j Σ_t (e_t − a_i)ᵀR(e_t − a_j)/Σ_t d_ijt` exactly; with equal weights the sum is
   `Σ_t E[(ρ_t − aᵀρ)²]`, which is `> 0` as soon as the fit holds one year whose pattern factor differs from the others' (a developed year has `ρ ≡ 1`, an undeveloped one
   `Var ρ > 0`): a pooled chain-ladder pattern always biases `Ĉ_ij` upwards. It includes the pattern's ratio bias `(π_t − aᵀπ)²`. The pooled `ρ̂` of `Estimation` /
   `LineResiduals` sums the same cross-products of within-cohort residuals over `i ≠ j`, so its numerator gains `Σ_{i≠j} λ_iλ_j Σ_t(e_t − a_i)ᵀR(e_t − a_j)` (same
   mechanism; not a separate Lean statement). *Unbiased:* per-cohort patterns uncorrelated across cohorts with mean one (`R = 11ᵀ`, the residual weights sum to `0`), or a
   fit on developed years only (`ρ ≡ 1`, same theorem); per-cohort patterns with ratio bias give `λ_iλ_jΣ_t(π^i_t − a_iᵀπ^i)(π^j_t − a_jᵀπ^j)/Σd`, a product of two second-order biases.
   *When the weights stay unchanged (exact):* cohort means `X̄_j = Σ_t a_t μ̂_jt`; with independent levels around a common collective mean, no market shock, and **the same
   period weights `a` for every cohort**, `Cov(X̄_i, X̄_j) = m² aᵀΓa = c` for all `i ≠ j`, so the true `K` is `D + c11ᵀ` with `D_jj = aᵀ(Cov U_j ∘ R)a`, and with the collective
   mean estimated the BLUP equals the BLUP for `D` (`Core.blup_add_rankOne_one`); `ℓ` is `(aᵀπ)` times the known-pattern one and the means `m·aᵀπ`. So the weights are
   those of the known-pattern model exactly when `π = 1` (a pattern estimator unbiased for `1/p`, e.g. Mack's `E Π f̂ = Π f`) **and** the diagonal used is `D` (the
   known-pattern diagonal plus `aᵀ(Cov U_j ∘ Γ)a`, second order). They tilt, at first order, only through unequal prior means (a tariff `x_jᵀβ`), unequal period weights
   `a_j`, or a market shock (scaled by `R_tt`). The MSE rises by `c` exactly, plus the diagonal's second-order part.
   *Pattern fitted on the pricing triangles themselves* (conditionally on levels, cells independent): row `(i,t)` never enters `ρ_t` or an older year's `ρ_s`, so the
   **same-year** cross-cohort covariance is exactly `m_im_j Var ρ_t`; for `s` older than `t`, row `(j,s)` enters `ρ_t` and the covariance is
   `m_im_jΓ_ts + m_i Cov(ρ_t, (U_js − m_j)ρ_s)` (both exact and distribution-free: `Factor.cov_mul_mul_inSample`, `cov_mul_mul_inSample_sameYear`; blueprint
   `thm:crossHat_inSample`; 2026-12-07). The extra term is zero at first order under proportional variance ((i)(b)) but **not zero in general, and not a second moment**,
   so no distribution-free exact formula for it exists. *Counterexample:* two cohorts, two ages (`y_1 = y_2 = ½`), unit volumes, every cell `1` or `3` with probability
   `½` (mean `2`, variance `1`, `m = 4`, `s² = 2`): `Cov(ρ_2, U_11) = −1/48` by enumerating the 16 outcomes (`Var ρ_2 = 65/576`). *Exact, two ages:* with
   `A = Σ_j C_{j,1,1}`, `B = Σ_j X_{j,1,2}` (the developed year's two columns), `ρ_2 = y_1(1 + B/A)` and the extra term is
   `(y_1/w_j)[E B·Cov(1/A, C_{j,1,1}) + E[1/A]·Var X_{j,1,2}]`, which needs `E[1/A]`. *Second order* (expand `1/A`; checked against exact Poisson cells, e.g. `−1.515` vs
   `−1.500 ×10⁻⁶`): `(y_2/(y_1M²))(κ_j − 2s_j²S/M)`, `κ_j` the cells' third cumulant per unit volume. Its sign follows skewness (negative for Poisson or symmetric cells,
   positive for compound Poisson with lognormal severity when `σ² > ln 2` and equal cohorts). Relative to `m²Γ_TT` it is `(κ_j − 2s_j²S/M)/(mS)`, i.e.
   `(γ·CV − 2CV²)/J` for `J` equal cohorts, `CV` and `γ` the coefficient of variation and skewness of one cohort-year's ultimate: about 6% for `CV = 0.2`, `γ = 1`,
   `J = 2`, and shrinking like 1/volume. **So:** the in-sample `Γ` of (i) is exact for the same year and right to first order across years; the
   remainder is a third-moment term of relative size `O(CV/J)`, logged here and not chased (multi-age version not derived).
  *In the shock fit, exactly* (2026-12-07, `Factor.integral_crossHat_inSample`; blueprint `thm:crossHat_inSample_fit`): with an in-sample pooled pattern,
  `E Ĉ_ij` = the independent-pattern value `λ_iλ_jΣ_t(e_t − a_i)ᵀR(e_t − a_j)/Σ_t d_ijt` (`integral_crossHat_pooled`, `R = E[ρρᵀ]`) plus
  `Σ_t(e_t − a_i)ᵀE(e_t − a_j)/Σ_t d_ijt`, `E_ts = λ_iE[ρ_tρ_s(U_js − λ_j)]` for `s ≤ t` (cohorts swapped for `t < s`; `Factor.inSampleRem`), zero on the diagonal.
  Distribution-free; `E` stays a named term (third moments). So the bias `m_im_jB` of (i) is exact up to the residual-weighted remainder, of relative size `O(CV/J)` above.
   *With a count law (distribution layer, derivation only, 2026-12-07).* **Poisson counts, free severity `Z`** (cells compound Poisson, `m = λEZ`, `s² = λEZ²`,
   `κ = λEZ³` per unit volume): the relative size becomes `(1/(nJ))[EZ³/(EZ·EZ²) − 2EZ²/(EZ)²]`, `n` the expected claims per cohort-year: order `1/(nJ)`, positive iff
   `EZ³·EZ > 2(EZ²)²` (lognormal: `σ² > ln 2`). The exact value still needs `E[1/A]`, i.e. the whole severity law. **Count triangles with Poisson counts** are fully determined
   (given the column total the cells are multinomial; `Cov(1/A, C_j) = π_j(1 − EA·E[1/A])`): the extra term is negative, about `−1/(nJ)` of `m²Γ_TT`.
   **Zero-modified `(a, b, 1)` counts** (Finding 72's set-up: `W` policies with iid counts; claims of a policy land in period `k` with probability `y_k`): cumulants still scale
   with volume, but a row's cells are no longer independent unless the counts are Poisson: `Cov(X_k, X_l) = w(δ_kl s²y_k + c y_ky_l)`, `c = (EZ)²(Var N − EN)` per policy
   (`c > 0` negative binomial, `c < 0` binomial). The extra part is rank one along the pattern, and every chain-ladder numerator has zero exposure to it
   (`c(y_{k+1} − (f_k − 1)Y_k) = 0`, the identity of (i)(b)), so **(i) and the first-order zero of the extra term hold for the whole family**; the `c p_t²` part lands in each
   cohort's own block. The second-order formula above assumed independent cells in a row and needs a correction from the count law's higher factorial cumulants (zero for
   Poisson); not derived.
   *What layers add (derivation only, 2026-12-07).* The sign and size of the Poisson-count term hang on the severity shape index `EZ³·EZ/(EZ²)²` (positive iff `> 2`). Layer
   means per claim `L_k = ∫_{a_k}^{b_k} S` (`S` the survival function; claim counts per cell are in Finding 83's cover × layer triangles) bound it without a severity
   law: `EZ² = 2∫xS`, `EZ³ = 3∫x²S`, so layer `k` contributes between `2a_kL_k` and `2b_kL_k` to `EZ²` and between `3a_k²L_k` and `3b_k²L_k` to `EZ³`; finer layers tighten the
   bounds, and they are first moments, well estimated. The layers' noise moments (`LayerMoments`, Finding 53: `E N·E[gh]` under Poisson) are second moments again and add nothing
   on the third. Out of reach: the unlimited top layer (only `∫S`), whose `EZ³` needs a tail model (e.g. Pareto above the retention), a distribution-layer assumption; with a
   policy limit `u` (`Z ≤ u`) the bounds close. Where it matters: the term scales `1/(nJ)`, so it is largest for the top layer's own pattern (few claims, heavy skew), not the
   ground-up pattern; within a capped layer the index is bounded and the term small. Not a Lean statement.
   **For practice:** a nonzero `Ĉ` or `ρ̂` fitted on CL loss ratios from a pooled pattern is not evidence of a market shock: subtract `m_i m_j B` (computable from the triangle,
   (i)) before reading it as one, or fit on developed years only. In the pricing `K`, enter the pattern error as the factor term `m mᵀ ⊗ Γ` (pooled) or per cohort, not as part of `C`.
   It barely moves the weights when the levels are similar; it matters for the stated MSE, which must carry `m² aᵀΓa` in full.
   **Not covered:** cohorts whose true patterns differ (pooling then adds a bias, the price of the smaller variance); the diagonal split of the pattern error between `Ĉ_jj`
   and `ŝ_j²`; a calendar effect on the latest diagonal (Finding 88), which is a real common shock with the same time profile and is not separated from this one here.
   *Cross-check with Merz & Wüthrich (2007) (2026-12-09, `studies/literature.md` §10bj; by hand, not Lean, not simulated).* Their cross-accident-year term
   (eq. 4.30–4.31, `i < k`, `n = m`) is the same object: `Ĉ_J = C·Π f̂ = C/p̂` is our `μ̂·w`, and `Cov(Ĉ_i − E, Ĉ_k − E | D) = C_i C_k Π_{unshared} f ·[Π_{shared} E(f̂_l² | D) − Π f_l²]`
   with `E(f̂_l² | D) = f_l² + σ_l²/S_l`, shared = the factors the older year still lacks. Relative to `C_i C_k Π f²` this is `Π(1 + σ_l²/(f_l² S_l)) − 1 = Σ_shared σ_l²/(f_l² S_l) + O(2nd)`,
   which is our `Γ_{ts} = v_{min(t,s)}` at first order: under the additive model of (i) `Var(N_k) = w s² Y_{k+1} y_{k+1}/Y_k`, so `Var f̂_k/f_k² = (S_k/M_k²)(1/Y_k − 1/Y_{k+1})`, the summand of `v_t`
   (Mack's `σ_k² = s² y_{k+1} Y_{k+1}/(m Y_k²)` in the same model). **So (i) reproduces their cross term at first order; their exact product is the second-order part, and they get the
   products of `f̂` by conditional resampling (columns independent given `D`), which is the case the in-sample extra term above vanishes at first order.** *Not in M–W:* a pricing step, `Ĉ`, the BLUP.
   **Caveat for "per-cohort patterns have no cross term":** it needs the cells independent across cohorts (no market shock). M–W's (3.12) carries `ρ_l^{(n,m)}`: with correlated triangles the *per-triangle*
   factor errors are correlated across triangles, `Σ_l σ_l^{(n)}σ_l^{(m)}ρ_l^{(n,m)} Σ_i √(C^{(n)}C^{(m)})/(S^{(n)}S^{(m)})`, so a per-cohort pattern also feeds a cross-cohort term once the shock `C ≠ 0`.
   (iv)'s per-cohort statement assumes independent pattern errors across cohorts; with a market shock it is an approximation. Not simulated (S143 has independent cells); log as a variant if it matters.
   **(v) Caveat: (i)(b), and with it the sign in (ii), hold for additive increments only; under the chain-ladder model's own mean the off-diagonal `Γ` is the newer year's** (2026-12-09, derivation, not in Lean; checked in S151, `studies/runs/pattern-shock-mult.js`; settles S150's open question).
   *Mechanism.* (i)(b)'s `Cov(N_k, C_latest) = 0` needs `E[C_{k+1} | C_k] = C_k + const` (independent increments, Finding 89's model): the residual `C_{k+1} − f_kC_k` then
   correlates negatively with `C_k`, and that cancels exactly. If instead each row follows the chain-ladder mean `E[C_{k+1} | C_k, past] = f_kC_k` (Mack's first assumption;
   S150's lognormal cells `C_{k+1} = C_ke^ξ`; Mack's `Var = σ_k²C_k`), the residual is a martingale difference and, for a row `s` that enters `f̂_k` (so its latest position is `≥ k+1`),
   `Cov(N_k, C_{s,latest}) = (Π_{k<l<latest} f_l)·E Var(C_{s,k+1} | C_{s,k}) > 0`: a row that developed high pushes `f̂_k` up and has a high latest cumulative.
   *Exact first order.* Write `v_t = Σ_{k ∈ K_t} Var f̂_k/f_k²`, `K_t` the links year `t` has not yet seen, `φ_{js}` = row `(j,s)`'s share of `Var N_k` over its share of `E Σ C_{k+1}`
   (`φ = 1` when the conditional variance is proportional to the expected cumulative: Mack with one `σ_k²` per link, or lognormal rows of equal size). For `s` older than `t`,
   `m_i Cov(ρ_t, U_js) ≈ m_im_jφ_{js}(v_t − v_s)`, so with `φ = 1` and `i ≠ j`
   `Cov(μ̂_{it}, μ̂_{js}) = m_im_jΓ^CL_ts`, `Γ^CL_ts = v_{max(t,s)}` (the **newer** year's `v`) `= v_t + v_s − v_{min(t,s)}`,
   instead of (i)'s `v_{min(t,s)}` (the older year's). The same-year entries are unchanged. Cells independent across rows and cohorts, no market shock; distribution-free otherwise.
   *The truth moves with it.* `E[L_js | data] = C_{js,latest}Π f`, so `Cov(ρ_t, L_js) = Cov(ρ_t, U_js)` to first order: the extra term is shared with the realised ultimates,
   and the **prediction error `μ̂ − L` keeps (i)'s `Γ_ts = v_{min(t,s)}`** in both worlds (S151). This is consistent with the Merz–Wüthrich cross-check above: their target is the
   prediction error.
   *What it does to (ii).* `Γ^CL = v1ᵀ + 1vᵀ − Γ^add`, and the residual weights kill `v1ᵀ + 1vᵀ` (`(e_t − a_i)ᵀ1 = 0`), so for **any** period weights, at first order,
   **`E Ĉ_ij` under the chain-ladder mean is minus its value under additive increments**: same size, opposite sign. With equal weights `T·trΓ^CL − 1ᵀΓ^CL1 = Σ_t v_t(T + 1 − 2t) ≤ 0`
   (`v` grows towards the newest year), strictly unless every year has the same `v`. *Counterexample to (ii)'s sign:* `C = 0`, two cohorts, two ages (`p = 0.4`), lognormal cells:
   `E Ĉ_12 = −m²v_T/2` (S151: −3.79 ± 0.07 vs −3.77 ×10⁻⁴; additive +3.83 ± 0.05 vs +3.75). Paid, `T = 10`: −1.32 ± 0.17 vs −1.18 (`J = 2`; S150's control −1.05 vs −1.14),
   −0.71 ± 0.17 vs −0.59 (`J = 4`); incurred −0.22 ± 0.04 vs −0.23. Off-diagonal mean entry of the cross-cohort matrix (paid, `J = 2`) 3.02 vs `Γ^CL` 3.09 (`Γ^add` 0.73);
   of the error matrix 0.73 vs 0.73. The pooled `ρ̂`'s numerator is biased down the same way.
   *Lean.* `Factor.integral_crossHat_inSample` stays exact; what changes is the size of its remainder `inSampleRem`: under the chain-ladder mean it is **first order**
   (`E_ts ≈ λ_iλ_j(v_t − v_s)`, twice (ii)'s bias with the opposite sign in `Ĉ`), not the `O(CV/J)` of (iv), whose second-order formula assumed independent cells in a row.
   *(iii).* With equal loadings and period weights the cohort means' cross-covariance is again one constant, `m²aᵀΓ^CLa = m²(2aᵀv − aᵀΓ^add a)`, so the rank-one argument
   (weights unchanged) carries; which constant the stated MSE must carry (the error keeps `Γ^add`): the cohort means' `m²aᵀΓ^CLa` for a target outside the triangle, (vi).
   *For practice:* the correction to a pooled-pattern `Ĉ` has a sign that depends on the triangle: add `m_im_jB` (rather than subtract it) when development is
   autoregressive. The triangle says which: within a column, regress the increment `C_{k+1} − C_k` on `C_k` (slope `f_k − 1` under the chain-ladder mean, `0` under
   additive increments). Intermediate dependence (slope between `0` and `f_k − 1`) gives an intermediate `Γ`; with `φ ≠ 1` (unequal row sizes under lognormal noise) the
   `(v_t − v_s)` term is reweighted row by row. *General:* first order, every world with the chain-ladder conditional mean and `φ = 1`; not in Lean.
   **(vi) The stated MSE of a price carries the cohort means' own cross-covariance, `m²aᵀΓ^CLa` under the chain-ladder mean, not the prediction error's `m²aᵀΓ^adda`; unequal row sizes tilt the weights** (2026-12-09, derivation, not in Lean; checked in S152, `studies/runs/pattern-shock-mult.js … next`).
   *Setting.* (v)'s (pooled pattern fitted on the pricing triangles, cells independent across rows and cohorts, no market shock), the same period weights `a` for every cohort, levels
   around a common collective mean `m` (loadings `λ_j = m`, (iv)), a rule `c` on the cohort means `X̄_j = Σ_t a_tμ̂_jt` with `Σc = 1` (collective mean estimated), and a target `Y`
   independent of the triangles given the levels: next accident year's loss ratio of cohort `k`, or its level.
   *Derivation (first order).* Split `X̄_j = X̄⁰_j + Δ_j`, `X̄⁰` with the true pattern, `Δ_j ≈ m aᵀ(ρ − 1)` (the same for every cohort). `Y` is independent of the data, so
   `MSE(c) − MSE⁰(c) = Var(cᵀΔ) + 2Cov(cᵀΔ, cᵀX̄⁰) = m²aᵀΓ^adda + 2m Σ_j c_j Σ_{t,s} a_ta_s Cov(ρ_t, U_js)`: the first part is the prediction error's (`Cov ρ = Γ^add`), the
   second is (v)'s extra term, `Cov(ρ_t, U_js) ≈ m Σ_{k∈K_t∖K_s} φ_{js,k}v_k` (links year `t` lacks and year `s` has seen; `φ_{js,k}` row `(j,s)`'s variance share over its volume
   share in `f̂_k`). With `φ_{js,k} = φ_j` (a cohort's rows the same size over the years):
   `MSE(c) − MSE⁰(c) = m²(aᵀΓ^adda + 2B φᵀc)`, `B = Σ_{s older than t} a_ta_s(v_t − v_s) ≥ 0`.
   With `φ = 1` this is `m²aᵀΓ^CLa` (`aᵀ(Γ^CL − Γ^add)a = Σ_{t≠s}a_ta_s|v_t − v_s| = 2B`); under additive increments the cross term is `0` and it is `m²aᵀΓ^adda`.
   **So in both worlds the stated MSE carries the off-diagonal constant of the cohort means' own covariance (the `c` of (iii)), not the prediction error's.** `Γ^add` is the error of
   `μ̂` against the triangle's own realised ultimates (reserving, Merz–Wüthrich), which move with the pattern under the chain-ladder mean; a next-year target does not.
   *Weights.* The same split gives `Cov(X̄_i, X̄_j) = D_ij + m²(aᵀΓ^adda + B(φ_i + φ_j))`, diagonal included, so `K = D + m²(c₀11ᵀ + B(φ1ᵀ + 1φᵀ))` with `D` the
   known-pattern `K` and `c₀ = aᵀΓ^adda`. With design `1`, `Kc − ℓ = 1γ` reads `Dc − (ℓ − m²Bφ) = 1(γ − m²c₀ − m²Bφᵀc)`, so **`blup(K, ℓ) = blup(D, ℓ − m²Bφ)`** (exact
   given this `K`): only `φ − φ̄1` moves the weights; with `φ = 1` it is (iii) (`Core.blup_add_rankOne_one`). With unequal `φ` the weights tilt away from large-`φ` cohorts
   (rows that drive `f̂` and whose own estimates move with it), by `m²B(φ_j − φ_i)` against `ℓ`'s scale `τ²`: the pattern variance over the level variance, small
   (S152's paid sizes 500/2500: `m²B = 1.5 ×10⁻⁴` against `τ² = 49 ×10⁻⁴`). The MSE at any `c` is `MSE_D(c) + m²(c₀ + 2Bφᵀc)`.
   *Where `φ ≠ 1`.* `φ_{js,k}` = `(V_{js,k}/Σ V)/(E C_{js,k+1}/Σ E C)`, `V = E Var(C_{k+1} | C_k)`. Mack's `σ_k²C_k`: `φ = 1` at any sizes. Lognormal links with one CV for every
   row (`Var ∝ C_k²`): `φ_j = W_jΣW/ΣW²` for row sizes `W`; its volume-weighted mean is `1`, big cohorts above. A mix (process `∝ C`, parameter `∝ C²`) lies between.
   *Checked (S152, 200 000 draws, ×10⁻⁴, rule `c = ½e_k + ½·1/J`, `τ = 0.07`, extra MSE over the true pattern on the same draws).* Additive paid: 0.81 ± 0.02 vs `m²aᵀΓ^adda` 0.81
   (`Γ^CL` would give 2.85). Lognormal paid `J = 2`: 2.96 / 2.88 ± 0.07 vs `m²aᵀΓ^CLa` 2.98 (`Γ^add` 0.85; split: variance part 0.85, covariance part 2.17 vs `2m²B` 2.13); two ages
   5.63 / 5.69 ± 0.05 vs 5.66 (1.89); incurred 0.60 / 0.59 vs 0.59; `J = 4` 1.45–1.56 vs 1.49. Sizes 500/2500 (`φ` = 0.23/1.15): paid 2.57 / 4.11 ± 0.08 vs 2.64 / 4.06; two ages
   5.31 / 7.95 ± 0.06 vs 5.24 / 7.76 (the last 2.5% off: second order, like S151's residual, not chased).
   *For practice:* under the chain-ladder mean a pooled pattern costs a next-year price `m²aᵀΓ^CLa`, here 3.5 times the prediction-error figure (2.98 vs 0.85 on the paid pattern):
   the pattern's reserving parameter error (Mack, Merz–Wüthrich) understates its cost in a price. The triangle says which constant ((v): within-column slope of the increment on
   `C_k`). The weights stay the known-pattern ones unless volumes differ a lot under CV-constant noise, and then the tilt is small.
   *Lean (proved 2026-12-09):* `Core.blup_add_rankTwo_one` (`Blup.lean`, blueprint `cor:Blup_rankTwo_one`): for `K` and `K' = K + u1ᵀ + 1uᵀ + c11ᵀ` both PosDef,
   `blup(K', 1, ℓ, x₀) = blup(K, 1, ℓ − x₀u, x₀)` and `predMse_{K'}(ℓ) = predMse_K(ℓ) + c·x₀² + 2x₀·uᵀd*` at it (`K'` PosDef is a hypothesis); the
   moments stay derivations. `Core.blup_add_const_one` (`blup(K, 1, ℓ + t1, x₀) = blup(K, 1, ℓ, x₀)`, `cor:Blup_const_one`) and `Core.blup_sub_smul_add_const_one` / `blup_sub_smul_eq_centered_one` (`cor:Blup_tilt_one`) give the claim "only `φ − φ̄1` moves the weights": the weights see `u` only through `u − ū1`. *General:* first order, every world with additive increments or the chain-ladder mean, the same period weights for every cohort, `φ` constant over
   a cohort's years; not in Lean.
   **(vii) Does the volume rule `w p` survive a fitted pooled pattern? (question and design 2026-12-21, from the article 3 review `paper/reviews/2026-12-21-deepreview2-article3-review.md` B; sizes S193, `studies/runs/article3-pattern-size.js`; (b)–(d) answered 2026-12-21 by derivation, checked in S194, `studies/runs/article3-pattern-price.js`; Lean targets (1), (2) proved 2026-12-21.)**
   *Question.* Article 3 (Proposition 5.1) enters each young year as its chain-ladder ultimate with the noise of volume `w p`, a known pattern. With the pattern pooled over the
   cohorts and fitted, are the known-pattern weights still (nearly) best, for a cohort's level as target? (i)–(vi) treat the cohort means with given period weights `a`; the
   weights *across a cohort's years* (the volume rule itself) are not covered.
   *The mean (settles the review's Jensen point).* Chain ladder estimates `1/p_t = Π_{k≥a_t} f_k` by `Π f̂_k`. Under Mack's model (`f̂_k` unbiased and uncorrelated, Mack 1993
   Thm 2) `π_t = E[p_t/p̂_t] = 1` for a pattern from independent data, and the chain-ladder forecast is unbiased in-sample (Taylor 2003, Thm 1; `studies/literature.md`).
   The Jensen bias `E[p/p̂] > 1` of the article belongs to an estimator unbiased for `p` itself (a fitted curve), and to chain ladder under independent increments
   (Taylor 2003, Thm 3: upward, from the convex `Π f̂`), where it is second order in the pattern's error. So the common mean of Proposition 5.1 holds exactly in Mack's
   world and up to `O(Var f̂/f²)` in the additive one; the target covariance `ℓ` scales by `π` ((iv)), so it is unchanged in Mack's world.
   *An exact identity (derivation, every world, not in Lean).* Let `K' = K + E` with the same design `X`, target and `ℓ`; `d*` the BLUP for `K`, `d'*` for `K'`, `h = d* − d'*`
   (`Xᵀh = 0`). By the two normal equations, the price of keeping `d*` under `K'` is **`hᵀK'h = hᵀE d*`** (`hᵀK'd* = hᵀKd* + hᵀEd* = hᵀℓ + hᵀEd*`, `hᵀK'd'* = hᵀℓ`).
   If `E = XGXᵀ` (a term in the range of the design, e.g. a pooled-pattern factor with a mean per age), `hᵀX = 0` and the price is `0`: this generalizes
   `Core.blup_add_rankOne_of_mem_range` from rank one to any `G` (third instance, with `blup_add_rankOne_one`, `blup_add_rankTwo_one`).
   *A bound (derivation, `E ⪰ 0`, i.e. additive increments).* With `ε = sup{hᵀEh / hᵀKh : Xᵀh = 0}`, `hᵀEh ≤ ε/(1 + ε)·hᵀK'h`, and Cauchy–Schwarz on `hᵀEd*` gives
   **price `≤ ε/(1 + ε) · d*ᵀE d*`**: keeping the known-pattern weights costs at most a fraction `ε/(1+ε)` of what the pattern error already costs the rule (`d*ᵀEd* =
   m²aᵀΓa` for the shared part, `a_t = Σ_j d*_jt`: (iii)'s `c`, which no weighting removes). A product of two small numbers when both are small. Kantorovich
   (`Core.linMse_blupWeight_working_le`, `a = 1 − ε`, `A = 1 + ε`) bounds the same price by `ε²/(1 − ε²)` of the best error, which is useless at the `ε` below.
   *Sizes on the CAS paid triangle (S193, first-order `Γ` of (i), fitted `ν`, `τ²`, `m` of S181).* The shared part's `ε` (taken over all `h`, an upper bound) is 0.33 under
   additive increments (0.93 with (v)'s `Γ^CL`): **not small**, because the shared error is commensurate with a whole accident year of the portfolio (`(1 − p_1)Σ_j w_j/W_1`
   = 0.076 for the youngest year alone). Per company it is small: the youngest year's pattern variance is at most 1.5 % of its own noise `ν/(wp)` (largest company; median
   0.03 %), and the Hadamard parts (`Γ_tt` on the noise, `τ²Γ` on the level block) are below 0.1 %. So the bound gives price `≤ 0.25·d*ᵀEd*`; whether the true price is
   near `0` (the per-company scale) or near the bound is not yet computed. Incurred: not applicable (the incurred pattern is above 1 at every lag).
   *Open.* (a) The Lean form of the identity and the bound (Core, any `K`, `E`, design); the range case as the general `blup_add_of_mem_range`. (b) A sharper `ε` for the
   cohort-level target: the shared factor's worst `h` spreads over all companies (an age contrast of the collective mean), while a cohort's `h` is concentrated on its
   own years; a bound in the per-company scale (`(1 − p_t)w_jt/W_t`) would make the rule's survival a statement for every world. (c) Under the chain-ladder mean `E` is not
   `⪰ 0` ((v): `Γ^CL` is a max-kernel), so the bound needs `|hᵀEd*|` against `hᵀK'h` with `K' ⪰ (1 − ε)K`; open. (d) The exact price on CAS at fitted moments
   (one linear solve per company, 83 × 10 cells): a check of (b), not a substitute.
   *(b)–(d) answered (2026-12-21, derivation, every world with the shared pattern term `E = AGAᵀ`, `A` the cell → period aggregation, `G = m²Γ`, design `X = A1`; not in Lean; S194).*
   *Exact price in `T` dimensions.* For any rule `d` with `Σd = 1`, `MSE_{K'}(d) = MSE_K(d) + aᵀGa`, `a = Aᵀd` its period totals (the pattern error enters only through them).
   Minimising `hᵀKh` with `Aᵀh = α` fixed gives `αᵀM⁻¹α`, `M = AᵀK⁻¹A`, so **price `= max over 1ᵀα = 0 of 2αᵀGa* − αᵀ(G + M⁻¹)α`** (`a* = Aᵀd*`), i.e. `(Ga*)ᵀQ(Ga*)`
   with `Q` the inverse of `G + M⁻¹` restricted to contrasts. It needs only `K' ≻ 0`, not `G ⪰ 0`: **this settles (c)** (under `Γ^CL` the formula holds; the `ε/(1+ε)` bound does
   not, S194: price up to 0.64 `d*ᵀEd*`). The range case is `Gα = 0` on contrasts (`G = c11ᵀ`): price 0.
   *Shape of the new weights.* `K'd'* = ℓ + 1γ'` reads `Kd'* = ℓ + 1γ' − A(Ga')`, `a' = Aᵀd'*`. With Bühlmann–Straub blocks (`τ²11ᵀ + diag(ν/(w p))` per company, any target
   whose `ℓ` is constant on each company's cells), `K_k⁻¹` maps a vector to `diag(w p/ν)(vector − scalar·1)`, so **`d'*_kt = (w_ktp_t/ν)(κ'_k − δ_t)`, `δ = Ga'`, one tilt `δ`
   for all companies**: the pattern cannot break the volume rule, only multiply it by a period factor. Exactly, `|π'_kt/π_kt − 1| = |δ_t − π_kᵀδ|·W_k/(ν s'_k)` (`π_k` the
   `w p` shares, `W_k = Σ_tw_ktp_t`, `s'_k` company `k`'s total weight in `d'*`), and since `Γ`'s entries lie in `[0, v_1]` (`v_1` the youngest year's), spread`(δ) ≤ m²v_1‖a'‖₁`.
   With `s'_k ≈ z_k` (first order): **shape error `≲ m²v_1(1/τ² + W_k/ν)`** = pattern variance over the level variance plus pattern variance over the company's own noise
   (S193's per-company scale). So **(b): yes for the shape, with a floor**: a per-company bound holds plus a term `m²v_1/τ²` that does not shrink with the company.
   **No per-company bound holds for the price** (counterexample, S194: the three smallest companies, 0.005–0.009 % of volume, pay 7.0 ×10⁻⁵ of their MSE under `Γ^add`,
   1.0 ×10⁻³ under `Γ^CL`, against the median 1.0 ×10⁻⁴ / 1.5 ×10⁻³): the price lives in the collective mean's period totals, which every target shares.
   *(d) On CAS paid (S194, exact dense solves, 746 cells, `Γ^add` / `Γ^CL`):* price / MSE median 0.010 % / 0.15 %, max 0.22 % / 3.3 % (largest companies); price / `d*ᵀEd*`
   4–7 % / 16–64 %; volume rule's own-year proportions move by total variation ≤ 0.7 % / 2.0 %, the largest single-year relative change 3.7 % / 37 % (youngest year of
   the largest companies, whose weight is small). Hadamard parts change nothing visible. Identity, `T`-dimensional formula and shape form agree with the solves to 10⁻¹⁰.
   *For practice:* keep `w p` under a pooled fitted pattern: under additive increments it costs at most 0.2 % of the MSE on CAS; under the chain-ladder mean up to 3 % for the
   largest companies, whose youngest year should then be damped by the tilt `1 − (δ_t − π_kᵀδ)W_k/(νs'_k)`. *General:* the price formula and the shape form for every world with a
   shared first-order pattern term; the sizes for one triangle.
   *Lean (proved 2026-12-21).* (1) `Core.isGreatest_predMse_sub_blup_add_sandwich` (`Blup.lean`, blueprint `thm:Blup_shared_price`): for `K, K' = K + AGAᵀ ≻ 0`, `A` of
   full column rank, `X = AB` of full column rank, the price `predMse_{K'}(blup K) − predMse_{K'}(blup K')` is the greatest value of `2αᵀGAᵀd* − αᵀ(G + (AᵀK⁻¹A)⁻¹)α` over
   `Bᵀα = 0`, attained at `α = Aᵀ(d* − d'*)`; no sign condition on `G`. With it `predMse_add_sandwich` (`MSE_{K'}(d) = MSE_K(d) + aᵀGa`) and the range case
   `Core.blup_add_of_mem_range` (any `G₀` with `K + XG₀Xᵀ ≻ 0`), of which `blup_add_rankOne_of_mem_range` is now a corollary. (2) `PooledPattern.blup_pooledPattern`
   (`Reserving/PooledPattern.lean`, blueprint `thm:pooled_pattern_tilt`): with BS blocks `τ²[same company] + diag(ν/W)` on any set of cells, one common mean and a target
   constant on each company's cells, `d'*_i = (W_i/ν)(κ_{k(i)} − δ_{t(i)})`, `δ = GAᵀd'*`. The bounds of the entry (shape error, `ε/(1+ε)`) are not in Lean.
   *Credit:* not found (register N14); closest work logged: Hesselager & Witting (1988), Delong & Szatkowski (2025).

92. **The cost of aggregating cells to cohort means** (2026-12-08, Deep Review lead 2, `paper/reviews/2026-12-07-deep-review.md`; `Credibility/Core/CohortMeans.lean`; → 18).
   *Question:* the thesis blends the cohort means `μ̂ⱼ = Σₜ aⱼₜμⱼₜ` (eq. (22)). With volume shares `wⱼₜ/w_{*t}` moving over time, can the best linear unbiased
   predictor from all `J·T` cells, covariance `K̄` of eq. (16), hedge the period's correlated noise better?
   *Proved (distribution-free):* (i) any unbiased rule `c` on the cohort means predicts `μₖ` with the cell-level BLUP's error plus exactly `(Ac − d*)ᵀK̄(Ac − d*)`,
   `A` the aggregation (`Model.predMse_cohortMeans_eq_cells_add`, an instance of Handbook `res:blup`). (ii) **Lossless** when `σᵢₜ/σⱼₜ` does not depend on `t` for
   every pair with `ρᵢⱼ ≠ 0`: then the cell-level BLUP *is* the thesis's BLUP on the cohort means, lifted (`d* = A·blupWeight K (τ²I) k`), with the same MSE
   (`Model.blup_cells_eq_aggMat_mulVec_blupWeight`, `Model.predMse_blupWeight_eq_cells`). This covers both cases of the conjecture: `ρᵢⱼ = 0` off the diagonal, and
   proportional volumes `wⱼₜ = uⱼpₜ` with `σⱼₜ² = sⱼ²/wⱼₜ`. The reason: `K̄A` is then constant over each cohort's periods, so Core's lifting lemma applies.
   (iii) `K̄ ≻ 0` needs `ρ ≻ 0`; `ρ ⪰ 0` (enough for `K`, Finding 1) is not: two perfectly correlated cohorts with two periods give a singular `K̄`
   (`Model.cellCov_posDef`).
   *Numerical (exact, from (i); `τ² = s² = 1`, target cohort 1):* the condition is sharp in these examples: crossing shares `w = (1, 4; 4, 1)` cost 3.4% / 20% / 152% of
   the cell-level MSE at `ρ = 0.3 / 0.6 / 0.9`, `(1, 9; 9, 1)` 6% / 35% / 270%; proportional `(1, 2; 2, 4)` and `ρ = 0` cost 0. Realistic drift is cheap: one
   cohort growing 20% a year against a flat one over five years costs 0.16% / 0.91% at `ρ = 0.3 / 0.6`; `(1, 1.5; 1.5, 1)` 0.4% / 2.2%.
   *For practice:* with known moments, keep the cohort means unless shares swing strongly *and* cohorts are highly correlated; the cell-level BLUP's gain comes from
   differencing out a period's correlated noise, which needs a well-fitted `ρ` at the cell level.
   *Lean (2026-12-20, article 3, Theorem 3.1(iii)):* the exact test for one target: the price is zero iff `K̄(Ac*)` is constant over each cohort's periods
   (`Model.predMse_blupWeight_eq_cells_iff`; any cell covariance and weights: `Core.blup_cells_eq_cohortAgg_mulVec_iff`).
   *Contained in Finding 120 (2026-12-22):* (ii) and its converse (lossless for every target only under the `σ` condition), any `J`, `T`.
   **Not proved:** the cost with fitted moments.
   *Credit:* short step (Isotalo & Puntanen (2006), Theorem 3.1, a general criterion for lossless compression; read in full, §10ee).
93. **Constraining the portfolio weights to `b ≥ 0` does not remove negative `z`; it confines it to the excluded cohorts** (2026-12-08, S145, Deep Review lead 3, `paper/reviews/2026-12-07-deep-review.md`; algebra; Lean: `NonnegWeights`).
   *Claim tested* (reviewer): with `b ≥ 0`, `zⱼ < 0` cannot occur. *Result:* false as stated, true for the kept cohorts. Let `b` minimise `bᵀKb` over `b ≥ 0`, `Σb = 1`, so `Kb = s²1 + λ`, `λ ≥ 0`, `λⱼbⱼ = 0`, and let `zⱼ` be the best `z` for these `b` (`L = τ²I`: `zⱼ = (B−C)/(A+B−2C)` of eq. (7)). Then `B − C = τ²(1 − bⱼ) − λⱼ` and `zⱼ = (τ²(1−bⱼ) − λⱼ)/Var(μ̂ⱼ − μ̂)`. So `zⱼ ≥ 0` whenever `bⱼ > 0`, and `zⱼ < 0` iff `bⱼ = 0` and `λⱼ = (Kb)ⱼ − bᵀKb > τ²`. With unconstrained GLS (`λ = 0`) it is `zⱼ ∝ (1 − bⱼ)τ²`, negative iff `bⱼ > 1` (Core's `bestZ_eq`).
   *Numbers:* identity to 1e−10 in 16000 random `K`; in short fits (T = 3–5, J = 5–20, ρ .3–.9) `b ≥ 0` gives some `z < 0` in 14–52% of draws against ≤ 2% for GLS on the same `K̂`, and costs 0–161 MSE points (% of the oracle BLUP) against GLS on the same damped `K̂` (most at ρ .9, J ≥ 10, T = 3); it does cure the near-singular case (J = 5, T = 4–5, undamped: GLS 475–20992%, `b ≥ 0` 127–203%). Damping `K̂` (θ = ½ or θ̂) beats it almost everywhere and has no sign problem; the BLUP on damped `K̂` is best.
   *For practice:* use damping, not `b ≥ 0`, against near-singular `K̂`; if a hard sign rule is wanted, clip `z` to [0,1] (S145: never raised the MSE of the `b ≥ 0` fits).
   **Lean (proved 2026-12-08, `Credibility/Core/NonnegWeights.lean`):** `Core.bestZ_nonneg_of_nnGLS`: for `K ≻ 0`, `τ² ≥ 0`, `b` a minimiser of `bᵀKb` on `{b ≥ 0, Σb = 1}`, `zⱼ ≥ 0` whenever `bⱼ > 0`; `bestZ_neg_iff_of_nnGLS`: `zⱼ < 0` iff `bⱼ = 0` and `λⱼ > τ²`; `portMoments_bestZ_eq`: `zⱼ = (τ²(1−bⱼ) − λⱼ)/g`; KKT (`dotProduct_mulVec_le_of_isMinOn`, `mulVec_eq_of_isMinOn`) from the variational inequality along `b → eᵢ`; existence `exists_isMinOn_nnSimplex`. The statement holds as written.

94. **In-sample shock cancellation (H4) is false for equal volumes: the common shock never enters the plug-in cross term, which is negative for every damping θ; with unequal volumes a non-normal shock enters, in H4's direction but small** (2026-12-08, S146, S147 (`studies/runs/shock-cross-unequal.js`), Deep Review lead 4, `paper/reviews/2026-12-07-deep-review.md`; `studies/runs/shock-cross-term.js`; algebra and first-order derivation, not in Lean; → S13, 19–20).
   *Hypothesis tested* (S13, H4): a `Σ̂` fitted on the same years as the means covaries with this history's common shock, and GLS uses that, so damping towards the population `K` throws information away. *Setting:* J cohorts, equal volumes and σ, noise `√ρ·shock + √(1−ρ)·idiosyncratic`, mean variance `v`, `v' = (1−ρ)v`, pooled fit `ẑ(θ) = τ̂²/(τ̂² + v̂' + (1−θ)ĉ)`, rates `m̄ + ẑ(mⱼ − m̄)`; `A` = oracle − μⱼ, `B` = fit − oracle, as in `Core.Target.integral_sq_plugIn`.
   *Exact (any laws, any θ):* `J·E[AB] = E[(ẑ − z)Q]`, `Q = Σⱼ dⱼ(zdⱼ − (μⱼ − μ̄))`, `dⱼ = mⱼ − m̄`, and `Q` does not depend on the shock (the common shock sits in `m̄`, which `Σ dⱼ = 0` removes). So the shock's realization does not covary with the cross term; at θ = 1 `ẑ` is shock-free too. With normal idiosyncratic noise and levels the cross term is 0 for every θ and every shock law.
   *First order:* `E[AB] ≈ −(J−1)τ⁴v'[κₑv' + κᵤ(v' + h)] / (J²(τ²+v')(τ²+v'+h)²)`, `h = (1−θ)ρv`, with `κₑ`, `κᵤ` the excess kurtoses of the idiosyncratic noise mean and of the levels: **≤ 0 for every θ** when both are ≥ 0; no sign change with damping. Monte Carlo: noise term matches at J = 10 (−36.0 vs −34.8 ×10⁻⁶), level term approaches it as J grows (.69 of it at J = 10, .93 at J = 100).
   *For practice:* in this world damping costs through `E B²` (it biases `ẑ` down by `h`: ρ = .9, `E B²` 1109 → 21 ×10⁻⁶ from θ = 0 to 1, cross term −14 → −5), not through lost shock information; the reason to keep θ near 1 is the bias, which is S12's finding seen from the other side. Unequal volumes, where cohort j's mean loads the shock by `√(ρvⱼ)` and `B` can carry it (the rest of H4).
   *Unequal volumes (S147, app default world, J = T = 10, `fitCorr` common and full):* with one growth for all cohorts, `mⱼ = m°ⱼ + sⱼη̃` (`sⱼ = √(ρvⱼ)`) and the shock's part of Σ̂ is exactly `Ŝ_η ssᵀ`; `E[AB] = E[Σ ωⱼAⱼ(Δm°)ⱼ] + E[η̃ Σ ωⱼAⱼ(Δs)ⱼ]` with `Δ = d̂ − d*`, the second term 0 when s ∝ 1 (giving the equal-volume identity above). Under normal laws the cross term is still 0 (Monte Carlo ±10 ×10⁻⁶). A non-normal shock adds, to first order, `2E[AB]_κη ≈ 2κ_η Σⱼ ωⱼaⱼ[Σαₜ⁴ ∂_q gⱼ + (1 − Σαₜ⁴)/(T−1) ∂_λ gⱼ]` (`aⱼ = (d*s)ⱼ`, `gⱼ = (Δ(q, λ)s)ⱼ`, `q = η̃²`, `λ = Ŝ_η`): ≤ 0 and growing with θ, carried by `Ŝ_η`. A heavy-tailed shock year inflates both the means and Σ̂, and an undamped fit hedges it: **H4 holds in sign**. Monte Carlo has the sign and θ-shape at .4–.9 of the size. Default laws, ρ .9, full fit: the gamma-2 shock moves the cross term by −5 / −45 / −71 ×10⁻⁶ at θ = 0 / .5 / .9 (about 3% of the floor), while `E B²` falls 2942 → 1942. So the shock term adds roughly 7% to the case for θ near 1; the bias stays the main reason. θ = 1 and the common fit at θ ≥ .9 fail to be PD in 1–9% of draws (logged, not chased).
   **Candidate Lean target (not proved):** `Core.Target.plugIn_cross_zero_of_condNormal`: if, given a σ-algebra `G` (the shock), the data are jointly normal with a `G`-free conditional BLUP `d*`, then `E[AB] = 0` for every data-measurable `d̂` (the conditional form of `plugIn_mse_of_normal`); with the exchangeable decomposition `Σⱼ AⱼBⱼ = (ẑ − z)Q` as the model-level corollary. Low priority: S147 shows H4 matters only through a non-normal shock with unequal volumes, and little.

95. **Misstating the noise variance costs the rates asymmetrically, and which side is worse depends on `z`
   (proved: `NoiseMisstated.sq_zOf_sub_lt_add`, `sq_zOf_div_lt_iff`, `sq_zOf_div_eq_iff`,
   `errVar_zOf_sub_gt_add`, `errVar_zOf_div_lt_iff`)** (2026-12-08, Finding 47's open hypothesis).
   A fit plugs an estimate `s` of the noise variance `σ²` into `z = τ²/(τ² + s)`. The rate's error variance is
   `errVar(z*) + gap·(z(s) − z*)²` (`errVar_eq`): symmetric in `z`, not in `s`. For every world (numbers only,
   any distribution), whenever the blend's best factor is `τ²/(τ² + σ²)` (Bühlmann–Straub, diagonal `K`):
   (a) *additive* error `δ` (`0 < δ < τ² + σ²`): understating costs more, by the factor
   `((τ² + σ² + δ)/(τ² + σ² − δ))²`; (b) *multiplicative* error `c > 1` (the scale of a variance estimate,
   `σ̂² ∼ σ²χ²/df`): understating (`σ²/c`) costs more iff `τ² < σ²`, i.e. iff `z < 1/2`; overstating (`cσ²`) costs
   more iff `z > 1/2`; equal at `z = 1/2`. Example: `τ² = 1`, `σ² = 4` (`z = 0.2`), `c = 2`: understating moves `z` by
   0.133, overstating by 0.089. Consequence for Finding 47: the rates' target for `ζⱼ` is not the
   `σ̃ⱼ²`-MSE optimum `β²/(β² + Var σ̂²)`; for a multiplicative error the safer side is upwards for
   low-`z` (small, noisy) cohorts and downwards for high-`z` ones (corrected 2026-12-22: this said the reverse
   and cited S80 as support, which the theorem does not give). Not
   claimed: a closed-form best `ζⱼ` (it needs the distribution of `σ̂ⱼ²`, beyond second moments). Literature:
   Hirose–Lahiri (2018) on the over-shrinkage of EBLUP from low `τ̂²`; Longford (2013) on asymmetric loss for
   variance estimates (`studies/literature.md` §10bg).
   *Correction 2026-12-27:* this entry said "new". Part (b) is a short step from Mahler (1986).
   *Credit:* short step (Mahler 1986: relative increase `ρ(T − 1)²/(T + ρ)²` for `k` misstated by the factor `T`, `ρ` exposure over `k`; comparing `T` with `1/T` gives (b)). (a), the additive case, was not seen there; it is two lines of the same parabola.

96. **Pooling cards whose sums insured differ: the layer estimators read the spread of the cards' means
   as level variance; the matrix blend itself is unit-free (amounts or shares)** (2026-12-08,
   `notes/sums-insured.md`, proposal A7/E10; `Credibility/Fitting/LayerLimits.lean`; proved: unit-freeness
   (`VecBlendMoments.bestZ_conj`, `errVar_conj`) and the estimators
   (`LayerEstimation.Hetero.withinS_integral`, `lambdaHat_integral`: the Core statements
   `withinSI_unbiased`, `lambdaHatI_unbiased` with a `Λⱼ`, `Sⱼ` per card, plus `Λ̂` at the cards' means by
   `Core.UnbiasedMean.integral_eq_add`), Monte Carlo checked; → 52, 59, 63).
   *Question:* do the unequal-observation results cover a cover × layer grid in which a cover's sum insured
   empties the layers above it and a claim stops inside a layer? *Answer:* not `Unequal` (it misses readings of
   a level that exists; an empty layer's level is zero), but the vector model does, mostly as corollaries
   (one limit per cover: drop the empty cells, `P := R`; a partial layer and the mass at the limit are band
   functions of `LayerMoments.covariance_csum`, so the noise stays proportional to volume; cuts at every limit:
   a ragged prefix grid, `Blup` for prediction, `lambdaHat_unbiased` per entry on the cards that reach both
   layers). *New:* (a) in units `Dμ` the best matrix is `DZ*D⁻¹` and the error `D·errVar·Dᵀ`, so shares or
   amounts give the same premium with known moments; they differ only in which moments are common across
   cards. (b) If card `j` has its own `mⱼ`, `Λⱼ`, `Sⱼ`, then `E Ŝ = S̄` (df-weighted) and, with `wⱼ = vⱼ/v`,
   `D = Σwⱼ(1 − wⱼ)`, `m̄ = Σwⱼmⱼ`,
   `E Λ̂ = D⁻¹(Σwⱼ(1 − wⱼ)Λⱼ + Σwⱼ(mⱼ − m̄)(mⱼ − m̄)ᵀ + v⁻¹Σ(1 − wⱼ)(Sⱼ − S̄))`.
   *Counterexample to "pooled `Λ̂` is fine":* common `Λ`, `S`, two tiers whose limits fall inside one layer at
   different points: the layer's means differ, `Ŝ` is unbiased, `Λ̂` too large by `D⁻¹Σwⱼ(mⱼ − m̄)²`, so every
   card's `ẑ` on that layer is too high. *For practice:* cut the layers at the limits, or put the tier in the
   tariff before credibility (Finding 55). Monte Carlo (J = 4, unequal lengths and volumes, 400 000 draws):
   `E Λ̂` 2.405 against the formula's 2.402 (s.e. 0.003).

97. **The delta-method covariance of ultimates (handbook `res:ultSE`) needs uncorrelated targets across accident years**
   (2026-12-08, Lean: `Credibility/Reserving/UltimateSE.lean`; → 88, 90, 91). *Statement checked:* for estimators `g_s(D)` of
   the targets `T_s`, to first order `cov(e_s, e_t) = g_sᵀΣg_t − g_sᵀc_t − g_tᵀc_s + [s = t]Var T_s`, exact for linear
   `g`. *Result:* for affine estimators the exact covariance is `g_sᵀΣg_t − g_sᵀc_t − g_tᵀc_s + cov(T_s, T_t)`
   (`UltimateSE.cov_err_affine`, moments only); the handbook's last term is right only when the targets of different
   years are uncorrelated (`cov_err_affine_of_uncorr`). *Counterexample:* `g_s = g_t = 0`, `T_s = T_t = F`,
   `Var F > 0`: `cov(e_s, e_t) = Var F`, the formula 0. In the additive model of `res:ultErr` with independent years
   it holds; with a factor common to accident years (calendar shock, trend, a pooled pattern: Findings 88, 90, 91)
   the missing `cov(T_s, T_t)` is what S136 saw on CAS paid (neighbouring years' errors correlated about twice the
   model's). The "first order" (how close the linearized errors are to those of the nonlinear CL/BF estimators)
   is not proved. *For practice:* add `cov(T_s, T_t)` when the targets share a factor; a total's SE over years
   otherwise comes out too small.
   *Credit:* not assessed. Closest read: Merz, Wüthrich and Hashorva (2013), where a shared parameter adds the same covariance block between every two accident years.

98. **A severity law of exponential-family type makes layers redundant for the mean; they pay only for uncertain or
   heavy tails, and a scale family could cut the fitting price of `Λ` (remark, argued from the literature, not proved
   in Lean; the scale-family conjecture tested in S153 and S154: it does not pay at `P = 3` or `6`).** Owner's question (2026-12-09): is there a severity analogue of Finding 72's zero-modified
   (a, b, 1) counts, for aggregate data where only layer totals are seen? *Negative part.* Finding 72 gains because
   `(N, Z)` is sufficient for the count law. For claim sizes, a fixed finite set of statistics is sufficient for every
   claim count only in an exponential family (Pitman–Koopman–Darmois). With known shape (gamma, inverse Gaussian,
   Tweedie) `(N, T)` is already sufficient, and BS on `T/N` is exact Bayes under the conjugate prior (Jewell 1974;
   Ohlsson & Johansson 2006; `studies/literature.md`), so layer totals add nothing for the mean; the mirror of
   `FreqSevSufficiency.postMean_ne_of_uncertain_shape` is that an uncertain shape (or a lognormal/Pareto, outside the
   class) needs statistics such as `Σ log Y`, which layer totals `Σ g(Yᵢ)`, `g` piecewise linear, approximate. That is
   the only place the matrix blend (Finding 52) can gain from tail information, an exploration. *Estimation part
   (conjecture).* Finding 63's price `(P + 1)q/(J − 1)` comes from fitting `Λ` freely; a law fixes only the noise `S`
   (`LayerMoments`, with `J(T − 1)` degrees of freedom already). A scale family (cohort `j` has claims `sⱼY`, the
   exposure-curve assumption; Clark 2011) gives `Λ ≈ σ_s² v vᵀ`, `vₐ = d/ds E gₐ(sY)`, rank one (two with a frequency
   direction), so the fitting price would fall from `P + 1` free directions to about 2 and Finding 63's break-even `J`
   with it. *Tested (S153, `P = 3`, numerical): it does not pay.* The scale geometry holds (`Λ` within 3–5% of
   `f²(cθ²uuᵀ + cs²vvᵀ)`, top eigenvalue 96–99%), but rank 1 gains at most 0.5–1.5 points of the total premium's excess
   over the oracle blend (top layer up to 26, thin data `v = 200`, `J ≥ 60`), loses once volumes are large (2.3 → 4.4
   at `J = 200`, `v = 2000`: the 1.2% second eigenvalue becomes bias), does not lower the crossing `J` against split,
   and with a frequency spread, or a cohort-varying tail shape, costs 5–200 × (2.6 → 115): a missing direction is
   pooled completely. Rank 2 equals the free fit at `P = 3` (5 against 6 parameters). Finding 63's `J*` is above the
   free fit's empirical crossing by 1.7–6 × in 6 of 16 worlds, within a grid step in 8, below in 2. *Tested at `P = 6`
   (S154, equal-share layers, free 21 parameters, rank 1 / 2 / 3: 6 / 11 / 15): same answer.* The right rank (2) gains
   1.5–3.3 points of the total's excess in thin data (`v = 200`, `J ≥ 60`, lognormal; ≤ 0.6 Lomax) and up to 19 for the
   top layer, and loses at large volume (Lomax 32 against 3.3 at `v = 2000`: a 0.5% third eigenvalue is bias); rank 1
   is ×10–1000 off; a rank chosen by the data (eigenvalues of the whitened `B − Ŝ/T` above the Marchenko–Pastur edge) needs
   no hand-set number and stays within 0–6 points of free for `J ≥ 60`, but never beats it by more than 1.7 on the total. So
   the free PSD-projected fit stays the recommendation; a rank-`r` price is parked, no Lean target.
   *Credit:* short step (sufficiency under conjugacy: Jewell (1974); Ohlsson and Johansson (2006), for the redundancy of the layers); the scale-family tests are our numerics.

99. **A data-chosen cut has a floor: it gains at least the squared mean absolute deviation, so with no groups it
   costs about `(2/π)(n − 1)` degrees of freedom, not one (proved: `CutCurse.sq_sum_abs_le_cutGain`,
   `sq_sum_integral_abs_le`, `integral_abs_sub_wmean_ge`, `integral_cutGain_null_ge`; numerical: S155).** Review lead L1 and the paper's open
   direction "a correction for the winner's curse of a data-chosen cut" (S61, S96, Finding 43). Cut `n` cohorts
   (volumes `wⱼ > 0`, estimates `xⱼ`, weighted mean `x̄`) into two groups and predict each by its group's mean. The
   in-sample gain (drop in `Σⱼ wⱼ(xⱼ − ·)²`) is the between-group sum of squares `S_A²/W_A + S_B²/W_B`
   (`cutGain_eq`). **Pathwise, for every data set**, the cut at `x̄` gains at least `(Σⱼ wⱼ|xⱼ − x̄|)²/W`
   (`sq_sum_abs_le_cutGain`; `S_A = −S_B = ½Σwⱼ|xⱼ − x̄|` and `4ab ≤ (a + b)²`), so the best cut of the sorted estimates
   explains at least the share `(Σw|x − x̄|)²/(WΣw(x − x̄)²)` of the spread, Geary's ratio squared: about `2/π ≈ 64 %` for
   a bell-shaped spread, whatever the truth. **In expectation**, any joint law, correlations allowed:
   `E gain ≥ (Σⱼ wⱼE|xⱼ − x̄|)²/W` (`sq_sum_integral_abs_le`). **With no groups** (all levels equal) and independent
   noise of mean `0`, any law: `E|εⱼ − ε̄| ≥ (1 − wⱼ/W)E|εⱼ|` (`integral_abs_sub_wmean_ge`), so for `n` equal volumes
   and noise variance `σ²` the best cut gains in mean at least `((n − 1)²/n)(E|ε|)²`, `(2/π)((n − 1)²/n)σ²` under
   normal noise, against `σ²` for a cut fixed in advance (one degree of freedom, classical ANOVA). Sharp for normal
   noise and equal volumes: the best two-group split of a normal sample explains `2/π` (Engelman & Hartigan 1969,
   Hartigan 1978); S155 measures `E B* = 64.0σ²` against the floor's `63.4σ²` at `n = 100`.
   Why it matters for blending: a risk estimate for fixed groups (SURE with one parameter per group) is optimistic by
   a term of order `n`, which is S61's 2–74 % loss; and the ANOVA estimate of the group variance gives the fake groups a
   credibility `Z_G` near 1 (S155: 0.92 at `n = 20`, 0.984 at `n = 100`, any of normal, Laplace, skewed noise), as high
   as for real clusters `3σ` apart (0.98). The explained share does little better (0.69 at the null against 0.78 with
   clusters, `n = 20`). So **neither the explained share nor the group credibility of a data-chosen cut is evidence
   of groups**; a held-out year is (`CrossFit.integral_heldOutScore`), but weakly (Finding 60, S96).
   Correction, partial: subtract the null floor, i.e. count a data-chosen cut as `≈ (2/π)(n − 1)` parameters (normal,
   equal volumes; fewer with unequal volumes, 0.43n in S155), or the Engelman–Hartigan max-F test. Away from the null the
   search cost falls (well-separated clusters cost one parameter), so the floor is a statement at the null, not a
   uniform penalty; a uniform selection-adjusted risk is open. Not covered: cuts into more than two groups (the floor
   holds, since a finer partition gains more; the null mean is larger), and noise variances estimated from the data.
   Literature: `studies/literature.md` §10bp.
   *Credit:* not assessed. Closest work logged: Hofmeyr (2020) (the search cost of k-means as excess degrees of freedom, any number of groups), Akgün and Okui (2026) (tests after grouping on the same data).

100. **Soft membership against a data-chosen hard cut: neither wins in every world (numerical, S156; large-`n`
   formula derived under normal levels and noise, no Lean yet).** Review lead L1, step 2 after Finding 99. `n` cohorts,
   equal volumes, noise variance `σ²` (known), loss `Σⱼ(prediction − μⱼ)²/n`. Compared, all fitted, no hand-set
   numbers: Bühlmann–Straub on the cohorts (`x̄ + Ẑ(xⱼ − x̄)`), the hard cut (group mean of the median cut or of the
   best cut), and a hierarchical blend on the best cut (group level shrunk by Finding 99's ANOVA `Ẑ_G`, within-group
   `Ẑ_w` from the pooled within-group variance), also with Finding 99's null floor subtracted from the group gain.
   **Derivation, normal levels** `μ ~ N(m, τ²)`, normal noise, `s² = τ² + σ²`, `Z = τ²/s²`, large `n`: given the data,
   any predictor's loss is `Zσ²` (the posterior variance) plus its squared distance to the posterior mean
   `m + Z(xⱼ − m)`, which BS attains. The median cut predicts `m ± s√(2/π)`, so its excess per cohort is
   `E(s√(2/π)·sign u − Zu)² = s²[(Z − 2/π)² + 2/π − 4/π²] ≥ 0.231 s²` (`u ~ N(0, s²)`): **at least 23% of the total
   variance, at every `Z`**, i.e. 0.64σ² at `Z = 0`, 0.5σ² at `Z = ½`, 3.0σ² at `Z = 0.9`. The hierarchical blend
   converges to `Ẑ_G → 1` and `Ẑ_w → max(0, 1 − σ²/(s²(1 − 2/π)))`: the cut takes `2/π` of the spread, so the
   within-group variance it leaves is too small and `Ẑ_w` too low; excess `s²[(2/π)(a² − 2ab) + b²]`, `a = 1 − Ẑ_w`,
   `b = Z − Ẑ_w`: 0.64σ² at `Z = 0`, 0.5σ² at `Z = ½`, 0.18σ² at `Z = 0.9`. S156 (`n = 100`) matches: cut
   0.64 / 1.00 / 3.86 against theory 0.64 / 1.00 / 3.91, hier 1.09 against 1.08 at `Z = 0.9`.
   **Counterexample to "soft beats hard in every world": two tight clusters far apart.** Levels `±Δ/2` (halves), no
   within spread: the cut finds the clusters and its loss tends to `0` (`2σ²/n` per cohort with the true groups), while
   BS shrinks every cohort to one mean with `Z → Δ²/(Δ² + 4σ²)`, loss `≈ Zσ² → σ²`. S156: at `Δ = 3σ` the cut already
   wins (0.64 against 0.71, `n = 100`), at `6σ` 0.035 against 0.90 (×26). With a within-cluster spread `τ_w² = σ²`
   BS wins again at every gap up to `10σ` (0.97 against 1.00), and the hierarchical blend beats both from `Δ ≈ 6σ`
   (0.69 against 0.91 at `6σ`, 0.53 at `10σ`). **The hierarchical blend is no safe middle either**: at normal levels it loses to BS by 0.6σ² per
   cohort at the null (0.63 against 0.02, `n = 100`; Finding 99's fake-group credibility) and by ×1.2–2 at `Z` = ½–0.9;
   subtracting Finding 99's null floor `(2/π)(n − 1)²/n` from the group gain fixes the null (0.28) but not the
   within-group bias (0.98 against 0.52 at `Z = ½`). It beats the best cut it is fitted on in every world of S156 except tight clusters
   `≥ 6σ` apart (0.077 against 0.073, `n = 100`); the median cut, which knows the halves are equal, does better there.
   Reading: a hard cut is a step function fitted to the levels; it wins only when the levels are a step function (gaps
   of `≳ 3σ` between groups much tighter than the noise). For a continuous spread of cohort levels, the typical
   pricing case, plain Bühlmann–Straub beats it by at least 23% of the spread, and so does the hierarchical blend fitted on a
   data-chosen cut. The oracle `min(BS, cut)` is far below every fitted rule in clustered worlds, so what is still
   open is a **selection rule** that tells a step from a spread (bimodality, the cut's share `B*/T` against its
   null value `2/π`, a held-out year, Finding 60) and a within-group variance corrected for the cut (the `1 − 2/π`
   factor at normal levels). Candidate Lean target (normal-noise file): the per-cohort identity
   `E(s√(2/π)·sign u − μ)² = Zσ² + s²[(Z − 2/π)² + 2/π − 4/π²]` for the cut at the true mean (no sample median).
   *Credit:* not assessed. Closest work logged: Srinath and Venkataramanan (2018) (shrinking towards groups found in the same data, known variance, many units).

101. **Step or spread, chosen from the data: a held-out year, a covariance penalty or the Engelman–Hartigan test come within
   0.01–0.04 noise units of the oracle on average, and a selection-adjusted hierarchical blend needs no choice at all
   (numerical, S157; the identity behind it in Lean: `CutCurse.cutGain_eq_sum_mul`, `CutCurse.integral_cutGain`).** Review lead L1, step 3, the open item of Finding 100.
   Same worlds as S156 (`n` = 20, 100 cohorts, equal volumes, normal noise `σ² = 1` known; normal levels `Z` = 0–0.9; two
   clusters 1–10σ apart, within spread 0 or σ²), data as two years of half volume. **Identity (any data, any selection):**
   for groups chosen from `x` and group means `gⱼ`, the between sum of squares is `B* = Σⱼ wⱼ gⱼ(xⱼ − x̄)` (pathwise:
   `gⱼ − x̄` is constant on a group and `Σ_G wⱼ(xⱼ − gⱼ) = 0`). With `x = μ + ε`, independent noise of mean 0 and
   `Var εⱼ = σ²/wⱼ`: `E B* = E Σⱼ wⱼ(gⱼ − x̄)(μⱼ − μ̄) + σ²(df − 1)`, `df = Σⱼ wⱼ E[gⱼεⱼ]/σ²` (Efron's degrees of
   freedom of the grouped fit; `2` for groups fixed in advance, so the classical `E B = signal + σ²`), and
   `E W = E(within signal) + σ²(n − df)` in the equal-volume case. Finding 99 is the lower bound `df − 1 ≳ (2/π)(n − 1)` at
   the null. **Rule hierD** puts this into the hierarchical blend: `Ẑ_G = max(0, 1 − σ²(df̂ − 1)/B*)`,
   `Ẑ_w = max(0, 1 − σ²(n − df̂)/W)`, Jewell's form, `df̂` by parametric bootstrap. Large `n`, normal levels: `Ẑ_G, Ẑ_w → Z`,
   excess over BS `(2/π)Z²(1 − Z)σ² ≤ 0.094σ²` per cohort (at `Z = ⅔`), against `≥ 0.23 s²` for the cut and `≥ 0.5σ²` for
   S156's hier. S157 (`n = 100`, `R = 2000`): hierD is within 0.08 of the best of BS, best cut, hier in every world (mean
   0.032; `n = 20`: 0.14, mean 0.077), 0.13 against BS 0.91 on tight clusters 6σ apart, 0.53 against 0.96 on clusters 10σ apart with spread.
   **Choice rules** among BS, best cut, hier, hierD, excess over `min(BS, best, hier)` mean / worst, `n = 100`:
   held-out year (cross-fit both years, `CrossFit.integral_heldOutScore`) 0.012 / 0.06, below `min(BS, best)` itself
   on average (0.502 against 0.528); covariance penalty (Efron 2004: in-sample loss + `2σ² df̂/n`, `CrossFit.integral_score`)
   0.032 / 0.29 (misses tight clusters 4σ apart: picks BS two times in three); Engelman–Hartigan share `B*/T` above its
   simulated normal null 95% point (0.7000 at `n = 100`, mean 0.6467, `2/π` = 0.6366), else BS: 0.040 / 0.17; the
   nonparametric empirical Bayes reference (Kiefer–Wolfowitz NPMLE, normal noise) 0.020 / 0.10. At `n = 20` all are
   noisier: EH 0.061 / 0.17, CP 0.069 / 0.30, hierD 0.077 / 0.14, HO 0.080 / 0.21 (BS alone 0.18 / 0.87).
   **Dead ends:** the bootstrap must be centred at the moment-matched fit `x̄ + √Ẑ(x − x̄)` (Louis 1984); centred at `x` the
   spread doubles and CP picks hier at the null (0.58 against BS 0.09, `n = 20`, `R = 100`). Finding 99's floor
   subtracted on the `σ²` scale (S156's hierF) fails at `Z > 0` because the null gain scales with `s²`, not `σ²`; the
   bootstrap `df` scales correctly by construction. Contrast with Finding 60 (held-out years rarely choose between two
   credibility fits): here the candidates differ by up to ×10 in loss, so one held-out year separates them at `n = 100`.
   Reading for practice: before grouping cohorts by their own estimates, either check the grouping on a held-out year or
   shrink the groups with the selection-adjusted credibility; both need no hand-set number (EH needs a test level).
   *General* only as the identity and the large-`n` normal formula; the rankings are S157's worlds (equal volumes, known
   `σ²`, two groups). Literature: `studies/literature.md` §10bq. **Lean** (distribution-free, `CutCurse`): pathwise
   `cutGain = Σⱼ wⱼ gⱼ(xⱼ − x̄)` (`cutGain_eq_sum_mul`); in mean, for any measurable split and independent noise of mean 0,
   `E cutGain = E Σ wⱼ(gⱼ − x̄)(μⱼ − μ̄) + Σ wⱼE[gⱼεⱼ] − Σ wⱼ² Var εⱼ / W` (`integral_cutGain`), `− σ²` when
   `Var εⱼ = σ²/wⱼ` (`integral_cutGain_of_variance`). Open: the large-`n` normal formulas of Findings 100–101 (a
   `*Normal.lean` file).
   **Adjusted group credibility, known `df`** (Lean, distribution-free): with `df = Σⱼ wⱼE[gⱼεⱼ]/σ²` (`cutDf`, a
   number of the noise law, not bootstrapped), `E[B* − σ²(df − 1)] = E Σⱼ wⱼ(gⱼ − x̄)(μⱼ − μ̄)` exactly, for any measurable
   cut and any noise law with variance `σ²/wⱼ` (`integral_cutGain_sub_df`); `Ẑ_G·B*` is that statistic when `B* ≠ 0`
   (`adjGroupCred_mul`). **Not distribution-free, logged, not in the core:** (i) `Ẑ_G = 1 − σ²(df − 1)/B*` itself is a
   ratio; for `df ≥ 1` and `B* > 0` a.s. Jensen gives only `E Ẑ_G ≤ 1 − σ²(df − 1)/E B*` (downward), and its size, (ii) the
   upward bias of the truncation `max(0, ·)` and (iii) the net sign, all depend on the law of `B*` (normal noise: a
   `*Normal.lean` target). (iv) `df` estimated by parametric bootstrap (S157's `df̂`) needs a noise family to simulate
   from; its error enters as `σ²(df̂ − df)` and is not covered by the identity.
   **(i)–(iii) settled for a fixed cut** (2026-12-10, Lean `CutCurse`, `CutCurseNormal`): (i) Jensen proved as stated only
   when `1/B*` is integrable: `E Ẑ_G ≤ 1 − σ²(df − 1)/E B* = S/(S + σ²(df − 1))`, `S` the mean signal
   (`integral_adjGroupCred_le`, any noise law, `df ≥ 1`, `B* > 0` a.s.); the integrability hypothesis is needed, since
   Lean's integral of a non-integrable function is `0`. A fixed cut has `df = 2` for any noise law (`cutDf_const`). Under
   normal noise and a fixed cut, `B* = S_A²(1/W_A + 1/W_B)` with `S_A` normal of positive variance (`cutGain_eq_sq_mul`),
   so `E[1/B*] = ∞` (`not_integrable_inv_cutGain_of_normal`) and `Ẑ_G = 1 − σ²/B*` has **no mean**: `E Ẑ_G = −∞`
   (`not_integrable_adjGroupCred_of_normal`, `not_integrable_adjGroupCred_cutDf_of_normal`). The untruncated rule is
   unusable in mean; only `max(0, Ẑ_G)` is. (ii)–(iii) for the truncation, derivation and numerics, not in Lean: with
   `B*/σ² = (Z + δ)²`, `Z` standard normal, `E max(0, Ẑ_G) = E(1 − (Z + δ)⁻²)⁺`; at the null (`δ = 0`, target `0`) this is
   `4(1 − Φ(1)) − 2φ(1) ≈ 0.151` (integration by parts, `∫₁^∞ φ(z)z⁻²dz = φ(1) − (1 − Φ(1))`), upward. Against the
   ratio `δ²/(δ² + 1)` the net bias is `+0.151, −0.009, −0.198, −0.238, −0.191, −0.072, −0.008` at
   `δ = 0, 0.5, 1, 1.5, 2, 3, 5` (quadrature, scratch script): upward only near the null, downward from `δ ≈ 0.5`.
   Open (Lean target, exploration): the null value `4(1 − Φ(1)) − 2φ(1)` (needs `∫ φ/z²` on a half-line); the
   data-chosen cut (`df > 2`) under normal noise, where `B*` is no longer a scaled `χ²₁`.
   **Unequal volumes and an estimated `σ²`** (2026-12-13, S163, numerical; the open item A3 of the thesis proposal). The
   large-`n` excess `(2/π)Z²(1 − Z)σ²` survives an estimated `σ²`: with `σ̂²` from two years and the bootstrap `df̂`,
   hierD is within 0.004 of the known-`σ²`, true-`df` rule (`n` = 4000), and the formula is met within 0.002. It does
   **not** survive unequal volumes. The rule above has one `Ẑ_w` for every cohort; with lognormal volumes (log-sd 0.5,
   1) its excess is 0.03–0.19 and 0.07–0.82 per cohort against ≤ 0.094, mostly the cost of one `Z` for all volumes. A
   volume-aware `Ẑ_wj = wⱼτ̃²/(wⱼτ̃² + σ²)` (equal to `Ẑ_w` when `wⱼ ≡ 1`) brings it to 0.02–0.12 and 0.02–0.27. That is
   still up to 3.4 times the equal-volume value, close to `Ẑ_G²·meanⱼ(1 − Zⱼ)²(gⱼ − x̄)²` (`(1 − Z)²` replaced by its
   cohort mean, within 0.01 at log-sd 0.5 and 10–25% above at 1): small cohorts, whose group label is mostly noise, take
   the most of the group offset. So for real portfolios the hierD rule needs per-cohort within credibility, and even
   then a data-chosen cut costs up to `0.27σ²` per cohort at normal levels. Not in Lean (normal levels, large `n`).
   S155–S157 first used a random generator with period ≈ 10⁴ (S163 side result); rerun 2026-12-13 with mulberry32, numbers above are the rerun's (changes of a few hundredths, same conclusions).
   *Credit:* not assessed. Closest work logged: Hofmeyr (2020) (degrees of freedom for k-means).


102. **The plug-in BLUP of a total: exact excess, exact weight error, and a gate that must use the plug-in weights
   (Lean, distribution-free, `CoreTotal`; the general target of S158).** For `t = Σⱼ vⱼμⱼ` (`Σv = 1`), the best weights
   are the share-weighted sum of the cohort BLUPs, `ℓ*_v = Σⱼ vⱼℓ*ⱼ` (`totalWeight_eq_blup`: linearity in `v` holds
   because `Σv = 1` keeps the sum unbiased). Any unbiased weights, the plug-in `ℓ̂_v` of a working `(K̂, L̂)` included,
   lose exactly `(ℓ̂_v − ℓ*_v)ᵀK(ℓ̂_v − ℓ*_v)` (`predMse_totalWeight_working`). The weight error is exact in two
   geometries: `ℓ̂_v − ℓ*_v = Q̂(Δℓ_v − ΔK ℓ*_v) = −Q(ΔK ℓ̂_v − Δℓ_v)` with `Qr = K⁻¹r − (1ᵀK⁻¹r)b` (`totalWeight_sub_eq`,
   `totalWeight_sub_eq'`); S158's first-order form `−Ω⁻¹P(ΔΩℓ*_v − Δτ²v)` is the limit (`tendsto_totalWeight_sub_div`).
   **Gate:** excess `= ĝᵀQĝ = ĝᵀK⁻¹ĝ − (1ᵀK⁻¹ĝ)²/1ᵀK⁻¹1 ≤ ĝᵀK⁻¹ĝ` with `ĝ = ΔK ℓ̂_v − Δℓ_v` (`predMse_totalWeight_sub_le`;
   `Δℓ_v = (τ̂² − τ²)v` for `L = τ²I`). **Gap in S158's candidate statement:** the bound with the *true* weights,
   `excess ≤ (ΔKℓ*_v)ᵀK⁻¹(ΔKℓ*_v)`, is only first order (`totalPrice_le`). Counterexample: `J = 2`, `K = I`,
   `L = diag(1, 0)`, cohort 1 (`v = e₁`), `K̂ = 0.1I`, `L̂ = L`: `ℓ* = (1, 0)`, `ℓ̂ = (5.5, −4.5)`, excess 40.5 against
   0.81; the exact gate on `ℓ̂` gives 40.905. A `K̂` that understates the noise scale makes the plug-in weights extreme,
   and the error then acts on those weights, not on the true ones. Reading for practice: `K̂` matters for a total only
   through `ΔK` applied to the total's own weight vector; a gate computed from the fitted weights `ℓ̂_v` (with a bound
   on `ΔK`, e.g. Finding 65's style) is valid for any size of error, one computed from `ℓ*_v` only for small errors.
   *General:* yes (any `K ≻ 0`, `K̂ ≻ 0`, `L`, `L̂`, `v` with `Σv = 1`). **Total against cohorts (closed):** for shares
   `vⱼ ≥ 0`, `Σv = 1`, any `ΔK`, `ΔL`: `totalPrice ≤ Σⱼ vⱼ blupPrice_j` (`totalPrice_le_sum_blupPrice`), constant 1, not
   `J`, and no same-sign hypothesis (Jensen: `r ↦ rᵀQr = (Qr)ᵀK(Qr)` is convex, the total's `r` is `Σ vⱼrⱼ` because `Q` is
   linear). Sharp (`v = eⱼ`; all `rⱼ` equal). Numerics (20 000 random `K ≻ 0`, `ΔK`, `L`, `J ≤ 5`): max ratio 0.99999.
   The price of a total is therefore never worse than the average cohort's; the lower side has no bound (rⱼ of opposite
   signs cancel, price → 0 while the cohorts' stay positive). Signed `v` (short positions): `totalPrice ≤ (Σ|vⱼ|)·Σ|vⱼ|·blupPrice_j`, i.e. constant `(Σ|vⱼ|)²`
   against the `|v|`-weighted average (Lean: `totalPrice_le_abs_mul_sum_blupPrice`, `quad_sum_smul_le`; needs no `Σv = 1`;
   numerically sharp).
   **Exact gate from the true weights (closed):** if the working `K̂` understates `K` by at most the fraction `ε < 1`,
   `K̂ ⪰ (1 − ε)K` (no upper bound needed), then for any size of error, `ΔL` included,
   `excess ≤ rᵀK⁻¹r/(1 − ε)²` with `r = Δℓ_v − ΔKℓ*_v` (`predMse_totalWeight_sub_le_of_ge`; known `τ²`:
   `(ΔKℓ*_v)ᵀK⁻¹(ΔKℓ*_v)/(1 − ε)²`, `…_same_L`): the first-order gate times `(1 − ε)⁻²`. Proof: `h = Q̂r`, so
   `(1 − ε)hᵀKh ≤ hᵀK̂h = rᵀQ̂r ≤ rᵀK̂⁻¹r ≤ rᵀK⁻¹r/(1 − ε)` (the inverse reverses the Loewner order,
   `mul_dotProduct_inv_mulVec_le`, elementary). **Sharp:** for `K̂ = (1 − ε)K`, `L̂ = L` the ratio is
   `1 − bᵀKb/ℓ*ᵀKℓ*` (`K = I_J`, `L = diag(1, 0, …)`, `v = e₁`: `1 − 1/J → 1`); the counterexample above is `J = 2`,
   `ε = 0.9`: `40.5 = ½·100·0.81`. Numerics (40 000 random `K`, `K̂ ⪰ (1 − ε)K`, `L̂`, `v`, `J ≤ 5`): max ratio 0.99999998.
   Reading for practice: a lower bound on the fitted noise (e.g. `K̂ ⪰ 0.8K`, so a factor ≤ 1.56) turns the first-order
   price into a guarantee; overstating `K` (`ε ≤ 0`) needs no factor. Literature: the step is the Loewner
   anti-monotonicity of the inverse; the misspecified-covariance results noted in `studies/literature.md` (Kantorovich,
   Bloomfield–Watson) bound ratios of MSEs, not the excess through `ΔK`.
   **Norm form (closed):** if also `K̂ ⪯ (1 + ε)K`, i.e. `−εK ⪯ ΔK ⪯ εK` (`0 ≤ ε < 1`), and `L̂ = L`, then
   `excess ≤ ε²/(1 − ε)²·ℓ*_vᵀKℓ*_v` (`predMse_totalWeight_sub_le_of_abs_same_L`): a relative error of `ε` in `K` costs
   at most the fraction `ε²/(1 − ε)²` of the true weights' own noise variance (`ε = 0.2`: 6.25%). Step:
   `(ΔKx)ᵀK⁻¹(ΔKx) ≤ ε²xᵀKx` (`dotProduct_inv_mulVec_le_sq`, elementary: polarization on `εx ± K⁻¹ΔKx`, no
   spectral theorem).
   **Norm form with `ΔL` (closed):** with `Δℓ_v = totalCov L' v − totalCov L v`,
   `excess ≤ (‖Δℓ_v‖_{K⁻¹} + ε‖ℓ*_v‖_K)²/(1 − ε)²` (`predMse_totalWeight_sub_le_of_abs`; `‖r‖²_{K⁻¹} = rᵀK⁻¹r`,
   `‖x‖²_K = xᵀKx`). The two errors add in norm, not in square: the level error `τ̂² ≠ τ²` and the noise error `ε` can
   reinforce. Step: triangle inequality in the `K⁻¹`-norm (`dotProduct_inv_mulVec_sub_le`, Cauchy–Schwarz from the
   discriminant of `0 ≤ (u − tw)ᵀK⁻¹(u − tw)`). For `L = τ²I`, `L̂ = τ̂²I`: `Δℓ_v = (τ̂² − τ²)v`
   (`predMse_totalWeight_sub_le_of_abs_smul_one`). With `ε = 0` it is the exact first-order gate for a level error alone.
   **Sharp (checked):** take `K̂ = (1 − ε)K` and `Δℓ_v = s·Kℓ*_v`, `s ≥ 0` (the level error parallel to
   `−ΔKℓ*_v = εKℓ*_v`, so both errors push the weights the same way). Then `r = (s + ε)Kℓ*_v`,
   `ℓ̂_v − ℓ*_v = (s + ε)/(1 − ε)·(ℓ*_v − b)`, excess `= (s + ε)²/(1 − ε)²·(ℓ*ᵀKℓ* − bᵀKb)` against the bound
   `(s + ε)²/(1 − ε)²·ℓ*ᵀKℓ*`: ratio `1 − bᵀKb/ℓ*ᵀKℓ*` for every `ε` and every split `s` between the two errors.
   `K = I_J`, `L = I` (so `L = τ²I`, the `…_smul_one` case too), `v = e₁`, `ℓ* = e₁`, `τ̂² = 1 + s`: ratio `1 − 1/J → 1`
   (`J = 2`, `ε = 0.5`, `s = 1`: `ℓ̂ = (2.5, −1.5)`, excess 4.5, bound 9). At `ε = 0` the bound is `Δℓ_vᵀK⁻¹Δℓ_v` and is
   attained exactly when `1ᵀK⁻¹Δℓ_v = 0` (`K̂ = K`, excess `Δℓ_vᵀQΔℓ_v`). For `ε > 0` the supremum 1 is not attained
   (sketch: tightness of `(1 − ε)hᵀKh ≤ hᵀK̂h` and of `K̂⁻¹ ⪯ K⁻¹/(1 − ε)` forces `K̂ = (1 − ε)K` on `ℓ*_v`, then
   `1ᵀK⁻¹r ∝ 1ᵀℓ*_v = 1 ≠ 0` and the projection drops `bᵀKb`). Numerics (40 000 random `K`, `|ΔK| ⪯ εK`, `ΔL`,
   `J ≤ 5`): max ratio 0.9993. Edge (parked): for `L = τ²I` inside a model with noise, `K ⪰ τ²I` strictly, `Kℓ*_v ∥ v`
   needs `τ²1ᵀK⁻¹v = 1`, which fails, so the `…_smul_one` bound may be loose there by a factor not computed.

103. **The Kalman form of the predictor for a persistent common shock is the closed-form best linear predictor;
   with one state dimension and `φ ≥ 0` its per-year weights are never negative (proved, `Credibility/Models/Kalman.lean`).**
   Review lead L3 (`paper/reviews/2026-12-08-chatgpt-review.md` part D), first step. One series `x_t = θ_t + ε_t`,
   `θ_{t+1} = φ_tθ_t + η_{t+1}`, `Var θ₀ = p₀`, `Var η_{t+1} = q_t ≥ 0`, noise `r_t = s²/w_t > 0`, all uncorrelated,
   mean known; only second moments. Instances: AR(1) in its stationary law (`φ_t = φ`, `q_t = p₀(1 − φ²)`) is `Factor`'s
   `Γ = ar1 N p₀ φ` (`stateCovMat_eq_ar1`); the random walk (Gerber–Jones) is `φ ≡ 1`; a constant level with known
   collective mean (Bühlmann–Straub) is `φ ≡ 1`, `q ≡ 0`, `p₀ = τ²`. **Statement:** with `P₀ = p₀`,
   `k_T = P_T/(P_T + r_T)` (a BS credibility factor `w_T/(w_T + s²/P_T)` with `P_T` for `τ²`),
   `P_{T+1} = φ_T²(1 − k_T)P_T + q_T` and weights `g_{T+1} = φ_T((1 − k_T)g_T + k_Te_T)`, the Kalman weights solve
   `Kg_N = ℓ` (`normal_eq`), so they equal `Core.blup` with no fixed effect, `K⁻¹ℓ` (`weight_eq_blup`), with error `P_N`
   (`predMse_weight`) and nothing linear does better (`weight_optimal`); `K = L + diag(r) ≻ 0` with `L = BDBᵀ` the
   shock in its innovations (`K_posDef`). **Reading off the weights:** `g_T(s) = k_sΦ(s,T)Π_{s<u<T}(1 − k_u)`
   (`weight_eq_prod`), a discounted credibility sequence, `≥ 0` whenever every `φ_t ≥ 0` (`weight_nonneg`).
   **Against Finding 25 and Pinquet (2020)** (read in full, `studies/literature.md` §10bs): negative per-period weights need
   `φ < 0` (weights then alternate), a second state dimension (AR(p): Pinquet's Props. 6-7 give the exact condition for
   `p = 2`, all `φ_h ≥ 0`, and a sufficient one for `p ≥ 3`; a negative `φ_h` gives a negative weight at large volume) or
   several cohorts (Finding 25's two-cohort example is a cross-cohort effect). **The sign result for a stationary scalar
   AR(1) with `φ ≥ 0` and any unequal volumes is Pinquet's Props. 1, 3 (M-matrix argument); a level plus a stationary AR(1)
   shock on one series (a two-dimensional state, known mean) is his Prop. 8, stationary law, proof in his online appendix
   (not seen).** Our 20 000-world check agrees with it. **What is new against the literature** (corrected at the end of this entry)
   (`studies/literature.md` §10c, §10bs): the recursion itself is Gerber-Jones / De Jong-Zehnwirth; new here is the
   machine-checked equivalence with the repo's closed-form BLUP in `K = L + N` form, the explicit weight formula (Pinquet
   has no Kalman form) and the sign result **for time-varying `φ_t`, `q_t`, which includes the non-stationary random walk
   (Pinquet assumes stationarity)**; the sign result itself in the stationary case is not new. Pinquet does not treat
   several cohorts or a vector state. **Not covered (next steps, `studies/PLAN.md` Pending):** unknown mean (done: Finding 104), several cohorts / a vector state (`Factor`'s `τ²` level + `Γ` per cohort), Riegel's
   (2026) external prior on a calendar-year effect, estimation of `φ̂`, `q̂` with guarantees, and a reserving study.
   **Corrected 2026-12-30:** the sign result for time-varying
   `φ_t`, `q_t` is *not* new beyond a line. Sundt (1981, *Recursive credibility estimation*, read in full, `studies/literature.md`
   §10fn) has this recursion with a coefficient and variances that change by year ((11), from his Theorem 2); with
   `φ_t ≥ 0` every weight in it is nonnegative. He also gives the vector-state recursion (§5), so "open" above means open
   for us in Lean. What is left as ours is the Lean proof of the equivalence with the closed form.
   *Credit:* short step (Sundt (1981), (11), for the recursion and the sign with time-varying `φ_t`, `q_t`; Pinquet
   (2020), Props. 1, 3, 8, for the sign in the stationary case; the updating formulas for a level that stays in
   expectation go back to Gerber and Jones (1975), cited through Sundt, not read); recursion known (Bühlmann, H. and Gisler, A.
   (2005), Theorem 9.6, Case II); closest work logged: Sundt (1983), a finite-past recursion for covariances with a linear
   recurrence; De Jong and Zehnwirth (1983), the general filter, with only fixed levels in its credibility examples; Taylor
   (2018), the filter on a tree with walking levels (all read 2027-01-02, §10fv).
   Closest since: Ahn, Jeong, Lu and Wüthrich (2025), whose Bayes premium for Poisson counts with moving gamma levels
   has this recursion's weights (our algebra, computed; `studies/literature.md` §10fp).
   Also: Ahn, Jeong and Lu (2021), weights increasing towards the newest year under an AR(1) level (`studies/literature.md` §10fq).

104. **With an unknown mean the Kalman form is still the closed-form predictor: run the known-mean filter on the data
   and on the constant series, and put the leftover weight on the GLS mean (proved, `Credibility/Models/KalmanMean.lean`).**
   Review lead L3, step 2; the setting of Finding 103 with `x_t = μ + θ_t + ε_t`, `μ` unknown, target `μ + θ_N`,
   predictor unbiased for every `μ`: `Core.blup (K N) (replicateCol Unit 1) (ell N) 1`. **Innovations:** the
   known-mean filter's one-step errors `e_t(y) = y_t − Σ_{s<t} g_t(s)y_s` (`e = Ay`, `A` unit lower triangular) are
   uncorrelated for the data with variances `F_t = P_t + r_t` (`innovMat_mul_K_mul_transpose`), so `K⁻¹ = AᵀF⁻¹A`
   (`K_inv_eq`). **Statement** (`blup_one`, `blup_one_dotProduct`): `d* = g_N + (1 − Σ_s g_N(s))·K⁻¹1/I` with
   `K⁻¹1 = AᵀF⁻¹e(1)`, `I = 1ᵀK⁻¹1 = Σ_t e_t(1)²/F_t`, `e_t(1) = 1 − Σ_{s<t} g_t(s)` (`oneInnov_apply`); on data,
   `d*ᵀx = g_Nᵀx + (1 − Σg_N)·μ̂`, `μ̂ = Σ_t e_t(1)e_t(x)/F_t / Σ_t e_t(1)²/F_t`, the regression of the data's innovations
   on the constant's. No extra hypothesis (for `N = 0` both sides are `0`). **Reading:** the known-mean predictor puts
   weight `1 − Σg_N` on the collective mean; with the mean unknown, that weight goes on its GLS estimate, computed by
   the same recursion in one pass (two running sums), no `K` inverse and no diffuse prior. This is the augmented-filter
   idea of the state-space literature (de Jong's diffuse filter; reference to be checked and logged in
   `studies/literature.md` by a Default chat); new here is the machine-checked equivalence with the repo's
   universal-kriging BLUP. **Error** (step 3, `predMse_blup_one`): `MSE(d*) = P_N + (1 − Σ_s g_N(s))²/I`, the known-mean error plus the price of estimating `μ`; from `Core.predMse_blup` (`v − ℓᵀK⁻¹ℓ = P_N` by `predMse_weight`, and `(1ᵀK⁻¹1)⁻¹ = 1/I`). No extra hypothesis: for `N = 0` the predictor is the empty vector, `I = 0` and Lean's `x/0 = 0` gives `MSE = P_0` (the target is then not estimable, so this is a convention, not a result); for `N > 0` `1` is injective and `I > 0`. **Not covered:** vector state, estimating `φ`, `q`.

105. **A cohort's error given its own level is `z + (1 − z)ξ²` times the average error; the naive interval covers
   central cohorts at 96% and cohorts above 1.5 level-sd at 50–56%, with any noise law (derived by hand, simulated,
   S159; ratio and normal-noise coverage formula proved in Lean, the simulated coverages not)** (2026-12-12, review lead L4, first step; `studies/runs/cohort-intervals.js`,
   `studies/literature.md` §10bt). **Statement.** Take the base model with `E x̄ⱼ = θⱼ`, `Var x̄ⱼ = Dⱼ`, level
   variance `τ²`, `z = τ²/(τ² + D)`, a fixed collective mean `μ` and `ξ = (θⱼ − μ)/τ`. The thesis-side MSE averages
   over the levels: `E_unc(blend − θⱼ)² = zD = (1 − z)τ²`. Given the level, `Core.integral_sq_blend_given_level`
   (handbook result 22) gives `z²D + (1 − z)²(μ − θⱼ)²`. Their ratio is **`z + (1 − z)ξ²`**: below 1 for cohorts
   within one level-sd of the collective (at `ξ = 0` it is `z`), above 1 outside it, and averaging to 1 when the levels
   have mean `μ` and variance `τ²`. Only second moments are used. With estimated parameters the collective mean adds
   `(1 − z)²τ²/Σz` to both. **Under normal noise** (distribution layer; known parameters) the error given `θⱼ` is
   `N(−(1 − z)(θⱼ − μ), z²D)`, so the interval `blend ± 1.96√(zD)` covers with probability
   `Φ(1.96/√z − b) − Φ(−1.96/√z − b)`, `b = √((1 − z)/z)·|ξ|` (`ObservedBestNormal.prob_abs_blend_sub_le`,
   any critical value `c ≥ 0` in place of 1.96, `D > 0`): it is 95% only on average over `ξ ~ N(0, 1)`, 99.8% at
   `ξ = 0` and 49.9% at `ξ = 2.5` for `z = 0.38` (checked by simulation). **Numerical** (S159, `J = 30` cohorts, lognormal
   levels, volumes of lognormal spread, `T = 3, 5, 10`; normal, lognormal (skewness 6) and compound Poisson-gamma noise;
   fitted `σ²`, `τ²`): the naive interval covers 86–93% on average; by the cohort's true level at `T = 5`: low 90–91%,
   central 96%, upper 84–87%, **extreme (`ξ > 1.5`) 50–56%**; the noise law moves a cell ≤ 4 points. A parametric or
   residual bootstrap of the error (Chatterjee–Lahiri–Li style) adds about one point on average and none by level; a
   SURE-bias-aware critical value helps the extreme bin (59–68%) and hurts the rest; a split-conformal shrinkage interval
   (Zhang & Tuoto 2026, standardized) covers 95% on average at twice the width and 71–74% of the extreme cohorts. **For
   practice:** a per-cohort interval from the credibility MSE is a statement about a typical cohort; it is too wide for
   a central cohort and too narrow for an outlying one, and the blend underprices exactly the latter (blend `< 0.9θ` for
   81–85% of the extreme cohorts at `T = 5`, 73–77% at `T = 10`). The cure for one-sided risk is a loading that grows with
   `|x̄ⱼ − μ̂|`, not a wider symmetric interval. **Not claimed:** a distribution-free interval conditional on `θⱼ` (none
   exists in general: Barber et al. 2021, via Zhang & Tuoto); Reluga et al.'s 2–4% (needs a bias large against the
   noise); a closed form with estimated parameters. **Target.** Lean: the identity is proved, `Core.integral_sq_blend_given_level_ratio` (`ObservedBest.lean`); the normal-layer coverage formula in its own file
   (`*Normal.lean`), Opus. **Next (log only, not chased):** LINEX/asymmetric-loss premium of the blend (done: Finding
   106; the best loading given the level is the bias plus `(a/2)z²D`, not a multiple of the conditional variance, and
   the "cure" above holds only under skewed levels), a conditional interval with estimated bias that keeps average
   coverage (selective-inference style), levels with a heavy upper tail (S160: there the average-case LINEX loading
   fails in the mean; a general statement is open).

106. **The LINEX premium of the blend given the cohort's level: the best loading is the cohort's own bias plus
   `(a/2)z²D`; with normal levels the average-case premium `blend + (a/2)zD` is the best linear premium on average, and
   its excess at a given level is `linex₁(a(1 − z)(θ − μ − (a/2)zD))` (proved under normal noise,
   `Credibility/Distribution/LinexNormal.lean`); a loading that grows with `|x̄ⱼ − μ̂|` pays only when the levels are skewed (S160,
   numerical)** (2026-12-12, review lead L4, second step; → 105, 95; literature §10bt). **Setting.** As in Finding 105:
   `x̄ ~ N(θ, D)`, a fixed collective mean `μ` (`m` in Lean), a linear premium `w x̄ + (1 − w)μ + ℓ` with any weight `w`
   (the blend is `w = z = τ²/(τ² + D)`) and loading `ℓ`, and the LINEX loss `linex_a(e) = e^{ae} − ae − 1` on the
   shortfall `e = θ − premium` (`a > 0`: underpricing costs exponentially, overpricing linearly; Varian 1975, Zellner
   1986). **(b) Given the level** (`integral_linex_given_level`, `linex_given_level_le`): the shortfall is
   `N((1 − w)(θ − μ) − ℓ, w²D)`, so `E linex_a = (a²/2)w²D + linex₁(a(ℓ* − ℓ))`, `ℓ* = (1 − w)(θ − μ) + (a/2)w²D`,
   uniquely best for `a ≠ 0`. For the blend the best loading for this cohort is its **bias** `(1 − z)(θ − μ)` (signed,
   linear in `ξ = (θ − μ)/τ`: `(1 − z)τξ`) **plus `a/2` times its error variance given the level `z²D`**, which is
   smaller than the average `zD`. So the earlier note "loading `∝` the conditional variance" (Finding 105 "Next",
   literature §10bt (4)) is not right given the level: the variance part shrinks and the bias part dominates. `ℓ*` needs
   `θ`; it is an oracle. **(a) Averaged over levels `θ ~ N(μ, τ²)`** (`integral_linex_average`, `linex_average_le`):
   `E linex_a = (a²/2)V + linex₁(a((a/2)V − ℓ))`, `V = (1 − w)²τ² + w²D = zD + (τ² + D)(w − z)²`, so among linear
   premiums the credibility weight with the loading `(a/2)zD` (half `a` times the average MSE, what the core's MSE
   gives) is best, with loss `(a²/2)zD`. Under normal levels this is also the Bayes premium among all premiums
   (posterior `N(blend, zD)`, Zellner's posterior mean plus `(a/2)·`posterior variance; argued, not in Lean): **no
   feasible premium, linear or not, beats it on average, and a loading that grows with `x̄ − μ̂` only moves expected
   loss from the upper cohorts to the rest.** **The cost at a given level** (`linex_excess_average_loading`): using
   `(a/2)zD` instead of `ℓ*` costs `linex₁(a(1 − z)(θ − μ − (a/2)zD))`: zero at `θ = μ + (a/2)zD`, about
   `(a²(1 − z)²/2)(θ − μ)²` near it, exponential in `θ − μ` above it (checked by Monte Carlo in S160 at `ξ = −1, …, 3`:
   0.54, 0.06, 0.14, 1.54, 6.09 against the formula's 0.54, 0.06, 0.14, 1.54, 6.09; `z = 0.385`, `a = 2`). **Quantile
   (pinball) loss at level `α`** (derived by hand, not in Lean): given the level the best loading is
   `(1 − z)(θ − μ) + z√D·Φ⁻¹(α)`, on average `√(zD)·Φ⁻¹(α)`; the average-case premium underprices a cohort with
   probability `Φ(√((1 − z)/z)·ξ − Φ⁻¹(α)/√z)` (signed `ξ`; the one-sided twin of Finding 105's coverage formula),
   `1 − α` only on average; for `α = 0.9`, `z = 0.385`, `ξ = 2.5` it is 86%. **Numerical** (S160, S159's worlds:
   `J = 30`, `T = 3, 5, 10`, normal, lognormal and compound Poisson-gamma noise, fitted `σ²`, `τ²`, `a = 2`; mean LINEX
   loss): with **normal levels** the average-case loading wins overall (`T = 5`: 0.57–0.67 against 1.29–1.47 for a
   loading `(a/2)·`SURE estimate of the error given the level, 1.74–2.40 without shrinkage), and even in the extreme bin
   (`ξ > 1.5`: 2.0–2.4 against 3.6–4.0), although it underprices 81–83% of the extreme cohorts against 60–70%; with
   **S159's lognormal levels** (skewed) its mean loss explodes (5–160, carried by the extreme bin's 170–560 at `T = 5`; the
   median is as low as the growing loading's), while the growing loading stays at 0.7–2.8 and no shrinkage at 0.9–3.6. So the
   loading that grows with `|x̄ⱼ − μ̂|` (S159's "cure") is a fix for **skewed levels**, not for one-sided loss as such;
   central and low cohorts pay for it (overpricing `+0.41` to `+0.60` against `+0.25` to `+0.27` at `T = 5`, central bin).
   **For practice:** with roughly symmetric levels keep the blend and load it by `a/2` times the average MSE; an outlying
   cohort's underpricing is then the price of not knowing its level and does not call for a level-dependent loading.
   When levels are skewed (loss ratios with a long upper tail), the normal-level optimality fails and a loading that
   grows with the distance from the collective (or a fit on a skewed level law) is worth its cost. **Against the
   literature** (§10bt): the Bayes LINEX premium as posterior mean plus `(a/2)·`posterior variance is Zellner (1986); new
   here are the given-level decomposition (bias plus conditional variance), the exact excess of the average-case loading
   and the machine-checked statements. **Not claimed:** a feasible level-dependent premium that is optimal for skewed
   levels (a general statement for heavy upper tails: Finding 107, where the lognormal-level means turn out to be
   partial sums of an infinite expectation); estimated parameters in the Lean
   statements; the pinball case in Lean.

107. **Under LINEX loss the level law's right tail decides: a linear premium has finite expected loss iff the levels
   have an exponential moment at `a(1 − w)`, so with lognormal (or Pareto) levels every credibility premium with
   weight `w < 1` has infinite expected LINEX loss; with gamma levels and Poisson-type noise the Bayes LINEX premium is
   `blend · g(a zD/μ)`, `g(c) = −log(1 − c)/c` ((a) and (b) in Lean, `LinexMgf`, `LinexGammaPoisson`; simulated, S161)** (2026-12-12,
   review lead L4, third step; → 106, 105; literature §10bu). **(a) Finiteness, any level law.** Let `x̄ = θ + ε` with
   the noise `ε` independent of the level `θ`, `E ε = 0`, and price with `w x̄ + (1 − w)μ + ℓ`. Then the shortfall is
   `(1 − w)θ − wε − (1 − w)μ − ℓ`, so `E e^{a(θ − premium)} = e^{−a((1 − w)μ + ℓ)}·M_θ(a(1 − w))·M_ε(−aw)` (Lean `LinexMgf.integral_exp_shortfall`, integrability iff both factors: `LinexMgf.integrable_exp_shortfall_iff`; no exponential moment and `w < 1`, `a > 0` gives a non-integrable LINEX loss: `LinexMgf.not_integrable_linex_of_no_exp_moment`) and
   `E linex_a = that − a(E θ − E premium) − 1`. It is finite iff `M_θ(a(1 − w)) < ∞` and `M_ε(−aw) < ∞`. Normal levels
   and noise give back Finding 106 (a) (`e^{−aℓ + a²V/2}`). **Lognormal, Pareto or any level law without exponential
   moments: infinite for every `w < 1`**, whatever the loading, for the blend (`w = z`) as for the collective (`w = 0`);
   only `w = 1` (no shrinkage) is finite there. Gamma levels with rate `β = μ/τ²`: finite iff `a(1 − w) < β`. The same
   holds for a premium whose slope in `x̄` stays below 1 in the upper tail (e.g. `blend·g`, slope `zg`); a premium whose
   weight on `x̄` tends to 1 (the Bayes premium under a lognormal prior with normal noise, a loading quadratic in
   `x̄ − μ̂`) can be finite. Only first moments and the two moment generating functions are used; independence of
   noise and level is needed (it fails for Poisson-type noise, see (b)). **(b) Gamma levels, Poisson-type noise.** Let
   `θ ~ Gamma` with mean `μ`, variance `τ²`, and `W x̄/φ | θ ~ Poisson(Wθ/φ)` (over-dispersed Poisson, Tweedie `p = 1`,
   `D = E Var(x̄ | θ) = φμ/W`). Then (Jewell 1974 conjugacy; Lean `LinexGammaPoisson.bayesPosterior_gammaMeasure`, Bayes' rule for the count) `θ | x̄` is gamma with mean the credibility blend
   (`z = τ²/(τ² + D)`, collective `μ`) and rate `B = μ/(zD)` (`LinexGammaPoisson.bayesPosterior_eq_blend`), so its variance is **`zD·blend/μ`**: the average
   posterior variance `zD` scaled by the cohort's blend. The Bayes LINEX premium `(1/a) log E[e^{aθ} | x̄]` is
   **`blend · g(c)`, `c = a zD/μ`, `g(c) = −log(1 − c)/c = 1 + c/2 + c²/3 + …`** (Lean `LinexGammaPoisson.linex_premium_blend`, from the gamma mgf `(1 − a/B)^{−α}`, `integral_exp_mul_gammaMeasure`) (to first order the loading is
   `(a/2)·`posterior variance `= (a/2)zD·blend/μ`: Finding 106's loading, proportional to the blend), its posterior loss
   is `a·blend·(g − 1)` (`LinexGammaPoisson.posterior_linex_blend`) and its Bayes risk **`aμ(g(c) − 1)`** (`LinexGammaPoisson.bayesRisk_blend`: the negative-binomial marginal sums to 1 by Tonelli, `hasSum_marginal`, and the posterior means average to `μ`) (normal-world value `(a²/2)zD` to first order). It needs
   `c < 1`; at `c ≥ 1` every premium has infinite expected loss. Only `z`, `D`, `μ` enter: a fitted rule with no
   hyperparameter. **Numerical** (S161; S160's worlds plus gamma levels with ODP noise, `J = 30`, `τ² = 0.5`, fitted
   Bühlmann–Straub): Monte Carlo agrees with `aμ(g − 1)` (1.091 against 1.105 at `a = 2`, 0.196 against 0.195 at
   `a = 1`) and, with known parameters, `blend·g` beats `blend + (a/2)zD` by 25% at `a = 2`. With fitted parameters
   the gain in its own world is 4–10% (`a = 2`) or none (`a = 1`); with normal levels it costs 15–50%. With lognormal
   levels the simulated means of the average-case and gamma premiums are partial sums of a divergent mean (S160's
   5–160, S161's 2.4–1700); a Bayes premium under a fitted lognormal level law has the lowest medians and, at `a = 1`,
   the lowest means (0.18–0.20 against 0.21–0.30), but still blows up when `τ̂²` is fitted near 0. **For practice:**
   before pricing with an exponential (LINEX, exponential-utility) loss, check the level law's upper tail: if the
   cohorts' true loss ratios could be lognormal or Pareto, the expected loss of every shrunk premium is infinite and no
   average-case loading fixes it; only a premium that stops shrinking in the upper tail (or a bounded or linear-tailed
   loss, e.g. pinball) is safe. With gamma-like levels and Poisson-type data the Bayes premium is a multiplicative
   loading `g(a zD/μ̂)` of the blend; with roughly normal levels keep Finding 106's additive `(a/2)zD`. **Against the
   literature** (§10bu): the LINEX Bayes rule `(1/a) log` posterior MGF is Zellner (1986), the gamma–Poisson LINEX
   Bayes estimator is classical (e.g. Sadooghi-Alvandi 1990 for the Poisson mean), and Jewell's conjugacy gives the
   credibility form; new here are writing it in credibility terms (`blend·g(a zD/μ)`, risk `aμ(g − 1)`), criterion
   (a) for credibility premiums under heavy-tailed levels, and the fitted comparison. **Not claimed:** a feasible
   premium optimal under lognormal levels with fitted parameters; finiteness for fitted rules (`τ̂²`, `μ̂` random);
   (a) without independence of noise and level. **Lean:** done ((a) `LinexMgf`; (b) `LinexGammaPoisson`, premium, posterior loss and Bayes risk).

108. **The covariance of Henderson III / MINQUE, distribution-free: `Cov(θ̂) = H⁻¹ΓH⁻ᵀ` with
   `Γₖₖ' = 2 tr(QₖCQₖ'C) + Σᵢⱼₐ_b (Qₖ)ᵢⱼ(Qₖ')ₐ_b κ₄ᵢⱼₐ_b`; the fixed effects and the third cumulants never
   enter (Lean `Cumulants.covariance_henderson`)** (2026-12-13; part D with G; → 38, U4 in
   `notes/unification.md`). Setting: data `y` (any finite index) in `L⁴` with mean `Xβ`, covariance `C`, third
   cumulants `κ₃`, fourth cumulants `κ₄`; symmetric invariant forms (`QₖX = 0`), `Hₖₗ = Σ (Qₖ)ₚ_q(Vₗ)ₚ_q`,
   `θ̂ = H⁻¹(yᵀQₖy)ₖ` (`Core.henderson`). Joins `Core.henderson_unbiased` (mean) and `Cumulants.covQuad` (the
   covariance of two quadratic forms). **Why so little enters:** `covQuad` has five terms; the mean term and
   both third-cumulant terms carry `Qₖm`, and `Qₖ Xβ = 0` (`covQuad_of_mulVec_eq_zero`). So **skewed claims do
   not change the precision of a fitted `K`**, only their kurtosis does, and the result holds for every `β`.
   `C` is arbitrary here; with `C = Σ θₗVₗ` the same `θ̂` is also unbiased. **Gaussian case:** `κ₄ = 0` gives
   `H⁻¹(2 tr(QₖCQₖ'C))H⁻ᵀ` (`invQuadCov_gaussian`), the classical MINQUE variance under normality (Rao 1971;
   LaMotte 1973). **Independent sources** (`y = Xβ + Bξ`, independent `ξₛ` with fourth
   cumulants `c₄ₛ`, e.g. level, year shock, cell noise): the excess is `Σₛ c₄ₛ (BᵀQₖB)ₛₛ(BᵀQₖ'B)ₛₛ`
   (`invQuadCov_sources`), one number per source. **Practice:** a standard error of a fitted `τ̂²`, `Ĉ`, `ρ̂` that
   is valid for skewed, heavy-tailed claims, needing only an estimate of the excess kurtosis per source; the
   Gaussian `2 tr` form understates it whenever `c₄ₛ > 0` and `(BᵀQₖB)ₛₛ ≠ 0`. **For U4 (argued, not in Lean):**
   the plug-in's first-order excess has a `g₃`-type term `∇wᵀCov(θ̂)∇w`, which is now available for any `K`
   linear in its parameters; the cross term `2E[AB]` needs instead `cov(θ̂ₗ, (uᵀy)(vᵀy))` with the predictor's
   error vectors `u, v`, again `covQuad`, but the second form is not invariant, so its mean and `κ₃` terms stay.
   *Done 2026-12-13, Finding 109:* one pair of `κ₃` terms stays, the term `4(Qₖm)ᵀC(Mm)` drops; for the BLUP both go.
   **Known vs new (2026-12-13; `studies/literature.md` "Variance components with time correlation"):**
   known: the sandwich itself, `Cov(σ̂) = N⁻¹MN⁻¹` with `M` from the covariance of `vh(ttᵀ)`, `t = Bᵀy`
   invariant, for any distribution (Teunissen & Amiri-Simkooei 2008, *J. Geod.* 82, Cor. 2; MINQUE, BIQUE,
   REML are special cases there), the Gaussian form, and the covariance of two quadratic forms with `κ₃`, `κ₄`.
   New here: `Γ` written out for arbitrary fourth cumulants (they do so only for elliptical `t`), the
   `κ₃`-free statement made explicit, the per-source form, and the Lean proof. Rao & Kleffe (1988) not read.
   **Not claimed:** non-symmetric `Qₖ` (then `Qₖᵀ X ≠ 0` can let `β` in); the cross term itself (now Finding 109); a fitted `κ₄`.
   *Credit:* short step (Teunissen and Amiri-Simkooei (2008), Cor. 2, for the sandwich; Γ then follows from the covariance of two quadratic forms); closest work logged: Rao & Kleffe (1988).

109. **The plug-in's first-order cross term for any `K` linear in its parameters, fitted by Henderson III /
   MINQUE: `2E[AB] = 2 Σₗ Σₖ (H⁻¹)ₗₖ quadProdCov(Qₖ, a, gₗ)`; for the BLUP only the fourth cumulants
   enter (Lean `Cumulants.crossTerm_henderson`, `crossTerm_henderson_of_orth`, in `HendersonMoments.lean`)**
   (2026-12-13; part E with D and G; → 38, 108; U4a in `notes/unification.md`). Setting: cells `y` (any finite
   index; the target may be one of them) in `L⁴` with means `m`, covariance `C`, cumulant tables `κ₃`, `κ₄`;
   symmetric invariant forms (`Qₖm = 0`); the moment equations hold at the true `θ` (`Hθ = (Σ Qₖ∘C)ₖ`, e.g.
   `C = Σ θₗVₗ`), so `θ̂` is unbiased (`integral_henderson`). Predictor error at the true `θ`: `A = aᵀy`;
   first-order effect of the fit: `B = Σₗ (θ̂ₗ − θₗ) gₗᵀy`, `gₗ` the derivative of the weights in `θₗ`.
   **Step 1** (`covariance_henderson_mul`): `cov(θ̂ₗ, (uᵀy)(vᵀy)) = Σₖ (H⁻¹)ₗₖ quadProdCov(Qₖ, u, v)`,
   `quadProdCov(Q, u, v) = 2(Cu)ᵀQ(Cv) + (vᵀm) Σ Qᵢⱼuₖκ₃ᵢⱼₖ + (uᵀm) Σ Qᵢⱼvₖκ₃ᵢⱼₖ + Σ Qᵢⱼuₐv_bκ₄ᵢⱼₐ_b`
   (`covQuad` with the symmetrized `(uvᵀ + vuᵀ)/2`; the product is not invariant, so its mean lets one pair of
   `κ₃` terms in, the term `4(Qm)ᵀC(Mm)` still drops). **Step 2** (`crossTerm_henderson`): `E[(θ̂ₗ − θₗ)W] =
   cov(θ̂ₗ, W)` gives the assembly. **The BLUP** (`crossTerm_henderson_of_orth`): if the predictor is unbiased
   at every `θ` (`aᵀm = 0`, `gₗᵀm = 0`: `Xᵀd(θ) = x₀` for all `θ`) and `Qₖ(Ca) = 0`, then
   `2E[AB] = 2 Σₗₖ (H⁻¹)ₗₖ Σ (Qₖ)ᵢⱼ aₓ (gₗ)_b κ₄ᵢⱼₓb`: **no third cumulants and no Gaussian term**; with
   independent sources `Σₛ c₄ₛ (BᵀQₖB)ₛₛ (Bᵀa)ₛ (Bᵀgₗ)ₛ` (`sum_kappa4_sources`), one fourth cumulant per source.
   *Why `Qₖ(Ca) = 0` for the BLUP* (Lean `Core.Target.crossTerm_blup`, U4b, 2026-12-13): on the data rows
   `Ca = Kd − ℓ`, and the BLUP's Lagrange condition is `Kd − ℓ = Xλ`; `Qₖ` vanishes on the target's row and
   `QₖX = 0`. There, for data and target of a `Core.Target` (joint vector `Option n`), `K = Σθₗ Vₗ`, `K` and
   `XᵀK⁻¹X` invertible, all three conditions are proved for any directions with `Xᵀgₗ = 0`. **The derivative
   of the BLUP** (`Core.hasDerivAt_blup`): `∂d*/∂θₗ = blup K X (wₗ − Vₗd*) 0` for `ℓ = Σθₗwₗ`, a BLUP of a
   target with covariance `wₗ − Vₗd*` and mean 0 (so `Xᵀgₗ = 0`); `crossTerm_blup_deriv` takes this `gₗ`.
   **Practice:** heavy tails move the fitted predictor's MSE at first order only through `κ₄`, both in `g₃`
   (Finding 108) and in the cross term, for any linear covariance model (year shocks, crossed effects, layers),
   not just Bühlmann–Straub; skewed claims change nothing at this order. Under normality it is Kackar & Harville's
   (1984) zero. **Known vs new:** Chen, Lahiri & Rao (2025) give the cross term `g₄` (kurtosis only, no `κ₃`) for
   <!-- novelty: N25 2026-12-23 -->
   Fay–Herriot with the Prasad–Rao `ψ̂`, `D` known: checked below (U4c). The general form for any `K` linear in its parameters was not found
   in `studies/literature.md`; call it "a generalization", not "new", until Rao & Kleffe (1988) is read.
   Finding 38 (Bühlmann–Straub, its own estimators, not Henderson III) has the same shape (`κ₄` only).
   **Not claimed:** the remainder beyond first order; the sign (Finding 39: it can be positive); estimators other than
   Henderson III / MINQUE (a fit covered only once written as `H⁻¹(yᵀQₖy)` with invariant `Qₖ`; truncation at 0 is outside).
   **A known part of `K`, and Fay–Herriot** (U4c, 2026-12-13; Lean `Core.hendersonKnown`, `FayHerriotCrossTerm.lean`).
   *Known part:* if `C = D + Σθₗ Vₗ` with `D` known, fit `θ̂ = H⁻¹(yᵀQₖy − Σ Qₖ∘D)ₖ` (`hendersonKnown`). It is the
   plain estimator less a constant, so `θ̂ − θ` equals the plain one's deviation from its own mean
   `θ + H⁻¹(Σ Qₖ∘D)ₖ` (`hendersonKnown_shift`), and `crossTerm_henderson`, `_of_orth`, `Core.Target.crossTerm_blup`,
   `_deriv` now state it with `D` (`D = 0`: every component estimated): **`D` does not enter the cross term.**
   *Fay–Herriot* (`crossTerm_prasadRao`): `yⱼ = xⱼᵀβ + vⱼ + eⱼ`, `K = diag D + ψI`, target `θᵢ = x₀ᵀβ + vᵢ`
   (no `eᵢ`; `ℓ = ψeᵢ`, `Var θᵢ = ψ`), Prasad–Rao `ψ̂ = (yᵀQy − tr(QD))/tr Q` for any symmetric `Q` with `QX = 0`,
   independent sources `vⱼ` (fourth cumulant `c₄v`) and `eⱼ` (`c₄eⱼ`). Exactly, for any design:
   `2E[AB] = (2/tr Q) Σⱼ Qⱼⱼ gⱼ (c₄v(d*ⱼ − [j = i]) + c₄eⱼ d*ⱼ)`, `d*` the BLUP weights, `g = ∂d*/∂ψ =
   blup K X (eᵢ − d*) 0`. *Known mean* (`crossTerm_prasadRao_known_mean`: no `β`, `Q = I`): `d* = γᵢeᵢ`,
   `γᵢ = ψ/(ψ + Dᵢ)`, `g = Dᵢ/(ψ + Dᵢ)² eᵢ`, and with `c₄v = κ_vψ²`, `c₄eᵢ = κ_eᵢDᵢ²` (excess kurtoses)
   `2E[AB] = 2ψDᵢ²(Dᵢκ_eᵢ − ψκ_v)/(m(ψ + Dᵢ)³)` = **exactly `2g₄`** of Chen, Lahiri & Rao (their AMSPE has `2g₄`).
   *With `β` estimated* (derivation, not in Lean): Prasad–Rao's `Q = I − X(XᵀX)⁻¹Xᵀ`, `tr Q = m − p`,
   `Qᵢᵢ = 1 − hᵢᵢ`. The BLUP is `d* = γᵢeᵢ + (1 − γᵢ)WXM⁻¹x₀` (`W = K⁻¹`, `M = XᵀWX`), so off area `i`
   `d*ⱼ = O(m⁻¹)` and `gⱼ = O(m⁻¹)`, and on it `d*ᵢ = γᵢ + O(m⁻¹)`, `gᵢ = Dᵢ/(ψ + Dᵢ)² + O(m⁻¹)`. In the sum, the
   `j = i` term is the known-mean bracket `+ O(m⁻¹)`; the `m − 1` others are `O(m⁻²)` each, `O(m⁻¹)` together;
   `2/(m − p) = 2/m + O(m⁻²)`. Hence `2E[AB] = 2g₄ + O(m⁻²)`: **agreement to leading order**, under their
   regularity conditions (`xⱼ`, `Dⱼ`, `c₄eⱼ` bounded, `M/m` bounded below, so `hᵢᵢ = O(m⁻¹)`). What differs:
   ours is the exact expectation of the first-order term for every `m` and any invariant `Q`; theirs bounds the
   remainder (`o(m⁻¹)`), which ours does not claim. The `O(m⁻²)` part carries `c₄eⱼ` of other areas through `β̂`.
   **Year shocks** (U4c part 2, 2026-12-13; Lean `YearShock.crossTerm_yearShock`, `kappa4_sum_eq`, in
   `Fitting/YearShockCrossTerm.lean`). Cells `yⱼₜ = xⱼₜᵀβ + uⱼ + ηₜ + eⱼₜ`: cohort levels (`τ²`), one year shock per
   period shared by all cohorts (`c`), cell noise (`s²/wⱼₜ`), uncorrelated; `K = c[t = t'] + τ²[j = j'] + s²diag(1/w)`
   (`Shock`'s table with `C = c11ᵀ`, one `s²`: `K_apply`). Target cohort `i`'s level `x₀ᵀβ + uᵢ` (`ℓ = τ²[j = i]`,
   directions `w = (0, row i, 0)`). `(c, τ², s²)` by any symmetric Henderson forms `Q₀, Q₁, Q₂` (`QₖX = 0`, `H`
   invertible, no known part); independent sources `uⱼ` (`c₄u`), `ηₜ` (`c₄η`), `eⱼₜ` (`c₄eⱼₜ`). Exactly, for any design:
   `2E[AB] = 2 Σₗₖ (H⁻¹)ₗₖ S(Qₖ, d*, gₗ)`, `S(Q, d, g) = c₄u Σⱼ Q[j,j](dⱼ· − [j = i])gⱼ· + c₄η Σₜ Q[t,t]d·ₜg·ₜ +
   Σⱼₜ c₄eⱼₜ Qⱼₜ,ⱼₜ dⱼₜgⱼₜ`, `Q[j,j]` the sum of `Q` over cohort `j`'s cells, `Q[t,t]` over period `t`'s, `dⱼ·`, `d·ₜ`
   cohort and period sums, `gₗ = blup K X (wₗ − Vₗd*) 0`. Each source enters through the sums over the cells it
   loads. *Reading:* the shock's kurtosis enters only through the period sums of the forms and weights; forms blind
   to year effects (`Qₖ1ₜ = 0` for all `t`) drop it, but then `H`'s shock column is 0 and `c` is not fitted. With
   year shocks the target here excludes next year's shock; an independent future shock loads only on the target,
   where every `Qₖ` is 0, so it would not enter either (not stated in Lean). Consistent with Finding 94 (a common
   shock with equal volumes never enters the pooled plug-in's cross term): there the forms are within-year
   contrasts. App check: S164.
   *Balanced closed form* (2026-12-13; Lean `YearShock.crossTerm_yearShock_balanced`, J, T ≥ 2; checked to 10⁻¹⁵ against `yearshock-cross.js`'s
   `formula` with `w` constant, (J, T) = (6, 4), (3, 7), two `θ`, two `w`). `wⱼₜ = w`, `X = 1`, `ν = s²/(wT)` (variance
   of a cohort's mean noise), `z = τ²/(τ² + ν)`, excess kurtoses `κ_u = c₄u/τ⁴`, `κ_e = c₄e w²/s⁴`. `K`'s eigenspaces are
   the two-way ANOVA ones (grand mean, cohort contrasts, period contrasts, interaction). Then
   `d*ⱼₜ = (z[j = i] + (1 − z)/J)/T` (`c` does not enter: the shock sits in every cohort's mean alike);
   `g_c = 0`, `g_τ² = (z(1 − z)/τ²)v`, `g_s² = −(z(1 − z)/s²)v`, `vⱼₜ = ([j = i] − 1/J)/T`;
   for 'proj' (`Qₖ = PVₖP`: `Q_c = J·P_period`, `Q_τ² = T·P_cohort`, `Q_s² = P/w`)
   `H = [[J²(T−1), 0, J(T−1)/w], [0, T²(J−1), T(J−1)/w], [J(T−1)/w, T(J−1)/w, (JT−1)/w²]]` (rows `c, τ², s²`), i.e. the
   ANOVA estimators `ŝ² = w·SS_E/((J−1)(T−1))`, `τ̂² = (SS_A/(J−1) − ŝ²/w)/T`. Shock term of `S`: `v·ₜ = 0`, so 0; with
   `g_c = 0`, **`c` and `c₄η` drop out entirely**. Level term `S_u(Qₖ) = −c₄u(1 − z)Qₖ[j,j](J − 1)/J`, noise term
   `S_e(Qₖ) = c₄e diag(Qₖ) z(J − 1)/(JT)`. Summed against `H⁻¹`:
   **`2E[AB] = −(2(J − 1)/J²) z²(1 − z) ν (κ_u + κ_e/T)`**, or, relative to the known-mean MSE `(1 − z)τ² = zν`,
   `2E[AB]/((1 − z)τ²) = −(2(J − 1)/J²) z(1 − z)(κ_u + κ_e/T)`, at most `(κ_u + κ_e/T)(J − 1)/(2J²)` (at `z = ½`).
   `κ_e/T` is the excess kurtosis of a cohort's mean noise: it is a one-way Bühlmann–Straub term on cohort means. Sign:
   heavy tails in either source lower the MSE here (unlike Prasad–Rao with known `D`, where noise kurtosis raises it:
   there `D` is known; here `s²` is fitted from the same cells). **MINQUE gives the same value** (2026-12-13, Lean
   `YearShock.crossTerm_yearShock_balanced_minque`): Henderson III depends only on the span of its forms (any
   invertible `M`, `Q'ₖ = Σ MₖₘQₘ`: `H' = MH`, `(yᵀQ'y) = M(yᵀQy)`, so `θ̂` is the same for every `y`; `Core.henderson_recombine`,
   `hendersonKnown_recombine`), and balanced MINQUE at the true `K` is such a recombination: with `σ = s²/w`,
   `λ_A = σ + Tτ²`, `λ_B = σ + Jc`, `RV_cR = PV_cP/λ_B²`, `RV_τR = PV_τP/λ_A²`,
   `RV_sR = PV_sP/σ² + (λ_B⁻² − σ⁻²)PV_cP/(wJ) + (λ_A⁻² − σ⁻²)PV_τP/(wT)` (`minqueForms_bal`, lower triangular,
   det `(σλ_Aλ_B)⁻²`). So the numerical agreement in `yearshock-cross.js` is exact. In general: any two fits whose
   forms span the same space have the same cross term (indeed the same `θ̂`); MINQUE differs from the ANOVA fit only
   when its forms leave that span (unbalanced data). Order `1/J`, not `1/(JT)`: more periods do not
   remove the level part. Lean proves `d*`, `gₗ` by the Lagrange conditions (`blup_bal`, `blupDeriv_bal0`–`2`),
   `H` and an explicit `H⁻¹` (`hendersonMat_bal`, `hBal_mul_hBalInv`), no eigen-decomposition needed. **Not done:**
   the unbalanced case beyond S164's numbers; which forms, see Finding 110.
   *Credit:* not found (register N25); closest work logged: Chen & Lahiri (2011), Theorem 2.1 (the exact price in the balanced normal case).

110. **The plug-in's first-order cross term depends on the fit, not only on the model: it is linear in the
   estimator matrices, and invariant unbiased Henderson III / MINQUE fits reach every value unless the
   fourth-cumulant table lies in the model's span** (Lean `Core.Target.crossTerm_fit_eq`, `crossTerm_fit_sub`,
   `crossTerm_fit_surj`, in `Fitting/CrossTermFit.lean`) (2026-12-13; part E; exploration; → 109).
   *Statement.* Setting of Finding 109's BLUP case (`Core.Target`, `K = D + Σθₗ Vₗ`, any invariant symmetric
   forms `Q`, `H` invertible). With the **estimator matrices** `𝒬ₗ = Σₖ (H⁻¹)ₗₖ Qₖ` (`hendersonEst`: `θ̂ₗ = yᵀ𝒬ₗy`
   less the known part, `⟨𝒬ₗ, Vₘ⟩ = [l = m]`) and the fit-free table `Fₗ(i, j) = Σₒ Σ_b aₒ (gₗ)_b κ₄(i, j, o, b)`
   (`crossTable`; `a = (d*, −1)`, `gₗ = ∂d*/∂θₗ`): `2E[AB] = 2 Σₗ ⟨𝒬ₗ, Fₗ⟩`. Two fits differ by
   `2 Σₗ ⟨𝒬ₗ − 𝒬'ₗ, Fₗ⟩`, where `Δₗ = 𝒬ₗ − 𝒬'ₗ` is symmetric, invariant and blind to the model (`⟨Δₗ, Vₘ⟩ = 0`);
   `Δ = 0` iff the fits are the same estimator (same span of forms: Finding 109's MINQUE = ANOVA in the
   balanced case). Conversely, if one such `Δ` has `Σₗ ⟨Δₗ, Fₗ⟩ ≠ 0`, the fits `𝒬 + tΔ` (still invariant and
   unbiased, `H = 1`) reach **every** real cross term. So the cross term is fixed by unbiasedness and
   invariance alone iff the invariant part `PFₗP` of each table lies in `span{PVₘP}` (`P` the residual
   projector); that equivalence is argued here (orthogonal complement within invariant symmetric matrices),
   Lean has the two directions as `crossTerm_fit_sub` and `crossTerm_fit_surj`.
   *Year shocks* (S165, exact: Lean's formula evaluated in floating point, J = 6, T = 4, seven volume designs,
   two parameter sets). The ANOVA-type forms `PVₖP` and MINQUE at the true `K` (`RVₖR`, REML's first step) give
   the same `𝒬` only with equal volumes; with volumes varying by cohort, by period, both, or by cell, the
   `𝒬ₗ` differ by order one (relative max gap 0.6–3.5). Cross term at all excess kurtoses 6, % of the BLUP's
   MSE, `(c, τ², s²) = (0.5, 1, 2)`: smallest cohort `proj` −79 / `minque` −24 (volumes by cohort), −61 / −22
   (S164's volumes), −47 / −34 even with mild spread (volumes ×0.8–1.6); largest cohort −12 / −20 (the
   order flips). Mostly through the noise kurtosis: per unit `κ_e`, smallest cohort −9.5% (`proj`) against
   −1.9% (`minque`); the level part `κ_u` moves less (−3.7 / −2.1). Volumes varying only by period: the
   level and noise parts agree to 3 digits, only the shock part differs (−0.81 / −1.57). Even balanced, the
   cross term is not fixed by unbiasedness: `PFₗP` has 92% of its norm outside the span (the level table
   weights cohort `i` differently from the others), so a fit treating cohorts unequally gives another value;
   fits symmetric in the cohorts (ANOVA, MINQUE) agree.
   **Practice:** a reported second-order MSE term for non-normal claims belongs to an estimator, not to the
   portfolio: the ANOVA / Henderson fit and REML (whose first-order deviation is MINQUE's at the true `K`)
   give different values with unequal volumes, by up to a factor 3 at small cohorts. Use the cross term of
   the fit actually used. **Not claimed:** which fit minimizes the full first-order MSE `E[B²] + 2E[AB]`
   (the cross term alone is not a criterion: making it very negative also moves `E[B²]`; *done 2026-12-13,
   Finding 111*); a proof that
   `PVₖP` and `RVₖR` span different spaces for every unequal design (numerical, six designs); the Lean
   form of the "iff" (only its two directions).
   *Credit:* not found (register N25); closest work logged: Efron & Morris (1973), Theorem 5: with a known mean and exact credibility the cross term is zero for any fit, also for skewed claims.

111. **Which fit minimizes the plug-in's first-order excess `g₃ + 2E[AB]`: MINQUE at the true `K` when
   the fourth cumulants vanish (for every target); with heavy tails no fit ranks first everywhere**
   (Lean `Core.minque_hendersonEst_g3_min`, `minque_loewner_min`, `invQuadCov_pythagoras`, in
   `Fitting/MinqueOptimal.lean`; counterexample S166) (2026-12-13; part E with D; exploration; → 108, 109, 110).
   *Setting.* Finding 110's: any symmetric invariant estimator matrices `𝒬` with `⟨𝒬ₗ, Vₘ⟩ = [l = m]`
   (unbiased Henderson III / MINQUE fits, `θ̂ₗ = yᵀ𝒬ₗy`), `K` positive definite. First-order excess of the
   plug-in BLUP over the BLUP: `g₃ + 2E[AB]` with `g₃ = Σₗₘ Gₗₘ Cov(θ̂ₗ, θ̂ₘ)`, `Gₗₘ = gₗᵀKgₘ` (the
   Kackar–Harville form of `E[B²]`), `Cov(θ̂)` from Finding 108, `2E[AB] = 2Σₗ⟨𝒬ₗ, Fₗ⟩` from Finding 110.
   *(a) Zero fourth cumulants (proved).* `2E[AB] = 0` (Finding 109) and `Cov(θ̂) = Γ(𝒬) = [2 tr(𝒬ₗK𝒬ₘK)]`.
   For MINQUE at the true `K` (`𝓜 = hendersonEst(RVₖR)`, `R = K⁻¹ − K⁻¹X(XᵀK⁻¹X)⁻¹XᵀK⁻¹`) and any such
   `𝒬`: `Γ(𝒬) = Γ(𝓜) + Γ(𝒬 − 𝓜)` (`invQuadCov_pythagoras`: the model-blind difference `Δ` is
   `K`-orthogonal to every `RVR`, since `tr(ΔK(RVR)K) = ⟨Δ, V⟩ = 0`, `trace_mul_residK_eq`), and
   `Γ(Δ)` is positive semidefinite (`posSemidef_invQuadCov_gaussian`). So `Cov(θ̂) − Cov(θ̂_MINQUE) ⪰ 0`
   (`minque_loewner_min`) and `g₃` is smallest for MINQUE for every positive semidefinite `G`
   (`minque_g3_min`, `minque_hendersonEst_g3_min`): **one fit is best for every target and design.**
   *(b) Nonzero fourth cumulants (counterexample, S166, exact).* Year shocks, J = 6, T = 4,
   `(c, τ², s²) = (0.5, 1, 2)`, volumes `bⱼ^¼·exp(z/8)` (mild spread), noise excess kurtosis 6, levels and
   shocks normal: excess as % of the BLUP's MSE, smallest cohort ANOVA (`PVₖP`) **7.0** against MINQUE
   **15.6**; largest cohort **18.2** against **10.2**. In one portfolio each fit wins for one target, so no
   ranking of the two holds for all targets (same flip in the second parameter set and at volume spread α = ½).
   *(c) The optimum (derived, checked numerically, not in Lean).* With independent sources (loadings `bₛ`,
   fourth cumulants `c₄ₛ`) the excess depends on `𝒬` only through `tr(𝒬ₗK𝒬ₘK)` and `uₗₛ = bₛᵀ𝒬ₗbₛ`; the
   part of `𝒬ₗ` `K`-orthogonal to `span{R bₛbₛᵀ R}` only adds `Σ Gₗₘ tr(ΔₗKΔₘK) ≥ 0`, so the optimum lies
   in that span (each `Vₘ` and each `Fₗ` is a combination of the `bₛbₛᵀ`). There, with `Mₛₛ' = (bₛᵀRbₛ')²`,
   `N = 2M⁻¹ + diag c₄`, `V` the sources' weights in the `Vₘ`, `hₗₛ = (bₛᵀa)(bₛᵀgₗ)`:
   `U = N⁻¹V(VᵀN⁻¹V)⁻¹ − (I − N⁻¹V(VᵀN⁻¹V)⁻¹Vᵀ)N⁻¹(c₄ₛhₗₛ)G⁺`. The first part minimizes `Cov(θ̂)` alone
   (a BIQUE under kurtosis, target-free; MINQUE when `c₄ = 0`); the second depends on the target through `G`
   and `h`. So with heavy tails the best fit is target-specific, and the variance-best fit is not it
   (S166: it is sometimes worse than MINQUE). The oracle's excess (S166) reaches −39% to −74% of the BLUP's
   MSE at kurtosis 6 by trading a large `g₃` against a larger negative cross term, where first-order terms
   are no longer small.
   **Practice:** for roughly normal claims use REML / MINQUE (its first step at the truth); the ANOVA fit costs
   up to 5× in the variance term with unequal volumes (S166, `κ = 0`). *Limit added 2026-12-27 (Finding 202):* the noise table is known here. When each cohort's variance is estimated
   from the same skewed claims, the MINQUE step's weights move with the means, and its `τ̂²` can be far too low, even zero, where eq. (39)'s is right. With heavy-tailed claims no fit is
   uniformly better: report the second-order MSE for the fit actually used (Finding 110) and do not pick
   the fit from a single cohort's number. **Known vs new:** (a) is classical (Rao 1971, LaMotte 1973:
   MINQUE at the true values is BIQUE under normality; `studies/literature.md`); new are the Lean proof
   and its reading as the plug-in's `g₃`. BIQUE under kurtosis is presumably in Rao & Kleffe (1988, not
   read); the target-dependent optimum with the cross term was not found in `studies/literature.md`.
   <!-- novelty: N25 2026-12-23 -->
   **Not claimed:** the exact `E[B²]` (cumulants beyond the Kackar–Harville form), the remainder, a fit with
   estimated kurtosis, a Lean form of (b) or (c).

112. **Statement review of the journal article: where its wording goes beyond the Lean statements named in
   its Appendix A.** An AI review (Opus, 2026-12-13; the owner chose not to check by hand, see
   `paper/journal/statement-check.md`) compared each result of `paper/journal/article.tex` with its Lean
   declarations. No contradiction was found; every difference is a part of the article's statement that no
   listed declaration covers, or a hypothesis that differs in form. Theorem statements are unchanged.
   (a) *Extra or different hypotheses in Lean:* ~~`Core.bestZ_of_equalCov` assumes `bⱼ ≠ 1` (the article derives it
   from `J ≥ 2`)~~ (now `[Nontrivial J]`, via `Core.glsWeight_ne_single_of_equalCov`; 2026-12-13); ~~`TwoCohorts` assumes `|ρ| < 1` where the article says `ρ ∈ [−1, 1]`~~ (now `|ρ| ≤ 1` in `gls_two`, `K_posDef`, `bestZ_eq`, `bestZ_mul_one_sub_b1`, `blendWeight_eq`, `one_lt_blendWeight_iff`; 2026-12-14); ~~Thm 8.1 assumes a
   nonvanishing denominator instead of `J ≥ 2`~~ (now `Unequal.tauHat_unbiasedMean`, `KHat_unbiasedMean`,
   `tauHatCommon_unbiasedMean` take `J ≥ 2` and derive the denominator by `wall_sub_ne_zero`; the two
   hypotheses are equivalent for positive volumes, so no counterexample and the claim is unchanged; the
   per-pair `Dᵢⱼ ≠ 0` stays a hypothesis, as in the article; 2026-12-14); ~~`Model.K_apply`/`K_posDef` fix the weights to the inverse-variance
   weights while Prop 2.1 allows any `aⱼₜ` summing to 1~~ (now `Model.Kw`, `Kw_eq_errCovW`, `Kw_apply`, `Kw_posDef`; 2026-12-14); ~~`BlendMoments.errVar_eq` is about six given numbers~~ (the random-variable form is now `BlendMoments.variance_blend_sub`, `Var(zA + (1−z)B − Y) = errVar z` with no common mean, in `CoreMoments.lean`; with `errVar_eq` it is Lemma 4.1 for `g ≠ 0`, and the `g = 0` case was already `variance_blend_sub_of_variance_sub_eq_zero`; `Core.errVar_bestZ_eq` covers the error value of Thm 4.2 through `BlendMoments.errVar_bestZ`; 2026-12-14).
   (b) *Parts of an article statement not in Lean:* ~~the equality cases of Lemma 3.1 and Thm 3.2 and the
   identity `cᵀKc = s² + (c−b)ᵀK(c−b)`~~ (now `invVarWeight_unique`, `glsWeight_unique`, `glsWeight_excess`,
   with `invVarWeight_excess` for the identity in Lemma 3.1's proof; 2026-12-13); ~~`g = 0 ⇔ b = eⱼ` and the error value in Thm 4.2; the `s²` formula of
   Cor 4.3~~ (now `Core.gap_nonneg`, `Core.gap_eq_zero_iff`, `Core.errVar_bestZ_eq` with `BlendMoments.errVar_bestZ`,
   `Core.invTotal_inv_of_equalCov`; 2026-12-13); ~~Thm 4.2(iii), "`J ≥ 2 ⇒ b ≠ eⱼ`" of Cor 4.3 and the `g = 0` case
   of Lemma 4.1~~ (now `Core.portEst_of_glsWeight_eq_single`, `Core.blend_of_glsWeight_eq_single`,
   `Core.glsWeight_ne_single_of_equalCov`, `variance_blend_sub_of_variance_sub_eq_zero` with
   `BlendMoments.errVar_eq_of_gap_eq_zero`; the last two for random
   variables, since for six given numbers it is false; 2026-12-13); ~~the `b = e₁ ⇔ ρ = ρ*`, `s²` form, `z₁ ∈ (0,1]`, `c₁` formulas and `c₁ > 1` of Thm 5.1/Prop 5.2~~ (now `TwoCohorts.b1_eq_one_iff`, `s2_eq`, `s2_le`, `s2_eq_iff`, `z1_mem_Ioc_iff`, `blendWeight_eq`, `one_lt_blendWeight_iff`; 2026-12-13; on `|ρ| ≤ 1` since 2026-12-14); ~~the limit of Prop 5.2 at `ρ*`~~ (now `TwoCohorts.blupWeight_eq`, the BLUP weights `(c₁, 1 − c₁)` on all of `|ρ| ≤ 1`, `ρ*` included; `blendWeight_bestZ_eq_blupWeight`, the best blend is the BLUP off `ρ*`; `not_exists_blendWeight_eq_blupWeight`, no blend is at `ρ*`; `tendsto_blendWeight_bestZ`, the limit at every `ρ₀ ∈ [−1, 1]`; 2026-12-14); ~~the identity
   and uniqueness of Thm 7.3; the "only if" half of Cor 7.4 (it needs the exact excess); the
   "iff `J ≥ 2`" and `T = 1 ⇒ D = 0` claims of Thm 8.1; `V_BF` of Prop 9.2~~ (now
   `Core.correctionLoss_eq_bestCorrection_add`, `Core.bestCorrection_unique`, `Core.commonShift_excess`,
   `Core.commonShift_optimal_iff`, `Unequal.wall_sub_pos_iff`, `Model.toUnequal_den_pos_iff`,
   `Model.toUnequal_den_eq_zero`, `Benktander.var_bf_sub_level`; 2026-12-14). Nothing of (b) is open.
   (c) *Different quantity, same value:* ~~Prop 9.2(i) is the covariance of the BF error with the ultimate in Lean,
   with the level in the article~~ (now also with the level, `Benktander.cov_bf_sub_level`; 2026-12-14); ~~Prop 4.6 is the unlisted `Core.linMse_ignoreCorr_le_two_sided`~~ (now listed in Appendix A; it is in quadratic-form
   bounds rather than eigenvalues, equivalent by Rayleigh; 2026-12-14).
   (d) Prop 2.1: ~~`K ⪰ τ²I` is not stated~~ (now `Model.Kw_sub_posSemidef`, any weights summing to 1; 2026-12-14); ~~the pointer for `cov(μ̂ᵢ, μⱼ) = τ²δᵢⱼ`~~ (Appendix A now names `Unequal.Noise.cov_cohortLin_trueMean`, any weights, not `Model.moments`; 2026-12-14).
   **Practice:** none; this concerns what the article may call machine-checked. **Known vs new:** n/a.
   **Not claimed:** that any of these statements is false; each is argued in the text and is a two-line
   consequence of listed declarations or has a Lean form since. Follow-up: (a), (b), (c) and (d) are done (2026-12-14), the limit of Prop 5.2 included; nothing is open.

113. **A year's ultimate loss ratio: its best predictor is Bornhuetter–Ferguson with the credibility estimate of
   the year's level as prior, which is Mack's (2000) credible reserve exactly, for any covariance of the years'
   levels** (Lean `Core.blup_known_add`, `Core.predMse_known_add`, `Core.blup_eq_update`,
   `Core.predMse_sub_blup_update` in `Core/BlupUpdate.lean`; `UltimatesPricing.blup_trueRatio_eq_bf`,
   `predMse_trueRatio_bf`, `blup_level_eq_update`, `blup_trueRatio_eq_mack`, `predMse_bf_sub_blup` in
   `Reserving/UltimateBF.lean`) (2026-12-14; part B; from the article review `paper/reviews/2026-12-14-article-review.md` §6; → 76, 89).
   *Setting.* Finding 89's cell model (article §9, Prop 9.1): cells of accident years, variance proportional to
   the pattern, any level covariance `G ⪰ 0` (`R` in the article), design `N`, the pattern known. Target: year
   `s`'s true loss ratio `Y_s` (ultimate claims over `w_s`), past or running; `p_s` its developed share.
   *(i) BF form (proved).* `Y_s = (claims so far)/w_s + (1 − p_s)·level_s + F`, `F` the unseen cells' noise,
   uncorrelated with all data. A known part of the target passes through the BLUP (`Core.blup_known_add`), so
   `Ŷ_s = p_s L̂_s + (1 − p_s)·L̃_s`, `L̃_s` the BLUP of the year's level from all cells (the year's own chain-ladder
   ratio included, at volume `w p`). Unbiasedness holds: `p_s L̂_s` has mean `p_s μ_s`, the rest `(1 − p_s)μ_s`.
   Every predictor `p_s L̂_s + (1 − p_s)d` errs by `(1 − p_s)² MSE_level(d) + (1 − p_s)s²/w_s` (`predMse_trueRatio_bf`).
   *(ii) The level as an update (proved, any `K ≻ 0`).* If `a` is the BLUP of datum `u`'s signal from the other
   data (error `V`) and the datum is that signal plus own noise `δ`, the BLUP from all data is `a + Z(e_u − a)`,
   `Z = V/(V + δ)`, error `Vδ/(V + δ)`; `a` loses `V²/(V + δ)` (`Core.blup_eq_update`). Here `δ = s²_s/(w_s p_s)`.
   *(iii) Mack exactly.* So `Ŷ_s = Z·CL + (1 − Z)·BF_m`, `m` the leave-this-year-out BLUP of the level, `Z = V/(V + s²/(wp))`:
   Mack's Thm 2–3 `c* = p/(p + t)` with `t = (s²/w)/V`. Mack needs a prior independent of the year; here `m` may
   correlate with the year's level through `G` (shared cohort level, AR(1), market), and `V = Var(level_s − m)`.
   *(iv) Plain BF* with prior `m` (`Z = 0`; the owner's "rate from developed data, then BF") loses exactly
   `(1 − p)² V²/(V + s²/(wp))` (`predMse_bf_sub_blup`), the review's formula with `V_m = V`, `ν = s²`: small near
   `p = 0` and `p = 1`, largest in between. A prior from only some of the other years (developed years only)
   loses in addition `(1 − p)²(a' − a)ᵀK(a' − a)` (`Core.predMse_eq_blup_add`): with a year effect shared across
   cohorts, the same year's other immature cohorts inform the level and only the full BLUP uses them; then the
   review's closed form holds with `V` of the full leave-one-out prior, not of the developed-years prior.
   **Practice:** for the running year's loss ratio (monitoring, display, a year's own experience rating) compute
   BF with the credibility rate as prior, entering the running year itself at volume `w p`; equivalently weight
   CL by `Z = V/(V + s²/(wp))`. Plain BF from developed years is close only for very young or almost mature years.
   **Known vs new:** the one-year, independent-prior case is Mack (2000) Thm 2–3 and 5 (`studies/literature.md` §10bk;
   `Benktander.bestZ_mack`, `bestZ_randomPrior`); the update form (ii) is the standard sequential BLUP / kriging
   update. New here: the exact identity in the cell model for any `G` with the prior a correlated BLUP, and the
   loss of plain BF. **Not claimed:** anything about reserves' standard errors (article §9 keeps reserving out),
   an estimated pattern (Prop 9.3), a calendar effect in the cells (it leaves Prop 9.1's setting).
   *Credit:* short step (Mack (2000), Thms 2–3, for one year with an independent prior; then the usual sequential BLUP update).

114. **Two cohorts under a shock with loadings: the factor exceeds one exactly when the shared noise is above the
   cohort's own noise, which needs the cohort hit less by the shock than the other; equal loadings keep every
   factor in `(0, 1)` (article Remark 2.4; sharpens Finding 23).** Lean: `TwoCohorts.one_lt_bestZ_iff`
   (any positive definite `2 × 2` `K`), `Shock.one_lt_bestZ_iff`, `Shock.errCov_lt_K_iff_loadings`,
   `Shock.bestZ_mem_Ioo_of_equal_loadings`, `Shock.errCov_unif`; and `Core.blend_eq_ownWeight` (the article's §5.2 rate as
   `cⱼ` against the rest of the portfolio) (2026-12-16; part A; from the owner's read of the article,
   `paper/reviews/2026-12-16-owner-article-review.md` item 1; → 23, 3).
   *Setting.* Finding 23's model: shock `C = λλᵀc`, process noise `sⱼ²/Wⱼ` with constant volumes `Wⱼ`, period weights
   `1/n`. Then `Kᵢⱼ = λᵢλⱼc/n` for `i ≠ j` and `vⱼ = Σⱼⱼ = (λⱼ²c + sⱼ²/Wⱼ)/n` (`Shock.errCov_unif`).
   *(i) Any `K ≻ 0`, two cohorts (proved).* `z₁ > 1` iff `v₁ < K₁₂ < τ² + v₁`: the covariance of the two estimates
   exceeds the cohort's own noise, below the singularity `K₁₂ = τ² + v₁`. Proof: `b₁ = (K₂₂ − K₁₂)/D`,
   `s² = det K/D`, so `z₁ = τ²/(K₁₁ − K₁₂)` away from the singularity. It is Thm 5.1 / `z1_gt_one_iff` without square
   roots or a correlation, so it applies to the shock `K` as it stands.
   *(ii) Loadings (proved).* The lower condition `v₁ < K₁₂` reads `λ₁(λ₂ − λ₁)c > s₁²/W₁`, free of `n`: the cohort must be
   hit *less* by the shock than the other (`λ₂ > λ₁`), by enough to beat its own process noise. A large cohort
   (`W₁` big) meets it more easily, a noisy small one does not. The upper condition is the singularity.
   *(iii) Equal loadings (proved).* `Cᵢⱼ = λ²c` gives equal covariances `K_{ij} = λ²c/n` (`i ≠ j`), and
   `zⱼ = τ²/(τ² + sⱼ²/(nWⱼ)) ∈ (0, 1)` for every cohort, any number of cohorts (`Core.bestZ_of_equalCov`): a shock that hits
   all cohorts alike never lifts a factor above one when volumes are constant.
   *(iv) The rate against the rest (proved, any `z`).* With `cⱼ = bⱼ + z(1 − bⱼ)` and `bⱼ ≠ 1`,
   `Σᵢ dᵢμ̂ᵢ = cⱼμ̂ⱼ + (1 − cⱼ)Σ_{i≠j} bᵢμ̂ᵢ/(1 − bⱼ)` for the blend weights `d`.
   **Known vs new:** (i) is Finding 3 in a form that needs no `ρ`; (ii)–(iii) are new and only restate Finding 23's
   model for two cohorts. **Not claimed:** anything for three or more cohorts with loadings, or for varying volumes.

115. **"Normal noise" is more than zero third and fourth cumulants: of the distribution layer's main results only
   the crossed pool's `Var(D²) = 2(ED²)²` follows from moments up to order four; the other six need the law
   (2026-12-19; part G; audit of `Credibility/Distribution/*Normal.lean` against the paper's "What normal means
   here"; → 43, 105, 106, 101).** Lean: `Cumulants.variance_sq_lin_of_cumulants`, `Model.variance_sq_muHat_sub`
   (`CrossedPoolWeights.lean`); the Gaussian twins in `CrossedPoolNormal.lean` were deleted.
   *Counterexample generator.* The three-point law `U ∈ {0, ±√3}` with weights `2/3, 1/6, 1/6` has the moments of
   `N(0, 1)` up to order five; the four-point law `±1/2` (prob. `16/41` each), `±√(11/3)` (`9/82` each) has them up
   to order four and no mass near `0`. Cumulants of independent sums add, so linear maps of independent components
   with these laws (or normal ones) have the means, covariances and zero joint third and fourth cumulants of a
   Gaussian vector.
   *(a) Holds with zero fourth cumulants (proved).* For `D = aᵀZ` with `aᵀm = 0`,
   `Var(D²) = 2(ED²)² + Σ aᵢaⱼaₖaₗκ₄ᵢⱼₖₗ`, so `κ₄ = 0` gives the crossed pool's diagonal `2(θ + nₚ)²` and
   `sqIVWeight` for any such cells. `PreTestNormal.gapRisk_merge` and `gapRisk_never` are second-moment facts too.
   *(b) Needs the law (counterexamples, exact or numerical, not in Lean).*
   - `BlupNormal` (`E[Y | x]` = known-mean BLUP; BLUP best among all measurable predictors): `Y = U`,
     `x = U + V`, `V ~ N(0, 1)` independent. The BLUP is `x/2`, unbounded; `E[Y | x]` is bounded by `√3`
     (`1.70` at `x = 4`), so the BLUP is not `E[Y | x]` and has strictly larger MSE.
   - `PlugInNormal` (the cross term vanishes; plug-in never beats the best predictor): two cells `xᵢ = β + Uᵢ`,
     `U₁` three-point, `U₂ ~ N(0, 1)`, `K = I`, target `Y = β`, `d* = (½, ½)`, mse `½`. The weights
     `d̂ = (½ + cg, ½ − cg)`, `g = 1{|x₁ − x₂| > 1}`, are translation invariant and unbiased;
     `mse(d̂) − mse(d*) = c²E[g r²] + c·E[(U₁² − U₂²)g]` with `r = x₁ − x₂`, `E[(U₁² − U₂²)g] ≈ 0.0458`,
     `E[g r²] ≈ 1.838`; at `c = −0.0125` the plug-in is better by `2.8·10⁻⁴`: estimating the weights can help.
   - `PreTestNormal`, Finding 43 (at the tie the pre-test rule loses to both fixed rules for every threshold):
     own estimates (`m = 1`), `δ = V = 1` (the tie `δ²(2 − m) = mV`), `D = δ + U`, `u` independent of `D`. With
     `c = 3/4` the rule merges only at `D = 1 − √3`: `R = (1/6)·1 + (2/3)·0 + (1/6)·3 = 2/3 < 1 = δ²`, so it beats
     both. Any `m ∈ (6/7, 3/2)` works the same way.
   - `LinexNormal`, Finding 106 (closed forms via `E e^{sX} = e^{s²D/2}`): with `x̄ = θ + √D·U`,
     `E e^{s(x̄ − θ)} = 2/3 + (1/3)cosh(s√(3D))`, `1.638` against `e^{1/2} = 1.649` at `s²D = 1` (its `s⁶` term is
     `s⁶D³/80`, not `/48`); a symmetric law with Gaussian moments to order four and a Student-`t₅` part has no
     exponential moment, so every LINEX loss is infinite (as Finding 107 for the levels).
   - `ObservedBestNormal`, Finding 105's coverage formula: at `ξ = 0`, `x̄ = θ + √D·U`, the interval
     `blend ± 1.96√(zD)` covers with probability `P(|U| ≤ 1.96/√z) = 1`, not `2Φ(1.96/√z) − 1`.
   - `CutCurseNormal` (`1/B*` not integrable, `Ẑ_G` has no mean): two cells, cut `{1} | {2}`, equal means,
     noises `(E ± D)/√2` with `E ~ N(0, σ²)` and `D` `σ` times the four-point law: uncorrelated, variance `σ²`,
     zero joint third and fourth cumulants, but `x₁ − x₂ = √2 D` has `|x₁ − x₂| ≥ σ/√2`, so `1/B*` is bounded and
     `Ẑ_G` has a mean. (The three-point law goes the other way: an atom at `0` makes `E[1/B*] = ∞` outright.)
   **Practice:** the second-moment core and the cumulant layer (variances of fitted moments) need no normality;
   statements about conditional means, tails, coverage and nonlinear rules do. The paper's "What normal means here"
   should say which normal-noise results are cumulant results (only the crossed pool) and which use the law.
   **Not claimed:** that the (b) results fail for every non-Gaussian law; a Lean bridge "jointly Gaussian ⇒
   `HasFourthCumulant` with `κ₄ = 0`" (Isserlis) is not proved.
116. **A zero-heavy cohort judged by its own variance is never far above the portfolio, so per-cohort variances read
   level differences as noise (the inequality in Lean, `Fin.sq_mean_div_sampleVar_le` and `…_eq_iff`; the consequence for `τ̂²` and the remedy numerical; S173, S174; → 69, 35).**
   Exploration, 2026-12-19 (Uzbek crop loss costs, `L = max(0, θ − y/ŷ)/θ`). **Statement (every world, no law):** for
   `x₁, …, xₙ ≥ 0` with exactly `k` nonzero values, `1 ≤ k < n`, mean `x̄` and sample variance `s²` (divisor `n − 1`),
   `n x̄²/s² ≤ k(n − 1)/(n − k)`, with equality iff the nonzero values are equal. *Proof:* with `A = Σxᵢ`, `B = Σxᵢ²`,
   Cauchy–Schwarz over the `k` nonzero values gives `u = A²/(nB) ≤ k/n`; `n x̄²/s² = (n − 1)u/(1 − u)` is increasing in
   `u`. *Consequence:* for every collective mean `m ∈ [0, x̄]`, `(x̄ − m)²/(s²/n) ≤ k(n − 1)/(n − k)`: a cohort above
   the portfolio sits at most `√(k(n − 1)/(n − k))` of its own standard errors above it (1.0 for one loss year of 15,
   1.47 for two), whatever the loss sizes. With per-cohort variances in `K = diag(σ̂ⱼ²/n) + …`, the high cohorts carry
   almost no evidence of a level difference and the low, near-zero-variance cohorts dominate the GLS mean, so the moment
   (MINQUE) `τ̂²` falls to 0 (S173: cotton and grain, `t²` 1.0–4.3 against bounds 1.0–7.0, Z = 0 in all 13 regions).
   **Remedy (S174):** Finding 69 needs only the pooled `E σⱼ²` for the best linear weights; a per-cohort variance is a
   signal for the level and must enter as one, through an a priori level `mⱼ` (Ohlsson–Johansson ratio units with
   volumes `mⱼ^(2−p)`, the variance function evaluated at `mⱼ`). With `mⱼ` from the uncensored yield-ratio sd the
   Uzbek rates spread with risk (cotton 0.6–8.3 %) and the leftover relative spread is 0 (Z = 0 on the loss cost).
   **In Lean** (`ForMathlib/BigOperators/SampleVariance`): the inequality and its equality case, via Lagrange's identity over the support; nonnegativity of the `xᵢ` is not needed. The numerical parts (S173, S174) stay as studies.
   **Not claimed:** that `τ̂² = 0` follows for every portfolio (it depends on how many cohorts lie below the mean and on
   their variances); that the level-index estimator beats one pooled Z in general (S174 is one data pair; held-out years
   do not separate them).
   *Credit:* not assessed. Closest work logged: You & Chapman (2006), Gao & Wakefield (2023).
117. **With a noise variance that grows with the level, weights built from per-cohort variances put the portfolio level below `E μ`; pooled variance does not (general statement proved: Lean `Core.Estimates.integral_randomLin_sub_of_condExp`, `integral_randomLin_tilt_sub_nonpos`, `integral_randomLin_tilt_sub_eq_zero_iff`; sizes numerical, S175, S176; review B2; → 69, 116).**
   Numerical, 2026-12-19. **Counterexample world:** `μⱼ` lognormal (CV 0.8, mean 1), `σⱼ² = φ μⱼ^p`, `p ∈ {1, 1.5, 2}`, volumes lognormal CV 1,
   `T = 6`, `J = 10` or `30`, noise independent across cohorts, gamma(4) shape. The app's corrBS (`E.fitVC` default, credibility-weighted
   per-cohort variances) gives a level `μ̂` that is 8–11 % (p = 1), 12–16 % (p = 1.5), 12–18 % (p = 2) below `E μ = 1` (s.e. 0.4–0.8; gamma levels
   the same; not shrinking with `J`, larger at `T = 12`), an aggregate premium 5–15 % low, and the top third of cohorts under-priced by 50–75 % of
   the level. `Core.Estimates.integral_crossFit_sub_eq_zero`'s hypothesis `cov(d̂, level) = 0` is what fails: a high-level cohort has a high `σ̂ⱼ²`, so a small weight.
   **Which channel:** (1) level-dependent variance, yes. (2) `τ̂²` in the weights, only a little: the true `τ²` removes 1.5–4 points of the 8–18 (nothing with pooled variance, ≤ 1 point). The oracle
   GLS with the *true* per-cohort `σⱼ²` has the same bias (−15 to −24 %); the oracle with the true pooled `E σⱼ²/wⱼ*` and the app's `{pooled: true}`
   fit and plain BS are within ±2 % in every cell. Two-fold cross-fitting over years halves the bias of the per-cohort fit (−4 to −11 %) but does not remove it:
   `b̂` from other years still tracks the level through `σ̂ⱼ²`, so the hypothesis is about `b̂` against `μⱼ`, not about data reuse.
   **Cost in MSE (per cohort, units of `τ²`, J = 30 lognormal, p = 1 / 1.5 / 2):** per-cohort variances 0.54 / 0.65 / 0.74, pooled 0.46 / 0.49 / 0.51,
   pooled variance plus a prior level `mⱼ` (S174's ratio units, noisy index) 0.22 / 0.26 / 0.30: the fit that wins is the pooled one with a level covariate.
   **At p = 0** (variance unrelated to the level) all fits are within ±3 % (except the ratio-unit fit at J = 10 with gamma levels, unstable).
   **General statement (proved 2026-12-19, every world, no law; `Credibility/Moments/RandomWeights.lean`).**
   (i) *Bias.* Weights `bⱼ` summing to one, each known to a σ-algebra `𝒢ⱼ` given which cohort `j`'s noise is centred,
   `E[μ̂ⱼ − μⱼ | 𝒢ⱼ] = 0` (`𝒢ⱼ` = the levels plus data other than `μ̂ⱼ`'s). Then `E μ̂ − μ = Σⱼ Cov(bⱼ, μⱼ)`
   = `E(Σⱼ bⱼμⱼ − Σⱼ aⱼμⱼ)` for any fixed `a` summing to one (`integral_randomLin_sub_of_condExp(_eq)`). *Independence of
   the noise from `(bⱼ, μⱼ)` is the wrong hypothesis:* with `σⱼ² = φμⱼ^p` the noise's scale depends on `μⱼ`, so it is never
   independent of weights that see the level; conditional centring holds and is all that is used. The cross-fit theorem
   `integral_crossFit_sub(_eq_zero)` now assumes this instead of `IndepFun`, which S175's worlds violate.
   (ii) *Size and sign.* Write the weights as a tilt of fixed weights `a ≥ 0` (volumes, or Finding 69's pooled-variance
   weights): `bⱼ = aⱼgⱼ/Σₗ aₗgₗ`, `gⱼ > 0`. Then `E μ̂ − μ = E[Σᵢ Σₗ aᵢaₗ(gᵢ − gₗ)(μᵢ − μₗ) / (2Σₗ aₗgₗ)]` (a weighted
   Chebyshev pair identity, `Finset.sum_sum_mul_mul_sub_mul_sub`). If the tilt is oppositely ordered to the levels in
   every draw (`gⱼ` decreasing in `σⱼ²`, `σⱼ²` increasing in `μⱼ`) the bias is `≤ 0` (`integral_randomLin_tilt_sub_nonpos`).
   (iii) *When it vanishes.* With all `aⱼ > 0`: bias `= 0` iff almost surely `(gᵢ − gₗ)(μᵢ − μₗ) = 0` for all pairs
   (`integral_randomLin_tilt_sub_eq_zero_iff`): the tilt must be flat across cohorts of different level. Finding 69
   (one pooled `E σⱼ²`, `g` constant) is that case; per-cohort `σⱼ² = φμⱼ^p`, `p > 0`, levels not all equal, is
   strictly biased low, oracle or estimated.
   **What the cross-fit corollary needs, checkable for a weight rule:** (1) `Σ bⱼ = 1` in every draw; (2) year `s`'s noise
   centred given the levels and the data `b⁽ˢ⁾` is built from (holds when years are conditionally independent given the
   levels); (3) for zero bias, `Cov(bⱼ⁽ˢ⁾, μⱼ) = 0`; for a tilt rule, (iii) says this fails exactly when the tilt
   separates cohorts of different level.
   **Sizes (numerical, S176):** the formula in (ii) evaluated with *no noise* (true `σⱼ²`, S175's lognormal world) gives
   −14.7 / −18.8 / −20.5 % (J = 10) and −15.4 / −19.5 / −21.2 % (J = 30) at p = 1 / 1.5 / 2, against S175's simulated
   oracle −15.3 / −19.6 / −20.3 %: the oracle bias is the theorem, exactly. **First order (argued, not proved):** with
   GLS weights `gⱼ ∝ (τ² + σ̄²/wⱼ)/(τ² + σⱼ²/wⱼ)`, `d ln gⱼ / d ln σⱼ² = −(1 − zⱼ)`, so with `ln σⱼ² = p ln μⱼ`
   and variances estimated with credibility `ζ` (the weight of a cohort's own `s²ⱼ` in `σ̂ⱼ²`),
   `E μ̂ − μ ≈ −p ζ E[Σⱼ aⱼ(1 − zⱼ)] Cov(ln μ, μ)`: linear in `p` and in the credibility of the variances, not
   shrinking with `J`. S176: right at p = 0.5 (−9.3 against −8.2 %), overshooting at p ≥ 1.5 (−28 / −37 against
   −19 / −21 %; the weights saturate). It explains S175's pattern: corrBS (`ζ < 1`) sits between pooled (0) and oracle
   (`ζ = 1`), is larger at T = 12 (larger `ζ`), and two-fold cross-fitting (half the years per variance, smaller `ζ`)
   shrinks but cannot remove it. A proof of the first-order term with a remainder bound is parked (`studies/PLAN.md`).
   **Not claimed:** the sizes outside this family of worlds (`ρ = 0`, volumes independent of the level, `T ∈ {6, 12}`); that the app's default is wrong for data
   with no variance–level link (p = 0: −1.4 to −2.6 %).
   *Credit:* not assessed. Closest read: Hamman et al. (2018), inverse-variance weights are biased when the estimated effect and its weight are correlated (normal data, meta-analysis).

118. **A client blended with a market that contains it can get negative credibility with true moments; the
   leave-one-out market gives the same premium with a factor in `[0, 1)` (short step, see *Credit*; Lean `Core/ClientMarket.lean`:
   `BlendMoments.bestZ_clientMarket_lt_one`, `neg_div_le_bestZ_clientMarket`, `bestZ_clientMarket_neg_iff`,
   `bestZ_clientMarket_ex`, `bestZ_reanchor_clientMarket_mem`, `bestZ_clientMarket_neg_iff_reanchor`; general step
   `BlendMoments.bestZ_reanchor` in `Core/Blend.lean`; source `studies/literature.md` §10cb; → 36, 3).**
   Parodi & Bonche (*Variance* 4(1), 2010) blend a client estimate `φ̂_c` with a market estimate `φ̂_m` that
   includes the client: Prop. 1, `Z = (σ_h² + σ_m² − ρσ_mσ_c)/(σ_h² + σ_m² + σ_c² − 2ρσ_mσ_c)`, with the market the
   exposure-weighted average of independent client estimates, `ρσ_mσ_c = sσ_c²` (`s = w_c/w_m`) and
   `σ_m² = s²σ_c² + (1 − s)²σ₋²` (`σ₋²` the error variance of the market without the client; any number of
   clients, any shares). They state `Z ∈ [0, 1]` and set `Z = 0` only when the bias-corrected `σ̂_h²` is negative.
   **Claim** (`σ_h², σ₋² ≥ 0`, `σ_c² > 0`, `s < 1`): `Z = 1 − (1 − s)σ_c²/g` with
   `g = Var(φ̂_c − φ̂_m) = (1 − s)²(σ_c² + σ₋²) + σ_h²`, so `−s/(1 − s) ≤ Z < 1`; the lower end is reached when
   `σ_h² = σ₋² = 0`; and `Z < 0` iff `σ_h² + (1 − s)²σ₋² < s(1 − s)σ_c²` (a client with a large share whose own
   error exceeds heterogeneity plus the rest of the market's error). This is a property of the optimum, not of
   estimation error. **Counterexample to `Z ≥ 0`:** `σ_h² = 0`, two clients with `σ_c² = 1`, shares 0.9/0.1:
   `σ_m² = 0.82`, numerator −0.08, denominator 0.02, `Z = −4` (lower bound −9).
   **Why, and the leave-one-out market.** `φ̂_m = sφ̂_c + (1 − s)φ̂₋`, so blends of `(φ̂_c, φ̂_m)` and of
   `(φ̂_c, φ̂₋)` are the same family: weight `z` against the market is weight `s + (1 − s)z` against the market
   without the client (`BlendMoments.reanchor`, general for any six moments). The optimum is the same premium,
   and `Z₋ = s + (1 − s)Z`. In this model `φ̂₋`'s error is uncorrelated with the client's (`ρ = 0`), `Z₋ ∈ [0, 1)`,
   and with `σ_h² = 0` it is the inverse-variance rule `σ₋²/(σ_c² + σ₋²)`. So `Z < 0` iff `Z₋ < s`: the client's
   credibility against the rest of the market is below its share of the market. In the example `Z₋ = 1/2 < 0.9`.
   (With `σ_h² > 0` this model's `φ̂₋` carries `−sh/(1 − s)` because `φ_m` is held fixed while `φ_c` varies, so
   `Z₋ = (σ₋² + σ_h²/(1 − s)²)/(σ_c² + σ₋² + σ_h²/(1 − s)²)`; a model with `φ_m` the average of the true premiums
   changes that term, not the identity `Z₋ = s + (1 − s)Z`.)
   **Against earlier Findings.** Not covered before: Finding 3 / 114 (`z > 1`, two cohorts) and 36 (clipping) are
   about the cohort-vs-collective factor of the thesis model; Finding 18's BLUP weights and 25's negative weights
   come from cross-cohort correlation or a shared factor. Here the correlation is the client's own share of the
   market, and it drives `Z` below 0, never above 1. Finding 36 applies: clipping `Z` to 0 costs `g Z²`.
   **Practice:** with a market that contains the client, compute the credibility against the market without the
   client (it is in `[0, 1)` and means what an underwriter expects), or convert by `Z = (Z₋ − s)/(1 − s)`; never
   clip the market-anchored `Z` at 0, which for a dominant client discards the rest of the market's information.
   **Not claimed:** the plug-in behaviour (their Table 4 instability of `σ̂_h²`), or a model in which `φ_m` is the
   exposure-weighted average of the true client premiums.
   *Credit:* short step (Parodi and Bonche (2010), Prop. 1, with the market's covariances put in).

119. **Under a common shock the cohort means are lossless only when each cohort's weighted cell variance is flat in time;
   proportional volumes are not enough** (2026-12-20, article 3 draft, S179; Lean `Models/ShockCells.lean`:
   `Shock.cellCov_mul_cohortAgg_apply`, `cellCov_mul_cohortAgg_const_iff`, `blup_cells_eq_cohortAgg_mulVec_blupWeight`,
   `predMse_blupWeight_eq_cells`; general step `Core.blup_cells_eq_cohortAgg_mulVec`; → 92, 23).
   *Question:* Finding 92 says cohort means lose nothing when `σᵢₜ/σⱼₜ` is constant in `t`, e.g. proportional volumes. Does that
   survive a common shock (Finding 23), whose cell covariance is `K̄_{(i,s),(j,t)} = δₛₜ(Cᵢⱼ + δᵢⱼsⱼ²/wⱼₜ) + τ²δᵢⱼ`?
   **Claim** (distribution-free; cohort weights `aⱼₜ` summing to one in each cohort; `C ⪰ 0`): `(K̄A)_{(i,s),j} = τ²δᵢⱼ + aⱼₛ(Cᵢⱼ + δᵢⱼsⱼ²/wⱼₛ)`.
   This is constant over each cohort's periods, the condition of Finding 92 (and Theorem 3.1(iii) of article 3), iff
   (a) every `aⱼₜ(Cⱼⱼ + sⱼ²/wⱼₜ)` is constant in `t` and (b) `aⱼₜ` is constant in `t` whenever cohort `j` shares a shock with
   another (`Cᵢⱼ ≠ 0`, `i ≠ j`). Then the best predictor of every `μₖ` from the cells is the best one on the cohort means, lifted, with the same error.
   **Volume shares.** With `aⱼₜ = wⱼₜ/wⱼ*`, `aⱼₜ(Cⱼⱼ + sⱼ²/wⱼₜ) = (Cⱼⱼwⱼₜ + sⱼ²)/wⱼ*` is flat only for constant volumes once `Cⱼⱼ > 0`.
   So proportional volumes, lossless under fixed correlation (Finding 92 (ii)), are not under a common shock, and neither are
   uncorrelated cohorts with an own shock. **Numbers (S179):** volumes `(1, 2; 2, 4)` at shock variance 0.3–0.6 cost 2.0–3.9% of the cell-level MSE;
   uncorrelated cohorts with an own shock, 3.99%. **Not claimed:** the cost for other weights (the price itself is Finding 92 (i),
   Theorem 3.1(ii)); a shock with loadings beyond the stated `C`.
   **Practice:** under a shock that does not shrink with volume, keep the cohort means only with constant volumes (or weights that make
   each cohort's cell variance flat); proportional growth is not a license.

120. **Cohort means are free for every target only when `K̄A` is constant over each cohort's periods** (2026-12-20, article 3
   draft, Corollary 3.2's converse; Lean `Core/CohortMeans.lean`: `Core.mul_eq_of_blup_eq_mulVec_blup_aggregate`,
   `Core.blup_cells_eq_cohortAgg_mulVec_forall_iff`, `Model.cellCov_mul_aggMat_const_iff`,
   `Model.blup_cells_eq_aggMat_mulVec_blupWeight_iff`; `Models/ShockCells.lean`: `Shock.blup_cells_eq_cohortAgg_mulVec_blupWeight_iff`; → 92, 119).
   *Question:* Finding 92 (and article 3, Corollary 3.2) give a sufficient condition for lossless cohort means: `K̄A` constant over
   each cohort's periods. Remark 3.3 of the draft left necessity open ("open: the converse" in Finding 92's remark).
   **Claim** (distribution-free; any cell covariance `K̄ ≻ 0`, cohort weights summing to one, one common mean, targets the cohort
   levels with `cov(cell (i,t), μₖ) = τ²δᵢₖ`, `τ² ≠ 0`): the best rule on the cohort means loses nothing for **every** target
   `k = 1..m` iff `K̄A` is constant over each cohort's periods. *Why:* if the price is zero for target `k`, the cells' first-order
   condition gives `K̄Acₖ = B(τ²eₖ + δₖ1)` (`B` the cohort indicator), and applying `Aᵀ` (`AᵀB = I`) shows this is `B(AᵀK̄A)cₖ`.
   So `K̄A - B(AᵀK̄A)` kills every best weight vector `cₖ = M⁻¹(τ²eₖ + δₖ1)`, `M = AᵀK̄A`. These span: summing the unbiasedness
   constraints `1ᵀcₖ = 1` gives `m = (τ² + Σδₖ)·1ᵀM⁻¹1`, so `τ² + Σδₖ ≠ 0`, hence `M⁻¹1` and then every `M⁻¹eₖ` lie in their span.
   So `K̄A = B(AᵀK̄A)`. **In the models:** under fixed correlation with inverse-variance weights (Model (M2) of article 3), lossless for every target iff
   `σᵢₜσⱼₛ = σᵢₛσⱼₜ` whenever `ρᵢⱼ ≠ 0` (Lean now has the "if and only if" of Corollary 3.2(a)); under a common shock,
   iff Finding 119's conditions. Volume-share weights under (M2) are covered by the general statement (no own Lean model).
   **One target is not enough** (numerical, exact rationals): two cohorts × two periods, `aⱼₜ = 1/2`,
   `K̄ = [[2,0,0,0],[0,1,½,½],[0,½,2,0],[0,½,0,2]]` (cells (1,1),(1,2),(2,1),(2,2)), `τ² = 1/8`. Target `μ₂`: `c* = (½, ½)`,
   `K̄Ac* = (½, ½, ⅝, ⅝)` is flat in each cohort, price 0; target `μ₁`: `c* = (0.7, 0.3)`, price 0.0182; `K̄A`'s first column is
   `(1, ½, ¼, ¼)`, not flat in cohort 1. `K̄ − τ²BBᵀ ≻ 0`, so this is a valid noise covariance, but its noise is correlated across periods
   within a cohort, outside (M2) and (S). *Hand argument, (M2) with inverse-variance weights and two cohorts, `ρ₁₂ ≠ 0`:* one target
   already forces the condition: within cohort 1, `K̄Ac` varies only through `c₂ρ₁₂v₂σ₁ₛ/σ₂ₛ`, within cohort 2 only through
   `c₁ρ₁₂v₁σ₂ₛ/σ₁ₛ` (`vⱼ = (Σₜσⱼₜ⁻²)⁻¹`), and `c₁ + c₂ = 1`. **Not claimed / parked:** whether fewer than `m` targets suffice under (M2)
   with three or more cohorts or under (S); several fixed effects (a design `X` with `q > 1` columns), where the spanning step fails (the best weights
   of the `m` targets span at most `m − q + 1` directions), so the proof does not carry over.
   **Practice:** "are cohort means enough to price every cohort?" is one check on `K̄A`, not one per target; if it fails, at least one
   cohort's premium is strictly better from the cells.
   **General form (2026-12-21):** for any compression `Aᵀx` with `AᵀB` invertible and design `X = BN`, lossless for every target
   with `ℓ = Bl` and every target mean iff `KA = BM` (equivalently `K⁻¹B = AC`); Lean `Core.blup_eq_mulVec_blup_aggregate_forall_iff`,
   article 3, Theorem 3.1(iv). The converse above now goes through it (the `m` targets, with `X = 1`, reach every `(Bl, x₀)` by
   linearity); chain-ladder ultimates (Finding 89) are its other instance. With `q > 1` it needs every mean `x₀`, as parked above.
   *Credit:* short step (register N27); Isotalo & Puntanen (2006, Theorem 3.1) have the criterion for any vector of new observations, read in full 2026-12-28; closest work logged: Baksalary & Kala (1981).

121. **Size belongs in `z`, not in the within-company year weights: a wrong noise exponent on the cell's premium fixes the factor and pays in the weights** (2026-12-20; Lean `VarianceBlend.LevelNoisePortfolio.mse_vRule`, `estVar_le_noiseV`, `noiseV_eq_estVar_iff`; evidence S188, S189; note `notes/size-exponent.md` §2, §6; → 69, 66).
   *Question:* with a company noise that depends on size, `σⱼ² = σ²(cⱼ/c*)^{1−κ_B}`, where should size enter: in the year weights or in the credibility factor?
   **Claim** (Finding 69's portfolio model with class noise `σ̄ⱼ²`; known collective mean `μ`; any laws with these moments). For year weights
   `vⱼₜ > 0` (`Σ v ≠ 0`) and a factor `zⱼ`, the rule `μ + zⱼ(x̄ᵛⱼ − μ)`, `x̄ᵛⱼ = Σ vx/Σ v`, has mean squared error
   `τ²N*/(τ² + N*) + (τ² + N*)(z − z*)² + z²(Nᵛ − N*)`, `N* = σ̄ⱼ²/Wⱼ`, `z* = τ²/(τ² + N*)`, `Nᵛ = σ̄ⱼ² Σ v²/w / (Σ v)²`.
   Terms: the BLUP's error, the price of a wrong factor, the price of wrong within weights. `Nᵛ ≥ N*`, with equality iff `v ∝ w`
   (Cauchy–Schwarz as `Σ v²/w − V²/W = Σ (v − (V/W)w)²/w`). *Why:* `MSE = z²Nᵛ + (1 − z)²τ²` (`mse_affine_of_levelNoise`), then complete the square in `z`.
   **Reading:** the wrong-`z` price is about `τ² z*(1−z*)²Δ²` (`Δ` the log error of the noise-to-signal ratio): largest at `z* = 1/3`, gone as `z* → 1`; the
   wrong-weights price is about `z N*(ρ − 1)` relative to the best, so it grows with `z`. A single exponent on the cell's premium (`w^κ p`) fixes the first and pays
   the second: it wins for small companies and loses for large ones (S185, S186); weights `c_j^{κ_B−1} w_jt p_t` remove both (S188, S189). Checked: S189 part 3, a fixed rule against Monte Carlo, worst gap 2.1 % (Monte Carlo noise).
   **Not part of the claim:** the selection rule for when the fitted exponent pays (`notes/size-exponent.md` §3) is second order with an approximate variance: a remark citing S189 only.
   **Open:** the level drift that over-credits large companies (`notes/size-exponent.md` §4, item 2; its exact form is Finding 122); an estimated collective mean adds `O(1/J)` cross terms, not written out.
   **Practice:** keep the year weights `w p` inside each company; let the noise level depend on company size only through `z`.
   *The error formula is contained in Finding 122* (2026-12-22): `Y = μⱼ`, `ρ = 1`.
   *Credit:* not assessed. Closest read: Meyers (1985), where the variance of experience falls slower than one over size and the factor is `E/(EJ + K)`; closest work logged: Gillam (1992).

122. **A drifting level moves the best factor to `ρz*`: the right size factor can lose held-out where the volume rule's factor is already close** (2026-12-20; evidence S190; note `notes/size-exponent.md` §4; → 121).
   *Question:* Proposition 5.5 of article 3 (Finding 121) says the rule with year weights `w p` and the right factor `z*` beats every other rule at known moments. On the CAS triangle it loses +10 % in one size tercile of one split (S188). Can a rule that puts the right size dependence only in the factor lose against the volume rule, and when?
   **Claim** (Finding 121's model: company `j`, `X_jt = μ_j + e_jt`, `Var μ_j = τ²`, noise `σ_j²/w_jt` uncorrelated with the levels and over years; known collective mean `μ`; any laws with these moments). Score the rule `μ + z(x̄ᵛⱼ − μ)` against a level `Y_j` of other years with `Cov(Y_j, μ_j) = ρτ²` and `Cov(Y_j, e_jt) = 0` (any real `ρ`; `ρ = 1`, `Y_j = μ_j` is Finding 121). Then
   `E(Y_j − μ − z(x̄ᵛⱼ − μ))² = E(Y_j − μ)² − ρ²τ⁴/(τ² + N*) + (τ² + N*)(z − ρz*)² + z²(Nᵛ − N*)`:
   the year-weight price is unchanged and the factor's vertex moves from `z*` to `ρz*`. *Why:* `E(…)² = E(Y − μ)² − 2zρτ² + z²(τ² + Nᵛ)`; split `Nᵛ = N* + (Nᵛ − N*)` and complete the square (Lemma `vertex` of article 3 with `cov(A − B, Y − B) = ρτ²`). Checked by Monte Carlo (2·10⁶ draws, three years, unequal `v` and `w`, `ρ = 0.4`: 0.9663 against 0.9660).
   **Consequence.** Two rules with the same year weights and factors `z*` and `z₁ < z*`: the right factor loses iff `|z* − ρz*| > |z₁ − ρz*|`, that is iff `z₁ > (2ρ − 1)z*`, i.e. `ρ < (1 + z₁/z*)/2`. So the volume rule `w p` (R1), whose factor is too small for small and middle companies, beats the size-aware R6 under drift only where its factor is already close to R6's: with `z₁/z* = 0.21` (CAS smallest tercile, 1988–90) it takes `ρ < 0.60`, with `0.63` (middle) `ρ < 0.82`; in the largest tercile the two factors agree and drift costs both the same. Drift also makes every rule over-credit: the held-out scale of the factor is `ρ`, which is S188's over-crediting of large companies.
   **Evidence on the data (S190):** in the 1988–90 split the held-out scale of R6's factor is 0.40 over all companies (0.92 and 1.57 in the longer windows) and about 0 in the middle tercile; the loss is spread over 16 of its 24 companies. Under the fitted model without drift a middle-tercile loss of +10 % is a 5 % event; with the split's own `ρ = 0.40` the median is +4.9 % and +10 % or more a 26 % event. So the +10 % is the drift mechanism plus tercile noise, not a fault of size in `z`.
   **Literature:** that an evolving level shrinks the best one-step factor by its autocorrelation is classical evolutionary credibility (`studies/literature.md` §10c; Bühlmann & Gisler 2005, ch. 9); new here is only its place in Finding 121's split and the crossover condition.
   **Lean** (2026-12-20): `VarianceBlend.LevelNoisePortfolio.mse_vRule_drift` (the claim; `Y` any square-integrable target with the two covariances, any mean), `mse_vRule_drift_lt_iff` (the consequence, for year weights with `Nᵛ = N*`, i.e. `v ∝ w`; with other weights `(z*² − z₁²)(Nᵛ − N*)` enters the comparison too) and `abs_sub_vertex_lt_iff` (`z₁ > (2ρ − 1)z*`).
   **Open:** the estimated `ρ` and why 1988–90 persists weakly (period effect or a transient company component counted in τ̂², which falls with the window: 0.0106, 0.0074, 0.0047).
   **Practice:** a held-out loss of a size-aware factor in one size band is not evidence against size in `z` unless the held-out scale of the factor (the slope of held-out on training deviations) is near 1 there; check the drift first. With a drifting level, a factor fitted on a short window over-credits; an evolutionary model (§10c) is the full treatment.
   *Credit:* not assessed. Closest work logged: Mahler (1998).

123. **A young ultimate's noise splits into a year part and a development part; the lag-1 gap of the CAS triangle is the year part of large companies, not company size through a power law** (2026-12-20; evidence S191; review `paper/reviews/2026-12-20-deepreview-article3-review.md` §B "0.19 vs 0.44"; → 121; article 3 Proposition 5.1, article 8 Section 4).
   *Question:* rescaled by `w p`, the noise of the youngest chain-ladder ultimates is 0.19 against 0.44 over all years (S183). Is that company size (S184's `ν₀/(w^κ p)`), a composition effect, or a noise that scales with `p` otherwise than `1/p`, against the constant noise ratio of article 3's Proposition 5.1?
   **Claim** (second moments only, any law). Company `j` with level `μ_j`; row `i` with premium `w_i`, developed share `p_i`, volume `v_i = w_i p_i`, chain-ladder ultimate `U_i = μ_j + δ_i + e_i`, where `δ_i` is the deviation of the accident year's own level (`Var δ_i = A_i`) and `e_i` the noise of the undeveloped cells about it (`Var e_i = B_i/p_i`, the `1/p` law of Proposition 5.1 with `B_i = ν_u/w_i`), all uncorrelated; `A_i, B_i ≥ 0` may depend on the company and the premium but not on `p_i`. Then (a) for the cohort mean `m_j = Σ v_k U_k/V_j` and `a_i = v_i/V_j`, `E[v_i(U_i − m_j)²/(1 − a_i)] = v_i[s_i²(1 − 2a_i) + Σ_k a_k² s_k²]/(1 − a_i)` with `s_i² = A_i + B_i/p_i`, which to leading order in `a` is `w_i(A_i p_i + B_i)`; under `A = 0`, `B = ν/w` it is `ν` exactly. (b) For two rows of one company with the same premium, mature (`p = 1`) and young (`p`), the rescaled noise ratio is `(Ap + B)/(A + B) ∈ [p, 1]`: it is `1` iff `A = 0` and `p` iff `B = 0`. (c) The best (inverse-variance) weight of the young row relative to the mature one is `(A + B)/(A + B/p) = 1/(s + (1 − s)/p)` with `s = A/(A + B)`, between `p` (at `s = 0`) and `1`. (d) Any model whose rescaled noise is a function of `w` alone (such as `ν₀/(w^κ p)`, where it is `ν₀w^(1−κ)`) predicts ratio `1` in (b) for every size: size enters such a model without touching the lag pattern. *Why:* (a) `Var(U_i − m_j) = s_i² − 2a_i s_i² + Σ_k a_k² s_k²`; with `s_k² = ν/v_k` the last sum is `ν/V_j`. (b)–(c) direct. Proposition 5.1 is untouched: it is stated for any row-level covariance `R`, and `δ` belongs to the row's level (`R` gains `A_i` on its diagonal); the within-row GLS weights `∝ y_i` are unchanged by a common `δ`.
   **Evidence on the data (S191):** not composition (lag-1 mean re-weighted to the all-rows size mix 0.179); ratio (b) by size tercile 0.72 / 0.95 / **0.25** (bootstrap 0.10–0.46 in the largest, below 1 in every replicate), so `s` = 0.37 / 0.06 / **0.99**; `ν₀/(w^κ p)` predicts 1.23 / 1.11 / 1.10, a constant year variance `c + φ/(w p)` 0.80 / 0.47 / 0.32 (ĉ = 0.023, φ̂ = 0.041).
   **Consequence for article 3:** Proposition 5.1 holds; Section 5's fitted model (no year effect, `R = τ²11ᵀ`) is what the gap rejects, for the largest companies. The reading "a year seen at `p = 0.24` carries a quarter of a mature year's weight" is (c) at `s = 0`; with the fitted year variance a lag-1 year carries about a third of a mature year's weight for a 1 $M company and over 0.9 for a 60 $M one. Not a counterexample to a claim of article 3 (the prices are stated at its fitted moments, with "the model has no year effect" as a stated limit), but the limit is the one that matters for the young years of large companies.
   **Literature:** random time effects on loss ratios (El-Bassiouni 1991), parameter risk that does not diversify with volume (Venter & Sahasrabuddhe 2015), diagonal effects in credibility reserving (Bühlmann & Moriconi 2015); `studies/literature.md` §10ci.
   **Lean:** target, not started (lean environment): (a) as an exact moment identity for the cohort-mean residual under any `s_i²`, and (c) with the existing Core inverse-variance weights.
   **Prices (S192):** with the year effect as the true model, for the largest tercile dropping the latest year costs 5–9 % (S181: 2.8) and entering young years as mature 0–3 % (S181: 17); a lag-1 year weighs 0.5–0.95 of a mature one there, 0.3–0.6 in the smallest tercile; best-fitting `A`: exponent 1 within a company, about 0.2 across (deviance 2025 against 2071–2112).
   **Open:** how `A` scales with premium (descriptively answered in S192; S188's within-company exponent near 1 suggests `A ∝ 1/w` within a company, a constant `c` over-predicts the large companies' mature noise); whether the year part is an accident-year or a calendar-year (diagonal) effect; S181's prices with a year effect in the fitted model.
   **Correction (2026-12-23, S217, whole 10 × 10 square, protocol first):** the algebra (a)–(d) stands, but its assumption that `δ` is carried whole and `e` is uncorrelated with it fails on these data. In the largest third the projection error is negatively correlated with the year's final deviation (cross term −0.244 against 0.354): about 65 % of the deviation shows at lag 1. What survives: the gap is a lag effect, not accident year 1997 (ten accident years, lag 1 over lag 10: 0.37, bootstrap 0.25–0.51). What goes: `s ≈ 0.99` and "nearly a mature year's weight". By inverse variance a lag-1 year of a large company weighs about two thirds of a mature one (0.47–0.99), middle 0.44 (0.23–0.78), smallest 0.11 (0.05–0.30). About half of a large company's year deviation is common to all companies; with it removed the ratio is 0.67 (0.37–1.16), so no gap is established for the company-specific part.
   **Practice:** before discounting a young accident year to `p` of a mature year's weight, compare its rescaled noise with the mature years' in the same size band: a ratio near `p` (large companies here) means the year's deviation is partly visible at lag 1 and the young year deserves clearly more than `p` (here about two thirds of a full weight; "nearly a full weight" until the correction above).
   *Credit:* not assessed. Closest work logged: El-Bassiouni (1991), Venter & Sahasrabuddhe (2015).

124. **An omitted shared term costs the best weights a problem in the number of its columns; a common accident-year effect on CAS paid is the costly instance** (2026-12-21, exploration; `notes/shared-term-price.md`, S195 `studies/runs/shared-term-price.js`, literature §10cj; → 23, 91, 123).
   *Question:* the Core identity proved for Finding 91 (vii) (`Core.isGreatest_predMse_sub_blup_add_sandwich`: for `K, K' = K + AGAᵀ ≻ 0`, `A` of full column rank, design `X = AB`, the `K`-weights lose exactly `max over Bᵀα = 0 of 2αᵀGa* − αᵀ(G + (AᵀK⁻¹A)⁻¹)α`, `a* = Aᵀd*`) was built for a pooled pattern. Where else does it apply, and does it answer a practitioner's question?
   **Claim** (second moments only, any `G` with `K' ≻ 0`, no sign condition). (i) *Instances* (`A`, `G`; note §3): a period or calendar shock with equal loadings (cell → period, Finding 23), a demand factor (cell → month, `Γ`), the column term of a crossed table used with a one-way model (cell → column, `β²I`), group levels ignored (cohort → group, `φτ²I`), an omitted level dynamic in the ultimates model (cell → accident year), the common level (range case, price 0). (ii) *Any design* (proved): with `[A X]` of full column rank the price is `max over α of 2αᵀGa* − αᵀ(G + (AᵀPA)⁻¹)α`, `P = K⁻¹ − K⁻¹X(XᵀK⁻¹X)⁻¹XᵀK⁻¹` (augment `A` by `X`, `G` by `0`); so "design in the range of `A`" only selects the form. (iii) *A target that loads the term* (`Cov(x, Y) = ℓ + AGg`; proved): replace `a*` by `a* − g`. Factor (future months), crossed cell targets and grouped cohort targets need it. (iv) *Readings*: with one common mean only the contrasts of the column totals `a*` count, so flat totals cost nothing; a one-way model in a **balanced** crossed table loses nothing for row targets (its column totals are flat), and a **mean per column** (per period, per accident year) makes the price `0` for every `G`, autocorrelated or not, leaving only the target's own exposure `x₀ᵀGx₀`.
   **Counterexamples / conditions:** an unbalanced crossed table (4 × 3, volumes in (0.2, 5)): the one-way row predictor loses at most 7.0 and 6.0 % in two random tables (S195 Part C, one per generator); unequal shock loadings put `1` outside `range(A)` (form (ii) applies); a period without data breaks full column rank (drop the column); a full-rank shock matrix `C` gives `A = I`, no reduction.
   **Evidence (S195):** (ii), (iii) and both together match exact prices to 10⁻¹¹ in 329 random worlds. *CAS paid* (S194's 83 companies, fitted `ν`, `τ²`, `m`; target the company level; design 1): a common accident-year term has `ĉ = 6.6 ×10⁻³` (sd 0.08) by cross-company residual products, above `τ² = 5.7 ×10⁻³` and stable over subsets (7.9 / 6.1 ×10⁻³ for the 20 largest / the rest); the volume-weighted mean residual runs from +0.12 (1990) to −0.11 (1995), the underwriting cycle (El-Bassiouni's (1991) random time effects). Ignoring it (iid form `G = ĉI`) costs median 1.3 %, max 20 % of the MSE (largest companies). A calendar-year inflation shock (loadings = the share of each accident year's paid-to-date paid in each calendar year; sd assumed) costs median 0.2 %, max 3.4 % at sd 5 %.
   *Refitted (S196):* `ν`, `τ²` and the term fitted together (moments, any law; Gaussian REML as a quasi-likelihood; no hand-set values). The iid variance is 7.7–8.8 ×10⁻³ in every fit and `ν` drops from 0.44 to 0.23–0.26, so S181/S194's noise contained the common effect. AR(1) fits `φ` = 0.88–0.98. Price of ignoring it, median / max: iid 2.3–2.7 / 24 %, AR(1) 5.8–10 / 10–18 %; with a size-independent company-year part `δ` (much the better fit, Finding 123) 0.9 / 11 % (iid) and 1.8 / 3 % (AR(1)), the largest company paying at most 1.6 %. So S195's "largest companies, up to 20 %" holds only without `δ`. A mean per accident year costs median 0.1 % when there is no effect (max 0.7 % with `δ`, 8 % without) and is within 0.3 % of the best rule that knows the effect for the level over the observed years; for the long-run level under AR(1) it is 1.5–7 % off (median). Ten accident years do not determine `φ`, nor the variance when `φ` is near 1.
   *For practice:* when companies' loss ratios move together by accident year, give the fit a mean per accident year (or a fitted trend): cheap when there is no effect, and it needs no estimate of the effect's size or autocorrelation. Check first: the cross-company residual product `ĉ` is one line. *General:* (i)–(iv) for every world; the sizes for one triangle.
   **Literature:** zero-price conditions are Rao's class and Haslett & Puntanen (2010, 2011, 2013); the size of the loss with excluded random effects: Cantet (1997), Van Vleck (1993), abstracts only (§10cj). The `max over contrasts` form, its dimension and the target loading were not found.
   <!-- novelty: N26 2026-12-23 -->
   **Lean:** (ii) and (iii) proved 2026-12-21, together, from one statement with no rank condition on `A` (a period without cells is allowed) and any design: `Core.isGreatest_predMse_sub_blup_add_sandwich_residK` (price `= max over β of 2αᵀG(a* − g) − αᵀGα − βᵀα`, `α = AᵀPAβ`). Its two readable forms: design in the range of `A` (`Core.isGreatest_predMse_sub_blup_add_sandwich`, now with the target loading `g`) and `[A X]` of full column rank (`Core.isGreatest_predMse_sub_blup_add_sandwich_fromCols`). A mean per period, any cells and any `G` with `K' ≻ 0`: same weights, error `+ x₀ᵀGx₀` (`PooledPattern.blup_add_perMat`, `Shock.blup_cellCov_add_perDesign`; general design `Core.blup_add_of_mem_range`, `Core.predMse_blup_add_of_mem_range`). Not yet in Lean (note §6, 4–5): the balanced crossed row target; the factor's exact price.
   **Open:** the next accident year's level (the target loads the effect's next value, form (iii)), where the autocorrelation is something to use, not only to remove; the sizes on another line. (S196 closed the two earlier items: the price is refitted with iid and AR(1) `G`; about 40 % of the size-independent company-year variance is common to all companies.)
   *Credit:* not found (register N26); closest work logged: Cantet (1997).

125. **Choosing between rules costs only the noise they disagree on; balanced rules do not see a common shift** (2026-12-21; Lean `Credibility/Selection/ModelChoice.lean`; derivation and numerical check `notes/model-comparison.md` §5, `notes/model_comparison.py`; literature §10cl; → 60, 65).
   *Question:* several rules (fits) are compared on held-out periods and the best scorer is used. How much worse than the best rule can it be?
   **Setting.** `|x|² = Σⱼ vⱼxⱼ²`, any set `A` of prediction vectors, `X` the held-out averages, `m` any target, `L(p) = |p − m|²`, `P` the projection on the span of the differences of the rules, `r` its dimension (`≤ J`; `≤ k` for `k + 1` rules).
   **(i) Every data set** (`ModelChoice.sqrt_wdist_le`): if `p̂ ∈ A` scores no worse than `p* ∈ A`, then `√L(p̂) ≤ √L(p*) + 2|P(X − m)|`. No probability; `p*` need not be the best rule nor `p̂` the best scorer. The factor 2 is sharp (`sqrt_wdist_le_sharp`: one cohort, `m = 0`, `p* = b`, `X = −N`, `p̂ = −(b + 2N)`).
   **(ii) In mean, second moments only** (`integral_wdist_choice_le_periods`): rules fixed before `n` scored periods, `X = μ + ε̄`, noise uncorrelated between periods with covariance `diag(sⱼ²/(vⱼW)) + c11ᵀ`, `sⱼ² ≤ s²`: `E L(p̂) ≤ (√L(p*) + 2√(r s²/(Wn) + c|P1|²/n + |P(μ − m)|²))²`. For any other noise covariance bounded by `a·diag(1/vⱼ) + c11ᵀ`, persistent noise included: `integral_disagree_le` with `integral_wdist_choice_le`.
   **(iii) Balance** (`forall_wdist_le_add_const_iff`): if all rules have the same `Σⱼ vⱼpⱼ`, a common shift of the held-out data changes no choice, in any data set, and `P1 = 0`, so the shock and a common additive change leave the added term (`integral_wdist_choice_le_of_balanced`; a common change still enters `L(p*)` itself). Without balance it fails completely: for two rules with different means some shift puts either one first, whatever the data (`exists_shift_wdist_lt`).
   *For practice:* scale or shift the fits to the same volume-weighted mean before comparing them; choose the cards' relativities that way and the portfolio's level separately. More volume makes choosing cheaper except against a common shock (only more periods help) and a change (nothing old helps).
   **Limits:** an upper bound, some fifty times the actual cost in the note's worlds. The rules are fixed given the past; rules refitted at each origin are not covered. The weights in the score and in the mean must be the same; a change proportional to the level is not a common shift.
   *Credit:* not assessed. Closest work logged: van der Vaart, Dudoit & van der Laan (2006).

126. **"Normal data: estimating can only cost" is a statement about the best rule on all the data the fit reads** (2026-12-22; found drafting article 2 §6; S200 part 4; → 37, 92, 115, 119, 120).
   `Core.Target.plugIn_mse_of_normal` is right as stated: `d*` is best for the vector `x` that the weights `d̂(x)` read. The documents also used it for the best rule on cohort *means* while the fit reads the *cells*. Then `A = d*ᵀμ̂ − Y` must be uncorrelated with the within-cohort residuals too.
   **Claim** (by hand). With `(y, Y)` jointly normal and invariant weights: (a) `E(d̂ᵀy − Y)² = mse(d°) + E(d̂ᵀy − d°ᵀy)²` for every fitted rule, `d°` the best rule on the cells; (b) `E[AB] = 0` whenever `A` is uncorrelated with every contrast of `y`; (c) for the best rule on means this holds if `cov(μ̂ᵢ, r_kt) = a_it R_ik,t − Σₛ aᵢₛ a_kₛ R_ik,s = 0`: for every pair with correlated noise the same periods and proportional volumes under (M2); constant volumes, equal period weights and the same periods under a common shock. Independent cohorts under (M2): always.
   **Counterexample.** (M2), volumes `(1,4,1,4)` and `(4,1,4,1)`, `σ² = 4`, `τ² = 1`, normal: first-order `2E[AB]` = +0.29 / +1.16 / +2.68 % of the known-parameter MSE at `ρ` = 0.3 / 0.6 / 0.9; simulated with a repaired fit +0.21 ± 0.25 / +0.83 ± 0.21 / +2.16 ± 0.16 %. Over 3000 random worlds with very uneven volumes −3.7 to +30 %, median 0.25 %.
   *For practice:* negligible on ordinary volumes; it matters where cohort means are a poor summary anyway (Finding 92). *General:* (a)–(c) for every world; the sizes for the worlds visited. **Lean:** (a) proved; (b) as a separate statement and (c) not.
   *Credit:* known (Kackar & Harville (1984), §2.1, for the best rule on the data the fit reads); the counterexample for cohort means was not looked for in print; closest work logged: Efron & Morris (1973).

127. **The exact price of fitting Bühlmann–Straub on balanced normal data is `(J − 1)/(J − 3)` times the first order** (2026-12-22; S200 part 2; → 38, 57).
   **Claim** (by hand). Balanced, normal, `J > 3`, `ẑ = 1 − v̂/S²` not truncated: the excess error is exactly `(J−1)/(J−3) · (2/J)(1 + (J−1)/(J(T−1)))(1−z)/z · (1−z)τ²`, infinite for `J ≤ 3`. Proof: the cross term is zero, `E B² = (1 − 1/J) E[(ẑ − z)²S²]`, `v̂` and `S²` are independent scaled chi-squares and `E[1/χ²_{J−1}] = 1/(J−3)`. With `ẑ₊ = max(ẑ, 0)` the price is smaller, as `|ẑ₊ − z| ≤ |ẑ − z|` in every data set. The `J − 3` is that of Efron and Morris (1973). **Not new:** Peixoto & Harville (1986), eq. (3.10), and (3.12) in closed form for the truncated fit; Peixoto (1988) with period effects (read in full, `studies/literature.md` §10cn; checked in `studies/runs/peixoto-harville-check.py`).
   **Numbers** (`T = 5`; % of `(1−z)τ²`; first order / untruncated / truncated): `J = 6`: `z = 0.2` 161 / 269 / 51, `z = 0.5` 40 / 67 / 23, `z = 0.8` 10.1 / 16.8 / 11.9; `J = 30`, `z = 0.5`: 8.3 / 8.9 / 8.4. The truncated values agree with simulation.
   *For practice:* with few cohorts and small `z` the first-order price can be three times too high for the fit in use; at large `z` slightly too low. The true-parameter rate gains `(1 − 1/J) z τ²` over the portfolio average, so the fitted rate beats the average iff `P(1−z) < (1 − 1/J) z`, `P` the truncated price relative to `(1−z)τ²`: it loses at `J = 6, 10`, `z = 0.2`, `T = 5` (article 2 §7, `studies/runs/article2-reading.py`). *General:* balanced and normal only. **Lean:** not done (needs chi-square moments; distribution layer).
   *Credit:* known (Kackar and Harville (1984), eq. (4.4), for the truncated fit; Peixoto and Harville (1986), eqs. (3.10) and (3.12); Peixoto (1988) with period effects); short step in part (Efron (2010)); closest work logged: Efron and Morris (1973), Tibshirani & Rosset (2019).

128. **When the fitted rate beats the portfolio average** (2026-12-22; S201; → 126, 127).
   **Claim** (by hand). (a) `(y, Y)` jointly normal, `d̂` invariant, `x` fixed weights with sum one: the fitted rule beats `xᵀy` iff `E((d̂ − d°)ᵀy)² < Var((x − d°)ᵀy)`, for any `K`, volumes, histories, truncation or damping (Finding 126 (a), used twice). (b) Balanced, normal, `J > 3`, untruncated `ẑ = 1 − D̂/S²`: iff `τ²/v' > √(2c/(J − 3))`, i.e. `z > 1/(1 + √((J − 3)/(2c)))`, `c = 1 + (J − 1)/n`. Independent cohorts, classical fit: `v' = σ²/(wT)`, `n = J(T − 1)`. One correlation `ρ`, or a common shock with equal loadings, average covariance subtracted: `v' = (1 − ρ)σ²/(wT)` or `s²/(wT)`, `n = (J − 1)(T − 1)`. Finding 127's price holds there too with this `c`. (c) Sufficient for the truncated fit. (d) Against the cohort's *own mean* the untruncated fit wins for every `z` iff `n(J − 5) > 2(J − 1)`, and the truncated fit then does too (Peixoto & Harville 1986): for independent cohorts from `J = 6`, `T = 3` or `J = 7`, `T = 2`.
   *Proof of (b):* both rates are `μ̄ + q(μ̂ⱼ − μ̄)`; the excess over the best rule is `(1 − 1/J)E[(q − z)²S²]`, `τ⁴/s` for `q = 0` and `(v'²/s)·2c/(J − 3)` for `q = ẑ`. Shared noise cancels from all cohort differences.
   **Numbers** (`T = 5`, independent; untruncated / truncated threshold in `z`): `J = 6` 0.47 / 0.30, `J = 10` 0.37 / 0.25, `J = 30` 0.23 / 0.18.
   *For practice:* with few cohorts and a small `z` *known from outside these data*, quote the average; do not decide it by a test (Finding 129). Unequal volumes (48 simulated worlds): (b) was safe for a truncated fit that models the correlation (crossing at most 0.69 of it); the classical fit exceeded it in 3 (`J = 30`, `ρ = 0.6`), by up to 46 %. The true `z` is not known: this is not a test. *General:* (a) every normal world; (b) balanced only. **Lean:** the identity behind (a) (`Core.Target.plugIn_mse_of_normal`); (b) not done (chi-square moments).
   *Credit:* short step (Peixoto and Harville (1986), eqs. (3.5) and (3.10), for (b); (a) is Finding 126 (a) used twice).

129. **One threshold for any noise covariance, and why not to test for it** (2026-12-22; S202, S203; → 128, 126, 43).
   <!-- novelty: N24 2026-12-29 --> <!-- novelty: N86 2026-12-29 -->
   **Claim** (by hand; statements and proofs in `notes/worth-any-k.md`). `P` the GLS contrast matrix of `Σ`, `s = sd(τ̂²)`, `h = τ²/s`, `ρ(h) = E(max(h + Z, 0) − h)²`. (a) *Normal data, `Σ` known or known up to an estimated scale:* price and gain of cohort `j` are `ρ(h)` and `h²` times the same `s²vⱼ²`, up to `o(1)`, uniformly over cohorts, volumes and correlation, as `κ = ‖P‖²/tr P² → 0`. The truncated fit beats the average iff `h > 0.84`, the untruncated iff `h > 1`. (b) *Any law with bounded moments:* the same for the squared distances summed over the portfolio, and for the MSE of every cohort when cohorts are independent with volumes in a fixed ratio; `s` is the actual sd. (c) *Refuted:* "every cohort, any correlation, any law". (d) *With an estimated `h`:* always fitting costs at most `½s²vⱼ²` more than the average; switching to the average below any cut-off `c` is better than always fitting only for `h` below some `h_c < c/2`, so no cut-off dominates.
   *Counterexample for (c):* a cohort that drives a small shared term in half of the others, whose own errors are skewed; its correction is correlated (0.42) with `τ̂²`, limit 1.28 instead of 1 at `h = 0.84`. Visible only at `J = 100 000` (1.10); a corner.
   *For practice:* always use the truncated fit, do not test `τ² = 0` first (5 % test: price up to 1.95 against at most 1.00; a mild 20 % test, cut-off 0.84, is nearly a tie: 1.14). Few cohorts, balanced, `T = 5` (S206): a 5 % F test is better only for `z < 0.22` (`J = 6`) or `0.12` (`J = 30`) and up to 27 % worse above; a 20 % test at most 6 % worse. The limit is slow: with `J = 30` to `300` the fit did better than `h > 0.84` says (simulated, not proved). A whole estimated covariance table: Finding 131. *Open:* the cross term for skewed correlated claims; Prior art: Datta, Hall and Mandal (2011) read, advises the opposite (test at 20 %, then drop) without comparing the two rules; on their 23 hospitals the two are within 3 % (S204). Molina, Rao and Datta (2015) reach the advice "always fit" by simulation (15 areas); the threshold, the limit and (d) are not there. *General:* (a), (d) every `Σ`, normal; (b) as stated. **Lean** (2026-12-27, `Distribution/SwitchNormal.lean`): (d) and the threshold for the limit problem, one variable `ĥ ~ N(h, 1)`: `ρ ≤ 1`, `ρ ≤ h² + ½` (`rho_le_one`, `rho_le_sq_add_half`), `ρ(h) = h²` has one positive root and it lies in (0.8399, 0.84) (`existsUnique_rho_eq_sq`, `hStar_mem`, `rho_lt_sq_iff`), exactly one `h_c`, in `(0, c/2)` (`existsUnique_switch`; shorter than the hand proof, no Brascamp–Lieb). *Not in Lean:* that prices tend to `ρ`, `ρ_c` and `h²` as `κ → 0`, so all of (a)–(c) for portfolios; the numbers in the cut-off table; that `ρ → 1`.
   **Prior art (2026-12-26):** the number 0.8399 and the comparison of `0`, `max(T, 0)` and a test in the one-dimensional limit problem are Hjort's (1994, §§3–4; `studies/literature.md` §10dw). "The threshold … not there" above holds for the papers named there only. Not found: that this number decides for every cohort, volume and covariance when a random level is predicted, and `h_c < c/2`.
   **Corrected (2026-12-26, audit `notes/audit-articles-2-3.md`):** in the counterexample for (c), 0.42 and 1.28 are the values at `J = 100 000`; the limits are 0.43 and 1.30.
   *Corrected 2026-12-29 (second review, §10fb):* in the limit both "not found" results are short steps: to first order price and gain have the factor `vⱼ²` in common, so it cancels and Hjort's problem is left; `h_c < c/2` is two lines from his definitions. The uniform statement in (a) stays not found.
   *Credit:* short step (register N24: Kackar and Harville (1984), Das, Jiang and Rao (2004), Hjort (1994)); not found (the uniform bound in (a), register N86); known in part (Katz (1961), Hjort (1994)); closest work logged: Stern & Welsh (2000), Marhuenda, Morales & Pardo (2016), Saville & Herring (2009), Yancey, Judge & Bohrer (1989), Han (1978), Candel (2004).
130. **When the own-data weight leaves `[0, 1]`, any number of cohorts: shared noise against own noise** (2026-12-22; part B;
   → 3, 17, 36, 114, 118). Lean: `Core/OwnWeight.lean` (`Core.ownWeight_eq_bestZ`, `Core.one_sub_ownWeight`,
   `Core.one_lt_ownWeight_iff`, `Core.ownWeight_neg_iff`, `Core.one_lt_portMoments_bestZ_iff`, `Core.ownWeight_glsWeight`)
   and, for any six moments, `BlendMoments.one_sub_bestZ`, `one_lt_bestZ_iff`, `bestZ_lt_one_iff`, `bestZ_neg_iff`
   (`Core/Blend.lean`).
   *Setting.* `K ≻ 0` with `Kⱼⱼ = τ² + vⱼ`, uncorrelated levels of variance `τ²`, any portfolio weights `b` with `bⱼ ≠ 1` (GLS,
   exposure shares, nonnegative GLS). `R = Σ_{i≠j} bᵢμ̂ᵢ/(1 − bⱼ)` is the rest of the portfolio, `εⱼ = μ̂ⱼ − μⱼ`, and
   `cⱼ = bⱼ + zⱼ(1 − bⱼ)` the weight of the cohort's own data in the best blend.
   *Claim (proved).* `1 − cⱼ = (vⱼ − cov(εⱼ, R))/Var(μ̂ⱼ − R)`, and `Var(μ̂ⱼ − R) > 0` always. So
   **`cⱼ > 1` iff `cov(εⱼ, R) > vⱼ`**: the noise the cohort shares with the rest exceeds its own noise; and
   **`cⱼ < 0` iff `cov(εⱼ, R) > E(R − μⱼ)² = τ² + Var R`**.
   *Why.* The blend with a portfolio that contains the cohort is a blend with `R`, and `cⱼ` is the best factor there
   (Finding 118's re-anchoring with `s = bⱼ`). For any two estimates of one target, the best factor on the first is above one iff the
   first's error has a larger covariance with the second estimate than with the first itself.
   *The factor `zⱼ`.* `1 − cⱼ = (1 − bⱼ)(1 − zⱼ)`, so `zⱼ > 1` iff (`cov(εⱼ, R) > vⱼ` and `bⱼ < 1`) or (`cov(εⱼ, R) < vⱼ` and `bⱼ > 1`). The
   singularity belongs to `zⱼ`, not to the rate.
   *What it contains.* Finding 3; Finding 114 (i) (two cohorts: `R = μ̂₂`, and `bⱼ < 1` reads `K₁₂ < τ² + v₁`; now proved from it); in
   Finding 118, `Z < 1` and the condition for `Z < 0` (six-moment form; now proved from it). Not contained: 114's loadings and equal-loading
   parts, 118's lower bound `−s/(1 − s)` and its leave-one-out reading, and Finding 17: at `bⱼ = 1` there is no `R`, so continuity
   through the singularity does not follow.
   *For practice.* One comparison per cohort says whether a weight outside `[0, 1]` belongs to the optimum, instead of clipping `zⱼ`. It
   uses the true `K`; with an estimated `K̂` it describes the fitted optimum only. Numerical check `notes/own_weight.py`
   (`J = 2..7`, GLS and random weights).
   *Prior art.* The two-estimate weight is that of combining forecasts (Bates & Granger 1969, `studies/literature.md` §10u,
   not read) and of Boor (1992), read in full (§10ej, 2026-12-28), negative weights included. *Scope:* correlated levels are covered only by the six-moment form.
   *Credit:* short step (Boor (1992): the weight of two estimates and its sign, with `R` as the second estimate). Closest also: Boor (1996), the sign in the correlation of the two errors.

131. **A whole estimated covariance table: the fitted rate overshoots, and more cohorts do not help** (2026-12-22; S207; → 129, 128).
   **Claim** (by hand; `notes/worth-estimated-table.md`). Normal data, unstructured `Σ̂`, `nΣ̂ ~ Wishart(n, Σ)` independent of the cohort means (same periods, proportional volumes, `n = T − 1`).
   (a) *Exact, every `Σ` and cohort:* the average with the table's weights has variance `1 + (J − 1)/(n − J)` times the best; the fitted correction per unit of `τ²` has slope `α = n/(n − J)` on the true one and
   mean square `βvⱼ² + r`, `β = n²(n − 1)/((n − J + 1)(n − J)(n − J − 2))`, `r ≥ 0` the same for all cohorts. (b) *Exact:* `E yᵀP̂²y = (β/α)E tr P̂` at `τ² = 0`, so a REML-type `τ̂²` that takes the table for the truth is biased up; with volume weights `τ̂²` stays unbiased.
   (c) *Equal independent cohorts, `J → ∞`, `J/n → γ`:* the fit beats the average iff `(1 + τ²)m₂ < 2m₁` (Marchenko–Pastur). For `γ < 1 − 1/√2 = 0.293` always; above it `z` must exceed 0.18 at `γ = 1/2`, 1/3 at 1, 0.43 at 2, → 1/2.
   (d) *Differences of the order of `sd(τ̂²)`, little shared noise (derivation, not a full proof):* Finding 129's threshold 0.84 rises to 1.16, 1.85 at `γ` = 0.1, 0.2 and is infinite from 0.293. Shrinking the correction by `(1 − γ)²` restores 0.84. The limit is very slow; read (c) instead.
   *For practice:* never plug in a full estimated table; damp it towards the diagonal or use few parameters, and weight `τ̂²` by volume. In S207 (volumes 1:10, 5–60 periods) the whole table beat the volume average at `z ≤ 0.3` only with 60 periods, and halfway damping beat it in 103 of 108 cases.
   *Prior art* (`literature.md` §10cp, §10ea; corrected 2026-12-27 after a finance search). **(a) is known**: the estimated minimum-variance weights lose `(d − 1)/(n − d − 1)` with `n` observations (Kempf & Memmel 2006, read as quoted by Frahm & Memmel 2008), and borders against a simple benchmark in periods per unit are known for the weights alone. **The border `1 − 1/√2` is a short step**: at small differences it is two inverse-Wishart moments, plug-in weights with a known mean against no position (§10ea). *Kan & Zhou (2007), read 2026-12-28 (§10er):* their exact value of plug-in weights with a known mean changes sign at this border in the limit, and their best scalar on those weights tends to the `(1 − γ)²` of (d), so that factor too is a short step from them. Not found: the comparison of the whole fitted rate with the average at `τ² > 0`; before, this line did not separate the three. *General:* (a), (b) every `Σ`, normal; (c), (d) as stated. The damped table, and (c) for general `Σ`: Finding 132. **Lean:** not done.
   *Credit:* not found (register N20); short step (register N75); closest work logged: Chen, Lin & Reed (2010), Bodnar, Okhrin & Parolya (2018), DeMiguel, Garlappi & Uppal (2009), Kan & Zhou (2007).
   <!-- novelty: N20 2026-12-27; novelty: N75 2026-12-27 -->

132. **A damped covariance table: safe when no difference between cohorts has more than twice the variance the table gives it; the best damping needs the data, not a formula** (2026-12-22; S208; → 131, 129, 20).
   **Claim** ((a), (b) in Lean, the rest by hand; `notes/worth-damped-table.md`). Rate `m1 + t̂P̂y`, `m` any average, `P̂` the contrast matrix of any working `K̂ ≻ 0` independent of the cohort means `y`, `Cov y = K = Σ + tI`, `t = τ²`; MSE summed over cohorts.
   (a) *Exact, every `Σ`, second moments only:* `MSE(fit) − MSE(average) = t̂² tr(P̂KP̂) − 2t̂t tr P̂`. Hence the fit is no worse if `Var(cᵀy) ≤ 2(t/t̂)cᵀK̂c` for every contrast `c`. Equally shared noise drops out.
   (b) *Damping, `t` and variances known, `K̂ = θΣ̂ + (1 − θ)D + tI`, any `Σ̂ ⪰ 0`:* independent cohorts, any volumes, `J`, `T`: never loses for `θ ≤ 1/2`, and for `θ > 1/2` not when the noisiest cohort has `z ≥ 1 − 1/(2θ)` (sharp as `J/n → ∞`). Equal variances and correlation `ρ`: never for `θ ≤ (1 + ρ)/2`, and not when `z ≥ 1 − 1/(2θ − ρ)`. Below that border the table with the right variances and all correlations 1 does lose, for every `J ≥ 2`: no better border holds for every `Σ̂`.
   (c) *Variances estimated, normal, equal correlation, `J → ∞`, `T` fixed, small `z`:* the fit wins iff `1 − θ > (1 − ρ)n/(2(n − 4))`, `n = T − 1`; for independent cohorts even the diagonal table needs ten periods.
   (d) *Best `θ`:* with known equal variances it tends to the average correlation as `J/n → ∞` (`Σ` bounded on contrasts). **False** that `J/n`, `z` and the average squared correlation determine it: `J = 30`, `T = 20`, `z = 0.3`, average square 0.09 give 0.22, 0.29, 0.53, 0.92 for equal, one-factor mixed-sign, block and unstructured correlations (large-portfolio formula, checked by simulation, limit not proved).
   (e) *Normal data:* the leave-one-period-out criterion in the note is unbiased for the excess of a table from one period less, any `Σ`, no tuning constant.
   *App's rule* (`dampRule`): optimal for the table, not its inverse; ignores `J`, tends to 1 with `T`, and drops all correlations when their signs cancel. In S208 (144 fitted portfolios) its MSE was on average 0 to 2 % above the best fixed `θ` with no or positive correlations, 6 % (at most 20 %) with mixed signs; leave-one-period-out 0.3 to 0.7 % (at most 4 %).
   *For practice:* damp at least halfway, or choose by leaving out one period; with fewer than ten periods also pool the variances. No damping helps at `z = 0.1`: there `τ̂²` is the price (128, 129).
   *Prior art:* optimal ridge-type estimates of an inverse covariance and the risk of regularised discriminant analysis use the same trace formulas (`literature.md` §10cq); the comparison with the average, (a) and (b) were not found in a search mostly of abstracts. *General:* (a), (b) as stated; the comparison of rules is a ranking in the worlds visited. *Open:* skewed claims, volume-weighted MSE. The blend (the app's rate): Finding 196; the condition does **not** carry over to its GLS average.
   <!-- novelty: N20 2026-12-27 -->
   **Lean** (`Price/DampedTable.lean`, `K̂` given, second moments only): (a) `Core.sumMse_contrastFit_sub`, `Core.sumMse_contrastFit_le`, `Core.lt_sumMse_contrastFit`, `Core.sumMse_contrastFit_sub_add_const` (shared noise); (b) `Core.sumMse_damped_le` (any `Σ`), `Core.sumMse_damped_indep_le_of_half`, `Core.sumMse_damped_indep_le`, `Core.sumMse_damped_equicorr_le_of_half`, `Core.sumMse_damped_equicorr_le`, `Core.lt_sumMse_damped_equicorr` (the border). Not in Lean: sharpness as `J/n → ∞` for an estimated `Σ̂`, (c), (d), (e).
   *Credit:* not found (register N20); closest work logged: Stein (1990), Wei & Trenkler (1995), Dobriban & Wager (2018), Schäfer & Strimmer (2005).

133. **If `k` is within a factor two of the right one, credibility is never worse than the tariff and never worse than own experience** (2026-12-22; S210; → 132, 20, 95).
   **Claim** (all in Lean, second moments only; `notes/goal-safety.md`). Data `y`, `Cov y = K`, target `θ` with `Cov(y, θ) = ℓ`, any design `X`. The rule is the BLUP on working moments `K̂ ≻ 0`, `ℓ̂`, not taken from `y`: a fixed part plus the own-data part `cᵀy`, `c = R̂ℓ̂`, `Xᵀc = 0`.
   (a) *Exact:* against a known tariff, or the average with the true GLS weights, the own-data part changes the MSE by `cᵀKc − 2cᵀℓ`. With `ℓ̂ = λℓ` it does no harm for **every** target **iff** `cᵀKc ≤ (2/λ)cᵀK̂c` for every contrast `c`. If every contrast has more, it harms every target it moves.
   (b) *`k`:* `K = L + V`, `K̂ = λL + νV`, target `wᵀθ`, so `k̂/k = ν/λ`. Never worse than the tariff for all `L, V` iff `k̂ ≥ k/2`; never worse than own experience `wᵀy` iff `k̂ ≤ 2k`, the latter also with the average estimated by `K̂`'s weights. So `k̂/k ∈ [1/2, 2]` is exactly the range that is safe against both in every portfolio; a given portfolio may tolerate more.
   (c) *The second half is the first with the noise as target:* the rule is `wᵀy` minus the predicted noise, and the average drops out.
   (d) *Stated error:* if no combination of data and target free of `β` has more than `κ` times its working variance, true MSE `≤ κ ·` stated MSE, any shape, average included (for (b): `κ = max(1/λ, 1/ν)`). With the ratio bounded the other way by `κ'`, the stated MSE is at most `κ'` times that of the best rule.
   **Counterexample** (in Lean; not to be fixed by a hypothesis on `k`). One cohort against the average with the *working* weights: two independent cohorts, `τ² = 1`, noise variances `(6, 2)`, `k̂ = k/2`: cohort 1 has MSE `5/2` with the rule and `22/9` with that average. Summed over the cohorts it cannot happen (132 (a)).
   *Sharper than the note:* (a) is an equivalence, not only sufficient; the counterexample needs two cohorts, not three.
   *For practice:* a rough `k` is enough to beat both extremes. Proviso: the pattern of volumes, correlations and levels is right, and `k̂` is not fitted on the same data. A wrong pattern: (a) and (d) only.
   *Prior art* (`literature.md` §10cs, §10cv): the own-experience half is classical, the condition for ridge regression with prior information to beat least squares (Theobald 1974; Swindel 1976; Farebrother 1984), and averaged over the levels it is Theorem 3.2 of Tamaschke, Trenkler & Wei (1997); (d) with known means is Stein (1999, §3.2), for `κ = 1` also their Theorem 3.1; Mahler (1986) bounds the cost of a wrong `k` against the *best* rule. For one cohort with a known mean both halves are in print (Schaible 1978, extract only, for the weight of a composite; Morris & Lysy 2012 for own experience; §10cz). The tariff half for one insured with a known mean is Meyers (1985, `Z < 2Z_m`; §10cy); this line said "not found" until 2026-12-23. Not found: the tariff half for every cohort, total and correlation, both halves at once, and (d) with an estimated `β`. *Corrected 2026-12-23* (`literature.md` §10da, the paper now read): Farebrother (1984) also compares the rule with the restricted estimator, our average with the noise weights, for one fixed deviation; averaged over the levels his (12) and (18) give both safe halves for every target, estimated average and correlation included, in two lines. He does not state them, so "not found" holds for the statement, not for the mathematics.
   <!-- novelty: N16 2026-12-23b -->
   **Lean** (`Price/SafeFit.lean`): (a) `Core.predMse_add_sub_of_range`, `Core.forall_predMse_add_residK_le_iff`, `Core.lt_predMse_add_residK`; (b) `Core.forall_predMse_tariff_le_iff`, `Core.forall_predMse_blup_le_own_iff` (`⪰ 0` versions `Core.predMse_tariff_le`, `Core.predMse_blup_le_own_of_le`); (c) `Core.blup_eq_own_sub`, `Core.predMse_own_sub`; (d) `Core.predMse_blup_le_stated`, `Core.stated_le_predMse_blup`, `Core.predMse_blup_le_stated_level`; counterexample `Core.lt_predMse_blup_fitted_average`. Finding 132 (a) now uses the same per-target lemmas (`Core.quad_residK_le`, `Core.lt_quad_residK`).
   *Credit:* short step (register N16); known in part (Swindel (1976), Schaible (1978), Tamaschke, Trenkler & Wei (1997)); closest work logged: Mahler and Dean (2001).
134. **One pattern per benchmark; and the volume-weighted average is beaten cohort by cohort** (2026-12-22; S211; → 133, 76, 103).
   **Claim** (in Lean, second moments only; `K = L + V`, working moments not taken from `y`). By model: the table in `notes/goal-safety.md`.
   (a) *Tariff:* `K̂ = λL + V̂`. Only the levels' pattern must be right. Noise of any shape is safe if no contrast has its noise variance understated by more than two (`λV ⪯ 2V̂` on contrasts), for any target.
   (b) *Own experience:* `K̂ = L̂ + νV`. Only the noise's pattern must be right. Levels of any shape are safe if `νL ⪯ 2L̂` on contrasts. So with several level variances (groups, crossed, drift, a level matrix) each may be wrong on its own, as long as none is understated by more than two.
   (c) *Average:* under (a), if the reference is the average (or tariff `X`) weighted by the *noise* alone, volume weights for independent cohorts, the rule with its own average fitted on `K̂` is never worse for **every** target: one cohort, a total, a cohort without data. The counterexample of 133 needs an average with `K̂`'s weights.
   (d) *All three benchmarks are one statement:* never worse than an unbiased reference `a` if `ℓ̂ − K̂a = λ(ℓ − Ka) + Xγ` and `K ⪯ (2/λ)K̂` on contrasts.
   **Where it fails.**
   *Ratio of level variances, against the tariff:* a cohort without data, predicted from one neighbour in its group, is no worse than the tariff iff `φ̂ ≤ 2φ`, with `τ²` and the noise right (in Lean, iff).
   *BF against chain ladder:* chain ladder is own experience, BF the tariff, and the factor two is in Mack's `t = s²/(τ² − s²)`, not in `σ²/τ²`: when `σ² ≥ p(1 − p)τ²` every positive CL weight loses to BF (in Lean).
   *A common shock left out of `V̂`:* safe against the tariff for every total only if `λ(C + D) ⪯ 2D`, `D` the process noise; the excess grows with the number of cohorts in a total (five cohorts, `τ²`, noise and shock all 1: the total loses 3.75). *Layers split:* one `z` per layer can lose to the tariff for the total even at the right `k`. (Both by hand, S211.)
   *For practice:* judge a credibility rate against the volume-weighted average, not one with the model's own weights; and spend the care on the noise model if the alternative is own experience, on the level model if it is the tariff.
   *Prior art* (`literature.md` §10cv): (b) is classical (ridge with prior information: Swindel 1976, Farebrother 1984, as for 133); its exact condition, from 133 (a), is `νL ⪯ 2L̂ + νV` (Swindel's §6 for independent working levels, all alike; Tamaschke, Trenkler & Wei 1997, Theorem 3.2, for any), so the one stated in (b) is sufficient only. (a) is the same condition with levels and noise exchanged; neither (a), (c) nor (d) was found (a search mostly of abstracts).
   **Lean:** `Price/SafeFit.lean`: (a) `Core.predMse_tariff_le`; (b) `Core.predMse_blup_le_own_of_level`; (c) `Core.predMse_blup_le_average`, `Core.predMse_blup_le_noise_gls`; (d) `Core.predMse_blup_le_of_ref`. `Price/SafeFitModels.lean`: `Crossed.predMse_blup_crossed_le_own`, `Model.predMse_blup_groups_le_own`, `Model.predMse_neighbour_le_iff`, `Kalman.predMse_le_mean`, `Kalman.predMse_le_last_year`, `CoreVector.linMse_blupW_le_own`. `BlendMoments.errVar_le_zero_iff`, `errVar_le_one_iff`, `errVar_factorTwo`; `Benktander.mack_factorTwo`, `Benktander.errVar_bf_lt`.
   *Credit:* short step (register N16); known in part (Swindel (1976), Tamaschke, Trenkler & Wei (1997)); closest work logged: Hull and Kolesár (2026).
135. **A credibility factor fitted on the same portfolio: safe iff its error is no larger than the right factor; correlated cohorts break the formula, and differences between the others repair it** (2026-12-22; S212; → 133, 129, 36).
   **Claim** (in Lean, any claims law; `notes/goal-safety.md`, S3). Rule `ẑX + (1 − ẑ)R` for the level `T` of cohort `j`, `ẑ` square integrable, fitted without cohort `j`. `a = E(X − R)²`, `t = E(X − R)(T − R)`, `z* = t/a`; for a right tariff `a = τ² + vⱼ`, `t = τ²`.
   (a) *Exact, `ẑ` independent of `(X, R, T)`:* the excess over `R` is `a E ẑ² − 2t E ẑ = a(E(ẑ − z*)² − z*²)`. So no worse than the reference **iff** `E(ẑ − z*)² ≤ z*²`, i.e. `E ẑ + Var ẑ/E ẑ ≤ 2z*`; no worse than own experience **iff** `E(ẑ − z*)² ≤ (1 − z*)²`. A factor right on average is safe against the tariff iff its standard deviation is at most its mean.
   (b) *Average of the other cohorts* (any weights, fitted or not; it depends on `ẑ`), `0 ≤ ẑ ≤ 1`: the condition of (a) with the tariff's `z*` is enough. With an own weight `b ≤ c` in the average (`c` the rule's total own weight): enough that `E(c − z*)² ≤ E(b − z*)²`. Not necessary.
   (c) *Correlated noise, level independent of `(ẑ, ε)`:* excess `=` formula `+ cov(ẑ², ε²)`, and never more than `M² Var ε` for `0 ≤ ẑ ≤ M ≤ 2`.
   (d) *Periods left out instead of cohorts* (`ẑ` sees the level, not the noise it multiplies): excess `=` formula `− cov(ẑ(2 − ẑ), T²)`. Better than the formula when cohorts far from the tariff tend to get a larger factor.
   (e) *Repair:* `ẑ` a function of combinations of the other cohorts in which the shocks cancel (loadings known; differences for a shock shared equally) is independent of `(X, T)` again, so (a) holds exactly, with the shock in `vⱼ`.
   **Counterexample** (in Lean, not to be fixed by a condition on second moments). Two cohorts, independent levels `±τ`, one common shock of variance `v`, usually `0` and rarely large. For all `τ², v > 0` and every `M < 2z*`, `M = z*` included, some such shock makes `ẑ₁ = M·1{|y₂| > τ}` lose although the formula promises a gain; with `ẑ₁ = M·1{|y₂| ≤ τ}`, `2z* < M < 2`, it is the other way round. Example: `τ² = v = 1`, shock `±3` with probability 1/9, `M = z* = 1/2`: true excess `+1/6`, formula `−1/18`.
   *Why.* A shock year moves both cohorts: cohort 2 is far from the tariff, which reads as a large `τ²`, exactly when cohort 1's own noise is large.
   *Link to 129:* for a truncated normal `τ̂²` and small `z`, (a) gives `h = τ²/sd(τ̂²) > 0.84`, the border found there.
   *For practice* (S212, 20 cohorts, volumes over a factor 7): fit `τ²` on differences between cohorts, not on distances from the tariff. With one shared shock the excess of the first cohort was 0.06 `τ²` with differences and 0.71 `τ²` with distances (formula there: 0.35). At `τ² = 0.05` all 20 cohorts lost to the tariff, at `0.3` none (normal) or 16 (skewed); none lost to own experience. These counts are for the worlds visited.
   *Not covered:* `ẑ` fitted with cohort `j` included; own experience as benchmark when `R` depends on `ẑ`; shocks with unknown loadings.
   *Prior art* (`literature.md` §10ct, §10cv, §10cz): the criterion of (a) is known (against own experience, given the factor, also Morris & Lysy 2012, §3.3.1): Brown & Cohen (1974, Lemma 2.2) have it for normal data and two unbiased estimates of a common mean, and over the cohorts the tariff is one of them; see also Seshadri (1963), Shah (1964). *Corrected 2026-12-28:* "ours holds for any law" stood here as the difference; Efron & Morris (1973, Theorem 5 and Note 3) have it for any law too, against own experience, with a known mean and a factor fitted without the cohort (§10ee). Estimated forecast weights guarantee nothing in general (Claeskens et al. 2016). (b)–(e) and the counterexample were not found.
   <!-- novelty: N17 2026-12-23 -->
   **Lean:** `Moments/IndependentWeights.lean`: `Core.integral_sq_add_lin_sub` (the one identity behind all of it, any number of data values), `Core.integral_sq_add_mul_sub`, `Core.integral_sq_blend_sub_of_indep`. `Price/SafeFitFitted.lean`: (a) `FittedZ.mse_blend_sub_ref`, `FittedZ.mse_blend_le_ref_iff`, `FittedZ.mse_blend_le_ref_iff_mean`, `FittedZ.mse_blend_le_own_iff`; (b) `FittedZ.mse_blend_others`, `FittedZ.mse_blend_le_others`; (c) `FittedZ.mse_noise_seen_sub`, `FittedZ.mse_noise_seen_sub_le`; (d) `FittedZ.mse_level_seen_sub`; (e) `FittedZ.indepFun_of_contrast`; counterexamples `FittedZ.exists_shock_lt`, `FittedZ.exists_shock_gt`; Findings 133, 134 for weights fitted on other data `FittedZ.mse_lin_le_of_forall`.
   *Credit:* not found (register N17); known in part (Efron and Morris (1973), Theorem 5, for (a); Seshadri (1963), Morris and Lysy (2012)); closest work logged: Shah (1964), Dannenburg (1994), Claeskens, Magnus, Vasnev & Wang (2016), Greenshtein, Mantzura & Ritov (2019), Zhang, Ham & Jasin (2026).
136. **One cohort against the average with the model's own weights: `k̂ ≥ ¾k` is always enough, and below that only noisy cohorts can lose** (2026-12-22; S213; → 133, 134).
   **Claim** (in Lean, second moments only, working moments not taken from `y`; `notes/goal-safety.md`, S4). `K = L + V`, `K̂ = λL + νV`, `r = ν/λ = k̂/k`. `a`: weights of the average fitted with `K̂`; `d`: weights of the rule, same `K̂`.
   (a) *Exact, any covariance, design and target `ℓ`:* `ν(MSE(d) − MSE(a)) = (λ − 2ν)(d − a)ᵀℓ − (λ − ν)(dᵀLd − aᵀLa)`. The noise has dropped out: apart from `r` everything is read off the weights and the level pattern.
   (b) *Independent cohorts, one mean:* cohort `j` is no worse off than with that average **iff** `vⱼ(1 − 2r + 2(1 − r)H) ≤ τ² + ρ`. `H = Σ pᵢ²` over the working shares `pᵢ` of the *other* cohorts in their own average, `ρ = Σ pᵢ²(τ² + vᵢ)` its true variance.
   (c) *`k̂ ≥ ¾k` is enough* for every cohort, whatever the number of cohorts and the volumes, also with a shock shared equally whose size is misjudged. Over all portfolios `3/4` is exact (two cohorts). For `½k ≤ k̂` it is enough that `vⱼH ≤ τ²`: the cohort's `k` over its volume is at most the effective number `1/H` of other cohorts.
   **Counterexample, correlated noise** (in Lean). Two cohorts, `τ² = 1`, noise `[9, 11; 11, 14]`, right pattern, `k̂ = 2k`: cohort 1 has a larger MSE with the rule than with the average. That average has a negative weight; in the search (S213) losses for `k̂/k` in `[¾, 2]` were small without one (`10⁻⁴` relative), so there is no simple border.
   *Why.* With too small a `k̂` the average already gives a noisy cohort too much weight, and the rule adds more. The rule and the average put the same relative weights on the others.
   *Corrects:* the guess in the note that the rule and the average must weight the others alike for one condition per cohort to exist; (a) needs no such thing.
   *For practice:* when in doubt, round `k` up. The volume-weighted average (134 (c)) stays the better benchmark: there `k̂ ≥ k/2` is enough, correlated or not.
   *Prior art* (`literature.md` §10cv): searches of abstracts found simulations of a wrong variance ratio, no such condition.
   <!-- novelty: N18 2026-12-23 -->
   **Lean** (`Price/SafeFitAverage.lean`): (a) `Core.predMse_blup_sub_fitted_average`; (b) `Core.predMse_blup_le_fitted_average_iff`; (c) `Core.predMse_blup_le_fitted_average`, `Core.forall_predMse_blup_le_fitted_average_iff`, `Core.predMse_blup_le_fitted_average_of_conc`; counterexample `Core.lt_predMse_blup_fitted_average_of_corr`.
137. **Several level variances against the tariff: what counts is that they are misjudged alike, within a factor two of each other** (2026-12-22; S213; → 133, 134).
   **Claim** (in Lean, second moments only, working moments not taken from `y`; `notes/goal-safety.md`, S4). Known tariff, `K = L + V`, rule on `K̂ = L̂ + V̂`, `K̂c = ℓ̂`.
   (a) *One target:* no worse than the tariff if `cᵀKc ≤ 2σ cᵀK̂c` and `cᵀℓ ≥ σ cᵀℓ̂` for some `σ`. This replaces `ℓ̂ = λℓ` (`σ = 1/λ`); on top of the true GLS average too.
   (b) *Models, `V̂` independent, true noise of any shape with `V ⪯ 2σV̂`:* if every level variance, true over working, lies in `[σ, 2σ]`, the rule is never worse than the tariff for every total with weights `≥ 0` in *groups*; for every single cell in *crossed* tables, balanced or not; for next year's shock in the *Kalman* model with persistence `≥ 0` (start and each year's drift separately).
   (c) *Every target at once, `L̂ ≻ 0`:* **iff** `cᵀVc ≤ cᵀLc + 2cᵀLL̂⁻¹V̂c` for every `c`.
   *Sharp in the direction of an overstated group share:* for a cohort without data beside one neighbour, 134's iff `φ̂ ≤ 2φ` tends to exactly this factor two as the working group variance tends to 0 (by hand).
   **Counterexamples** (in Lean).
   *An order between the level matrices is not enough, not even for one cohort:* true levels `diag(3/2, 96)`, working `[1, 2; 2, 64]`, noise `100·I` right: `L̂ ⪯ L ⪯ 2L̂`, yet cohort 1 loses, because the model invents a correlation.
   *Each variance within two of the truth, independent noise, is not safe in the sum* (**refutes the lead from S2**): own variance 1 for a true 2, shared variance 1 for a true 1/2, one cohort with noise 1 and a hundred with 999. The summed error exceeds the tariff's. The search had 2 to 4 cohorts; the loss needs many small ones that lean on one large.
   *Confirms the other lead* (each variance right or overstated by at most two: no single cohort loses): `σ = 1/2` in (b), for the models named there.
   *Why.* In (b) every layer of the working model adds to the rule's covariance with the target. For crossed tables that is a maximum principle: single weights may be negative, the sum over the cell's own row and own column is not.
   *Outside (b), S213:* a combination with weights of both signs can lose (groups); so can a single cohort when the average is estimated, slightly against the volume-weighted average, more against the true GLS one. A total in a crossed table never lost in the search; proved for two factors, false for three: Finding 159.
   *For practice:* a group or drift variance need not be right, but do not overstate the group's share by more than a factor two relative to the cohorts' own variance; small cohorts beside one large pay for it.
   *Prior art* (`literature.md` §10cv): none of it was found (a search mostly of abstracts). Tamaschke, Trenkler & Wei (1997) have the counterpart of (c) with own experience as benchmark and the noise right; exchanging levels and noise there gives (c) only when the level pattern is right.
   <!-- novelty: N19 2026-12-23 -->
   **Lean** (`Price/SafeFitLayers.lean`): (a) `Core.predMse_le_of_cov`, `Core.predMse_add_residK_le_of_cov`; (b) `Model.predMse_blup_groups_le_tariff`, `Crossed.predMse_blup_crossed_le_tariff` (since 2026-12-24 in `Price/CrossedTotals.lean`, with `Crossed.layer_max`), `Kalman.predMse_le_mean_of_layers`; (c) `Core.forall_predMse_level_le_iff`; counterexamples `Core.lt_predMse_of_level_order`, `Core.lt_sumMse_two_levels`.
138. **A tariff fitted on the same data makes Bühlmann–Straub's `τ̂²` too low, by an exact amount; the leverage correction repairs it** (2026-12-23; S214, H1; → 55, 139).
   **Claim** (in Lean, first and second moments only). Entities `i = 1..n`, volumes `wᵢ`, `W = Σwᵢ`, means `Xβ` (`q` tariff parameters, full rank), covariance `τ²I + σ² diag(1/wᵢ)`; tariff fitted by least squares in `w` on the same data, leverages `hᵢ`, residual sum of squares `SS`, any unbiased `σ̂²`.
   (a) `E SS = τ² Σ wᵢ(1 − hᵢ) + σ²(n − q)`, so `(SS − (n − q)σ̂²)/Σ wᵢ(1 − hᵢ)` is unbiased when `q < n`. For any other covariance `C` (correlated noise): `E SS = Σ RᵢₖCᵢₖ`, `R` the residual maker.
   (b) *Exact bias of Bühlmann–Straub on the residuals, constant in the tariff:* `−(τ²(Σwᵢhᵢ − Σwᵢ²/W) + (q − 1)σ²)/(W − Σwᵢ²/W)`. Equal volumes `v`, **any** design: `E τ̂² = (τ²(n − q) − (σ²/v)(q − 1))/(n − 1)`; S214's one-way formula is a case, and the one-way layout is not needed.
   (c) *Sign:* then `hᵢ ≥ wᵢ/W`, so the bias is never positive, and it is negative as soon as `q ≥ 2` and `σ² > 0`. With `q = 1` it is zero: ordinary Bühlmann–Straub.
   **The extra hypothesis, with a counterexample** (in Lean). "Biased low" needs the constant in the tariff (a base level). Without it: two entities, volumes `9, 1`, tariff `β·(1, 3)`: `E τ̂² = (20τ² − σ²)/9`, too *high* whenever `σ² < 11τ²`.
   *Why.* The tariff parameters absorb part of the levels, and more of it the larger the entity is in its class; Bühlmann–Straub only accounts for one fitted mean.
   *Not covered:* log-link ratios (they divide by the random fitted level: only approximately unbiased, S214), truncation at zero, the variance of the corrected estimator (S214: noisier with 1–2 entities per cell).
   *Prior art:* (a) is **Sundt (1987a, §3.3)**, for exactly this problem: car models with a regression on technical data, the residual sum of squares after a fit in the volumes, the same constant. Read 2026-12-28; until then this entry said "not found" for (a) as a credibility result. (b) is one line from his (3.10), (c) from `hᵢ ≥ wᵢ/W`; he states neither. In general (a) is Henderson's method III (fitting constants; Prasad & Rao 1990 for area means) and a case of `Core.henderson_unbiased`'s forms. Ohlsson & Johansson (2004) and Ohlsson (2008, read in full, §10ee) note that their `τ̂²` is not unbiased after the fit, without sign or size. So (b) and (c) are a short step (`literature.md` §10cu, §10ee); the counterexample without a base level was not looked for.
   <!-- novelty: N81 2026-12-28 -->
   **Lean** (`Fitting/TariffTau2.lean`): (a) `TariffTau2.unbiasedMean_resSS`, `TariffTau2.unbiasedMean_resSS_level`, `TariffTau2.integral_tau2Lev`; (b) `TariffTau2.integral_tau2BS_resid`, `TariffTau2.integral_tau2BS_resid_equal`; (c) `TariffTau2.div_le_leverage`, `TariffTau2.integral_tau2BS_resid_le`, `TariffTau2.integral_tau2BS_resid_lt`; counterexample `TariffTau2.integral_tau2BS_resid_noConst`.
   *Credit:* short step (Sundt 1987a; register N81): the correction (a) is his, bias and sign (b), (c) follow in a line or two; also logged: Ohlsson & Johansson (2004), Ohlsson (2008), Ohlsson & Johansson (2010).
139. **The loop between a Poisson GLM and credibility solves one negative binomial GLM** (2026-12-23; S214, H2; → 55, 138).
   **Claim** (in Lean; the score equations as such, no law for the data). Log-link tariff `m = exp(Xβ)`, rates `y`, volumes `w > 0`, `κ = σ²/τ² > 0` held fixed, `z = wm/(wm + κ)`. The loop (Ohlsson & Johansson 2004): GLM with offset `log U`, then `U = z·y/m + 1 − z`.
   (a) `y − mU = (1 − z)(y − m)` entity by entity. So `β` is a fixed point **iff** it solves the GLM without offset in the weights `w(1 − z)`, `z` at `β` itself; equivalently, **iff** in every tariff class the ratios `y/m` average to one in the credibility weights `z`.
   (b) `y ≥ 0`, `X` of full rank: **at most one** fixed point.
   (c) `y ≥ 0`: the fixed points are **exactly the maximizers** of `Σ wᵢyᵢ(Xβ)ᵢ − (wᵢyᵢ + κ) log(wᵢmᵢ + κ)`, a concave function of `β`: the negative binomial log-likelihood with shape `κ` for the counts `wᵢyᵢ`.
   (d) There is a fixed point **iff** no direction `d ≠ 0` of the tariff has `Xd ≤ 0` with `y = 0` wherever `Xd < 0`. One parameter per class: iff every class has a claim.
   *Beyond H2:* the hypothesis was (a). It holds for every `κ`, design and data; (b)–(d) answer the questions of existence and uniqueness it left open.
   *Why.* With gamma levels the credibility step is the E step and the offset GLM the M step of an EM algorithm for the negative binomial model (by hand; checked numerically: that log-likelihood never fell in 400 rounds). An EM algorithm is slow where credibility is high, which fits S214's hundreds of rounds with uneven volumes.
   *For practice:* with `κ` given **and one row per entity** (its periods added up, all in one class), do not loop: fit one negative binomial GLM with shape `κ`, then credibility once.
   *Corrected 2026-12-28 (S258):* the condition on the rows was missing here, in the handbook, the paper and the blueprint. The theorem has one row per entity and stands. For an entity with rows in several classes the loop solves the likelihood of a *shared* gamma level, `Σⱼ [Σₜ Nⱼₜ log mⱼₜ − (Yⱼ + κ) log(Mⱼ + κ)]` (by hand), not a negative binomial GLM on the rows: on the Swedish bus data the latter's tariff is 0.67 to 2.4 times the loop's. Finding 160 covers such entities.
   Convergence: Finding 160. *Not covered:* `κ` re-estimated in each round (what the published loop does; its degenerate solutions, S214). `p ≠ 1`: Finding 151.
   *Prior art:* the Poisson–gamma mixture, its EM algorithm and the link to credibility are standard (McLachlan 1997; Nelder & Verrall 1997); Gning & Pierre-Loti-Viaud (2013, Lemma 2, read) have, for counts with equal exposure and a fixed shape, that this likelihood is strictly concave and has a maximum if and only if the condition of (d) holds, in dual form: so (b) and (d) are known for the negative binomial fit, and also for the shared level of an entity with several rows (`literature.md` §10ef). They also give a sufficient condition with the shape estimated. Not there: the loop, (a), unequal volumes, rates that are not counts. That the published actuarial loop is this fit was not found stated, nor in Ohlsson (2008), read in full (§10ee). The linear counterpart (subtract the entity BLUPs, refit by least squares: the full model's BLUE) is in Piepho, Williams & Ogutu (2013, (17)–(19)), §10ei.
   <!-- novelty: N21 2026-12-28d -->
   **Lean** (`Core/TariffLoop.lean`): (a) `TariffLoop.sub_mul_level`, `TariffLoop.loopFixed_iff_weights`, `TariffLoop.loopFixed_iff_cred`; (b) `TariffLoop.loopFixed_unique`; (c) `TariffLoop.loopFixed_iff_isMax`; (d) `TariffLoop.exists_loopFixed_iff`, `TariffLoop.exists_loopFixed_oneWay_iff`.
   *Credit:* not found (register N21); closest work logged: Nelder & Verrall (1997), Ohlsson & Johansson (2004), Ohlsson (2008), Ohlsson & Johansson (2010); (b), (d) a short step from Gning & Pierre-Loti-Viaud (2011), Gning & Pierre-Loti-Viaud (2013); the linear counterpart: Piepho, Williams & Ogutu (2013).
140. **Correlated noise carries over to the ratios to a tariff, but weaker between entities** (2026-12-23; a gap in the paper's section on ratios; → S214).
   **Claim** (in Lean, distribution layer: conditional second moments under a power variance function). Known tariff values `m, m'`, levels `U, U' ≥ 0` with any joint law, `Var(X | U) = φ(mU)ᵖ/w`, conditional correlation `ρ` between the two cells. Then
   `cov(X/m, X'/m') = cov(U, U') + ρφ E[(UU')^(p/2)]/√(w̃w̃')`, `w̃ = w m^(2 − p)`.
   So the ratios are cells of the core with correlated noise, and with levels of one law their noise correlation is `ρ·E[(UU')^(p/2)]/E[Uᵖ]`: at most `ρ` (Cauchy–Schwarz), `ρ` itself when the two cells share the level (one entity, two periods).
   *Size* (by hand): independent levels with mean one give `(E U^(p/2))²/E Uᵖ`; for `p = 2` that is `1/(1 + τ²)`, so `0.8ρ` at `τ² = 0.25`. The same constant for every pair of entities.
   *For practice:* the paper's sentence holds, but the correlation to use between cohorts is that of the ratios, which is what `ρ̂` fitted on ratios estimates.
   *Not covered:* a tariff fitted on the same data (138).
   **Lean** (`Distribution/RatioUnits.lean`): `RatioUnits.covariance_ratio`, `RatioUnits.covariance_ratio_powerVariance`, `RatioUnits.sq_integral_rpow_mul_le`; the law of total covariance `VarianceFunction.covariance_compProd`.
141. **What a wrong `k` costs: the square of the relative error in a weight, for every portfolio** (2026-12-23; S219–S224; proofs in `paper/journal/a10/article.tex`, retired as an article; explained in the paper §5, seven portfolios in §9; handbook `res:shareLost`, `res:rangeK`; → 133, 134).
   **Claim** ((a), (b), (d) in Lean, see the last paragraph; (c), (e) by hand; second moments only; for targets that `k̂` affects at all). `Cov = τ²G + σ²D`, patterns `G, D ≻ 0` known, any design `X`, `r = k̂/k`. Share lost `=` (error of the rule − error of the best) / (error of the simple rate − error of the best).
   (a) *One cohort is enough:* own experience (`r = 0`), the best rule (`r = 1`) and the fit weighted by the noise alone (`r = ∞`; the volume-weighted average for independent cohorts and one mean) lie on one path, and for every target the error at `r` is `ρ + Σ ωᵢ e(dᵢ, r)`, `e(d, r) = (d + r²d²)/(1 + rd)²`, with `dᵢ > 0`, `ωᵢ, ρ ≥ 0` free of `r`. `e` is the error of one cohort with known mean and factor `1/(1 + d)`.
   (b) *Share lost:* a weighted mean over `i` of `(1 − ẑᵢ/zᵢ)²` against the average and of `(1 − (1 − ẑᵢ)/(1 − zᵢ))²` against own experience. Less than `(1/r − 1)²` and `(r − 1)²`; best possible over portfolios. Against the best rule at most `(r − 1)²/(4r)` (Mahler's bound, now for every target). The error falls in `k̂` up to `k` and rises after.
   (c) *Only `k ∈ [k₁, k₂]` known:* worst bound smallest at the arithmetic mean (average), harmonic mean (own experience), geometric mean (both). One choice safe against both in every portfolio iff `k₂ ≤ 4k₁`; for one cohort of given volume iff its two extreme factors differ by at most 1/2, which holds for all volumes iff `k₂ ≤ 9k₁`.
   (d) *Any wrong covariance:* noise right (own experience) or levels right (known tariff), every contrast's working variance right up to a relative error `ε`: share lost at most `ε²`, attained. **Fails** for an estimated average with a wrong noise pattern: noise `(1, 2, 3)`, worked with `(3, 1, 1)`.
   (e) *The plain volume-weighted average when noise is shared* (one unknown mean; found by the checkers in round 2, 2026-12-23: the first draft called the average of (a) volume-weighted also then). The average in (a)–(c) has weights `∝ D⁻¹1`. It is the volume-weighted one iff every cohort's noise has the same covariance with the volume-weighted average's. **Otherwise no `k̂ ≠ k` is safe against the plain average for every target:** the matrix of the best rule is invertible, so some target's best rule *is* the plain average. Example: ten equal cohorts, 40 % of the noise of five shared, `τ² = σ²/w`: for the mean of the five the plain average has error 0.280, the rule 0.279 with the right `k`, 0.290 with `2k`. Still true: the error is at most `(r + 1)²/(4r)` times the plain average's (an eighth more for a factor two), differences between cohorts are safe, own experience is untouched.
   *Size:* at `z = 1/2` a factor two costs 11 %, a factor four 36 %. The large shares all stand against the simple rate that is already nearly right. In portfolios of few cohorts the formula at a cohort's own factor is rough (up to 9 points off with 20 cohorts, 15 with 10, 33 with 3).
   *Prior art* (`literature.md` §10cz): one cohort with a known mean is Mahler (1986) and Meyers (1985). Not found: (a), the average side of (b) with an estimated average, (c). *Corrected 2026-12-23* (§10da): the family of rules is Farebrother (1984, (7)), the canonical coordinates are Reich & Hodges (2008), and Farebrother's exact error differences to both ends give (a) and (b) after averaging over the levels; so (a) and (b) are short steps from print, and only their statement as a share lost was not found.
   <!-- novelty: N22 2026-12-23b -->
   *For practice:* give the range of `k` (bootstrap, leave one out), turn it into factors, square the relative error. Real data: S220, S223. The range from resampling is too narrow with few cohorts (S225: 87 % instead of 95 % with 20, `k` below it when it misses).
   *In Lean since 2026-12-23* (`Price/WrongK.lean`): (a), (b) and (d), any `L ⪰ 0`, so also cells of several years per cohort, and `k̂ = ∞` (`τ̂² = 0`) against the average; `V ≻ 0`, `X` of full column rank. For singular `L` the mixture is in factors `zᵢ ∈ [0, 1)`; the form with `dᵢ` in (a) and the weighted mean in (b) need `L ≻ 0`. Targets `wᵀθ` for levels in the data (the average side of the share bound: any target); each constant is best possible for every design that leaves a contrast. "Strictly less" needs `k̂ ≠ k` and a best rule that differs from the simple rate, against the average also `L ≻ 0`. New there: outside the factor two the error is at most `1/(4r(1 − r))` times the average's (`r = k̂/k < 1/2`) and `r²/(4(r − 1))` times own experience's (`r > 2`), best possible (`Core.predMse_blup_le_mul_average`, `Core.predMse_blup_le_mul_own`; S219 had them for one risk). Still by hand: (c), (e).
   *Credit:* short step (register N22); closest work logged: Neuhaus (1989), Bühlmann and Bühlmann (1999), Mahler and Dean (2001), Bell (2008), Harville & Fenech (1985).
142. **`k` fitted on the same data, the cohort itself included: exact for normal data** (2026-12-23; S222, S224; proof in `paper/journal/a10/article.tex`, Theorem 4.1, and `paper/journal/a2/article.tex`, Theorem 6.3; paper §5; handbook `res:sameData`; → 135, 129, 141).
   **Claim** (*by hand*, not in Lean; normal levels and noise). `k̂` any function of the squares of the canonical contrasts `ηᵢ` of 141 and of variables independent of the levels and the cohort means' noise. Then the share lost is the weighted mean of `E[ζᵢ²(1 − ẑᵢ/zᵢ)²]`, respectively `E[ζᵢ²(1 − (1 − ẑᵢ)/(1 − zᵢ))²]`, `ζᵢ = ηᵢ/sd`, with 141's weights: no cross terms, because every sign of `ηᵢ` is equally likely.
   *Covered:* Bühlmann–Straub's estimators (volume-weighted sum, truncated; independent cohorts, uncorrelated levels), ML and REML, iterated weights, all with known patterns and an independent within sum of squares; the unweighted sum only if the levels are uncorrelated. *Not covered:* other weights, robust fits, unweighted cross-validation, a fitted correlation table.
   This answers the case left open in 135. *First order:* `(1 − z)²V` and `z²V`, `V` the relative mean squared error of `1/k̂`; for normal data and an unbiased `τ̂²` made from the contrasts, `σ²` known, `V ≥ 2/Σzᵢ²` (Fisher information, known).
   *Size:* 20 equal cohorts, five years, `z = 1/2`: 12 % (6 cohorts 27 %). Balanced case known: Kackar & Harville (1984), Peixoto & Harville (1986).
   *Prior art, corrected 2026-12-28:* a **short step**, no longer "not found". For each uncorrelated contrast the formula is Lemma 2 of Efron & Morris (1973; read in full, §10ee): unequal variances, any factor that is a function of the squares, the own square with three degrees of freedom. Ours is the sum over contrasts for one cohort, the noise scale fitted beside it, and the average as the second yardstick.
   *Credit:* short step (Efron and Morris (1973), Lemma 2; register N23); balanced case known (Kackar and Harville (1984), Peixoto and Harville (1986)); closest work logged: Candel (2004).
   <!-- novelty: N23 2026-12-29 -->
   **Against us** (S222): with skewed noise the largest cohort can lose more than the formula against its own experience (101 against 67 %). The smallest one can too, with skewed levels (up to twice). S221 (*post hoc*): on real portfolios `V` is, by a rough jackknife, a median four times its normal value. S222 had even volumes over the years only: with volume concentrated in one year, heavy-tailed noise can raise the price (39).
   *A bound* (by hand, `paper/journal/a10/claims.md` A.4): `σ²` known, `τ̂²` unbiased and quadratic, truncated at 0: share lost at most `(1 + 4s)` times the relative variance of `τ̂²`, `s ≤ 1` the largest share of one contrast in that variance. The constant is best possible and not attained.
143. **Which fits are immune to a common year effect** (2026-12-23; roadmap §2i item 1, S144; `Fitting/YearShift.lean`, `Fitting/YearShiftOneRho.lean`; → 64, 94, 124, 49).
   *Setting:* `eₜ` is added to every cohort in year `t`; no law for it. Unless said otherwise volumes `wⱼₜ = vⱼuₜ`: every cohort has the same share of its volume in each year ("same year profile").
   **Claim** (Lean). (a) *The table:* the effect changes eq. (39)'s pair table by `β1ᵀ + 1βᵀ`, exactly (`sigRhoHat_addYear`). A linear function `Σ CᵢⱼSᵢⱼ` of the table is immune iff every row plus column of `C` sums to zero (`forall_shift_iff`).
   (b) *Immune:* `τ̂²` of eq. (39) (`tauHat_addYear`), one-step MINQUE on that table (`minqueTau_shift`), and `σ̂²_c`, the residual variance after removing each year's volume-weighted mean, `(J − 1)(T − 1)` degrees of freedom (`contrastVar_addYear`, `contrastVar_eq_centred`). **Eq. (39)'s `τ̂²` is Bühlmann–Straub's formula with `σ̂²_c`** in place of `σ̂²`, for any volumes and histories (`tauHat_eq_contrastVar`).
   (c) *Differences yes, levels no:* on the full pair table the best predictor of a difference between cohorts does not move (`blup_shift_sub`); a rate's own weights move linearly in the size of the effect unless `β` is constant (`blup_shift`, `blup_shift_eq_iff`). A constant covariance `c` leaves `b` and `z` unchanged and costs every blend exactly `c` (`bestZ_add_const`, `errVar_add_const`): the hand-derived part of S144, for every `K ≻ 0`. One pooled variance and one pooled covariance (equal volumes) turn every effect into that case (`pooledTable_shift`).
   (d) *Bühlmann–Straub gives up:* its `σ̂²` books the effect as noise, `τ̂² → −∞` as the effect grows, so after truncation everyone gets the average (`tauHatBS_addYear_tendsto`).
   (e) *One `ρ̂` with own variances breaks down:* `Σ|bₖ| → ∞` with the size of the effect, for any fitted `τ̂² ∈ (0, M]`, whenever the effect's covariance with the data differs between two cohorts (`tendsto_sum_abs_glsWeight_oneRho`). By hand: the true error of the fitted portfolio mean is then unbounded too, as `bᵀKb ≥ λ_min‖b‖²`.
   (f) *Effect in proportion to the level* (`K + κmmᵀ`): the difference the best weights give to the true levels is divided by `1 + κq`, `q > 0` unless all levels are equal (`dotProduct_blup_loading`). So a correct model with such a loading erases the differences between levels when `κ` is large. Dividing each year by its index removes a common factor exactly (`div_yearIndex_mul`).
   (g) *Limits:* two cohorts' own averages keep their difference under every year effect iff their year profiles agree (`muHat_addYear_iff`); otherwise the effect is in the averages and only a mean per year in the model removes it (Finding 124). Centred data determine the noise table up to `u1ᵀ + 1uᵀ`, no more and no less (`removed_cov_eq_iff`), which is all that differences need.
   *Size* (one normal world, 4000 draws, `notes/year_effect_immune.js`; an illustration, not a ranking): `σ̂²_c` costs 0.4 % of the error of the differences with no effect; with a large one plain Bühlmann–Straub has 2.6 times the error and the `σ̂²_c` version does not move.
   *Not covered:* the app's corrBS shrinks the variances toward a common one. In one check on it with volumes in proportion, `b` levelled off instead of growing and `τ̂²` went to 0; with equal volumes it was immune once `ρ̂` was above its cut at 0 (numerical, one portfolio each). (e) does not say that MINQUE's `τ̂²` on the one-`ρ̂` table stays bounded.
   *Prior art* (`literature.md` §10db): that predicted differences do not see `u1ᵀ + 1uᵀ` is known in genetics (Strandén & Christensen 2011). Not found in the abstracts searched: the link between eq. (39) and a year-centred Bühlmann–Straub, (d), (e).
   *For practice (corrected 2026-12-26, S245):* this line said "on raw data with a year effect use Bühlmann–Straub with `σ̂²` from year-centred residuals". That was advice from the theorem and one simulated world, not tested on data. On the raw crop data (now `BSy/1`, opt-in) it did **not** predict better than plain Bühlmann–Straub (error of relativities 103.8 against 99.8, pool = 100, difference 4.0 ± 2.6, 5 fit years; 0.0 ± 0.8 with 23) and did not beat the pool by 2 SE, though it cut `τ̂²` to 0 far less often. The volumes there are not in proportion, so (b) does not apply as proved; one data set, used before. What stands: if the effect is a common shift and the volumes are in proportion, `σ̂²` and `τ̂²` do not move; the price without an effect is one cohort's degrees of freedom out of `J`.
   *Credit:* not assessed. Closest work logged: Strandén & Christensen (2011).
144. **The error a fitted rate states about itself is too small on average** (2026-12-23; S18, S20, S22, S25; `Price/StatedError.lean`; → 133, 126).
   *Setting:* any design, target and law. The stated error is the mean squared error computed as if the estimated moments `K̂, ℓ̂, v̂` were true. `d*` the best weights, `d̂` the fitted, `Δ = d̂ − d*`, `A` the best rule's error, `B` what the fit adds.
   **Claim** (Lean). (a) If `d̂` minimises the working error over a fixed class of rules and the working moments do not overstate `d*`'s error on average, the mean stated error is at most the error of the class's best rule (`Core.integral_stated_le`, `integral_stated_le_floor`). (b) With unbiased moments and `K̂ ≻ 0` in almost every data set the shortfall is exactly `E ΔᵀK̂Δ` (`integral_stated_add_shortfall`). (c) True minus stated is exactly `E B² + 2E[AB] + E ΔᵀK̂Δ` (`Target.integral_sq_plugIn_sub_stated`): the price `E B²` plus a second term, about the same size when `d̂` hardly depends on the data it multiplies (heuristic, not proved; the `2g₃` of Prasad & Rao). So the stated error is too small on average unless `2E[AB] < −E B²`; it is not below that for jointly normal data and target and an invariant fit.
   *Where it fails:* a `τ̂²` truncated at zero is overstated on average: with no level differences and a known mean the best error is 0 and the stated one positive. A blend whose *average* is refitted on `K̂` is not a fixed class: three cohorts, target cohort 1, `τ² = 0.917` known, noise table `[[.220, .729, .284], [.729, 2.947, .481], [.284, .481, 1.032]]` or `[[.172, .063, .452], [.063, .084, .272], [.452, .272, 2.231]]` with probability ½ each: mean stated error 0.1905, best blend 0.1766 (exact fractions, not in Lean; found by the reviewer, *post hoc*). Untruncated moments can make `K̂` indefinite with unequal volumes.
   *Prior art* (`literature.md` §10dc): (a) is known, without a distribution, for the best linear unbiased predictor (Zimmerman & Cressie 1992, Theorem 3.2, after Eaton 1985; read) and for minimum-variance portfolios (Basak, Jagannathan & Ma 2004, abstract). For normal data, an unbiased complete sufficient fit and a covariance linear in its parameters, true minus stated is exactly twice the price (their Theorem 3.4, after Harville & Jeske 1992), so the "about the same size" above is a theorem there; `2g₃` in general is Prasad & Rao's (1990) approximation. For fitted *coefficients*, normal data and REML, Kenward & Roger (1997, eq. (3) to (5); read in part, §10eb) add the same term twice, by Taylor expansion. The exact identity without a distribution was not found (`literature.md` §10dd; corrected 2026-12-24: this entry first gave the inequality as spatial, from the abstract).
   <!-- novelty: N28 2026-12-24 -->
   *For practice:* a stated error from fitted moments needs a second term beside the price of fitting; about the same again (heuristic).
   *In our package (2026-12-24, read in the code):* the jackknife error has both terms; its `naive` part and `premium()` without a level error are plug-in (`studies/ENGINE.md`).
   *Measured (2026-12-24, post hoc, `msep.out.txt`, the fits of that time):* the jackknife's bias correction was 0.1–1.2 times its `g₃`, median 0.5 over 27 worlds. Both are jackknife estimates and its `g₃` is too large at `T = 5` (S22), so this does not measure the true second term or test the heuristic. Which errors of the engine add it: `studies/ENGINE.md`, "Every stated error, and how often the price is in it".
145. **A precision-weighted `τ̂²` is higher on estimated than on true noise variances** (2026-12-23; S100, roadmap §2i item 6; `Fitting/PrecisionTau2.lean`).
   **Claim** (Lean). Fay–Herriot's (Paule–Mandel's) `τ̂²`: the smallest `t ≥ 0` at which the weighted spread `yᵀR(t)y` is down to `n − q`. The spread is a maximum of functions linear in the noise table, so it is convex in `(t, N)` jointly. For every data set, design and level pattern and every unbiased `N̂`: `E τ̂²(N̂) ≥ τ̂²(N)`, truncation included (`Core.le_integral_tau2`); the spread itself exceeds the one on `N` by exactly `E (R̂y − Ry)ᵀK̂(R̂y − Ry)`; at the true `τ²` its mean is at least `n − q` for `N̂` independent of `y` (`card_sub_le_integral_quad_residK`).
   *Limits:* the comparison is with the same estimator on the true `N`, not with `τ²`. `N̂` must be unbiased given `y`: normal noise, or variances from other data, and `N̂ ≻ 0` (no cohort without claims).
   **Against us** (simulated by the reviewer, 20,000 draws, cells alternating between two variances, `T = 5`): with skewed claims and variances from the same cells the sign reverses at small `τ²`: lognormal, `τ² = 0`: −0.111 ± 0.005 at `J = 8`, −0.086 at `J = 20`; gamma −0.046 ± 0.001; normal +0.037. At `τ² = 0.5` positive or within noise.
   A `τ̂²` linear in the variances (Bühlmann–Straub) has no such bias before truncation. *Prior art:* only that the spread falls, convexly, in `τ²` (DerSimonian & Kacker 2007, read; §10dd).
   <!-- novelty: N29 2026-12-24 -->
146. **When a tariff column is worth its price: one border for every cohort** (2026-12-23; S62, S197, parts of S59, S196, S199; `Core/ColumnWorth.lean`).
   **Claim** (Lean). Extra columns `A` with coefficients `γ`; both rules are best linear unbiased for their design, same known `K`. For any target, `h` = what the small rule misses of its columns: error without minus error with is `(hᵀγ)² − hᵀ(Var γ̂)h` (`Target.mse_drop_sub_mse_keep`), `Var γ̂ = (AᵀRA)⁻¹`. One column, any target it touches (`h ≠ 0`): leave it out iff `γ² ≤ Var γ̂`, whatever the volume, credibility or year of the target. Several: safe to leave out for every target iff `γᵀ(Var γ̂)⁻¹γ ≤ 1`.
   `γ̂² − 2 Var γ̂` is unbiased for the worth, so its sign changes at `√2` standard errors, not two. This is not a theorem about a rule that *selects* by that border.
   *On fitted moments (2026-12-27, reasoned, not in Lean and not measured):* the rule needs `Var γ̂`, and its plug-in value is too small on average for unbiased moments with `K̂ ≻ 0` (144 (a), target the coefficient). For normal data and a translation-invariant fit `E γ̂²` is not below its known-moment value, so the plug-in rule then keeps a column too often. A truncated `τ̂²` can turn the first part round (144). Candidate repair, not tried: Kenward & Roger's (1997) adjusted variance (`literature.md` §10eb).
   *Not covered:* a `τ̂²` refitted without the column takes up part of it. *Prior art:* for estimation with fixed effects, one column and every linear combination: Magnus (1999, Theorem 2.1; read), who credits Toro-Vizcarrondo & Wallace (1968, not read); the version with credibility is a short corollary.
   *Credit:* short step (register N30); closest work logged: Wallace (1972).
   <!-- novelty: N30 2026-12-24 -->
147. **Average two rates or choose one** (2026-12-23; S50, S57, S58, S72, S74, S76, S77, S84, S101, S103, S227–S229; `Selection/ChooseOrAverage.lean`; → 153).
   **Claim** (Lean), `M₀`, `M₁` the errors, `S` the mean squared difference of the two rates (it contains no unknown level). (a) The plain average is no worse than both iff `|M₀ − M₁| ≤ S/2`. (b) Its excess over the better one is `|M₀ − M₁|/2 − S/4`, the smallest worst case of any fixed mix when the order is unknown. (c) Any data-driven choice has `√M ≤ √M₀ + √S`, and `|√M₀ − √M₁| ≤ √S`.
   **What it does not say** (the first draft did; corrected in review): that two close fits should be averaged because they are close. For nearby fits `M₁ − M₀` is of first order in their distance and `S` of second, so the condition usually *fails* unless both are near the best rule. The studies listed are not settled as rankings: the theorem says what their three numbers must satisfy.
   *Prior art:* known: Krogh & Vedelsby (1995); the border itself in Singh (2026, preprint; only the abstract and a machine extract seen). *Corrected 2026-12-30:* Bates & Granger (1969) was also named here as known; read in full, it has the variance of a weighted pair and the best weight, not the border for the plain average, which is one line from that variance (§10fg).
   *Credit:* short step (register N31); closest work logged: Barnhard (2026).
   <!-- novelty: N31 2026-12-24 -->
148. **A truly zero covariance parameter never pays against the best fit without it** (2026-12-23; S5, S6, S10, S16, S32, S54; `Fitting/SuperfluousParameters.lean`; → 111).
   **Claim** (Lean). `K` linear in its parameters; the richer model adds patterns that are truly zero. For every table of sensitivities (every target), design and volumes in which the parameters can be told apart, every unbiased invariant quadratic fit of the richer model has at least the first-order price of the best quadratic fit (MINQUE at the true `K`) of the smaller one. Needs zero fourth cumulants.
   **Against us** (reviewer, exact computation in 400 random unbalanced one-way designs): with volume-weighted variance components as the small fit, the richer model fitted by MINQUE was *cheaper* in 33 %, up to 2.65 times. Example: `J = 4`, `T = 3`, volumes 20, 20, 1, 1, `σ² = τ² = 1`: 0.0760 against 0.0537. So "few parameters beat many" is a statement about best fits. Not covered: damped, shrunken or truncated fits of the rich model, a small model that is wrong, higher orders.
   <!-- novelty: N32 2026-12-24 -->
149. **The best damping of the covariance table need not be the best for the rates, and the table's error cannot tell** (2026-12-23; S3, S11, S12, S39, S40; `Fitting/DampingTarget.lean`; → 132).
   **Claim** (Lean). Rates see the fitted moments only up to a common factor (`Core.blup_smul_smul`), the table's loss sees it. Two cohorts, noise covariance ½ estimated as ¼ or ¾, target one cohort's level: if the whole table shares the error, every `θ ≠ 1` in `[0, 2]` is worse than `θ = 1`; if the variances are known, `θ = 4/5` (the table's best) beats `θ = 1` (`Damping.no_theta_from_table_loss`). The covariances have the same signal and error variance in both, so **no rule that uses only their mean squared error is right for the rates in both**.
   *Limits:* the common factor is an idealized case (`k` and the correlations known, the scale not). In the second world the rate's best `θ` is about 0.74 (numerical).
150. **No fixed strength of shrinking a noise variance is safe** (2026-12-23; S229, S92, S57, S228, roadmap §2i item 2; `Price/NoiseShrink.lean`; → 51, 95; what is safe: 155).
   **Claim** (Lean), one cohort, known mean and `τ²`; a plugged-in variance `s` costs `(τ² + v)(z(s) − z(v))²`. Shrinking to a pooled variance that is *exactly* right never hurts, in no data set. But for every weight `W < 1` on the own estimate, every `C` and every `κ` there are a cohort and a pooled variance such that shrinking costs on average more than `C` times what the own estimate costs, for every law of the own estimate with relative mean squared error at most `κ` (`NoiseMisstated.exists_integral_price_lt_shrink`). The loss in absolute terms is bounded by `τ² + v`.
   *Limits:* an existence result with an extreme portfolio (pool much noisier than a cohort with `z` near one). It says that a safe weight must look at the spread of the variances, not how much spread is needed. With skewed claims `v̂` and the cohort's mean are dependent, and `E price(v̂)` is not the excess error.
   *Credit:* not found (register N32); closest work logged: Wen & Liu (2026).
   <!-- novelty: N32 2026-12-24 -->
151. **The loop "GLM with offset, then credibility" underprices when the GLM is Tweedie or gamma** (2026-12-23; S214 H3; `Core/TariffLoopPower.lean`, `Core/TariffLoopUnique.lean`; → 139).
   *Setting:* the loop as stated for `1 ≤ p ≤ 2` by Ohlsson & Johansson (2006); their 2004 paper has `p = 1` only. Any factor `z ∈ [0, 1]` per entity, re-estimated or not; any data.
   **Claim** (Lean). (a) At a fixed point, in any tariff direction constant within entities (values `cⱼ ≥ 0`; `y ≥ 0`), claims minus premium in the GLM's weights is `Σ cⱼVⱼ(1 − zⱼ)(Rⱼ − 1)(1 − Uⱼ^(1−p))` (`TariffLoop.gap_eq`): every term `≥ 0` for `p ≥ 1`, `≤ 0` for `p ≤ 1`. (b) One parameter per class, each entity in one class: the premium of **every class** is at most its claims for `p ≥ 1`, at least for `p ≤ 1`; for `p ≠ 1` equal only if every entity with volume has `z = 0`, `z = 1` or ratio one. (c) The population equation has the same gap. (d) Refitting the GLM without offset in the weights `w(1 − z)` balances for every `p`, in the GLM's weights (in money with one parameter per class). (e) *Counterexamples:* a two-way multiplicative tariff can be overpriced in plain total (`p = 2`; numerically also for `1 < p < 2`), and so can one class when entities change class.
   *Size* (S214's world, `p = 1.5`, 60 draws rerun by the reviewer): premium/claims 0.945, 0.969, 0.988 at `z = 0.2, 0.5, 0.8`.
   (f) *Added the same night:* with Bühlmann–Straub's factor at a fixed `κ > 0`, one parameter per class and each entity in one class, there is **exactly one** fixed point for every `1 ≤ p < 2`, entities without claims included, if each class has claims (`TariffLoop.existsUnique_oneWay_fixed`, `Core/TariffLoopUnique.lean`). Each entity's part of the score falls in the tariff value because `s² + (1 − s)² ≤ 1`, `s = 2 − p`.
   *By hand:* for `p = 2` at most one, and one iff `κ` times the number of the class's entities with claims exceeds the weight of those without; that each class has claims is also necessary. *Outside the range it is false* (numerical, `κ = 1`): `p = 0.5`, `w = (0.1, 15)`, `y = (6, 0.02)` has fixed points near 0.086, 0.358, 5.11; `p = 2.5`, `w = (1, 0.01)`, `y = (1, 0.0001)` near 0.0001, 0.01, 0.98.
   Crossed tariffs with `1 < p < 2` (uniqueness) and convergence: Finding 160. *Not covered:* an overall level re-estimated by the credibility step in each round (Campo & Antonio's 2022 form of the loop; balanced in S214). *Corrected 2026-12-28:* this line gave that form to Ohlsson (2008), then unread. His own loop blends towards 1 (his (2.7)), so (a) and (b) cover it, re-estimated variances included. He calibrates to the total premium afterwards, which hides the gap in the total, not between classes; his example is claim counts, where there is no gap, but the book (Ohlsson & Johansson 2010, §4.4.2) runs the same loop on claim severity with a gamma GLM, where there is one.
   *Prior art:* that models without the canonical link lose balance is known; the sign and the size for this loop were not found (Ohlsson 2008 in full, Ohlsson & Johansson 2010 in §§4.2–4.5, §10ee).
   *Added 2026-12-28:* that the tariff itself is too low, by how much, and that the refit of (d) has the right limit for any tariff: Finding 206. The refit is known: it is the estimating function of Ma & Jørgensen (2007) (§10eg).
   *Credit:* not found (register N33); short step ((d), the refit: Ma & Jørgensen 2007, Holst & Jørgensen 2010); closest work logged: Boucher & Coulibaly (2025), Ohlsson & Johansson (2003), Ohlsson (2008), Ohlsson & Johansson (2010).
   <!-- novelty: N33 2026-12-28 -->
152. **BLUP on a wrong table against any given rule** (2026-12-23; S30, S36, S50, S52, S72, S74, roadmap §2i item 3; `Price/WorkingBound.lean`; → 45, 133).
   **Claim** (Lean). Any design and target. If every combination of data and target free of `β` has between `a` and `A` times its working variance, the BLUP on the working table has at most `(a + A)²/(4aA)` times the best error. So it is no worse than any rule, a blend for instance, whose error is at least that factor times the best. `Core.linMse_blupWeight_working_le` was the case of one mean and one row per cohort.
   A sufficient condition, not a ranking (Finding 45: the price has no sign). One badly misjudged variance ruins the bounds. The constant is that of Kantorovich.
153. **What a choice by an estimated score can cost** (2026-12-23; S46, S47, S49, S64, S76, S77, S84, S103, roadmap §2i items 4, 5; `Selection/ChooseByScore.lean`; → 125, 60).
   **Claim** (Lean). (a) Any rules, any score, also refitted per held-out year: the chosen rule loses at most the difference of the scoring errors at the chosen and the compared rule (elementary). (b) Two rules whose errors are numbers with difference `δ`, and an unbiased `D` for `δ` with variance `V`: deciding by the sign of `D` costs on average at most `|δ|V/(V + δ²) ≤ √V/2` over the better rule, whatever `δ` (`integral_two_le_sd`); with bias `b` at most `√V/2 + |b|`. The bound is attained by a two-point law (by hand).
   *Limits:* (b) needs `D` from data the two rates do not use; "balance by rule" and "groups or none" decided on the same data have only (a). A cutoff ("only if `D < −c`") gives the bound up. The bound is absolute.
   *Prior art:* minimax regret of treatment rules (Manski 2004, Stoye 2009: bounded outcomes; working paper and preprint read in part; no bound from the variance alone there); under normal noise the constant is 0.17 instead of 0.5. The variance-only bound was not found; it is Cantelli's inequality and one more line.
   <!-- novelty: N31 2026-12-24 -->
154. **The best rule relies less on noisier data** (2026-12-23; S44; `Core/NoiseMonotone.lean`).
   **Claim** (Lean). Rules of any class with error `f(d) + s·g(d)`, `s` the noise level: a best rule at a higher `s` has at most the same sensitivity `g`. So a parameter in which `g` strictly falls does not fall when the noise rises.
   *For a memory (by hand):* `g` strictly falls in `λ ∈ [0, 1]` for weights proportional to `wₜλ^age` that sum to one (equal volumes over the years included). Then the noisier of two cohorts with the same level process and the same year profile of volumes wants at least as long a memory, for every correlation over time.
   **Fails** for plain weights `λ^age` when volumes differ by year: independent year effects of variance one, noise `s` (recent) and `9s` (old): best `λ = (1 + s)/(1 + 9s)`, which falls with `s`. *Correction, same night:* the first version of this entry said "small or noisy cohorts want the longer memory" without that condition, and that it settles S44. S44 has plain `λ^age` and volumes growing 10 % a year; an auditor's exact recomputation at `φ = 0.6` gives a best `λ` that *rises* slightly with volume (0.911, 0.915, 0.918).
   Not covered: a credibility factor fitted together with `λ`. An exchange argument; no novelty claimed.
155. **Shrinking a noise variance is safe iff the pull is bounded; and a border for when it pays** (2026-12-24; S229, S92, S80, S227, S228, roadmap §2j item 1; `Price/SafeShrink.lean`; → 150, 51).
   **Claim** (Lean), one cohort, mean and `τ²` known, cost of a variance as in 150. (a) If a rule changes the own estimate `s` by at most a factor `H` up or down, its mean cost is at most `(H + (H − 1)/σ)²` times the own estimate's, for every cohort, volume, `τ²`, pool and law of `s ≥ 0` with lower semivariance at least `σ²v²`. (b) Conversely (`σ ≤ 1/4`), a rule with *any* such constant, uniformly over those laws with `s > 0` and with the other data held fixed, has a bounded pull (`bounded_pull_iff`). So a weight on the own estimate that stays below a cap has none. (c) Border, for a pool `p` and weight `ω` given as numbers, unbiased `sⱼ` with common relative variance `κ`, squared-error loss with weights `qⱼ`: shrinking pays iff `(1 − ω)E Σqⱼ(sⱼ − p)² < 2κ/(1 + κ)·E Σqⱼsⱼ²`; the volume-based weight without its fourth-cumulant term pays iff the relative squared distance to the pool is below `A + 2β²/(β² + σ̂⁴)`, `A = 2/(T − 1)`.
   *For the default:* only its variance step is covered (its effective own weight stays below one even with the cohort's share of the pool), not the fit with its own `τ̂²`, average and `ρ̂`.
   *Limits:* the constant is a guarantee, two to three times the worst case found numerically for chi-square variances with the factor of one standard error. The necessity uses a four-point law, not normal data. (c) is about the variance itself; for the rate it is first order.
   **Against us.** At short histories (c) is too hard on the default, because overstating a variance is cheap: exact cost for one cohort (exploration, 2026-12-24: chi-square variances, known `τ²`, fixed weight and pool, 15 worlds with T = 3, 5, 10) default 0.36 to 2.32 times the own estimate's, a bound of one standard error 0.66 to 1.06. The default was the better of the two in 3 of the 15 (all with T = 3) and even in one. And a bounded pull gives up the protection of cohorts without claims (`s` near 0 gives `z` near 1; Finding 51).
   *Since then:* pool and weight from the same data: Finding 163. *As a fit (S231, simulation):* a cap of one standard error beat the default in 37 of 56 worlds and lost in 11, by up to 21 points where the variances are equal and histories short; the protocol's rule keeps the default. *Prior art:* limiting how far an estimate may be moved is an old idea for means (Efron & Morris 1971, 1972); the equivalence was not found (abstracts, few searches; §10de).
   *Credit:* not found (register N34); closest work logged: Efron & Morris (1972), Cui, Hwang, Qiu, Blades & Churchill (2005), Tong & Wang (2007).
   <!-- novelty: N34 2026-12-24 -->
156. **The weight error of any fit, bounded by its mismatch at the best rule** (2026-12-24; S50, S72, roadmap §2j item 2; `Price/WeightError.lean`; → 102, 109, 133, 152).
   **Claim** (Lean). `d*` the best linear unbiased weights on `(K, ℓ)`, `d̂` those on any table `(K̂ ≻ 0, ℓ̂)`, same design and target; `e = (K̂ − K)d* − (ℓ̂ − ℓ)`. Then `d̂ − d* = −R̂e` exactly, and if the true variance of every contrast is between `a` and `A` times its working variance, `a²eᵀRe ≤ (d̂ − d*)ᵀK(d̂ − d*) ≤ A²eᵀRe`. So fit 1 beats fit 2 if `A₁²e₁ᵀRe₁ < a₂²e₂ᵀRe₂`. For a table linear in its parameters the mean of `eᵀRe` is squared bias plus variance of the parameters in one metric that belongs to the portfolio; the parameters may be shrunken or truncated.
   **Not the ranking we looked for.** `eᵀRe` alone ranks nothing: `c(K̂, ℓ̂)` gives the same rates and `c²` times the number (first drafted as "one number per fit"; a reviewer's counterexample). With unequal variances the comparison is seldom decisive (reviewer, simulated, two simple fits: 6–35 % of draws, 36–60 % with equal variances), and `a`, `A` need the true `K`. The mean formula is for the mismatch, not the excess. For a fit from the same data the cross term is missing.
   *Overlap:* for totals with one mean, Finding 102 has the exact weight error, the upper bound and an exact excess in the fitted weights. New are the lower bound, any design, and the mean formula. *Prior art:* perturbation of the normal equations, a short step.
   <!-- novelty: N35 2026-12-24 -->
157. **A fitted factor with a guarantee for the whole portfolio** (2026-12-24; roadmap §2j item 3; `Selection/SafetyMultiplier.lean`; → 135, 153).
   **Claim** (Lean). Rate `R + ω(X − R)`, `R` a reference, `u = X − R`, loss `Σqⱼ(rate − μⱼ)²`, `S = Σqu²`. (a) `ω̂ = (1 − N̂/S)⁺` with `N̂` an estimate of the total noise: in every data set and against every `ω ∈ [0, 1]`, so own experience and the reference at once, the excess is at most `(Σqⱼuⱼεⱼ − N̂)²/max(S, N̂)`. (b) `R` given in advance, independent cohorts, any law, `N̂ = N` the true noise: on average at most `Σqⱼ²Var(uⱼεⱼ)/N`; with normal noise and `q` the volumes, two cohorts' noise plus one average cohort's `wδ²`. (c) Several columns at once (own experience and any other rate): at most `ξᵀG⁻¹ξ` over any weights. (d) Factors increasing with the volume, chosen by the unbiased score: at most `4M` over every such rule, Bühlmann–Straub with any `k` included, `M` the largest tail sum of scoring errors.
   **None exists as a factor:** a rule within a fixed factor of the reference must equal it when it is exact, and then loses all of `δ²` when it is not. Against own experience alone a factor exists: within `c` own standard errors, `(1 + c)²`, any law and correlation.
   *Limits.* (b) does not cover the average of the same data as `R`, nor an estimated `N̂` ((a) does, per data set). (Finding 162 covers both on average, without `wδ²`.) Relative to own experience it needs many cohorts: normal noise, volumes over a factor 20, level spread five times the noise: bound 1.41 times own experience's error at `J = 5`, 0.35 at 20, 0.14 at 50. The real excess is much smaller (reviewer, simulated: 0.18 at `J = 5`, spread equal to the noise). (d) helps only for large portfolios and says nothing about Bühlmann–Straub's own `k̂`, which with unequal volumes and one small cohort far out exceeded own experience by 8 to 56 cohorts' noise (`J` = 5 to 50; reviewer, simulated). (Finding 164: without limit, proved.)
   *With equal volumes* and the average as reference, `N̂ = (J − 1)σ̂²` makes `ω̂` the truncated Bühlmann–Straub factor (by hand, checked numerically), so (a) covers it. *Prior art:* the method is Stein's unbiased risk estimate / Mallows' `C_L`; (d) is the argument of Li (1986) and Xie, Kou & Brown (2012). For normal data sharper bounds are known.
   *Credit:* short step (register N36); closest work logged: Kneip (1994), Kou & Yang (2015), Bellec & Yang (2019).
   <!-- novelty: N36 2026-12-24 -->
158. **The stated error with a cut `τ̂²`, or with a refitted average: how far too large, and a correction** (2026-12-24; S18, S22, roadmap §2j item 4; `Price/StatedErrorCorrected.lean`; → 144).
   **Claim** (Lean), otherwise unbiased moments. (a) `τ̂²` cut at zero: the mean stated error is at most a fixed rule `d`'s true error plus `E τ̂²₋·λ(d)`, `λ(d) ≥ 0` what `d` leaves of the level pattern, and `E τ̂²₋ ≤ (√(Var τ̂² + τ⁴) − τ²)/2`. (b) No cut, blend with factor in `[0, 1]` and refitted average `b̂`: at most the best blend's error plus `2(1 − z)(τ²bⱼ − E τ̂²b̂ⱼ)`. (c) **A correction:** state the error of the weights with unbiased moments *independent of the weights*, `τ̂²` cut at zero; for any rule at all it is then never too small on average.
   **The correction is not for sale cheaply.** Independent means another portfolio. *Other years of the same cohorts do not do*, as first written: the levels are shared, so `τ̂²` depends on the weights. Reviewer's counterexample (simulated, 400,000 draws): five cohorts, `τ² = 1`, noise 0.1: stated 0.090, true 0.115.
   *Limits:* (a) and (b) are treated separately; both at once: Finding 165, for the portfolio total under normal noise; a fitted `ρ̂` or shrunken variances stay open. *Prior art:* a short step from 144; Lahiri & Maiti (2006) treat non-negative error estimates in small-area estimation (abstract).
   *Credit:* short step (register N37); closest work logged: Lahiri & Maiti (2006).
   <!-- novelty: N37 2026-12-24 -->
159. **Totals in a two-way table are safe against the tariff; three crossed factors are not** (2026-12-24; S213, roadmap §2j item 6; `Price/CrossedTotals.lean`; → 137).
   **Claim** (Lean). Two crossed factors, known tariff, independent working noise, working moments not from the same data. If the row, column and cell variances, true over working, lie in `[σ, 2σ]` and the true noise (any shape) is at most `2σ` times the working one, the rule is never worse than the tariff for any target with weights `≥ 0`, any set of cells, balanced or not.
   *Why:* the rule's covariance with the target through the rows, and through the columns, is `≥ 0` (a maximum principle). Through the cell effects it can be negative for a total (2×2, `θ̂² = (1, 1, 1)`, `v̂ = (1000, .01, .01, .01)`, weights `(10, 0, 0, 1)`: −1.62); the other two pay for it.
   **False for three crossed factors, for a single cell** (Lean): three cells, factor variances 2, 2, 100 true and 2, 1, 100 working, no cell effect, noise 10⁶, 1, 1 exactly right: tariff 104, rule about 104.109. So the search of S213 was right, but the pattern does not go on.
   *Limits:* weights of both signs, an estimated average and correlated working noise stay outside, as in 137. How large the loss can get: Finding 166 (0.1 % here; a reviewer's search over 2 to 9 cells reached 0.35 %, one cell; a later one 0.5 % with three cells, 1.1 % with many). Targets are weights on cells with data; an empty cell is covered as a limit only, by hand.
   <!-- novelty: N38 2026-12-24 -->
160. **At a fixed variance ratio the tariff loop is one GLM: at most one fixed point, and it converges** (2026-12-24; S214, roadmap §2j item 5; `Core/TariffLoopConverges.lean`; → 139, 151).
   **Claim** (Lean). `1 ≤ p < 2`, `κ > 0` fixed, weights `> 0`, claims `≥ 0`, any tariff of full rank (crossed, continuous variables), entities with any rows, also changing class. (a) Both steps of a round lower the deviance of one Tweedie GLM: the entity as a factor and one extra row per entity with ratio 1, weight `κ` and no tariff part. (b) At most one fixed point. (c) If there is one, the loop converges to it from any start. (d) With one parameter per class, each entity in one class and claims in every class it always converges.
   **What it does not mean.** For `p > 1` the point it converges to is the one that underprices (Finding 151): more rounds do not help. The one GLM shares that; the cure stays the refit in the weights `w(1 − z)`. For `p = 1` it is another form of the negative binomial fit of 139.
   *By hand, not in Lean:* a fixed point exists iff no direction `d ≠ 0` has `Xd ≤ 0` with `y = 0` wherever `Xd < 0`. The speed is a local rate, slow at high credibility. That each GLM step has a solution is assumed, not proved. A reviewer's check: about 1,100 crossed designs with zero claims, two starts each, all ended at the separately fitted GLM; rounds needed from 7 (`κ = 100`) to over 4,000 (`κ = 0.01`).
   *Not covered:* `κ` or the level re-estimated in each round (what is published), rows with weight zero, `p = 2`. *Prior art:* fitting random effects as a GLM with extra rows is known (Lee & Nelder 1996, abstract; the extra rows from memory); Taylor (2017, read in full, §10fj) has uniqueness for two factors, `1 ≤ p ≤ 2`, with or without priors, and no convergence; the convergence proof is the standard one for alternating minimization. Ohlsson (2008, read in full, §10ee) reports three to five rounds without extreme outliers and proves nothing.
   *Credit:* short step (Lee & Nelder (1996), in abstract; Taylor (2015; journal version 2017), read; register N39); closest work logged: Ohlsson (2008), Ohlsson & Johansson (2010), Gning & Pierre-Loti-Viaud (2011), Gning & Pierre-Loti-Viaud (2013).
   <!-- novelty: N39 2026-12-28 -->
161. **Several level variances and an average from the same data: the portfolio is safe up to a factor two, a single cohort has no common margin** (2026-12-24; S213, roadmap §2k item 5; `Price/PortfolioSafe.lean`; → 136, 137, 152).
   **Claim** (Lean, second moments only). Rates fitted on working moments `K̂ = L̂ + V̂`, `L̂ ⪰ 0`, `V̂ ≻ 0`, average (or tariff `X`) estimated by the same fit; true levels `L`, true noise `S`. Error `Σⱼ MSEⱼ/v̂ⱼ` (`V̂` diagonal; a trace otherwise): weights are the volumes when `v̂ⱼ = σ̂²/wⱼ`. `X` has full column rank; without columns the reference is a known tariff.
   (a) *Against the volume-weighted average* (weights `1/v̂ⱼ`): never worse if, on contrasts, `L ⪰ mL̂` and `S ⪯ 2mV̂` for some `m ≥ 0`. So any number of level variances (own, group, row, column, a third factor), each off in its own way; no *under*statement of a level can hurt, only
   overstatement by more than two relative to the noise. A true level the model leaves out does no harm; one it *invents* is overstated without limit, and then the portfolio can lose badly (reviewer: up to 190 %). Neither the levels' nor the noise's pattern need be right within these bounds. If the true noise has the working pattern, any other average or fitted tariff is at least as bad as the volume-weighted one here, so the rates beat it as well.
   (b) *Against own experience:* `L ⪯ 2sL̂` and `S ⪰ sV̂`. (c) *Exact excess* over the average: `tr(SY) − tr(LY) − 2tr(LR̂L̂R̂)`, `Y = R̂L̂R_VL̂R̂ ⪰ 0`. (d) Both twos are exact over all working level sizes, for every design with more cohorts than tariff parameters (own level only, equal volumes, noise right); for a given portfolio the border is wider.
   **For one cohort no such margin exists** (Lean): for every `δ > 0` there is a portfolio (two cohorts and a region without data beside one of them) with everything right except the own level variance, truly `1 + δ` times the working one, where that region is worse off
   than with the model's own average, and another where it is worse off than with the volume-weighted one. What does exist: (e) *a margin per cohort from known numbers* (each layer's pattern right, `ρ ≥ 1`, any fixed reference weights)*:* with `gₖ` the rate's minus the reference's error in layer `k` (each working level variance, the noise), it is no worse for *all* true variances
   between `m` and `ρm` times the working ones **iff** `ρΣgₖ⁺ ≤ Σgₖ⁻`; (f) *a cap:* at most `(m + M)²/(4mM)` times the best linear unbiased rule's error, if every true/working ratio lies in `[m, M]` (levels on contrasts, noise everywhere); so at most 1/8 above any average when the ratios are within a factor two of each other (Finding 152 read in layers).
   *Why.* In noise units the rates multiply every contrast of the data by a matrix between 0 and 1, and the total over cohorts is a trace, in which that matrix commutes with what it was made from. For one cohort it does not.
   *Search, not a proof* (seven group shapes, 45 s of random search each, factor two between the true/working ratios; script not kept): the largest loss of one cohort was 11 % against the model's own average and 5 % against the volume-weighted one.
   *For practice:* judge a model with groups or crossed factors by the volume-weighted total. There, against the average, low level variances are the safe side (against own experience it is the other way round, (b)). For a small cohort that matters, compute (e).
   *Limits.* The weights matter: with equal weights per cohort the portfolio can lose (137, there against the tariff). The working variances are given numbers, not fitted on the same data. If the noise pattern is wrong by more than the factor two on some contrast, nothing is said.
   *Prior art* (`literature.md` §10dg): (b) is the classical ridge condition of 134 (b), summed, with the noise pattern free; (f) is 152. (a) for weighted totals and (e) were not found (one search, abstracts).
   *Credit:* not found (register N40); closest work logged: Wei & Trenkler (1995).
   <!-- novelty: N40 2026-12-24 -->
162. **The portfolio factor's price does not grow with the levels, and everything may come from the same data** (2026-12-24; roadmap §2k item 1; `Selection/PortfolioRegret.lean`; → 157).
   **Claim** (Lean). `yⱼ = μⱼ + εⱼ`, weights `qⱼ > 0`, reference either given in advance or any average or tariff fitted to the same data by least squares in the weights `q` (the volume-weighted average when `q` are the volumes);
   rate `reference + ω̂(y − reference)`, `ω̂ = (1 − N̂/S)⁺` as in 157, loss `Σqⱼ(rateⱼ − μⱼ)²`. Compared with every common factor `ω ∈ [0, 1]` at once, so with own experience and the reference (a rate `r` given in advance: subtract it from `y` and `μ`; a fitted tariff needs full column rank):
   (a) *in every data set* the excess is at most `6A²/Δ + 2f`, `f ≥ 0`, `(E − N̂)² ≤ max(E, N̂)f` (`A²/Δ = 0` if `Δ = 0`; `ω` may depend on the data); `Δ` the levels' total square around the reference, `E` the noise's, `A` their product. `A²/Δ` does not grow with the levels.
   (b) *On average*, for `ω` fixed given the levels (so also the best common factor on average), noise of any law with fourth moments, correlated or not, any `N̂ ≥ 0` from the same data, any `N > 0`: at most `6c + 4(E(E − N)² + E(N̂ − N)²)/N`, `c` a bound for the noise per unit weight in every direction: with correlated noise the largest eigenvalue, which a common shock makes grow with `J`.
   (c) *Independent cohorts*, noise with mean zero, `N > 0`, `N̂ = Σqⱼ(1 − hⱼ)sⱼ` (`hⱼ` the cohort's leverage in the fitted reference, 0 if given), `sⱼ ≥ 0` unbiased, uncorrelated between cohorts, `Var sⱼ ≤ K'vⱼ²`, `Eε⁴ ≤ (K + 1)v²`, `K ≥ 2`: at most `(6 + 4K + 4K')·maxⱼqⱼvⱼ`. A cohort's `sⱼ` may depend on its own mean, as skewed claims make it.
   With `q` the volumes and `vⱼ = σ²/wⱼ`, `maxⱼqⱼvⱼ = σ²`: one cohort's noise, for all volumes. Normal data, `T` years, everything estimated: `14 + 8/(T − 1)` cohorts' noise, so 16 at `T = 5`; own experience costs `J` of them.
   *Why.* Split the noise into a part along the levels and a rest. The first enters both the error of the noise estimate and `S`, so the levels' size cancels when one divides by `max(S, N̂)`, which 157 (b) replaced by `N`.
   *What it settles in 157:* the `wδ²` is gone, the reference may be the average of the same data, the noise may be estimated. *What it does not:* the constant is crude. The largest price the reviewer found by simulation (normal data, worst levels): at five years 1.1 cohorts' noise for `J` = 5, 1.5 for 20, 2.4 for 10,000; at two years 1.3, 2.0, 3.7. By a heuristic calculation the limit is `2 + 2/(T − 1)`, so no constant below that can hold.
   As a number the bound shows a gain over own experience only with more than 16 cohorts, and more for heavy tails (466 for lognormal claims with log-sd 1 and two years); as a statement it says the price is bounded for all portfolios. With a given reference and known noise 157 (b) is the better number unless the average `wδ²` exceeds 12 cohorts' noise.
   *Limits.* One common factor for all cohorts: with very unequal volumes the best common factor is itself far from the best rates, so this is a protection against own experience and the average, not a competitor of Bühlmann–Straub. With unequal `σⱼ²` the amount is set by the noisiest cohort per unit weight.
   With equal volumes and equally many years the factor is Bühlmann–Straub's truncated one (157, by hand), so (c) covers that; with unequal volumes a pooled `σ̂²` correlates the `sⱼ`, and only (b) applies. The fitted reference must be least squares in the same weights `q`, not the credibility model's own average.
   *Prior art* (`literature.md` §10dg): guarantees of this kind for factors chosen from normal data are classical and sharper. A version for any independent noise with fourth moments, a fitted reference and estimated variances was not found (one search, abstracts).
   *Credit:* short step (register N41); closest work logged: Fathi, Goldstein & Reinert (2022).
   <!-- novelty: N41 2026-12-24 -->
163. **When shrinking noise variances pays, with pool and weight from the same data** (2026-12-24; S231, S229, S92, roadmap §2k item 2; `Price/ShrinkBorder.lean`, `Distribution/ErrorEstimateNormal.lean`; → 150, 155, 162).
   Own variance estimates `sⱼ`, unbiased for `vⱼ`, `Var sⱼ = κⱼvⱼ²`. **Claim** (Lean).
   (a) *Pool from the same data, weight `ω < 1` given*, estimates uncorrelated between cohorts, pool `p̂ = Σaₖsₖ` with any `aₖ` that do not depend on the data, loss = squared error of the variances with weights `qⱼ`: shrinking pays iff `(1 − ω)·E Σqⱼ(sⱼ − p̂)² < 2·E Σqⱼ(1 − aⱼ)κⱼ/(1 + κⱼ)·sⱼ²`. The change from 155 (c) is each cohort's share `aⱼ` of the pool. The data show both sides only if `κⱼ` is known: `2/(T − 1)` for normal data, but it contains the unknown kurtosis for skewed claims.
   (b) *Weight fitted too* (the factor of 162 applied to the variances; common and known `κ`, independent cohorts, weights `q > 0` given, pool the least-squares mean in them, `E(s − v)⁴ ≤ (K + 1)κ²v⁴`, `K ≥ 2`, `Var s² ≤ K'(1 + κ)²v⁴`, not all noise fitted away): at most `(6 + 4K + 4K')·maxⱼqⱼκvⱼ²` worse than no shrinking, full pooling and every weight between, whichever is right.
   For normal data and five years the bound is about 35 cohorts' variance noise (`K = 5`, `K' = 7/3`, by hand), so it shows a gain over the own estimates only with more cohorts than that. It is crude: the largest loss the reviewer found by simulation (gamma estimates, `J` = 5 to 100) was 0.9.
   (c) **No border can look at the noise variances alone.** Two cohorts, variances 1 and 4, own estimates half too high or too low, weight 1/2, mean and `τ²` known: with the same law of the estimates, shrinking lowers the rates' error for `τ² = 0.1`, raises it for `τ² = 1` and lowers it for `τ² = 100`.
   A border for the *rates* must involve `τ²` and, through `vⱼ = σⱼ²/wⱼ`, the volumes.
   (d) *The whole fit, normal noise.* Own mean normal, own variance estimate gamma with shape `a` (`(T − 1)/2` for `T` normal years), independent of each other and of all other data. For **any** rate `R` computed from all the data (pool, weight, `τ̂²`, average refitted, cut at zero or not)
   `(R − x)² + 2V(∂R/∂x) − s` has the mean of `(R − μ)²`, `V h(s) = a s^{1−a}∫₀ˢu^{a−1}h(u)du`: refit with the own variance estimate lowered. Summed over cohorts and compared between two fits that is a border made only of data. `R` needs a finite second moment and an integrable derivative in the own mean (kinks allowed, jumps not). A rate that also uses the yearly deviations, as `ρ̂` does, fits if the direction of the cohort's deviations is counted among the other data; lowering `s` then scales them.
   **Against using it.** *Exploration* (normal data, shrinking weight 0.4 against 1, rates with fitted `τ̂²` and average; `J` = 6, 30, equal variances or log-sd 1.4; six runs in all, the first repeated with more draws; scripts not kept): the mean agreed with the true difference within sampling error, but in a single portfolio the estimated difference scattered with a standard deviation 1.2 to more than 50 times that difference;
   for equal variances and `J` = 30 it was 1.2 times. So the border exists and is unbiased, and one small portfolio cannot read it.
   *Limits.* (a), (b) are about the variances; for the rates they are first order (the price is at most `(s − v)²/(τ² + v)`, so (b) with `qⱼ = 1/(τ² + vⱼ)` caps the price's size; those weights need the true `τ²` and `vⱼ`, and a cap does not compare it with no shrinking). (d) fails for skewed claims, where a cohort's mean and variance estimate move together (reviewer, simulated, gamma claims of shape 0.25: true difference 0.02, estimated 0.75), and for a common year shock. That `T` normal years give the gamma law is standard and not proved here.
   *Since then:* conditions for the rates, and why the claims law decides: Finding 191.
   *For the default:* no change. A rule motivated by (b) and (c), not covered by them, is one weight for the portfolio, weighted by what a variance error costs the rates. *As a fit* (S232, simulation, protocol committed before the run, `studies/runs/one-weight.js`): against `corrBS/3` better in 21 of 40 worlds, worse in 4, mean −1.6 points of the floor (−10.3 to +3.2), so none of the protocol's criteria against it is met. The gain is small: where the variances differ most it stays 12 to 33 points behind S231's cap and the own-data weight. No real data yet.
   *Prior art* (`literature.md` §10dg): (d) joins Stein's identity and the chi-square identity, both classical; Jing, Li, Pan & Zhou (2016; accepted manuscript read, §10fj) use estimates of this kind for shrunk means and variances, with a mean rule that uses no variance, so without this border. (a) is a short step. (c) was not found (one search).
   <!-- novelty: N42 2026-12-24 -->
164. **Bühlmann–Straub's own `k̂` has no guarantee, Fay–Herriot's has one** (2026-12-24; roadmap §2l item 1; `Selection/SmallCohort.lean`, `Selection/SpreadGuarantee.lean`; → 157, 162).
   The bound in (b) is a cap on what credibility can lose to own experience, valid from two cohorts on; it says at most "less than four times", so it never shows a gain. `J` cohorts, volumes `wⱼ`, own means `yⱼ = μⱼ + εⱼ`, levels `μ` any fixed numbers, noise estimate `s`; rate `zⱼyⱼ + (1 − zⱼ)m`, `zⱼ = wⱼτ̂²/(wⱼτ̂² + s)`, `m` the average in the weights `z`, by volume if `τ̂² = 0` (all from the same data); loss `Σwⱼ(rateⱼ − μⱼ)²`, own experience's is `Σwⱼεⱼ²`, mean `Jσ²`.
   **Claim** (Lean). (a) *No guarantee.* `J ≥ 3`, `τ̂²` Bühlmann–Straub's (cut at zero) or one step of MINQUE started there: for **any** joint law of the standardized noise and `s` (`s > 0` with positive probability; `s` from the same data or not) and any `C` there are volumes and levels with mean loss above `C`, while own experience's loss is the same for all of them. (The standardized law is held fixed as volumes and levels vary; for claim counts it would change with them.)
   *Since (186, 2026-12-25):* proved with correlations and own noise variances too, for the full default; the Lean statement is now that general one.
   The portfolio: one cohort of volume 1 far from the others, which have a large common volume. Both estimators weigh the small cohort's square down as the other volumes grow, `τ̂²` falls below its noise. So for any distance, once the other volumes are large enough, its own weight is at most ½ and it is moved about a third of the way to the others or more.
   (b) *A guarantee.* Let `τ̂²` solve `Σⱼ(yⱼ − m)²/(s/wⱼ + τ²) = ν`, usually `ν = J − 1` (Fay–Herriot's equation, also Paule–Mandel's; 0 if the left side is below `ν` already at `τ² = 0`). For `s > 0` the root exists in every data set; where `s = 0` the rate is own experience, a trivial case outside the Lean statement. **In every data set** the squared adjustments `Σwⱼ(rateⱼ − yⱼ)²` are at most `νs`. So with own experience's mean loss at most `A` and `νE s ≤ B`, the mean loss is at most `(√A + √B)²`: less than `4Jσ²` for `E s ≤ σ²`.
   Any noise law: skewed claims, dependent cohorts, `s` from the same cells. Any fitted tariff with `q` columns, full rank, instead of the average (`ν = J − q > 0`). Also for any `τ̂²` *larger* than the root, for example the larger of the root and another estimator.
   (c) *Which property does it.* For any rule whatever, and own experience's mean loss at most `A`, the mean loss is bounded over all portfolios exactly when the mean squared adjustment is (each at most `(√A + √B)²` in terms of the other). The adjustment is at most the weighted spread `yᵀR̂y` on the fitted table, for any model with independent or correlated working noise (groups, crossed factors), and the spread is a number the data show. An estimator that keeps the spread at a multiple of its degrees of freedom has the guarantee: a sufficient property, which the data show. Bühlmann–Straub's `τ̂²` lets it grow without limit (follows from (a)).
   (d) *In every data set and for every `τ̂² ≥ 0`, Bühlmann–Straub's too:* the loss is at most own experience's plus the levels' own weighted square `Σwⱼ(μⱼ − μ̄)²`, `μ̄` their volume-weighted average. So what limits the damage of any fitted `k̂` is how much the levels differ; a large price needs levels that spread by more than that amount. (As first written this was a property of the Fay–Herriot root; the reviewer saw that the root is not used.)
   *How large in ordinary portfolios.* **Computed** (exploration, a counterexample hunter's simulation of the package's own fits, normal data, `σ² = 1`, five years, one cohort of volume 1 and the rest `M`, worst of the levels tried; price above own experience in cohorts' noise; scripts not kept). For scale: own experience costs `J`.

   | `J`, `M` | Bühlmann–Straub | default `corrBS/3` | Fay–Herriot |
   |---|---|---|---|
   | 5, 10 | 6 | 3.8 | 1.2 |
   | 5, 100 | 59 | 21 | 1.7 |
   | 10, 10 | 17 | 11 | 2.4 |
   | 10, 100 | 178 | 62 | 4.6 |
   | 10, 1000 | 1801 | 290 | 5.3 |

   A small cohort four to six of its own standard errors out is enough: `J` = 10, `M` = 100: 10 to 29, 9 to 29, 3 to 5. **Against Fay–Herriot:** with `J` = 50, `M ≥ 100` and the small cohort 5 to 7 standard errors out it was worse than the default (`M` = 1000: +30 against +4; 30 draws; the reviewer, 2000 draws and plain MINQUE for the default: +29 against +1); in ordinary worlds S100 has it behind the default in 32 of 48. The default's correlations and own noise variances are outside (a): Lean covers MINQUE on `s·diag(1/w)`, the table is what the full fit did.
   *Not a guarantee against the average.* With one small far-out cohort Fay–Herriot loses to the average by an amount that grows with `J` (computed, volumes of 1000 to 1 or more: about 0.5, 1, 3, 65 for `J` = 3, 5, 10, 100). REML and maximum likelihood also seem unbounded, but only like `log M` (computed, `J` = 10, `M` = 10, 100, 1000: REML 9, 22, 36, maximum likelihood 11, 27, 43; not proved). Whether any `k̂` stays within a fixed amount of the *best* `k` was not settled here. Settled since (2026-12-24): no rule that chooses one `k` does better than order `√J` in the worst portfolio (168, normal noise), and the unbiased score reaches that order (167).
   *Reviewed* by an agent that had not written it: no Lean statement false; the table reproduced within noise; (d) made general; the conditions `s > 0` and `E s ≤ σ²` added.
   *Limits.* Less than four times needs `E s ≤ σ²`, more generally `νE s` at most own experience's mean loss. The guarantee is for the rates on the fitted table itself (the BLUP; for independent cohorts the usual formula). The blend with correlated noise is another rule, and a noise table with a wrong pattern changes the units: then the adjustments are bounded in the working noise only. *Since (170):* with own noise variances per cohort the factor 4 is in fact broken, and a budget on the adjustments restores it.
   *For the default:* unchanged. The trial of the larger of the root and MINQUE (S233, simulation, protocol committed before the run, `studies/runs/spread-guard.js`) failed its protocol: better than the default in all 16 far-out worlds, but worse by more than 5 points of own experience's error in 3 of 24 ordinary ones. The rule is dropped.
   *Prior art* (`literature.md` §10dh): the estimator is Fay & Herriot's (1979) and Paule & Mandel's (1982). Minimax and near-minimax empirical Bayes rules for unequal variances are a classical subject under normal noise (Shinozaki & Chang 1993, 1996, read in full; Tan 2015, 2016, abstracts only). *Corrected 2026-12-29 (§10fc):* the ceiling in (b) is a short step from the proof in Shinozaki & Chang (1993), which bounds the same corrections. That Bühlmann–Straub's `τ̂²` has none was not found; it is a short example.
   *Credit:* short step (Shinozaki & Chang 1993, 1996) for (b); not found (register N43) for (a); closest work logged: Kubokawa & Srivastava (2003), Tan (2015), Maruyama, Brown & George (2022).
   <!-- novelty: N43 2026-12-29; novelty: N89 2026-12-29 -->
165. **The price of Fay–Herriot credibility under normal noise, and a stated portfolio error that is on average not too small** (2026-12-24; roadmap §2l items 1 and 2; `Distribution/SpreadPriceNormal.lean`; → 144, 158, 164).
   The cap `2J + 1` in (b) never shows a gain over own experience (`J`); the border in (c) can show one from about seven cohorts on; the stated error in (d) is on average at most 4 cohorts' noise too large, so it is useful only when the true error is well above 4: many cohorts whose levels differ clearly. Setting of 164 with normal noise of any known covariance `V` (usually `σ²/wⱼ`), level pattern `L ≻ 0` (usually `1`), tariff `X` of full column rank, levels any fixed numbers, `τ̂²` the root for `ν > 0`, cut at zero, average refitted.
   **Claim** (Lean). In own-noise units, `u` the weighted residuals `R̂y`, `Σpull = tr(VR̂)` the sum over cohorts of one minus the cohort's total weight on its own mean:
   (a) *exactly* `E loss = J + E[D − 2Σpull + c]`, `D = uᵀVu` the squared adjustments, `c` what fitting `τ̂²` adds: a function of the data with `0 ≤ c ≤ 4` in every data set, and 0 where `τ̂²` is cut.
   (b) *Volumes, noise estimate `s > 0` independent of the means, `E s ≤ σ²`:* `E loss ≤ σ²(J + ν + 2)`; with the average fitted and `ν = J − 1`: `(2J + 1)σ²`.
   (c) `E loss + 2σ²E Σpull ≤ σ²(J + ν + 4)`: better than own experience on average as soon as the mean total pull exceeds `ν/2 + 2` cohorts. The mean pull stays below `J − 1` (by hand), because `τ̂²` is not always cut. With `ν = J − 1` and equal volumes the border is met from `J = 7` on, when the levels differ little (computed; `J = 6`: at most 4.35 against 4.5, and a search over unequal volumes gave no more). It comes late: with equal levels the true loss is 1.45 against 3 already at `J = 3`.
   (d) *Stated error* (`σ²` known): `J + 4 + D − 2Σpull`, made of the data only, is on average at least the true total error given the levels and at most 4 above it. This is 158's open case: cut `τ̂²` and refitted average at once, from the portfolio itself. It holds for every set of levels, so also on average over random levels independent of the noise. It is about the total in volume weights; for one cohort nothing is said.
   *Why.* Stein's identity, coordinate by coordinate, for the implicit root `τ̂²(y)`. Its slope is `2uᵀ/(uᵀLu)`, so the fitted level variance adds `4uᵀVR̂Lu/uᵀLu`, between 0 and 4.
   *Checks.* The identity (a) by simulation in three settings: differences 0.04 ± 0.04, −0.02 ± 0.03, 0.02 ± 0.02; the hunter's 300 random settings agreed, `c` never above 4. *How sharp:* the factor two in (b) is approached only slowly (computed, worst single far-out cohort, `M = 10⁶`: loss over `J` = 1.3, 1.5, 1.8 for `J` = 3, 10, 100).
   *Limits.* **Normal noise is needed for (a), (c), (d):** with skewed noise and known `σ²` the bound in (c) and the stated error fail (lognormal, `J` = 10, simulated: true error above the bound in (c) by up to 3.6 at coefficient of variation 2 and 12.4 at 30; above the stated error by 5.8 and 13.4, reviewer, equal volumes). The bound in (b) was not broken by any law tried for independent cohorts (closest 1.4 below), but for skewed claims only 164's is proved. *Corrected 2026-12-24 (172): it is false for some skewed laws with independent cohorts and very unequal volumes, from `J` = 56, by less than 1 on 603 in the cases computed.* By hand, not in Lean: with equal volumes and uncorrelated own means (b) holds for any law; for dependent ones it does not (`J` = 10: 22.4 against 21, reviewer's linear programme). With an *estimated* `σ²`, (d) multiplied by `s` can be too small, since `Σpull` depends on `s` too: normal data, `J` = 20, by 7 with 2 degrees of freedom in `s`, by 0 to 1 with 10, on the safe side with 40 (reviewer, simulated). A modified version is safe on average for any number of degrees of freedom (172).
   *One portfolio's stated error varies a lot;* only its mean is safe. With equal levels it is mostly noise and often negative (reviewer, simulated, `J` = 20: true 1.7, stated 4.2 with standard deviation 4.9, below zero in 22 % of portfolios). Cutting it at zero keeps the safe side but not the "at most 4".
   *Reviewed* by an agent that had not written it: no Lean statement false; the identity and all bounds held in 24 settings; corrected were "from `J` = 6", "from 20 cohorts", and the skewed-noise line.
   *Prior art* (§10dh): Stein's unbiased risk estimate and its use for empirical Bayes are classical; that the implicit root adds between 0 and 4 for any covariance and design is one line of algebra from the proof in Shinozaki & Chang (1996), read in full 2026-12-29 (§10fc); they do not state it.
   *Credit:* short step (Shinozaki & Chang 1996).
   <!-- novelty: N44 2026-12-24 -->
166. **Crossed factors: no safe range from three factors on, but variances understated by at most a factor two cost at most one eighth** (2026-12-24; roadmap §2l item 3; `Price/CrossedTotals.lean`, `Price/CrossedMany.lean`; → 152, 159).
   One cell, known tariff, crossed factors with true variances `θ_f` and working ones `θ'_f`, noise right.
   **Claim** (Lean). (a) For every `0 < r < 1`, true variances `1, 1, K` and working `1, r, K`: there are `K` and three cells for which the rule is worse than the tariff. So with three factors no range is safe, already for one cell. (More factors, by hand: give every cell its own level of each extra one.) The loss is small when `r` is near 1: by (b) at most `(1 − r)²/(4r)`, 0.3 % at `r` = 0.9, for any design. With two factors a factor two stays safe (159).
   (b) *A cap for any number of factors and any cells:* if `θ' ≤ θ ≤ ρθ'`, the rule's error is at most `(1 + ρ)²/(4ρ)` times the *tariff's*: at `ρ = 2`, `9/8`. The target need not have data. (Finding 152, with the best rule at most the tariff.)
   (c) *At `ρ = 2` the 1/8 cannot be lowered:* for every `c < 9/8` there is such a portfolio with an error above `c` times the tariff's.
   *The portfolio in (c).* `3q + 1` factors; group `a` of cells shares only factor `a` with the target; one more factor is shared by all observed cells but not by the target, so the groups' common signal is lost and only contrasts between groups are left. Those carry no signal, since these factors are truly equal; but `q` of them are given half their variance, and the rule sees one.
   *How it grows* (computed exactly from the formulas, groups in pairs, every second factor at half its variance, best confounder, very large groups): 1.0 % with 3 factors, 2.8 % with 5, 4.2 % with 7, 6 % with 11, 10 % with 61; with one cell per group about 0.3 % at most. *Exactly three factors* (reviewer's optimiser, up to 14 groups): 1.1 % with four large groups, the largest found, not proved largest; with single cells 0.4 % (2 cells), 0.5 % (3), 0.8 % (12).
   *For practice:* three to five crossed rating factors, noise right, each true variance between the working one and twice it: the largest loss found is 1 to 3 % for a cell, proved at most 12.5 %. In every losing design found the neighbours share a factor level the cell does not have (searched, not proved). The cap holds for any portfolio size; the losses need many cells.
   *Not covered: variances wrong in both directions.* If each is within two of the truth either way, the ratios span four and the cap is 25/16; losses found (reviewer, computed): 6 % with 3 factors, 14 % with 5, 38 % with 11. One factor alone overstated four times costs up to 33 %.
   *Reviewed* by an agent that had not written it: no Lean statement false; "a factor two" was ambiguous in every text and is now spelled out.
   *Limits.* Known tariff, given working variances. That `(1 + ρ)²/(4ρ)` is approached for other `ρ` follows the same way by hand (understated to right groups as `1 : ρ`), not in Lean. In (c) the noise differs between the groups' cells.
   *Prior art* (§10dh): (b) is Kantorovich's inequality; (a) and (c) were not found (one search, abstracts).
   <!-- novelty: N45 2026-12-24 -->
167. **Choosing `k` by the unbiased score stays within a constant times `√J` cohorts' noise of the best `k`, for any claims law; the constant is set by the kurtosis** (2026-12-24; roadmap §2m item 1; `Selection/MonotoneMax.lean`, `Selection/ScorePath.lean`, `Selection/ScorePrice.lean`; → 153, 157, 162, 164).
   A cap on a loss, never a gain. Below about 530 cohorts (normal noise, five years, by hand from the formula) the proved bound is larger than own experience's whole error, so there it only shows how the price grows. `J` independent cohorts, volumes `wⱼ`, own means `yⱼ = μⱼ + εⱼ`, levels `μ` any fixed numbers, `Var εⱼ = σ²/wⱼ`, `Var(wⱼεⱼ²) ≤ κσ⁴`; noise estimate `s ≥ 0` from the same data or not, `E(s − σ²)² ≤ κ'σ⁴/J`; the average volume-weighted from the same data; `k̂` chosen by a measurable rule. Rates `yⱼ − cⱼ(yⱼ − m)`, `cⱼ = k/(wⱼ + k)`; loss `Σwⱼ(rateⱼ − μⱼ)²`, own experience's mean is `Jσ²`. *Price* of a fitted `k̂`: its mean loss minus the smallest mean loss of any fixed `k`, 0 and infinity included.
   **Claim** (Lean). Let `k̂` minimize the score `Σwⱼ(rateⱼ − yⱼ)² − 2sΣcⱼ(1 − wⱼ/Σw)` over all `k`. Then for **every** `k`, all volumes, levels and `J`:
   `E loss(k̂) ≤ E loss(k) + σ²[(2√(72 + 8κ) + 2√κ')√J + 6 + 23(κ + κ')]`; with a given tariff the score has 1 in place of `1 − wⱼ/Σw`, and the 6 goes; with a tariff fitted by volume-weighted least squares in `q` columns it has one minus the cohort's leverage, and `6q` (Lean in own-noise form). By hand: `κ` is the kurtosis of the cohort's mean minus one, 2 for normal noise; `s` pooled from `T` years, normal: `κ' = 2/(T − 1)`; so about `20√J + 63` at five years. `κ` must be known or bounded to use the number; it is not read off the data.
   Since the average and own experience are two of the fixed `k`, it is also within this of both at once. No estimator in 164 is: Bühlmann–Straub's and one-step MINQUE's are not (164 (a)), nor is Fay–Herriot's for many cohorts (below).
   *Why.* A smaller `k` multiplies what is taken away by weights between 0 and 1 that fall with the volume. So the noise in the score, for all `k` at once, is bounded by the largest partial sum of independent terms in volume order (Kolmogorov, Doob), whose mean square is at most four times the last one's. The error in `s` costs the term `2√κ'√J`.
   *Is it one we have?* The score is 157 (d)'s, with a cohort's own weight in the average corrected for; no named fit in the package uses it to choose `k`.
   *How large* (computed by the counterexample hunters, exploration; scripts not kept). Normal noise, `σ²` known: the worst portfolio found costs 0.9, 1.1, 1.3, 1.3 times `√J` at `J` = 10, 30, 100, 300, so the constant 20 is crude. In ordinary portfolios (lognormal volumes, normal levels, 12 settings) the score is within 0.3 cohorts' noise of Fay–Herriot, and one-step MINQUE is at or below it in 11 of the 12: the score gains nothing there; its value is the guarantee. Skewed noise: the largest found was 7 times `√J`, one year of data at kurtosis about 50. `κ` falls towards 2 with the number of years.
   *What it needs.* (i) One noise variance per unit of volume. With unequal ones and a pooled `s` the price can be `J/4` (by hand; reviewer's simulation 11.1 at `J` = 40: half the cohorts small, levels equal, noise twice the pooled; the other half very large, without noise, levels different from each other). Each cohort's own variance in the score is the natural repair (since then proved: Finding 175). (ii) Independent cohorts. (iii) The average in volume weights: with the average refitted in the rates' own weights `√J(1 + log J)^¼` by a sketch by hand, no logarithm seen.
   *Compared:* Fay–Herriot's price against the best `k` is of order `J` in some portfolios (by hand, one small cohort `√(J−1) − 1` standard errors out, noise ±1, the others very large: at least `(√(J−1) − 1)⁴/(J − 2) − 1`, positive from `J` = 8; a loose bound, the exact price of this example is 0.5 at `J` = 3 and 69 at 100, reviewer); computed: 0.51, 0.78, 0.9 times `J` at `J` = 10, 100, 1000 with normal noise.
   *Prior art* (`literature.md` §10di): Kneip (1994) proved the order for ordered linear smoothers, normal-type noise, given reference. *(Corrected 2026-12-26, after reading him, §10dx: we had said for known `σ²` only. His Theorems 3 and 4 also allow a `σ²` estimated from the same data, if the means are smooth enough.)* His bound falls with the best rule's own error, ours is a flat `√J`. Ours needs only fourth moments, puts no condition on the levels, fits the average and has an explicit constant: a short step. **Mixing** several `k` instead of choosing one costs a fixed number of cohorts' noise under normal noise with known `σ²` (Bellec & Yang 2019), not of order `√J`.
   *Reviewed* by an agent that had not written it: no Lean statement false; the bound held in 108 simulated settings (largest price seen 3.2 times `√J`, two-point noise); the title, the `J/4` example, the direction in "Why" and the meaning of `κ` were corrected. Not checked again: the hunters' figures above. `s ≥ 0` is not needed (by hand).
   *Equal volumes (2026-12-30, from print, not in Lean):* with equal volumes, a known tariff, known `σ²` and normal noise the price is at most 4 cohorts' noise at every `J` (Tibshirani & Rosset 2019, §10fj); the `√J` here and in 168 comes from uneven volumes.
   *Later (2026-12-26, Finding 199):* with four moments only, a bound that falls to a constant with the best rule's own error is false; a term of order `log J` must stay.
   *Credit:* short step (register N46); closest work logged: Golubev (2010), Xie, Kou & Brown (2012), Tibshirani & Rosset (2019), Bellec & Yang (2019), Adusumilli, Kasy & Wilson (2026).
   <!-- novelty: N46 2026-12-26 -->
168. **What choosing one `k` must cost: of order `√J` cohorts' noise under normal noise; and all of `J`, for any rule on the cohorts' own means, if any claims law is allowed** (2026-12-24; roadmap §2m item 1; `Selection/KFloor.lean`, `Distribution/KFloorNormal.lean`, `Selection/LawFree.lean`; → 162, 164, 167).
   Floors: what a class of methods cannot avoid; they show no gain. (a) binds methods that choose *one* `k` for all cohorts; mixing several avoids it (167, Bellec & Yang). (b) binds any rule that sees only one mean per cohort: from that number nobody can tell a rare large claim from a bad risk. (b) holds from one cohort on with a given tariff, from two with a fitted average; (a)'s proved constant says something only from about 3600 cohorts, the computed one from about 10. Setting and *price* as in 167, noise variance **known** (so not knowing it is not the reason).
   **Claim** (Lean). (a) *Normal noise.* `n ≥ 100` cohorts of one very large volume at the tariff and one small cohort: for every rule that chooses `k` from the data (measurable) there are a level of the small cohort and a fixed `k` whose mean loss is lower by `√n/60 − 1` cohorts' noise. The large volumes are about `64n²` (700,000 at `n` = 100). More generally, for any claims laws with a finite fourth moment, the small cohort independent of the large ones, `0 < g ≤ n` and `βn` a bound on the variance of the large cohorts' `Σe²`: once the large volumes are large enough, the prices in two portfolios add up to at least, up to a term that vanishes as those volumes grow, `τ(g − √(βn)) − (1 − τ)βn/(4g) − 1`, `τ` the total probability with which the small cohort's noise makes one confuse squared levels `n − g` and `n + g`.
   (b) *Any claims law.* For any volumes and **any** rule for the rates that uses the cohorts' own means, a chosen `k` or not, and every `δ > 0` there are a claims law with that variance (a rare large claim, ±) and levels where it loses at least `J − δ` more than a fixed `k` with the right tariff, and at least `J − 1 − δ` more than a fixed `k` with the volume-weighted average of the same data. Own experience's price is at most `J` against a given tariff, and at most `J − 1` with the fitted average (by hand). So over all claims laws together no rule on the own means has a smaller guaranteed price than doing nothing.
   *With several years visible (b) does not apply.* The years of one cohort show whether it had one odd year. Reviewer's rule for two years (computed, 22 laws, one cohort): move towards the tariff by at most a small multiple of one plus half the difference between the years; worst price 0.80 against own experience's 1. So a small gain over doing nothing, for every law tried, needs the claims history, not only the mean (since then proved for another rule, 0.93: Finding 176).
   *Why.* (a) The small cohort is either near enough that the average is best or a little too far; its own noise hides which. The two levels, near `√n` standard errors, are three apart, and that changes the squared distance, so what the wrong choice costs, by about `6√n`. (b) One outlying mean is either a rare claim or a real level. The data are the same, so a rule with a bounded loss must believe every outlier, and then it pays for all of them.
   *So floor and ceiling meet in order for normal noise*, at `√J`: worst case over volumes and levels, among rules that choose one `k`, given tariff, known `σ²` (both sides in Lean). With a fitted average the floor should move by a bounded amount (by hand, a sketch). The constants do not meet: computed, the best floor found is 0.35 to 0.56 times `√J` (`J` = 10 to 1000, volume ratio 20 or more; levels drawn from one of two populations, best one-`k` rule for that draw, on a grid; rerun once) and the score's worst price 0.9 to 1.4 times `√J`.
   *What (b) means for 167:* a guarantee must depend on the kurtosis, up to `J`. The laws in (b) have kurtosis `K² → ∞`; at a fixed kurtosis well above `J` the price is already of order `J` (hunter's lottery example, computed: 0.37J at kurtosis 100 and 10 cohorts).
   *Limits.* The law in (b) is known to the reader of the theorem but not to the rule, and changes with it; the noise's size is known. In (a) the volumes are far apart; how the floor depends on the volumes in general is 169 and open.
   *Prior art:* the two-point method is standard; no lower bound for choosing one `k` was found (eight searches, abstracts).
   *Reviewed* by an agent that had not written it: no Lean statement false. As first written, (a) was said to bind every method and (b) every method whatever it sees; both were too much and are corrected, with the reviewer's counterexample.
   *Credit:* not found (register N47); closest work logged: Bahadur & Savage (1956), Hansen (2015), Weinstein, Ma, Brown & Zhang (2018), Bellec & Yang (2019).
   <!-- novelty: N47 2026-12-24 -->
169. **The mean error has one valley in `k` when the largest volume is at most four times the smallest; beyond four it can have two** (2026-12-24; roadmap §2m item 1; `Selection/OneValley.lean`; → 167, 168).
   A border read off the volumes, for any number of cohorts; it shows no gain, it says when the mean total error, which nobody observes, can have two valleys as a function of `k`. Independent cohorts, one noise variance per unit of volume, any claims law.
   **Claim** (Lean). (a) If `max w ≤ 4 min w`, then for all levels, given tariff or volume-weighted average, the mean total error at `k₂` is at most the larger of those at `k₁ < k₂ < k₃`: it falls, then rises, or does only one of the two. (b) Given tariff: for every ratio `r > 4` there are a number of cohorts of volume `r`, one of volume 1, and a level such that the mean error at some `k` lies strictly above that at a smaller and at a larger one.
   *Small portfolios:* with two cohorts and a given tariff the border is 6.17, with 10 it is 4.3 for one small cohort among equal large ones (computed). Two cohorts of volume 1 and 10, the small one 1.21 of its own standard errors from the tariff: valleys near `k` = 1.2 and 36, equally deep, the hill between them only 3.7 % higher (Lean example for the hill): missing the better one costs almost nothing there. With the volume-weighted average the border also tends to 4 (reviewer, computed, one small cohort: 6.6, 4.4, 4.04 at `J` = 3, 10, 100).
   *Why it matters here:* two valleys of nearly the same depth, far apart, are what the floor in 168 is built on; that they are the whole reason is an interpretation. Computed (exploration, a hunter's search with the score, normal noise, script not kept): worst price at volume ratio 1, 2, 3 near 1.7, 2.0, 3.5 cohorts' noise up to `J` = 1000, at 5 and above it grows like `√J`; the reviewer's rough check gave 1.7, 2.4, 3.0 (±0.3) at `J` = 100. **Guessed**, not proved: below 4 the price is bounded for all `J`. The guess needs a bound on the kurtosis: with a free claims law 168 (b) holds for equal volumes too.
   *For practice:* real volumes usually spread by more than four. And the *score* from one data set can have two valleys below four too (reviewer: volumes 1, 1, 1, 4, 4 with standardized squares 2.9 and 0; also at ratio 3). So always search the whole curve, not only downhill from a start.
   *Prior art:* that the true error of ridge regression can have two valleys is known (Yilmaz & Heckel 2022, for features on different scales; read in part by the reviewer), and that its cross-validation loss can (Stephenson, Frangella, Udell & Broderick 2021, abstract). The border four was not found (four searches).
   *Reviewed* by an agent that had not written it: no Lean statement false, 12,000 random portfolios within a factor four without a second valley; the claim about searches for `k` and the prior art were wrong and are corrected.
   *Credit:* not found (register N48); closest work logged: Stephenson, Frangella, Udell & Broderick (2021).
   <!-- novelty: N48 2026-12-24 -->
170. **Own noise variances break Fay–Herriot's factor 4 for the total, and a correlation can; scaling the adjustments back to a budget restores it for any fit** (2026-12-24; roadmap §2m item 2; `Selection/OneCohort.lean`; → 164, 165).
   A cap on a loss, from two cohorts on; with own variances the factor 4 is passed from 11 cohorts (noise ±1, Lean), from 7 with normal noise (computed).
   **What survives** (Lean). For any working noise table (own variances, correlations), any level covariance and any tariff, the credibility rate moves cohort `j` by at most `√Q` of its working standard errors, `Q` the weighted spread; `Q ≤ J − 1` with the Fay–Herriot root on that table. (The BLUP; for the blend with correlations the same bound by hand.)
   **What breaks.** (a) *Own noise variances, even known and with equal volumes* (Lean, `rateAt_le_of_isRoot` read with variances `1/w`): one cohort with noise variance 1, level `√(J−1) − 1`, the others with very small variances: in every data set with all noise within one standard error the cohort's rate is at most any `δ > 0` once the others are quiet enough, so its error is at least about `(√(J−1) − 1)²` own noise variances. As a mean this is for noise ±1: above 4 from `J` = 11. The root measures in the working noise, where the quiet cohorts count as much as the noisy one; the total is measured in volumes. With normal noise (computed, repeated by the reviewer): 3.3, 6.8, 14.8, 40.6 times own experience's mean error at `J` = 5, 10, 20, 50.
   (b) *One common correlation, known and right, with unequal volumes* (computed): one very large cohort and `J − 1` small ones all shifted alike, read as common noise. At `ρ` = 0.6, `J` = 10 and 20: 6.6 and 12.5 times own experience's mean error with rare large claims (2 % of data sets), but only 2.7 and 4.5 with normal noise (the BLUP; the blend 2.0 and 3.0). (The draft had 5.7 and 11.8, from data without noise, not a mean.) With equal volumes and variances a common correlation is harmless (factor 4 holds; by hand).
   (c) *One-step MINQUE*, the default's own `τ̂²`: no guarantee without correlations (164), and the full fit showed none (computed, `J` = 3: 2.8, 31, 330 times own experience's as the other volumes grow by 100).
   **The least change** (Lean). Let `G = Σwⱼ(rateⱼ − yⱼ)²` and `B` a budget. Multiply **all** adjustments by `min(1, √(B/G))`. Then for any rates, however fitted (measurable), any claims law with finite variance, any correlation between cohorts: if `E B` is at most own experience's mean loss `A`, the mean loss is at most `4A`; and in every data set where own experience's loss is within the budget the limited rates have at most the error of the unlimited ones. A usual budget: the sum of the cohorts' own unshrunk noise estimates `Σsⱼ`, in the same units as the loss, and unbiased for `A` when each cohort has one level, at least two years, uncorrelated years and variance inversely proportional to volume.
   *Cost in ordinary portfolios* (exploration, a hunter's simulation, gamma claims, 1000 draws, budget `(J − 1)` times the mean `sⱼ`, a little less than `Σsⱼ`): in 48 ordinary worlds the limit binds in 1 to 31 % of data sets and changes the error by −0.6 to +1.4 points of own experience's; in 24 far-out worlds by −0.1 to −195 points, more than 23 in 11 of them. *Confirmed on fresh draws under a protocol (S234, 2026-12-24):* at most 1.3 points worse than the default in 48 ordinary worlds; better in 30 of 32 far-out ones, clearly so (mean −91) only where volumes are very unequal, and in 27 of those 32 still worse than own experience. That study did not test noise estimates that are wrong on average.
   *Limits.* The budget is a sum over cohorts, so it protects the total, not a cohort (171).
   *Reviewed* by an agent that had not written it: no Lean statement false; the correlation figures, the far-out range, the budget's conditions and the meaning of "noise within one standard error" were wrong or missing and are corrected.
   <!-- novelty: N49 2026-12-24 -->
171. **One cohort: Fay–Herriot can move it `√(J−1)` standard errors; a limit of `c` standard errors keeps every cohort within `(1 + c)²` of its own experience's error, for any fit** (2026-12-24; roadmap §2m item 3; `Selection/OneCohort.lean`; → 164, 170).
   A cap on one cohort's loss, for any number of cohorts; no gain is shown. `c = 1` guarantees four times own experience's error, `c = 2` nine times.
   **Claim** (Lean). (a) *How badly.* `J ≥ 3`, one cohort of volume 1 at level `√(J−1) − 1`, the others large at 0, `σ²` known, in every data set with noise within one standard error the Fay–Herriot rate is at most any `δ > 0` once the volumes are large enough, so its error is at least about `(√(J−1) − 1)²` own noise variances; as a mean, for noise ±1, that many times its own experience's: 4 at `J` = 10, 81 at 101. Normal noise (computed): 2.0, 6.8, 23, 86 at `J` = 3, 10, 30, 100. Never more than `(1 + √(J−1))²` (by hand from 170's Lean bound, any law, if `E s ≤ σ²`).
   (b) *A limit that protects each cohort.* Any rate, moved at most `c√(sⱼ/wⱼ)` from the cohort's own experience, has mean squared error at most `(1 + c)²` times own experience's, if `sⱼ` is right on average *for that cohort* or below: any claims law with finite variance, any dependence, whatever the rate came from. With a pooled `s` a cohort quieter than the pool is protected less. `c = 1`: four times, cohort by cohort, so also in total.
   (c) *What it costs.* In every data set the squared error rises by at most `(|own error| − c√(sⱼ/wⱼ))₊²`: nothing unless the cohort's own noise exceeds the limit. So on average at most one own noise per cohort for any law; with normal noise and known variance 0.151, 0.046, 0.0115, 0.0004 of one at `c` = 1, 1.5, 2, 3.
   *With estimated `sⱼ`* (computed, `c` = 2, five years): normal 0.013 with a pooled `s`, 0.05 with the cohort's own; gamma with coefficient of variation 1 a year 0.03 and 0.08; lognormal with 3: 0.19 (20 cohorts; 0.34 with 100, reviewer) and 0.05. Pooled is cheaper for light tails, own for heavy ones.
   *In total* (computed, Fay–Herriot, normal, `J` = 100, `c` = 2): +0.85 cohorts' noise at equal levels, about 0 at `z ≈ 1/3`, −21 with one cohort ten standard errors out.
   *Against the average:* a rate between own experience and the average **used** loses at most one own noise more than that average, on average (by hand). Not so against the volume-weighted average, nor for the BLUP with correlated noise, which leaves the interval (computed, `J` = 100, `ρ` = 0.5: 13.9 against own experience's 1 and the average's 0.02).
   *Can an actuary read the limit off the data?* The standard error, yes; `c`, no. It is a choice: how many times its own experience's error one is willing to risk for a cohort, `(1 + c)²`. No choice of `c` from the data is offered. The worst cost of `c = 2` is about 1 % of the cohort's own noise with known or pooled variance and normal noise, 5 % with its own five-year estimate, up to 34 % seen for heavy tails. With the Fay–Herriot root and the same `s` it never binds below six cohorts. The limited rates no longer add up to the total; one common shift *before* the limit repairs that and keeps (b) (by hand).
   *Prior art:* limited translation, Efron & Morris (1971, 1972), for normal noise and equal variances; the rule is theirs, and that one unusual unit can lose about a quarter of the number of units under James–Stein (1972, read in full, §10ee). Any law, any base rule: a few lines.
   *Reviewed* with 170: no Lean statement false; costs recomputed; the answer on reading the limit off the data was too rosy and is rewritten.
   *Credit:* short step (Efron & Morris (1972); register N49); closest work logged: Dey & Berger (1983).
   <!-- novelty: N49 2026-12-24 -->
172. **Finding 165's bound `2J + 1` is false for some skewed laws, and a modified stated error is safe on average with `σ²` estimated under normal noise** (2026-12-24; roadmap §2m item 4; `Distribution/StatedErrorGamma.lean`; → 164, 165).
   Fay–Herriot credibility can cost slightly more than `2J + 1` cohorts' noise, only in extreme portfolios from 56 cohorts on; the proved cap below `4J` (164) stands for any number of cohorts. Neither shows a gain. The stated error is for any number of cohorts and useful only when the true error is well above four cohorts' noise.
   (a) *The bound* (by hand; computed). Independent cohorts, known `σ²`, the volumes growing geometrically, a rare large claim in each: the excess over `2J` grows at least like `(1/3) ln J`, in the limit of very large ratios between neighbours. The construction: one very large cohort at level 0; for the others, with `r` cohorts still without a
   large claim, `q = 1/(3r)`, level `1 + q`, noise `−q` with probability `1/(1 + q²)` and `1/q` else, in own standard errors. If nobody has a large claim all standardized means are 1, the spread is exactly `J − 1` and `τ̂² = 0`; the first large claim takes the whole spread and frees the rest. Limit values: first failure at `J` = 206 with these laws, at 56 with
   optimized laws and levels. In the real model, optimized laws (reviewer, exact over the first two large claims, the rest sampled): `J` = 101: 202.85, 203.01, 203.08 at ratios 10, 30, 100 against 203; `J` = 301: 603.33 and 603.43 at ratios 5 and 10 against 603.
   *Not a pricing case:* a ratio of 5 between neighbours over 300 cohorts is a spread of `5³⁰⁰`, the claims are about `1/q` standard errors, and the excess is under 1 on 603. For `J` up to 6 the bound held with 1.0 to 1.6 to spare in every search. With equal volumes it holds for any law (165, by hand). The best bound proved for any law is 164's `(√J + √(J − 1))²`.
   (b) *The stated error with `σ²` estimated.* Independent normal own means with variance `σ²/wⱼ`, one `σ²`; `s` independent of all of them with `f s/σ² ~ χ²_f`, `f` known. Let `h(s)` be the total pull `Σpull` on the same own means when both the noise table and the root are recomputed with noise estimate `s`. Then
   `s(J + 4) + D − 2s∫₀¹ h(s u^{2/f}) du` is on average at least the true total error given the levels, and at most `4σ²` above it. **Lean:** `E s∫₀¹h(s u^{2/f}) du = σ²E h(s)` for any bounded measurable `h`. By hand: Stein's identity of 165 given `s`, and putting the two together. To compute the integral: refit at about 20 values of `u`.
   *Checks.* 32 settings: 2.3 to 3.9 above; reviewer, 4 settings, 40,000 draws: 2.7 to 3.0 (± 0.1). 165's version, with `Σpull` at `s` itself, was 6.6 too small at `J` = 20, `f` = 2 and 13.9 at `f` = 1.
   *Limits.* Correlated years make `s` and the own means dependent: not covered. One portfolio's value varies much; only the mean is safe. Skewed claims with `s` from the same cells: no failure of the mean in the 64 settings tried (milder than 165's failures at coefficients of variation 2 and 30 a cohort); no guarantee.
   *Reviewed* by an agent that had not written it: the recursion and the identity were re-derived; "it needs a ratio of 100" was false and the laws behind the simulated figure were not named.
   *Prior art:* the chi-square identity behind (b) is classical (Tsukuma & Kubokawa 2007, §10dg); this use of it was not searched for.
173. **A number computed from the data that shows credibility beating own experience, on average over the claims' chance, for any claims law** (2026-12-24; roadmap §2n item 1; `Selection/GainCertificate.lean`, `GainKurtosis.lean`, `GainPortfolio.lean`; → 164, 165, 167, 174).
   The first bound here that shows a **gain** and not only a cap on a loss, for skewed claims too. For a cautious `k` (a quarter of the right one) it usually says yes from about 100 cohorts with equal volumes, 100 to 300 with volumes 1 to 5; for the right `k` from about 300 to 1000 or more with normal or gamma claims, hardly ever by 1000 with lognormal ones; with a rare large claim hardly ever before 1000 (computed, five years). A yes means more than zero: the gain shown is often a small part of the true one. "Gain" means the average over the claims' chance with this portfolio's levels held fixed: not over portfolios, and not what was realised here (that needs (e)). It covers one `k`, or any table of credibilities, **fixed before looking at these data**.
   `J` cohorts, volumes `w`, own means `y`, their volume-weighted average `ȳ` from the same data, levels any fixed numbers; own means uncorrelated, variance `σ²/w`, no other condition on the law. `c = k/(w + k)` is what is taken off own experience, `H = w/Σw`; error `Σw(rate − level)²`.
   **Claim** (Lean). (a) *On average.* The mean gain over own experience is `σ²S − Σc²a²`, `S = Σ(2c − c²)(1 − H)`, `a² = w(level − average level)²`; so `2sΣc(1 − H) − X`, `X = Σc²w(y − ȳ)²`, is unbiased for it if `s` is for `σ²` (the drop in Mallows' score; the last step by hand). One portfolio's value can have the wrong sign: with independent cohorts its spread is of order `√J` cohorts' noise and grows with the kurtosis.
   (b) *With a stated error, any law.* `L = σ_L²S − (√X + t·c_max·σ_L)²`, `σ_L²` a number that exceeds `σ²` with probability at most `β`. Except with probability `1/(1 + t²) + β`, `L` is not both positive and above the mean gain at these levels. `t = 6.25` and `β` = 2.5 % give 5 %. No bound on skewness or kurtosis, no independence of the cohorts' own means.
   (c) *`σ_L²` for any law.* From independent unbiased own estimates `sⱼ ≥ 0`: the largest `x` with `Π(1 + η(sⱼ/x − 1)) ≥ 1/β`, any `η` in [0, 1] fixed in advance. So with (c) the `sⱼ` must be independent between cohorts after all, and each cohort needs two years.
   (d) *Smaller `k`.* If `k₀` is at most the smallest volume, or the largest volume at most five times the smallest, a gain at `k₀` is a gain at every smaller `k` fixed in advance, at least `(k(w₁ + k₀)/(k₀(w₁ + k)))²` of it (`w₁` the smallest volume). So one yes at `k₀` covers all of them.
   (e) *With a kurtosis bound.* `K ≥ 2` at least the kurtosis **of the own mean** minus one (`Var(w(y − level)²) ≤ Kσ⁴`), for independent own means and a relative standard error `r` for an unbiased `s ≥ 0`: `L = (2Σc(1 − H) − m)s − X`, `m = t(√(KΣc⁴) + 2c_max√S + 2rΣc(1 − H))`, error `1/(1 + t²)`, so `t = 4.36` for 5 %. With `m = t(2√(KΣc²) + 2√S + 2rΣc(1 − H))` the same holds for the gain **realised in this one portfolio**, not only its mean. In large portfolios `L` misses only of order `√J`, while (b) misses a fixed share.
   (f) *Against another table, or the average.* (b) and (e) hold with own experience replaced by any table `d ≤ c` that takes off at most as much in every cohort: `c²` becomes `c² − d²`, `2c` becomes `2(c − d)`, `c_max` becomes `√max(c² − d²)`; (e) then needs `t√max(c² − d²) ≤ √S` or `Σ(c − d)(1 − H) ≤ S`, which holds by itself for `d = 0`.
   The other way, less weight on the average than now, `c ≤ d` (`d = 1` the average itself): let `C = Σ(d − c)(1 − H)`, `S = Σ((1 − c)² − (1 − d)²)(1 − H)`, `m = t(√(KΣ(d² − c²)²) + 2√(max(d² − c²)·S) + 2rC)/(1 − tr)`, `tr < 1` (at 5 %: `r < 0.23`). The test `Σ(d² − c²)w(y − ȳ)² > (2C + m)s` says yes with probability at most `1/(1 + t²)` when the mean gain is zero or less. No such test exists without some assumption on the law's tail or shape (174).
   **How large a gain (b) can show** (by hand). Even with `σ²` known and many cohorts not all: equal volumes, level variance `τ²` in own noise: the best `c` shows `1/(2 + τ²)` of own experience's error against the true best `1/(1 + τ²)`, so between half and all of it. 174 shows that no law-free number on the own means alone can do better.
   *Computed* (`notes/gain_shown.py`, seed 20261224, 400 portfolios a cell, five equal years, normal levels, credibility of the right `k` about 0.5 or 0.7, `η` = 0.2, 5 % in all; illustration, exploration). Share of portfolios with a yes from (b), and mean gain shown over true gain, `J` = 100, a quarter of the right `k`, equal volumes, credibility 0.5 / 0.7: normal 100 % / 100 %, 0.41 / 0.58; gamma of skewness 2 100 % / 100 %, 0.34 / 0.51; lognormal σ = 1 97 % / 100 %, 0.16 / 0.30; a 2 % rare claim 16 % / 39 %, 0.01 / 0.05. Volumes 1 to 5: normal 49 % / 100 %, lognormal 5 % / 82 %. The right `k`, equal volumes, normal: 0 % / 4 % at 100, 4 % / 82 % at 300, 97 % / 100 % at 1000 (0.11 / 0.37 of the gain). True gain with equal volumes: quarter `k` 32 % and 16 % of own experience's error, right `k` 50 % and 30 %. No wrong yes for (b) in the 128 cells, at most 0.25 % for (e) with the true kurtosis: both are cautious. (e) beats (b) only with many cohorts (300 to 1000), then also for the rare claim, never for the lognormal; with the normal values put in for `K` and `r` a counterexample hunter saw 16 % errors (script not kept) at a nominal 5 % (lognormal σ = 1.5, 400 cohorts, `c` = 0.02).
   *Assumptions in pricing data.* Common: unequal volumes, skewed claims, few years. Not common: one `σ²` for all cohorts. If own variances differ and are unknown the guarantee is lost (174). A common year shock breaks it, even one that moves all cohorts alike, unless the year effect is first removed from the `sⱼ`: it inflates them all (reviewer, computed: 79 % wrong yes with a shock of twice the yearly noise, 200 cohorts).
   *A `k` chosen on the same data:* Finding 179. (Corrected 2026-12-24: this line said that (d) helps only for `k` fixed in advance; (d) is about the levels, so under its condition a yes at a fixed `k₀` covers every smaller chosen `k̂` too, for the gain a fixed `k` of that size would have.) How much of the silence is unavoidable: Finding 180. For a score-chosen `k̂` 167 gives, under its kurtosis bound: mean gain at least the best fixed `k`'s minus `C(κ)√J` cohorts' noise and a constant.
   *Reviewed* by an agent that had not written it: no Lean statement false or empty; in nasty cases (eight laws, 2 to 200 cohorts, true gain just below zero) the errors stayed below the stated ones. The draft's margin in (f), its line on year shocks and its first sentences were wrong or too kind and are corrected.
   *Prior art:* Trippe, Deshpande & Broderick (2022): the same question for the realised gain with normal noise and known variance. (b) and (c) combine Cantelli's inequality with a betting bound for a mean; not searched for beyond credibility and shrinkage (§10dj).
   *Credit:* not found (register N50); closest work logged: Liski (1982), Beran & Dümbgen (1998), Romano & Wolf (2000), Trippe, Deshpande & Broderick (2022).
   <!-- novelty: N50 2026-12-24 -->
174. **What no data can show about credibility's gain when the claims law is free** (2026-12-24; roadmap §2n item 1c; `Selection/GainLimits.lean`; → 168, 173).
   Impossibility, for any number of cohorts and years: no honest test, whatever it computes from the separate years, can show that a rule beat own experience **in this portfolio**, or that credibility beats **the average**, if rare large claims of any size are allowed. For the mean gain over own experience such a test exists (173); one that uses only the own means can show only part of the gain (d).
   **Claim** (Lean). (a) *Any data fit any levels.* For any table of cohort-year means and any levels there are independent claims laws, with one `σ²` per unit of volume and finitely many values, that give exactly these data with probability as near 1 as one likes. (The rare claim that makes the mean right did not happen.)
   (b) *This portfolio.* Any rule `R` against own experience: a test that wrongly says "`R` has the smaller total error here" with probability at most `α < 1` in every such world never says so. The levels may have been the own means themselves.
   (c) *The average.* A test that says "the levels differ" with probability at most `α < 1` in every such world with equal levels never says so. With equal levels every credibility loses to the average (Lean, `gain_equal`).
   (d) *The mean gain over own experience: a ceiling.* From the own means only, `σ²` known: a law-free lower bound that is wrong with probability at most `α < 1` is, in every data set where it is positive, at most `σ²S − X` of 173: the gain if the seen differences were all real. On average `σ²S − X` is the true gain minus `σ²Σc²(1 − H)`; with equal volumes and the best `c` it is what 173 (b) reaches with many cohorts if `σ²` is known.
   (e) *How much kurtosis costs.* Even if the law is known to be one rare claim of ±`B` standard errors of the own mean (kurtosis `B²`), a test on the own means of the gain in this portfolio, honest at level `α`, needs `J ≥ (B² − 1)ln(1/α)` cohorts to be able to say yes at all: at 5 % 24 cohorts at kurtosis 9, 297 at 100. 173 (e) needs `J` of the same order in the kurtosis.
   **An extra assumption that is enough** (that it is the least is not shown). For the gain in this portfolio and for the average: a bound on the kurtosis (173 (e), (f)), which must come from outside, since the data cannot give it. For the average there is another: if all cohort-years are independent with **one common** law, equal volumes and no year effect, shuffling the years between cohorts gives an honest test of equal levels for any law (classical permutation test; by hand), so a yes says that some large enough `k` beats the average; it does not say which. The worlds in (a) let the law differ from cell to cell; if it may differ only between cohorts (equal volumes, a cohort's years independent with one law), a test as in (b) says yes in any world with probability at most `2α` (by hand, reviewer); with one common law (b) is open.
   For the mean gain over own experience: one common `σ²` per unit of volume. *By hand:* if own variances may differ and are unknown, a test honest at `α` for every law says yes in **any** world with probability at most `αe^{2/c − 1}` when all cohorts have the same `c` (in general `αe^{2/(c(1 − H)) − 1}` for any one cohort): `2.7α` at `c = 1`, `4.5α` at 0.8; for small `c` this says little.
   *Prior art.* Bahadur & Savage (1956): no useful test of a mean over all laws; the hiding of a rare event is theirs, the use for credibility's gain a few lines.
   *Reviewed* with 173: no Lean statement false; the draft's "never" for cohorts whose years share one law was false (a test can be honest at 6 % and say yes for one table) and is replaced by `2α`.
   *Credit:* not found (register N50); closest work logged: Bahadur & Savage (1956), Leeb & Pötscher (2006), Trippe, Deshpande & Broderick (2022).
   <!-- novelty: N50 2026-12-24 -->
175. **Finding 167's repair: with each cohort's own noise estimate in the score, own noise variances are allowed, and the leading constant needs no kurtosis** (2026-12-24; roadmap §2n item 2; `Selection/ScoreOwn.lean`, `Selection/OwnYears.lean`; → 167, 170).
   A cap on a loss, never a gain. As a number it is smaller than own experience's whole error only from about 510 cohorts (five years) or 640 (two years) with equal, normal noise; about 2100 and 4300 when claims are as rare as one year in a hundred; when the noise differs `V/v_max` must reach these numbers, not `J` (all by hand). It covers methods that choose **one** `k` for all cohorts, by this score; they see each cohort's own mean and its own noise estimate from at least two years. About the mean over the claims' chance at fixed levels, not one portfolio or one cohort.
   `J` independent cohorts, volumes `wⱼ`, own means `yⱼ = μⱼ + εⱼ`, `Var εⱼ = vⱼ/wⱼ` with **any** `vⱼ`; loss `Σwⱼ(rateⱼ − μⱼ)²`, summed over the cohorts; `V = Σvⱼ` is own experience's mean loss, `v_max` the largest `vⱼ`. `sⱼ ≥ 0` is cohort `j`'s own unbiased estimate of `vⱼ`, in any dependence on `εⱼ`; `k̂` chosen by a measurable rule. `κ₁`, `κ₂`, `V` and `v_max` must be known or bounded to use the number.
   **Claim** (Lean). (a) Let `k̂` minimize `Σwⱼ(rateⱼ − yⱼ)² − 2Σcⱼ(1 − wⱼ/Σw)sⱼ`, `cⱼ = k/(wⱼ + k)`, the average volume-weighted from the same data. Then for every fixed `k`, 0 and infinity included, all volumes and levels
   `E loss(k̂) ≤ E loss(k) + 2√(72 + 8κ)·√(V·v_max) + (6 + 29(κ₁ + κ₂))·v_max`,
   with `E(wⱼεⱼ² − sⱼ)² ≤ κvⱼ²`, `Var(wⱼεⱼ²) ≤ κ₁vⱼ²`, `Var sⱼ ≤ κ₂vⱼ²`. A tariff fitted by volume-weighted least squares in `q` columns: `6q` for 6 (own-noise form), the score then with one minus the cohort's leverage in place of `1 − wⱼ/Σw`; given tariff `q = 0`.
   (b) *No kurtosis in the leading term.* If the cohort has `T ≥ 2` independent years of equal volume and `sⱼ` is the usual estimate, `κ = 2T/(T − 1) ≤ 4` for **every** claims law with a variance, years with unequal variances included: `wε² − s` is a sum over pairs of different years. The kurtosis enters only through `κ₁`, `κ₂`, in a term that does not grow with the number of cohorts but can be large: `6 + 29(κ₁ + κ₂)` is 78 at five years and 122 at two with normal noise, about 1200 and 2900 when a year has excess kurtosis 97 (a claim in one year of a hundred; by hand). The whole bound needs a finite fourth moment; only `κ` does not. Put together for a portfolio with `T` years a cohort: `integral_ownScore_years_le`.
   Leading constants with equal `vⱼ`: 20.4 at two years and 19.2 at five, against 21.6 and 20.2 for 167's pooled version with normal noise; the fixed term is larger (122 and 78 against 98 and 63), so this bound is the smaller one only from about 400 and 230 cohorts.
   *Order.* `√(V·v_max)` is `√J` cohorts' noise when no cohort's noise dominates, and up to `V` when one does. By hand it is the exact worst-case order for this score (one tiny-volume cohort with `v = M`, `J` equal ones with `v = 1`, `M = √J`: the price grows like `J^¾`); computed for `J` = 100 to 6400, normal, three years, the ratio to `√(V·v_max)` falls from 0.45 to 0.34, towards a limit of 0.32 by hand. If every level lies within a fixed number of its own standard errors of the average, the order is at most `√Σvⱼ²` (by hand).
   *Why pooling fails and this does not.* With a pooled `s` the errors `vⱼ − s` of all noisy cohorts have the same sign and add up to order `J`; own errors are independent and add up to `√J`.
   *Computed* (hunter, exploration; seed 20261224, 5000 draws, `J` = 200, prices in units of `√(V·v_max)`). 167 (i)'s portfolio where pooling fails (half small with twice the pooled noise, half very large and quiet), `T` = 2 / 3 / 5: own variances 0.16 / 0.13 / 0.10 against pooled 2.57 / 2.54 / 2.54 (normal); gamma 0.18 / 0.13 / 0.11, lognormal 0.15 / 0.12 / 0.10. Ordinary portfolios (levels' sd 0.5), equal `v`: own 0.20 / 0.16 / 0.13 against pooled 0.18 / 0.15 / 0.13 (normal), lognormal 0.07 against 0.23 / 0.19 / 0.16. With `v` spread (log-sd 0.7) and normal noise pooled was cheaper at 2, 3 and 5 years (0.12 / 0.09 / 0.08 against 0.15 / 0.12 / 0.10); with gamma and lognormal claims own was cheaper. Portfolios built to be bad cost own up to 0.8 (normal, `J` = 200); in the reviewer's random search (1281 settings) the largest was about 1.4 (rare claims, `J` = 5, standard error 0.18). Pooled is not safe against own experience either: 1.74 `V` in one portfolio (`J` = 800, 80 % of the cohorts almost without noise, the rest very large and noisy; normal, three years).
   *What it needs.* (i) Independent cohorts; a common year shock is Finding 177. (ii) `sⱼ` right on average: a bias `bⱼ` adds `2Σ|bⱼ|` directly (by hand); a positive bias also enlarges the other two terms, by an amount not worked out. So shrinking the `sⱼ` towards each other gives up part of the guarantee. (iii) Independent years: with a correlation `ρ > 0` between a cohort's years the `sⱼ` are too small and the score takes off too little (computed, `T` = 5, `ρ` = 0.2, normal: 0.37 `V` lost with equal levels, `J` = 800; 0.63 `V` with one small cohort away from the others, `J` = 200). Against own experience this bias costs nothing (by hand), but `κ` is no longer `2T/(T − 1)`: the kurtosis of what the years share comes back into the leading term. (iv) For (b), equal year volumes; with unequal ones kurtosis returns in `κ` for the usual estimate (computed, three years of volumes 2, 3, 4: 58 at a claim probability of 0.001). Another unbiased estimate from the years' pairwise differences avoids it in many cases with three or more years (reviewer, computed; not followed up). Common in pricing data: own variances that differ, skewness, few years. Not common: equal year volumes, no year effect.
   *Not in Lean:* the sharp order, the bias, the correlated years, the values of `κ₁` and `κ₂`.
   *Since then:* Finding 178 drops the kurtosis term, at the price of a constant that grows slowly with the spread of the volumes.
   *Reviewed* by an agent that had not written it: no Lean statement false, the bound held in 1281 random settings (largest price 3 % of it); the number of cohorts for skewed claims, the comparison with 167, the bias and the correlated years were too kind in the draft and are corrected.
   *Prior art* (§10dj): 167's; for unequal unknown variances Galtchouk & Pergamenshchikov (2009), Spokoiny & Willrich (2019), abstracts only.
   *Credit:* short step (register N51); closest work logged: Kneip (1994).
   <!-- novelty: N51 2026-12-24 -->
176. **With the variance of its mean known, two separate years beat own experience's guarantee for every claims law: the worst price is at least 7 % lower for a cohort with a given tariff, and it adds up** (2026-12-24; roadmap §2n item 3; `Selection/YearsGuard.lean`, `Selection/OwnYears.lean`; → 168).
   Settles the reviewer's computed 0.80 of Finding 168. A smaller guaranteed loss against the best fixed credibility, for any number of cohorts from one on; it does not show that credibility gains in a portfolio, and for some cohorts the rule is worse than own experience (below). About the mean over the claims, not one portfolio's outcome. The rule sees the separate years, the given tariff and the variance of the cohort's own mean.
   One cohort at distance `μ` from a given tariff, `T ≥ 2` independent years of equal volume, any laws with a variance (they may differ between the years); `y` the mean of the years measured from the tariff, `v` its variance, **known**; `S` the usual estimate of `v` from the years. *Price* of a rule: its mean error minus that of the best fixed credibility for this `μ`, `vμ²/(v + μ²)`. Own experience's guaranteed price is `v`, and by 168 (b) no rule on `y` alone has a smaller one.
   **Claim** (Lean). (a) The rate `y − (9/50)·y·b/(b + y²)`, `b = 4v + S`, has price at most `0.93v` for every `μ`, every `T ≥ 2` and every such law.
   (b) *It adds up.* Many cohorts, each with a given tariff, two or more years each (the number may differ) and a known `vⱼ`, any weights `wⱼ ≥ 0`: the weighted mean error is at most that of any table of fixed credibilities, one per cohort, plus `0.93Σwⱼvⱼ`. The cohorts may depend on each other.
   *Why.* A rare large claim that moves the mean also moves `S`, to about `y²`; then the step `y·b/(b + y²)` is of the size of the noise itself, in its direction. If the cohort really lies far out, `y²` is large and `S` is not, and the step is small. Behind 0.93 are three bounds on the mean of noise times step (before the factor 9/50): at least `0.4125v − |μ|√v`, at least `−μ²/4` and at least `−(161/144)v`. At the tariff this proves a mean error lower by at least `0.108v`; far from it, one higher by at most `0.443v`.
   *How much can be gained* (hunters; by hand unless said). 0.93 is what the proof gives. The largest price found for this very rule is `0.8281v = (1 − 0.09)²v` (reviewer, computed: two- and three-point laws, `T` = 2, 3, 5, 10, at 10 two-point only). It is the limit of one rare claim at the tariff, so no proof can give this rule more than 17 %. For the form `y − η·y·b/(b + y²)`, `b = λv + S`, the best found was 9/16 at `T` = 2 (`η` = ½, `λ` 2 to 4, **computed** over two- and three-point laws on a grid; also seen at three and five years), and 9/16 is a floor for every rule at `T` = 2 and for every rule on `(y, S)` at any `T`. With normal noise even the floor is 0.368 for any `T`. So more years than two can help only a rule that uses more than `(y, S)`: open, between 0.368 and 0.5625.
   *What it needs.* (i) `v` known. At `T` = 2 without `v` no rule beats own experience (by hand); from three years on `λ = 0` works in the computations (0.86, 0.80, 0.77 at `T` = 3, 5, 10), not proved here; since then proved for a weaker step, with 0.982 (Finding 183). Too large a `v` has no bound. (ii) Independent years; uncorrelated ones are not enough (by hand: a rare event with `±K` in both years, the four signs equally likely; two years at `K` then look like a quiet cohort at level `K`). The level is the same in all years: a trend or a year effect common to the cohorts is not covered, except as independent mean-zero noise counted in `v`. (iii) The plain mean of the years. The theorem allows unequal volumes, but then own experience means the plain mean, which is noisier than the volume-weighted one. For the volume-weighted mean, larger of two years' shares 0.6, 0.8, 0.9, 0.95: this rule's price is 0.835, 0.89, 0.94, 0.97 (reviewer, computed, two-point laws), at `η` = ½, `λ` = 2 it is 0.58, 0.72, 0.84, 0.92.
   (iv) A given tariff. With the volume-weighted average of the same data (by hand, not checked numerically): measure each year from that year's portfolio average, compute `S` from these differences, use `vⱼ = σ²(1/nⱼ − 1/N)` (`nⱼ` the cohort's volume, `N` the total), and recentre the corrections to volume-weighted sum zero. The sum then loses at most `0.93(J − 1)σ²` more than any table of fixed credibilities. This also needs cohorts independent of each other, noise variance inversely proportional to volume, and each cohort's volume the same every year.
   *For practice.* Skewed claims, two or more years: common. Equal volumes every year, a known `v` and a given tariff: not common. Under normal noise (reviewer, computed) the rule lowers own experience's mean error by about 22 % for a cohort exactly at the tariff, where full weight on the tariff would remove all of it, by 3 % at two standard errors, and *raises* it by 4 to 6 % at three to five; for other laws it can be up to 19 % worse than own experience. So what falls is the worst regret against the best fixed credibility, not every cohort's error. The rule moves a cohort by at most 9 % of `√b`: a guard, not a credibility rule, and not a proposal for the default.
   *Prior art* (§10dj): shrinkage without normality needs symmetry and several means (Brandwein & Strawderman 1990; Bravo & MacGibbon 1988), abstracts only.
   *Reviewed* by an agent that had not written it: no Lean statement false, the bound not broken; what the rule costs cohorts away from the tariff, the wording of the three bounds, the fitted average and "any numbers of years" were missing or wrong in the draft.
   *Credit:* not found (register N52); closest work logged: Bravo & MacGibbon (1988).
   <!-- novelty: N52 2026-12-24 -->
177. **A year shock common to all cohorts leaves the price of choosing `k` as it was when the average is fitted, and breaks it with a given tariff** (2026-12-24; roadmap §2n item 4; `Selection/ShockPrice.lean`; → 154, 167, 170, 171, 175).
   A cap on a loss, never a gain; it helps from the same number of cohorts as 175 (about 500). It covers any rule whose rates all move by `a` when all own means move by `a`; the rule sees the own means and noise estimates that do not contain the shock. About the mean over the claims' chance *and over the shock*. In one year, with one shock, the differences between rules do move with `ξ` when volumes differ; `+ξ` and `−ξ` cancel only on average (computed, one cohort of volume 10⁴ at level 0 and 100 of volume 1 at level 1: price 1.3 at `ξ` = 0, 52 and 49 at −1 and +1 small-cohort standard errors against the best `k` for that shock, 1.6 averaged over ±1).
   All own means carry the same added shock `ξ`, mean zero, variance `Var ξ`: `yⱼ = μⱼ + εⱼ + ξ`. (For separate years: the same shock on every cohort in a year, and year volumes proportional between the cohorts.)
   **Claim** (Lean). (a) If `ξ` is independent of the rates the rule gives without it, the mean loss rises by `Σw·Var ξ`, the same for every such rule. So every difference between rules, and the price of choosing `k`, are those without a shock.
   (b) The rates at any `k` with the volume-weighted average of the same data are such rules, and the scores of 167 and 175 do not change with `ξ`. If `ξ` is independent of the cohorts' noise and the chosen `k` *together*, both bounds hold with the shock, word for word, for all `Var ξ`. No such rule reduces the added loss `Σw·Var ξ`.
   (c) *Given tariff: fails.* All levels on the tariff, volumes 1, own variance 1 known: `k̂` by the score costs at least `Jτ²/(1 + τ)` against the tariff, `τ = Var ξ`, any laws with the shock uncorrelated with the noise. So no bound of order `√J` for a fixed `τ`. (Computed, normal noise, shock ±√τ, `J` = 100, 8000 draws, seed 1: 51.0 at `τ` = 1, 909 at 10; the bound gives 50 and 909. With a normal shock about 66 and 923, reviewer.)
   **The noise estimates** must not contain the shock, and for 175 they must also be independent between cohorts and right on average for each. With a separate shock each year **neither usual own estimate qualifies**: the spread between a cohort's years contains the shock, and two-way residuals (year effect removed) tie the cohorts together and are biased when the variances differ. So with a year shock (b) covers 175 for known variances, or estimates from other data; for estimates from the same years only if the shock is the same in every year. 167 allows any dependence, so the pooled two-way estimate fits it when there is one `σ²` (by hand). Computed, `J` = 30, three years, equal volumes, levels ±1 own standard error, `Σw·Var ξ = J`, pooled estimates: the price is 1.75 without the shock, 8.16 with the spread between years, 1.75 with two-way residuals. *Since then:* 175's order holds with each cohort's own residual estimate although it does not qualify (Finding 182).
   **What survives when the correlation is fitted on the same data** (by hand). An added common shock: nothing to fit, the best linear rates with a fitted average, or a fitted tariff that contains a constant, do not change with the assumed `Var ξ`. 167: survives as in (b); not for correlation with unequal volumes (next). 170's budget and 171's limit per cohort: survive with any fitted correlation, since they hold for any rates, if the noise estimates are right on average or too low; the usual ones are (years uncorrelated, the shock included, which then also counts in "own experience's error"). With the year effect removed the total budget stays safe (without the correction `J/(J − 1)`, or with equal variances), but one quiet cohort's estimate is too high when the variances differ, so 171's limit can fail for it if the shock is small (reviewer, computed: 54 times own error against the limit 9, one quiet cohort of ten).
   **Where the shock is not common in this sense, order `J` returns** (computed, normal, `J` about 100; bounds by hand). Equal correlation `ρ` = ½, one cohort of volume 10⁶ and 100 of volume 1, equal levels: 14 with the right noise variance in the score, 34 with `(1 − ρ)` times it; 0.9 without correlation. A shock that multiplies the levels by ±10 %, one very large cohort at level 10 and 100 small ones at 11 (in small-cohort standard errors): 12.0, against 1.3 without the shock; with the small ones at 9 it is −7, so the sign depends on whether the small cohorts lie above or below the large one; equal volumes, levels 9 and 11: 1.8. (What restores a bound: Finding 181.) Year volumes not proportional between cohorts, a leftover shock of variance `h` (in units of a cohort's noise) with alternating sign, equal volumes and levels, `J` = 100: at least `J²h²/(J − 1 + Jh)` = 0.04 at `h` = 0.02 and 3.4 at 0.2; computed 1.1 and 7.9, against 0.8 without it. So of order `J` for a fixed `h`, and hardly visible at 0.02.
   *In pricing data* (judgement, no source) inflation, weather and reserving changes multiply claims rather than add to them, and volumes differ and change: so (b) is the good case, not the usual one. With unequal volumes and a fitted `k`, no correlation between `ξ` and the noise is not enough (by hand: with `Z` the part of `Σwⱼcⱼ(yⱼ − m)` at the chosen `k` that is uncorrelated with the noise, `ξ = −aZ` leaves every fixed `k`'s loss order as it was and raises the chosen one's by `2a·Var Z`); with equal volumes it is enough for the total.
   *Prior art:* that a common additive effect drops out of contrasts is classical; not searched further.
   *Reviewed* by an agent that had not written it: no Lean statement false; that no usual own estimate qualifies under a year shock, the portfolios behind the computed figures, and the averaging over the shock were missing or wrong in the draft.
178. **Choosing `k` with own noise estimates costs at most of order `√J` cohorts' noise for every claims law with a variance, if the volumes stay within a fixed factor: no kurtosis anywhere** (2026-12-24; roadmap §2o item 1; `Selection/AnyLaw.lean`; → 167, 175, 179).
   A cap on a loss, never a gain. As a number it is below own experience's whole error from 36 cohorts (five years) or 40 (two years) with equal volumes, and from about 380 or 320 (two or five years) with volumes 1 to 5, 500 or 430 with volumes 1 to 20; the same numbers for normal and for rare claims, since the law does not enter. (If the noise differs, `V/v_max` must reach them, not `J`.) It covers methods that choose **one** `k` for all cohorts by this score; they see each cohort's own mean and own noise estimate from at least two years. About the mean over the claims' chance at fixed levels, not one portfolio or one cohort; cohorts far from the average can do worse than with own experience.
   Setting and score as in 175: independent cohorts, any volumes, any levels, any own variances `vⱼ ≤ v_max`, `V = Σvⱼ`, average fitted on the same data. `R` = largest over smallest volume.
   **Claim** (Lean). (a) If `k̂`, chosen by a measurable rule, scores no worse than the fixed `k` and no worse than own experience, `E loss(k̂) ≤ E loss(k) + C·√(V·v_max) + 6v_max`, `C = 2(1 + √2)√((2 − 1/R)·ln(4R − 1)) + 4√κ`, `E(wⱼεⱼ² − sⱼ)² ≤ κvⱼ²`. With `T ≥ 2` independent years of equal volume and the usual estimate `κ = 2T/(T − 1) ≤ 4` for every law with a variance (`integral_ownScore_years_law_le`). No fourth moment is needed. `C` at `T` = 2 / 5: 13.1 / 11.4 (`R` = 1), 19.1 / 17.4 (5), 22.1 / 20.4 (20), 24.7 / 23.0 (100).
   (b) *Equal volumes*: `C = 4 + √κ` and `2v_max` instead, `k̂` the best of all `k`: `6√J + 2` cohorts' noise at two years, `5.6√J + 2` at five.
   (c) *With an error in the noise estimates.* The score may use other numbers `sⱼ ≥ 0` with `Σsⱼ ≤ Σtⱼ`, `tⱼ` as above; the price then grows by the mean of any bound on `2Σ(ĉⱼ − cⱼ)(1 − Hⱼ)(sⱼ − tⱼ)`.
   *The volumes must enter* (by hand and computed, hunter; `h1b/rare.py`, not kept in the repo). No constant times `√J` works for all volumes and all laws: volumes growing by a factor `M` from cohort to cohort, claims rare and one-sided (a rare claim of size `B` towards the average, `B²` growing with the volume, probability → 0), levels 2`B` from the average, one very large cohort. Extra loss over own experience in cohorts' noise 4.3 / 6.8 / 11.7 / 21.3 at `J` = 2 / 4 / 8 / 16 (`M` = 10): it grows like `J`. With a two-sided claim 1.8 / 2.9 / 5.2 / 9.7 (reviewer); with `M` = 2 or 4 it stays near 1. `C` grows like `√ln R`, which is of order `√J` there, so that growth cannot be dropped altogether; but it need not go on for ever: by hand any `k̂` that scores no worse than own experience has mean loss at most `(1 + √2)²V = 5.8V`, for every `R`.
   *Against 175.* Its leading constant is a little larger or smaller (19 to 20) and its fixed term, which grew with the kurtosis (about 1200 for a claim in one year of a hundred), is gone; 175's constant does not depend on the volumes, 178's grows slowly with their spread.
   *What it needs.* Independent cohorts (no common year shock: 177; with residual estimates 182), equal year volumes and independent years, `sⱼ` right on average. Common in pricing data: skewness, own variances that differ, few years, unequal cohorts. Not common: equal year volumes, no year effect.
   *Reviewed* by an agent that had not written it: no Lean statement false or empty; in about 13,500 small worlds enumerated exactly (two years, two-point laws, one to four cohorts, `R` = 1, 5, 10⁴) the price was at most 9.5 % of (a) and 22 % of (b). The draft's title left out the volumes, and it named the wrong law in the example.
   *Prior art* (§10dk): 167's and 175's; a law-free constant for a tuned shrinkage was not found.
   *Credit:* short step (register N53); closest work logged: Li, Wu & Diaz (2025), Adusumilli, Kasy & Wilson (2026).
   <!-- novelty: N53 2026-12-24 -->
179. **A gain shown for the `k` actually used** (2026-12-24; roadmap §2o item 1; `Selection/GainChosen.lean`, `Selection/AnyLaw.lean`; → 173, 178, 180).
   It shows a gain, but for large portfolios. For the whole procedure, `k` fitted by the score with own noise estimates, the lower limit says yes at about 1000 cohorts with equal volumes and ordinary claims (normal, gamma, lognormal at a right credibility of 0.5; 0.7 needs up to 3000), 3000 to 10,000 with a 2 % rare claim; at volumes 1 to 5 not at 3000, at 10,000 for ordinary claims only at credibility 0.5, and never by 10,000 for the rare one (computed, five years, 5 % error). The gain shown is then still a small part of the true one. It covers one `k` for all cohorts; it sees the cohorts' own means and own noise estimates. The gain is the mean over the claims' chance at this portfolio's levels, summed over the cohorts, not what was realised here; it does not say which cohorts lose.
   **Two questions hide in "the gain of the chosen `k`".** (A) What a *fixed* `k` equal to the chosen one gains on average at these levels. (B) What the *procedure* gains, choice included. (A) can be positive while (B) is negative. Setting of 173: one `σ²` per unit of volume, own means uncorrelated.
   **Claim** (Lean). (a) *(A), any choice.* Let `L(k)` be 173 (b)'s number. The event "some `k` has `L(k) > 0` and `L(k)` above its mean gain" has probability at most `D/T² + β`, `T` in place of `t`, `c_max` the smallest cohort's `c`: `D = 1` at equal volumes, `D = 5/2` when no volume exceeds five times the smallest, in general any bound on `Σ(n + 1)m_n`, `m_n = max_j (w₁/wⱼ)²(1 − w₁/wⱼ)ⁿ`. So any way of choosing `k` is allowed, the score or a fitted variance ratio. At 5 % in all, `β` = 2.5 %: `T` = 6.3 and 10 against `t` = 6.25 for one fixed `k`. (With equal volumes `1/(1 + T²)` holds, so the size costs nothing either: all tables are proportional and share one event; reviewer, by hand.)
   (b) *(A), sign only, free of charge.* Fix a smallest amount of shrinkage `k₀ > 0`, go up in `k` and stop before the first `k` with `L(k) ≤ 0`. Whatever `k̂` is chosen below the stop, the probability that its mean gain is zero or less is at most `1/(1 + t²) + β`: 173's own error, for all volumes. (Lean: in own-noise units.)
   (c) *(B).* If a rule's mean loss is at most `C` cohorts' noise above that of every fixed `k`, then `max over k of L(k) − Cσ_L²` is a lower limit for the rule's mean gain in the sense of (a), same error. For the score with own estimates `C = C₁₇₈√J + 6` with volumes up to five to one, `C = (4 + √κ)√J + 2` with equal volumes (178): for every claims law with a variance, two or more independent years of equal volume.
   *What the choice costs.* In (A) nothing for the sign, for the size a larger `t`. In (B) also `Cσ²`, of order `√J`, so nothing in the limit of many cohorts but most of the gain in a portfolio of hundreds.
   *Computed* (`notes/gain_chosen.py`, seed 20261224, 200 portfolios a cell, five equal years, `β` = 2.5 %, `η` = 0.2, volumes equal or log-uniform 1 to 5; illustration, exploration). Share of yes for (c), and gain shown over the best fixed `k`'s gain, `J` = 1000 / 3000 / 10,000, credibility 0.5, equal volumes: normal 100 / 100 / 100 %, 0.16 / 0.35 / 0.47; gamma 0.13 / 0.30 / 0.40; lognormal 98 / 100 / 100 %, 0.03 / 0.15 / 0.23; 2 % rare claim 0 / 81 / 100 %, 0.00 / 0.01 / 0.04. Volumes 1 to 5: 0 / 0 / 100 % (normal, 0.18), rare 0 / 0 / 0 %; at credibility 0.7 and 10,000 cohorts normal 100 % (0.05), gamma 97 % (0.01), lognormal 0 %. At 300 cohorts no cell says yes.
   *(A) is not (B)* (computed, hunter; `h1b/p3.py`, not kept in the repo): Bühlmann–Straub's fit, `J` = 100, volumes 1 and 5, a world where the fitted `k` has a gain in sense (A) in about 95 % of the draws: the procedure loses 0.78 `V` (five small cohorts) or 0.57 `V` (twenty). In the same worlds the score gained 0.03 `V`; elsewhere it can lose too, at volumes up to five to one 1.5 `V` at two cohorts, 0.8 at five, 0.17 at twenty.
   *By hand.* With volumes up to five to one any `k̂` with `L(k̂) > 0` has a positive mean gain, except with 173's error, wherever it lies; above five to one that is false (example with volumes 1 and 100: wrong yes at least 9.2 % at a nominal 5 %).
   *Correction to 173.* Its "(d) helps only for `k` fixed in advance" was too cautious: (d) is a statement about the levels, so under (d)'s own condition (`k₀` at most the smallest volume, or volumes within five to one) a yes at a `k₀` fixed in advance covers every smaller `k̂`, however chosen, in sense (A).
   *What it needs.* As 173: one `σ²` per unit of volume (uncommon), no year shock (uncommon). (c) also needs independent cohorts and equal year volumes.
   *Reviewed* with 178: no Lean statement false. Worst errors found by linear programming over uncorrelated laws at a nominal 5 %, `σ²` known: (a) 4.7 % at equal volumes and 2.9 % at 1 to 5; (b) 4.97 %, so (b) is nearly sharp. The draft oversold the first sentences and misread the hunter's figures on (A) and (B).
   *Prior art* (§10dk): Trippe, Deshpande & Broderick (2022) for one fixed alternative under normal noise; Tibshirani & Rosset (2019) on what tuning hides.
   *Credit:* not found (register N54); closest work logged: Liski (1982), Trippe, Deshpande & Broderick (2022).
   <!-- novelty: N54 2026-12-24 -->
180. **How far a law-free test of the mean gain can go, and why the procedure needs the separate years** (2026-12-24; roadmap §2o items 1c, 1d; `Selection/GainFloor.lean`; → 168, 173, 174, 179).
   Limits, not a bound to use: they say which portfolios no method can help. About tests that see the cohorts' own means only and even know `σ²`, honest for every claims law with that variance.
   **Claim** (Lean). (a) *The procedure.* Let a rule see the own means only (and `σ²`), and let its total adjustment `Σw(rate − own mean)²` stay below a fixed number whatever the data (true of credibility when the fitted `k` falls as differences grow, and of every limited rule). A test that wrongly says "the rule's mean error is below own experience's" with probability at most `α < 1` never says so, except for data where the rule changes nothing. A fixed `k` escapes (173), and so does a `k̂` kept above a fixed positive number (sketched by hand, volumes within a bounded ratio), both only with enough cohorts; with two separate years 179 (c) does.
   (b) *The floor for a fixed `c`, independent cohorts.* If the test may say yes at the data `y`, then raising every difference from the average by the factor `1 + l`, `l²Σw(y − ȳ)² < σ²ln(1/α)`, must still leave a gain. With one common `c` and at least two cohorts: `(√X + c√(ln(1/α))σ)² ≤ σ²S`, against 173 (b)'s `√X + c·t·σ`: 1.73 in place of `t` at 5 %.
   (c) *Only uncorrelated.* If the cohorts are only known to be uncorrelated, the same with `√(1/α − 1)` in place of `√ln(1/α)`: 4.36 at 5 %, which is 173 (b)'s `t`. So for one common `c`, `σ²` known and own means only, 173 (b) cannot be improved without using independence.
   **How much of 173's silence is the method** (1d; computed by a hunter, exploration: right `k`, equal volumes, five years, 1000 portfolios, seed 7; cohorts needed for 50 % / 80 % yes at credibility 0.5). 173 as it stands: 569 / 773 normal, 942 / 1237 gamma, above 1810 lognormal. Splitting the 5 % as 4 + 1: 410 / 563, 655 / 910. `σ²` known: 186 / 277 normal, 187 / 282 gamma, 167 / 299 lognormal. What no test can beat: (b)'s formula says yes at about 30 / 60 cohorts (reviewer), a sharper use of the same proof (`gain_pos_of_yes`, the shift put on few cohorts) at about 50 for half. So for normal claims about two thirds of the cohorts are the price of an unknown `σ²` (55 % with the 4 + 1 split), for gamma 80 %, for lognormal more; between 50 and 190 cohorts it is open whether independence helps. With unequal volumes a better test than 173 (b) exists for `σ²` known (by hand).
   *What it needs.* One known `σ²`; tests on the own means only. A test that also uses the years is not covered by (b) and (c).
   *Reviewed* with 178: no Lean statement false; the draft left out that the rule sees only the own means, and its floor of 50 did not come from the formula beside it.
   *Prior art* (§10dk): hiding a rare event is Bahadur & Savage's (1956) idea; the use for a fitted rule was not found.
   <!-- novelty: N55 2026-12-24 -->
181. **A year shock that multiplies the claims: with one constant added to keep the total, fitting `k` costs at most the price without a shock plus `2√2·φ·√(AV)`** (2026-12-24; roadmap §2o item 2; `Selection/ShockTimes.lean`; → 154, 173, 177, 178).
   For the choice of `k` it caps a loss, never shows a gain. The cap is below own experience's noise error `V` only if the shock is small against how well the cohorts can be told apart: `φ√(A/V) < 0.35` (`φ` the shock's typical size, 0.1 = 10 %; `A = Σw(μ − μ̄)²` the levels' spread). With `A = V` (credibility about one half), five years and equal own variances: from about 190 cohorts at equal volumes and 430 at volumes 1 to 5 for a 5 % shock, 270 and 610 for 10 %, 720 and 1650 for 20 %; the same for rare claims. With `A = 10V` and 10 % about 11,800 and 27,400; with `A = 25V` never. **The usual estimates:** the theorem wants each cohort's own noise estimate free of the shock. The spread between a cohort's years is, if one shock hits the whole history alike; with a new multiplying shock every year it is not, and residuals after a year effect are not quite either (they keep the cohort's squared distance from the average times the years' spread of the shock). That common case is not covered, only computed below.
   It covers one `k` for all cohorts chosen by the score with own noise estimates, or any fixed credibilities; the rule sees own means and noise estimates. About the mean over the claims' chance given the shock, and over the shock where said. In a single year the sign of the shock decides who gains; cohorts far from the average can do worse than with own experience.
   Setting: own means `yⱼ = (1 + ξ)μⱼ + εⱼ`, one `ξ` for all cohorts, independent of the noise, `E ξ = 0`, `E ξ² = φ²`; the target is `μⱼ`, so own experience's error is `V + φ²Σwμ²`. Rates `y − c(y − ȳ)`, `ȳ` volume-weighted, fitted. **Balanced** rates: one constant added to all, so that `Σw·rate = Σw·y`, the total own experience asks for. `S`, `X`, `vL`, `t`, `c_max` as in 173, `B = Σwc²(μ − μ̄)²`; *price* = mean loss above that of the best fixed `k`.
   **What goes wrong without it** (by hand). Mean loss of a fixed `k` less own experience's: `−vS + (1 + φ²)B − 2φ²R − 2φ²μ̄·Σwc(μ − μ̄)`, `R = Σwc(μ − μ̄)²`. The last term holds the average *level* `μ̄`: large cohorts that lie above or below the small ones let the total move with the shock. (177's example.)
   **Claim** (Lean). (a) *Choice of `k`.* Independent cohorts, any claims law with a variance, own variances `vⱼ ≤ v_max`: `k̂` that scores no worse than own experience, then balanced, given the shock `ξ = z` has mean loss at most own experience's plus `C₁₇₈√(V·v_max) + 7v_max + 2√2·|z|·√(AV)`; over the shock `|z|` becomes `φ`, whatever its mean. No condition on volumes against levels beyond the volume spread in `C₁₇₈`.
   (b) *Credibilities fixed beforehand, `c` between 0 and 1*, one `σ²` per unit of volume, own means uncorrelated. The balanced rates' mean gain over own experience, over claims **and** shock, is at least `vS − B + φ²B`: at least 173's gain without a shock. Given one year's shock it can be lower, even negative: at equal volumes and `c` = ½ a gain of 0.05`V` becomes −0.07`V` in a −10 % year (reviewer, by hand).
   (c) *173's test, same setting as (b).* The event that `L = vL·S − (√X + t·c_max√vL)²/(1 − g)²` is positive **and** exceeds `vS − B` has probability at most `1/(1 + t²) + β`, given any shock `z ≥ −g`; add the chance of a shock below `−g`. By (b) `vS − B` is a lower limit for the balanced rates' mean gain over claims and shock, not for the gain given this year's shock.
   **What (c) costs.** For the right `k` it can only say yes, in a year without a shock, if `g < 1 − 1/√(2 − c)`: 18 % at credibility 0.5, 25 % at 0.8 (`c` = 0.2) (by hand, many equal cohorts). Computed (own script, not kept; no shock in the data, normal noise, five equal years, right `k`, 200 portfolios, seed 181), share of yes, `J` = 300 / 1000 / 3000 / 10,000: credibility 0.5, no allowance 3 / 98 / 100 / 100 %; `g` = 5 %: 0.5 / 34 / 100 / 100; 10 %: 0 / 0.5 / 37 / 100; 20 %: 0 throughout. Credibility 0.7, `g` = 10 %: 5 / 91 / 100 / 100; 20 %: 0 / 0 / 0 / 2.
   **Is the division needed?** Yes. Undivided, at a nominal 2.5 % with `σ²` known (`t` = 6.25), equal volumes, normal shock `φ` = 0.2, the test is wrong in 3.3 / 6.0 % at `J` = 1000 / 3000 (`c` = 0.5), up to 14 % at 100,000 (`c` = 0.2); with ten tiny cohorts that carry all differences and a shock of ±20 % 31 % at 10,000 and 50 % at 100,000. 173 (e), with a kurtosis bound, at a nominal 5 %: 46 % (±20 %, 1000 cohorts) (computed, hunter and reviewer). A negative shock shrinks the seen differences of every cohort at once.
   **Is the `φ` term needed?** Yes, in order. Against own experience, large-portfolio limit without noise: 0.34 to 0.56 times `φ√(AV)` is really lost for `A` = 11 to 10⁴ times `V` (computed, hunter and reviewer). It is also needed for the price against the best fixed `k`: `J₂` cohorts of volume 10⁶ at the average, ten of volume 1 half above, half below, `A = J₂/(1 + φ)²`, `φ` = 0.1: 5.4 → 7.2, 2.4 (se 1.9) → 49 (se 2), 9 (se 7) → 460 (se 21) without and with the shock at `J₂` = 100 / 1000 / 10,000 (there the rule still beats own experience by far: by 1391 cohorts' noise at 10,000). So no bound of order `√J`, and the first guess, that `φ²A` small against `v√J` is enough, is false.
   *Computed, 177's example* (one very large cohort at 10, 100 small at 11 or 9, ±10 %, 40,000 draws, seed 1), price without → with shock: 1.33 → 12.4 and 1.32 → −7.8 unbalanced; balanced 1.33 → 1.70 and 1.32 → 1.73; with a credibility-weighted average 0.90 → 0.88 and 0.93.
   *Computed, a new shock every year* (100 cohorts of unequal volume, five years, yearly shock 20 %, own standard error 10 % at the median volume, level spread 30 %, `A/V` about 19, 16 portfolios of 150 draws; the worst of 12 cells), price of the balanced choice without → with shock: known variance 0.6 → 3.0; each cohort's spread between years 0.7 → 54, worse than own experience; residuals after an added year effect 0.7 → 3.8; after a multiplying year index 0.7 → 3.1. With the years' spread it is 5.7 at a 10 % shock, 3.8 at a standard error of 30 %.
   *A check on the data.* `A/V` can be read off roughly as `Σw(y − ȳ)²/Σs − 1`; `φ` cannot be seen in one period, only from the years' totals or from outside.
   *What it needs.* Common: unequal volumes, skewed claims, inflation or weather that hits all cohorts alike. Not common: exactly the same percentage for all cohorts, a noise that does not grow with the shock (if noise and estimates scale with it the choice of `k` does not see the shock and, averaged over the shock, the term linear in `φ` goes away, one in `φ²` stays; by hand), one shock for the whole history.
   *Reviewed* by an agent that had not written it: no Lean statement false in 4,000 small worlds enumerated exactly (harm at most 23 % of (a)); (c) is sharp (9.998 % wrong at a nominal 10 %). The draft left out "is positive" in (c), did not say that (b) needs the average over the shock, and misread the nominal error behind the undivided test.
   *Prior art* (§10dk): Neuhaus (1996) for credibility estimates adjusted to a linear constraint; not found: that it bounds the harm of a multiplying shock to a fitted `k`.
   <!-- novelty: N56 2026-12-24 -->
182. **Own noise estimates under a year shock: with residuals after the year's average the cap of 178 holds, raised by 18 times the noisiest cohort's noise** (2026-12-24; roadmap §2o item 3; `Selection/TwoWayNoise.lean`; → 175, 177, 178).
   A cap on a loss, never a gain. It is below own experience's noise error `V` from about 180 cohorts (five years) or 220 (two) with equal volumes, 350 or 410 with volumes 1 to 5, the same for normal and rare claims, if the own variances are alike (otherwise `V/v_max` must reach these numbers). It covers one `k` for all cohorts chosen by the score, with the volume-weighted average fitted on the same data (with a given tariff the bound fails, 177 (c)); the rule sees the table of cohort × year means. **The usual estimate:** each year's volume-weighted average over the cohorts is taken off, then each cohort's spread between its years: this meets the hypotheses if each cohort's years are equally large. The spread without taking the year off does not. About the mean over the claims' chance and the shocks, at fixed levels; not one portfolio, not one cohort.
   Setting: `x_jt = μⱼ + ζ_t + ε_jt`, `ζ_t` shocks common to all cohorts; independent cohorts and years, any own variances, any claims law with a variance, `T ≥ 2` years of equal volume for each cohort. `tⱼ` = usual estimate computed from the noise only, `sⱼ` = the residual one. `C₁₇₈` grows slowly with largest over smallest volume; the 18 does not.
   **Claim** (Lean). (a) *No estimate is right for each cohort.* No nonnegative statistic of the table is on average a positive multiple of cohort `j`'s noise variance for all shocks, not even if every noise is ±b by a fair coin. (Any table can also come from a world where that cohort has no noise and its differences between years are the shocks.) So 175's condition "own estimate, right on average" cannot be met under a year shock.
   (b) *It is not needed.* `sⱼ` does not see levels or shocks; in every table `Σwⱼsⱼ ≤ Σwⱼtⱼ`; and what the errors `sⱼ − tⱼ` add to the price, for all pairs of `k` at once, is on average at most `18v_max`. So the `k̂` that scores no worse than the fixed `k` and than own experience has mean loss at most `E loss(k) + C₁₇₈√(V·v_max) + 24v_max`: 178 with 24 in place of 6, whatever the shocks' size and the number of cohorts.
   (c) *With the shocks in the loss* the same bound holds, if the shocks have a variance and mean zero, `k̂` is measurable, and the shocks' mean over the years is independent of the noise and of the chosen `k` together. (By hand: that holds when shocks and noise are independent and ties in the score are broken without looking at the shocks.)
   *The idea.* The error of `sⱼ` is minus twice the product of cohort `j`'s own noise with the year averages' noise, summed over the years, plus the year averages' own spread; the averages are the same for all cohorts. Weighted by `c(1 − w/Σw)`, which falls with the volume, the cohorts' noise in one year adds up to at most one maximum of partial sums; so the total is of the size of a few cohorts' noise, not of `J`.
   *Biased for one cohort:* too high for a quiet cohort among noisy ones (177). It may be used in the score, not in 171's limit per cohort.
   **What breaks** (computed, hunter; normal noise). *Plain average over the cohorts instead of the volume-weighted:* 29, 99 or 299 cohorts of volume 100 and one of 0.01, levels ±1 standard error, three years: price 13.7 / 26.4 / 5.6 against 1.7 weighted. *The usual spread between years:* price grows like `J`: 5.4 to 7.7 at 100 cohorts and 26 to 38 at 300, against −0.7 to 4.6 and 0.8 to 3.9 with residuals. At 10 to 30 cohorts it is harmless only for normal noise with two years; with a 2 % rare claim and two years it moves −1.0 to 1.5 at 30.
   *Computed* (20,000 draws, seed 20261224, one portfolio per `J`, lognormal volumes with log-sd 1, level sd 0.5, normal shocks of total size about `V`; equal own variances). Price against the best fixed `k` in cohorts' noise: without shock and own spread / with shocks and own spread / with shocks and residuals, `J` = 300: normal, two years 2.85 / 26.9 / 2.83; five years 1.85 / 36.9 / 1.84; 2 % rare claim, two years 0.87 / 26.0 / 0.84; five years 1.07 / 36.8 / 1.05.
   **Unequal years** (by hand, hunter, checked by the reviewer; not in Lean). Let `p_t` be the share of year `t` in a cohort's volume, year variances free, no year shock, years independent.
   (i) A nonnegative quadratic estimate that does not see the level, is right on average for all year variances and has `E(wε² − s)² ≤ 4v²` without any kurtosis exists **if and only if no year has more than half of the cohort's volume**. For three years: `s = 3wΣ(p_t² − D/6)(x_t − x̄)²`, `D = Σp_t²`, `x̄` the plain mean; more years: form three blocks. (ii) For two years only if they are equal. (iii) Share of cohorts that qualify, year volumes lognormal with log-sd 0.3 / 0.5: 92 / 67 % at three years, 100 / 98 % at five (computed). If **every** cohort qualifies 178 holds with `κ = 4`; at three years a portfolio of hundreds will hardly ever do so without merging.
   Unequal years in the same proportions for all cohorts, *with* a shock: open. With different proportions the mean shock no longer cancels: ignoring it can bring order `J` back (177). Fitting year effects by weighted least squares gave ordinary prices in the computed worlds (normal noise, levels ±1 standard error, mean shock of total size `J`, three years, log-sd 0.7, `J` = 30 / 100 / 300 / 1000: 1.84 / 1.85 / 1.81 / 1.69, against 4.7 / 12.1 / 38.8 / 103 ignored and 1.91 / 1.87 / 1.82 / 1.69 without shock; that fit also changes the own means, each price is against its own best `k`). With equal levels ignoring the shock cost less, not more (0.13 against 1.42, `J` = 300). No proof.
   *What it changes.* 177 says that neither usual own estimate meets 175's conditions under a year shock; that stands, but the bound holds with the residuals all the same. `studies/ENGINE.md` said that only a pooled estimate has it: corrected.
   *What it needs.* Common: skewness, own variances that differ, few years, unequal cohorts, a year effect. Not common: equal year volumes; a shock that adds the same to every cohort (one that multiplies: 181).
   *Reviewed* by an agent that had not written it: no Lean statement broken in 6,717 small worlds enumerated exactly (errors' mean at most 1.6`v_max` against 18; the worst allowed `k̂` at 6.5 % of the bound). The draft had the weights' direction wrong, and called the usual spread harmless at 10 and 30 cohorts, which is false for rare claims.
   *Prior art* (§10dk): one variance per row of a two-way table from residuals is Grubbs (1948) and Rao (1970); that nonnegative and right on average exclude each other is LaMotte's (1973) theme, for quadratic estimates. Not found: what the residuals' errors cost in the choice of `k`.
   *Credit:* not found (register N57); closest work logged: Brindley & Bradley (1985), Kleffe & Rao (1986), Yatracos (2005).
   <!-- novelty: N57 2026-12-24 -->
183. **A guard that need not know the noise variance: impossible with two years, possible from three on for every claims law** (2026-12-24; roadmap §2o item 4; `Selection/YearsUnknown.lean`; → 168, 176).
   *Sharpened by 188* (2026-12-25): the same rule has price at most `0.965v`, and with half the step instead of an eighth `0.938v`. The Lean theorem now has the share as a variable; the numbers below are the first version's.
   It needs one cohort, no portfolio, and its guarantee is the same for normal and rare claims, but it is weak: the guaranteed worst price falls by 1.8 %. It is a cap on the loss against the best fixed credibility, not a gain in a portfolio: a lower error than own experience's is proved only for a cohort within about 0.13 standard errors of its tariff (computed at three and four years: no law found where it is worse up to about 1.1). Further out the rule can do worse: at most 13.2 % (a step inside the proof, not a theorem of its own; largest found 12.9 %, a rare large claim many standard errors out). About the mean over the claims, not one portfolio's outcome. The rule sees the cohort's separate years and the given tariff, nothing else.
   One cohort at distance `μ` from a given tariff, `T` independent years, any laws with a variance, which may differ between the years; `y` the plain mean of the years measured from the tariff, `v` its variance, **unknown**. *Price* of a rule: its mean error minus that of the best fixed credibility for this `μ` and `v`, `vμ²/(v + μ²)`. Own experience's guaranteed price is `v`.
   **Claim** (Lean). (a) *Two years: no.* If a rule's price is at most `Cv` for every level and every claims law on at most three points, the same in both years, then `C ≥ 1`. Reason: two equal years must be paid as they stand, since they may come from a cohort with almost no noise; but with a fair coin ±1 at the tariff two equal years come half the time, and paying them costs all of own experience's error.
   (b) *Three or more years: yes.* The rate `y` minus one eighth of `m·S/(S + m²)`, averaged over the `T` ways to cut `3⌊T/3⌋` consecutive years (in a circle) into three equal blocks, `m` the mean and `S` the usual variance estimate of the mean from the three block means, has price at most `0.982v` for every `μ`, every `T ≥ 3` and every such law. With three years it is `y − ⅛·y·S/(S + y²)`; from five years on the rate depends on the order of the years, a device of the proof.
   *Why three.* With three numbers the mean of noise times `y·S/(S + y²)` at the tariff is at least `v/6` for every law, and that is sharp (1 with chance 2/3, −2 with chance 1/3); with two it can be zero (fair coin).
   *How much can be gained.* This very rule's largest price found is 0.96 (reviewer, computed: laws on two and three points, `T` = 3 to 7), so a better proof gives little; the factor ⅛ is what limits it. With `y − η·y·S/(S + y²)`, `S` from all the years, `η` = 0.65: 0.82 / 0.77 / 0.76 at `T` = 3 / 4 / 5, and 0.81 at three years with `η` = 0.69 (computed, hunter and reviewer, continuous search over two-point laws, no proof); far out that version can cost 1.76 times own experience's error. Floors for every rule (by hand, equal years paid as they stand): 0.75 / 0.5 / 0.42 / 0.39 at 3 / 4 / 5 / 10 years, falling to `1/e` = 0.37.
   *What it needs.* Common: skewed claims, three or more years, unknown noise. Not common: a given tariff; the plain mean of the years. The theorem allows unequal volumes, but for the plain mean, which is noisier than the volume-weighted one. For the volume-weighted mean there was no proof when this was written (189 has one, if the years split into three nearly equal blocks); the constant that is 1/6 at equal years is, at volumes 1:1:2 / 1:2:2 / 1:5:5 / 1:20:20, 0.18 / 0.17 / 0.12 / 0.035 if a year's variance is one over its volume, and 0.18 / 0.11 / 0.048 / 0.012 for free variances (computed, at the tariff, two- and three-point laws): small when one year is much smaller than the other two. Independent years with one level: no trend, no year effect.
   *For practice.* With the noise variance known (176) the proved guarantee is 7 % instead of 1.8 %, and holds from two years. Neither is a proposal for the default.
   *Reviewed* by an agent that had not written it: no Lean statement false, 0.982 not broken. The draft gave a wrong reason for (a), and constants for unequal volumes without saying that they were for free variances.
   *Prior art* (§10dk): Yatracos (2005), a law-free gain for a variance; not found: one for a mean around a given tariff.
   <!-- novelty: N58 2026-12-24 -->
   <!-- novelty: N59 2026-12-25 -->
184. **One rule and one bound for a realistic portfolio: volumes that change by cohort and year, a new multiplying shock every year, own noise variances, any claims law with a variance** (2026-12-25; roadmap §2p item 1; `Selection/YearIndex.lean`, `RobustTable.lean`, `CellNoise.lean`, `TablePrice.lean`; → 178, 181, 182).
   It caps a loss, it does not show a gain, and the cap is loose: with volumes 1 to 5 that also move by 30 % a year, five years, 20 expected claims a year in the smallest cohorts and shocks of 15 %, the proved price is below own experience's own noise only from about 7000 cohorts for claims counts and 10,000 or just above for rare large claims (1 % of the claims, 100 times the rest) (computed, every cohort in the index; 5000 to 10,000 with the cohort left out, `notes/robust_table.py`). What the theorem gives is the *order*: the price grows at most like `√J` cohorts' noise, own experience's error like `J`, with all these complications at once. The mean is over the claims, given the year factors; over random factors too, if the conditions hold given the factors with one `Γ` for all of them (the bound is then averaged as well).
   **The rule.** (1) *Index.* Fixed weights `qᵢ` that do not change over the years, zero for a cohort with a year without volume (say the smallest year volume). The basket of year `t` is `Sₜ = Σ qᵢxᵢₜ/Q`; divide every `xⱼₜ` by `max(Sₜ, 1/Γ)`. (2) Own means `yⱼ` of that table with the volumes as weights. (3) *Noise numbers* `sⱼ = wⱼ·|Σₜ πⱼₜzⱼₜuⱼₜ|²`, `πⱼₜ` the year's share of the cohort's volume, `uⱼₜ` vectors no longer than one with `Σₜπⱼₜuⱼₜ = 0`. In practice: three blocks of years with shares `A, B, C`, none above one half, and block means `m₁, m₂, m₃`: `sⱼ = wⱼ(A²d₁² + B²d₂² + (C² − A² − B²)d₁d₂)`, `d₁ = m₁ − m₃`, `d₂ = m₂ − m₃`. (4) `k` by the score with `sⱼ`; it only has to score no worse than own experience. (5) One constant added, so that the total is own experience's on the table.
   **Claim** (Lean). Cells `xⱼₜ = fₜμⱼ + ξⱼₜ`, cohorts and years independent, any claims law with variances `σ²ⱼₜ`, which may differ in every cell; cohort totals within a fixed factor of each other. (a) `index_price_le`: the rule's mean squared error against any target `bⱼ`, random or not, is at most own experience's on the same table plus `C₁₇₈√(V·v_max) + 7v_max + 2(1+√2)√(v_max·L·E) + 6√(VE) + 2E + 2√2(√V + √E)(√E + √G)`. `C₁₇₈` with `κ` = 4 and `L` as in 178; `V`, `v_max` own experience's noise on the ideally indexed table, all cohorts' and the largest; `E` the volume-weighted sum of what the estimated index can leave in the cells; `G` the mean of `Σw(level on the table − target − c)²` for any number `c` added to all cohorts.
   (b) *What the index leaves in a cell*, `rⱼ ≥ 1/Γ` the mean of its basket that year. `all_error_le`, every cohort in the basket: `2Γ²·(Var of the others' basket·(mean² + noise) + ρ)/r²`, `ρ` the mean of `(qⱼxⱼₜ/Q)²·ξ²ⱼₜ`: a fourth moment of the cell over the basket squared, at most `ε²·noise` if the cell is never above a share `ε` of the basket. `others_error_le`, the basket without `j` itself: `Γ²·Var·(mean² + noise)/r²`, and nothing asked of the claims but a variance.
   (c) `robust_balanced_le`, `robust_price_le`: the same for a table with *any* error `D`, however it was adjusted: against own experience with the total kept, and against any fixed `k` (then the score must be no worse than at that `k`, no total is kept, a common shift counts in `G`, the fixed rule's own adjustments enter as `2√(UG)`, and what vectors shorter than one leave out as `2R`).
   (d) `cellNoise_facts`: `sⱼ` needs no kurtosis: up to a part that is only used in the proof, `wⱼεⱼ² − sⱼ` has mean zero and second moment at most `4vⱼ²`, for any variances of the years. (e) `exists_unit_vectors`, `no_unit_vectors`: vectors of length one, which make `sⱼ` right on average, exist if and only if no year holds more than half of the cohort's volume. With such a year `sⱼ` is too low; against own experience that costs nothing.
   **Which index.** Put every cohort in. Then the table's levels are `μⱼ` times one number and `G` is zero for the target in the table's units. Leaving `j` out moves its level by `1/(1 − its share of the basket)`, which hurts small portfolios. Errors after scaling to the true total, own experience with known year factors = 100 (computed, 20 portfolios of 60 draws, 6 at 1000; claims counts): raw own means 108 / 105 / 107 / 106 at 20 / 50 / 100 / 1000 cohorts, the rule with every cohort in the basket 96 / 96 / 95 / 95, with `j` left out 153 / 102 / 97 / 95. Rare claims: raw 99 / 99 / 99 / 99, the rule 51 / 48 / 47 / 44, with `j` left out 55 / 49 / 47 / 44. With every cohort in, the rule was worse than raw own means in none of these portfolios (it can be when shocks are small: without shocks by 0.2 to 0.7 % at 20 cohorts with 500 claims or more a year and about 2 % at 5 cohorts, with 2 % shocks and volumes that move by 100 % a year 2 to 9 % at 20 cohorts, worst portfolio 35 %; reviewer); with `j` left out in 95 % of them at 20 cohorts (counts). The price: a fourth moment, which claims with only a variance may lack; claims counts and capped claims have it. The simulation takes `Q` and the floor from the true world.
   **What the data must supply.** `Q` and `Γ` are fixed numbers. `c` is added, not multiplied: if the target is on another scale than the table by a share `a`, `G` is about `a²Σw(μⱼ − μ̄)²`, of order `J`; scaling target and rates alike removes it. So the theorem is about the cohorts' levels relative to the basket, not about next year's overall level.
   **Order** (by hand). With claims counts `E` is about `Γ²·T` (twice that with every cohort in) cohorts' noise, times total volume over basket volume and `1 + 1/λ`, `λ` the expected claims in a cell; no growth with `J` if the basket grows with `J` and the cells have bounded fourth moments. So the bound is at most of order `√J`, except for `G`.
   **The border** (by hand unless said). (i) *The index must be identified*: cohorts with volume in all years, enough of them. Without common cohorts any factor for a year fits the data. The data show it: with counts the relative variance of the basket is about one over its claims. (ii) *Without an index* the bound is of order `J`: own means carry `Σₜπⱼₜfₜ` (size `φ²Σwμ²Σₜ(πⱼₜ − π̄ₜ)²`), and the noise numbers carry the shock with equal shares too (about `φ²Σwμ²Σₜπⱼₜ²`): with equal volumes, 100 claims per cohort over all of six years and shocks of 40 % the rule's error is 2.1 to 2.8 times own experience's at 100 to 5000 cohorts (median portfolio about 1.5); at 15 % it still gains 5 to 8 %, but with 100 claims a year it loses 13 to 21 % (computed, reviewers, scripts not kept). (iii) *A shock that hits cohorts differently* stays in `D`. (iv) One year with more than half of the volume: (e). (v) *A cohort as large as the basket, or one claim as large as it*: `ρ` is then not small.
   *Sizes at the border* (computed, a hunter, scripts not kept; mean over claims and shocks, normal claims, five years, volumes 1 to 5, about 25 claims a cell, one portfolio per number), the price against the best fixed `k` in average cohorts' noise at 30 / 300 / 3000 cohorts: the rule 1.3 / 1.9 / 0.7 without and 1.3 / 1.4 / −0.8 with 10 % shocks at three years; no index 1.2 / 1.6 / 0.6 without, 2.4 / 11 / 110 with them; one year with 80 % of the volume 19 / 142 / 1385, two years 5.5 / 38 / 334, with shocks and without (a gain forgone: against own experience the rule did not lose there); half the cohorts with a second factor of 10 %, 10 / 97 / 964; a floor that a fourfold year runs into 14 / 136 / 1478. In 92 random portfolios with no year above half the price was at most 0.34 times `√(V·v_max)`; order `√J` was reached only with volumes 1 to 300 and two almost equally good `k`.
   *Which cohorts do worse than with own experience:* those far from the average in standard errors; the bound is for the total.
   *What is common in pricing data:* changing volumes, own variances, skewed claims, inflation and weather that hit all cohorts alike. Not common: exactly the same factor for every cohort; independent years; cohorts independent beyond the factor.
   *Reviewed* by two agents that had not written it: no error in the Lean statements and no violation in 117 extreme cases for each index (at most 0.3 % of the bound); passages and two errors in the script were corrected in two rounds, and the loss from leaving `j` out, which one of them found, led to `all_error_le`.
   *Prior art* (§10dl): Xie, Kou & Brown (2012), `k` by an unbiased risk estimate with known variances; Brown, Mukherjee & Weinstein (2018), two-way tables with additive effects, normal noise with known variance; both asymptotic. Not found: a bound for given portfolio size with an estimated multiplying year effect and unknown variances.
   *Credit:* not found (register N59); closest work logged: Xie, Kou & Brown (2012), Brown, Mukherjee & Weinstein (2016), Kwon (2025).
   <!-- novelty: N60 2026-12-25 -->
185. **A gain shown by next year's claims, for any claims law with a known largest amount: from about 500 cohorts for claims counts and 1000 for amounts, or 100 to 200 with three years in a row; if a rate was lowered and nothing bounds large claims, no honest test says yes more often than its error rate** (2026-12-25; roadmap §2p items 2 and 4; `Selection/NextYear.lean`; → 173, 174, 179, 180).
   It shows a gain, but answers another question than 179: whether the table made from the years *before* beat own experience from the same years in the year (or years) that followed. Yes is about last year's table, not about the one made today; no is not evidence against credibility; the year's claims must be fully developed. (179, about the whole procedure, needs about 1000 cohorts at equal volumes and 10,000 at volumes 1 to 5.) How often it says yes when credibility is right and there is no year shock (computed, `notes/next_year_test.py`, volumes 1 to 5, 20 expected claims per cohort and year, credibility about one half, tables from two to four years), at 200 / 300 / 500 / 1000 cohorts: the fifth year alone, counts 53 / 71 / 83 / 97 %, amounts with CV 3 capped at 50 times the mean 4 / 11 / 38 / 91 %; years three to five in a row at 50 / 100 / 200 cohorts 55 / 82 / 94 % and 9 / 44 / 90 %. For comparison a plain normal test on the fifth year, which has no guarantee: 77 / 90 / 97 / 100 % and 77 / 85 / 92 / 100 %.
   **What it needs.** (i) Units that are independent given the year: policies or whole cohorts, and the largest amount applies to the unit's total for the year. If a cohort's claims are compound Poisson given the year, the product over its single claims is one valid factor for the cohort (its mean is exactly `exp(−b·E Z)`, by hand), and the cap is per claim; the numbers here use that. (ii) *Only for cohorts whose rate was lowered:* a known largest amount (a limit; or claims capped before pricing, then the gain is for capped claims), or a known bound `κ` for `E Z²/E Z`. For raised rates only nonnegative claims with a mean; a cohort's total is then valid, but weak: with totals for the raised cohorts counts said yes in under 1 % of the portfolios up to 1000 cohorts (reviewer). (iii) Both tables fixed before the year. *Not needed:* noise variances, equal volumes, levels that stay, a year without a shock. The gain is measured against the level of that very year, `mⱼ`, shocks and drift included, given everything before it; the chance is over the year's claims.
   **Claim** (Lean). `y` own experience, `r` the new table, `w` next year's volumes, `G = Σw[(y − m)² − (r − m)²]`. (a) `gain_limit`: with chance at least `1 − α`, `G ≥ Σw(y² − r²) + (Σᵢ log Xᵢ − log(1/α))/η`, one factor `Xᵢ` per unit with claims `Zᵢ` in cohort `j`, `bⱼ = 2η(yⱼ − rⱼ)`: `raised_factor`, `b ≤ 0`: `1 + |b|Z`; `capped_factor`, `b ≥ 0`: `1 − bZ`, if `bZ ≤ 1` always; `ratio_factor`, `b ≥ 0`: `e^{−sZ}` with `s − κs²/2 = b` (possible if `b ≤ 1/(2κ)`), if `E Z² ≤ κ·E Z`.
   (b) `no_gain_test`: the average of the evidence `exp(η·Σw(y² − r²))·ΠX` over several `η`, shares fixed before the year, reaches `1/α` with chance at most `α` if there is no gain. (c) `rolling_le_one`: over independent years, each year's tables made from the years before, the products may be multiplied: the limit of (a) for the sum of the yearly gains, weighted by the years' `η`. Average over several `η` only *after* multiplying the years; averaging within each year tests just whether some year had a gain. (d) `log_factor_ge`: the price of (a): the limit is at least the gain seen in the year's claims less `4η·Σ(y − r)²Z² + log(1/α)/η` while every `|bZ| ≤ ½`.
   (e) `cap_needed`: **no cap, no test.** Tables and volumes given. If a test says yes with chance at most `α` in every portfolio of independent nonnegative amounts without a gain, and one cohort's rate was lowered, then it says yes with chance at most `α` in *every* such portfolio, however large the gain. Reason: one policy with a tiny chance of a huge claim turns the gain into a loss and is hardly ever seen. (Randomised tests, and tests that also use earlier years when the new year's law may differ: the same, by hand.)
   **Choice of `η`.** It must be fixed before the year. `1/(4q)`, `q` the past claims' sum of squares over volume (1 for counts), lowered so that `bZ ≤ 0.9`, is right when the table's adjustments are about right. With year shocks of 15 % and no index the gain is 0.4 times as large, that `η` is too bold, and yes for counts stalls at 30 to 39 % from 200 to 2000 cohorts for one year and 43 to 57 % for three. *Post hoc:* the average over `η, η/2, …, η/16` repairs it: at 200 / 500 / 1000 / 2000 cohorts 23 / 43 / 62 / 73 % for one year and 72 / 90 / 93 / 100 % for three. It costs power where `η` was right: without shocks 38 instead of 53 % for counts at 200 cohorts, 66 instead of 90 % for capped amounts over three years.
   *Errors.* With the new table moved so that its gain is exactly zero the evidence said yes in at most 2 % of the portfolios in any of 28 cells, at a stated 5 %, the normal test in 2 to 10.5 % (same script). *When units depend on each other* (i) fails: with a random factor for every cohort-year (variance over mean of the counts 2 to 4, 200 cohorts) the evidence still made no error, the normal test 15 to 22 %; but with one such cohort that carries the difference the evidence's error was 4.3 / 8.1 / 11.5 % (reviewer, script not kept). Whole cohorts as units avoid that, at the price of a cap on the cohort's total.
   *Which claims meet it.* Claims counts per policy: `κ` = 1 + the policy's expected number (Poisson). Amounts: only with a limit or a cap; an estimated `κ` is not a guarantee.
   *Which cohorts lose:* not shown; the sum may gain while single cohorts lose. Several new tables: average their evidence, do not pick the best.
   *Reviewed* by an agent that had not written it: no Lean statement false; the draft counted three years as four, averaged over `η` within the years, and hid the Poisson assumption behind the numbers.
   *Prior art* (§10dl): Henzi & Ziegel (2021), evidence values for the score difference of two forecasts of a yes/no event; betting on a bounded mean; the argument in (e) is Bahadur & Savage's (1956). Not found: the use for two rate tables with claims that need a cap only where the rate was lowered.
   *Credit:* not found (register N60); closest work logged: Fissler, Lorentzen & Mayer (2022), Dey, Martin & Williams (2024), Bahadur & Savage (1956), Henzi & Ziegel (2022).
   <!-- novelty: N60 2026-12-25 -->
186. **The package's default has no guarantee against own experience, whatever the claims law; a budget on the adjustments gives one** (2026-12-25; roadmap §2p item 3; `Selection/SmallCohort.lean`; generalizes 164(a); → 170).
   For at least three cohorts. It says how badly the default *can* do, not how it does on average; for that see S234 and S237. The fit is `corrBS/3`: own noise variances from the cohorts' yearly residuals, pulled to their mean, one correlation `ρ̂`, one step of MINQUE for `τ̂²`, the blend with the best weights on that table.
   **Claim** (Lean, `default_no_guarantee`). Any yearly shares of each cohort's volume, kept as they are while the total volumes vary. For **any** joint law of the standardized noise for which the pooled variance is not always zero, and any number `B`, there are total volumes and levels with a mean loss `Σwⱼ(rateⱼ − μⱼ)²` above `B`, while own experience's loss is the same for all of them. So, for noise with a finite variance, the default is not within any factor of own experience, nor (by hand) of the best fixed `k`, which is never worse than own experience (`k` = 0).
   The weights on the own variances and `ρ̂` may depend on the noise and the volumes in any way (not on the levels; the package's do not), as long as they stay below fixed numbers under one; the package's do (`ownWeight_le`: at most `1/(1 + A)`, `A = 2/(T − 1)`; `ρ̂ ≤ 1 − 10⁻⁹`). Also proved for any noise table within constant factors of the pooled variance, and for the moment estimate (thesis eq. (39)) in place of MINQUE (`exists_blendRate_error_gt`); 164(a) is the case of one variance and no correlation (`blendRate_diagonal`).
   **Why.** One cohort of volume 1 at another level, the others with a large volume `M`. Everything in the noise table comes from differences within cohorts and does not see the level. `τ̂²` weighs each cohort's square by its volume, so the large cohorts, which agree, bring it to order `1/M`. The small cohort's rate then goes to the others' level, for any distance once `M` is large enough. For given volumes the loss falls again when the cohort is far enough out (last rows of the table).
   *Which cohorts lose:* the small ones that truly differ from many large ones that are alike. The mean is over the claims, with levels and volumes fixed.
   **How bad, and in which portfolios** (computed, `notes/default_no_guarantee.js`, five years; error in units of own experience's; 400 draws; 2 standard errors: 0.02 to 0.27 in the table).

   | ten cohorts, compound Poisson, sizes with CV² = 3; claims expected at the others' level | small cohort at the others' level | 1.5 times | 2 times | 3 times |
   |---|---|---|---|---|
   | small one 100, the others 1000 each | 0.21 (0.21) | 0.74 (0.68) | 1.8 (1.5) | 1.7 (1.6) |
   | 100 and 10,000 each | 0.20 (0.20) | 0.79 (0.69) | 2.5 (1.3) | 6.7 (1.9) |
   | 500 and 5000 each | 0.19 (0.20) | 2.0 (1.7) | 1.4 (1.4) | 1.0 (1.0) |
   | 500 and 50,000 each | 0.21 (0.21) | 3.2 (1.5) | 7.2 (2.0) | 2.2 (1.9) |

   In brackets the default with the budget. With standardized normal noise and the worst of seven levels, ten cohorts: 2.0, 6.8, 133 and 2818 at `M` = 10, 100, 10⁴, 10⁶; with the budget 1.7, 1.9, 2.0, 2.0. Volumes a hundred to one are ordinary (S237: 686 to 77,000 to one between largest and smallest). One cohort apart while all others agree is the special part; how common that is was not studied.
   **Not seen in ordinary portfolios** (the reviewer's exploration, script not kept; compound Poisson, volumes over a factor 1000, 10 or 30 cohorts, smallest 20 or 100 claims): with lognormal levels of sd 0.25 the default averages 0.78 to 0.95 of own experience's error, of sd 0.5 0.94 to 1.01, worst world 1.20, and the budget changes nothing visible. The large cohorts must agree closely: small one at twice the level, 500 and 50,000 claims, the others' levels spread by 0, 5, 10, 25 %: 7.3, 2.9, 1.4, 1.06. Three small cohorts at twice the level, 100 and 10,000 claims: 4.6, with the budget 1.6.
   **A small change that has a guarantee** (170, Lean; that it is the smallest is not proved): multiply all adjustments by `min(1, √(B/G))`, `G = Σwⱼ(rateⱼ − yⱼ)²`, `B` the sum of the cohorts' own noise estimates. Then the mean loss is at most four times own experience's for any claims law with a variance, if `B` is on average at most own experience's loss (true for uncorrelated years with variance inversely proportional to volume). Its cost in 48 ordinary worlds: at most 1.3 points of own experience's error (S234). It caps the loss, shows no gain, and protects the total, not each cohort (171).
   *Limits.* The law of the standardized noise is held fixed; for claim counts it changes with volume and level, and the table shows the same effect there.
   *Reviewed* by an agent that had not written it: no Lean statement false; the Lean formulas agree with `corrBS/3` in 1500 random data sets to 2·10⁻¹⁵; the text claimed too much in five places, and a condition on the yearly shares turned out not to be needed (now removed in Lean).
   *For the default:* unchanged; the case for and against the budget is in `studies/PLAN.md`.
   <!-- novelty: N61 2026-12-25 -->
187. **Next year instead of the average level: a drift with mean zero that is independent of the data changes no comparison; one away from the average can cost up to a multiple of its share; one towards it usually pays** (2026-12-25; roadmap §2p item 4; `Selection/NextLevel.lean`, `RobustTable.lean`; → 164, 167, 173, 178, 179, 181, 182, 184, 185, 186).
   It says which bounds may be used for a tariff, for any number of cohorts; it caps an extra loss and shows no gain. Level behind the table `mⱼ`, next year's `mⱼ + δⱼ`, own experience `yⱼ`, new rate `rⱼ`, volumes `wⱼ`, the same in the fit and in the target; `yⱼ − mⱼ` holds the claims noise and any shock.
   **Claim** (Lean). (a) `next_loss_eq` (algebra): in every data set, new table less own experience, the difference in error against next year's level is the one against `m` plus `2Σwⱼ(yⱼ − rⱼ)δⱼ`. (b) `next_loss_indep`: if each cohort's drift has mean zero and is independent of its adjustment `yⱼ − rⱼ`, no comparison of two tables changes on average: any tables, volumes, year effect, any claims law with a variance. If the drift is also independent of `y` and `r` themselves, both errors grow by `ΣwE δ²` (by hand), so the gain in per cent shrinks.
   (c) `next_loss_le` (every data set), `integral_next_loss_le` (mean over the claims, levels and drift fixed): `k` with a score no worse than own experience's, total kept (181, 184; 167, 178, 182 after adding the constant). If the drift is a shift common to all cohorts plus, for each cohort, at most a share `λ` of its level's distance to the average, away from it or towards it, the extra error is at most `λ(4R + 2√(2R))` times own experience's error against `m` (if the noise numbers are not too high on average),
   `R` the largest volume over the smallest: `6.8λ` at equal volumes, `26λ` at 1 to 5. It does not grow with how far apart the cohorts are. The bound is nearly attained in single data sets (0.99 of it, noise numbers chosen freely); on average at most 0.31 of it in 4164 worlds (reviewer, computed, script not kept; two years, volumes up to 10⁴ to 1, 2 to 50 cohorts, rare and dependent claims).
   **Which results survive.**

   | result | next year's level |
   |---|---|
   | 164, 186 (no guarantee) | yes: a drift of zero is allowed, so the counterexamples stand; their guarantees (164 (b), the budget) hold for any target if own experience's error is measured against that target (by hand) |
   | 167, 178, 181, 182 (price of choosing `k`) | drift of (b): unchanged, also against the best `k`. Drift of (c): the extra term, against own experience only. Any other drift: `robust_balanced_le` adds `2√2(√V + √Δ)√G`, against a fixed `k` `robust_price_le` adds `2(√2(√V + √Δ) + √U)√G`; `G` the drift's volume-weighted square after its common shift |
   | 184 | the same. Levels that move *within* the fitted years are not covered by its index bound; they belong to the table error `Δ` of `robust_balanced_le`, and they raise the noise numbers |
   | 173, 179 (gain shown for the average level) | drift of (b): yes. Away from the average: a yes need not reach next year. Towards it: still valid for a fixed `k` (by hand), not shown for the chosen one |
   | 185 | yes, for any drift: it is about the year that followed |

   **How much** (computed, `notes/next_level.py`, claims counts, five years, volumes 1 to 5, 20 claims a year on average, level spread 22 %, 600 portfolios, 500 cohorts; 50 cohorts within 3 points). Credibility's error, own experience = 100, against the average level of the five years 81 to 86, against next year's: no drift 81; an independent jump of 10 % 90; every cohort 10 % / 30 % further from the average 97 / 120; 10 % / 30 % closer 66 / 53; random walks with yearly steps of 3 % / 8 % 87 / 100; levels that wander around a fixed one (15 %, yearly memory 0.5) 90. Jumps and steps in per cent of the average level.
   *Reading.* With random walks the gain is gone at steps of 8 %: the last level lies further out than the average of the past, and years apart count as noise. Recent years should then weigh more; no theorem here does that. A drift towards the average can cost in special cases (two cohorts, skewed noise, `+0.03λV`; reviewer).
   **Can the data show it?** Whether the last table beat own experience in the year that followed: yes (185), any drift. Which drift comes *next* year: no; that assumes it resembles the past. In two of ten real tables distant years differ more than neighbouring ones (S237); S238 asked in which direction: three of ten tables told, two towards and one away, and that one is a single province; most cannot tell.
   *Which is common?* A judgement, no source: regression towards the average and slow walks are both plausible in pricing, an exactly fixed level is not.
   *Reviewed* by an agent that had not written it: no Lean statement false; the draft put moving levels into the wrong term, 173 in the wrong row, and called the bound of (c) far from sharp.
   *Prior art* (§10dm): credibility with levels that change is old (Gerber & Jones 1975; Frees, Young & Luo 1999); not found: which law-free bounds on choosing `k` survive a drift.
   *Credit:* not found (register N61); closest work logged: Jones & Copas (1987), Sundt (1987b), Ledolter & Lee (1993), Kwon (2025).
188. **The guard without a known noise variance: 6 % for any number of years, 10 % when it is divisible by three, instead of 1.8 %; a cap on what it can cost, and a tariff that may be fitted on the other cohorts** (2026-12-25; roadmap §2p item 6; `Selection/YearsUnknown.lean`; → 183, 176).
   It needs one cohort with three or more years and no portfolio size; the guarantee is the same for normal and rare claims. Mostly a cap: a gain over own experience is proved only for a cohort within about half a standard error of its tariff. About the mean over the claims. The rule sees the cohort's separate years and the tariff.
   Setting and rule of 183: `y` the plain mean of the `T ≥ 3` independent years measured from the tariff, `v` its unknown variance, any laws with a variance, also different ones by year. Rate: `y − η·m·S/(S + m²)`, averaged over the `T` ways to cut `3⌊T/3⌋` consecutive years into three blocks (`m`, `S` the mean of the block means and its usual variance estimate); at three years `y − η·y·S/(S + y²)`. Now for any share `0 ≤ η ≤ 1/2` instead of `η = 1/8`. *Price*: mean error minus the best fixed credibility's.
   **Claim** (Lean, `years_unknown`). With `d = η²T/(12⌊T/3⌋)` (`η²/4` when `T` is divisible by three, at most `5η²/12`): the price is at most `(1 − η/3 + d)v` for every level, and the mean error at most `(1 + η + d)v`, wherever the cohort is.

   | `η` | guaranteed price, three years / any number | largest found | largest loss against own experience, proved / found |
   |---|---|---|---|
   | 1/8 (183's rule) | 0.962 / 0.965 (was 0.982) | 0.960 | 13 % / 13 % |
   | 1/4 | 0.932 / 0.943 | 0.922 | 27–28 % / 27 % |
   | 1/2 | 0.896 / 0.938 | 0.855 | 56–60 % / 56 % |

   (Largest found: `notes/years_unknown.py`, the same law every year, two points, at three years also three points; `η` = 1/2 at three to six and eight years, else three and five; the reviewer also took different laws by year, three to five and seven years, and found none larger. A search, no proof.) The price is largest at the tariff (computed). The loss is largest for a cohort far *below* its tariff with a rare large claim; at three years its bound is `(1 + η/2)²`, approached in the limit (by hand). Far *above* the tariff, with rare large claims, the largest loss found was 8 % at `η` = 1/2 (reviewer, two-point laws, three years).
   **The step behind it** (Lean, `three_facts`). For three independent years with any laws, the mean of noise times step is at least `(v − 2μ²)/6`, `μ` the distance to the tariff. 183 had `v/6 − |μ|√v`: the loss in `μ` is of second order, not of first.
   **A fitted tariff** (Lean, `years_unknown` with `fitted_tariff`). The tariff may be random as long as it is independent of the cohort's own years, for instance the average of the *other* cohorts, with any weights not computed from the cohort's own years and any unknown variances: the price against every fixed credibility towards that same tariff is unchanged. Summed over a portfolio of independent cohorts (by hand): the total error is at most that of the best fixed credibility towards the same averages, chosen cohort by cohort with levels and variances known, plus `(1 − η/3 + d)` times own experience's total error. This caps the loss; it does not show a gain. An average that contains the cohort's own years is not covered.
   **Who does worse than with own experience.** At `η` = 1/2 not a cohort within 0.56 standard errors of the tariff when `T` is divisible by three, 0.50 at four years, 0.43 at five (by hand, from the bounds on the step inside the proof; the theorem alone gives less). None was found up to about 0.9 (computed); at three years one is worse at 1.0. Further out it can lose, up to the last column.
   *What it needs.* Years independent of each other, the tariff independent of the cohort's own years. Common: skewed claims, unknown and unequal noise, three or more years. Not common: the plain mean of the years with unequal volumes (the volume-weighted one: 189), no year effect.
   *For practice.* 6 to 10 % is still small next to what credibility gains where cohorts are alike; the point is that it needs no claims law, no variance and no large portfolio. No proposal for the default.
   *Left.* The best rule (floors by hand 0.75 / 0.5 / 0.42 at 3 / 4 / 5 years, 183).
   *Reviewed* by an agent that had not written it: no Lean statement false, no bound broken; the draft claimed 10 % for every number of years and left out how the tariff may be weighted.
   *Prior art* (§10dn): regret of shrinking one normal mean is old (Magnus 2002; Hansen 2015); not found: a law-free one without a known variance.
   *Credit:* not found (register N62); closest work logged: Inada (1984), Asimit, Chen & Lassance (2026).
   <!-- novelty: N62 2026-12-25 -->
189. **The guard without a known noise variance for the volume-weighted mean: it works if the years can be cut into three blocks of nearly equal volume** (2026-12-25; roadmap §2p item 6; `Selection/YearsUnknown.lean`; → 183, 188).
   It needs one cohort with three or more years, no portfolio, and is the same for normal and rare claims. A cap on the loss against the best fixed credibility, not a gain. About the mean over the claims. 188 is for the plain mean of the years; a tariff uses the volume-weighted one.
   *Rule.* Cut the years into three blocks, from the volumes only, as equal in volume as possible. `x₁, x₂, x₃` the blocks' volume-weighted means measured from the tariff, `h₁, h₂, h₃` their shares of the volume, `y = Σhₖxₖ` own experience, `m` the plain mean of the three, `S = Σ(xₖ − m)²/6`. Rate: tariff `+ y − η·m·S/(S + m²)`. `ε` = the largest `|3hₖ − 1|`: how far a share is from a third, relatively. The table's `η` is the smaller of `(1 − ε)²/2` and `2(1/3 − ε)`.
   **Claim** (Lean, `weighted_unknown`). Years independent with one level, any laws with a variance, also different by year; `v` the unknown variance of `y`, `V` that of `m` (between `v/(1 + ε)²` and `v/(1 − ε)²`). For `0 ≤ η ≤ (1 − ε)²/2` the mean error is at most that of any fixed credibility, chosen knowing the level and `v`, plus `v − η(1/3 − ε − η/4)V`; and at most `v + η(1 + ε + η/4)V`. So the guaranteed price is below own experience's when `ε < 1/3 − η/4`. At `ε = 0` it is 188's. Since 190 Lean states it for the years themselves, as a corollary of `cuts_unknown`, which also has the bound on the error; the range of `V` is by hand now.

   | `ε` | `η` | guaranteed price (found) | largest error against own experience, proved (found) |
   |---|---|---|---|
   | 0 | 0.50 | 0.896 (0.855) | 1.56 (1.56) |
   | 0.05 | 0.45 | 0.930 (0.867) | 1.58 (1.53) |
   | 0.10 | 0.41 | 0.956 (0.880) | 1.60 (1.50) |
   | 0.20 | 0.27 | 0.988 (0.920) | 1.53 (1.36) |

   (`notes/weighted_guard.py`; found: three two-point laws with free variances, a search and no proof.)
   *Why.* Own experience's noise is the plain mean's plus `Σ(hₖ − 1/3)·noiseₖ`, whose root mean square is at most `ε√V`; the step's is at most `√V/2`.
   **How even can blocks be?** (simulated volumes, not real data; same script: year volumes lognormal around one size, best of all cuts.) Share of cohorts whose guaranteed price is at most 0.97, at a spread of 10 % / 30 % between years: three years 78 / 16 %; four 0 / 10; five 0 / 25; six 100 / 89; seven 8 / 95; eight 17 / 98; nine 100 / 100; ten 94 / 100. So it is for six or nine years; for ten if the volumes vary a little; for seven and eight only if they vary clearly (30 %); for three only if they are even. Four and five seldom split well.
   *Fitted tariff:* as in 188, by the same argument for each value of the tariff: independent of the cohort's own claims, such as the average of the other cohorts (by hand; volumes given).
   *What it needs.* Common: skewed claims, unknown and unequal noise. Not always: six years with one level, no trend and no year effect (for an effect common to all, index the years first; not proved here). Volumes are taken as given, not as informative about the claims.
   *For practice.* Guaranteed: 10 % with equal blocks, 7 % at `ε` = 0.05, 4 % at 0.10, 1 % at 0.20. No proposal for the default.
   *Settled by 190* for four and five years: the step averaged over cuts that leave years out.
   *Left.* The term in `ε` is crude: found prices rise by 0.01, 0.03 and 0.07 at `ε` = 0.05, 0.10 and 0.20, proved ones by 0.03, 0.06 and 0.09.
   *Reviewed* by an agent that had not written it: no bound broken; the draft said "six years or more", which seven and eight years of like volume contradict.
   *Prior art:* as 188 (§10dn).
   <!-- novelty: N62 2026-12-25 -->
190. **One guard for any volumes and any number of years from three on, with a guarantee computed from the volumes alone (it can be nil)** (2026-12-25; roadmap §2p item 6; `Selection/YearsUnknown.lean`; → 183, 188, 189; 183 (b), 188 and 189 are now special cases, 189's error bound through `cuts_unknown`).
   It needs one cohort with three or more separate years and no portfolio; the guarantee is the same for normal and rare claims. A cap on the loss against the best fixed credibility, not a gain. About the mean over the claims. No noise variance is needed.
   *Rule.* Take any list of cuts of some or all of the years into three blocks, chosen from the volumes only. Each cut `q` gives a step `m·S/(S + m²)` from its three volume-weighted block means, measured from the tariff (`m` their plain mean, `S` its usual variance estimate). Rate: own experience (volume-weighted) less `Σ a_q·step_q`, `a_q ≥ 0`.
   **Claim** (Lean, `cuts_price`). Independent years with one level, any claims laws with a variance, also different by year. `H` is the volume share of a year's block, `s` the cut's share of all volume, `ε` its largest `|3H/s − 1|`. If for every year, summed over the cuts that contain it,
   `2Σ_all a·s + 4Σ a·s/(9H²) ≤ 3` and `Σ (a·s(1/3 − ε) − a·(Σ_all a)/4)/(9H²) ≥ p`, then the mean error is at most that of any fixed credibility, chosen knowing the level and the variance, plus `(1 − p)` times own experience's error: `p` is the guaranteed saving, as a share of own experience's error. For a given sum of the weights the best ones are a small linear programme; the script tries seven sums, so slightly better guarantees exist (0.917 instead of 0.921 in one six-year example, reviewer).
   `cuts_unknown` has the same with the years' variances in it, and a bound on the error wherever the cohort is, without the first condition.
   **How much** (guaranteed price, own experience = 1; `notes/cuts_guard.py`, seed 190; year volumes lognormal around one size). Median [90 % quantile]:

   | years | equal | spread 10 % | 30 % | 60 % |
   |---|---|---|---|---|
   | 3 | 0.896 | 0.954 [0.985] | 0.999 [1.000] | 1.000 [1.000] |
   | 4 | 0.917 | 0.958 [0.975] | 0.986 [0.999] | 0.997 [1.000] |
   | 5 | 0.933 | 0.964 [0.976] | 0.974 [0.985] | 0.971 [1.000] |
   | 6 | 0.896 | 0.917 [0.926] | 0.937 [0.949] | 0.940 [0.994] |
   | 7 | 0.906 | 0.918 [0.932] | 0.920 [0.936] | 0.925 [0.942] |

   With the volumes of real cohorts (volumes only, no claims read): workers' compensation 0.922 at seven years and 0.972 at five; three CAS lines, five years, 0.969 to 0.973; motor cells, three years, 0.965. So the median saving is about 3 % at three to five years and 8 % at seven; for a tenth of the motor cells it is nil. With three years and a 30 % spread 44 % of simulated cohorts get practically nothing (under 0.05 %; reviewer). In one example (volumes 3 2 4 3 5) the guarantee is 0.959, the largest price found 0.881, the largest error found 1.50, the proved bound on it at most 1.63 (reviewer; a search, no proof).
   **A fitted tariff, for any rule** (Lean, `fitted_tariff`). If a rule's mean error is at most `K + c²·(distance to the tariff)²` for every distance, then with a random tariff independent of the cohort's own years it is at most `K + c²` times the tariff's own mean squared error. So the bound holds towards the average of the other cohorts; summed over cohorts by hand (188).
   *What it needs.* Common: skewed claims, unknown and unequal noise, volumes that change. Not always: one level over the years, no trend, no year effect; volumes that say nothing about the claims.
   *For practice.* Small. The point is that nothing is assumed about the claims or the noise and that the number is known before any claim is seen. No proposal for the default.
   *Left.* The term in `ε` is crude (189). A year effect common to all cohorts: index first, not proved here.
   *Reviewed* by an agent that had not written it: no Lean statement false or vacuous, no bound broken in 1612 searches (three to six years, laws different by year, up to 29 cuts); the draft hid how often the guarantee is nil and called the whole programme linear.
   *Prior art:* as 188 (§10dn).
   <!-- novelty: N62 2026-12-25 -->
191. **When pulling a noise variance towards the pool lowers the error of the rate** (2026-12-25; roadmap §2q; S92, S229, S231, S232; `Price/ShrinkRates.lean`, `Price/ShrinkHeavyTails.lean`; → 150, 155, 163).
   One cohort, collective mean and `τ²` known, noise variance `v` of the own mean, own estimate `s`, pool `p` a given number (or from other, independent cohorts: then read (b) for each value of `p`). Plugged in: `Ws + (1 − W)p`, `W` fixed.
   **Claim** (Lean).
   (a) *A ceiling on full pooling, any claims law with two moments.* The rate built on `p` has at most `1 + (p − v)²/(4pv)` times the best linear rule's error (the best fixed factor), whatever `τ²` and the volume; attained at `τ² = p`. So if the pool is within a factor `H` of the truth, the loss is at most `(H − 1)²/(4H)`: 4 % at 1.5, 12.5 % at 2, 33 % at 3, 56 % at 4. For `W = 0` only, and `H` is about this cohort's true `v`, which nobody observes.
   (b) *Own estimate independent of the own mean* (normal claims, or a variance from other data), `E s ≤ v`, `σ²v²` the mean of `(v − s)²` where `s < v`: if `p` is within a factor `1 + σ` of `v`, **every** `W` is at least as good on average as the own estimate, for every `τ²` and volume (`integral_rate_sq_pull_le`, for the rate itself).
   For normal years `1 + σ` is 1.51, 1.40, 1.29 at 3, 5, 10 years (exactly `1 + √(1 − 2/e)` at three, else Monte Carlo). The other way: full pooling is worse if `z(p)·|p − v| > √κ·v`, `κ` the relative variance of `s` (`√κ` = 1, 0.71, 0.47 for normal years). Between the two it depends on `τ²` and the law.
   (c) *Heavy tails, level added to the noise: no condition exists.* For every number of years from two on, `τ²`, `v`, `W < 1` and `C` there is a symmetric bounded law for a year's noise, the same every year, such that pulling to the **exactly right** pool costs more than `C` times the own estimate's error. So nothing said in `τ²`, volumes, years and spread of the variances can be enough for every claims law.
   The law is extreme: most cohorts have no noise at all, and then `s = 0` and the own mean is exact. The loss is relative; full pooling still has the best linear error. It is no advice to trust the variance of a cohort without claims.
   (d) *Why.* The rate's error given the noise is `z²ε² + (1 − z)²τ²`: the factor wants the mean of `ε²` given `s`, not `v`. And `Cov(ε², σ̂²) = κ₄/w²` for any yearly volumes `wₜ` with sum `w`, if a year has variance `σ²/wₜ` and fourth cumulant `κ₄/wₜ³` (as compound Poisson has): zero for normal claims, positive for heavy tails. A large year moves the mean and the own variance together.
   *By hand:* with equal variances, equal yearly volumes and the right pool, the best linear weight on the own estimate for `ε²` is `g/(g + 2/(T − 1))`, `g` the excess kurtosis of the cohort's own mean (cut at zero; with unequal yearly volumes it is lower, 0.10 instead of 0.26 in a reviewer's example). This is the best weight for the rate only as `τ² → ∞`. A credibility formula for the *variances* (the default's `Wⱼ`) counts the same kurtosis as noise and gives less weight.
   (e) *The data need not tell.* An example: two worlds of cohorts with two yes/no years each (in one, a sixth of the cohorts has a claim every year) have the same law of all data, however many cohorts, and the same mean, `τ²` and pool. Full pooling has 108 % more error than the own estimate in one and 48 % less in the other; half pooling 19 % more and 19 % less. *By hand:* `T` yes/no years fix `T` moments of the claim probability, the difference in error needs one more. (The moment gap is Robbins' known obstacle.)
   *How far it goes:* not far. Reviewer, linear programme over all laws of the claim probability with the same data, on a grid: with probabilities at most 0.7 and 2, 3 or 5 years the sign was settled in every case (about 150 laws each; pooling better); with probabilities up to 1 it was open in about 8 % of the cases at two and three years, in none at five. It belongs to bounded data: claim counts from a mixed Poisson law fix the whole law of the levels when cohorts are many. So "no data can tell" is *not* shown for claim counts; how many cohorts are needed there is open.
   What data can do for every law with independent years: a held-out year compares two whole fits without bias, but for `T − 1` years of history; with few cohorts that comparison is noisy (153, S77).
   *Since then:* which effect wins near full pooling when the level multiplies the claim count: Finding 192. The whole fit, everything from the same claims: Finding 202.
   **Explored** (known mean and `τ²`, pool exactly right; Monte Carlo, scripts not kept). *Level added to the noise*, compound Poisson with gamma claim sizes (coefficient of variation 0, 1, 3), 2 or 20 expected claims, 3, 5, 10 years, `z` = 0.2, 0.5, 0.8: the best `W` was 0.05 to 0.85, nearly always above zero, and full pooling cost up to 2.3 times the best `W`'s error.
   *Level multiplies the claim count* (gamma levels, also 100 claims): with those claim sizes full pooling was within 4 % of the best `W` in every world, the own estimate 5 to 130 % above it. Then a high level makes the own variance high too, and trusting that variance cuts the credibility of exactly the cohorts that deserve it.
   **Not with rare large claims** (reviewer; confirmed here with fresh draws, 400 000 cohorts): two claims a year, one in a hundred thirty times the usual size, three years, `z` = 0.33: full pooling has 47 % more error than the best `W` = 0.90 and the own variance 4 % more. One in five hundred 200 times the usual size, ten years, `z` = 0.05: 38 % both, best `W` 0.95.
   So the first draft's sentence, that pooling is near the best whenever the level multiplies the claim count, was wrong: rare large claims turn it round, in ordinary claim counts too, with the pool exactly right.
   *What was run:* two such grids (one run each), one confirmation run of two worlds, one attack on (b) with 60 000 random laws (none broke it), two searches for the example in (e) and one stopped for time. Random search gave sign changes as in (e) at two and three years and none at five (6000 draws of support points each, weights 0 and 1/2), so (e) is shown for short histories only.
   **What it means for the default** (`corrBS/3`; not changed). It is neither proved right nor refuted.
   *Keep it* for cohorts of one kind (same line, same limits) whose claims are many or limited in size. If their true noise per unit of volume is within a factor 2 of the pool, full pooling is at most 12.5 % from the best linear rule. The default lies between pooling and own variances, and has no proved ceiling of its own.
   *Limit or split off large claims first.* Where one rare claim can be tens of times the usual size, the pull itself costs, also when the pool is right (explored; proved in the extreme). There the own variance does some of the work a limit on claim size does better: it cuts the credibility of the cohort that had the large claim. (That a limit is better is a judgement, not shown here.)
   *Do not pull* across kinds of business whose noise per unit differs by a known factor of about 2 or more: give each kind its own pool. Beyond a factor `1 + √κ` (2.0, 1.7, 1.5 at 3, 5, 10 normal years), at high `z`, pooling loses.
   *Switching it off* for all is not supported either: without rare large claims the own variances were the worst choice in the grid above.
   No new default is proposed, so no protocol was written: nothing here is a rule the data can apply. A candidate for one is how much of the claims sits in few large ones.
   *Limits.* Known mean and `τ²`, one cohort at a time, `W` given: not the fitted default, whose `τ̂²`, average, `Wⱼ` and pool come from the same data (163 (d) covers those, under normal noise). (b) needs independence, which skewed claims do not have. The spread between cohorts that decides is that of the *true* variances, which few years show badly.
   *Prior art* (`literature.md` §10do): shrinking means and variances together is a large literature under normal noise; Wang & Fuller (2003) have the error with own variance estimates. That a positive excess kurtosis correlates the own variance with the own mean's squared error, and so makes it informative for shrinking the mean, is in print as a heuristic with simulations (Chen, Deb & Ignatiadis 2026, working paper): the mechanism of (d) is theirs as much as ours. *Corrected 2026-12-25:* a first version counted it as not found. Wang's thesis (2000, with Fuller; read in part) treats skewed sampling errors (the bias, Finding 35) and not this covariance, and compares no pooled with own variances; the journal version, Wang & Fuller (2003), was not read. That data on `T` yes/no trials fix only `T` moments is known (Robbins; Griffin & Krutchkoff 1971, Sivaganesan & Berger 1993). (a) is a short step (compare 152). (b), (c) and (e) were not found, nor the use of the same cumulant as noise for the variance (few searches, mostly abstracts).
   *Credit:* not found (register N63); known in part (Chen, Deb & Ignatiadis (2026)); closest work logged: Maiti, Ren & Sinha (2014).
   <!-- novelty: N63 2026-12-25b -->
192. **Noise that grows with the level: which skewness wins when a noise variance is pulled to the pool** (2026-12-25; roadmap §2q, first item left by 191; `Price/ShrinkProportional.lean`, `Distribution/ShrinkPoisson.lean`; → 150, 191).
   One cohort, collective mean `m` and level variance `τ²` known; its level (expected cost per unit of volume) is `m + θ ≥ 0`. Given the level the years are independent and the noise's variance, third and fourth cumulant are proportional to it, as when the level multiplies a Poisson claim count.
   `φₖ = E Xᵏ/E X` for claim size `X`, `S` the total volume, `G = m·Eθ³/τ⁴` the level's skewness (gamma 2, lognormal `3 + τ²/m²`). Plugged in: `Ws + (1 − W)p`, `s` the own estimate (volume weights, `n − 1`), `p` the average noise variance over the levels.
   *Two effects.* A large claim moves the own mean and `s` together: trust `s`. A high level makes `s` high just when the own mean deserves credibility: do not.
   **Claim** (Lean).
   (a) *Which wins, near full pooling.* As `W` rises from 0 the rate's error falls if `m(φ₄ − φ₂φ₃) + Sτ²(φ₃ + φ₂²(1 − G)) > 0` and rises if it is `< 0`. Any volumes, two or more years; the level needs three moments, the claims four. For any other pool the slope is in closed form too (`slope_proportional`).
   (b) *The claims' side never speaks for the pool:* `φ₂² ≤ φ₃` and `φ₂φ₃ ≤ φ₄` for every claim size law. So for a level no more skewed than a gamma law (`G ≤ 2`) and positive claim sizes not all equal, some small `W > 0` beats full pooling, even with the pool exactly right.
   (c) *A skewed level can win:* the balance is negative iff `G > 1 + φ₃/φ₂² + m(φ₄ − φ₂φ₃)/(Sτ²φ₂²)`; then every small trust in `s` costs. The bound falls as the cohort grows; for claims of one size it is 2.
   (d) Poisson claim counts of finitely many sizes, any level law with three moments, meet the assumptions (`proportionalNoise_countKernel`). For a claim size law with infinitely many sizes that is standard, not in Lean.
   *At equality* the slope is zero and the sign decides nothing. A gamma level with claims of one size is there, and full pooling is then the Bayes rate, best over every `W` (known; not in Lean here).
   **Not a condition for the default.** The sign is about small `W` only: not how much trust is best, nor whether half pulling or the own variance beats full pooling. That question was open here; Finding 193 answers it in part (a condition for extreme cases, none that decides all).
   **Explored** (Monte Carlo, scripts not kept, no protocol). *Formula:* 30 worlds against the simulated slope, and 44 more by a reviewer (unequal volumes, `m` = 0.4 and 2.5): all within 3 standard errors. A first run of 48 worlds used a step of 0.01 in `W` instead of the slope and missed in several; the exact integrand settled it.
   *Size,* 72 worlds (gamma and lognormal levels, `τ²/m²` 0.1 and 0.5, 2, 20 and 100 expected claims, 3 and 10 years; 400 000 cohorts each; error against the best `W` of a grid of 21, so slightly flattering to the best):

   | claims | worlds | full pooling | half | own variance |
   |---|---|---|---|---|
   | one size | 24 | 0 % | 1 to 24 % | 5 to 159 % |
   | one in ten 5 times as large | 24 | 0 to 3 % | 0 to 23 % | 7 to 146 % |
   | one in a hundred 30 times as large | 24 | 1 to 33 % | 0 to 15 % | 6 to 140 % |

   Half pulling beat full pooling in 0, 4 and 19 of the 24, the own variance in 0, 0 and 6; the balance was positive in 0, 18 and 24. So a positive balance is weak evidence for a real pull: with mild claims the gain is at most 3 % and `W` = 0.5 usually loses.
   *Same moments, different claims:* two claim laws with equal moments up to the fourth gave nearly the same comparison with full pooling: mostly within 0.02 of its error, once 0.06 (standard error about 0.02), in 16 pairs and 4 more nearer a change of sign; no sign change was established.
   **What it means for the default** (`corrBS/3`; not changed): the advice of 191 stands and has a reason. Without rare large claims, full or strong pooling is close to the best; with them it is not, whatever the level's skewness up to a gamma law's, so limit large claims first.
   *Limits.* Known mean, `τ²` and pool; one cohort; no size of the gain proved; claim sizes without a fourth moment are outside. The whole fit is not covered. (Since: Finding 202.)
   *Prior art* (`literature.md` §10dp): a short step, about six lines from the textbook covariances of a sample mean and variance (§10fc; corrected 2026-12-29, before: "not found"). Le Courtois (2021) has the best quadratic rule, not this comparison; for Poisson counts his quadratic term changes sign at the same level skewness, `G = 2`. The mechanism by which kurtosis speaks for `s` is known (191).
   *Credit:* short step (textbook moments); closest work logged: Le Courtois (2021).
   <!-- novelty: N64 2026-12-29 -->
193. **A larger pull: a condition exists, but the moments do not decide every case** (2026-12-25; roadmap §2q, first item left by 192; `Price/ShrinkLarge.lean`, `Price/ShrinkUndecided.lean`, `Distribution/ShrinkPoisson.lean`; → 191, 192).
   Setting and symbols of 192: known mean `m` and `τ²`, noise proportional to the level, `Ws + (1 − W)p` plugged in, `p` exactly right. Now `W` is fixed in `(0, 1]`: 1/2 is half pooling, 1 the own variance alone.
   "The same moments" are the level's first three, `φ₂, φ₃, φ₄`, the volumes and the number of years.
   **Claim** (Lean).
   (a) *A condition exists.* Fix `W`, `m`, `τ²`, the level's third moment, `φ₂` and equal yearly volumes, two or more years. There is a `δ > 0` such that `W` beats full pooling whenever `φ₃² ≥ (1 − δ)φ₂φ₄` and `φ₃ ≥ φ₂/δ`.
   In words: nearly all the noise variance comes from rare claims of about one, very large, size. Then `s` is small unless such a claim came, and large when it did. Unequal volumes need one more inequality, in the volumes (`pull_beats_pool_of_large`).
   (b) *Claims can meet it:* for every such `W`, `φ₂` and every level law with three moments there are Poisson claims of two sizes for which `W` wins (`exists_claims_pull_beats`).
   (c) *No condition decides every case*, for `W` = 1/2 or 1. Two kinds of cohorts have the same level law, volumes, pool and `φ₂, φ₃, φ₄`. In one, half pooling has over 30 % more error than full pooling and the own variance 78 % more; in the other at least 31 % and 17 % less.
   So a border like 192's, in closed form in these moments, does not exist for these two `W`. The balance of 192 is positive in both (`G` = 2/3), so a positive balance does not carry over to half pooling.
   The example is a corner: two years, three cohorts in four with level 0, and a yearly cost with three values, which has the moments asked for but is not a sum of Poisson claims.
   (d) *A ceiling* on the error for every `W`, any volumes and any pool, in these moments (`sqrt_pullErr_proportional_le`); (a) is its limit. It is crude.
   **How far (a) reaches: not to practice.** `δ` depends on everything held fixed and is not computed. The ceiling (at one choice of its two free numbers) showed no gain (to within 0.01 %) in any of 54 mixtures of claims of size 1 and 30 to a million times that, for `W` = 1/2 or 1.
   It did at noise 0.5 or 2 times `τ²` once the large claims were ten thousand times the small ones and nearly all the noise. `φ₃²/(φ₂φ₄)` near one is not enough by itself: simulated at 0.999 (claims 1000 times the usual, `τ²/m²` = 0.1) the own variance had about 2.5 times full pooling's error.
   **Explored** (scripts not kept, no protocol).
   *Search for (c):* 5812 sets of six yearly costs, five shares of cohorts without claims; opposite signs for `W` = 1/2 or 1 in 11 873 of 29 060 cases, for both in 1945. The example in Lean was chosen from these as the clearest, so its sizes are not typical.
   *Poisson claims* (computed by summing the counts, two years, levels of two values): opposite signs are also found, smaller. A first search of 150 pairs of claim laws gave one, 1.3 % each way (not repeated at three gamma levels).
   A second (5282 pairs, six mean levels, four `W`) gave 1509; the clearest was 9 % less against 8 % more at `W` = 0.75. Selected, not proved. It fits 192's simulation, where 20 pairs showed no clear change of sign.
   *Size:* 24 worlds (gamma levels, three years, 400 000 cohorts, one run): with one claim in a hundred 30 times the usual size half pooling went from 15 % less to 3 % more error, the own variance from 10 % less to 117 % more.
   **What it means for the default** (`corrBS/3`; not changed). No rule in these moments can say for every portfolio whether to pull halfway, and the rule that is proved covers only extremes. The advice of 191 stands: limit large claims first, then pool strongly.
   *Limits.* Known mean, `τ²` and pool; one cohort. Not shown: (c) for Poisson counts or other `W`, a threshold for (a), a condition under which full pooling beats a fixed `W`. The whole fit is not covered. (Since: Finding 202.)
   *Prior art* (`literature.md` §10dq): not found (two searches, abstracts only). That finitely many moments leave a mean of a non-polynomial function open is classical; the example uses only that.
   <!-- novelty: N65 2026-12-25 -->

194. **Bühlmann–Straub at the expected `τ̂²` costs at most `A/a` times the best rule, for any number of correlated cohorts** (2026-12-25; roadmap §2g (c), left open by 49; `Core/ExpectedFit.lean`, `Fitting/ExpectedFit.lean`; → 20, 49, 50).
   *Setting.* `K = τ²I + V`, `L = τ²I`, noise variances `Vᵢᵢ = s²/wᵢ` (one base variance), the noise correlation matrix of the cohort *estimates* with eigenvalues in `[a, A]`, `a > 0`, and average noise covariance
   `c̄ = Σᵢ≠ₖ wᵢwₖVᵢₖ/Σᵢ≠ₖ wᵢwₖ ≥ 0`. The rule: no correlation, and the **constant** `max(τ² − c̄, 0)`, i.e. `max(E τ̂², 0)`, for `τ²`.
   **Proved** (`Core.predMse_expectedFit_le`; for the thesis model `Model.expectedFit_le`): its MSE is at most `A/a` times the smallest, for every `J`, volumes, `τ² > 0` and target. The same for every working variance between
   `max(τ² − c̄, 0)` and `τ²`. Equal correlations `r` between the estimates (`Core.predMse_expectedFit_equicorr_le`): `(1 + (J − 1)r)/(1 − r)`.
   *Not the fit itself.* With the random `τ̂²` the cost can be larger or smaller (S239: 1.15 against 1.00 at `r = 0`; 1.95 against 3.33 at `r = 0.5`, `J = 11`); nothing here bounds it (two cohorts or equal volumes: 195).
   *Idea.* Let `f` be the smallest value of `τ²|d − eⱼ|² + Σ Vᵢᵢdᵢ²` over weights with sum one. Every rule costs at least `a·f`. The fit costs at most `A·f`, because `c̄ Σuᵢ² ≤ (A − 1) Σ Vᵢᵢuᵢ²` for every `u` with sum zero
   (`avgCov_mul_sum_sq_le`): `c̄` is small when one cohort holds nearly all volume, by exactly the factor needed. That step is a trace bound: with shares `p`, `Σuᵢ² ≤ (1 − Σpᵢ²) Σ uᵢ²/pᵢ`, equality for two cohorts.
   **No bound in `r` alone, for `0 < r < 1`** (by hand, checked numerically; not in Lean): target volume 1, `m = J − 1` others of volume `1/m`, `s² = 1`, `τ² = c̄`. The rule is then the volume-weighted mean, its MSE is exactly
   `1/W + 2c̄(1 − pⱼ) = 1/2 + c̄` with `c̄ = r(m − 1 + 2√m)/(3 − 1/m) ≥ r(m − 1)/3`, and the cohort's own estimate has MSE 1. So the ratio is at least `1/2 + r(m − 1)/3`: growth with `J` is real, for the constant rule.
   *Not sharp.* Two cohorts: `(1 + r)/(1 − r)` against the true `1/(1 − r²)`. Largest found for equal correlations (search, S239), `A/a` in brackets: `J = 3`: 1.097 (1.75), 1.635 (4), 4.03 (13) at `r` = 0.2, 0.5, 0.8; `J = 6`: 1.29 (2.5),
   2.56 (7), 7.84 (25). For `J` up to 50 it was above Finding 20's bound for every `J ≥ 3` and about a third of `A/a` for large `J` (0.32 to 0.36 at `J = 50`; a sketch, not a proof, suggests the limit `6 − 4√2 = 0.343`).
   For `J ≥ 3` the worst case was always at `τ² = c̄`. For small correlations the bound is `1 + O(r)` while the largest ratios found look like `1 + O(r²)`. **Open:** the sharp constant.
   *`c̄ ≥ 0` is needed.* Volumes (1, 10⁴, 1, 1), correlations `0.9·sᵢsₖ` with signs `s` = (1, −1, 1, 1), `τ² = 10⁻⁷`, cohort 1: ratio 47.0 against `A/a` = 37 (exact fractions, S239). No bound for `c̄ < 0` is known here; an obscure case, parked.
   *Cutting at zero is needed.* With a negative working variance the ratio has no bound from three cohorts on: volumes (1, 1, 0.134), `r = 0.8`, `τ² − c̄ → −1` gives 2.8·10⁷ and rising (computed).
   *Tried.* Besides S239: random and hill-climbing searches over general correlation matrices with `c̄ ≥ 0`, `J` = 2 to 6, in double precision, and by the reviewer (AI) at 70 digits in some 900,000 cases, `J` = 2 to 6: no violation. Two ratios
   above 600 for `c̄ < 0` came from numerically singular matrices and were dropped. Those scripts are not kept.
   *Prior art* (`literature.md` §10dr): not found (two searches, abstracts only).
   <!-- novelty: N66 2026-12-25 -->
   *Credit:* not found (register N66); closest work logged: Strand (1974).

195. **Bühlmann–Straub with its own random `τ̂²`: bounded against the best rule for equal volumes, not for very unequal ones; the good constants need normal-like claims** (2026-12-25; roadmap §2g (c), left open by 49, 50, 194;
   `Price/FittedAgainstBest.lean`, `FittedTwo`, `FittedEqual`, `FittedAnyLaw`; `Distribution/FittedBestNormal.lean`, `FittedNoBound`; → 7, 49, 50, 127, 164, 194).
   *Setting.* Levels uncorrelated, one mean, variance `τ² > 0`; noise of the own means with variances `vᵢ = σ²/wᵢ`, uncorrelated with the levels. The rule: eq. (13)'s `τ̂²` from the same claims, cut at zero (the thesis suggests the cut later;
   the printed (13) has none), noise estimate `s ≥ 0` with mean at most `σ²` (for `σ̂²` with `1/J`, Finding 7). *Best* = any fixed weights with sum one, chosen with the true moments. Equal volumes: all cohorts' errors added, not each cohort's.
   **Proved, any claims law with a variance** (first and second moments only; `s` may depend on the claims):
   (a) two cohorts, any volumes and noise covariance: at most `2(1 + w₂/(w₁ + w₂)) < 4` times own experience's error `v₁`; equal volumes, any `J` and noise covariances: in total at most `2(2J − 1)v < 4Jv`. (164 has the same factor 4 for the total with the Fay–Herriot `τ̂²`; here the rule is judged over random levels.)
   (b) equal volumes, one correlation `0 < ρ ≤ 1`: in total at most `4/ρ` times the best. Useful when the correlation is not small: 8 at `ρ = 0.5`.
   **Proved under one more assumption:** given the differences between the cohorts and `s`, the best rule's error in those differences has mean zero. Jointly normal levels and noise with `s` independent of them meet it.
   (c) two cohorts, any volumes, noise covariance `0 ≤ c ≤ v₁` (`v₁` the noise variance of the cohort in question): at most `max(v₁, 2·best)`, own experience's error or twice the best rule's.
   (d) equal volumes, `0 ≤ ρ ≤ 1`: in total at most `max(Jv, 2·best)`, so `max(2, 1/ρ)` times the best for `ρ > 0`.
   (e) **normal claims**, `σ²` known, as (d): at most `3 + ρ` times the best, for every `J` and `τ²`, `ρ = 0` included. Any law meeting the assumption with `E q² ≤ ((J − 1)² + κ(J − 1))(E q/(J − 1))²`, `q = Σ(yⱼ − ȳ)²`: `1 + κ + ρ`. New against (d) only for `J ≥ 4`.
   **No constant for unequal volumes** (`no_bound_unequal`): two independent cohorts, normal claims, `σ²` known: cohort 1 pays at least `1 + (p/2)·v₁/(v₂ + 2τ²)` times the best, `p = P(Z² ≥ 2)`, `p/2 ≈ 0.079`; for any `τ²`, `σ²`, `w₂` and `B` some `w₁` gives more than `B`. A small cohort beside a large one, levels close:
   the best rule knows that `τ²` is small, one squared difference cannot tell. By (c) and (a) the loss is still limited in absolute terms.
   **Not cut at zero** (`uncut_not_integrable`): two cohorts, normal claims, `σ²` known, any noise covariance: infinite mean squared error. (Balanced, independent, `J ≤ 3`: already in 127, after Efron and Morris.)
   **The assumption is not mild.** By hand: independent cohorts, right-skewed noise in both, levels with one law, finite third moments: (c)'s assumption never holds (its third moment would need `(1 − β)κ₃(e₁) + βκ₃(e₂) = 0`, `0 < β < 1`). And (c) can then **fail** (S240, enumeration, not in Lean): `v = (1, 0.03)`, `τ² = 0.27`, noise two-point with
   a large value of probability 0.002 and 0.02: error 1.456, best 0.363, own 1. With one claim law in both cohorts the worst ratio to `max(v₁, 2·best)` in a grid was 0.76, 0.79, 0.94, 1.12, 1.29, 1.42, 1.47 at skewness 0.5, 1, 2, 3, 5, 10, 20 of the small cohort's mean. So (c) broke only from skewness between 2 and 3 on, *in this two-point family*; no general threshold is known.
   *(Corrected 2026-12-26, Finding 197: a threshold in skewness cannot exist; symmetric claims break (c) as well. It is the tails.)*
   (e) fails without normality too (by hand): independent equal cohorts, `τ² → 0`, very rare huge claims: the ratio comes near `J`.
   **Not sharp** (S240, numerical, normal): largest total ratio for equal volumes 1.33 (`J = 2`), 1.65 (`J = 10`), 1.92 (`J = 300`). Finding 49's four numbers at `ρ = 0` reproduced (1.303, 1.229, 1.147, 1.095).
   **Open:** three or more cohorts with unequal volumes and correlation; the sharp constants; how skewed claims may be for (c) *(answered in 197: skewness is not the condition)*; two cohorts with `c > v₁` (the larger of two strongly correlated ones), where `max(v₁, 2·best)` was exceeded by up to 1.42 (numerical). Negative correlation: no uniform bound (two cohorts, 108 times the best at `ρ = −0.99`, numerical).
   *For practice:* limit large claims first; cut `τ̂²` at zero; a small cohort beside one large one may get a rate far from the best possible, though under four times own experience's error. That cap is for two cohorts or equal volumes: with three or more very unequal ones 164 shows that there is none.
   *Tried.* Exploration, no protocol: a first script (too slow, stopped), the grid and random worlds now in S240 (other seeds before), and a review (AI) that broke the first wording, which did not say that skewed claims are left out; its searches (grid, linear programme with dependent noise: (c) exceeded by up to 1.75, (d) at `J = 2`, `ρ = 0` slightly, 3.88 against 3.82) are not kept, except the counterexample. (a) and (b) were added after that review.
   *Prior art* (`literature.md` §10ds): the factor for equal volumes is the positive-part James–Stein factor; for (e) at `ρ = 0` the exact error is in Efron & Morris (1973, (5.8) with (7.4); read in full, §10ee), a bound against the best rule is not stated there. Not found for correlated cohorts (three searches in SciSpace, one on the web, abstracts only).
   *Credit:* not found (register N67); closest work logged: Efron & Morris (1973), Robert (1988), Casella & Hwang (1982), Withers & Nadarajah (2011).
   <!-- novelty: N67 2026-12-28 -->

196. **The blend on a wrong covariance table: the factor-two condition protects it only when the average is weighted by credibility** (2026-12-25; left open by 132; `Price/DampedBlend.lean`; S241; → 132, 18, 133).
   *Setting.* `y` the cohort means, `Cov y = K = Σ + τ²I`; blend `fⱼ = aᵀy + zⱼ(yⱼ − aᵀy)` around any average `a`, `Σaⱼ = 1`; `a` and `z` made from a working `K̂` independent of `y`. MSE added over the cohorts with any weights `uⱼ ≥ 0` (1, or the volumes). Second moments only.
   *Idea.* Moving towards the own mean also uses the covariance between the average and the differences `yⱼ − aᵀy`. For the fitted rate (BLUP) these terms cancel in the sum; for the blend `2wᵀKa` is left, `w = u∘z − (Σuᵢzᵢ)a`. Variances of differences say nothing about it.
   **Proved:** (a) *exact:* `MSE(blend) − MSE(average) = Σuⱼ(zⱼ²Var(yⱼ − aᵀy) − 2τ²zⱼ(1 − aⱼ)) + 2wᵀKa`, any `K`, `a`, `z`.
   (b) *The condition:* if `aⱼ ∝ uⱼzⱼ` (credibility weights, as in classical Bühlmann–Straub), every `zⱼ` lies between 0 and the best factor on the working table, and no difference between cohorts has more than `2τ²/τ̂²` times its working variance, the blend is no worse than its average.
   So with `τ²` and the variances known, independent cohorts and a table damped at least halfway, it never loses.
   (c) *No other average:* if `a` is not proportional to `u∘z`, then beside every noise covariance there is one with the same variance for **every** difference under which the blend is worse. No condition on differences alone can protect it.
   (d) *How much:* under the condition of (b) but any `a`, the loss is at most `2√((2τ²/τ̂²)·V̂ar(wᵀy)·Var(aᵀy))`.
   **Counterexamples for the app's form** (GLS average and factors (26) from `K̂`, all strictly between 0 and 1 in both; in Lean, except that the range is not part of the second statement). *Three cohorts, `τ² = 1`, every difference exactly right:* noise `[[33,32,22],[32,33,22],[22,22,15]]`, working `[[2,1,0],[1,2,0],[0,0,2]]`: average 76, blend 77.26 (+1.7 %); the fitted rate is no worse than the average.
   *Independent cohorts, halfway:* noise variances 1, 144, 144, `τ² = 1/2`, `Σ̂` with the right variances and correlations −1, −1, 1: +0.14 %. So 132 (b) does not carry over.
   *Where the app's average is safe* (by hand): two cohorts, a diagonal table, or equal variances with one correlation: there GLS weights are `∝ z`. The package's default fit has one pooled correlation, not a free table; with unequal volumes and `ρ̂ ≠ 0` (c) applies to it, but no loss was computed for that fit.
   **How large in practice** (S241, exploration; tables from 5 or 20 normal periods, variances and `τ²` known, halfway): the app's blend lost to its average for 86 % of the tables in one of 24 rows (30 cohorts, 20 periods, `z = 0.1`, a yearly shock felt 0.7 to 1.3 times as much by the cohorts), by 0.2 % on average and 0.8 % at most; for 1 % in a second row; never in the other 22.
   Independent cohorts: largest loss found by search 0.43 % (`J = 3`), 0.30 % (4), 0.14 % (6); a search gives a lower limit only.
   **Against the condition as advice:** (b) compares with the blend's *own* average. The credibility-weighted average can itself be worse: in both counterexamples the protected blend has the larger error (80.8 against 77.3; 6.04 against 5.29), and in S241 it cost up to 34 % more than the app's blend when cohorts were correlated (0.5 % less to 34 % more), and 0.1 to 7 % less when independent. No reason to change the app's average.
   *For practice:* a table that is right about every difference between cohorts is enough for the BLUP, not for the blend: a shock common to nearly all cohorts but of uneven strength must be in the table. Then the loss is small; the gain at low `z` is small too.
   *Tried.* Before S241: one search with an ill-chosen scale (excess over `τ²Σzⱼ`, which can be near zero; its huge values mean nothing), the same search with `0 ≤ a, z ≤ 1` and without, a grid of integer tables for the second example. One seed for S241, nothing dropped.
   *Prior art* (`literature.md` §10dt): weights `∝ z` for the average are classical; (b), (c) not found (two searches, abstracts only). *General:* yes, (a) to (d) as stated. **Open:** the smallest loss-free damping for the app's own fit; `a`, `z` from the same data as `y`; volume-weighted MSE of the *fitted rate* of 132.
   <!-- novelty: N68 2026-12-25 -->
   **Lean:** (a) `Core.weightedMse_blendAround_sub`; (b) `Core.weightedMse_blendAround_le`, `Core.weightedMse_blendAround_damped_indep_le_of_half`; (c) `Core.exists_lt_weightedMse_blendAround`; (d) `Core.weightedMse_blendAround_le_add`; examples `Core.lt_sumMse_blend_exact_differences`, `Core.lt_sumMse_blend_damped_half`.

197. **Bühlmann–Straub with its own random `τ̂²`: skewness is not what matters; unbiased claims give `5/2` instead of `4`, and heavy tails break the better bound even when symmetric** (2026-12-26; left open by 195;
   `Price/FittedUnbiased.lean`, `Price/FittedHeavyTails.lean`; S242; → 195, 164).
   *Setting.* As 195, two cohorts, any volumes, `τ̂²` cut at zero; `v₁ = σ²/w₁` own experience's error, `r = w₂/(w₁ + w₂)`, noise estimate `s ≥ 0` with mean at most `σ²`.
   *Idea.* The factor 4 needs own noise that conspires with the rest. If its mean is zero given the rest, a large pull the wrong way must be paid for by pulls the right way.
   **Proved:** (a) *Own noise with mean zero given the levels, the other cohort's noise and `s`:* error at most `min(1 + 3r, 2.2 + 0.3r)·v₁ < 5/2·v₁`, any claims law with a variance. No limit on skewness or tails, and the noise variance may depend on the level. In words: the claims are unbiased given the risk (`E[X given Θ] = μ(Θ)`), the cohorts are
   independent, and `σ²` is known or comes from other data. A shock added equally to both cohorts is allowed (mean zero given the difference between the cohorts and `s`, uncorrelated with the own part). The larger of the two cohorts (`r < 1/2`) gets `1 + 3r`.
   (b) *No condition on skewness saves `max(v₁, 2·best)`:* volumes 1 and 100, `σ² = 1` known, levels `±1/2`, own noise 0 or `±10` (0.005 each), the other's `±0.1`; all independent and symmetric, every third moment zero: error more than 1.3 times that bound (1.386 by enumeration; best 0.338). Extreme on purpose: kurtosis 100.
   **Limits of (a):** `v₁` is the *whole* own error (a shared shock included), averaged over the levels: nothing is said about a cohort given its level. `s` must not be too high on average *for this cohort*: a pooled `σ̂²` 16 times a quiet cohort's own gave 2.85 times own experience (review, enumeration).
   A `σ̂²` from the same skewed claims depends on the own noise, so the usual fit is outside (a); there 195's factor 4 stands. Two cohorts only.
   **How sharp** (S242, linear programme, a lower limit of the worst case): 1.20, 1.77, 2.27, 2.39 at `r` = 0.1, 0.5, 0.9, 1, against 1.30, 2.35, 2.47, 2.5 proved. So 5/2 cannot go below 2.38 under (a)'s assumption alone; those worst cases have levels that are not independent or not of one law.
   **Tails instead of skewness** (S242, search, *not proved*): levels with one law, all variables independent, both noises' kurtosis capped: largest error found over `max(v₁, 2·best)` was 0.85, 0.98, 1.05, 1.15, 1.34 at kurtosis 3, 5, 6, 8, 20 (the larger of the symmetric and the free search). So it fails from somewhere below 6; whether it holds at 5 is a guess, since a search only finds failures.
   The kurtosis is that of a cohort's *mean*: 3 + (excess kurtosis of one claim)/(number of claims) for equal, independent claims.
   *For practice:* a small gain. The worst case against own experience improves from 4 to 2.5 (in root mean square from 2 to 1.58 times) when `σ²` is taken from elsewhere. It is still a worst case, above own experience, not a reason to use the fit. Limiting large claims stays the advice, for their tails, not their skewness.
   *Tried.* Exploration, no protocol: linear programmes for (a) and certificates with seven pairs of constants before `2.2 + 0.3r`; one search over laws in four shape classes and one with kurtosis caps before S242, other grids of worlds, same picture. Review (AI): 60,000 random laws reached 0.983 of the bound, none above; it found the limits of (a) above, which the first wording left out.
   *Prior art* (`literature.md` §10du, §10dx): neither found (three searches, abstracts only; the nearest, Withers and Nadarajah 2011, read in full: expansions for many units, no bound, nothing for two). *General:* yes for (a), (b); the kurtosis numbers are a picture of the laws visited.
   **Open:** a proved bound under a kurtosis cap; `σ̂²` from the same claims; three or more cohorts, also for equal volumes in total.
   <!-- novelty: N69 2026-12-26b -->
   **Lean:** (a) `FittedBest.two_fitted_le_unbiased`, `FittedBest.two_fitted_lt_indep`; (b) `FittedBest.HeavyTails.skewness_free_failure`.
   *Credit:* not found (register N69); closest work logged: Miyazaki, Judge & Yancey (1986), Dornheim & Brazauskas (2011).

198. **Own noise variances and under-pricing: the sign comes from claims arriving one by one, not from skewness, and needs claim sizes that do not depend on the level** (2026-12-26; question 3 of `notes/simulation-claims.md`, left open by 35;
   `Moments/WeightSign.lean`, `Price/OwnVarianceSign.lean`, `Price/OwnVarianceOverprices.lean`, `Distribution/CompoundPoisson.lean`, `FreqSevCohort.lean`, `FreqSevUnderprice.lean`; S243, S244; → 35, 117).
   *Setting.* Independent cohorts with the same expected claims `μ` per unit of volume before their level is known, correlation not fitted, each cohort's factor `zⱼ = τ²wⱼ/(τ²wⱼ + sⱼ)` with its own noise estimate `sⱼ`.
   *Idea.* A quiet record gets more weight. The rates come out low if quiet records are, on average, the cheap ones. With claims that arrive one by one they are: an extra claim raises the mean and, on average, the unrest.
   **Proved:** (a) *What the fit takes off, in every draw:* total of the rates minus own experience's `= −(1/τ²) Σⱼ zⱼ(σⱼ² − σ̄²)(mⱼ − m̄)`, for any noise variances and any `τ² > 0`, fitted or not (`σ̄²` the `z`-weighted mean, `m̄` the fitted level).
   So a fit lowers the total exactly when the cohorts with the larger variances also have the higher means, and by that amount. One pooled variance: zero. Keeping the total adds back exactly this, the same constant to every rate (`balanced_rate_eq`).
   (b) *The condition on the claims:* `E[m e^{−us}] ≤ E[m] E[e^{−us}]` for all `u ≥ 0` ("noisy records run high"). Then with `τ²` known every cohort's rate is at or below `μ` on average over levels and claims, for any volumes, and so is any weighted total. Nothing is said about a cohort given its level (a cheap one is still charged too much).
   The same for the average rate when the variances are pulled towards their plain average by one common factor fixed beforehand (cohorts of equal volume).
   (c) *Who meets it:* a Poisson number of claims with **any** claim-size law, the same whatever the cohort's level, any law of the level (the expected number of claims, the same in all years), any number of years, if each cohort's volume is the same every year. Cohorts may have different size laws. Nothing on skewness, tails or variances.
   Also claims whose split over the years is independent of the cohort's mean, for any yearly volumes; gamma years with shape proportional to volume are of that kind (Lukacs 1955; that step by hand).
   (d) *Right skew alone does not give it:* a year costs 0, 1 or 100 with probability 20 %, 79.99 %, 0.01 %; skewness 80, two cohorts, two years, `τ²` right: the rates are 8.7 % too **high** on average. The usual year costs 1, so two equal years are nearly always the expensive `(1, 1)`.
   (e) *Even volumes are needed for (c):* Poisson counts, volumes 5 and 1, 4 and 0.8 expected claims: for some small `a > 0` the weight `1/(a + s)` goes with a high total. The two years agree only at 0 and 0 or at 5 and 1 claims, and the second is the likelier. This breaks the condition; that a whole fit then over-prices is computed, not proved, and needs many nearly equal cohorts (volumes 5 to 1: not with two cohorts; with very many only at level differences of 5 % or less, review).
   **Computed, not in Lean:** (f) *Sizes that move with the level can turn the sign:* a cohort is equally likely "20 claims a year of size 1" or "1 claim a year of size 10", three even years, `τ²` right: +1.3 % with two cohorts, +2.7 % with 20 (S244). The noisy cohorts are the cheap ones there.
   **Limits.** "At or below": strictly below whenever there are claims and at least two cohorts and years is by hand, not in Lean. `τ²` is known; with `τ̂²` from the same claims, a fitted correlation, or the package's cohort-specific pulls, only (a) (no correlation) and simulation speak.
   (b) with the variances pulled is about the average rate, not each cohort's.
   **How large** (S243, exploration, 20 cohorts, 16 worlds): own variances with known `τ²` −0.7 to −48 % of the expected claims in 15 worlds, the most with 0.8 claims a year and skewed sizes; **+10.8 %** in one (two years with volumes 20 to 1, level differences of 3 %).
   With volumes up to 3 to 1 no positive sign was found in the exact two-year sums. The package's default (`corrBS/3`) was low in all 16: −0.0 to −0.5 % at 5 claims a year of equal size or with one short year, −1.7 to −3.0 % with skewed sizes, −4.6 to −17.4 % at 0.8 claims a year with skewed sizes. Bühlmann–Straub 0.
   *For practice:* unless the cohorts with few large claims are the cheap ones (f), expect a fit with own noise variances to charge too little in total, most for small cohorts with large claims, also when the variances are partly pooled as in the default. The shortfall can be read off one's own portfolio by (a): rates' total against own experience's.
   The balance step gives back exactly that amount, so without a fitted correlation it is the right correction and not a matter of taste (its mean is right for every claims law, 35 (b)); with a correlation it can cost (35). `E.fitVC` alone does not balance; use `E.keepTotal` or `E.balanceFit`.
   *Tried.* First looks before S243, all in scratch Python: a random search over compound Poisson laws whose volumes were uneven, with a grid too coarse to trust (dropped); exact sums for two years, three seeds, 22,335 cases, 685 with the wrong sign, all with uneven volumes; a grid of 1,110 three-point laws (264 over-price); whole fits in 56 worlds
   (none over-prices) and then 48 at low credibility chosen to make it fail (22 do). No protocol; the worlds of S243 were chosen after these.
   Review (AI) enumerated 227 random two-cohort cases of (b), (c) without a violation, and found (f) and the limits on (e): the first wording said "any law of the levels" without saying that sizes must not move with it.
   *Prior art* (`literature.md` §10dv): the bias and its first-order form are known (35); the covariance of mean and variance as a third moment is classical; the sign at finite size, the condition and the counterexamples not found (three searches, abstracts only). *General:* yes for (a) to (e).
   **Open:** `τ̂²` from the same claims; how uneven the volumes may be; strictness in Lean.
   <!-- novelty: N70 2026-12-26 -->
   **Lean:** (a) `WeightSign.total_sub_own`; (b) `WeightSign.integral_rate_le`, `WeightSign.integral_rate_own_le`, `WeightSign.integral_avg_rate_shrunk_le`; (c) `FreqSev.noisyRunsHigh`, `FreqSev.integral_rate_own_le`, `FreqSev.integral_avg_rate_shrunk_le`, `WeightSign.noisyRunsHigh_of_indep_split`; (d) `WeightSign.RightSkewed.overprices`; (e) `WeightSign.UnevenYears.exists_quiet_runs_high`.
   *Credit:* not found (register N70); closest work logged: Houdré, Pérez-Abreu & Surgailis (1998), Zhang (2007), Sen (2012), Kulinskaya & Dollinger (2018), Cochran (1954).
199. **With four moments only, the price of a score-chosen `k` cannot fall to a constant with the best rule's own error: a term of order `log J` must stay** (2026-12-26; owner's question after reading Kneip, `literature.md` §10dx; `Selection/ScoreLog.lean`; → 167).
   Question: 167 caps the price by a constant times `√J` cohorts' noise. Can it be `C₁√(J·R) + C₂`, `R` the best `k`'s mean loss per cohort in units of `σ²`, with constants set by the kurtosis? For light tails Kneip (1994) has this. **Answer: no.** Setting, *score* and *price* as in 167 with a given tariff.
   **Claim** (Lean). For every `K` there are `J = (4^K − 1)/3` independent cohorts, volumes and claims laws with mean zero, `Var εⱼ = 1/wⱼ` (known) and `Var(wⱼεⱼ²) ≤ 2`, normal noise's value, with every level at the tariff, so that relying on the tariff alone loses 0, while **every** `k̂` with the smallest score has mean total loss at least `K/32` cohorts' noise. `K = log₄(3J + 1)`; here `R = 0`, so no `C₁`, `C₂` can work.
   *The example.* `K` blocks of 1, 4, 16, … cohorts, each block's volumes far below the one before (a factor `16^(K+2)`). In block `b` a cohort has `wε² = 8·4^b` with probability `2/(8·4^b)²`, otherwise `wε² ≤ 1`.
   *Why.* One rare claim in block `b` is as large as the noise of that block and all heavier ones together, so the score prefers to believe them all, and the loss is about the size of the claim. That has probability of order `1/4^b` and costs of order `4^b`: each block adds the same amount. Data set by data set the loss is at least an eighth of the rare claims' sum; no independence is used in the lower bound. With light tails the probabilities fall exponentially and the sum stays bounded.
   *Computed* (exploration, one Python script not kept, one seed, 20,000 draws, `K` = 2, 4, 6, 8, 10, up to 349,525 cohorts). The inequality with the eighth held in every draw. Mean loss with 8: 0.4, 0.9, 0.9, 1.6, 1.3 (standard errors to 0.4); with 2.5 in place of 8: 0.8, 2.2, 3.0, 4.4, 4.1 (to 0.7). These means rest on rare draws and do not show the growth by themselves; the proof does. Normal noise, same volumes: 0.9, 1.4, 1.5, 1.4, 1.4, level, as Kneip's theorem says.
   *How much it matters.* Little: a few cohorts' noise at hundreds of thousands of cohorts, in a portfolio built for it. 167 is untouched. What it settles is the form of the bound.
   *What the example needs.* Volumes that differ enormously and a different claims law per block. Not settled: one common law of `√wε` for all cohorts (a heuristic by hand suggests a constant is then enough), moderate spreads of volume, and an average fitted from the same data.
   *By hand, sketches, not reviewed:* (i) with four moments `C₁√(J·R) + C₂(1 + log J)` holds, given tariff: split the `k` by the size of their mean loss, doubling each time; at each size the largest noise has mean square of that size, so each contributes a constant, and there are about `log J` sizes. (ii) With slightly more than four moments (`E|wε² − σ²|^(2+δ)` bounded) the contributions fall geometrically and Kneip's form returns.
   *Prior art:* two web searches, nothing read (`literature.md` §10di, addition of 2026-12-26); nothing is claimed as new. *General:* no, an existence result.
   **Lean:** `KPrice.exists_log_price`; `KPrice.big_le_loss` (data set by data set).
   *Credit:* not assessed. Closest work logged: Kneip (1994).
200. **Projecting an invalid table of the levels: nearer to the truth does not mean better rates; what counts is which table is projected and in which metric** (2026-12-26; from `notes/bridges.md`; `Price/ProjectedTable.lean`; → 30, 36, 149, 152).
   *What is compared.* Levels with true table `Σ ⪰ 0`, uncorrelated noise with variances `rⱼ`, a fitted symmetric table `Σ̂`. *Raw* rates are the BLUPs computed on `Σ̂ + diag(r)`, *projected* ones on the projected table plus `diag(r)`. The raw rates count only if `Σ̂ + diag(r) ≻ 0`; otherwise they are not the BLUP of any model and nothing is claimed against them. Loss: `Σⱼ MSEⱼ/rⱼ`, weighted by volume if `rⱼ = σ²/wⱼ`.
   **Claim** (Lean). (a) The rates see `Σ̂` only through the contrast table `Â = NᵀΣ̂N` (`XᵀN = 0`, `Nᵀdiag(r)N = I`; `X` the design, of full column rank). Setting the negative eigenvalues of `Â` to zero never raises the loss, for any `Σ`, design and volumes. The gain is exactly `2tr(DA) + tr(D(A + I)D)`, `A = NᵀΣN`, `D ⪰ 0` the change in the inverse. (b) If `Â ⪰ 0`, however wrong, the loss is at most `J + tr A`, where `J` is own experience's loss.
   (c) The app's projection (negative eigenvalues of the *whole* table, Frobenius norm) is covered for a known tariff and the same noise variance everywhere: then the table is nearer to the truth *and* the rates are no worse. With a fitted tariff it is covered if the removed part respects the contrasts.
   (d) *Counterexamples*, all with `Σ̂ + diag(r) ≻ 0`. Fitted mean, equal noise `1/2`, `Σ = I/8`, `Σ̂ = diag(1/2, −1/4)`: the raw rates are the best ones, loss 6/5, projected 11/9. Known tariff, noise 1 and 9, `Σ = I/40`, `Σ̂` with 1/8 on and 3/8 off the diagonal: 0.0579 raw, 0.0662 projected. Even under (c) one cohort can lose (9/25 to 23/50) while the sum gains.
   (e) A table fitted from the *same* data, balanced, `S = M/c − I ≻ −I` with `M` the data's square in units of the noise: in every data set the projected rates are nearer, summed, to the best rule's. That is a smaller mean squared error if the best linear rule is the conditional mean.
   (f) A table of the *noise* (levels `τ²I`): the same as (a), any volumes, but only **with the average held fixed**.
   *Corrected before logging.* (f) was first written for the BLUP and (c) for "equal volumes"; the sceptic broke both. The BLUP's average has weights that change with the table: `τ² = τ̂² = 0.227`, `V = uuᵀ`, `u = (4.55, −3.03, −0.8)`, `V̂ = (0.16387, 0.10577, −0.0045; ·, 0.69344, 0.35049; ·, ·, −0.0142)`, contrasts projected: 14.84 to 15.69 (numerical); with the plain average 5.93 to 5.55. And coverages with different noise are "unequal" in (d) also when all cohorts have the same volume.
   *By hand:* the loss of raw rates has no bound as `Σ̂ + diag(r)` approaches singularity (one cohort: excess `d²(a + 1) + 2da`, `d = q/(1 − q)`, `q → 1`). Without `Σ̂ + diag(r) ≻ 0` raw can beat projected: one cohort, `r = 1`, `Σ = 100`, `Σ̂ = −101`: `z = 1.01`, loss 1.03, against 100.
   *Computed* (*exploration*, Python scripts not kept, random tables, one seed each, not a model of real portfolios). First search: 18 settings (`J` = 2, 3, 6; equal or unequal noise; known or fitted mean; whole table in Frobenius or noise metric), 2,400 to 3,100 usable tables each. Known tariff, volume-weighted: equal noise 0 of about 8,100 worse; noise metric 0 of about 8,100; Frobenius with unequal noise 103 of about 8,100, at worst 39 %. Fitted mean, whole table: worse in 43 to 46 % of the tables for two cohorts, 24 to 26 % for three, 4 to 7 % for six, at worst 17 % volume-weighted.
   Tables of 2 to 4 coverages with correlated noise `S/w`, known means, five volumes, 6,701 tables: projected in the metric of `S`, no cohort was worse than raw; in the Frobenius norm the sum was worse in 199, at worst 17 %. The numbers in (d) were picked from a small grid of rational tables for being clear. Between the two projections there is no ranking: Frobenius was the worse one in 2,607 of 6,701.
   *For practice.* Keep projecting: it removes the unbounded case. For coverage tables project in units of the noise (`S^(1/2)·(S^(−1/2)Λ̂S^(−1/2))₊·S^(1/2)`): by hand (a) then holds for every cohort with noise `S/w` at once, known means; the app uses the Frobenius norm there. Harm from the plain projection looks small, but no fitted portfolio was tried. *Corrected 2026-12-27 (S250, simulation, protocol first):* the advice does not hold for every coverage table. In the app's slices fit the noise metric was slightly better on independent increments (joint blend better in 25 and worse in 1 of 36 worlds, mean −1.2 % of the error), but on noise persisting across development months, not among the protocol's worlds, it was much worse with a fitted noise shape (cover blend 0.40 against 0.14, 200 draws of one world, looked at afterwards), so no default changed. In the layers fit, scored on the total premium, it was worse (in 20 of 48 worlds, better in none, up to +13 %), so both fits keep the Frobenius projection. The guarantee is about the sum in noise units with known means; neither that score nor known means is what the layers fit has. Not covered: damping after the projection (`fitCorr`), unbalanced tables fitted from the same data.
   *Prior art:* the projection in the noise metric is Amemiya's (1985) estimate; that cutting negative eigenvalues helps selection on estimated tables is Hayes and Hill (1981, "bending"); the positive part of James–Stein is the one-dimensional case. The exact gain, the role of the contrasts and the counterexamples were not found in a search of abstracts, nor in these two papers, read in full 2026-12-29 (`literature.md` §10dy). *General:* (a), (b) any second moments; (c), (e), (f) as stated; (d) existence.
   <!-- novelty: N73 2026-12-26 -->
   **Lean:** (a) `Core.volLoss_eq`, `Core.volLoss_le_of_isPosPart`, `Core.volLoss_sub_of_isPosPart`; (b) `Core.volLoss_le_card_add_trace`; (c) `Core.isPosPart_iff_proj`, `Core.volLoss_le_of_equal`, `Core.volLoss_le_of_proj`, `Core.volLoss_le_of_commute`; (d) `Core.lt_volLoss_fitted_mean`, `Core.lt_volLoss_unequal`, `Core.lt_predMse_one_cohort`; (e) `Core.trace_sq_sub_le_of_isPosPart`; (f) `Core.sumMse_contrastFit_le_of_isPosPart`.
   *Credit:* not found (register N73); closest work logged: Amemiya (1985), Hayes & Hill (1981), Efron & Morris (1976), Srivastava & Kubokawa (1999), Koyano (2006).
201. **Young accident years: weight by premium `w` or by `w·p`? An exact border for the mean, none for the whole rate, and a safe middle way** (2026-12-26; owner's question, `notes/roadmap.md` 2r; `Reserving/VolumeRule.lean`; → 123, 89).
   *Setting.* One company, chain-ladder ultimates of years `t` with premium `wₜ` and known developed share `pₜ`, noise variance `A + φ/(wₜpₜ)`, uncorrelated between years: `A` the year's own part, the rest cell noise. Target: the company's level. Second moments only.
   **Proved:** (a) *The mean, any premiums.* With `H(v) = Σv²/(Σv)²` (one over the "effective number of years") and `J(v) = Σv²/(wp)/(Σv)²`: `w` beats `w·p` iff `φ(J(w) − J(wp)) < A(H(wp) − H(w))`. Equal premiums: `A/(φ/w) > (mean(1/p) − 1/m₁)/(m₂/m₁² − 1)`, `m₁`, `m₂` the means of `p`, `p²`; the hand result of 2r is right.
   (b) *No border.* If `H(wp) ≤ H(w)`, `w·p` is never worse, however large `A`. This is what growth does: the young years have the large premiums, so `w·p` evens them out. Example: premiums 1, 2, shares 1, ½. When larger premiums go with more developed years (equal premiums included), `H(w) ≤ H(wp)`.
   If the year part is `a/w` instead of a constant, `w` is the best rule on it, for any premiums.
   (c) *The credibility factor.* Premiums equal over the years, one pattern, the same years for every company, companies of any size, one noise level from the usual within-company sum of squares (its mean), `τ²` and the portfolio mean known. Then `w·p` gives **every** company at least as much credibility as `w`.
   So for a company at least as large as the average and at or above its own border, `w` has the smaller or equal error of the whole rate: a better mean, and less of a credibility that is too high under both rules.
   The reason: equal weights state their own error right, on average, for **any** yearly variances, if the level is fitted on that company; the `w·p` level never overstates it, for any premiums.
   (d) *No border for the whole rate* in `A·w/φ` and the pattern alone. Shares 1, ¼ (the mean's border is 2.5): one company size, ratio 2, `τ² = 1`: the rate is better with `w` though the mean is better with `w·p` (0.692 against 0.711). Sizes 1 and 10, small company at ratio 3, `τ² = 4`: better with `w·p` though its mean is better with `w` (1.90 against 2.22): the large company sets the noise level.
   (e) *`A/φ` not known.* A rule's largest error of the mean relative to the best weights is at one of the ends `A = 0`, `φ = 0`. Equal premiums: `mean(p)·mean(1/p)` for `w`, `m₂/m₁²` for `w·p`; the difference is `mean(d⁴/(1 + d)) − mean(d³)`, `d = p/m₁ − 1`. So `w·p` has the smaller worst case when `p` is not positively skewed (many developed years, few young ones), but not for shares 1, ⅕, ⅕, ⅕.
   (f) *The middle way.* Weights `1/(q + 1/(wp))` with any `0 ≤ q ≤ A/φ` are never worse than `w·p` for the mean, for any premiums; in general a guess nearer the truth from the same side is never worse. The form of the year part must be right: for `a/w` the weights are `w/(q + 1/p)`.
   **Is one rule safer?** Not in every sense. `w·p` has the smaller worst case of the mean, for patterns as in (e). `w` always gives less credibility: right on average for companies of one size, too little for smaller ones, still too much for larger ones. No worst case of the whole rate is proved.
   **Computed, not in Lean** (exact formulas, code not saved; the pattern of the CAS paid workers' compensation triangle, ten years, `p` = 0.243 to 1). Border in units of `φ` over the mean premium: 2.93 with level premiums, 5.1 at 3 % yearly growth, 9.4 at 5 %, **none from 7.6 %**. The five youngest years only: 2.95, 3.7, 4.3, none from 17.4 %. So 2.93 is not a general threshold.
   Worst case (e), level premiums: `w` 20 % over the best weights, `w·p` 8 %. In (d)'s pattern with one company size and `φ = w = 1` the whole-rate border runs from 1.18 (`τ² = 0.01`) to 2.50 (`τ² = 1000`).
   *Against S247:* the fitted models agree with (a). In M2's middle third `w·p` has the better year weights though the median ratio 3.2 is above 2.93; growth and short histories are the likely reason (review: 7 of those 28 companies have no border, 28 of all 83).
   The rules differ mostly in the year weights there; the wrong factor costs both nearly the same (0.1 to 17 points), because one noise level is asked to serve companies of very different size.
   In the smallest third `w` is slightly *worse* than `w·p` in four of five models, as (d) allows.
   **Limits.** Known shares: fitted link ratios correlate years and companies. No effect shared by companies or carried over time. Not next year's loss ratio. `τ²`, the portfolio mean known and the noise level replaced by its mean. (c) needs equal premiums over the years and the same years for all: with five developed companies and one young one (shares 0.3, 0.25, 0.2; premiums, `A`, `φ` all 1) the young one gets *less* credibility from `w·p`.
   Strict inequality in (b) and (c) is by hand.
   *Review* (AI, before logging): no formula broke in 60,000 random cases; it corrected the wording: a first version said that `w` is the safer rule for the credibility factor (wrong for small companies), and left out the same years in (c) and the form of the year part in (f).
   *Prior art* (`literature.md` §10dz): `w·p` with one noise level is "unrestricted weighted least squares" in meta-analysis, `w` with equal premiums the unweighted mean; the border of (a) is not stated in Cochran (1954), read in full (§10ef), but is one line from his variances; the worst case of `w` in (e) at `A = 0`, and that equal weights state their own error right, are his. The whole-rate comparison not found (abstracts otherwise). *Corrected 2026-12-29:* (e)'s skewness and (f), here "not found" before, are a few lines from Cochran's variances (§10fb). *General:* yes.
   <!-- novelty: N74 2026-12-29 --> <!-- novelty: N87 2026-12-29 -->
   **Lean:** (a) `VolumeRule.meanVar_volume_lt_iff`, `VolumeRule.meanVar_const_lt_iff`, `VolumeRule.variance_weightedMean`; (b) `VolumeRule.meanVar_volume_mul_le_of_le`, `VolumeRule.growing_company`, `VolumeRule.sum_sq_volume_le_of_monovary`, `VolumeRule.meanVar_volume_invVolume_le`; (c) `VolumeRule.oneLevelZ_volume_le`, `VolumeRule.rateErr_volume_le`, `VolumeRule.within_const`, `VolumeRule.within_volume_mul_le`, `VolumeRule.integral_withinSS`; (d) `VolumeRule.below_border`, `VolumeRule.small_company`; (e) `VolumeRule.worst_volume_iff`, `VolumeRule.worst_sub_worst`, `VolumeRule.worst_volume_mul_le`, `VolumeRule.worst_mostly_young`; (f) `VolumeRule.meanVar_guess_le`, `VolumeRule.meanVar_lowGuess_le`.
   *Credit:* not found ((c), (d), register N74); short step ((e), (f): Cochran (1954), register N87); known in part (Stanley, Ioannidis, Maier et al. (2026); Cochran (1954)); closest work logged: Dickens (1990), Hong & Reed (2026).

202. **Pulling noise variances in the whole fit: full pooling keeps its guarantee, a pull can win with known `τ²` and lose with a fitted one** (2026-12-27; roadmap §2q, "the whole fit"; `Price/ShrinkWholeFit.lean`, `Price/ShrinkWholeFitTails.lean`, S253; → 191, 192, 193, 111).
   *Setting.* Cohorts drawn independently from one law, uncorrelated, equal numbers of years, bounded unequal volumes `wⱼ`. Plugged in: `Wσ̂ⱼ² + (1 − W)σ̂²` with a fixed `W < 1`, `σ̂²` the plain average of the own estimates, right on average.
   `τ̂²` from eq. (39) cut at zero, or one MINQUE step from it (the package's default for `τ̂²`). The average is weighted with the fitted weights. Error: squared error of the rates, volume-weighted. `τ² > 0`.
   For (a) and (b), given the volume: level and noise uncorrelated, noise with mean zero, the level's mean and variance the same at every volume. The results are limits as cohorts become many, in almost every portfolio; no rate.
   **Claim** (Lean).
   (a) *Full pooling costs nothing in the limit, for any claims law with two moments,* if noise per unit of volume is the same on average at every volume. The error settles at that of the best linear rule on the own mean.
   Cohorts may differ in noise, and the noise may rise with the level, as with claim counts.
   (b) *If the noise differs in a way one could know* (kinds of business): with each cohort's true noise per unit of volume within a factor `H` of the average, the error settles at no more than `1 + (H − 1)²/(4H)` times the average of `wⱼτ²vⱼ/(τ² + vⱼ)`: 4 % at 1.5, 12.5 % at 2.
   That is the best linear rule's error if the level's mean and variance do not depend on `vⱼ`. If they do, a rule that knows `vⱼ` can do better (example below).
   (c) *A pull can turn round.* Equal volumes, the same noise variance `v` for all, level independent of noise. For any number of years from two on, any `τ²`, `v` and `0 < W < 1` with `(1 − W)v > τ²` there is a bounded symmetric law for a year's noise (rare large years) such that, for every law of the levels with variance `τ²`,
   the pull beats full pooling with known average and `τ²`, and in the whole fit with eq. (39); with one MINQUE step its error settles at `τ²`, that of charging everyone the average, and full pooling's at `τ²v/(τ² + v)`, which is less.
   So no condition for pulling found with `τ²` known can be carried to the whole fit without saying how `τ²` is fitted.
   *Why.* MINQUE weighs a cohort by its own fitted noise. The few with a large year get almost no weight, and their noise goes with them; the others are still charged `(1 − W)v` of noise they did not have. So `τ̂²` is too low. Eq. (39) weighs by volume alone: its limit is the same for every `W` (`Typical.tendsto_tRaw`).
   *By hand, not in Lean:* in the setting of (a), for `W` near zero, fitting the average and `τ²` changes the limit only to second order, so 192's sign holds for a small trust in the own variance there too.
   **Explored** (S253: package fits, 32 worlds, one run of fresh draws, no protocol). Error in % of plain Bühlmann–Straub's, ± 1 standard error, gamma levels with `τ²/m²` = 0.2:

   | claims (on average a year) | years | cohorts | default | default with eq. (39) |
   |---|---|---|---|---|
   | 2, one in a hundred 30 times as large | 3 | 10 | 72 ± 6 | 73 ± 4 |
   | | 3 | 100 | 141 ± 4 | 95 ± 3 |
   | | 3 | 200 | 156 ± 5 | 101 ± 5 |
   | | 8 | 10 | 103 ± 3 | 87 ± 2 |
   | | 8 | 200 | 144 ± 9 | 102 ± 2 |
   | 2, one in ten 5 times as large | 3 or 8 | 10 to 200 | 101 to 109 | 100 to 104 |
   | 20, either kind | 3 or 8 | 10 to 200 | 98 to 103 | 96 to 101 |

   *Two causes, not one* (reviewer, 100 fresh portfolios of 100 cohorts per history, script not kept): the default's low `τ̂²` alone costs about 17 to 20 %. The rest is that it puts more weight on an average that is itself 10 to 21 % too low (Findings 35, 198). With eq. (39) the average is still 7 to 17 % too low in the cells with few claims and rare large ones.
   *The gain at 10 cohorts* is noisy and comes from few portfolios: 77 ± 3 in the reviewer's 3000 fresh draws, median 100.
   *Tried:* a computed many-cohort limit in 40 worlds, 16 worlds with candidate fits, one run of the package in 48 cells, then S253; all but the last not kept. In the first, pulling without rare large claims never gained more than about 1 %, and the own variances alone cost 7 to 90 %.
   One world's limit came out as 139 % once and 108 % once: with so heavy a tail even 400 000 cohorts do not settle it. Portfolios where some fit failed are left out for all fits (under 5 % of a cell).
   *A candidate, thought of after the results:* the MINQUE step with weights from the pooled variance. In S253 as good as eq. (39) (87 to 104 % where the default was 103 to 156 %). A hypothesis only.
   *Tested* (S254, protocol first): better than the default in 143 of 144 claim-count worlds, worse in 89 of 164 worlds with noise that does not follow the level, so it does not pass and the default stays.
   **What it means for the default** (`corrBS/3`; not changed). (a) is the best argument yet for strong pooling: with many cohorts of one kind it cannot be beaten by any linear rule on volume and own mean. The default is not full pooling and has no such guarantee.
   Its weak spot is now named: few claims, some of them very large, and many cohorts; there it was clearly worse than plain Bühlmann–Straub, and the switch is its `τ̂²` step. With 20 claims a year or milder ones it stayed within 9 %. In the weak spot, limit large claims first or use plain Bühlmann–Straub.
   *Limits.* No correlation, no fitted `ρ̂`. `W` is fixed: the default's differs between cohorts and is fitted, so (c) is about its `τ̂²` step, not a theorem about the default. (c)'s law is chosen after `W`, `τ²` and `v`, and is no claims model; claim counts are simulated only. No statement for a given number of cohorts.
   *Review* (`sceptic`, before logging): (b) first said "the best linear rule that knows everything", which is wrong. Noise 0.5 with level ±√2 and noise 1.5 with level 0, half each, `τ² = 1`: knowing the noise gives 0.342 against the pooled 0.500. (a) was added in answer. The second cause was missing.
   *Prior art* (`literature.md` §10ec; abstracts only): consistent parameters give the best linear rule's error in the limit (Norberg 1980; Mashayekhi 2002). Böhning, Malzahn & Dietz (2002) have the bias of `τ̂²` from estimated variances in the weights, and the pooled weights as remedy. The reversal was not found. *General:* yes, (a) to (c).
   *Credit:* not found (register N77), for (c); (a), (b) are a short step from Norberg (1980); closest work logged: Böhning, Malzahn & Dietz (2002).
   **Lean:** (a) `WholeFit.pooled_fit_best`; (b) `WholeFit.pooled_fit_ceiling`; (c) `WholeFit.pull_reverses`; the limits `WholeFit.Typical.tendsto_sqErr`, `tendsto_lossBS`, `tendsto_lossMQ`, `tendsto_lossMQ_zero`.
   <!-- novelty: N77 2026-12-27 -->

203. **Rates: when is a correlation estimated from a few years worth modelling?** (2026-12-28; goal `notes/estimated-correlation.md` Q1; S255, S256; → 19, 20, 49, 57, 124, 131, 132, 143). **(a) in Lean (2026-12-28); (b) to (e) by hand**, derivations in `notes/estimated-correlation-proofs.md` §§1–3.
   *Setting.* `T` years, independent between years, correlated between cohorts. `zⱼ` own credibility, `K` the covariance matrix of the cohort means, `Eⱼ` its noise covariances of cohort `j` with the others, `rᵢⱼ` the noise correlations. Error: mean squared error of the *level*, not of next year's outcome.
   **Claim.**
   (a) *Ignoring* (mean, `τ²` and noise variances known; second moments; true levels against the best linear rule that knows the correlation). The rate without correlation has error `zⱼvⱼ`; the best is better by exactly `zⱼ²·EⱼᵀK⁻¹Eⱼ`.
   If the noise correlation matrix has eigenvalues in `[1 − d, 1 + D]`, that is a share between `zⱼSⱼ/(1 + D)` and `zⱼSⱼ/(1 − d)`, `Sⱼ = Σ(1 − zᵢ)rᵢⱼ²`. In words: own credibility times the squared correlations, each weighted by how little the other cohort's data are believed.
   (b) *No border in the average squared correlation and `T` alone.* For one step of the correction with a table from other normal data, the price has a term that grows like the square of the number of cohorts (up to third order). Five cohorts, all correlations 0.4, `z = ½`, ten years: the average is 1.28 times `1/(T − 2)` and the table still loses.
   For the full inverse nothing is proved.
   (c) *A shock equal for all, equal volumes.* Fitted Bühlmann–Straub takes it for own noise. Taking a year effect out first (`BSy/1`) makes the summed error of the *differences* smaller iff `(J − 1)(T + 1)ρ² + 4ρ(T − 1/J) > 2/J` (normal levels, noise and shock, `J ≥ 4`, `ρ` = shock's over own yearly variance, `τ̂²` not cut); for any law of the shock `ρ ≥ 1/(2(JT − 1))` is enough.
   **With `τ̂²` cut at zero, as in use, it turns round when levels are close:** at 8 cohorts, 3 years and `τ²` = 0.02 or 0.1 of own yearly noise plain Bühlmann–Straub was better at every shock tried; at 0.3 the year effect wins from about `ρ` = 0.1.
   (d) *A shock that hits cohorts differently, equal volumes, many cohorts, fixed `T ≥ 3`.* If loadings do not follow the levels, there is one shock and own noise has one variance, some rule's error tends to that of a shock-free world with own noise raised by at most the factor `1 + 1/(T − 3)` on average (normal shock, `T ≥ 4`), however strong the shock. Bühlmann–Straub keeps the shock. A limit only: with a small spread of loadings it takes about a million cohorts.
   (e) *Hidden and cheap.* Normal data, many years with many cohorts: some correlations no test can find (Cai & Ma 2013); those cost the average cohort at most about `1/(4T)` of its error.
   **Simulated, everything fitted** (S255, 360 worlds, protocol first): a year effect beat plain Bühlmann–Straub in 66 of 72 equal-shock worlds with `ρ ≥ 0.5` (mean −25 %), never worse, and cost 0.2 % without a shock.
   **Always fitting a shock with a loading per cohort fails the bar set beforehand**: at 30 cohorts or more and 5 years or more with `ρ ≥ 0.5` better than the year effect in 41 of 64 worlds and worse in 9 (allowed: 6); without a shock worse in 33 of 36; over all 360 worlds better in 61, worse in 219.
   Fitting it only when the residual correlations stand out: 49 better, 2 worse of the same 64; over all 360, 85 better and 23 worse, 17 of the losses with skewed claims, one of 40 % (± 25).
   *Post hoc:* the package's one-correlation fit (`BLUP/3`) is about as good over all worlds (that rule better in 113, worse in 103). Both package fits beat plain Bühlmann–Straub in most worlds (`corrBS/3` 310 better, 2 worse; `BLUP/3` 306 and 2, of 360).
   **What it means.** The size of the correlations and the number of years do not tell an actuary whether a whole estimated table pays; no other usable border was found. In these worlds the package's fits with one correlation already beat plain Bühlmann–Straub. A fitted shock is worth it only with tens of cohorts and when it shows.
   *Against:* on the one real data set where a year effect was tried it gained nothing (S245).
   *Corrected on the way.* Two of our own claims were false: "it pays iff the average squared correlation is above `1/(T − 2)`" (the table lost in 4,266 of 8,685 random worlds where it said "pays"), and "a correlation strong enough to hurt shows itself" (a misreading of Cai & Ma).
   *Limits.* (a) knows the parameters. The simulated worlds have one shock and volumes constant over the years. Relativities are scored, not rates.
   *Review* (`sceptic`): stands if reworded; the wording above is after it. *Prior art:* `literature.md` §10ed. *General:* yes, (a) to (d), under their assumptions.
   <!-- novelty: N78 2026-12-28 -->
   *Credit:* short step ((a): the excess-error form of Goldberger (1962) and Harville (1976); `studies/literature.md` §10et); not found (register N78, (c)); closest work logged: Schäfer & Strimmer (2005), Pesaran & Smith (2024).
   **Lean** (`Price/IgnoredCorr.lean`), (a) only: the rate that ignores the correlation `Core.Estimates.mse_ownRate`; the best rule's error `mse_knownRate`, and no rule `c + Σ dᵢYᵢ` below it `mse_knownRate_le`; the cost `Core.predMse_ignoring_sub_best`;
   the two bounds `Core.ignoredShare_bounds_of_eigenvalues`, from the quadratic form `Core.ignoredShare_bounds`. The exact cost holds for every `τ²` with `K ≻ 0`; the bounds use `τ² > 0` and `vᵢ > 0`. *Not in Lean:* (b) to (e) and everything simulated.

204. **Total: the spread of the yearly totals is an honest error, on average** (2026-12-28; goal `notes/estimated-correlation.md` Q2; S255, S256; → 67, 102, 131). **(a) in Lean (2026-12-28); (b) to (e) by hand**, `notes/estimated-correlation-proofs.md` §4.
   **Claim.** Levels constant, years independent with any variances, any correlation between cohorts, any number of cohorts, any claims law with a variance, each cohort's share of the volume constant.
   (a) With `aₜ` year `t`'s share of the volume (all under ½) and `Qₜ` the squared distance of year `t`'s total rate from the average, `Ŝ = [Σ aₜ²Qₜ/(1 − 2aₜ)]/[1 + Σ aₜ²/(1 − 2aₜ)]` is on average exactly the squared error of own experience's total. Equal years: `s²/T`. It holds for *any* fit whose rates are shifted to that total. No correlation is estimated.
   (b) *The cost of that total.* Uncorrelated cohorts with noise `σ²/wⱼ`: at most `1/z̄` times the best linear total's error, `z̄` the volume-weighted credibility. With own noise levels the weights must be `sⱼ²vⱼ`, and it can cost more (5.9 times in an example with `1/z̄` = 1.85).
   (c) *Normal data, equal volumes, a shock equal for all:* no unbiased estimate is better, so its relative standard deviation, `√(2/(T − 1))`, 71 % at 5 years, cannot be lowered without bias. Biased estimates can do a little better when the shock is small.
   (d) *Not a kept probability.* The `t` limit is exact for normal data. With one bad year in ten and a shock of one sign the true total lay above the 95 % limit in 30 to 58 % of histories (S255, `ρ ≥ 0.5`): often no bad year was seen.
   (e) *Next year:* the chance that next year's total exceeds the largest of `T` equal, exchangeable years is at most `1/(T + 1)`, for any law. 95 % needs 19 years.
   **Simulated** (S255): the ratio of stated to true error was off by more than 3 standard errors in 2 of 360 worlds. Bühlmann–Straub's own stated error of the total was 1 to 30 % of the true one with a shock of one sign and `ρ ≥ 0.5`.
   **Fails on the dangerous side** when years depend on each other: AR(1) noise of 0.2, 0.5, 0.8 over 5 years gives a stated error of 66, 31, 10 % of the true one. A trend makes it too large.
   **Real data** (S257, US county murders, not insurance; protocol first): for next year's miss, the spread gave a less wrong error than Bühlmann–Straub's own (90 % interval held 86.5 % against 60.5 %; 70.6 % with the same quantile), still too small (mean `miss²/v` 2.7). Against the correlated fit: no difference in score at 5 years, better at 10. Most of the gain over Bühlmann–Straub is had from county-specific noise variances without correlation (post hoc). It tests (a) only weakly: most of the stated variance there is next year's own spread.
   *Review* (`sceptic`): stands if reworded (own noise levels in (b), biased estimates in (c), dependence between years added). *General:* yes, (a) to (c), (e).
   <!-- novelty: N79 2026-12-28 -->
   *Credit:* short step (Ibragimov & Müller 2010); closest work logged: Fan, Fan & Lv (2008).
   **Lean** (`Price/TotalSpread.lean`), (a) only: yearly rates `TotalSpread.integral_spreadError`, never negative `spreadError_nonneg`; equal years `spreadError_equal` (`T ≥ 3`), `integral_sampleVar_div` (`T ≥ 2`); a portfolio `integral_spreadError_portfolio`, any rates shifted to own experience's total `integral_spreadError_shifted`.
   A little more than claimed: uncorrelated years are enough, and the levels may be random, as long as they do not change over the years. *Not in Lean:* (b) to (e), the bias under dependence or trend, and everything simulated.

205. **The limit: what no method can know from `T` years** (2026-12-28; goal `notes/estimated-correlation.md` Q3; S256; → 204, 203, 173, 180). **By hand, not in Lean**; `notes/estimated-correlation-proofs.md` §5.
   **Claim.** Years independent with one law for the whole vector of cohorts.
   (a) *No limit without an assumption.* An upper limit for the mean or the variance of a year's total that is right with probability `1 − α` under every law with a finite variance is infinite with probability at least `1 − α` under *every* law, for every `T` and any number of cohorts.
   (b) *With kurtosis at most `κ`* (normal: 3) an always finite limit needs `(1 − p)ᵀ ≤ α`, `p(1 − p) = 1/(κ + 3)`: at 95 % 13 years at `κ = 3`, 32 at 9, about `3(κ + 1.5)`. Necessary; not shown to be enough for the variance. A known largest total changes the picture: then finite limits exist.
   (c) *The floor.* Equal loadings `λ`, a *normal* shock with yearly variance `φ`, mean unknown: no estimate of the total's level has worst-case error under `λ²φ/T`, however many cohorts. For another known law less is possible.
   (d) *When more cohorts help.* If loadings differ and levels do not follow them, the error of the average level tends to zero with cohorts at fixed `T ≥ 3` (if the shock moved in the window), slowly. If levels may follow loadings, the floor is back, `λ̄²φ/T` (normal shock), unless loadings average zero.
   *Why.* A bad year so rare that it has probably not come yet looks, in the data, like a world without it, and all cohorts have it in the same year.
   **What it means.** Two things to say with a stated error of a total: how many years it rests on, and which largest year is assumed possible. More cohorts replace neither.
   *Corrected in the review:* a first version said that data cannot show whether levels follow loadings. A strong link shows; one of the order of the shock's size over `√T` does not, and that is the size that matters.
   *Review* (`sceptic`): stands if reworded. *General:* yes.
   <!-- novelty: N80 2026-12-28 -->
   *Credit:* short step (He 2026); closest work logged: Bahadur & Savage (1956).

206. **The loop's tariff is too low by about `(p − 1)τ²`; the factor is common only when `τ²` is, and refitting repairs it for any tariff** (2026-12-28; S258, S259, S260; `notes/tariff-factor-proofs.md`; → 139, 151, 160). **By hand, not in Lean.**
   *Setting:* 151's loop, `1 < p ≤ 2`, one row per entity, many entities; `c` the loop's tariff over the true one at its limit; `R` claims over true tariff premium, mean 1, variance `v`; `z` the factor at the true tariff, `κ` fixed.
   **Claim.** (a) *The refit in the weights `w(1 − z)` has the true tariff as the only root of its mean equation*: any tariff of full rank, any claims law with that mean, any `κ` and `p`, right or wrong, any `τ²` by class, entities in several classes. Known in substance (Ma & Jørgensen 2007). For such entities their form is the loop with the GLM weights multiplied by `Û^(p−1)`.
   (b) *The loop's mean equation does not hold at the true tariff*, for any tariff with a constant (`0 < z < 1`, `R` not constant). At its limit, if there is one, some cell is too low; with one parameter per class, every class. For `p = 2` there may be none: `z = 0.5` and 60 % of the entities without claims send the tariff to 0.
   (c) *One class, entities of one size, any law of `R ≥ 0` with `v > 0`* (several sizes: the worst bound among them)*:* `1 − v((1 − z)^(1−p) − 1) ≤ c < 1` when the left side is positive. With the right `κ` the loss `1 − c` is at most `τ²((1 − z)^(1−p) − 1)/z`, for `p = 2` at most `τ²/(1 − z)`, attained there by a two-point law. Nothing better than `c < 1` holds from above: the size is not a second-moment fact.
   (d) *To first order in `τ²`*, if few entities are without claims and very large claims are not rare exceptions that carry the variance (the third moment of `zR` small against `τ²`), `log c` is `−(p − 1)` times the tariff's own fit to `zᵢvᵢ`. With the right `κ` and one `τ²` that is one factor, `1 − (p − 1)τ²`, for every cell of any tariff. Exact for gamma levels as `z → 1`.
   (e) *Cost*, one class, `κ` right: the extra squared error over the best linear rule is `m²[(z − z')²v + (1 − z')²(1 − c)²]`, `z'` the factor at the loop's tariff; for `p = 2` at most `τ²/(1 − z)` of the best rule's (many entities, at the limit).
   (f) `κ` re-estimated in each round around the ratios' own mean, one common factor: `z` is right at the limit, the level stays wrong.
   **Where "one factor" fails.** `τ²` 0.4 in one cell of a 2 × 2 tariff and 0.02 in the others (`p = 2`, `z = 0.5`): 0.778, 0.908, 0.908 and **1.059**. Scaling the tariff before the credibility step then leaves 0.862 to 1.174; the refit gives 1. The same with a wrong `p`, or one `κ` for unequal `τ²`. By size of entity (gamma laws) the factor is nearly flat at `τ² ≤ 0.1` and runs from 0.677 to 0.500 at `τ² = 0.5`, `p = 2`: past the bar the protocol had set against "about one factor". With many entities without claims the loss can be several times `(p − 1)τ²` however small `τ²` is.
   **Finite samples** (S260, simulation, 3 × 4 tariff, everything estimated in every round, extra error in % of the best rule's): at 50 entities per cell the refit beat the loop in all four worlds, by 1.2 (0.2) to 11.1 (0.4), and the loop with prices scaled to the total by 0.6 (0.1) to 5.9 (0.3). At 10 per cell it beat the loop in three worlds, one barely. **At 3 per cell** no difference was seen in three worlds, and in one (`p = 1.5`, `τ² = 0.25`) the refit was worse, by 3.9 (1.2). **Against scaling the *tariff* before the credibility step: no difference in any world at 50 per cell**, which the protocol counts against the refit; `τ²` is equal and `p` right in all of them, the case where scaling suffices.
   *For practice:* with `p > 1` do not iterate the published loop; refit in the weights `w(1 − z)`. Scaling the prices to the total repairs part. Not shown on real data (S258).
   *Review* (`sceptic`): (a) stands; the rest stands as reworded here (limits that do not exist, entities without claims, one size, the comparison with the scaled tariff). *General:* yes, (a) to (c), (e).
   <!-- novelty: N82 2026-12-29; novelty: N88 2026-12-29 -->
   *Credit:* known ((a): Ma & Jørgensen 2007); short step ((b), (d) to (f): one expansion from Ma & Jørgensen 2007, `literature.md` §10fc; until 2026-12-29 "not found"); not found ((c), register N82); closest work logged: Holst & Jørgensen (2010), Lee & Ha (2010), Breslow & Lin (1995), Lee & Lee (2023).

207. **Skewed claims do not change the case against testing first, for the portfolio's total in the limit** (2026-12-28; S262; `notes/switch-skewed.md`; → 129). **By hand, not in Lean.**
   *Setting:* independent cohorts, known noise variances `1/wⱼ`, bounded standardized eighth moments, `Var(wⱼεⱼ²) ≥ c₀`, no dominant cohort (`κ → 0`), `h = τ²/s ≤ H`, `s` the actual sd of `τ̂²`.
   **Claim.** For any `A` with `0 ≤ A ≤ τ̂²₊`, however chosen from the data: `Σwⱼ(mse fⱼ(A) − mse fⱼ(τ²)) = Σwⱼ²·(E(A − τ²)² + o(s²))`. So always fitting, the average and a test at `c` have the prices `ρ(h)`, `h²`, `ρ_c(h)` of Finding 129, cross term included.
   A test needs a standard error that does not assume normal data; one with `ŝ/s → r` acts as a test at `rc`.
   *Limits:* the sum weighted by volume, not each cohort; not for other correlation than one shock alike for all; not for estimated noise variances, nor rare huge claims in small cohorts. Slow: with skewness 2.8 and `h = 1` always fitting has 0.23, 0.56, 0.72 at 100, 1000, 10,000 equal cohorts, limit 0.76.
   Replaces the sketch behind 129 (b) for independent cohorts, and answers article 2's old open question 1 for them.
   *Review* (`sceptic`): no counterexample; one wrong rate and three gaps, repaired. *General:* yes, within the setting.
   *Added 2026-12-28 (S263):* the restriction to the sum is needed. One cohort with volume tending to zero, among independent cohorts that meet every condition here, can have price over gain 1.61, 2.07, 2.38 at `h` = 1 and 100, 1000, 3000 cohorts (simulated; normal data 0.69, 0.66): skewed noise links its step and the best rule's error to `τ̂²`. The sign can also be the other. This also sharpens 129 (c), whose example had correlated cohorts.
   <!-- novelty: N84 2026-12-29b; novelty: N90 2026-12-29 -->
   *Second review 2026-12-29 (§10fb):* one reviewer calls the limit a short step (six lines, least squares and Cauchy–Schwarz); no named source starts it, so "not found" stays, weakly. What is ours is the uniform statement. *Later the same day (§10fc):* Stigler (1990) starts it, so the limit is a short step; the uniform statement with its error terms stays "not found".
   *Credit:* short step (Stigler 1990) for the limit; not found (register N84) for the uniform statement; closest work logged: Withers & Nadarajah (2011), Saleh & Sen (1987), Chen, Lahiri & Rao (2025), Xie, Kou & Brown (2012), Ali Shah, Lisawadi & Ahmed (2017).

208. **Always fit or test first, when the noise variances come from the same skewed claims: the answer hangs on which estimate is used** (2026-12-29; S266, S267; `notes/switch-estimated-noise.md`; → 207, 202, 191, 35). **By hand and simulated, not in Lean.**
   *Setting:* independent cohorts, `T` years fixed, number of cohorts `J → ∞`, bounded standardized eighth moments, no dominant cohort, `h = τ²/s ≤ H`, `s` the actual sd of `τ̂²`; errors weighted by volume and summed.
   **(a) One common scale `σ²` per unit of volume, pooled `σ̂²` (Bühlmann–Straub): 207 holds.** Same limits `ρ(h)`, `h²`, `ρ_c(h)`, border 0.84; 207's condition `Var(wⱼεⱼ²) ≥ c₀` is replaced by "no cohort has nearly all its volume in one year". The test needs an `ŝ` with the residuals in it; the one of article 2 does not carry over. With equal volumes, even years and equal `T` skewness and kurtosis drop out of `s` at small `τ²`.
   *Limit of (a):* it needs one true scale. If large cohorts are noisier per unit of volume, `τ̂²` has a fixed error and the fit loses at every fixed `h` (S266: 0.50, 10, 111 at 100, 1,000, 10,000 cohorts); taking off each cohort's own noise in `τ̂²` only repairs that, with a border that depends on the spread.
   **(b) Each cohort's own variance: fails.** Equal volumes. Normal data, average weighted by volume: worse than the average at every fixed `h` when `T ≤ 9`; a finite border above 0.84 for longer. Skewed claims, the fit's own average: a fixed error, so price over gain grows like `J` for any `T`. There testing first beats always fitting once cohorts are many, and the average beats both.
   **(c) Own variances pulled to the pool (`corrBS/3`): no in general.** The default form fails with skewed claims as (b) does, more slowly: in the package, `h` = 1, 5 years, volumes 1:10, equal true scales, price over gain 0.14, 1.43 (0.08), 2.42 (0.21) at 30, 100, 200 cohorts, against 0.09, 0.45, 0.51 for `BS/1`. The one-step MINQUE `τ̂²` adds a fixed error of its own (the cause behind 202's). With the total kept and `τ̂²` by eq. (39) there is one border, set by a ratio `β/α` of two moments: at most 0.90 in S267's worlds, but **none** for rare losses of unequal size (ten years, chance 0.1, size 1 or 5: `β/α = 2.21`, exact).
   *For practice:* with a pooled scale, always fit. With pulled variances and skewed claims keep the total; when the factors are small (about 0.15 or less) and there are 100 cohorts or more, `BS/1` was the safer of the two here. At larger factors the pull was level or slightly better. With 30 cohorts there was no failure.
   *Limits:* limits are slow. (c) by hand only for equal volumes, no correlation. In (c) unequal volumes and the fitted correlation only simulated, in few worlds; the full repair was not run in the package. One very small cohort can still lose under (a) (3.86 (0.92) at 3,000 cohorts).
   *Review* (`sceptic`, twice): (a) had a missing step and a wrong `ŝ`, repaired; (b) lacked conditions; in (c) the hope that a border always exists was broken by the counterexample above. *General:* (a) and (b) within the setting; (c) the failure yes, the repair no.
   *Credit:* short step (Stigler 1990, through Finding 207; Wang & Fuller 2003 for the skewed part of (b)); closest for the balanced standard error: Güven (2006), abstract only.
209. **One collective figure can serve every cohort although the covariances differ, and it is then in general not the best estimate of the mean** (2026-12-29; found while the book's chapter 3 was being checked; → 18). **By hand, not in Lean.**
   **Claim.** `J ≥ 2` cohort means, uncorrelated levels with variance `τ² > 0`, errors with variances `vⱼ` and covariances `cᵢⱼ`, unknown mean. There are a weighted average `Q` and factors `zⱼ ≠ 0` such that `zⱼȲⱼ + (1 − zⱼ)Q` is the best linear unbiased rule for every `j`
   **iff** there are `uⱼ ≠ −τ²`, `Aⱼ`, `fⱼ` with `cᵢⱼ = Aⱼ − uⱼfᵢ` for `i ≠ j` and `vⱼ = uⱼ + Aⱼ − uⱼfⱼ`. Then `zⱼ = τ²/(τ² + uⱼ)`. Equal covariances are the case `f = 0`.
   **Example.** `τ² = 900`, `v = (1300, 1100, 900)`, `c₁₂ = 300`, `c₁₃ = 200`, `c₂₃ = 100`: all factors 1/2, `Q = (2, 3, 4)/9`, while the best estimate of the mean has weights `(5, 6, 7)/18`.
   *What it corrects:* the sentence "with unequal covariances no single collective estimate serves everybody", in the first draft of the book's chapter 3, is false. Finding 18's theorem stands: its blend uses the best estimate of the mean.
   *For practice:* little. The condition is special, and there is no reason why real covariances should meet it.
   *Evidence:* proof of six lines in `book/chapters/ch03.tex` (`prop:onecollective`), checked by two `sceptic`s; the example also by solving the system.
   *Credit:* not assessed.
210. **Covariances that do not fit together: with a singular `K` there may be no best rule** (2026-12-29; found while writing the book's chapter 2; → 1, 18). By hand first; in Lean since 2026-12-30.
   **Claim.** If `K = Cov y`, `ℓ = Cov(y, m)` and `Var m` are moments of actual random variables, a best linear unbiased rule exists also when `K` is singular, as soon as there is an unbiased one; the premium is unique, its weights need not be. If they are numbers put together separately the conclusion can fail.
   **Counterexample.** `K = 0`, `ℓ = (1, 0)`, one unknown mean: the "mean squared error" `Var m − 2d₁` has no minimum over `d₁ + d₂ = 1`.
   *For practice:* with an invertible `K` the mistake does not show: a rule comes out, but its stated error may be negative. So check that the whole table, target included, is a covariance matrix.
   *Evidence:* `book/chapters/ch02.tex`, `thm:linear` and `rem:compatible`.
   *Credit:* not assessed.
   Lean: `Core.exists_normal_iff` (exact condition for `K ⪰ 0`: some rule is unbiased, and `hᵀℓ = 0` whenever `Xᵀh = 0` and `Kh = 0`), `Core.Target.exists_isBest`, `Core.Target.weights_unique_iff`, `Core.no_minimum_example`, `Core.isEmpty_target_example` (no random variables have these moments), `Core.normal_not_minimum_example` (`K` not positive semidefinite: a solution that is not a minimum).
211. **Variances wrong by 20 % can cost far more than 4 % when the errors are correlated** (2026-12-30; found by a `sceptic` reading the book's Part I; → 133, 210). **Computed exactly, not in Lean.**
   **What was wrong.** The book's chapter 4 said that a table "off by up to 20 %" costs at most about 4 % in mean squared error and 20 % in the quoted precision, without a condition. The bound `(θ₋ + θ₊)²/(4θ₋θ₊)` is for bounds on the mean squared errors of all premiums; for variances it needs uncorrelated errors, or one factor for all error variances with right correlations (`cor:wrong` (c)).
   **Counterexample.** Two cohorts, level variance 1, error correlation assumed rightly; error variances assumed `s, s`, true `0.8 s, 1.2 s`. The loss for cohort 1 is 1.14 times at `(s, ρ) = (10, 0.95)`, 1.35 at `(100, 0.95)`, 2.03 at `(100, 0.99)`.
   **Scope.** The theorem and the corollary were right and are unchanged; the sentence after the theorem now names the condition. The book's own example on the next page already contradicted the sentence.
   *Evidence:* `book/numbers/ch04.py` (`un.ratio`, `un.ratio100`, `un.ratio99`), in `make check`.
   *Credit:* not assessed.
   Lean: none for the counterexample.
212. **Leaving the groups out can never cost more than the factor `(1 + ψ)/(1 − ψ)`** (2026-12-31; found while checking the book's chapter 5, by us and by a `sceptic` with a weaker constant; → 211). **By hand, not in Lean.**
   **Claim.** Cohorts in groups, level variance `τ²` within and `γ²` between groups, `ψ = γ²/(γ² + τ²)`, errors of the means uncorrelated, all variances known. The Bühlmann–Straub rule with `τ² + γ²`, which ignores the groups, has at most `(1 + ψ)/(1 − ψ)` times the best mean squared error, for every cohort and for a new one, whatever the sizes of the groups. For a new cohort the constant is the smallest that depends on `ψ` alone (groups of `n` and `n²` cohorts, `n → ∞`).
   **What was wrong.** The first text of the chapter said "in large groups, leaving out a shared level can be expensive", because the bound `B(n)` from the wrong-table theorem grows with the largest group. The bound grows, the loss does not. Two further sentences were false: "for a given total volume, more years are better" (false for uneven years: with `w₀ = 30` two years of 13 have effective volume 18.1, six years of 25, 0.2, 0.2, 0.2, 0.2, 0.2 have 14.6), and "a region with experience better than the portfolio pays more than its cost" (true with factor-weighted means only).
   *For practice:* with a third of the level variance between groups, ignoring them at most doubles the error; in the book's portfolio it costs 0.6 to 8 % for a cohort and 12 to 14 % for a new one.
   *Evidence:* proof in `book/chapters/ch05.tex` (`prop:ignore` (c)); `book/numbers/ch05.py` tests it in 300 random cases, the limit and the counterexample for the region, in `make check`.
   *Credit:* not assessed.
   Lean: none.
