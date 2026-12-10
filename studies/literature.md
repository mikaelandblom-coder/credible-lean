# Related work for G1/G2 (common correlation, damping θ)

Collected 2026-11-14 from abstracts and summaries (full texts not read yet). Links in the chat log
of that day; search the titles.

## 1. Our `b` is the global minimum-variance portfolio (GMV)
`b = K⁻¹1 / 1ᵀK⁻¹1` is the GMV portfolio with covariance `K`. Estimating it from a sample
covariance is a large literature, and its central lesson matches study findings S11–S13: **shrink for
the loss you care about.**
- Ledoit & Wolf (2017), *Nonlinear shrinkage of the covariance matrix for portfolio selection:
  Markowitz meets Goldilocks*, RFS 30(12). Shrinkage derived for the portfolio's out-of-sample
  variance, not a generic matrix loss; formulas must be redone per loss function.
- Bodnar, Parolya & Schmid (2018), *Estimation of the global minimum variance portfolio in high
  dimensions*, EJOR 266 (arXiv 1406.0437). Shrinks the *weights* `b` (towards a target such as
  equal weights) with an intensity optimal for out-of-sample variance; **distribution-free, only
  fourth moments assumed**; asymptotic in J, T → ∞.
- Frahm & Memmel (2010), *Dominating estimators for minimum-variance portfolios*, J. Econometrics:
  finite-sample shrinkage of GMV weights that dominates the plug-in (normal returns).
- Schäfer & Strimmer (2005), *A shrinkage approach to large-scale covariance matrix estimation*,
  SAGMB 4(1): the zero-target ("target D") intensity `Σ Var(ŝᵢⱼ)/Σ ŝᵢⱼ²` form. Used 2026-11-22 for
  G2: `Damping.bestTheta = Σs²/(Σs² + ΣV)` is the exact finite-sample version with given moments.
- Ledoit & Wolf (2004), *Honey, I shrunk the sample covariance matrix*, JPM 30(4): the
  **constant-correlation target** (average sample correlation × sample variances), from Elton &
  Gruber's constant-correlation model. This is our H1 model; linear shrinkage intensity there is
  Frobenius-optimal (our stand-in loss, which finding S12 shows is the wrong one for rates).

Difference to note: their target is *out-of-sample* variance (new data); our error compares the
rates with the levels of the *same* history, so the in-sample effect of finding S13 is ours.
G6 (forecasting next year) would move us to their setting.

## 2. Plug-in parameters in BLUP (small-area estimation)
Credibility is a BLUP; with estimated variances it is an EBLUP.
- Kackar & Harville (1984): MSE of the EBLUP = MSE of the BLUP + a term from estimating the
  variance parameters. Prasad & Rao (1990): second-order approximation (the `g₃` term, from
  the covariance of the variance estimates); Das, Jiang & Rao (2004), Ann. Stat. (arXiv
  math/0406455), general version. That is "the price of estimation" (fit − floor) in formulas.
- Fay–Herriot with correlated sampling errors (Statistics Canada LFS work, Verret & Walker 2025):
  estimated covariances are smoothed / restricted to a working structure before use.
- Feasible GLS: with few observations per covariance parameter it can be worse than OLS;
  restrict Σ to few parameters (our BS-vs-full result at ρ = 0, finding S6).

## 3. Credibility with common effects (our correlation model)
- Yeo & Valdez (2006), *Claim dependence with common effects in credibility models*, IME 38(3);
  Wen, Wu & Zhou (2009), IME 44(1) (thesis ref `wen2`): a common effect across risks.
- Ebrahimzadeh, Ibrahim, Jemain & Kilicman (2012), *Unbiased estimation of structural parameters
  in credibility models with dependence induced by common effects*, Bull. Malays. Math. Sci. Soc.
  35(4): unbiased estimators incl. Bühlmann–Straub weights. Compare with item 2 of the
  CommonCorrelation plan (unbiased `ρσ²`); likely the closest prior art.
- Yang, Y. & Wang, L. (2024), *Estimation of structural parameters in balanced Bühlmann credibility
  model with correlation risk*, Comm. Stat. Theory Methods 53(8), 2945–2960, doi 10.1080/03610926.2022.2150057
  (title and authors checked by web search via EconPapers, 2026-12-01; not read). REML and linear-Bayes
  estimators of the structural parameters (as summarized earlier; the abstract confirms a longitudinal-data
  reading and a homogeneous credibility estimator).
- Factors outside `[0, 1]` (searched 2026-11-16 for Finding 17): Pinquet (2020), as cited by
  Ahn, Jeong & Lu (arXiv 2109.07956), notes that credibility coefficients of dynamic (serially
  correlated) models need not be non-negative; nothing found on reparametrizing them. Small-area
  estimation (Fay–Herriot EBLUP) reports the weight on the direct estimate, which is our own-data
  weight `cⱼ = bⱼ + zⱼ(1 − bⱼ)` when the synthetic part is the GLS mean. Used: report `cⱼ` next to `z`.

- The blend against the BLUP (searched 2026-11-16 for Finding 18): Goldberger (1962), *Best
  linear unbiased prediction in the generalized linear regression model*, JASA 57: the predictor
  `K⁻¹ℓ` plus the GLS mean of the remainder, which with an unknown common mean is the homogeneous
  credibility estimator. Wen, Wu & Zhou (2009), *The credibility premiums for models with
  dependence induced by common effects*, IME 44(1), 19–25 (title corrected 2026-11-25 from OpenAlex;
  the earlier title here was Wen & Wu 2011's), and Zhang & Chen (2018), *Credibility estimators with dependence structure over risks and time
  under balanced loss function*, Statistica Neerlandica 72(2), 157–173 (equal dependence over
  risks and time; checked 2026-11-17):
  homogeneous and inhomogeneous estimators under dependence by orthogonal projection. Used: the
  BLUP as the benchmark for the thesis's blend (`Core.blupWeight_optimal`); new here is the exact
  price of the blend and the condition for it to be zero (Finding 18).

- Hierarchical credibility (cited in paper §11, 2026-11-16; details checked by web search
  2026-11-17, contents from abstracts only): Jewell (1975), *The use of collateral data in
  credibility theory: a hierarchical model*, IIASA Research Memorandum RM-75-24 (the Giornale
  dell'Istituto Italiano degli Attuari 38 version is not confirmed); Bühlmann–Straub as the
  limit of a diffuse hyperprior; Taylor (1979), *Credibility analysis
  of a general hierarchical model*, Scand. Actuar. J. 1979(1), 1–12 (reduces it to a sequence of
  standard credibility analyses); Bühlmann & Gisler (2005), *A Course in
  Credibility Theory*, ch. 6. Nested levels with independent noise; the group variance estimated
  from the spread of group means. Small-area analogue: two-fold nested error models (Stukel &
  Rao 1999, *On small-area estimation under two-fold nested error regression models*, JSPI 78,
  131–147). Used: the two-stage weights as the target shape (`glsWeight_blockDiag`).
  New here: correlated noise, and `φτ²` from within- and across-group pairs (Finding 13).

- Ignoring correlation (searched 2026-11-16 for Finding 19): Bloomfield & Watson (1975),
  *The inefficiency of least squares*, Biometrika 62: the Kantorovich bound on OLS against
  GLS, via Wielandt's inequality; Styan (1983) surveys it. Misspecified covariance in
  prediction: Henderson (1975), *Best linear unbiased estimation and prediction under a selection model*,
  Biometrics 31, 423–447, and Cantet (1997) for BLUP in animal breeding, Stein (1999),
  *Interpolation of spatial data: some theory for kriging*, Springer, §3.5 "Prediction with the
  wrong spectral density" and ch. 6, for kriging (asymptotic; not checked for a finite
  Kantorovich bound). Nothing found for credibility. Used: the Kantorovich factor
  `(a + A)²/(4aA)` for any working model (`Core.linMse_blupWeight_working_le`); new here is
  the credibility form `1/(1 − δ²)`, free of `τ²` and the noise variances.

## 4. Error of the plug-in fit (MSEP with estimated parameters)
- Kackar & Harville (1981, 1984): MSE(EBLUP) = MSE(BLUP) + E[(EBLUP − BLUP)²] for even,
  translation-invariant variance estimators, **under normality**. Without normality the cross term
  `2E[(BLUP − target)(EBLUP − BLUP)]` need not vanish; it can be negative, which explains why our
  fit beats the fixed-weight floor under heavy tails (LOG.md, finding S9).
- Kackar & Harville (1981), *Unbiasedness of two-stage estimation and prediction procedures for
  mixed linear models*, Comm. Stat. A 10: the plug-in predictor is unbiased when the variance
  estimator is even and translation invariant and the noise symmetric (from memory). Used
  (2026-11-21): `Core.Target.plugIn_unbiased_of_symmetric`, `blup_plugIn_unbiased_of_symmetric`
  (distribution layer, `Credibility/PlugInSymmetric.lean`).
- Kackar & Harville (1984), JASA 79: the MSE identity MSE(EBLUP) = MSE(BLUP) + E(EBLUP − BLUP)²
  under normality for translation-invariant estimators (from memory). Used (2026-11-22): the
  distribution-free identity with the cross term (`Core.Target.integral_sq_plugIn`) and the normal
  case (`plugIn_mse_of_normal`, `plugIn_mse_ge_of_normal`, `Credibility/PlugInNormal.lean`).
  Evenness is not needed for the MSE identity, only for unbiasedness.
- Prasad & Rao (1990), Das, Jiang & Rao (2004): MSEP ≈ g₁ + g₂ + g₃ with g₃ from the covariance of
  the variance-parameter estimates; second-order unbiased MSEP estimator g₁(θ̂) + g₂(θ̂) + 2g₃(θ̂).
  Used 2026-11-24 (`studies/runs/price-formula.js`, S53–S55): g₃ as the first-order price of a fitted
  model against its oracle; reliable from about T = 10, overshooting with short histories.
  Used 2026-11-27 (`Credibility/BlupPrice.lean`, Finding 45): Das, Jiang & Rao's general form (their
  eq. (3.4), arXiv math/0406455) `g₃ = tr{(∂d)ᵀΣ(∂d)·Var θ̂}` for two families on the same `K̂`: the BLUP's
  weight derivative `Q(Δℓ − ΔK d*)` and the blend's. No comparison of `g₃` across predictor families found.
- Butar & Lahiri (2003, JSPI) parametric bootstrap for `g₃` (no derivatives); Hall & Maiti (2006, JRSS-B)
  bias-corrected bootstrap MSE (from secondary sources: abstracts and citing papers). Used 2026-11-27
  (`studies/runs/blup-verdict.js`, S74): bootstrapped weight price of the BLUP over the blend on corrBS's `K̂`
  as a choice rule; it adds nothing, because the cross term (not in `g₃`) is large under skewed noise.
- Benchmarking costs efficiency (Wang, Fuller & Qu 2008; Pfeffermann & Barnard 1991, §2 above): used 2026-11-27
  (`Credibility/BalanceCost.lean`, Finding 46) in the exact form for a common shift, any target and distribution:
  cost `E(T − μ̄)² − E(r̄ − μ̄)²`; for the BLUP of `μ̄` it is a Pythagoras term (the aggregate BLUP of a linear
  target is the same combination of the BLUPs).
- Mack (1993), *Distribution-free calculation of the standard error of chain ladder reserve
  estimates*, ASTIN 23(2): MSEP = process variance + estimation error, distribution-free, with an
  approximation for the estimation-error term. Gisler & Wüthrich (2008), credibility chain ladder:
  conditional MSEP of a credibility estimator (formula 4.10). Happ, Maier & Merz (2014; *Variance* 8(1), 23–42, title checked 2026-11-29),
  multivariate Bühlmann–Straub for correlated triangles: conditional MSEP estimator.
- Benchmarking in small-area estimation (forcing the estimates to add up to a direct total, our
  exposure balance): Pfeffermann & Barnard (1991), Wang, Fuller & Qu (2008, Survey Methodology 34):
  the best linear benchmarked predictor adds a share of the discrepancy to each estimate (a common
  shift for our loss weights); benchmarking costs efficiency. Used in `studies/runs/vc-balance.js`.
  Their optimum ranges over *all* linear predictors; within the credibility class (`b` fixed,
  only `z` free) the best balanced blend is `Core.bestBalanced_optimal` (G7), much worse in our
  worlds (Finding 15), so the WFQ shift is the one to use. Bell, Datta & Ghosh (2013) extend
  WFQ to several benchmark constraints. Their "add a share of the discrepancy" optimum
  needs the base predictor's error uncorrelated with the discrepancy (true for a BLUP).
  Within "blend + `cⱼD`" this is `Core.bestCorrection_optimal` (G7b). The shift is optimal
  for independent cohorts, and under correlation only within about 2% (Finding 16).
- Bhowmick, Roy, Datta, Irimata & Maples (2026), *Fully Bayesian benchmarking for small area
  models with count data*, arXiv 2611.26122 (read 2026-11-30: abstract and first part of the HTML).
  The model is on the log scale (Fay–Herriot, normal, independent area effects, known sampling
  variances), and the benchmark is on the original scale, so balance becomes a *nonlinear*
  constraint `W exp(θ) = t`. Their fix is a prior on that constraint manifold, so the posterior
  balances exactly with no shift afterwards. **For us:** not moment-only and no correlation, so
  nothing for the core. Relevant only if balance is ever wanted for a multiplicative (log-scale)
  tariff, where our additive common shift no longer applies. Not used.
- Jiang, Lahiri & Wan (2002), *A unified jackknife theory for empirical best prediction with
  M-estimation*, Ann. Stat. 30: jackknife MSEP of an EBLUP, no normality needed, deletes
  independent units (we delete years). Used in `studies/runs/msep.js`.

## 5. If a distribution is allowed (owner's question, 2026-11-15; not yet decided)
- Stein (1981), *Estimation of the mean of a multivariate normal distribution*, Ann. Stat.: Stein's
  lemma gives SURE, an *exact* unbiased estimate of the MSE of any (weakly differentiable)
  data-dependent shrinkage under normal noise.
- Hudson (1978), *A natural identity for exponential families with applications in multiparameter
  estimation*, Ann. Stat.: the same for exponential families (e.g. Poisson, gamma).
- Xie, Kou & Brown (2012), *SURE estimates for a heteroscedastic hierarchical model*, JASA:
  shrinkage chosen by SURE with unequal variances (our unequal volumes); robust to a wrong prior.
- Jewell (1974): in exponential dispersion families with conjugate priors, linear credibility *is*
  the Bayes (best) predictor; then the plug-in MSEP behaves like Jiang–Lahiri–Wan's case.
- Robust credibility for heavy tails: Künsch (1992), Gisler & Reinhard (1993); Bühlmann & Gisler
  (2005), *A Course in Credibility Theory*.
- Cross-validation and unbiased risk estimates are asymptotically equivalent (Stone 1977); both
  are ways to choose a shrinkage, as are SURE and Mallows' Cp.

- Checked by web search 2026-11-17 (paper §12, §14): Fisher (1958), *On grouping for maximum
  homogeneity*, JASA 53, 789–798; Dannenburg, Kaas & Goovaerts (1996), *Practical actuarial
  credibility models*, IAE Amsterdam (ch. 6: the two-way cross classification model).

- Clustering credibility estimates (checked 2026-11-17, full text read; cited in paper §12, §14,
  Finding 6, `notes/roadmap.md` §3): van Rijn, Weber & Merz (2026), *Credibility Clustering for
  Experience Rating: An Automated Approach to Risk Group Allocation in Group Life Insurance*,
  arXiv:2611.07110. Multidimensional Bühlmann–Straub per economic sector, then unweighted
  Euclidean k-means (100 random starts) on the credibility estimates, then credibility again on
  the groups. They reject exposure-weighted k-means on raw rates (it "cancels" the
  observed-to-expected ratios). Their `ρ` is a shrinkage of the correlation between risk measures
  (frequency, severity), not between risks: noise is independent across sectors. No interval
  result, no dynamic programming, no winner's curse. Used: the problem (risk groups from
  experience). New here: pooled MSE is exactly exposure-weighted k-means on the raw rates, so
  optimal groups are intervals found exactly by DP (Finding 14); distance by gap noise with
  correlated cohorts (Finding 6, §12).

## 6. Covariance tapering (2026-11-17, for `OffDiagonal.lean`)
- Furrer, Genton & Nychka (2006), *Covariance tapering for interpolation of large spatial
  datasets*, J. Comput. Graph. Stat. 15(3), 502–523 (checked by web search): kriging (the
  BLUP) with the covariance multiplied entrywise by a compactly supported correlation function,
  to make it sparse; tapered matrix stays positive definite by the Schur product theorem.
  Kaufman, Schervish & Nychka (2008, JASA) extend it to likelihood estimation. Used: the idea
  that any correlation matrix is a valid taper; our damping `θ` is the taper
  `θ11ᵀ + (1-θ)I`, and `ρ^|tᵢ-tⱼ|` the exponential taper on ordered cohorts.
- Schur (1911): the Hadamard product of PSD matrices is PSD (Mathlib
  `Matrix.PosSemidef.hadamard`). Oppenheim (1930): `A ≻ 0`, `B ⪰ 0` with positive diagonal
  give `A ⊙ B ≻ 0` (proved here as `posDef_hadamard_of_diag_pos`, via `A - cI ⪰ 0`).
- Kac, Murdock & Szegő (1953), *On the eigenvalues of certain Hermitian forms*, J. Rational
  Mech. Anal. 2: the matrix `ρ^|i-j|` (AR(1) correlation). Its positivity is not needed in KMS
  form: a Hadamard product of two-block matrices, one per gap, gives it for any ℕ positions.
- Choosing the taper width: Bickel & Levina (2008), *Regularized estimation of large covariance
  matrices*, Ann. Stat. 36(1), choose the band by random splits of the sample; Cai, Zhang & Zhou
  (2010), Ann. Stat. 38(4), give the optimal tapering rate (from memory, not checked here). Not
  used: splitting is cross-validation, which S14 found too noisy and too cautious for us; the app's
  taper `ρ̂` uses the plug-in loss of S3 per distance instead (study S33–S35: no gain over damping
  for the blend).
- Covariance shrinkage towards a target (Ledoit & Wolf, §1) is additive; tapering is
  multiplicative. Both keep `K̂ ⪰ 0`; damping is both at once (`shrinkOffDiag_eq`).

## 7. Time trends and frequency × severity (2026-11-19, for `notes/time-trends.md`)
- Hachemeister (1975), *Credibility for regression models with application to trend*, in Kahn
  (ed.), *Credibility: Theory and Applications* (checked by web search, CAS abstract): random
  level and slope per state, matrix credibility. Used: the model of trend step 3.
- Bühlmann & Gisler (1997), *Credibility in the regression case revisited*, ASTIN Bull. 27(1),
  83–98 (checked): centre time at each risk's mean so level and slope decouple into scalar
  credibilities. Used: the parametrisation for correlated Hachemeister.
- Jewell (1975), regression credibility with parameters inflated by unknown amounts (cited via
  the search; not read).
- Goulet, Forgues & Lu (2006), *Credibility for severity revisited*, NAAJ 10(1), 49–62
  (checked): four ways to bring frequency and severity into credibility stem from one
  minimisation problem. Starting point for the frequency–severity comparison; to read in full.
- Hewitt (1971), credibility for severity (CAS Proceedings; cited via Goulet et al.).
- Not yet checked: Gerber & Jones (1975) evolving levels; Werner & Modlin, *Basic Ratemaking*
  (separate frequency and severity trends).

### 7a. Vector levels, for `Credibility/CoreVector.lean` (2026-11-19)
Read in full from casact.org (allowlisted in **lean** on 2026-11-19), except where marked.
- Hachemeister (1975), *Credibility for regression models with application to trend*, in Kahn
  (ed.), *Credibility: Theory and Applications*, 129–163; CAS Forum Spring 1992 reprint, 307ff
  (read). States' severity trends (BI, 5 states). The "super" covariance of all observations
  is block diagonal: "observations from one state are independent of those from another
  state". Country-wide line = pooled GLS `β̂ = (YᵀC⁻¹Y)⁻¹YᵀC⁻¹X` with the *noise* covariance
  `C`. Estimator `a₀ + XᵀA` (inhomogeneous), best by unbiasedness + minimum variance; structural
  parameters estimated unbiasedly (trace argument, as our §2.8). Quinn's discussion flags
  autocorrelation and heteroscedasticity. Used: the model of the Hachemeister corollary.
- Bühlmann & Gisler (1997), *Credibility in the regression case revisited*, ASTIN Bull. 27(1),
  83–98 (read). General case: `β̂ᵣ = (I - Zᵣ)b + Zᵣ bᵣˣ`, `Zᵣ = A(A + Wᵣ⁻¹)⁻¹`, `Wᵣ = YᵣᵀΦᵣ⁻¹Yᵣ`,
  `bᵣˣ = Wᵣ⁻¹YᵣᵀΦᵣ⁻¹Xᵣ` (individual GLS), `A = Cov(β(Θ))`. Risks iid. Uncentred time gives
  `Z` with weights outside [0, 1] and lines "out of range" (their examples 1–3); intercept at the
  volume-weighted barycentre makes `W` diagonal, so with `A` diagonal `Z` splits into two scalar
  credibilities (volumes `V` and `V·Var(k)`). General case: weighted Gram–Schmidt on the design.
  Caveat (§7): orthogonality holds for one sampling distribution only, so per risk it is only
  "nearly" separated. Used: in our notation the risk-`r` estimate has `Kᵣᵣ = A + Wᵣ⁻¹`, `L = A`,
  and their known-mean `Zᵣ = Lᵣᵣ Kᵣᵣ⁻¹`; our `moments_bestZ` is the homogeneous version, and
  with correlated cohorts `K` is not block diagonal.
- Bühlmann (1974), *A comparison of three credibility formulae using multidimensional
  techniques*, ASTIN Bull. 7(3), 203–207 (read; poor scan). Inspired by Jewell (1973), which was
  never published in ASTIN ("in agreement with the author"). Target: the pure premium
  `E_k(η)·E_y(θ)` (frequency × severity) with η, θ *independent*; predict linearly from the
  claim count `k` and the total `T = Σ yᵢ`. Three cases: both statistics (multidimensional),
  only `k`, only `T` (one-dimensional). Case I is always best; II and III are **not ordered**
  (either can win). Used: the precedent for our target "vector blend ≤ separate and single-`B`
  blends", and a warning that separate vs single `B` has no general order.
- Jewell (1973), *Multi-dimensional credibility*, ORC 73-7, UC Berkeley (not found online; known
  through Bühlmann 1974 and Englund et al. 2008).
- Englund, Guillén, Gustafsson, Nielsen & Nielsen (2008), *Multivariate latent risk: a
  credibility approach*, ASTIN Bull. 38(1), 137–146 (read). One latent risk *per line*, `Θᵢ ∈ ℝᴾ`
  with covariance `T` (B–G 2005's multidimensional model has one common Θ: correlation 1).
  Estimator `E θ + Cov(θ, Ȳ)Var(Ȳ)⁻¹(Ȳ - EȲ)` (eq. 2), customers independent. Danish data:
  correlation 0.62 between water and theft; with time dependence also cross-lagged. Used:
  `L` with non-trivial off-diagonal blocks is what data show; our `L` allows it.
- Taylor (2007), *Credibility, hypothesis testing and regression software*, ASTIN Bull. 37(2),
  517ff (abstract and intro read): matrix credibility via F-statistics; for the estimation step.
- Bühlmann & Gisler (2005), *A Course in Credibility Theory*, ch. 7 (§7.3 multidimensional
  Bühlmann–Straub, p. 177) and ch. 8 (§8.3.2 Hachemeister, p. 205): not read (book). Our
  `moments_bestZ_buhlmannGisler`/`weight_buhlmannGisler` reproduce the 1997 paper's
  `Zᵣ = A(A + Wᵣ⁻¹)⁻¹` and the `Z`-weighted collective `(ΣZᵢ)⁻¹ΣZᵢbᵢ` (the form quoted for
  §7.3). Page check, pp. 177–179 read (2026-11-19, owner's photos): Model Assumptions 7.7
  match ours. A1: given `Θᵢ`, years independent with mean `μ(Θᵢ)`; A2: risks independent,
  `Θᵢ` i.i.d. (our block-diagonal `K`, `L` with `Lⱼⱼ = Λ`). Conditional covariance either
  diagonal `σₖ²(Θ)/wᵢⱼ⁽ᵏ⁾` (7.30, "standard") or `Σ(Θ)/wᵢⱼ` with one weight (7.31,
  "alternative"); under the general (7.32) the book says its results fail. Ours takes the
  cohort estimates as given with any `Sⱼ`, so it covers (7.32) for predictors linear in those
  estimates. `vecBalanced_buhlmannGisler` is the (7.31) case `Sⱼ = S₀/wⱼ`. Pp. 180–181:
  compression `Bᵢ = Wᵢ•⁻¹ΣⱼWᵢⱼXᵢⱼ` (diagonal weight matrices), `Cov(Bᵢ|Θᵢ) =
  Wᵢ•^(-1/2)Σ(Θᵢ)Wᵢ•^(-1/2)` (7.35, fails under 7.32), and Theorem 7.8 (inhomogeneous, `μ`
  known): `Aᵢ = T(T + Wᵢ•^(-1/2)SWᵢ•^(-1/2))⁻¹`, `T = Cov(μ(Θ))`, `S = E[Σ(Θ)]`. This is our
  `Zⱼ = Λ(Λ + Sⱼ)⁻¹` with `Λ = T`, `Sⱼ = Wⱼ•^(-1/2)SWⱼ•^(-1/2)`; ours is the homogeneous case
  (GLS `μ̂`), where `moments_bestZ_of_blockDiag` shows the same `Z`. Pp. 183–184: Theorem 7.9
  (homogeneous) `Aᵢ Bᵢ + (I − Aᵢ)(ΣAᵢ)⁻¹ΣAᵢBᵢ` is our `weight_buhlmannGisler` (needs `T`
  invertible; our GLS form `(ΣKᵢᵢ⁻¹)⁻¹Kⱼⱼ⁻¹` does not). Theorem 7.10 (componentwise balance
  for the volumes under (7.30) or (7.31)) is our `vecBalanced_buhlmannGisler_diag` and
  `vecBalanced_buhlmannGisler`, both from `vecBalanced_of_mul_noise` (`UⱼSⱼ` constant).
  Check of §7.3 against the book done (2026-11-19). Bühlmann,
  Gisler & Kollöffel (2003), multidimensional credibility: cited by Englund et al., not read.
- Frequency–severity with dependent risk profiles, Bayesian: Cheung, Ni, Oh & Woo (2021), IME
  100, 274–295; Q-credibility (ARCH 2025 abstract, Tang): factors chosen to minimise the MSE of
  the *pure premium*, as Bühlmann (1974). Not read.
- New here: in all of the above, risks/cohorts are independent (`K` block diagonal) and the
  collective mean is either known or a GLS under that independence. We allow a full `K` over
  cohorts × components (year shocks correlate cohorts) and the matrix GLS
  `μ̂ = (UᵀK⁻¹U)⁻¹UᵀK⁻¹x`; the best `Zⱼ` is `(Lⱼⱼ - EⱼᵀLW)(Kⱼⱼ - (UᵀK⁻¹U)⁻¹)⁻¹`.

### 7b. Estimating the structure matrix `Λ` (2026-11-27, for S65; from search results, not read)
- De Vylder (1981), ASTIN Bull. 12(2), 115–131, and *Parameter estimation in credibility theory*
  (ASTIN Bull.): Hachemeister's estimate of the covariance matrix is unsymmetric (symmetrised in
  practice), and no unbiased estimator of it is PSD in every sample. Used: why S65 projects onto
  the PSD cone (`ConeProjection.lean`).
- Lo, Fung & Zhu, GEE estimators of the structural parameters for regression credibility (ASTIN
  Bull.): beat Hachemeister's in simulations. Fung & Xu (2009, *Variance*): ML/REML. Not used yet:
  candidates for a better `Λ̂` in S65's next step.
- Multivariate Fay–Herriot (Datta et al. 1991, unstructured random-effect covariance; Benavent &
  Morales 2016; parametric bootstrap intervals arXiv:2006.14820): borrowing across components is
  reported as a gain over univariate models; no diagonal-versus-full comparison found. S65 is
  that comparison for our setting.
- *Layer moments, `LayerEstimation.lean` (2026-11-30).* Reused: B&G (2005) ch. 7's model (7.31), one weight
  per cell (pp. 177–179, read 2026-11-19), and the matrix form of their (4.26) `T̂ = c(I/(I − 1)·Σ(wᵢ/w)(Bᵢ −
  B̄)(Bᵢ − B̄)ᵀ − I·Ŝ/w)` as S93 used it; the book's §7 estimator pages themselves are not read (book), so the
  match is to the scalar (4.26) entry by entry, which `lambdaHat_eq_bg` checks. Within `Ŝ`: the pooled
  within-risk cross-products, the matrix version of the scalar `σ̂²`. Multivariate Fay–Herriot (Datta et al.
  1991; Benavent & Morales 2016) fits the same unstructured `Λ` by REML/Fisher scoring with known sampling
  covariances; its moment (Prasad–Rao type) version is the same spread-minus-noise correction. Nothing new is
  claimed for the estimators; what is new is the proof that they are unbiased with unequal volumes and
  lengths from moments alone, and Finding 59 (per-layer volumes need eq. (39)'s per-pair count).
- *Price of fitted layer moments, `LayerPlugIn.lean` (2026-11-30).* The first-order price is Prasad–Rao's `g₃` /
  Kackar–Harville's term in Das, Jiang & Rao's (2004) form `tr{(∂d)ᵀK(∂d)Var θ̂}`, as in `BlupPrice`, here for
  the matrix credibility factor. Shrinking a covariance estimate towards its diagonal (Ledoit & Wolf 2004,
  *J. Multivariate Anal.* 88) and multivariate against univariate Fay–Herriot (Benavent & Morales 2016,
  reported gains with real cross-correlation) are the comparisons; neither gives the matrix − split price
  difference of Finding 61 (from memory and abstracts, not re-read).
- *Slices of a run-off triangle, `app/slices.js` (2026-12-06, Finding 83).* Reused, from the notes above (not re-read):
  multivariate Fay–Herriot with known, area-specific sampling covariances (Datta et al. 1991; Benavent & Morales 2016)
  for the per-cohort noise `S̄ⱼ`, with its Prasad–Rao-type moment estimator (spread minus mean noise) as `Λ̂`;
  Kackar–Harville / Prasad–Rao `g₃` for the price, as in Finding 63; Mack (1993) for the variance-function noise of
  increments; Happ, Maier & Merz (2014) and Gisler & Wüthrich (2008) as the reserving precedents for credibility across
  triangles (theirs: across companies or for the factors; ours: across slices of one portfolio, with block structures).
  Not found in these notes: the chain-ladder ultimate read as a BS mean over development months with weights
  `wΔp`, or a split-against-joint break-even for triangles; no new search run in this chat.

## 8. Correlated noise across cohorts: prior art and foundation (2026-11-19)
Owner's question: the thesis (§2.2.3) found no reference for correlated *observation noise*
across cohorts in the same period. Re-searched by web; publisher pages were not reachable from
the session, so contents below are from abstracts and listings only.

**Verdict.** The thesis is right about the two papers it cites, and right that the classical
credibility texts assume independence across risks. "No references" is too strong, though:
- Wen & Wu (2011), *The credibility estimator with general dependence structure over risks*,
  Comm. Stat. Theory Methods 40(10), 1893–1910. **Read §2–3.1 (pp. 1895–1897, owner's photos,
  2026-11-19).** Assumption 3.1: given `Θᵢ` the claims of risk `i` are conditionally
  independent with `Var(Xᵢⱼ | Θᵢ) = σ²(Θᵢ)`. Assumption 3.2: `Cov(μ(Θᵢ), μ(Θⱼ)) = τᵢⱼ`, and
  "the dependence structure can be specified by" `R = (τᵢⱼ)`. So the dependence is on the
  **levels** (a general-matrix version of Nurrohmah), permanent over time; the noise stays
  uncorrelated across risks. **Not the thesis model.** In our terms it is Core with level
  covariance `L = R` and `K = R + diag(σᵢ²/nᵢ)`. Their Lemma 2.1 (from Wen, Wu & Zhou 2009) is
  the general tool: for any covariance `Σ_XX`, the homogeneous projection (2.5) is
  `(Σ_YX + (μ_Y − Σ_YXΣ_XX⁻¹μ_X)μ_X′ / μ_X′Σ_XX⁻¹μ_X) Σ_XX⁻¹ X`, i.e. Goldberger's predictor
  (with `μ_X = μ1`: GLS mean plus correction). It holds for the thesis's `Σ_XX` with correlated
  noise too, so it is the same foundation as `Core.blupWeight_optimal`, in projection form.
  With equal `τᵢⱼ` off the diagonal (a permanent common effect) the homogeneous estimator is
  unchanged, consistent with `wen2`.
- Wen & Deng (2011), J. Syst. Sci. Complex. 24(3), 532–539 (thesis ref `wen`, in the
  bibliography but not cited in the text): equal correlation between risks, homogeneous and
  inhomogeneous estimators by projection. The common-effect paper the thesis discusses is
  `wen2` = Wen, Wu & Zhou (2009), IME 44 (§3).
- Zhang, Cui & Chen (2017), *Multidimensional credibility estimators with random common
  effects and time effects*, J. Syst. Sci. Complex. 30, 1107–1120. **Read §2 and Lemma 2.1
  (pp. 1108–1110, owner's photos, 2026-11-19).** One permanent common effect `Λ`; `Θᵢ`
  independent given `Λ`; vector claims `Xᵢⱼ ∈ ℝᵖ`. The "time effect" is a uniform correlation
  *within a risk over time*: `Cov(Xᵢⱼ, Xᵢₜ | Θᵢ, Λ) = ρ(Θᵢ, Λ)`, `j ≠ t`. Across risks,
  `Cov(Xᵢⱼ, Xₛₜ) = W = Var μ(Λ)` for every pair of periods, so eq. (7),
  `Σ_XX = I_K ⊗ (I_n ⊗ (Σ − ρ) + 1ₙ1ₙᵀ ⊗ (V + ρ)) + 1_{nK}1_{nK}ᵀ ⊗ W`, has no term that
  links two risks in the *same* period only. **Not the thesis model.** Note that `ρ` only moves
  variance from the noise `Σ` to the level `V` (`Σ − ρ` and `V + ρ`), so for prediction it acts
  like a larger level variance.
- Huang & Wu (2015), *Credibility models with dependence structure over risks and time
  horizon*, J. Ind. Manag. Optim. 11(2), 365–380. **Read in full (owner's PDF, 2026-11-19).**
  Assumption 1/3: `Cov(Xᵢ | Θ) = σ²(Θᵢ)/wᵢⱼ I + ρ(Θᵢ) 11ᵀ` within risk `i` (exchangeable over
  time), `Cov(μ(Θᵢ), μ(Θⱼ)) = τᵢⱼ` across risks; Lemma 3.1/4.1:
  `Σ_XX = diag(1ₙᵢ) R diag(1ₙᵢᵀ) + diag(Gᵢ)`, block diagonal noise. So across risks only the
  levels correlate, as in Wen & Wu (2011). **Not the thesis model.** Their introduction surveys
  the field as two strands, "dependence over risks" (common effects, correlated levels) and
  "conditional dependence over time" (within a risk), with no work combining them; noise
  correlated across risks within a period is in neither. Their conclusion: under dependence the
  premium is no longer `(1 − z)·mean + z·own mean` in general, only a linear function of all
  claims. That is the BLUP-vs-blend gap that Finding 18 makes exact (price of the blend, and
  when it is zero).
- Dannenburg (1995), *Crossed classification credibility models*, TI 95-64 (DARE has the
  record only, no PDF; 2026-11-26: `papers.tinbergen.nl`, now allowlisted in **lean**, serves
  TI papers only from 1996 on, so 95-64 is not there either); Dannenburg, Kaas & Goovaerts (1996),
  ch. 6 (a book, no open copy); Goulet (2001). Not read in full. **Used in
  `Credibility/Crossed.lean` (2026-11-26):** only the model shape (two crossed risk
  classifications plus an interaction, all permanent). What we built instead of reusing their
  derivation: their model's level covariance is our `L = α²[same row] + β²[same column] + γ²I`;
  the predictor is our general BLUP (`Core.blup`, Goldberger 1962) with `K = L + Σ` for any noise
  `Σ` (theirs: independent noise within a cell over time), and Henderson's equations give the
  row and column effects (`Crossed.rowEffect_eq_blup`), the mixed-model reading of crossed random
  effects. New here, as far as the abstracts show: correlated noise across cells, any cell set,
  and the exact loss of the one-factor blend per layer (`Crossed.sum_linMse_blend`). The balanced
  closed form by layers is the classical two-way ANOVA eigen-decomposition; whether Dannenburg
  states it is unchecked.
- Goulet (1998), *Principles and application of credibility theory*, J. Actuarial Practice 6,
  5–62, §8 (owner's PDF, 2026-11-26; read §8 in full). The secondary source for Dannenburg
  (1995). Model (52): `X_ijkt = m + Ξ⁽¹⁾ᵢ + Ξ⁽²⁾ⱼ + Ξ⁽³⁾ₖ + all interactions + Ξ⁽¹²³⁴⁾_ijkt`,
  uncorrelated components (CCC1–4), noise `s²/w_ijkt` independent over time and cells. Its
  two-way version is our `Crossed` model with `Σ` diagonal (`γ²` = the interaction `b⁽¹²⁾`).
  Premium (57)–(64): `m` plus the credibility estimates of the effects, which are *not* explicit
  but the solution of a linear system (six equations three-way); so no closed form in general,
  as ours (`Core.blup`), and our balanced three-factor formula is the explicit case they do not
  state. Estimation §8.3 (from Dannenburg): `m̂` the weighted mean, `ŝ²` within-cell over time
  (66), and the variance components from a linear system of ANOVA-type equations (67)–(69):
  weighted sums of squares of cell means about row / column / grand means, minus the noise
  `(K-1)ŝ²/w`, equated to combinations of the `b`s with coefficients `1 - Σ(w/w)²`. Unbiased,
  can be negative, "no known optimality properties", large coefficient of variation in
  simulations. **Use for the next chat:** this is the precedent for crossed estimators; our pair
  differences (same row / same column / neither) are the same moment method in pair form, and
  must reduce to (67)–(69) with natural weights. Their noise is uncorrelated across cells; ours
  must also handle `Σ` correlated within a period (the thesis's point). **Done 2026-11-26**
  (`CrossedEstimation.lean`): their statistic is exactly the pool with weights `uₖuₗ/(2U²)`
  (`sum_mul_sq_sub_noise_eq_pairs`, noise term included), its two-way within-row expectation is (67)
  exactly when the noise is uncorrelated, and biased by `−Σ (uₖuₗ/U²)σ²ₖₗρₖₗ` otherwise (Finding 42).
  The grand-mean equation (69) too (`anovaStat_grand_unbiasedX`), so the two-way system is
  complete. Not formalized: the three-way version (same device, more indicator terms) and Goulet's
  pooled `ŝ²` (any unbiased noise estimate plugs in; the per-cell `σ²ᵢᵢρᵢᵢ^` is used).
- Dutang, Goulet, Milhaud & Pigeon, *Credibility theory features of actuar* (R vignette, owner's
  PDF, 2026-11-26): `cm` fits hierarchical (incl. Bühlmann–Straub), regression (Hachemeister) and
  linear Bayes models; no crossed classification and no correlated noise. Useful only as a
  reference implementation: the Hachemeister data and `cm` output could check the app's
  hierarchical / Bühlmann–Straub numbers (independent noise case).
  `y_ijt = β + α_i⁽¹⁾ + α_j⁽²⁾ + α_ij + ε_ijt`: both factors are *risk* classifications, so
  cells sharing a row correlate permanently, not per year. Taking the second factor to be the
  year would give equicorrelated noise within a year (ρ ≥ 0 only), but that is our reading,
  not their use.
- Fung & Xu (2009), *Estimation and robustness of linear mixed models in credibility context*,
  Variance 2(1), 66–80 (read in full, casact.org). ML/REML for Hachemeister and Dannenburg
  under normality. Their correlated errors (MA(1), AR(1), exchangeable) are **within one risk
  over time**; risks stay independent ("yᵢ and yⱼ are statistically independent for i ≠ j").
  They survey the actuarial correlated-error work the same way: Cossette & Luong (2003,
  weighted least squares) and Lo, Fung & Zhu (2006, 2007, GEE), all within-panel; Frees et
  al. (1999) and Antonio & Beirlant (2006) "only independent error structure". So the
  actuarial mixed-model line supports the thesis's finding: correlation *across* risks in the
  same period is not treated there.
- Remark on the thesis's reading of `wen2`: a common effect that is *permanent* (one `Λ` for all
  years) only enters the inhomogeneous estimator. A common effect *per year* is noise
  correlated within the period and does change the homogeneous estimator; that is the thesis's
  case, so the two statements do not conflict.

**Foundation (agreed).** The data model of §2.3 is a linear mixed model specified by first and
second moments only. The best linear unbiased estimator of the mean under an arbitrary positive
definite covariance is Aitken's GLS (Aitken 1935, Proc. R. Soc. Edinb. 55, 42–48); the best
linear unbiased predictor of a random effect under arbitrary covariances of effects *and* errors
is Goldberger (1962, JASA 57) and Henderson / Harville (1976, *Extension of the Gauss–Markov
theorem to include the estimation of random effects*, Ann. Stat. 4(2), 384–395). Frees, Young &
Luo (1999), *A longitudinal data analysis interpretation of credibility models*, IME 24,
229–247, show the additive credibility models are special cases of this longitudinal model.
So correlated noise is standard in mixed models and BLUP theory; the thesis's contribution lies
in bringing it into the Bühlmann–Straub form: the blend with GLS weights, eq. (26), its
singularities and factors outside [0, 1], the §2.8 estimators of `K` from same-period cross
products, and balance. Proofs here use only that foundation (no distribution).

**Status (2026-11-19, second pass).** Allowlisted `dare.uva.nl`, `casact.org`,
`www.casact.org`, `sysmath.cjoe.ac.cn` in the Default environment. Fung & Xu read; Dannenburg
has no open PDF; `sysmath.cjoe.ac.cn` refuses the session (HTTP 403 from the site). The three
candidates that might contain within-period dependence across risks were paywalled. Wen & Wu
(2011) and Zhang, Cui & Chen (2017) are read from photos, Huang & Wu (2015) in full from the
owner's PDF; none of them is it (correlated levels, permanent common effects, within-risk
time correlation). No open candidates; a reviewer may still search further: owner to supply PDFs or photos of the model
assumptions, the homogeneous estimator and any parameter estimation.

**For a reviewer.** (1) Search for any credibility or small-area paper with noise correlated
across units within a period (Wen & Wu 2011, Huang & Wu 2015, Zhang, Cui & Chen 2017, Fung &
Xu 2009 checked: none has it); if so, cite and move the "new here" in paper §15.
(2) Check that `Core.blupWeight_optimal` matches Goldberger's/Harville's predictor.
(3) Check Bühlmann & Gisler (2005) for any within-period dependence across risks.

## 9. Contemporaneous correlation in econometrics (2026-11-19)
Why the thesis assumption is new to credibility but not to statistics. Citations from memory,
not re-checked online.
- Zellner (1962), *An efficient method of estimating seemingly unrelated regressions and tests
  for aggregation bias*, JASA 57, 348–368 (SUR): equations whose errors are correlated in the
  same period and independent across periods, `Cov(εᵢₜ, εⱼₛ) = σᵢⱼ δₜₛ`. That is exactly the
  thesis's `ρᵢⱼ δₜₛ`. Feasible SUR estimates `σᵢⱼ` from same-period cross products of
  residuals, as §2.8 does for `K`.
- Parks (1967), JASA 62, 500–509: FGLS with errors both contemporaneously and serially (AR(1))
  correlated; the old roadmap's "serial correlation" step (done: `Factor`).
- Beck & Katz (1995), *What to do (and not to do) with time-series cross-section data*, APSR
  89, 634–647: Parks FGLS with the full `Σ̂` is badly overconfident unless T is much larger
  than the number of units; they recommend OLS with panel-corrected standard errors. Same
  lesson as the thesis's over-parametrization worry and our studies S6, S11–S13 (restrict or
  damp `K̂`).
- Driscoll & Kraay (1998), Rev. Econ. Stat. 80, 549–560; Pesaran (2006), *common correlated
  effects*, Econometrica 74, 967–1012; Bai (2009), interactive fixed effects, Econometrica
  77, 1229–1279: cross-sectional dependence as common factors with unit-specific loadings, the
  rank-one / low-rank `K` of Core (old roadmap "period shocks are already in"; now `notes/roadmap.md` §2b, `Shock`).
- Separating a common component from sampling noise of known relative size `1/wⱼₜ` is the
  method-of-moments step of variance-component estimation (Henderson's method III; in small-area
  estimation the Fay–Herriot model takes the sampling variances as known). From memory.
  `Credibility/Shock.lean` uses it on the diagonal: the volumes must vary for `Cⱼⱼ` and `sⱼ²`
  to be identified.
Used: the interpretation (thesis model = SUR error structure inside a credibility model) and
the warning on full `K̂`. New here: the combination with random levels and the blend.

## 10. Monthly card data: Step 0 of `notes/card-data.md` (2026-11-20)
Web search (abstracts and listings) unless marked "read". Two papers read in full from
casact.org: Ledolter, Klugman & Lee (1991) and Zehnwirth (1985).

**Answer to the note's question.** A *seasonal* credibility model exists (Ledolter, Klugman &
Lee 1991, below), but with seasons estimated per group on a log scale, groups independent, and
shrinkage added heuristically at the last period. Credibility with a *common* AR(1) factor
across risks was not found: the dynamic actuarial models (Gerber & Jones, Sundt, Pinquet) make
each risk's own level evolve and keep risks independent; the common-effect models (Yeo & Valdez
2006, Wen, Wu & Zhou 2009, §8) have one permanent common effect, not one per period that
evolves. Ledolter et al. name the common-trend model as future work (Lee 1991, an Iowa thesis;
not found online). The pieces exist separately in small-area estimation (Rao & Yu 1994) and
econometrics (dynamic factor models); their combination with the blend, GLS weights and
same-period cross-product estimators is new here, as in §8.

### 10a. BLUP with fixed effects and a general target (Step 1)
- Goldberger (1962), *Best linear unbiased prediction in the generalized linear regression
  model*, JASA 57, 369–375. Predict `Y` from `x` with `E x = Xβ`, `E Y = x₀ᵀβ`, `Cov x = K`,
  `Cov(x, Y) = ℓ`: `Ŷ = x₀ᵀβ̂ + ℓᵀK⁻¹(x − Xβ̂)`, `β̂` the GLS estimate. Expanded, its weights are
  Step 1's `d*`. Cressie (1990, *The origins of kriging*, Math. Geol. 22) credits Goldberger
  with this and notes he did not apply it spatially. Used: Step 1's main theorem is
  Goldberger's predictor plus the MSE decomposition `MSE(d) = MSE(d*) + (d − d*)ᵀK(d − d*)`.
- Harville (1976), Ann. Stat. 4(2), 384–395 (§8): target `λ₁ᵀα + λ₂ᵀb`, a fixed plus a random
  part, among linear predictors unbiased for every `α`. Exactly Step 1's general target with
  `x₀ = λ₁` and `ℓ = Cov(x, λ₂ᵀb)`. Henderson's mixed-model equations compute the same.
- Universal kriging (Matheron 1969) and kriging with external drift: the same predictor,
  derived with Lagrange multipliers for `Xᵀd = x₀`. External drift = a known covariate column in
  `X` (Step 3b's `Dₜ`). Software notes warn that external drifts can make the system
  ill-conditioned; relevant when `Dₜ` is nearly collinear with the season columns.
- Wen & Wu (2011), Lemma 2.1 (§8): the one-column case `X = μ_X`.
- Kruskal (1968), *When are Gauss–Markov and least squares estimators identical?*, Ann. Math.
  Stat. 39, 70–75 (from memory): OLS = GLS iff the column space of `X` is `K`-invariant. The
  same kind of condition decides when a richer design leaves the BLUP unchanged (Step 2).

### 10b. Seasonality (Steps 1–2)
- **Ledolter, Klugman & Lee (1991)**, *Credibility models with time-varying trend components*,
  ASTIN Bull. 21(1), 73–91 (**read**). US bodily-injury loss/exposure by state, quarterly,
  31 states, 22 quarters. Model per state on the *log* scale: structural time series
  (Harvey) with level, slope and three additive quarterly seasonal factors, noise `σ²/Pₜ`
  (checked on the data: residual variance linear in 1/exposure). Kalman filter per state, then
  the end-of-sample states are shrunk towards a common value with Bühlmann–Straub-type
  `Z = B(B + V)⁻¹` (De Vylder's iterative estimates). States independent; they say a
  cross-correlation structure is possible in theory but "quite difficult to identify ... for
  short time series", and call their shrinkage step heuristic. Seasonal indices were estimated
  per state and averaged per quarter (fourth quarter highest). Also cited: Meyers & Schenker
  (1983), workers' comp loss ratios "vary independently from year to year around a common
  mean", i.e. a common year effect. Used: precedent for estimated seasons in credibility; their
  log/multiplicative choice is the alternative Step 2 must settle; the missing cross-sectional
  correlation is what Step 3 adds.
- *Notiz zu einem saisonalen Kredibilitätsmodell*, Blätter DGVFM (Springer, doi
  10.1007/BF02809439; author and year not shown in the listing): a credibility model with
  seasonal effects in the net premium. Not read; owner could check the DGVFM archive.
- Nothing found on seasonality in ratemaking credibility beyond these; Werner & Modlin
  (*Basic Ratemaking*) treat seasonality by annual aggregation and trend factors (from memory).

### 10c. Evolutionary and state-space credibility (Step 3, time dimension)
- Gerber & Jones (1975), *Credibility formulas of the updating type*, TSA 27 (also in Kahn,
  ed., *Credibility*): recursive (exponential-smoothing) credibility holds iff the covariances
  have a specific form. Sundt (1981, Scand. Act. J.; 1983) generalizes; Jewell (1975) names the
  class "evolutionary"; Kremer (1982) links to exponential smoothing.
- Zehnwirth (1985), *Linear filtering and recursive credibility estimation*, ASTIN Bull.
  15(1), 19–36 (**read**, intro): projection/innovation proof, Kalman-type filters valid
  without normality (linear least squares only). De Jong & Zehnwirth (1983): credibility as a
  Kalman filter. Used: a common AR(1) factor has a state-space form, so the app can compute the
  Step 3 predictor by a Kalman filter instead of inverting `K` over all cells; the Lean
  statement stays the closed form.
- Bühlmann & Gisler (2005): evolutionary models are **chapter 9** ("Evolutionary credibility
  models and recursive calculation", §9.5 Kalman filter), not chapter 10 (table of contents).
- Pinquet, Guillén & Bolancé (2001), ASTIN Bull. 31(2), 337–348; Bolancé, Guillén & Pinquet
  (2003), IME; Pinquet (2020), *Poisson models with dynamic random effects and nonnegative
  credibilities per period*, ASTIN Bull. 50(2), 585–618; Ahn et al. (arXiv 2109.07956). Per-risk
  stationary random effects; the weight on old claims falls with their age. Pinquet (2020): an
  AR(p) autocovariance can give *negative* weights per period unless constrained (nonnegative
  partial autocorrelations suffice; ARFIMA(0,d,0) is safe). Used: expect negative per-month
  weights with an AR(1) common factor too; a likely finding for Step 3, and a display issue for
  the app.
- Chen, Cheung, Choi & Yam (2020), *Evolutionary credibility risk premium*, IME 93, 216–229:
  Bühlmann's evolutionary model with general (e.g. ARMA) dependence, recursive computation.
  Evolutionary hierarchical credibility (ASTIN Bull., 2017). Not read.
- Englund, Gustafsson, Nielsen & Thuring (2009), *Multidimensional credibility with time
  effects*, J. Risk Insur. 76(2), 443–453: age-dependent weights in multivariate credibility,
  Danish commercial lines. Not read.

### 10d. Common factors (Step 3, cross-section)
- Stock & Watson (2002), JASA 97, 1167–1179 and JBES 20, 147–162: approximate dynamic factor
  model `Xᵢₜ = λᵢ(L)fₜ + uᵢₜ`, factors by principal components, consistent for many series.
  Asymptotics need many series and periods; our card count is small, so PCA estimates of `λ`
  are noisy. Used: the model form of Step 3 (`λᵢλⱼΓₜₛ`); §9's Pesaran (2006) and Bai (2009)
  are the panel-econometrics versions.
- Rao & Yu (1994), *Small area estimation by combining time series and cross-sectional data*,
  Can. J. Stat. 22, 511–528: area level `vᵢ` plus area-by-time AR(1) `uᵢₜ`, sampling errors with
  known covariance; EBLUP (R package `sae2`, also a "dynamic" variant without stationarity).
  The AR(1) is *per area*, areas independent. Datta, Lahiri, Maiti & Lu (1999), JASA 94,
  1074–1082: random-walk area effects (hierarchical Bayes). Pfeffermann & Burck (1990), Survey
  Methodology 16; Pfeffermann & Tiller (2006), JASA: state-space SAE with benchmarking. A Census
  working paper (2024, RRS2024-08) finds AR(1), random-walk and Rao–Yu models often beaten in
  short series. Used: Rao–Yu's per-unit AR(1) is the Pinquet-type alternative to a common
  factor (a `diag` block in time per card); worth a switch value "per-card AR(1)" if the
  student finds the common factor too strong.

### 10e. Regression credibility and random coefficients (Step 3b)
- Hachemeister (1975), Bühlmann & Gisler (1997): §7, §7a. In the repo,
  `CoreVector.hachemeister_bestZ` takes any design `Yⱼ` (`T × P`) and any noise `Φ ≻ 0` over
  cohorts × periods. With `Yⱼ = [1, Dₜ]` the random line `(μⱼ, λⱼ)` with covariance `L` is
  Step 3b's random effects, and `CoreVector.blupW_optimal_dotProduct` with `a = (1, D_{T+1})`
  gives the best predictor of `μⱼ + λⱼD_{T+1}`. So Step 3b's "known signal, unknown
  sensitivities" with correlated cards is already proved, for a `Φ` that contains the shock
  terms. What it does not cover: (i) a persistent latent factor in `Φ` that also enters the
  target (needs Step 1's general `ℓ`), (ii) season columns common to all cards.
- Swamy (1970), *Efficient inference in a random coefficient regression model*,
  Econometrica 38(2), 311–323: the same model in econometrics, GLS for the mean coefficient,
  unbiased moment estimator of `Cov(βᵢ)` (may be non-PSD, as Ledolter et al. note for `B̂`).
  Used: the estimation step of Step 5 for `cov(λᵢ, λⱼ)`.
- Public demand signal (Sweden): Trafikanalys, *Luftfart* (official, annual; monthly series
  on trafa.se/luftfart), Transportstyrelsen monthly flight statistics (not official
  statistics), Swedavia monthly passengers per airport, Eurostat `avia_pa` (monthly, about four
  months' lag). Note the lag: `Dₜ` for recent months arrives late, like reporting delay.

### 10f. Panels with entry and exit (Q5)
- Frees, Young & Luo (1999), IME 24, 229–247; Frees, Young & Luo (2001), NAAJ 5(4), 24–42
  (case studies); Frees (2004), *Longitudinal and Panel Data*, CUP: unbalanced panels are
  handled by the mixed model directly (each unit its own `Tᵢ`), as our `Unequal` (`obs j`).
  Exited units stay in the data: their past cells inform the collective mean, the season,
  the estimates of `K` (same-month cross products) and, through `K`, the other units'
  predictors; they just get no target. Under a likelihood, exit that depends only on the
  observed past (missing at random) is ignorable; Frees ch. 7 and Raknerud (2002, Statistics
  Norway DP 330) treat non-ignorable exit. Our layer is distribution-free and treats `obs j`
  as fixed, so its guarantees (unbiasedness, MSE) need exit independent of the claims. If a
  card is withdrawn *because* it ran badly, its data are still used, but the exit time acts
  like an optional stopping time and the cell means can be biased; the guarantees are then
  approximate. State it as an assumption, not a theorem. Left to the student, with a test in
  the app world (exit driven by results).

### 10g. Edits to `notes/card-data.md` (applied 2026-11-20)
1. Step 0: Bühlmann & Gisler ch. 9 (not 10) for evolutionary credibility.
2. Step 1: name the main theorem as Goldberger's/Harville's predictor (target
   `x₀ᵀβ + random part`); the formula for `d*` is theirs, the MSE identity and the corollaries
   are ours to prove.
3. Step 2, "Expected: the season drops out": the BLUP never depends on `β`, but the *weights*
   with a seasonal design differ from those with one mean unless the one-mean `d*` already
   satisfies the month-wise constraints `Σ_{cells in month m} dᵢ = 1`. Restate the expected
   result as a Kruskal-type condition: the two predictors coincide iff `Xᵀd*₁ = x₀`; sufficient
   if all cards are observed in whole years and `K` and `ℓ` are invariant under shifting the
   calendar. That is rare: the noise `sᵢ²/wᵢₜ` changes with seasonal volume, and an AR(1)
   factor favours recent months. So expect the season to change the weights in general, and
   the counterexample to be easy. Also: Ledolter et al. use a multiplicative
   season on the log scale; the additive-on-rate form is the linear one, so say Lean takes the
   additive form and the log scale is an app option.
4. Step 3: add "expected finding: per-month weights can be negative with an AR(1) `Γ`" (Pinquet
   2020), and that the predictor has a Kalman-filter form for the app (Zehnwirth 1985). Consider
   a per-card AR(1) (Rao–Yu, Pinquet) as a further value of the "latent factor over time"
   switch: it is `Γ` per card instead of `λλᵀ ⊗ Γ`.
5. Step 3b: replace "First check whether that already covers it" by: covered by
   `CoreVector.hachemeister_bestZ` + `blupW_optimal_dotProduct` with `Yⱼ = [1, Dₜ]` and
   `a = (1, D_{T+1})`, for any noise `Φ`; new are only the common season columns and a latent
   factor that also enters the target (both via Step 1). Swamy (1970) for the estimator of
   `cov(λᵢ, λⱼ)`.
6. Step 5 / Q5: exited cards keep all their past cells in the fit (they inform the mean,
   season, `K̂` and, through `K`, the other cards). The exact guarantees assume the exit time
   is independent of the claims; results-driven exit makes them approximate (Frees 2004).
   App world: an option for exit driven by results, to measure the effect.
7. Literature status line: "credibility with a common AR(1) factor: not found; seasonal
   credibility: Ledolter, Klugman & Lee (1991), independent groups, heuristic shrinkage".

### 10h. Estimating the factor model (card-data Steps 4–5, 2026-11-20)
For the table of `Credibility/Factor.lean`,
`cov(Xᵢₜ, Xⱼₛ) = λᵢλⱼΓₜₛ + δₜₛCᵢⱼ + δₜₛδᵢⱼsᵢ²/wᵢₜ + τ²δᵢⱼ` (+ `δᵢⱼGᵢ,ₜₛ` per-card dynamics),
`Γ` AR(1) `γφ^|t−s|` or a block per regime, cards entering and leaving, monthly rates, and no
hand-set hyperparameters (`studies/PLAN.md` §1). Web search (abstracts, listings, package
manuals) on 2026-11-20; nothing read in full. "From memory" marks what was not re-checked.
(Numbering: the request said "Step 4"; in `notes/card-data.md` estimation is Step 5, and
Step 4 is "when does the factor cancel"; the normalisation result below serves both.)

**Dynamic factor models (econometrics).**
- Stock & Watson (2002, JASA 97; JBES 20): principal components on a balanced panel; for missing
  cells an EM that alternates PCA and filling in. Consistency needs many series *and* many
  periods. Normalisation `ΛᵀΛ/N = I` (from memory). Used: only as a cross-check; with a
  handful of cards the factor path is not consistently estimable (fixed `J`), but its
  *covariance parameters* are as `T` grows, and that is all the predictor needs.
- Bai & Ng (2002), *Determining the number of factors in approximate factor models*,
  Econometrica 70(1), 191–221: information criteria for the number of factors, large `N` and
  `T`; reported to overestimate in small samples. Bai (2003), Econometrica 71 (from memory):
  inferential theory for PCA factors. Used: the student's "one factor or several" question;
  with few cards prefer the lag-moment checks below.
- Forni, Hallin, Lippi & Reichlin (2000, REStat) generalized dynamic factor model and Doz,
  Giannone & Reichlin (2011, J. Econometrics; 2012, REStat): PCA first, then a Kalman
  smoother; Gaussian quasi-ML is consistent under misspecification and non-normality for
  large `N` (from memory; not found in this search). Used: the two-step idea (moments, then
  filter) for the app.
- Bańbura & Modugno (2014), *Maximum likelihood estimation of factor models on datasets with
  arbitrary pattern of missing data*, J. Appl. Econometrics 29(1), 133–160 (ECB WP 1189,
  2010): Watson & Engle's (1983) EM with a Kalman smoother in the E-step and two regressions in
  the M-step, any missing pattern, serially correlated idiosyncratic parts (= our per-card
  `Gᵢ`). R package `dfms` ("BM" option). Used: the app's likelihood-based fit for an
  unbalanced card panel (cards entering and leaving = missing cells).
- Lam, Yao & Bathia (2011, Biometrika per the arXiv listing, arXiv 1004.2138) and Lam & Yao
  (2012), Ann. Stat. 40(2): the loading space from the **lagged** autocovariance matrices
  `Σ_h, h ≥ 1` only, because idiosyncratic noise that is white in time does not enter them;
  the number of factors from ratios of their singular values. A 2026 preprint
  (arXiv 2610.00766) adds the lag-0 covariance back. Used: the same idea answers our lag-0
  confounding (below): lagged cross-moments contain no `C`, no `s²/w`, and for `i ≠ j` no
  `τ²` and no `Gᵢ`.
- Identification and normalisation. Bai & Wang (2015, JBES; Columbia discussion paper):
  identification of dynamic factor models with lower-triangular loadings (positive diagonal)
  or unit factor-innovation variance; treating a dynamic model as static needs more
  restrictions than necessary. A scalar normalisation (arXiv 2412.01367) identifies loadings
  and factor up to one common constant. Classical factor analysis (Anderson & Rubin 1956,
  from memory): one factor is identified from the off-diagonal covariances when at least three
  loadings are non-zero; fixes `Var f = 1`. Used: normalisation choice below.
- Short panels: Fortin, Gagliardini & Scaillet (arXiv 2306.14004), large `N`, fixed `T`,
  pseudo-ML without Gaussianity. Opposite of our case (few cards, many months).
- Fasen-Hartmann & Mayer (arXiv 2002.09426): the Whittle estimator is consistent and
  asymptotically normal for stationary state-space models with finite second moments; its
  limit covariance differs from the Gaussian one. Used: Gaussian likelihood / Whittle is a
  distribution-free *estimating equation* (consistent), not an assumption on the data; the
  standard errors must not be the Gaussian ones.

**Variance components with time correlation.**
- Henderson (1953) method III: equate quadratic forms (sums of squares) to their expectations
  and solve the linear system; unbiased, no optimality for unbalanced data (Searle). Rao
  (1970, JASA; 1971, J. Multivar. Anal. 1, 257–275; 1972) MINQUE: for `Cov = Σₖ θₖVₖ` the
  minimum-norm unbiased invariant quadratic estimators; one MINQUE iteration from a prior
  guess, iterated it is REML (Patterson & Thompson 1971, from memory). LaMotte (1973, from
  memory): unbiased and non-negative are generally incompatible. Used: given `φ` (or a block
  shape) our table is **linear** in the remaining parameters, so this is exactly the route to
  unbiased estimators; the repo's `Expectation.UnbiasedCov` is the Henderson-III criterion and
  `Shock.CHat`, `s2Hat`, `tauHat` are instances.
- Swamy (1970), Econometrica 38, 311–323: unbiased estimator of the coefficient covariance;
  may be non-PSD in finite samples, Swamy sets it to zero then (Poi, Stata J.; Monash WP).
  Used: the same fix-up for `γλλᵀ`, `C` (or damping, `OffDiagonal.lean`), which breaks
  unbiasedness: report the raw estimate as the unbiased one, the truncated one as the fit.
- Rao & Yu (1994), Can. J. Stat. 22: area effect + AR(1) per area + known sampling variance;
  they give a method-of-moments estimator for the variances and `ρ` (Rao 2003, *Small Area
  Estimation*, §10.9, not read); `sae2` uses ML/REML with `ρ` estimated (default start
  `0.9`). Datta, Lahiri, Maiti & Lu (1999), JASA 94, 1074–1082: hierarchical Bayes (Gibbs) for
  state unemployment rates, random-walk version. Used: Rao–Yu's MoM is the per-card (`Gᵢ`)
  half of our problem; their experience (Census RRS2024-08) that `ρ` is poorly determined in
  short series carries over.
- Pinquet, Guillén & Bolancé (2001), ASTIN Bull. 31(2): Poisson regression by ML, then the
  autocovariances of the stationary random effects **per lag** by second-order moments; the
  estimated autocorrelations decrease with the lag. Pinquet (2020): nonnegative credibilities
  need constraints on the autocovariance (§10c). Used: the two-stage recipe "unstructured lag
  moments, then fit a decaying shape" is what we propose, and it is actuarial precedent.

**Credibility with common or evolving effects.**
- Gerber & Jones (1975), Sundt (1981, 1983), Jewell (1975): recursive formulas with the
  structural parameters taken as known; no estimation found. Kremer (1983), *A remark on
  parameter-estimation of autoregressive credibility-models*, Blätter DGVFM: the only
  estimation paper found in this line; not read.
- Bühlmann & Gisler (2005): ch. 9 evolutionary models and the Kalman filter, ch. 10
  multidimensional evolutionary models (from memory); structural parameters treated as known
  there as far as recalled; not checked.
- Wen, Wu & Zhou (2009), IME 44: common effect across risks, structural parameters by
  moment estimators (from memory; not checked). Permanent effect, so no lag structure.
- Mehra (1975, *Credibility theory and the Kalman filter*), De Jong & Zehnwirth (1983),
  Zehnwirth (1985): the Kalman filter is the best *linear* predictor without normality.
  Shumway & Stoffer (1982), *An approach to time series smoothing and forecasting using the
  EM algorithm*, J. Time Ser. Anal. 3(4), 253–264: EM with Kalman smoothing, missing
  observations. Used: with Gaussian working likelihood these give Gaussian quasi-ML: a
  consistent, hyperparameter-free fit (for the app), not a moment-unbiased one. MARSS (R)
  documents the EM.

**Identification (our model; worked out here from the table, no source has this exact model).**
Write `Σ_h(i, j)` for the covariance of cards `i, j` at months `t, t + h`.
1. *Lag ≥ 1, `i ≠ j`:* `Σ_h(i, j) = λᵢλⱼΓ_{t,t+h}`. No `C`, no `s²/w`, no `τ²`, no `Gᵢ`.
2. *Lag ≥ 1, `i = j`:* `λᵢ²Γ_{t,t+h} + τ² + Gᵢ(h)`.
3. *Lag 0:* `λᵢλⱼΓₜₜ + Cᵢⱼ + δᵢⱼ(sᵢ²/wᵢₜ + τ² + Gᵢ(0))`.
- **Q: do lagged covariances identify `λ` and `Γ` once `C` is month-independent?** Yes, up to
  the scale below, under conditions: (a) AR(1): `Σ₂/Σ₁ = φ` for any pair with `λᵢλⱼ ≠ 0`,
  then `γλᵢλⱼ = Σ₁(i, j)/φ` (needs `φ ≠ 0`), then `Cᵢⱼ = Σ₀(i, j) − γλᵢλⱼ`. (b) Individual
  loadings need **three** cards with non-zero loadings (`λᵢ² = Σ(i,j)Σ(i,k)/Σ(j,k)`,
  Anderson–Rubin); with two cards only `λ₁λ₂` is identified from cross-moments and `λᵢ²` must
  come from (2), which `τ²` and `Gᵢ` confound. (c) With a stationary `Γ` (`Γₜₜ = γ`), `C` and
  `γλλᵀ` are confounded at lag 0 *only*; a block `Γ` with different regime variances
  separates them at lag 0 as well.
- **But the predictor does not need the split.** `K` uses lag 0 only through
  `C + γλλᵀ` (plus the diagonal noise), and `ℓ`, `v` use only lags `≥ 1` (past × future
  months). So with a stationary `Γ` the BLUP depends on `(C + γλλᵀ, (λλᵀΓ(h))_{h ≥ 1}, s², τ²)`;
  the confounding is harmless. The factor structure matters for *extrapolation*: the
  12-month target needs `Γ(h)` at lags longer than any pair of months observed together, so a
  parametric `Γ` (AR(1), block) is required there, and the rank-one form `λλᵀ` reduces noise.
- **Scale shared between `λ` and `γ`:** `(cλ, Γ/c²)` gives the same table, and `λ ↦ −λ` too.
  Sources fix `Var f = 1` (factor analysis), `ΛᵀΛ/N = I` (PCA), or one loading `= 1` /
  lower-triangular (Bai & Wang). Recommendation: **exposure-weighted mean loading `= 1`**
  (`Σᵢ wᵢλᵢ = Σᵢ wᵢ`), so `γ` is the portfolio's factor variance, equal loadings is
  `λ = 1`, and `λᵢ` reads as "card `i` moves `λᵢ` times the portfolio". Statement to prove:
  `Factor.obsCov`, `K`, `ell`, `var` and hence `Core.blup` are invariant under
  `(λ, Γ) ↦ (cλ, c⁻²Γ)`, `c ≠ 0` (trivial; it makes the normalisation a presentation choice).
- **`φ` against a per-card AR(1):** separable. Cross-card lagged moments (1) contain the common
  factor only; a per-card `Gᵢ` shows up only on the diagonal (2). So "common factor or only
  per-card dynamics" is the question "are the lagged cross-moments zero?", testable with two
  cards. Both together: `Gᵢ(h) = Σ_h(i, i) − τ² − λᵢ²Γ(h)`, with `λᵢ²Γ(h)` from three cards;
  with `Gᵢ` AR(1) at `ψᵢ`, `τ²` is the long-lag limit of (2) (needs `φ, ψᵢ < 1` and many
  lags; weak in practice). `τ²` itself is `Γ` with `φ = 1` restricted to the diagonal.
- **How many months and cards:** cards: `J ≥ 2` for the common/per-card test, `J ≥ 3` for
  individual loadings; more cards do not make the factor path consistent (fixed `J`), only
  the parameters sharper. Months: AR(1) by lag ratios has the usual small-sample bias
  `E φ̂ − φ ≈ −(1 + 3φ)/T` (Kendall/Marriott–Pope, from memory, for a demeaned series), so
  `T = 60`, `φ = 0.9`: about `−0.06`, and sd about `√((1 − φ²)/T) ≈ 0.06`; with an estimated
  monthly season (12 means) a 5-year window is the practical minimum, and a pandemic break
  (block `Γ`) spends one regime's months on its own variance. This is the student's
  simulation question; the app world can answer it.

**Estimating φ in short series (app, 2026-11-21).** Web search (abstracts); nothing read in full.
- Andrews (1993), *Exactly median-unbiased estimation of first order autoregressive/unit root
  models*, Econometrica 61(1), 139–165: median-unbiased AR(1) by inverting the median of the LS
  estimator, by simulation, under i.i.d. normal errors. Sørbye, Nicolau & Rue (2022), Stat.
  Inference Stoch. Process. (arXiv 2010.05870): model-based bias correction for AR(1)/AR(2)
  with 10–50 points. Krone, Albers & Timmerman (2017, PMC5227053): short-series AR(1) estimators
  compared; exact ML usually best. Not used yet: both corrections need a distribution (optional
  layer) and simulation in every fit.
- Used: Gaussian quasi-likelihood (Kalman filter) for an AR(1) observed with noise, as an
  estimating equation (consistent for second-moment parameters under any distribution): the
  app's φ̂ from an external index (`phiIndex`), better than lag-ratio moments when the index is
  noisy (the noise dilutes the low-lag autocorrelations).
- Nonnegative MINQUE: Hartung (1981), *Nonnegative minimum biased invariant estimation in
  variance component models*, Ann. Statist. 9(2), 278–292 (minimum over a cone of PSD forms;
  minimum-norm among minimum-bias); Pukelsheim (1981, Math. Operationsforsch. Statist.): the
  minimum-bias requirement is a projection in parameter space; LaMotte (1973) and Pukelsheim
  (1981, Ann. Statist.): unbiased nonnegative estimators do not exist in general. Used: the
  app's `constrainPSD`, the projection of the unbiased MINQUE onto {γλλᵀ ⪰ 0, C ⪰ 0, s² ≥ 0} in
  the MINQUE metric (matrix cones instead of one sign per component). Its error bound is the
  standard obtuse-angle property of the projection onto a closed convex set (Mathlib's
  `norm_eq_iInf_iff_real_inner_le_zero` in an inner product space); `ConeProjection.lean` states
  it in the matrix metric `vᵀHv` with `H ⪰ 0` and proves it directly.

**Public travel demand signals (Step 3b)**, adding to §10e: Tillväxtverket/SCB accommodation
statistics (`NV1701`, PxWeb), monthly guest nights since 1978 by type and guest residence,
preliminary figures revised until the annual release, "read with caution" from March 2020.
It measures travel *into and within* Sweden, so for outbound travel insurance Swedavia's
international passengers (§10e) remain the closer signal. Eurostat `tour_occ_nim` and card
spending abroad (Riksbank/SCB) not verified.

**Recommended estimation plan (Step 5 of `notes/card-data.md`).**
*Unbiased (Lean, via `Expectation.UnbiasedCov` and `integral_quad_of_cov`):*
1. **Lagged cross-moments of year-on-year differences.** For `i ≠ j`, `h ≥ 1`, cells in the
   overlap `obs i ∩ (obs j − h)`: `Δᵢₜ = Xᵢₜ − Xᵢ,ₜ₋₁₂` removes the card mean and any
   calendar-month season exactly; `E[ΔᵢₜΔⱼ,ₜ₊ₕ] = λᵢλⱼ(2Γ(h) − Γ(h−12) − Γ(h+12))` plus `C`
   terms only at `h = 12` (months coincide); no `τ²`, `s²/w` or `Gᵢ`. Unbiased for that combination for *every* `β`. Needs the
   generalisation of `Ecov` from one mean `μ` to means `Dβ` (an estimator is unbiased for all
   `β` iff its quadratic form annihilates `D`): a small `Expectation` lemma, then each
   estimator is one `UnbiasedCov` proof.
2. **Given `φ` (or a block shape), Henderson III / MINQUE in the linear parameters**
   `A = γλλᵀ` (relaxed to any symmetric `A`), `C`, `s²`, `τ²`: the table is
   `Σ Aᵢⱼ(Eᵢⱼ ⊗ R_φ) + Σ Cᵢⱼ(Eᵢⱼ ⊗ I) + diag(s²/w) + τ²(I ⊗ 11ᵀ)`. Generalizes
   `Shock.CHat`/`s2Hat`/`tauHat` (the case `A = 0`).
3. **Shock estimators under the factor model** (statements to prove, expected findings):
   `E Shock.crossHat = Cᵢⱼ + λᵢλⱼ·Σₜ dₜ-weighted Γ terms` (within-card demeaning removes only
   part of a persistent factor), so `Shock.CHat` is biased for `C` *and* for `C + γλλᵀ`
   whenever `φ > 0`; and `Shock.tauHat` picks up `(λᵢ − λ̄)²`-weighted factor variance unless
   loadings are equal. Exact bias terms = "what the shock fit costs when a factor is present".
*Only consistent (app):*
4. `φ̂` (ratio of pooled lag-2 and lag-1 cross-moments, or profile over `φ` of the MoM fit of
   2), then `λ̂` from the leading eigenvector of `Â`, normalised to mean loading `1`;
   truncation of non-PSD `Â`, `Ĉ` (Swamy) or damping (`OffDiagonal`).
5. Gaussian quasi-ML by Kalman filter + EM (Shumway & Stoffer; Bańbura & Modugno for missing
   cells), started from 4: consistent without normality, no hyperparameters; sandwich, not
   Gaussian, standard errors. Also gives the Kalman form of the predictor (§10c).
6. Feasible GLS for the season `β̂` with `K̂` (Step 1), as before.
*Identification statements (prove or refute in Lean):*
- (I1) Scale invariance: `(λ, Γ) ↦ (cλ, c⁻²Γ)` leaves `obsCov` and `Core.blup` unchanged.
- (I2) Lag-0 sufficiency: with `Γₜₜ` constant, `K`, `ell`, `var` depend on `C` and `γλλᵀ`
  only through `C + γλλᵀ`: two parameter sets with equal sums give the same BLUP and MSE.
- (I3) Separation at lag ≥ 1: for `i ≠ j`, `t ≠ s`, `obsCovG` does not depend on `C`, `s²`,
  `τ²`, `G`; so the common factor and per-card dynamics are distinguishable (two models with
  `λλᵀΓ ≠ λ'λ'ᵀΓ'` off the diagonal give different tables).
- (I4) Rank one from three cards: if `λⱼ, λₖ ≠ 0` then `λᵢ²Γ(h) = Σ_h(i,j)Σ_h(i,k)/Σ_h(j,k)`;
  counterexample for two cards: two parameter sets (trading `λ₁²` against `G₁` or `τ²`) with
  the same table.
- (I5) AR(1) given its cross-moments: `φ ≠ 0` and `λᵢλⱼγ ≠ 0` determine `φ`, `γλᵢλⱼ` and then
  `Cᵢⱼ`; `φ = 0` refutes separability (factor = shock with `C + γλλᵀ`, `obsCov_eq_shock`
  pattern).
- *Status (2026-11-21):* I1–I5 and plan item 1 proved in `Credibility/FactorEstimation.lean`
  (`Model.UnbiasedMean` in `Expectation.lean`); item 3 for `Shock.crossHat` (Finding 26:
  `C + (1 - φ)γλλᵀ` with two months) and the between-cohort spread
  (`Factor.between_factor_unbiased`: `+Σⱼxⱼ(λⱼ - λ̄)²αᵀΓα` with equal weights); item 3 in full
  (2026-11-21: `Factor.CdiagHat_factor_unbiased`, `s2Hat_factor_unbiased`,
  `tauHat_factor_unbiased`); item 2 (2026-11-21: `Model.henderson_unbiased`,
  `Model.minque_unbiased`, `Factor.henderson_factor_unbiased`: unbiased whenever the forms
  annihilate the design and the system is nonsingular; which forms is left to the app; `H` can
  be nonsingular iff the basis tables are independent, `Model.exists_hendersonMat_det_ne_zero_iff`,
  with constant volumes and `Γ₀ = I` as the singular cases, and per-card `Gⱼ = gⱼG₀` as one
  more basis table, `Factor.henderson_factorG_unbiased`; MINQUE: nonsingular iff the `RVₖR` are
  independent, `Model.minque_det_ne_zero_iff` (Rao 1971; Searle, Casella & McCulloch 1992,
  ch. 11, from memory); under card-specific means `τ²` drops out, Finding 27).

### 10h2. Relativities and joint frequency × severity (card-data Steps 4, 6; 2026-11-21)
From memory, not re-checked online.
- Kruskal (1968), *When are Gauss–Markov and least squares estimators identical?*, Ann. Math.
  Stat. 39: GLS = OLS iff the column space of the design is invariant under the covariance.
  Zellner (1962) (§9): SUR with identical regressors is equation-by-equation OLS whatever the
  cross-equation covariance. Used for Finding 32 (`CoreVector.blupW_kronecker`): the Kronecker
  case is the credibility analogue.
- Common factors cancel from within-period contrasts: the interactive-effects literature
  (Pesaran 2006, Bai 2009, §9) removes them by cross-sectional averages only when loadings are
  homogeneous; the difference-in-differences logic. Used for Step 4: the exact remainder `gᵀΓg`
  is the new piece (`Factor.quadTab_eq`).

### 10i. Comparing fits on data (card-data Step 7b, 2026-11-21)
Web search (abstracts and listings); nothing read in full.
- Tashman (2000), *Out-of-sample tests of forecasting accuracy: an analysis and review*,
  IJF 16(4), 437–450: rolling-origin evaluation with recalibration at each origin and several
  test periods is more reliable than one fixed origin. Used: the protocol of Step 7b.
- Diebold & Mariano (1995, JBES; from memory) and Harvey, Leybourne & Newbold (1997, IJF):
  test equal accuracy from the loss differential; for `h`-step forecasts the differentials
  are serially correlated, so a HAC variance with lag `h − 1`, the HLN finite-sample factor
  and `t(T−1)` critical values (statsmodels `diebold_mariano_test`). Harvey, Leybourne &
  Whitehouse (2017, IJF 33(4)): the long-run variance can be negative in small samples at
  multi-step horizons; Coroneo & Iacone's weighted-periodogram version sizes best. Used: paired
  comparison with lag 11 for 12-month targets at monthly origins. Seen in the app (2026-11-21, `dmSize`):
  on loss differentials with the 11-month overlap and mean 0, DM–HLN at 5% rejects in 25% at 25
  origins, 17% at 49, 10% at 97; the weighted periodogram (`m = ⌊n^(1/3)⌋`, `t(2m)`) is no
  better at these sizes. With 12-month targets the effective sample is about `n/12` years, so
  both are shown with their false-alarm rate next to the power (Coroneo & Iacone 2020, JAE,
  from memory: `√n·d̄/σ̂_WPE` against `t(2m)`).
- Bergmeir, Hyndman & Koo (2018), *A note on the validity of cross-validation for evaluating
  autoregressive time series prediction*, CSDA 120, 70–83: K-fold CV is valid for purely
  autoregressive models with uncorrelated errors, fails when errors are correlated
  (misspecification). Used: why not K-fold here (a common factor correlates held-out and
  training months).
- Gneiting (2011), *Making and evaluating point forecasts*, JASA 106 (from memory): squared
  error is consistent for the mean. Used: the score.
- In this repo: leave-one-year-out CV for tuning (`studies/LOG.md` S14, too noisy);
  jackknife MSEP of one fit (Jiang, Lahiri & Wan 2002; S19–S23).

### 10j. Bias of weights estimated from the same data (Finding 35, 2026-11-22)
- Hamman et al. (2018), *Bias in meta-analyses using Hedges' d* (abstract only, ECU ScholarShip
  10342/8371; journal not checked): inverse-variance weighting is biased because the
  estimated effect and its weight are correlated; sample-size weights are nearly unbiased.
  Used: the mechanism of Finding 35; exposure weights (BS) play the role of sample-size weights.
- Doncaster et al. (2017), Methods in Ecology and Evolution (Southampton eprint 416153; title not
  checked): weight by an adjusted (pooled)
  variance. Used: the pooled-`σ̂²` remedy, which removes the bias in the app (Finding 35).
- Wang & Fuller (2003), *The MSE of small area predictors constructed with estimated area
  variances*, JASA 98, 716–723 (abstract): EBLUP with each area's own direct variance; MSE term
  for the variance error. Not yet used: their setting has a bias channel only under skew; check
  whether they treat it.
- Benchmarking (§ above: Pfeffermann & Barnard 1991; Wang, Fuller & Qu 2008): balance fixes the
  portfolio level exactly (Finding 35 (b)), not region-level bias.


### 10k. Noise shape from moments (PLAN "Noise shape" step 1, 2026-11-22)
From memory, standard results; not re-read for this step.
- Fisher's k-statistics (Fisher 1929, Proc. LMS 30): unbiased estimators of cumulants from
  products of residuals. Used: `noiseDiagnostics`'s `κ̂ⱼ` is the weighted third-order analogue
  for `X = μ + noise` with variances `σ²/w` and third cumulants `κ/w^q` (exact correction
  `Σₜ cₜ Σₛ (δₜₛ − aₛ)³ wₛ^(−q)`).
- Taylor's power law (Taylor 1961, Nature 189) and the Tweedie variance function `V(μ) = μᵖ`
  (Jørgensen 1997; estimated by profile likelihood in Dunn & Smyth's `tweedie`): log variance
  linear in log mean. Used: the power `p`, but by regression of moments only, no family.
- Sample splitting / cross-fitting (as in Chernozhukov et al. 2018, Econometrics J. 21, double
  ML): estimate the two sides of a product from independent parts of the data. Used: `σ̂²` from
  even years against `μ̂` from odd ones, which removes the same-years bias (the Finding 35 channel,
  §10j) of the naive slope (≈ 2 instead of 0 in the app's skewed world).

### 10l. Recent credibility papers, and higher moments from a variance function (2026-11-22)
Checked to exist; read from abstracts and listings only, not the full texts.
- Morris (2026), *Logistic Credibility with Temporal Decay: Extending Bühlmann–Straub for
  Commercial Lines*, arXiv 2606.08692 (preprint; code at github.com/jakem87/logistic-credibility,
  CAS Schedule P data). The credibility weight is a logistic function of account characteristics
  in place of one `K`, and older years are discounted by an EWMA weight λ. All of it is fitted
  jointly by likelihood, and it nests Bühlmann–Straub. Reports a λ that depends on account size.
  Used 2026-11-24 (`studies/runs/ewma-decay.js`, S43–S45): EWMA of own years is a restricted predictor
  (aggregated data, exact excess `Blup.predMse_aggregate_eq_blup_add`), and the best λ falls with
  `s²/wⱼ` against the AR(1) factor (`Factor.lean`), so a size-dependent λ comes out of the
  second-moment model; the BLUP beats EWMA by pooling the common factor across cohorts.
  A likelihood fit belongs in the distribution layer.
- Wen & Liu (2026), *A new credibility estimation of process variance with applications*,
  ASTIN Bull. 56(3), 1036–1065, doi 10.1017/asb.2026.10094. Gives each risk a credibility
  estimate of its own process variance `σ²(θ)`, with and without a known hypothetical mean, by
  constrained linear projection, for premium principles that use the variance. Abstract only (no open copy,
  2026-11-29): affine-optimal estimators of σ²(θ), as S89's ζⱼ; their structural parameters need fourth
  moments too, which S89 finds unstable from aggregate data.
  Our §2.8 `ŝ²` and the `Shock.lean` estimators estimate one variance for the whole portfolio;
  shrinking each region's `σ̂ⱼ²` (the Finding 35 remedy between own and pooled `σ̂²`) is their
  setting. It needs fourth moments (see the variance-function item below).
- Zhao & Poudyal (2026), *Robust quadratic credibility*, Ann. Actuar. Sci. 20(2), 302–332 (online
  2025-12-16, doi 10.1017/S1748499525100201, open access). Adds second-order polynomial terms of
  winsorized losses to the credibility premium, extending semi-linear credibility, for heavy
  tails. Not yet used. It needs moments up to order four of the transformed data, so it lies
  outside the second-moment core. Robustness background next to Künsch (1992) and Gisler &
  Reinhard (1993) in §5.
- Higher moments from two parameters (owner's question, 2026-11-22; from memory, standard).
  In a natural exponential family, or an exponential dispersion model with dispersion `φ` and
  weight `w`, the variance function `V(μ)` fixes every cumulant through the recursion
  `κₙ₊₁ = (φ/w) V(μ) dκₙ/dμ` (Jørgensen 1997, *The Theory of Dispersion Models*). Morris (1982),
  *Natural exponential families with quadratic variance functions*, Ann. Stat. 10, finds exactly
  six families with `V = v₀ + v₁μ + v₂μ²`: normal, Poisson, gamma, binomial, negative binomial
  and generalized hyperbolic secant. Their cumulants are polynomials in `μ`, and Morris (1983,
  Ann. Stat. 11) builds the moment theory from them. Tweedie `V = μᵖ` gives `κ₃ = (φ/w)² p μ^(2p−1)`,
  skewness `p √(φ/w) μ^(p/2−1)` (gamma: `2·CV`; Poisson: `1/√μ`), and `κₙ ∝ w^−(n−1)`, the
  `q = 2` scaling of §10k. Conjugate priors make linear credibility exact in these families
  (Jewell 1974; Diaconis & Ylvisaker 1979), and the Poisson–gamma mixture stays in the six
  (negative binomial). The zero-parameter closure is Gaussian (Isserlis): third and fourth
  moments follow from the covariance. Not yet used. Candidate for a cumulant layer (PLAN Pending).
- Variance of a quadratic form beyond normality (2026-11-22, from memory, standard): with cumulant
  tensors `κ₃`, `κ₄` of the centred cells, `Var(xᵀAx) = 2tr(AΣAΣ) + 4μᵀAΣAμ + 4Σ(Aμ)ᵢAⱼₖκ₃ᵢⱼₖ +
  ΣAᵢⱼAₖₗκ₄ᵢⱼₖₗ`. Independent components: Atiqullah (1962, JRSS B 24); Seber & Lee (2003), Thm 1.6.
  Covariance of two quadratic forms (used in `FitStatistics.lean`, 2026-11-24): polarization of the
  variance, `2 tr(ACBC) + 4 (Am)ᵀC(Bm) + κ₃ terms + ΣAᵢⱼBₖₗκ₄ᵢⱼₖₗ`; the normal case is Searle (1971),
  *Linear Models*, ch. 2; no new derivation.
  Gaussian case: Searle (1971) §2.5; Searle, Casella & McCulloch (1992), App. S. MINQUE variance
  with kurtosis: Rao & Kleffe (1988), ch. 5. Products of forms via cumulants: Bao & Ullah
  (https://eml.berkeley.edu/~webfac/bgraham/secnf/Ullah.pdf). Proposed use: `notes/fourth-moments.md`
  (one lemma for G1, G2, G4 and the `κ̂ⱼ` third-moment pieces), awaiting the owner.
- Heavy tails (owner's question, 2026-11-22; from memory, standard). No variance function gives
  them. A natural exponential family has a moment generating function near 0 for every `θ`
  inside its natural range, so its tails are at most exponential and all its moments are finite.
  Lognormal and Pareto are not in the class, and power tails appear only at the boundary (stable
  laws, infinite mean). A steep `V` (Tweedie `p > 2`, inverse Gaussian `p = 3`; exponential
  variance functions, Bar-Lev & Enis 1986) only makes skewness grow fast in `μ`. The actuarial
  route is a compound Poisson cell `S = Σᵢ₌₁ᴺ Yᵢ`, `N ~ Poisson(λw)`. Then `κₙ(S) = λw E[Yⁿ]`
  (collective risk model; Klugman, Panjer & Willmot, *Loss Models*), so the cell mean keeps the
  `κₙ ∝ w^−(n−1)` scaling. A gamma severity gives back Tweedie with `1 < p < 2`. Two-parameter
  heavy-tailed severities with a moment recursion:
  - Lomax (Pareto II): `E[Yⁿ⁺¹]/E[Yⁿ] = θ(n+1)/(α−n−1)`, finite only for `n < α`;
  - lognormal: `E[Yⁿ⁺¹]/E[Yⁿ] = exp(m + (2n+1)σ²/2)`, all moments finite, subexponential.
  The fourth-moment tools need `α > 4`. For `α ≤ 4` the variance of `ŝ²` is truly infinite, which
  is why winsorizing (Zhao & Poudyal 2026) exists. The tail index is normally estimated from
  individual claims (Hill 1975, Ann. Stat. 3). Out of scope for now (owner, 2026-11-22): only cell
  totals are fitted. Not yet used.

### 10m. Does normality hold asymptotically? (owner's question, 2026-11-24)
- **Noise: yes, with volume.** A cell is a sum of claims, and cumulants of independent pieces add.
  So with `n ∝ w` claims the cell's skewness is `E Y³/(√n (E Y²)^(3/2))` (falls like `1/√n`)
  and its excess kurtosis is `E Y⁴/(n (E Y²)²)` (falls like `1/n`), given finite third and
  fourth claim moments. This is the cumulant form of the central limit theorem; Edgeworth
  expansions refine it (Hall 1992, *The Bootstrap and Edgeworth Expansion*; collective risk model:
  Klugman, Panjer & Willmot, *Loss Models*, as in §10l). Exceptions: claim tails with an infinite
  fourth moment (Lomax `α ≤ 4`); skewness converges only like `1/√claims`; a shared year shock is one
  draw per year, not a sum, and keeps its shape.
- **Levels: no.** The levels' excess kurtosis `γL = κL/τ⁴` belongs to the population of regions.
  Neither volume nor years move it. In law (a) (`Cumulants.bsPrice_of_balanced_cumulants`) its term
  `γL z²/J` has the same order `1/J` as the normal part `2/(J − 1)`, so it never becomes negligible
  relative to it. The noise term `γN z²/(JT)` is smaller by `1/T` even at fixed `γN`.
- Lahiri & Rao (1995), "Robust estimation of mean squared error of small area estimators",
  *JASA* 90(430), 758–766 (doi 10.1080/01621459.1995.10476570): the Prasad–Rao MSE estimator of
  the EBLUP (Fay–Herriot model) is robust to non-normal area (random) effects; the sampling errors
  are kept normal. Checked from abstracts only (the exact moment conditions, finite eighth moments
  as recalled, are not verified). The same split as here: normality is safe for the noise,
  not for the levels. Its MSE estimator is second-order; law (a) is first order but exact in
  `γL`, so the level kurtosis shows up there where Lahiri–Rao's robustness says it cancels at their
  order. Worth a closer read before claiming more. *Read 2026-11-24, see the next item:* that
  guess was wrong. The kurtosis does not cancel inside g₃; it cancels between g₃ and the cross term.
- Chen, Lahiri & Rao, "Mean squared prediction error estimators of EBLUP of a small area mean under
  a semi-parametric Fay–Herriot model", arXiv:2409.16409v2 (2025); published in *Survey Methodology*
  51(1) (Statistics Canada 12-001-X, 2025001, article 00005). *Checked 2026-11-24 against the arXiv v2
  PDF text* (pdftotext). The formulas below are as printed there. The journal PDF sits behind a
  browser check that automated fetches can't pass, so it is unchecked; the owner can compare
  eq. (9) there. The proofs (Appendix) rest on Lemma C.4 of Lahiri & Rao (1995, p. 765). Model `Yᵢ = xᵢ'β + vᵢ + eᵢ`, `vᵢ ~ [0, ψ, κ_v]`,
  `eᵢ ~ [0, Dᵢ, κ_eᵢ]` (κ = excess kurtosis), `Dᵢ` and `κ_eᵢ` known, `E|v|^(8+δ) < ∞`, m → ∞.
  Prasad–Rao moment `ψ̂`: `var ψ̂ = 2m⁻²Σ(ψ + Dⱼ)² + m⁻¹(κ_v ψ² + m⁻¹Σκ_eⱼDⱼ²)`;
  `AMSPE = g₁ + g₂ + g₃ + 2g₄`, `g₃ = D²/(ψ + D)³ · var ψ̂`, cross term
  `g₄ = ψD²/(m(ψ + D)³) · (Dκ_e − ψκ_v)` (0 under normality: Kackar–Harville). Lahiri–Rao (1995),
  per this paper: normal `eᵢ`, moment conditions on `vᵢ`, and the PR `ψ̂`; then the normal-theory MSPE
  estimator stays second-order unbiased. It fails for `κ_e ≠ 0` and for the Fay–Herriot `ψ̂`.
  **Against law (a)** (balanced, `m = J`, `ψ = τ²`, `D = σ²/(wT)`, `z = ψ/(ψ + D)`), relative to `(1 − z)τ²`:
  - `g₃` is law (a)'s quantity (`E B²`, the variance of `ẑ` through the blend). Its normal part
    `(1 − z)/z · 2/m` matches `(1 − 1/J)(1 − z)/z · 2/(J − 1) = (1 − z)/z · 2/J`. Our extra
    `2/(J(T − 1))` is the price of estimating `D` (they know it).
  - Level kurtosis: their `(1 − z)/z · κ_v z²/m` = our `γL z²/J` term. **Matches.**
  - Noise kurtosis: with `D` known they get `(1 − z)/z · γN(1 − z)²/(JT)` (`κ_e = γN/T`, a mean of T
    cells). We get `γN z²/(JT)`. **Different, and consistent:** we estimate `D` from the same cells.
    A heavy-tailed noise draw inflates both `v̂` and `S²`, and `ẑ = 1 − v̂/S²` sees only their ratio.
    The delta method gives `Var ẑ ∝ γN(1 − z)²z²/(JT)` against `γN(1 − z)⁴/(JT)` with `D` known.
  - **The cross term, which law (a) leaves out.** Relative, `2g₄` has the level part `−2z(1 − z)κ_v/m`.
    So the level kurtosis' total first-order effect on the MSPE is `+z(1 − z)γL/J − 2z(1 − z)γL/J =
    −z(1 − z)γL/J`. Heavy-tailed levels *lower* the plug-in MSE at this order. With `D` known, the noise
    kurtosis raises it through `2g₄` (`+2(1 − z)²κ_e/m` relative). This agrees in sign with the app's
    simulations (PLAN: `2E[AB]` −6% under gamma, +0.5% normal). *Proved 2026-11-24*
    (`Cumulants.crossTerm_of_balanced_cumulants`, Finding 38): with `D` estimated, `2E[AB]` relative is
    `−2(1 − 1/J)z(1 − z)(γL + γN/T)/J`; with `D` known (`…_known`) it is their `2g₄` up to `1 − 1/J`.
    The noise part flips sign when `D` is estimated, and the total kurtosis effect (law (a) plus the
    cross term) is `−(1 − 1/J)z(1 − z)(γL + γN/T)/J`. Printed check of the sign: eq. (6) is
    `g₁ + g₂ + g₃ + 2g₄`, with `g₄ = ψDᵢ²/(m(ψ + Dᵢ)³)·[Dᵢκ_eᵢ − ψκ_v]·c`, `c = 1` for PR. So the true
    MSPE's `κ_v` part is `−ψ²D²κ_v/(m(ψ + D)³)`. In the estimator (8) `κ_v` cancels between `2g₃` and
    `2g₄` (the `2g₃` corrects the bias `−g₃` of `g₁(ψ̂)`), which is why (9) needs no `κ̂_v`.
    Eq. (9) as printed: `mspe_N = g₁(ψ̂) + g₂(ψ̂) + 2D²/(m²(ψ̂ + D)³) Σ(ψ̂ + Dⱼ)²`. With
    `var_N(ψ̂_PR) = 2m⁻²Σ(ψ + Dⱼ)²` (their eq. (4)) and `2g₃`, the coefficient should be 4 (Prasad–Rao 1990).
    Likely a typo in arXiv v2. The kurtosis part of (9), `2D²/(m(ψ̂ + D)³)[ψ̂Dκ_e + m⁻¹tr(D²Φ)]`, checks
    out. Simulations (their Table 1, balanced, κ ∈ {0, 3, 6}): the normal-theory PR estimator is right
    for normal `e` whatever `κ_v`, and underestimates by up to 8–10% when `κ_e > 0`. The moment
    condition `E|v|^(8+δ) < ∞`, `0 < δ < 1` (r.3) is this paper's; Lahiri–Rao's own conditions are
    still unread ("certain moment conditions").
- Used: the app's world switch "Noise shape shrinks with volume" (`params.shrink`, gamma shape
  `k·w/500`); `Engine.noiseShape` recovers the fall (J = 8, T = 10, 600 draws: skew 1.16, 0.42,
  0.14 and `γ̂N` 4.0, 0.40, 0.08 at volume 500, 5 000, 50 000).

### 10n. Lean formalizations and recent small-area papers (owner's question, 2026-11-24)
*Lean.* No Lean project on small-area estimation or kriging was found. The nearest is **Stat-Lean**
(github.com/StatLean/Stat-Lean, Apache 2.0, Lean/Mathlib v4.35.0, so older than ours), folder
`StatLean/StatisticalModels/MixedEffects/`. Its four files were read as raw text (2026-11-24). No `sorry`
was seen there, but nothing was built and the files they import were not checked.
- `Marginal.lean`, `covMatrix_lmmLaw`: `Cov Y = Z G Zᵀ + R` for any laws of `b`, `ε` with second moments.
- `BLUP.lean`, `blupRisk_eq_add` and `blupRisk_le`: `risk(A) = risk(A*) + tr((A − A*)V(A − A*)ᵀ)` with
  `A* = G Zᵀ V⁻¹`, for any centred laws. This is our `Blup.lean` optimality in mixed-model form. Also the
  Gaussian conditional mean equals the BLUP (`condMeanMatrix_lmm`, `compProd_lmmJointLaw`).
- `Henderson.lean` (finite matrices only): `pushThrough`, `G Zᵀ(ZGZᵀ + R)⁻¹ = (ZᵀR⁻¹Z + G⁻¹)⁻¹ZᵀR⁻¹`,
  and `hendersonMME`: Henderson's mixed-model equations ⇔ BLUP at the GLS `β̂`.
- Not there: REML or any estimation of variance components (our `Expectation`/`Estimation`/
  `FactorEstimation` go further).
Used: not as a dependency, because the toolchains differ and its measure-based `covMatrix` does not fit
our moment tables (`Core.Target`). **Ported** (2026-11-24, attribution comment, any finite index
types instead of `Fin n`, `X`, `Z` instead of `LMMDesign`): `pushThrough`, `hendersonMME` and the
binomial inverse (`inv_mul_mul_transpose_add`, made public) in `Credibility/Henderson.lean`. They
give the small form of `K_G⁻¹` (`Unequal.KG_inv_eq`, also with errors correlated across groups). They
do not shorten the existing hierarchical proofs: those use a rank-one term along `1` with `c ≥ 0`
(`φ = 0` allowed, where `G = φτ²I` is not invertible) and block-diagonal `K`, both already short.
Added on top: the MME solution is `Core.blup` of each random effect (`Core.hendersonMME_eq_blup`,
Henderson 1963's result in our universal-kriging form) and its group case
(`Unequal.groupEffect_eq_blup`, `groupMean_eq_gls`).
*Gaussian conditioning checked (2026-11-25; `BLUP.lean`, `Marginal.lean` read as raw text).*
`condMeanMatrix_lmm` is one line (`G Zᵀ V⁻¹` as the regression matrix); `compProd_lmmJointLaw`
says the Gaussian joint law disintegrates through Stat-Lean's own `gaussianCondKernel`, with mean
the BLUP at known `β` and covariance `G − GZᵀV⁻¹ZG`. It rests on Stat-Lean's Gaussian library
(`multivariateGaussian`, `Gaussian/Conditioning.lean`, `ForMathlib/BindProd`, on `EuclideanSpace`),
which is not in Mathlib. **It does not shorten `PlugInNormal.lean`**: that proof needs only
"jointly normal and uncorrelated ⇒ independent", which Mathlib already has
(`HasGaussianLaw.indepFun_of_covariance_eval`); the rest is our residual algebra. Not ported.
`blupRisk_eq_add` is our `predMse_eq_blup_add` + `Target.mse_portLin` (distribution-free).
*Done 2026-11-25* (`Credibility/BlupNormal.lean`, `Target.condExp_eq_knownMeanPred_of_normal`,
`Target.knownMeanPred_mse_le_of_normal`). Was: possible later distribution-layer result: under normal noise with known `β`, the
BLUP is `E[Y | x]`, so best among *all* predictors; it would need conditional expectation, which
Mathlib can give from independence of `Y − ℓᵀK⁻¹x` and `x` without porting the kernel. Its Gaussian
conditioning results might shorten `PlugInNormal.lean`. Also seen, not about our topics: StatsMLlib,
AI4SLT (arXiv 2602.02285), FormalSLT.

*Papers (arXiv, from the owner's search; the descriptions below are the owner's summaries. The first three were read on 2026-11-25: see §10p, which supersedes these items):*
- Maranzano, Mattera & Sugasawa (2026-08), spatially clustered Fay–Herriot: contiguous regions found
  from the data, each with its own coefficients and random-effect variance, i.e. its own collective mean
  and `τ²`. **Best fit.** It is the 2-D form of `KMeansBridge.lean` (Finding 14: optimal pooled cohorts
  are intervals), with a variance per group added. Read first; app candidate (PLAN, Pending).
- Reluga, Salvati, Tzavidis, van der Laan et al. (2026-10), *Small area learning*: any ML predictor as
  the synthetic part and a residual correction with a bias–variance trade-off. The size of the
  correction is a credibility factor, so eq. (7)/`bestZ` should give the optimal one from second moments
  alone. Check whether they derive it or only tune it.
- J.N.K. Rao & J.S. Rao (2026-11), *Inferential issues in model-based SAE*: review since 2015 (robust and
  semi-parametric area-level models, outlier-robust unit level, EBLUP vs EB vs HB). Use it to find gaps
  next to Lahiri & Rao (1995) and Chen, Lahiri & Rao (§10m).
- Bhadra & Polson (2026-06), horseshoe prior for spatial SAE: heavy-tailed shrinkage, posterior
  contraction. Distribution layer only (a full prior); a note next to robust credibility (Künsch 1992,
  Gisler & Reinhard 1993, Zhao & Poudyal 2026, §10l), not a new direction.
- Not pursued: partial Fay–Herriot with PLS (Schirripa Spagnolo, Salvati & Fabrizi; for many correlated
  covariates, which our models do not have yet), differential privacy (Das & Drechsler), and
  variance-inflated Fay–Herriot for non-probability samples. Unconfirmed: "Double-robust SAE", JASA (2026 DOI).

### 10o. The variance-component estimator and the mean model (owner's pointers, 2026-11-24)
- Datta & Lahiri (2000), "A unified measure of uncertainty of estimated best linear unbiased
  predictors in small area estimation problems", *Statistica Sinica* 10, 613–627. *Read in full
  (PDF text) 2026-11-24.* General mixed linear **normal** model; ψ̂ by ML or REML.
  - MSE = g₁ + g₂ + g₃ + o(m⁻¹), the same for ML and REML (their (5)). The MSE estimator is
    `g₁(ψ̂) + g₂(ψ̂) + 2g₃(ψ̂) − b_ψ̂(ψ̂)·∇g₁(ψ̂)` (§5). REML's bias is o(m⁻¹), so the last term drops.
    ML's bias in Fay–Herriot is negative, so Prasad–Rao's form underestimates with ML.
  - Fay–Herriot, ML/REML: `g₃ = 2Dᵢ²(A + Dᵢ)⁻³ [Σᵤ(A + Dᵤ)⁻²]⁻¹`, a harmonic mean of `(A + Dᵤ)²`.
    The ANOVA (Prasad–Rao) estimator gives `2Dᵢ²(A + Dᵢ)⁻³ Σᵤ(A + Dᵤ)²/m²`, an arithmetic mean (Remark 2).
    They are equal when balanced and grow apart with spread volumes. Their simulation (m = 30,
    x = 1, `Dᵢ` from 0.1 to 4) shows REML's EBLUP MSE well below ANOVA's for small `Dᵢ`
    (9.3 vs 12.3, ×100). The Prasad–Rao MSE estimate there overestimates by up to 144%.
  - **For us.** Law (a) is exact only balanced, where the estimators agree. The app applies it region
    by region on unbalanced data, a heuristic: there the price depends on how `τ̂²` is estimated. BS's
    `τ̂²` and thesis eq. (39) are exposure-weighted ANOVA-type moment equations, between the two
    extremes. A precision-weighted moment equation (Fay–Herriot's `Σ(μ̂ⱼ − μ̂)²/(τ² + vⱼ) = J − 1`,
    distribution-free, no likelihood) should get most of REML's gain with spread volumes. That is a
    candidate for the `τ̂²` step (PLAN G1), to test in the app. Chen–Lahiri–Rao (§10m) warn that the
    FH estimator's MSPE needs the level kurtosis `κ_v`, while the ANOVA form does not.
    *Tested 2026-11-30 (S100, `runs/fh-tau.js`):* better with few large cohorts (z ≥ 0.6), worse with many small
    ones and spread volumes (estimated vⱼ inside 1/(τ² + v̂ⱼ) push τ̂² up); eq. (39) stays the default, FH is
    `fitVC(data, { tau: 'fh' })`.
- Jiang, Nguyen & Rao (2011), "Best predictive small area estimation", *JASA* 106(494), 732–745,
  doi 10.1198/jasa.2011.tm10221. *Not read*: paywalled. The NSF PAR copy found
  (par.nsf.gov/servlets/purl/10095079) is a different paper (Sun, Jiang, Nguyen & Luan 2018, BLAP).
  From the abstract: estimate the fixed effects (our collective mean `μ̂`) and `A` by minimising an
  estimate of the MSPE itself (best predictive estimator, BPE), giving the observed best predictor
  (OBP). It beats the EBLUP when the mean model is misspecified and matches it with many areas when
  the model is right. Follow-up: Jiang, Nguyen & Rao (2015), *Survey Methodology* 41(1), 37–55 (unit
  level, misspecified mean and variance).
  - **For us** (to verify against the full text): with `x = 1`, OBP replaces the GLS weights
    `bⱼ ∝ zⱼ` by weights that favour the regions whose prediction leans most on the mean (from memory:
    `∝ (1 − zⱼ)²`). That would break exposure balance (§2.9), the thesis' reason for `b ∝ z`. Relevant
    when the levels are not exchangeable, e.g. a level trend with volume (Finding 14's k-means world).
    The owner can supply the PDF; check the BPE formula, the criterion (design-based MSPE,
    conditional on θ) and the OBP MSPE estimator. *Formula and criterion settled 2026-11-25 from Zhang &
    Jiang (2025), §10p: weights `∝ (1 − zⱼ)²`, criterion = SURE of the conditional MSE.*

### 10p. Three recent small-area papers, read (2026-11-25)
Read from arXiv (HTML or PDF text). Where only a tool summary of a passage was seen, it says so.
- **Maranzano, Mattera & Sugasawa (2026)**, "Small area estimation under spatial regimes: spatially
  clustered Fay–Herriot models for agricultural indicators", arXiv:2608.13638 (v1, 2026-08-13).
  - *Model.* Fay–Herriot with known sampling variances `Dᵢ`. Cluster `k` has its own coefficients `θ_k`
    (intercept included) and its own random-effect variance `σ²_uk`, i.e. with `x = 1` its own collective
    mean and `τ²`. Normal likelihood throughout. Objective (eq. 9): log-likelihood plus a Potts term
    `φ Σ w_dd' 1(k_d = k_d')` on the adjacency matrix. The term encourages contiguous clusters but does
    not force them. `φ = 0` gives a non-spatial clusterwise FH, `K = 1` the pooled FH.
  - *Fit.* Alternate: fit one FH per cluster, then relabel areas one at a time by ICM (Besag 1986).
    Each sweep cannot lower the objective. Start: k-means on covariates (on coordinates for
    intercept-only models). Variance: adjusted REML (Li & Lahiri 2010), always positive. Plain REML hit
    the boundary in up to 96% of runs with poorly separated clusters.
  - *Choices.* `K` by BIC (seen as a summary only). `φ` as the smallest value on a stability plateau of
    the adjusted Rand index between neighbouring `φ`, with tolerance `δ = 0.05`. MSE by parametric
    bootstrap that reruns the clustering. No analytic MSE, and no theorems (no result on recovering the clusters).
  - *Findings.* With clear regimes the RMSE is 88–93% of the pooled FH's. With poor separation a large
    `φ` makes it worse than pooled. With smooth variation and no regimes there is no gain, and BIC
    over-clusters.
  - **For us.** (a) In 1-D this is `KMeansBridge.lean` with a variance per group added. Finding 14 covers
    pooling with a common variance (optimal groups are intervals). With its own `τ²` per group the
    label step maximises a normal likelihood, not a weighted sum of squares. Whether the optimal groups
    are still intervals: **no** (Finding 41, 2026-11-25; with a common `τ²` yes). (b) Hand-set numbers
    (`δ`, the `φ` grid, the `K` band) clash with PLAN §1. In 1-D, cohorts ordered by volume or time
    make contiguity automatic: groups are intervals, so there is no `φ`. `K` would come from the gain
    against price (S57), not BIC, because BIC over-clusters when there are no regimes. (c) Keep `K = 1`
    as the reference, as they do. (d) A moment version would use our distribution-free `τ̂²` per group
    and no likelihood. The positivity problem is the same one our `τ̂²` truncation handles.
  - *Used:* the PLAN item "Grouping cohorts in two dimensions" is updated to say this. No Lean target
    until (a) is settled numerically.
- **Reluga, Salvati, Ranjbar, Tzavidis & van der Laan (2026)**, "Small area learning",
  arXiv:2610.15953 (v2, 2026-11-11).
  - *Estimator* (eq. 11): `μ̂_d(a) = P_{N_d} ĝ + a·r̄_d`. Here `ĝ` is any learner fit on the pooled sample,
    `P_{N_d}` its mean over the area's population, and `r̄_d` the area's mean residual. `a = 1` is the
    fully corrected (generalized-difference) estimator, `a = f_d = n_d/N_d` the model-based one, and `a = 0`
    the synthetic one. There is a cross-fitted version and one for area-level covariate means
    (aggregation bias `b_d`, bounded by Lipschitz or Hessian constants).
  - *The weight.* From an approximate MSE `(1 − a)²β_d² + a²σ_d²/n_d`, they derive the oracle
    `a* = β_d²/(β_d² + σ_d²/n_d)`, with `β_d` the area's residual bias of the learner's limit. It is not
    estimable, because `β_d` is a fixed unknown. They recommend `a = 1`: it is Neyman orthogonal, its CLT
    needs only second moments, and it needs no rate for the learner.
  - *Findings.* RMSE 39–49% below the direct estimator. Fully corrected intervals cover 0.92–0.95. The
    naive interval around the shrunk estimator covers 2–4%: it ignores the area's bias.
  - **For us.** `a*` is our credibility factor written per area. If the residual biases `β_d` are random
    across areas with variance `τ²`, eq. (7) / `bestZ` gives `a* = τ²/(τ² + σ_d²/n_d)`. That is
    estimable from the spread of the `r̄_d` (Bühlmann–Straub on the learner's residuals), with no tuning. So
    "any learner as the collective mean, credibility on its residuals" is a Core instance. The learner
    plays the role of `x'β`, as in the general target of `Blup.lean`. The new work would be only the bias
    from fitting the learner on the same data (Finding 35's channel; their cross-fitting is the remedy). Their coverage
    failure is the conditional-versus-unconditional point. Our MSEs average over the collective's levels
    (`Core.Estimates`), so a per-region interval from them is not conditional on that region. *Paper:* one
    sentence where the MSE is explained. *App:* none now.
- **J.N.K. Rao & J. Sunil Rao (2026)**, "Inferential issues in model-based small area estimation: some
  history and selective recent advances", arXiv:2611.04281 (v1, 2026-11-03, 15 pp.).
  Read as PDF text; the formulas came out garbled, so only statements in words are used.
  - *Robustness of the MSE estimator* (§3.2). The Prasad–Rao normal-theory MSE estimator stays second-order
    unbiased for non-normal area effects with normal sampling errors (Lahiri–Rao 1995). It fails with the
    FH moment estimator (Chen–Lahiri–Rao 2025). With both non-normal, the second-order MSE estimator depends on the
    sampling errors' kurtosis, not the area effects'. This **agrees with §10m**: there `κ_v` cancels in
    the *estimator* (between `2g₃` and `2g₄`), while the true MSPE keeps a `κ_v` term. So law (a) plus the
    cross term (Finding 38) is about the MSE itself, and nothing here contradicts it.
  - *Observed best prediction* (§3.4, §4.1). The BPE of `β` minimises an unbiased estimate of the total
    design MSE (conditional on the area means). It is a WLS estimator that "gives more weight to areas
    with larger sampling variances", the opposite of the WLS (GLS) weights. The printed weight formula
    did not survive text extraction. `∝ (1 − γᵢ)² = Dᵢ²/(A + Dᵢ)²` fits that direction but is **still
    unconfirmed** (needs Jiang–Nguyen–Rao 2011). Further: Rao (2026) shows that BPE and ML are both
    orthogonal projections onto the model space, in different inner products, and that the excess
    prediction risk is the squared distance to the truth in the BPE metric. Henderson, Varadhan & Louis
    (2023) give a compromise (CBP) that keeps the OBP's robustness and the EBLUP's efficiency under the
    right model. Liu, Ma & Jiang (2022): the PR MSE estimator with the BPE variance is first-order robust
    to misspecification. Open problem: the MSE conditional on the covariates.
  - **For us.** This confirms the direction of §10o's item. Under a correct (exchangeable) model, `b ∝ z` is MSE-optimal
    (`Core.blupWeight_optimal`) and gives exposure balance (§2.9). The BPE gives up both, for robustness when
    the collective mean is misspecified, e.g. levels trending with volume. A candidate result, once the formula is
    confirmed: the collective-mean weights that minimise the MSE conditional on the levels, and when they
    differ from `b ∝ z`. Also noted: Stefan & Rao (2026) split each sample, fit on one half and predict
    from the other, which gives a design-unbiased EB and its MSE (the cross-fitting remedy again, cf. Finding 35).
    Lahiri & Salvati (2023) let model parameters vary by area, with pooled estimating equations,
    next to our own-against-pooled variances (law (b)).
- *Settled 2026-11-25 without the 2011 PDF* (owner's upload, next item): the BPE criterion and weights.
- **Zhang & Jiang (2025)**, "Modified observed best prediction strategies for small area estimation with
  unit-level data", *Survey Methodology* 51(2), 381–398 (Statistics Canada 12-001-X; owner's PDF, read
  as text 2026-11-25). Not Jiang–Nguyen–Rao (2011), but §2 restates its OBP for a "broader model" (each
  area has its own mean, no linking model) and derives a model-based unit-level version (MB/UL OBP).
  - *The criterion* (eqs. 2.14–2.15, read through garbled PDF symbols, structure checked by hand). Up to
    a constant, the MSPE under the broader model is
    `Σᵢ [(1 − aᵢ)²(ȳᵢ − x̄ᵢ'β)² − 2(1 − aᵢ)Dᵢ]` with `aᵢ = nᵢσᵥ²/(σₑ² + nᵢσᵥ²)` (our `zᵢ`) and
    `Dᵢ = σₑ²/nᵢ`, taking an infinite population and sample covariate means equal to the population's.
    The BPE minimises it. This is **SURE** (Stein's unbiased risk estimate) of the MSE *conditional on the
    area means*: `E(1 − z)²(ȳ − β)² − 2(1 − z)D + D = z²D + (1 − z)²(θ − β)²`, the conditional MSE of
    `zȳ + (1 − z)β`. So OBP = SURE shrinkage with both the location and `τ²` chosen by SURE (Xie, Kou &
    Brown 2012 also choose the location by SURE; section not checked).
  - **With `x = 1`, at fixed `τ²`: `β̂ = Σ(1 − zᵢ)²ȳᵢ / Σ(1 − zᵢ)²`, so the weights are `∝ (1 − zᵢ)²`.** This
    confirms §10o's recollection and Rao & Rao's "more weight to areas with larger sampling variances".
    Within the MB/UL criterion, `σₑ²` cannot be estimated (it is monotone in it), so they plug in REML.
  - *Their findings.* The design-based unit-level OBP is numerically unstable, and the instability comes from its
    variance components, not from `β`. Fixes: search only within ±5% of REML (a hand-set `δ`), or take
    the variance components from the induced Fay–Herriot model and choose only `β` by OBP (FH/UL OBP,
    the most stable). Every simulated world is misspecified: an intercept or a slope missing from the
    working model. There the OBPs beat the EBLUP. No correctly specified world is reported.
  - **For us.** (a) The formula is settled. In the thesis model (exchangeable levels) `b ∝ z` is best
    (`Core.blupWeight_optimal`) and exposure-balanced (§2.9), and OBP's `(1 − z)²` gives up both. Our
    `studies/runs/sure.js` (B), which chooses only `τ²` by SURE, already costs 3–30 points against the moment fit
    in every world there, consistent with OBP paying when the model is right. (b) OBP's case is a
    misspecified collective mean, e.g. levels that trend with volume (Finding 14's world). Then the GLS
    mean follows the large cohorts, while the small cohorts lean on it most (`1 − z` large). OBP aims the
    collective mean at the cohorts that use it. (c) Their lesson matches ours: estimate the variance
    components by moments or REML, and choose at most the location by risk. (d) A small Lean candidate,
    not started: conditional on the levels `θ`, the fixed collective mean that minimises the total squared bias
    `Σⱼ uⱼ(1 − zⱼ)²(m − θⱼ)²` is `m = Σuⱼ(1 − zⱼ)²θⱼ / Σuⱼ(1 − zⱼ)²`, and the BPE is its unbiased-risk plug-in.
    Averaged over exchangeable levels, `b ∝ z` wins (proved). Together these say when each one is right.

### 10q. Novelty check of the paper's "New here" (2026-11-25; Poon 2013, YV06, EIJK12, WASJ 2013 read in full)
Goal: check paper §1 "What this paper contributes" and §9 against Yeo & Valdez (2006), Wen, Wu &
Zhou (2009), Ebrahimzadeh et al. (2012), Huang & Wu (2015), Zhang, Cui & Chen (2017) and their
citing papers. Method: OpenAlex `cites:` lists (YV06: 43 citing, WWZ09: 41, EIJK12: 3, HW15: 5,
ZCC17: 4), abstracts read for every credibility paper among them. Semantic Scholar snippet search
(full-text passages) returned HTTP 429 throughout without an API key.

**Open-access copies found** (hosts added to Default 2026-11-25; not yet read, see "Blocked" below):
- Ebrahimzadeh, Ibrahim, Jemain & Kilicman (2012), accepted manuscript:
  `www.emis.de/journals/BMMSS/pdf/acceptedpapers/2010-08-021_R3.pdf`.
- Ebrahimzadeh (2012), PhD thesis UPM, *Claim dependence in hierarchical credibility models and
  estimation of structural parameters*: `psasir.upm.edu.my/id/eprint/66460/` (likely contains the
  2012 estimators and the 2013 CSTM hierarchical paper).
- Yeo & Valdez (2006): CiteSeerX record 10.1.1.585.8698 (PDF availability not checked).
- Ebrahimzadeh et al. (2013), *Claim dependence with common effects in credibility models with error
  uniform dependence*, World Appl. Sci. J. 27(12), 1551–1560: `www.idosi.org/wasj/wasj27(12)13/5.pdf`.
- Poon (2013), SFU MSc project, *Spatial cross-sectional credibility models with general dependence
  structure among risks*: `summit.sfu.ca` etd7657 (the basis of Poon & Lu 2015 below).
- (2019) JIMO, *Multidimensional balanced credibility model with time effect
  and two level random common effects* (DOI 10.3934/jimo.2019004) and (2020) *Quantile
  credibility models with common effects*, Risks 8(4) 100: open access (publisher sites not allowed).

**Result by result, from abstracts and listings (none contradicts a "New here" yet):**
- *Correlated noise across risks within a period (paper §1 item 1, §9 "New here").* The
  common-effect line (YV06, WWZ09, EIJK 2012/2013, ZCC17, the two-level common-effect papers 2019,
  quantile versions 2019–2024, Yang & Wang 2022/2024 "correlation risk") all use a common effect
  shared by risks over **all** periods, plus dependence within one risk over time ("error uniform
  dependence", Chinese 2009 and WASJ 2013 abstracts: "uniform conditional dependence for claim
  amounts for each individual risk"). Same picture as §8. **One candidate precedent:** Poon & Lu
  (2015), *A spatial cross-sectional credibility model with dependence among risks*, NAAJ 19(4)
  (DOI 10.1080/10920277.2015.1063441), and Poon (2013): "a Bühlmann–Straub type credibility model
  with dependence structure among risk parameters **and conditional spatial cross-sectional
  dependence**", predictors by minimizing quadratic loss, nonparametric structural-parameter
  estimators "in the spatial statistics context", crop insurance data. "Conditional cross-sectional
  dependence" reads as noise correlated across risks given the levels, i.e. our `C`. Whether it is
  within a period only, a general matrix or a distance function, and whether the predictor keeps the
  blend form are unknown until read. **Must be read before the "New here" stands;** if it is the
  thesis model, the novelty narrows to the factor for any PD `K`, Findings 3/17, balance, Finding 18
  and the estimators from same-period cross products (and those must be compared with theirs).
- *Unbiased structural-parameter estimators (paper §9: EIJK12 "probably the closest prior art").*
  Unchanged: EIJK12 not read; the 2019 JIMO paper also give "unbiased estimators of structural
  parameters" for two-level common effects; Yang & Wang (2022, CSTM, DOI 10.1080/03610926.2022.2150057)
  REML and linear Bayes for the balanced Bühlmann model with correlation risk. All are for permanent
  common effects, so they estimate a level covariance, not `C` from same-period cross products.
- *Factor outside `[0, 1]`, what to report (Findings 3, 17).* No abstract in the citing set mentions
  it. Huang & Wu (2015, read) say the premium leaves the classical form; nothing on `z ∉ [0, 1]`.
- *Price of the blend form (Finding 18).* Huang & Wu (2015) note the gap qualitatively (§8); no citing
  abstract quantifies it.
- *Hierarchical with correlated noise and pair estimators (Finding 13).* EIJK (2013, CSTM 42(18))
  "three-level common effects model ... across portfolios, across individuals and simultaneously
  across time within individuals", premiums by projection; again permanent effects, noise
  independent across risks as far as the abstract says. **Settled 2026-11-29** from EIJK12 §2.2 (owner's
  upload), which restates the CSTM model ([11] there) as A1–A7: `Γ` common to all portfolios, `Λₖ` per
  portfolio, `Θₖᵢ` per risk, none with a time index (permanent); A7: given `Γ, Λₖ, Θₖᵢ` a risk's claims are
  i.i.d. over time and independent "of that of all other individuals at that point in time". Predictor
  `Z₁X̄ₖᵢ. + Z₂X̄ₖ.. + Z₃X̄... + (1 − ΣZ)µ` (inhomogeneous, `µ` known). So no within-period noise across risks:
  Finding 13 (groups with correlated noise, pair estimators) stays new against it.
- *Spatial line, for later:* Poon & Lu (2015) is cited by few; no further spatial credibility found
  in these lists.

**Full texts read (2026-11-25, second pass; `scripts/fetch_paper.sh`).**

*Poon (2013), SFU MSc project (basis of Poon & Lu 2015, NAAJ 19(4); the article itself is on a
publisher site and was not read, so what follows is the thesis).* **It is the thesis model.**
- *Noise correlated across risks within one period only:* **yes.** Assumption 3.1/4.1: given the
  risk parameters `Θ`, the cross-sections `X⁽ᵘ⁾ = (X₁ᵤ, …, X_Kᵤ)` are i.i.d. over periods `u` with
  conditional covariance `W⁽ᵘ⁾^{-1/2} Σ(Θ) W⁽ᵘ⁾^{-1/2}`, so `cov(X_iu, X_jv) = a_ij + δ_uv v_ij/√(w_iu w_jv)`
  (Lemma 4.1). With `σ_jt = σ_j/√w_jt` this is our `ρ_ij σ_i σ_j/√(w_it w_jt)` exactly; their
  levels have any covariance `A` (Wen & Wu 2011), ours `τ²I` (Hierarchical/groups and `Core`'s `L`
  are their `A`). All risks share the same `n` periods ("simplifies derivations when conditional
  cross-sectional dependence is present"): unequal histories (`Unequal.lean`, Finding 9) are not
  there. The Bühlmann (equal-volume) form goes back to **Schnapp et al. (2000), CAS Forum** (`X_iu = m + R_i + Q_iu`, `Q` spatially correlated within a period, i.i.d.
  across periods; predictor by normal equations, no estimation). Not fetched (casact.org is allowed;
  next pass if needed).
- *Predictor:* the full BLUP, not the blend. Bühlmann case (Thm 3.2): `X̂ = Z X̄ + (I − Z)µ` with the
  credibility **matrix** `Z = A(V/n + A)⁻¹`, MSE `(I − Z)A + V`. Homogeneous (Thm 3.3): `µ̂ =
  1ᵀ(V/n + A)⁻¹X̄ / 1ᵀ(V/n + A)⁻¹1`, i.e. our GLS weights `K⁻¹1` with `K = A + V/n`, plus the extra
  MSE term `(I − Z)11ᵀ(I − Z)ᵀ / 1ᵀK⁻¹1`. BS case (Thms 4.2–4.3): `Z_i = (A⁻¹ + S)⁻¹S_i` with
  `S_ij = v⁽⁻¹⁾_ij Σ_u √(w_iu w_ju)` and per-risk weighted means `X̄_i^(bs)` for each partner; every
  risk's premium uses all risks' data. No scalar factor `z_j` on the own mean, so the blend form,
  its best factor for any PD `K` (`bestZ`), and the price of the blend form (Finding 18) are not
  there. Our `Core.blupWeight_optimal` / `Blup.lean` are their Lemma 2.1 for this covariance.
- *Factors outside `[0, 1]`:* not mentioned; only `Z → I` as `n → ∞` (Remark 3.1).
- *Estimators from same-period cross products:* **yes, the same ones.** Remark 3.5: `v̂_ij =
  Σ_u (X_iu − X̄_i)(X_ju − X̄_j)/(n − 1)` unbiased for `v_ij`. Thm 4.5 (with volumes): `Σ_u √(w_iu w_ju)
  (X_iu − X̄*_i)(X_ju − X̄*_j) / n*_ij` with any weights `p` in the means and `n*_ij = n − 2 +
  Σ_u √(w_iu w_ju) · Σ_v p_iv p_jv/√(w_iv w_jv) / (Σ p_i Σ p_j)`. With `p = w` this is
  `n − 2 + S_ij²/(w_i· w_j·)`, our `E Q_ij` (handbook `res:pooled`, `Model.qHat_unbiased`), so our
  `σ̂²ρ̂_ij` (thesis §2.8, eqs. (37)–(41)) is theirs. They pool pairs by distance class (step covariogram), like
  our one common covariance `ĉ` per class; our pooled common *correlation* `ρ̂` and the per-pair
  count with unequal lengths `n_ij` (Finding 9) are not there. Choice of `p` "left open". Levels:
  `A` needs stationarity, a step covariogram and a cutoff distance with `f = 0`, estimated by a
  semivariogram of the cohort means minus the noise part (Thm 3.6/4.6), biased unless means are
  equal; our `τ̂²` is the `A = τ²I` case of the same idea (spread of the means minus the noise
  share) without a spatial structure. PSD repair: least-squares fit of a parametric covariogram
  (WLS, not GLS, "fourth moments would be needed"), against our damping/projection
  (`OffDiagonal`, `Damping`, `ConeProjection`). Simulation (normal): estimators have large CV; a
  misspecified model can do worse than the sample mean, no exact price of ignoring correlation
  (our Findings 19/20 stay new).
- *Price of the blend form, balance:* nothing. Premiums unbiased by construction; no portfolio
  total, no exposure balance.

*Poon & Lu (2015), NAAJ 19(4), the article: pp. 289–293, 296–300 and 304–305 read (owner's
screenshots, 2026-11-29); **pp. 294–295, 301–303 and 306–310 added (owner's screenshots, 2026-12-09):
the article is now read in full** (a few lines under the screenshot toolbar aside).*
- *Added 2026-12-09.* (1) Thm 3.3/Remarks 3.2–3.7: homogeneous premium (3.6) with `μ̂^hom`, MSPE (3.7) and
  the special cases (diagonal `V`: Wen & Wu 2011; `V = σ²I`, `A = aI`: classical BS) match the thesis.
  (2) The proofs (App. B) are routine algebra (Woodbury; B.9–B.13 give `E v̂_ij = v_ij` and
  `E ½Σϖ(X̄*_i − X̄*_j)² = γ_f + γ*_g`, with `γ*_g` "not a semivariogram", corrected by `γ̂*_g`); no new
  idea, no gap found. (3) Table 2 (leave-one-year-out, Iowa): out-of-sample error full 0.00291,
  classical 0.00296, reduced 0.00302, own average 0.00310: the full model beats classical by only 2% and
  the own average by 6% on these crop data. (4) §5.1 simulation: normal, `Θ ~ N(0, A)`, parameters set
  to the §4 estimates, 1000 samples; with `n = 120` instead of 12 periods the SD and CV of `μ̂` and `γ̂_f`
  barely improve (Fig. 5), since they depend on `K = 100` counties, not on periods. Nothing changes
  the comparison above; the remaining gap to a "full" reading is the 5 lines hidden by the toolbar on
  pp. 296 and 303–304.
- *Two kinds of dependence (p. 289):* through the risk parameters (permanent: soil, elevation) and
  among losses given the parameters (temporary: "weather conditions that affect the losses similarly
  for farms within the affected areas in a given year"). The second is our correlated noise `C`.
- *Their literature search (p. 290):* conditional cross-sectional dependence has "few publications":
  Jewell (1973, multidimensional credibility) and Schnapp et al. (2000, no estimators). Temporal
  conditional dependence (Frees et al. 1999, Frees & Wang 2006, Lo et al. 2006) is the other
  direction. Agrees with our §8/§10q search; no new candidate.
- *Contributions as they state them:* (1) conditional cross-sectional covariance added to the BS model
  with the general level dependence of Wen & Wu (2011); (2) spatial structure and nonparametric
  structural-parameter estimators adapted from spatial statistics. They note this model is the
  general case of B&G's multidimensional BS (weights varying by region, cross-sectional dependence)
  that "is not covered in Jewell (1973) or Bühlmann and Gisler (2005)", and that B&G's estimators
  need several i.i.d. sets of regions, theirs do not. Settles reviewer question (3) above (B&G has no
  within-period dependence across risks) as far as these authors read B&G; matches our (7.32) note.
- *Unequal histories: not in the article.* §2 writes `n_i`, but §3.1 sets "for simplicity, we assume
  that `n_i = n`". Finding 9's "New here" (per-pair count `n_ij` for unequal histories) stands.
- *Model (§3.1) = the thesis's:* Assumption 3.1, given `Θ` the cross-sections `X_(u)` independent over
  periods with `Cov = W_(u)^{-1/2} Σ(Θ) W_(u)^{-1/2}`; 3.2, `E μ(Θ) = μ` (a vector), `E Σ(Θ) = V`,
  `Cov μ(Θ) = A`. Lemma 3.1: `Σ_XX = UAU′ + V_XX`, inverse by Woodbury with
  `S_ij = v⁽⁻¹⁾_ij Σ_u √(w_iu w_ju)`. Remark 3.1: weights varying by region are B&G's "more general
  assumptions" for the multidimensional BS model, which B&G do not treat.
- *Estimators (§3.2) = the thesis's:* Thm 3.5, `v̂_ij` with any weights `p_iu` and
  `n*_ij = n − 2 + Σ_v p_iv p_jv / ϖ_ij,v` (3.13–3.14), pooled by distance class to `ĝ(d)`; the choice of
  `p` "intentionally left as a choice and an open problem" (suggested `p = w`). Thm 3.6, semivariogram
  of the levels `γ̂_f(d) = ½ Σ ϖ (X̄*_i − X̄*_j)² − γ̂*_g(d)`, unbiased **only under equal means**
  (`μ_i = μ`); otherwise biased up by `½ Σ ϖ (μ_i − μ_j)²`. `f(0)` from `γ̂_f(d*)` beyond the range.
  Remark 3.8: with `V` diagonal ("reduced") the correction (3.18) drops the cross terms `v̂_ij`, `i ≠ j`.
- *Data (§4):* MPCI loss cost ratios, Iowa counties, 2000–2011 (12 years), strongly right-skewed
  (histogram, Fig. 1b); Mantel tests reject "no spatial relation" (p < 0.001) in 10 of 12 years.
  Three models: **classical** (`V`, `A` diagonal: BS), **reduced** (`V` diagonal, `A` full: Wen & Wu
  2011, i.e. correlated levels, noise correlation ignored), **full** (both full). Equal means assumed
  for all counties. 91 distance classes, only up to half the maximum distance and ≥ 30 pairs per class
  (Cressie's rules of thumb); PSD by a weighted least-squares fit (weights = pair counts) of an
  exponential covariogram for `g` and a Gaussian semivariogram for `γ_f`. Table 1: `μ̂ = 0.0291` in all
  three; full `ĝ` exponential (sill 77 685, range 607.6), reduced and classical `ĝ` only at `d = 0`
  (78 976); `γ̂_f` Gaussian with sill 0.00130 (full) vs 0.00125 (reduced); classical `τ̂² = 0.000421`.
- *Simulation (§5, multivariate normal, few samples; crop data shape).* MSE for the hypothetical mean,
  true vs estimated structural parameters (Table 3): full model inhomogeneous 0.000110 → 0.000149
  (+36%), homogeneous 0.000113 → 0.000146 (+30%); "reduced" +37%; "classical" (BS) +14%. Against the
  own weighted average `μ̂_i` (MSE 0.000186, Table 4): full −41%/−40% with true parameters, −20%/−22%
  estimated; reduced −5% true, **+30% estimated** (worse than no credibility; they trace it to the
  negative bias of the modified semivariogram estimator); classical −16% true, −4% estimated.
  Inhomogeneous and homogeneous agree closely. Conclusion: misspecification can make credibility
  worse than the own average; limitations: few samples, normal rather than skewed losses.
  - **For us.** Fitting costs about half the full model's gain here (−41% → −20%), the price that
    `PlugIn`/`FitCrossTerm` make exact; the reduced model's loss is a simulation instance of
    Findings 19/20 (ours exact, theirs one world). "Reduced" ignores the noise correlation, and its
    loss comes from the level estimate: subtracting the noise without the cross terms (Remark 3.8)
    biases `γ̂_f` down. That is the mechanism of Finding 49 (`τ̂²` unbiased for `τ² − c̄`), which
    we prove exactly for BS; theirs is the spatial analogue, seen in one simulation.

*Ebrahimzadeh, Ibrahim, Jemain & Kilicman (2013), WASJ 27(12).* Permanent common effect `Λ` for all
risks and all periods, plus equicorrelation `ρ` of one risk's errors over time; given `Λ` risks are
independent (A2). So **no** within-period noise across risks. Predictor `z₁X̄_i + z₂X̄ + (1 − z₁ − z₂)µ₁`
(inhomogeneous, `µ₁` known), a three-term blend with the plain portfolio mean `X̄`; BS version with
weights. No estimators (structural parameters taken as known), no balance, no price of the form;
"`Z`, value between 0 and 1" stated as classical background only. Illustrations assume normal
common effects. Its introduction describes Yeo & Valdez (2006) as "simultaneous dependence of claims
across individuals for a fixed time period and across time periods for a fixed individual"; whether
YV06 has a per-period common effect (our equicorrelated case) cannot be settled without the text.

*Yeo & Valdez (2006), read as the 2004 UNSW preprint (owner's upload).* One **permanent** common
effect `Λ` shared by all risks in all periods, and `Θ_i` per risk; given `Λ` and `Θ_i` claims are
independent across risks and periods (A2, A7, A8). So risks are linked equally in every pair of
periods, never in the same period only: this settles the question left open above (no per-period
effect). The premium is `E(X_{i,T+1} | X)` under normal distributions, written in credibility form;
no distribution-free version (that is Wen, Wu & Zhou 2009), no estimators (only a remark to split
catastrophe and non-catastrophe claims), `Z` "between 0 and 1" as background, nothing on balance or
the price of the form.

*Ebrahimzadeh, Ibrahim, Jemain & Kilicman (2012), Bull. Malays. Math. Sci. Soc. (2) 35(4), 829–844
(published version, owner's upload).* Two- and three-level permanent common effects (`Λ` per
portfolio, `Γ` across portfolios), independence given them; predictors `Z₁X̄_i + Z₂X̄ + (1 − Z₁ − Z₂)µ`
from Wen et al. Estimators (Thm 3.1–3.2, BS version §4) are Ohlsson/Bühlmann ANOVA estimators:
`σ̂²_x` within risks, `σ̂²_θ` between risks, and `σ̂²_λ` from the spread of portfolio means over **R
independent replicate portfolios**. So they estimate level variances in a hierarchy, not a noise
covariance; no same-period cross products. Nothing on `z ∉ [0, 1]`, balance or the blend's price.
"Probably the closest prior art" no longer holds: that is Poon (2013).

*Ebrahimzadeh (2012) thesis:* not read (`psasir.upm.edu.my` 503); the two papers above and the WASJ
2013 paper are its chapters as far as the abstracts say.

**Moved in the paper (2026-11-25).** §1 item 1 and "Classical, and used as such" now credit the
model, its BLUP and the pair estimators to Poon & Lu (2015); §9 cites Poon (2013), Poon & Lu (2015)
and Schnapp et al. (2000), moves "correlated noise within a period in the BS form" and "pair
estimators" to *Used*, and names Poon & Lu, not EIJK12, as the closest prior art for §5. YV06 and EIJK12, read
afterwards (owner's uploads), move nothing more. Still *New here*: the blend's factor for any PD `K`, `z ∉ [0, 1]` (Findings 3, 17),
the price of the blend form (18), balance, unequal histories and their pair counts (9), the group
model with correlated noise (13), the exact price of ignoring correlation (19, 20).

### 10q2. Novelty check, third pass: the remaining "New here" (2026-11-28)
Paper Pending item from the external review. Method: OpenAlex `title.search`/`cites:` lists and
abstracts, zbMATH summaries, full texts via `scripts/fetch_paper.sh` (arXiv, SFU). Semantic
Scholar: metadata works, snippet search still HTTP 429 without a key. Not reachable: iapress.org,
web.archive.org (connection dropped), publisher sites.

- *Hachemeister with correlated cohorts (paper §8, "Trend lines", said "it is new").* **Prior art
  found: Poon (2013), ch. 5, read.** Assumption 5.1: `X_iu = Y_iu β_i(Θ_i) + ε_iu`, noise
  `Cov(ε_iu, ε_jv) = v_ij v_(uv)/√(w_iu w_jv)` (separable: cross-sectional `V_S` times temporal
  `V_T`), coefficients with any covariance `M_ij`. Thm 5.1: the *inhomogeneous* credibility
  premium (means `b` known) with credibility matrix `Q = M(M + Y′V⁻¹Y)⁻¹`, forecast for `n + 1`
  through the design row `Y_(n+1)` and its MSE matrix (5.5). No homogeneous version, no
  estimators in that chapter, no blend form. **Moved in the paper:** §8 now credits Poon for the
  predictor with the collective line known; ours (`CoreVector`) estimates it (matrix GLS) and
  keeps the matrix blend; §9 lists it under *Used*. `res:vecForecast` (any horizon is a `c`) is
  the standard mixed-model fact (§10w), unchanged.
- *Schnapp et al. (2000), CAS Forum.* Not fetched; Poon (2013, §1.1.1) summarises it in full:
  MPCI ratemaking, `X_iu = m + R_i + Q_iu` with `R` and `Q` isotropic stationary spatial fields,
  the full linear predictor from normal equations, no estimation. Nothing beyond what §10q says.
- *The "equal correlation over risks" line.* Wen & Deng (2011), JSSC 24(3), 532–539 (zbMATH Zbl
  1233.91157, summary only: "an equal correlation structure over risks", projection, parameter
  estimation), with followers: *Credibility estimators with dependence structure over risks and
  time under balanced loss* (Stat. Neerl. 2018), *balanced credibility estimators with correlation
  risk and inflation factor* (Stat. Papers 2015), quantile versions (SOIC 2024, iapress, blocked),
  Yang & Wang (2022, §10q). Not read. Huang & Wu (2015, read, §8) survey this line under
  "dependence over risks" (correlated levels, permanent), and the 2022 CSTM abstract treats it as a
  longitudinal (permanent) correlation. So it is the permanent equicorrelated-level case, our `L`
  with equal off-diagonals, which leaves the homogeneous estimator unchanged (§8, `wen2`). If a
  full text shows a per-period equicorrelation instead, it is the equal-`ρ` case of Poon's model
  and moves nothing in the blend's "New here". *Bühlmann credibility model with correlated risk
  parameters* (J. Phys. Conf. Ser. 1725, 2021): levels only, by its abstract.
- *Balance by a common shift (Finding 16).* Read: Pfeffermann (2013), *New important developments
  in small area estimation*, Stat. Sci. 28, §6.3 (arXiv 1302.4907), and Ghosh & Steorts (2013),
  *Two-stage benchmarking as applied to small area estimation*, Test 22(4) (arXiv 1305.6657). WFQ (2008): the benchmarked BLUP is the BLUP
  plus `δ_i Σ b_j(θ̂_design − θ̂_model)`, `δ_i ∝ φ_i⁻¹ b_i`, under the area-level model. Datta et
  al. (2011, Bayesian benchmarking): the posterior mean plus a share of the discrepancy, "general
  and not restricted to any particular model", because the cross product with the posterior error
  is zero. Both are the `κ = 0` case of `Core.bestCorrection_optimal`. **Moved in the paper:** §9
  now says the shift is best for a BLUP (WFQ) and for any posterior mean (Datta et al.), and the
  "New here" is only that the blend meets this when it is the BLUP (Finding 18's condition) and is
  within about 2% otherwise. The old wording "best only for independent cohorts" predated the
  Finding 18 correction.
- *Per-pair count with unequal histories (Finding 9).* Poon: all risks share the same periods.
  Seemingly unrelated regressions with unequal numbers of observations (Schmidt 1977, J. Econom.
  5(3), 365–377; Swamy & Mehta 1975, Bayesian SUR with missing observations, J. Econom. 3(2), 157–169;
  bibliographic data from OpenAlex) treat a
  nested pattern (some equations have extra periods) and compare using only the common periods
  with using all of them; from memory, abstracts not in OpenAlex. Neither has volumes nor an exact
  unbiased denominator for an arbitrary overlap. "New here" stands, with Schmidt as the nearest.
- *Exposure-weighted pooling = weighted k-means (Finding 14).* Nothing beyond van Rijn, Weber &
  Merz (2026) and Fisher (1958) found. Stands.
- *Price of the blend form (Finding 18).* Huang & Wu (2015) and Poon note the gap qualitatively;
  no citing abstract quantifies it. Stands.
- *Credibility form of the misspecification price (Findings 19, 20).* Not rechecked in full text:
  the kriging bounds were cited from memory as Stein (1999) ch. 4; the right place is §3.2 (read
  2026-11-29, see §10ae). His Theorem 1 already has the two-sided form; the claim is narrowed there.
- *Paper §1 item 2 (fit without hand-set parameters, price of fitting BS, bias from skewed data,
  sign of the cross term).* Covered by §§4, 10j, 10l, 10u (Kackar–Harville, Prasad–Rao, Das–Jiang–
  Rao); no new search.

Still *New here* after this pass: the blend's factor for any PD `K` and its range (3, 17), the
price of the blend form (18), balance and when the shift is best for the blend (16), unequal
histories and pair counts (9), groups with correlated noise (13), the exact price of ignoring
correlation in credibility form (19, 20), weighted k-means (14), and the homogeneous matrix blend
for correlated trend lines.

### 10r. References added to the thesis proposal (2026-11-26)
Existence and venue checked from OpenAlex metadata only (not read): Ohlsson (2008), *Combining
generalized linear models and credibility models in practice*, Scand. Actuar. J. 2008(4),
doi 10.1080/03461230701878612 (GLM as the mean model, credibility on the residual relativities);
Nelder & Verrall (1997), *Credibility theory and generalized linear models*, ASTIN Bull. 27(1),
doi 10.2143/ast.27.1.563206; Künsch (1992), *Robust methods for credibility*, ASTIN Bull. 22(1),
33–49; Jewell (1974), *Credible means are exact Bayesian for exponential families*, ASTIN Bull.
8(1), 77–90. Gisler & Reinhard (1993), *Robust credibility*, ASTIN Bull. 23(1), 117–143 (IDEAS/RePEc, 2026-12-02); Gisler (1980), *Optimum trimming of data in the credibility model*, Mitt. VSVM 80(3), 313–326 (from Gisler & Reinhard's reference list; not read). Both now cited in paper §10.
Used in `studies/thesis-topics/proposal.tex`, Section "Other approaches worth considering" (A1
covariates first, with Reluga et al. 2026, §10p; A2 likelihood benchmark, Jewell; A5 robust
credibility, Künsch, Zhao & Poudyal §10l).

### 10s. Crop-insurance pricing papers (2026-11-26; owner's upload and OpenAlex)
- Zhu, Tan & Porth, *Agricultural insurance ratemaking: development of a new premium principle*,
  SSRN 2835481 (owner's upload, read: abstract, §1, §3.1). A premium principle (risk loading),
  `Π = E[w(Y)X]/E[w(Y)]`: historical loss years reweighted by auxiliary factors `Y` (weather,
  prices) through a hand-chosen `w`; Manitoba reinsurance data. No credibility factor, no `K`, no
  second-moment estimation; needs the joint distribution (distribution layer at most) and a
  hand-set `w` (against `studies/PLAN.md` §1). **Nothing used.** Contact points only: reweighting
  years is a cousin of recency weighting (S43–S45), whose model-based form is a common period
  effect (`Factor.lean`); it cites Poon & Lu (2015), so the crop line builds on Poon (§10q).
- Porth, Zhu & Tan (2014), *A credibility-based Erlang mixture model for pricing crop
  reinsurance*, Agric. Finance Rev. 74(2), 162–187, doi 10.1108/afr-04-2014-0006 (owner's upload,
  §5–6 read). The two "modified Bühlmann–Straub" models are the classical a-priori-differences model
  (Bühlmann & Gisler 2005, ch. 4): `E[X_ij | Y_i] = a_i m(Y_i)`, `Var = a_i s²(Y_i)/(b_i L_ij)` with
  known `a_i, b_i`, so `Z_i = a_i b_i L_i/(a_i b_i L_i + κ)`; liabilities `L_ij` are the volumes.
  Provinces are **independent** (A2), although §1 says losses are "geographically correlated across
  regions"; no estimators beyond ML under a normal prior; `Z_i ≈ 0.95–0.98` with 36 years. **Nothing
  used; not prior art** for correlated noise or crossed levels. Use only as a motivating example in
  the paper: ten Canadian provinces, correlation acknowledged and then assumed away.

### 10t. Weights for pooling pair estimators (2026-11-26)
- Used for `CrossedPoolWeights.lean` / `CrossedPoolNormal.lean`: the best linear combination of
  unbiased estimators of one quantity is GLS on their covariance table (Aitken; as in thesis eq. (25),
  `glsWeight_optimal`), and the covariance table of quadratic estimators comes from moments up to
  order four (§10l: Atiqullah 1962; Seber & Lee 2003, Thm 1.6; `covQuad`). This is the restricted
  MINQUE/MIVQUE idea of Rao (1971, §10 above) applied inside one class of pairs rather than over all
  quadratic forms. Under normality `Var(D²) = 2(ED²)²` (Searle, Casella & McCulloch 1992, App. S),
  which makes inverse-variance weights `∝ (θ + nₚ)⁻²` — the weights Dannenburg (1995) and Goulet
  (1998) replace by volume products. Nothing new needed from outside; the symmetry argument
  (transitive group ⇒ equal row sums ⇒ equal weights) is standard invariance.

### 10u. Mixing the fitted blend and the fitted BLUP (2026-11-26; from memory, not fetched)
- Used for `PlugInMix.lean`: the error of a mix of two predictors is the straight line between
  their errors minus `θ(1−θ)` times their spread (Krogh & Vedelsby 1995, ambiguity decomposition
  for ensembles); the optimal weight `θ* = (M₀ − C)/(M₀ + M₁ − 2C)` is Bates & Granger's (1969)
  for combining forecasts and that of a composite small-area estimator (Schaible 1979; Rao &
  Molina 2015, §3.3). New here: written with the spread `S` (estimable from the data alone), and
  with known moments `θ* = 1` exactly (Pythagoras), so `θ* < 1` measures what fitting costs.
  The gain `M₀ − M₁` needs a proxy for the target. Choosing the weight by regressing a held-out
  outcome on the forecasts is Granger & Ramanathan (1984) and stacking (Wolpert 1992; Breiman 1996,
  *Stacked regressions*), both from memory. New here (`PlugInMix.lean`, proxy section): the exact,
  distribution-free bias of the proxy's `θ`, `E[Δε]/EΔ²`, zero iff the proxy noise is uncorrelated
  with the disagreement `Δ` (independent, mean zero suffices). Correction 2026-11-27 (S64): a year shock
  independent across years keeps `E[Δε] = 0` when the fit leaves the held-out year out; only a shock that
  persists (AR, the factor model's `Γ`) biases it (Bergmeir et al. 2018 above, the same mechanism).
  One held-out year is noisy (S14): S64 makes it exact, the price `ΔᵀWΣWΔ/ΔᵀWΔ`. This is the *forecast
  combination puzzle* (Stock & Watson 2004; Smith & Wallis 2009, *A simple explanation of the forecast
  combination puzzle*; Claeskens, Magnus, Vasnev & Wang 2016, IJF; all from memory, not fetched):
  estimated combination weights lose to fixed ones because their estimation variance exceeds the gain.
  New here: the price as a Rayleigh quotient of the held-out noise table, ≥ `σ²(1 − ρ)` for any fits,
  and the fixed point `θ = 1` given by the theory (known moments), not by equal weights.

### 10v. Residual cross products of per-unit regressions (2026-11-27, for `LineResiduals.lean`)
From memory, not fetched. In SUR (Zellner 1962, §9 above) the cross-equation covariance `σᵢⱼ` is
estimated from same-period residual products `eᵢᵀeⱼ`; the unbiased divisor is
`T − kᵢ − kⱼ + tr(PᵢPⱼ)` (Zellner & Huang 1962, *Further properties of efficient estimators for
seemingly unrelated regression equations*, Int. Econ. Rev.; Srivastava & Giles 1987, *Seemingly
Unrelated Regression Equations Models*, ch. 2), with `T − k` when the regressors agree. The
residual variance `eⱼᵀWⱼeⱼ/(T − k)` is the Hachemeister / regression-credibility `σ̂²`
(Bühlmann & Gisler 2005, ch. 8). Used: both, in the whitened weighted form, with the thesis's
`δₜₛ` noise. New here: only the link to the thesis's pair estimator (`p = 1`, handbook
`res:pooled`) and to the corrected `Λ̂` of the vector levels.

### 10w. Forecasting with the regression credibility estimator (2026-11-27, for `CoreVectorMoments.forecast_mse_optimal`)
From memory, not fetched. In Hachemeister's regression credibility the premium for a future period
is `yᵀβ̂ⱼ`, the credibility estimate of the coefficients read at the future regressor `y`
(Hachemeister 1975; Bühlmann & Gisler 2005, §8.2–8.3); the optimality of a linear functional of
the BLUP is the standard "BLUP of `cᵀβ` is `cᵀ·BLUP(β)`" of mixed models (Henderson 1975; Robinson
1991, *That BLUP is a good thing*, Stat. Sci., §5). Used: that statement, at the `K` level with
correlated cohorts and in true MSE, and only through the existing general target (`Core.Target`).
New here: nothing beyond the correlated-`K` setting; next year's *claim* (level plus new noise) is
the general target with its own `ℓ` and `v`.

### 10x. Selection-aware risk for choosing cohorts: the winner's curse (2026-11-27; from memory, not fetched)
For `CrossFit.lean`, `PreTestNormal.lean` (Finding 43), paper §Open directions first item.
- **Efron (1986; 2004, "The estimation of prediction error: covariance penalties and
  cross-validation", JASA 99)**: in-sample error is optimistic by `2Σ cov(μ̂ᵢ, yᵢ)`. **Ye (1998,
  JASA 93)**, generalized degrees of freedom: the same covariance, estimated by perturbing the data,
  counts a model-*selection* step automatically. **Tibshirani (2015, "Degrees of freedom and model
  search", Statistica Sinica 25)**: search degrees of freedom, the extra df a best-subset or
  sorting step adds; it can far exceed the parameter count. Used: the identity
  `E score = MSE + price − 2 Σ wⱼ E[errⱼ εⱼ]` (`CrossFit.integral_score`), distribution-free, and
  the reading of S61: SURE for fixed groups omits the covariance the sort creates.
- **Cross-validation and cross-fitting for model choice.** Stone (1974); Bates, Hastie &
  Tibshirani (2023, "Cross-validation: what does it estimate and how well does it do it?", JASA):
  the CV score estimates the error of the rule fitted on the training folds, not the final fit;
  Tibshirani & Tibshirani (2009, Ann. Appl. Stat.) and Varma & Simon (2006, BMC Bioinf.): the
  minimum of CV scores is optimistic, nested CV fixes it. Chernozhukov et al. (2018, double/debiased
  ML): cross-fitting for nuisance parts. Used: held-out years as the folds (noise independent
  across years, eq. 16's `δₜₛ` strengthened to independence, no distribution), the exact statement
  `integral_heldOutScore` (selection cannot inflate the held-out score), both caveats as stated
  (`integral_min_score_le` for the second curse).
- **Data thinning / fission** (Leiner, Duan, Wasserman & Ramdas 2023, JASA, "data fission";
  Neufeld, Dharamshi, Gao & Witten 2024, JMLR, "data thinning"): split one observation into
  independent parts when its family is convolution-closed (normal with known variance, Poisson,
  gamma). An alternative to splitting by year when the history is short, but it needs the noise
  family: distribution layer only. Not used yet. **Gao, Bien & Witten (2024, JASA, "Selective
  inference for hierarchical clustering")**: tests of a gap between clusters chosen from the same
  data, conditional on the choice (normal model). The exact analogue of "merge iff the gap looks
  small"; a candidate for a selection-aware merge test. Not used yet.
- **Pre-test estimators.** Bancroft (1944); Judge & Bock (1978, *The Statistical Implications of
  Pre-Test and Stein-Rule Estimators in Econometrics*); Giles & Giles (1993, J. Econ. Surveys,
  review): estimating after a significance test of a restriction is never uniformly better than
  both the restricted and the unrestricted estimator, and is worse than both near the boundary.
  **Donoho & Johnstone (1994, Biometrika)**: hard thresholding's risk and its peak near the
  threshold. Used: the reduction of the merge to hard thresholding of the gap
  (`PreTest.integral_sq_pretest`) and the exact claim at the tie (Finding 43, every threshold).
  New here: the tie point `δ²(2 − m) = mV` with shrinkage `m = 1 − k` above the threshold, and the
  statement for the credibility predictor of each cohort (the factor `a²` is common, so all
  cohorts agree on the ranking).
- **Grouping papers of `notes/roadmap.md` §3.** Diao & Weng (2019, NAAJ 23(2), regression-tree
  credibility): grow by a credibility-adjusted loss, prune by cross-validation, i.e. they already
  use held-out error for the selection step. Campo & Antonio (2024, AAS 18(3), arXiv:2304.09046):
  cluster the levels of a hierarchical factor from embeddings / credibility estimates and choose
  the number of clusters by information criteria fitted on the same data; no selection correction.
  Used: Diao & Weng's pruning is the precedent for the app's criterion (cross-fitted score).

### 10y. Estimating the group variance in hierarchical credibility (2026-11-27; from memory, not fetched; §6.6 checked 2026-11-29, see §10ad)
For `GroupPoolWeights.lean` (PLAN G4). **Bühlmann & Gisler (2005), ch. 6**: hierarchical credibility
estimates the variance components bottom-up, a Bühlmann–Straub `τ̂²` within each group, pooled, then the
between-group variance from the spread of the group means minus their estimated noise; each step is a
moment estimator, unbiased for its weights but not chosen for least variance. **Nested ANOVA / Henderson
III / MINQUE** (Rao 1971; Searle, Casella & McCulloch 1992, ch. 5): locally best quadratic unbiased
estimators need the fourth moments (normal: second moments), so they are iterated (I-MINQUE = REML under
normality). Used: the pair form makes the choice a Gauss–Markov problem on the pair covariance table
(`pairPool_blue_optimal`), the MINQUE idea restricted to pools of pair estimators. New here: correlated
noise across cohorts is allowed (the pair estimator's cross term), and the class of unbiased pools is
explicit (`Σ b = 0`, `Σ_across b = ½`).

### 10z. Small crossed tables: negative and noisy variance estimates (2026-11-27, for S70)
From search results and earlier reads; the 1969 and 1992 texts not read in full.
- **Truncation.** Klotz, Milton & Zacks (1969), *Mean square efficiency of estimators of variance
  components*, JASA 64, 1383 (balanced one-way layout): the unbiased ANOVA estimator is inadmissible in
  mean squared error; its positive part and modified ML/REML estimators beat it, and the truncated
  ANOVA estimator is itself inadmissible. Our clip is that positive part, at the level of each variance
  (`ConeProjection.hsq_proj_le`: never further from the truth than the raw estimate).
- **REML, bounded at zero.** REML software (SAS `VARCOMP`, `lme4`) constrains components to `≥ 0`; for
  Dannenburg's crossed model Fung & Xu (2009; §8 above, read in full) report that ML/REML under
  normality beat Dannenburg's moment estimators in simulation. REML's estimating equations are
  quadratic in the data, unbiased for any noise family at the truth, so as a fit it needs no
  distributional assumption; only its weighting is normal-theory (I-MINQUE, §10y).
- **Shrinking an unbiased estimate.** For unbiased `θ̂` with variance `V`, the MSE-best multiple is
  `cθ̂`, `c = θ²/(θ² + V)` (the classical result behind Stein-type and "adjusted" estimators; Li &
  Lahiri 2010's adjusted REML, §10p, keeps `τ̂² > 0` by a different route). With `V > θ²` the
  estimate's noise exceeds its value, `c < 1/2`, and truncation alone leaves most of the error.
  The plug-in `ĉ` is not optimal; S70 tests it.
- **Not found:** a study of crossed credibility estimators on tables as small as 2×2; the actuarial
  sources (Dannenburg 1995, Goulet 1998 §8.3) report only a large coefficient of variation.
- Used in S70: REML on the cell means with the noise table plugged in, and the plug-in shrink, both
  against the default (inverse variance, clip).

### 10aa. Estimating the variance of a sample variance (2026-11-28, for `VcW.lean`, G1a; from memory, not fetched)

- **Classical result.** The unbiased estimator of `Var s²` for iid samples is a combination of the fourth
  sample moment and `s⁴` (Fisher's k-statistics and polykays; Cho, Cho & Eltinge 2005, "The variance of
  sample variance from a finite population"). With `m₄ = Σ(xₜ − x̄)⁴/n`, it is equivalent to `W̃` of Finding 47
  (`(T−1)³/(T(T−2)(T−3))·W − 2σ̂⁴/(T(T−3))`), and it needs `T ≥ 4`.
- **Used here.** The idea (match the `σ⁴` and `κ` parts of the expectation exactly), generalized to unequal
  volumes when the variance and cumulant profiles are known up to scale (`VcW.integral_vcWCorr`).
- **Not found:** the bias of the "variance of the yearly terms" estimate (the app's `Wⱼ`) in credibility
  texts. Bühlmann–Gisler §4.8 give the variance of `Sᵢ` only under conditional normality (eq. 4.23, see
  the B&G entry below); credibility for variances (`ζⱼ`) is the hierarchical variance-component idea one
  level up (literature §10y).


### 10ab. The Hachemeister data as a benchmark (2026-11-28, for S85; from memory, not fetched)
- *Used.* Hachemeister (1975) introduced the data (5 US states, 12 quarters of bodily-injury average
  claims) for regression credibility with state trends. The R package `actuar` ships them (Dutang,
  Goulet and Pigeon 2008, JSS 25(7), and its credibility vignette), and its `cm()` Bühlmann–Straub fit
  is the reference our `fitBS` reproduces (S85). Bühlmann and Gisler (2005, ch. 8) and Dannenburg, Kaas
  and Goovaerts (1996) use them for regression credibility; Frees, Young and Luo (1999, IME 24) refit
  them as longitudinal data, with serially correlated errors within a state.
- *Not found (to check from full texts).* A fit with errors correlated *across* states in the same
  quarter. Frees et al. correlate within a state over time, the opposite direction. S85 suggests why it
  may not have been pursued: after a common trend, the cross-state correlation is ≈ 0 on these data.
- *Workers' compensation (S86).* Klugman (1992) gives 121 occupation classes × 7 years of payroll and
  permanent partial disability losses (NCCI); R's `insuranceData` ships them as `WorkersComp`, with Frees,
  Young and Luo (2001, NAAJ 5(4), "Case studies using panel data models") as the panel-data reference, and
  CASdatasets has them as `usworkcomp`. (Earlier note "fit years 1–6, predict year 7": not so for Frees et
  al., below; Klugman's own split unchecked.)
- *Frees, Young & Luo (2001), NAAJ 5(4), 24–42, §4, pp. 33–35 read (owner's library copy, 2026-11-29; Table 4,
  p. 36, not seen).* Pure premium PP = losses per dollar of payroll, `n = 121`, `T = 7`. **Zero cells dropped:**
  Table 3 has 111, 111, 111, 113, 113, 110, 109 classes per year (778 cells), minimum PP > 0; our
  `studies/data/workerscomp.csv` gives exactly these counts and unweighted means (0.0216 … 0.0151) for the
  cells with losses, so the 69 zero-loss class-years (and the three loss-free classes of S86) are not in
  their fit. Year 7's low mean (0.0151) is not commented on ("no clear time trends"). Larger-PP classes vary
  more (Fig. 8); logs even this out (Fig. 9), but residuals against payroll still fan out (Fig. 10), so they
  weight by payroll. Models (Table 4): random intercept, YEAR as random slope / fixed effect / both, on LnPP
  and PP. Best fit: LnPP with a random YEAR slope, payroll-weighted, serially uncorrelated errors. On PP the
  plain model `PPᵢₜ = α₁ᵢ + β₁ + εᵢₜ(PAYROLLᵢₜ)^(−1/2)` (4.2) is preferred: YEAR as a fixed effect
  insignificant, larger information criterion than YEAR-random on LnPP, simpler, and "the classic actuarial
  model proposed by Bühlmann and Straub (1970)". REML; credibility estimates `PP_{i,T+1} = 0.016 + α₁ᵢ,BLUP`,
  fitted on all seven years (no held-out year).
  - **For us.** (1) Their verdict (BS is enough) agrees with S90 (corrBS's held-out gain within bootstrap
    noise). (2) YEAR enters only as a linear trend or a random per-class slope; a common effect per year
    (our year index 0.99 … 0.72, which ρ̂ picks up, S86) is not tried. (3) "Larger PP varies more" is the
    variance-function reading of S87 (`p̂ = 1.09`): variance ∝ mean·/payroll, so per-class variances
    (corrBS's gain on small classes) have a mean-driven part a variance function could carry with two
    parameters. (4) Zero cells: dropping them biases the rates up for loss-light classes; S86 keeps them,
    and the loss-free classes need a floor (S86 edge case), not exclusion.
  (5) S91 tests (3): σⱼ² = φ·(BS rate)ᵖ fitted by the gamma estimating equations of joint mean–dispersion
    modelling (McCullagh & Nelder 1989, *Generalized Linear Models*, §10.5; from memory, not fetched) gives
    p̂ = 1.75 and no held-out gain; the mean-driven part is real for large classes only.

### 10ac. Reference titles checked for the paper's bibliography (2026-11-29, web search; abstracts and listings only)
`paper/references.tex` marked eleven entries "title not checked"; nine are now confirmed from publisher,
RePEc, CAS or IIASA listings: Cossette & Luong (2003, IME 32(2), 281–293: *GLS estimators for covariance
parameters for credibility regression models with moving average errors*; secondary sources describe it as
WLS), Datta, Ghosh, Steorts & Maples (2011, Test 20(3)), Fung & Xu (*Estimation and robustness of linear
mixed models in credibility context*, Variance 4(1), dated 2009 by the journal, 2010 elsewhere), Happ, Maier &
Merz (**2014**, not 2011 as cited before; Variance 8(1)), Jewell (1973, ORC Report 73-7, Berkeley), Jewell (1975,
IIASA Research Memorandum; no Giornale version found), Lo, Fung & Zhu (2006, IME 39(1), 99–113; their ASTIN
paper is 2007, 37(2)), Schnapp, Driscoll, Zacharias & Josephson (2000, CAS Forum Winter, *Ratemaking
considerations for multiple peril crop insurance*), Styan (1983, Acta Univ. Tamper. Ser. A 153). Yang & Wang
(2024): title and authors checked 2026-12-01 (entry above). Ebrahimzadeh, Ibrahim, Jemain & Kılıçman (2013),
*Claim dependence induced by common effects in hierarchical credibility models*, CSTM 42(18), 3373–3400,
doi 10.1080/03610926.2011.625487 (OpenAlex, 2026-11-29); not read.

### 10ad. Bühlmann & Gisler (2005): contents, §4.8–4.9, §6.6 (owner's photos, 2026-11-29)
Read: table of contents (pp. XV–XVIII), pp. 94–96, 162–163 and the end of 164–165. Not seen: p. 93 (start
of §4.8, eq. 4.22), the start of p. 164 (end of step ii, step iii for `τ₂²`).
- *Chapters (contents).* 4 Bühlmann–Straub (§4.8 estimation of `σ²`, `τ²`, p. 93; §4.9 empirical
  estimator, p. 95); 5 large claims (semi-linear credibility with truncation); 6 hierarchical (§6.6
  estimation, p. 162); 7 multidimensional (§7.3 multidimensional BS, p. 177; §7.3.5 its estimation,
  p. 185; §7.4 data compression); 8 regression (§8.3.2 Hachemeister, p. 205; §8.4 linear trend, p. 208);
  **9 evolutionary models and recursive calculation (§9.5 Kalman filter, p. 230)**; 10 *multidimensional*
  evolutionary models (§10.4 a collective with joint and individual movements, §10.6 decomposition
  into an individual and a common component). So a random-walk/AR(1) level is ch. 9 (the paper said
  ch. 10; corrected). Ch. 10.4/10.6 (common movements of a collective) is the evolutionary cousin of our
  period shocks; not read.
- *`σ²` (§4.8, eqs. 4.23–4.24).* `Sᵢ = (n−1)⁻¹ Σⱼ wᵢⱼ(Xᵢⱼ − Xᵢ)²`. Optimal pooling weights would be the
  precisions `(E[(Sᵢ − σ²)²])⁻¹`, which "depend on moments up to the fourth order ... this line of
  thinking is not helpful". Under conditional normality (4.23): `E[(Sᵢ − σ²)²] = 2/(n−1)·E σ⁴(Θ) +
  E[(σ²(Θᵢ) − σ²)²]`, the same for every `i`, so equal weights: `σ̂² = I⁻¹ Σ Sᵢ` (4.24), unbiased and
  consistent; "other weights which would be better in a multitude of situations are not known".
  - **For us.** (4.23) is exactly `VcKappa.zeta_eq`'s `β² + Wⱼ` with `κ = 0`: `Wⱼ = A(σ̄⁴ + β²)`,
    `A = 2/(n−1)` for equal volumes (`coefA_const`). `VcKappa` adds the fourth-cumulant term `Cκ`,
    `C = 1/(nw)` for equal volumes, distribution-free: with skewed claims (compound Poisson) the noise of
    `Sᵢ` *does* depend on `i` through the volume, which is what B&G call unknown. B&G's verdict (fourth
    moments need new structural parameters) is S89's open point (`κ̄` not estimable from aggregate data).
    Precedent to cite: the normal case is B&G's (4.23); the volume term and `ζⱼ` are ours.
- *`τ²` (§4.8, eqs. 4.25–4.27).* Equal `w_i•`: `T − σ̂²/w_i•`. General: `T = I/(I−1)·Σ (w_i•/w••)(Xᵢ − X̄)²`,
  `τ̂² = c·(T − Iσ̂²/w••)`, `c = (I−1)/I·{Σ (w_i•/w••)(1 − w_i•/w••)}⁻¹` (4.26): unbiased; consistent if no
  risk dominates (`Σ (w_i•/w••)² → 0`, proof in De Vylder & Goovaerts [DG81]); may be negative, then
  `max(·, 0)` (4.27), "no longer unbiased". This is the estimator our `fitBS` and `Model.tauHatBS_*`
  (Finding 49) use; matches.
- *§4.9.* Empirical estimator `α̂ᵢ = w_i•/(w_i• + κ̂)`, `κ̂ = σ̂²/τ̂²`, `μ̂₀ = Σ α̂ᵢXᵢ/Σ α̂ᵢ`; if `τ̂² = 0`,
  `μ̂₀ = Σ (w_i•/w••)Xᵢ`. `κ̂ = c⁻¹(w••/I)(F − 1)⁻¹` (4.28) with the ANOVA `F = [SS_b/(I−1)]/[SS_w/(I(n−1))]`:
  credibility is zero iff `F ≤ 1`. The truncation is a hard threshold on an F statistic, the pre-test
  reading of `PreTestNormal` (Finding 43) one level down (shrink to the collective iff no detectable
  difference).
- *Hierarchical (§6.6, pp. 162–163).* `μ₀` by the homogeneous estimator; "for the two lowest levels"
  (`σ²`, `τ₁²`) estimators analogous to BS, "for the higher levels ... another approach will be
  recommended" (p. 164, not seen). `σ̂² = S = Σᵢ (nᵢ − 1)/(n• − |I|)·Sᵢ` (pooled by degrees of freedom;
  unequal `nᵢ` allowed here, unlike 4.24). `τ₁²`: per node `h`, the BS estimator (4.26) on the risks
  under `h`, `T̂ₕ⁽¹⁾ = cₕ{|Iₕ|/(|Iₕ|−1)·Σ (w_i•/zₕ)(Bᵢ − B̄ₕ)² − |Iₕ|σ̂²/zₕ}`, unbiased given `Φₕ`; then
  combined over `h` (the choice is on p. 164). Step iv (p. 164, seen): `T⁽³⁾ = c{|G|/(|G|−1)·Σ_g
  (w_g⁽³⁾/z⁽³⁾)(B_g⁽³⁾ − B̄⁽³⁾)² − |G|·(lower-level part)/z⁽³⁾}`, the BS form (4.26) applied to the level-3
  statistics with the **credibility weights** `w_g⁽³⁾` of Thm 6.4 (not volumes) and the same `c`;
  unbiased only with `σ²`, `τ₁²`, `τ₂²` known, so the estimates from steps i–iii are plugged in, then
  `max(·, 0)`. Step iii (`τ₂²`) is evidently the same at level 2. So the "other approach" for higher
  levels is: BS estimator on the next level's sufficient statistics, credibility-weighted, plug-in,
  truncate; "bottom-up ... in parallel with the sufficient statistics".
  - *General remarks (pp. 164–165).* Parameters grow with the number of levels: "be parsimonious".
    Per-group constants (`σᵢ²`, `τ₁ₕ²`) instead of the averaged components would give stabler groups
    more weight, but "the imposed estimation error would typically offset the 'theoretical'
    improvement", as in the BS remarks on pp. 85–86 (not seen).
  - **For us.** (1) `GroupPoolWeights`: B&G's between-group estimate is a plug-in, unbiased only at
    known lower-level parameters and with weights fixed by Thm 6.4; ours is an exactly unbiased pool
    of pair estimators with the least-variance weights (`pairPool_blue_optimal`), and allows noise
    correlated across cohorts. Both stay new. (2) The per-group-constants remark is B&G's binary
    choice (averaged vs separate); our variances by credibility (`ζⱼ`, S17, `VcKappa`) is the blend
    between the two, and S10/S16 are the two ends' failures, matching their warning.
  - *Exercise 6.1 (p. 165):* a small real-looking table, 6 risk groups, own company vs industry
    (`Xᵢ`, `σᵢ²`, `w_i•`): a two-level hierarchical example; a possible app or test fixture.

### 10ae. Stein (1999), *Interpolation of Spatial Data*, §3.2 and §3.5 (owner's photos, 2026-11-29)
Read: contents (pp. xiii–xvii), pp. 59–61 (§3.2 Finite sample results), 66–67 (start of §3.5). Ch. 4 is
asymptotic (equivalence of Gaussian measures); the earlier "ch. 4" citation was wrong.
- *Setting.* Any second-order structure, true `(m₀, K₀)`, presumed `(m₁, K₁)`, no distribution. Condition
  (3): `0 < a = inf E₁h²/E₀h² ≤ sup E₁h²/E₀h² = b < ∞` over all linear combinations `h` (for matrices:
  the extreme generalized eigenvalues of `K₁` against `K₀`).
- *(4), presumed MSE:* `a ≤ E₁e₁²/E₀e₁² ≤ b` for the pseudo-BLP's error `e₁`; "not possible to sharpen".
- *Theorem 1 (after Cleveland 1971), efficiency:* if `m₀ = m₁ = 0` and (3), then
  `E₀e₁²/E₀e₀² ≤ 1 + (b − a)²/(4ab) = (a + b)²/(4ab)` for every predictand. Proof: projections, reduction
  to a two-dimensional space, Kantorovich (Rao 1973, p. 74); Cleveland shows it cannot be sharpened
  without restricting the space of predictors. Since `b − a` enters squared, a slight misspecification
  (`a = 1 − ε`, `b = 1 + ε`) costs `≈ ε²` in efficiency but `ε` in the stated MSE; (6): if `K₁ ≤ K₀`
  everywhere, `E₀e₁²/E₁e₁² ≥ E₀e₁²/E₀e₀² ≥ 1`. "Misspecifying the covariance has a greater impact on
  evaluating MSEs than on efficiency of point predictions" (Starks & Sparks 1987).
- *§3.5 (first pages):* asymptotic, infill: what matters is the high-frequency (principal irregular)
  behaviour of the covariance; examples where `K₁ = K₀/2` still gives efficiency ≈ 1. Not our setting.
- **For us (Findings 19, 20).** The two-sided bound `(a + A)²/(4aA)` with `a`, `A` taken separately is
  Stein's Theorem 1 / Cleveland (1971), not new. What remains new: (i) the version with an *estimated*
  collective mean (BLUP with GLS `μ̂`, the blend; Stein's theorem has known zero means); (ii) the credibility
  parameterization: for Bühlmann–Straub as the working model, `a = 1 − δ₋`, `A = 1 + δ₊` from the noise
  correlation matrix alone, free of `τ²` and the noise variances (the common `τ²I` only pulls the ratios
  toward 1); (iii) sharpness *within* credibility models for equal correlations (attained as `τ² → 0`) and
  the damped working model, where Cleveland's sharpness is over all problems; (iv) the counterexample that
  the one-sided `δ = r` does not suffice (Finding 20). Stein's (4) is a second practical point not yet in
  the paper: Bühlmann–Straub's *stated* MSE on correlated cohorts is off by up to the factor `1 ∓ δ`, first
  order, while its efficiency loss is second order.


### 10af. Credibility by claim-size layers (2026-11-29, owner's idea: blend each layer separately)
- *Clark (2011), "Credibility for a Tower of Excess Layers", CAS E-Forum Winter 2011 vol. 2 (also Variance;
  read in full, open copy).* One account, a tower of XL layers: experience rating per layer, exposure rating
  from a Pareto curve, and the lower layer's experience times a curve relativity as a third estimator of the
  next layer; minimum-variance weights `∝ Σ⁻¹1` (his 2.11), written recursively up the tower. Parametric
  (single-parameter Pareto, delta method for the curve's uncertainty); "vertical" borrowing, no cohorts.
- *Robbin (2013), "The Theory of Split Credibility", Variance 7(1), 29–… (open copy; abstract, intro and
  conclusion read).* Primary/excess split as in the NCCI experience-rating plan, collective risk model. Asks why
  a split should beat unsplit credibility; finds that with optimal split credibilities it may or may not do
  appreciably better, and that optimal split values can be negative, above 1, or inverted (excess above primary);
  calls for a stronger justification. His split is one weight per layer, each layer's own data only.
- **For us.** Layers make the level a vector (`CoreVector`, P = layers): `μ̂ + Z(μ̂ⱼ − μ̂)`. Unsplit = Z = z·11ᵀ-type
  use of the total only; Robbin's split = diagonal Z; the full matrix Z (B&G ch. 7; Clark's vertical borrowing,
  but distribution-free and across cohorts) is optimal for every premium `aᵀμⱼ` in the Loewner order
  (`CoreVector.bestZ_optimal_dotProduct`), so it dominates both and cannot misbehave in Robbin's sense of losing
  to unsplit. Layer moments from claims (`ΣY_ℓY_m/Σw`, capped fourth moments) are distribution-free. Not yet
  checked: B&G ch. 5 (semi-linear credibility with truncation) and ch. 7 examples; Gillam (1989, 1992) on the
  NCCI split; Mashitz & Patrik (1990), Cockroft (2004), Marcus (2010).
- *Lindskog & McNeil (2003), "Common Poisson shock models: applications to insurance and credit risk
  modelling", ASTIN Bulletin 33(2), 209–238 (open copy at casact.org; abstract only).* Counts of several loss
  types driven by shared Poisson shocks (dependent counts), optionally dependent severities. **For us**
  (Finding 54): at the moment level only `cov(N_a, N_b)` between band counts correlates the bands' noise; their
  common shocks are the case `cov > 0`, band-specific overdispersion is harmless.
- *Poisson thinning / marking theorem* (classical; e.g. Klugman, Panjer & Willmot, *Loss Models*, the
  compound-Poisson splitting by claim size). A compound-Poisson cell split by disjoint size bands gives
  *independent* band totals, not only uncorrelated ones. **For us** (Finding 62): independence of the bands is what
  makes the fitted diagonal and off-diagonal moments uncoupled, so Finding 61's cross term is zero there; used as
  an assumption (`Layers.integral_splitPrice_le_of_indep`), not proved in Lean.
- *Second moments of a sample covariance matrix* (Anderson, *An Introduction to Multivariate Statistical
  Analysis*, the Wishart covariance `Cov(Wᵢⱼ, Wₖₗ) = (ΣᵢₖΣⱼₗ + ΣᵢₗΣⱼₖ)/n`; with non-normal data plus a
  fourth-cumulant term, as `Cumulants.variance_sampleCov` proves for one entry). **For us** (Finding 63): plugged
  into the Kackar–Harville / Prasad–Rao first-order price (`g₃`) of the matrix blend, it gives the closed form
  `(P + 1)q/(J − 1) + …` (`Layers.integral_plugInPrice_closed`); the multivariate Fay–Herriot MSE approximations
  (Datta et al. 1991; Benavent & Morales 2016) are the same mechanism for REML/ML fits, not for the matrix blend
  against split.

### 10ag. How LGPIF is modelled and scored (2026-11-30, for S97, PLAN root issue (c))
- *Frees, Loss Data Analytics* (open textbook, OpenActTexts repo read 2026-11-30): ch. "Premium Foundations",
  §"Selecting a Premium": the ordered Lorenz (performance) curve and its Gini statistic for choosing between premium
  bases on held-out data, with a standard error (Frees, Meyers & Cummings 2011, JASA 106; 2014, JRI 81, from
  OpenAlex metadata). ch. "Model Selection": out-of-sample validation and cross-validation, absolute error
  "preferred because of the skewed nature of the data". The repo's `Data/` has only `PropertyFundInsample.csv`
  (2006–2010), `CLAIMLEVEL.csv`, `Insample.csv`: no 2011 file.
- *Shi & Zhao, "Enhanced pricing and management of bundled insurance risks with dependence-aware prediction using
  pair copula construction"* (arXiv 1805.07301 v2, 2023; J. Econometrics 2024; read §5–6). LGPIF claim counts by
  peril (water, fire, other), 1,019 entities, 2006–2010 to fit, **2011 held out**; count GLMs (zero-one inflated NB)
  with entity type, alarm credit, coverage; temporal dependence by D-vine copulas (the experience-rating part);
  scored by ordered Lorenz curves and Gini indices with a constant base (segmentation) and with one score as base
  for the other (ratemaking). Alarm credit not predictive, coverage strongly. The same group: Shi & Yang (2018,
  JASA 113, pair copulas for experience rating), Lee & Shi (2019, IME 87, dependent frequency–severity, longitudinal),
  Frees, Lee & Yang (2016, Risks 4(1):4, multivariate frequency–severity; MDPI copy blocked, not read).
- *Wüthrich, "Model selection with Gini indices under auto-calibration"* (arXiv 2207.14372; Eur. Actuar. J. 2023;
  read §1–2, abstract): the Gini index is rank-based, not a consistent score in general; it is strictly consistent
  only within auto-calibrated models. So a Gini comparison needs a calibration check beside it.
- *Zhao & Poudyal, "Credibility theory based on winsorizing"* (arXiv 2306.09507; Eur. Actuar. J. 2024; abstract
  and §6 skimmed): Bühlmann credibility on winsorized losses, illustrated on 2010 LGPIF claims by entity type
  (parametric scale-shape families). The robust route of §10l for the large claims that dominate MSE here.
- *GLM + credibility:* Ohlsson (2008, §10r) and B&G ch. 8: a GLM for the tariff, credibility for the entity's
  residual relativity with volume = expected loss; Ohlsson & Johansson (2010) ch. 4 (from memory, not fetched).
- **For us (S97).** Used: Frees' ordered Lorenz/Gini (within held-out year; bases coverage, GLM, fund premium),
  Shi & Zhao's covariate set and two Gini readings, Ohlsson's relativity blend, Wüthrich's caveat (quintile
  pred/act beside Gini). Added: the Poisson deviance as a consistent score, since MAE's minimizer on zero-heavy
  data is 0. Not seen in what was read: layer- or band-wise credibility on GLM relativities (S97's split and matrix).
- **By coverage (S109, 2026-12-02).** The six coverages (BC, IM, PN, PO, CN, CO) with amounts and yearly claims, as in
  Frees, Lee & Yang (2016), are in the CRAN package `assessor` (`LGPIF`, GPL ≥ 3; read via its GitHub mirror
  cran/assessor; its docs call the amounts logs, they are $M). Shi & Zhao split BC by peril instead (one volume).
  Used: the multivariate Bühlmann–Straub of B&G ch. 7 with per-coverage volumes and missing coverages as missing
  components; not seen in what was read: a held-out test of cross-coverage credibility on these data.
- **Volume and large claims (S110–S111, 2026-12-02; abstracts and search excerpts only, not fetched).**
  Bühlmann–Straub takes the noise as `σ²/v` for a given volume `v` (Loss Models §18.6; B&G ch. 4); a power of the
  exposure appears in a credibility curve `Z = n^α/(n^α + k^α)` (arXiv 2609.03106) and as a test of the exposure
  exponent (arXiv 2606.08692); Tweedie variance functions (Ohlsson & Johansson) scale with the mean, not the volume.
  Large claims: Gisler (1980) truncates all claims at one portfolio level chosen to minimise MSE (semi-linear
  credibility, after De Vylder 1976); an explicit asymptotic optimal truncation point, EJOR 298 (2022) 752–768;
  contract-dependent trimming, Künsch (1992) and Gisler & Reinhard (1993, robust credibility); excess claims treated
  apart, Dornheim & Brazauskas (2011). Used: `v^α` with α fitted per coverage, and Gisler's portfolio cap chosen by
  inner cross-validation rather than his MSE formula (cell totals only, no claim sizes outside BC).
  *Added for S112 / Finding 66 (search abstract only, not fetched):* the EJOR paper is Cheung, Yam & Zhang (2022),
  *Satisficing credibility for heterogeneous risks*, EJOR 298(2), 752–768: an explicit optimal truncation point, up
  to a slowly varying function of the sample size, under regular variation (extreme value theory), Bühlmann setting;
  Gisler (1980) had left the point to be found ad hoc. Used: neither formula; Finding 66 gives the exact first-order
  condition from the pathwise slope `dL/dc = N(c)`, moments only, and compares.

### 10ah. Shrinking a fitted regression predictor (2026-11-30, for S98; from memory, not fetched)
- Copas (1983), *Regression, prediction and shrinkage*, JRSS B 45(3), 311–354: a least-squares predictor
  over-fits new data; shrink it toward the mean by `K ≈ 1 − (p − 2)/(p F)`, F the regression F statistic (a
  James–Stein factor for prediction). Copas (1986, JRSS B 48, "On the robustness of shrinkage predictors ... to
  differences between past and future data", OpenAlex metadata only): the factor when the future differs.
- van Houwelingen & le Cessie (1990), *Predictive value of statistical models*, Stat. Med. 9, 1303–1325: the same for
  GLMs, heuristic `γ = (χ²_model − df)/χ²_model`; in clinical prediction the "calibration slope", also by cross-
  validation (Steyerberg, *Clinical Prediction Models*).
- Ridge / lasso GLMs in ratemaking (e.g. Semenovich 2010, CAS, convex optimization in premium rating, metadata only)
  need a penalty chosen by cross-validation; GLMMs (Ohlsson 2008) treat a rating factor's levels as random, with
  the variance component estimated.
- **For us (S98).** `γ = (χ² − k)/χ²` is the `1 − 1/F̄` form of a credibility factor (literature §10ad: B&G's
  truncation as an F test). Used: Copas / van Houwelingen with a clustered sandwich χ² (distribution-free) and with
  the model χ², and γ by inner cross-validation. Not seen: a credibility treatment of the order "tariff shrink, then
  experience blend" as one two-level `K`.
- *Added for S99 / Finding 55 (from memory, not fetched).* Zellner (1986), the g-prior `Γ = g(XᵀX)⁻¹`, in *Bayesian
  Inference and Decision Techniques* (eds. Goel & Zellner): the posterior mean is `g/(1 + g)` times least squares.
  George & Foster (2000), *Calibration and empirical Bayes variable selection*, Biometrika 87(4), 731–747: `g` by
  empirical Bayes. DerSimonian & Laird (1986), Control. Clin. Trials 7, 177–188: the heterogeneity statistic `Q`
  and the moment estimator `(Q − df)/…` of a between-study variance, here with years as the studies. Copas (1986,
  above): shrinkage when the future differs from the past, the case `γ_Q` covers. B&G (2005) ch. 8: Hachemeister's
  collective regression estimated with the credibility weights, the `Γ⁻¹ = 0` case of Finding 55 (A).
- *Added for S103 / Finding 60 (searched 2026-11-30).* Shao (1993), *Linear model selection by cross-validation*,
  JASA 88, 486–494, and Shao (1997, Statistica Sinica 7): leave-one-out CV is inconsistent between nearly equal
  models; the usual explanation is that the held-out noise in the loss difference is of the same order as the
  true difference. Arlot & Celisse (2010, Statistics Surveys; arXiv 0907.4728) survey it. Forecast comparison:
  small-sample size and power of Diebold–Mariano (Harvey, Leybourne & Newbold 1997; Coroneo & Iacone 2020,
  J. Appl. Econometrics). Not seen: the bound of one year's effect size by √(M̄W/(cσ²)) for credibility fits, the
  first-order-noise against second-order-signal argument made explicit (Finding 60).

### 10ai. How US crop insurance rates counties: credibility and spatial correlation (2026-12-01, for S106)
- **RMA's own method:** Coble, Knight, Goodwin, Miller & Rejesus (2010), *A Comprehensive Review of the RMA APH and
  COMBO Rating Methodology*, final report to RMA (rma.usda.gov, fetched; §3.4.3 read). County unloaded rate = a
  credibility blend of the county's capped loss cost ratio (LCR, indemnity/liability, losses censored at the 80th
  percentile of the county's history, CAT indemnity removed) with the LCR of its **county group** ("circle": the
  counties that border or corner it). Fixed 60/40 weights until 2006, then (Milliman's recommendation) Bühlmann
  `Z = P/(P + K)`, `P` = net acres, `K = v/a`, `v` the county's own year-to-year variance, `a` the variance of the
  county means within the group. A decision tree: Bühlmann if the county has ≥ 6 consecutive recent years, ≥ 5
  exposure units and a non-zero indemnity; else 0% credibility (group rate) if the group qualifies; else
  "subjective". So: BS with a per-county `v` (our per-cohort σⱼ², S86), the complement a local group mean, not a
  GLS mean; no correlation between counties in `K`, though §2 of the review names the spatial correlation of
  weather. Losses can reach a county in a neighbouring state through the circle.
- **Schnapp, Driscoll, Zacharias & Josephson (2000)**, *Ratemaking considerations for multiple peril crop
  insurance*, CAS Forum Winter, 159–192 (casact.org, fetched; "spatial credibility", pp. 185–191 read). Exactly
  the two kinds of dependence of S106: a variogram of county pure premiums by distance (levels, `f`) and the
  "intertemporal correlation" of a county's experience with its neighbours by distance (noise, `g`; their Chart 26,
  average over counties, Iowa corn). `X_iu = m + R_i + Q_iu`, normal equations for the full linear predictor;
  `f` and `g` binned by distance (0–50, 50–100, … miles), constant coefficients on a grid as a refinement of the
  circle. No estimators beyond the binned averages, no year effect (their `g` includes the common year shock, as
  our "no year effect" row of S106), no hold-out. **Used:** the binned-by-distance correlation as the description
  (S106 part 1) and the framing of levels against noise; their predictor is our BLUP with a distance-structured `K`.
- Poon (2013) and **Poon & Lu (2015)** (§10q): the same model with estimators (pair estimators pooled by distance
  class = S106's binned ρ̂) and a parametric covariogram fitted by WLS; motivated by crop insurance but no
  held-out score on real data that we have seen.
- **Spatial smoothing in agricultural economics** (search results, not read): Ker & Goodwin (2000, AJAE),
  empirical Bayes weights for borrowing yield data from neighbouring counties; Park, Brorsen & Harri (2019, AJAE
  101(1), 330–351), Bayesian kriging of county yield densities; Woodard, Sherrick & Schnitkey (around 2011),
  *A spatial econometric analysis of loss experience in the U.S. crop insurance program* (J. Risk Insur.):
  positive spatial correlation of county loss ratios in 12 corn states, cross-subsidies up to 26% of premium;
  Liu & Ker (2023, AJAE), historical weather in rating (county LCRs, Illinois/Iowa). These smooth **levels**
  (densities, loss ratios); the noise correlation enters only as a nuisance. None removes a state year effect
  before measuring it, none notes that removing it forces the mean residual correlation to `−1/(J − 1)` (S106).
- **Gneiting (2013)**, *Strictly and non-strictly positive definite functions on spheres*, Bernoulli 19(4)
  (not fetched; known result): the exponential `exp(−d/R)` of great-circle distance is a valid correlation on the
  sphere for every `R`. **Used** in S107 so that the fitted distance correlation needs no PSD projection.
- **For us.** What is used: RMA's practice as the benchmark (BS per county, complement = neighbours) and Schnapp's
  binned distance functions. What is not seen: a credibility treatment where the complement's error is
  correlated with the county's own noise (the circle's mean shares the county's weather), which is exactly the
  thesis's `cov(μ̂ⱼ, μ̂)` term; a held-out test of whether a distance-structured noise covariance gains.

### 10aj. One common correlation: diagonal plus rank one (2026-12-02, for `Equicorr.lean`; web search, abstracts only)
Lead 3 of the external review (PLAN "Parked"): with `Kᵢᵢ = τ² + σᵢ²`, `Kᵢₖ = ρσᵢσₖ`, `K = diag(τ² + (1 − ρ)σ²) + ρσσᵀ`.
- **Elton & Gruber (1973)**, constant-correlation model; **Ledoit & Wolf (2004)**, *Honey, I shrunk the sample
  covariance matrix* (J. Portfolio Mgmt), use it as a shrinkage target: sample variances, one average
  correlation. Same `diag + rank one` as our noise table without `τ²`. **Ledoit & Wolf (2003)**, J. Empirical
  Finance: Sharpe's single-index target `σ²_m ββᵀ + Δ`, the general `diag(d) + c·uuᵀ`.
- Minimum-variance portfolios under a single-index covariance have closed forms by Sherman–Morrison (standard;
  e.g. the long-only treatment of Kercheval et al., arXiv 2604.09986). Our GLS weights are the minimum-variance
  portfolio of `K`; the BLUP adds the target term.
- **Wen & Deng (2011)** (thesis ref `wen`): equal correlation between risks, credibility estimators by
  projection; from the abstract it is the levels that correlate, not the noise with unequal `σᵢ`.
- Yeo & Valdez (2006), Wen, Wu & Zhou (2009): a common effect is rank one *along 1*; it leaves the GLS weights
  and the BLUP unchanged (`glsWeight_add_rankOne`, `Crossed`'s `blupWeight_add_rankOne`). The loading `σ` is
  what makes the rank-one term matter.
- Searched "BLUP equicorrelated / compound symmetry / diagonal plus rank one / credibility": no source writes
  the credibility BLUP under heteroscedastic equicorrelated noise as a three-term blend.
- **Used:** Sherman–Morrison through the first-order condition (no inverse formula needed); the reading
  of `D⁻¹σ` as a single-index "market" mean. **New here:** the three-term form with weight
  `yⱼ = −zⱼρσⱼS/(1 + ρQ)` on the σ-weighted mean, and its collapse to the blend when the `σᵢ` agree.

### 10ak. The cost of the common shift under correlation (2026-12-02, for `BalanceShift.lean`; web search, abstracts only)
Lead 2 of the external review. Wang, Fuller & Qu (2008): the shift is the best benchmarked correction when the
base predictor is the BLUP (its error is uncorrelated with the discrepancy); Datta et al. (2011) the same for
posterior means. Bell, Datta & Ghosh (2013, arXiv 1304.1600) and Berg & Fuller (2018): the excess MSE of
benchmarking itself is `O(1/m)` in the Fay–Herriot model. Not seen: a bound on the shift's excess over the best
benchmarked correction when the base predictor is *not* the BLUP. **Used:** WFQ's zero-covariance argument.
**New here:** `κⱼ = cov(base − BLUP, D)`, so Cauchy–Schwarz bounds the excess by the base's own price
against the BLUP.

### 10al. A multiplicative tariff as a change of units (2026-12-02, for `RatioUnits.lean`)
Lead 1 of the external review. **Ohlsson & Johansson (2006)**, *Exact credibility and Tweedie models*, ASTIN
Bull. 36(1), 121–133 (casact.org copy, read §2–3): `E(Y|U) = mU`, `Var(Y|U) = φ(mU)ᵖ/w`; with weights
`w̃ = w m^(2−p)` (their 3.5) the ratios `Y/m` have `E Var = σ²/w̃`, `σ² = φE Uᵖ`, and the credibility estimator
of `U` is `z û + (1 − z)`, `û` the `w̃`-weighted mean ratio, `z = Σw̃/(Σw̃ + σ²/τ²)` (3.6–3.8); exact under a
conjugate prior, and from Bühlmann–Straub distribution-free (Ohlsson 2004). For `p = 1` it is B&G Cor. 4.15;
for `p ≠ 1` B&G's weight `m` differs from `m^(2−p)`. `m` estimated by a GLM with `U` as offset, iterated.
Ohlsson & Johansson (2004), CAS discussion paper (casact.org, fetched, not used beyond the setting). Ohlsson
(2006, SU report 2006:3, *Credibility estimators in multiplicative models*) and Ohlsson (2008, SAJ): blocked
host (su.se) or paywalled, not read. **Used:** the whole change of units. **New here:** none in the formula;
that the ratios carry the thesis's correlated noise and every core result (GLS weights, BLUP, balance) with
volumes `w̃`, and the Lean proof of the moments under any conditional law.

### 10am. Totals over correlated cohorts: systemic risk (2026-12-02, for S113, Finding 67; web search, abstracts only)
- **Miranda & Glauber (1997)**, *Systemic risk, reinsurance, and the failure of crop insurance markets*, AJAE
  79(1), 206–215 (paywalled; abstract and citing papers): yields correlated by weather make crop insurers'
  portfolios many times riskier than with independent farms (citing papers quote 10–50×, by comparison base);
  area-yield reinsurance as the fix. The variance identity `Var(Σ) = Σ Var·(1 + r(n_eff − 1))` is textbook (the
  design effect of cluster sampling, `1 + (m − 1)ρ`, Kish 1965; equicorrelated portfolio variance). **Used:** the
  framing (risk of totals, not rates). **New here:** the contrast with Finding 65 on the same data (the correlation
  cannot pay on rates but triples a six-county total's variance, S113) and its held-out measurement.

### 10an. Credibility for variances (2026-12-03, for `notes/variance-blend.md`, Finding 68)
Read in full: Künsch (1992) and Gisler & Reinhard (1993) (open copies on casact.org). The rest is from
abstracts and search listings only.
- **Gisler (1980)**, *Optimum trimming of data in the credibility model*, Mitt. SAV 80(3), 313–326 (ETH thesis
  6556). Not found open; known through Künsch's summary: all claims are truncated at one portfolio-wide
  level chosen to minimise MSE. Already used as the semi-linear premium in Finding 66. **Used:** a cap `M`
  bounds the capped cell's `κ₃ ≤ Mσ²` and `κ₄ ≤ M²σ²` (the note's §4).
- **Künsch (1992)**, *Robust methods for credibility*, ASTIN Bull. 22, 33–49. Credibility on an M-estimator
  of scale `T` (Huber-type `χ`, cuts `c₁, c₂`) in place of `X̄`, i.e. truncation at a data-dependent point per
  contract. The credibility factor uses the influence-function variance `n⁻¹E[IF²]` averaged over the
  portfolio. Robustifies the *mean*. It says nothing on credibility for the variance itself, except that excess
  claims inflate the within-contract variance and so shrink `z` for everyone.
- **Gisler & Reinhard (1993)**, *Robust credibility*, ASTIN Bull. 23, 117–143. With volumes, the trimming point
  scales as `(1 + c·Vᵢⱼ^(−1/2))Tᵢ` (eq. 32), and the credibility weight is `αᵢ = VᵢvT/(VᵢvT + uT)` with
  `uT = N⁻¹Σᵢ uᵢ`, the per-risk noise **averaged over risks** (eqs. 37, 41.1). They say a strict treatment
  with unequal volumes is "unfeasible". **Used:** the precedent that the noise in `z` is the collective
  average, not the risk's own (the root of the own-data `Wⱼ` failure).
- **Bühlmann & Gisler (2005)** §4.8 (eq. 4.23, see §10ad): the normal-case noise of `Sᵢ`. The fourth-moment
  route is called "not helpful". Ch. 7 (multidimensional credibility): the tool the note uses, with
  `(X̄ⱼ, σ̂ⱼ²)` as the two-dimensional statistic.
- **Yong, Zeng & Zhang (2025)**, *Credibility theory for variance premium principle*, NAAJ 29(1), 11–43.
  A credibility estimator of a linear combination of the hypothetical mean and the process variance. Abstract
  only; probably uses the sample mean and sample variance jointly. **Closest prior art** for the joint blend;
  check before calling it new. Our additions, if theirs lacks them: volumes and the compound-Poisson cumulant
  profile (`C ≥ 1/W`, `Cov = κ₃/W`), the ordering `ζ < Z`, the large-volume limit (the share `ρ²`).
  Wen & Liu (2026, §10l): the process variance alone.
- **Small-area estimation shrinking means and variances**: Dass, Maiti, Ren & Sinha (2012, Survey Methodology
  38); Maiti, Ren & Sinha (2014, Scand. J. Stat. 41, 775–790); Sugasawa, Tamae & Kubokawa (2017, arXiv
  1507.05179); You & Chapman (2006, Survey Methodology 32), sampling variances with `n − 1` degrees of freedom.
  Joint hierarchical models (EM or Bayes) for normal data. The variance is shrunk as a separate parameter, not
  through a mean–variance covariance. Not used beyond the framing.
- **Generalized variance functions** (Wolter 2007, *Introduction to Variance Estimation*, ch. 7; SAIPE; You &
  Hidiroglou 2023, JOS): survey variances smoothed by a fixed law in the mean and size, e.g. relvariance
  `a + b/X`. This has our noise's form (`2/(T − 1) + r₄/n`). As a smoother it imposes `ρ = 1` (S89 "κ rel",
  S91); the joint blend estimates how far the law holds.
- **limma** (Smyth 2004, SAGMB 3): empirical-Bayes moderated variances,
  `s̃² = (d₀s₀² + d s²)/(d₀ + d)`, weights by degrees of freedom. This is the `A`-term-only (normal) case of
  `ζⱼ`, with no volume term and no mean link.
- Not found: a credibility for the variance that uses the cohort's mean, with volumes. On this evidence the
  joint blend with the moment-layer noise is new, pending the Yong–Zeng–Zhang check.

### 10ap. Exact credibility and quadratic credibility (2026-12-04, for Finding 70; SciSpace abstracts only)
- **Jewell (1974)**, ASTIN Bull. 8; **Kaas, Dannenburg & Goovaerts (1997)**, ASTIN Bull. 27 (weighted, BS);
  **Ohlsson & Johansson (2006)**, *Exact credibility and Tweedie models*, ASTIN Bull. 36: with the natural conjugate
  prior, BS is the exact Bayes premium for Tweedie models (Poisson, gamma, compound Poisson–gamma), volumes included.
  **Used:** the counterexample of Finding 70 (no predictor beats BS there, so neither does the joint blend).
  Diaconis & Ylvisaker (1979) characterize conjugacy by posterior linearity; Landsman & Makov (1998, 1999) for the EDF.
- **Le Courtois (2016, 2021 "q-credibility", NAAJ)**, Metiri et al., Zhao & Poudyal (2025, robust quadratic credibility,
  Ann. Actuar. Sci.): the best predictor linear in `Xₜ` and `Xₜ²`. The joint blend's `μ` coordinate is a constrained
  q-credibility (squares enter only through `σ̂²`). Their Poisson-gamma example is conjugate, so its gain must be zero in
  the weighted-mean form; Hong & Martin's discussion (2021) makes the conjugacy point. **Used:** framing; our addition is
  the closed gain `(γs − τ²k)²/((τ² + s)D)` with the moment-layer noise and the sufficiency criterion.
- **Jewell & Schnieper (1985)**, ASTIN Bull. 15; Jewell (1989), IME: joint credibility of first and second moments
  from the mean and two second-moment statistics (3×3 system). Closest classical prior art for the joint blend.

### 10aq. Conjugate counts beyond Poisson; zero-modified counts (2026-12-04, for Finding 72 and S-study zero-modified; SciSpace abstracts only)
- **Diaconis & Ylvisaker (1979)**, Ann. Statist. 7: in a one-parameter (natural) exponential family, the conjugate
  prior on the natural parameter is characterized by `E[E(X|θ) | X] = aX + b`. **Chou (2001)**, discrete NEFs
  (power series with bounded parameter space, e.g. negative binomial): the same characterization under weaker
  regularity. **Consonni & Veronese (1992)**, JASA 87: a conjugate prior on the *mean* is linear only for quadratic
  variance functions. **Used:** Finding 72's extension: the posterior mean of the mean parameter is affine in the
  sufficient statistic `N` for Poisson–gamma, binomial–beta, negative binomial (size ∝ exposure) with beta on `p`,
  and any one-statistic family with its DY prior; then BS frequency is that posterior mean.
- **Kadane, Shmueli, Minka, Borle & Boatwright (2006)**, *Conjugate analysis of the Conway–Maxwell–Poisson
  distribution*, Bayesian Analysis 1: COM-Poisson is a two-parameter exponential family with sufficient statistics
  `(Σx, Σ log x!)` and a conjugate family on `(λ, ν)`, with a propriety condition. **Used:** with `ν` fixed it is a
  one-statistic family (DY applies, statistic `N`); with `ν` uncertain the posterior mean depends on two
  statistics, the same shape as the zero-modified study.
- **Boucher & Denuit (2008)**, *Credibility premiums for the zero-inflated Poisson model and new hunger for bonus
  interpretation*, IME 42: the ZIP predictive premium depends on the number of claims **and on the number of periods
  with at least one claim**. **Boucher & Denuit**, *Crédibilité linéaire bivariée utilisant le nombre de périodes
  avec réclamations* (Assurances et gestion des risques): bivariate linear credibility on those two statistics
  approximates the ZIP Bayes premium well, hurdle models less so. **Used:** the study's two-statistic credibility on
  `(N, claim-free policies)` is their bivariate credibility; what is new here is the split-versus-totals comparison.
  Also Kim, Jeong & Dey (2022, Risks; variational Bayes for the ZIP premium), Yip & Yau (2005, IME; ZIP/ZINB fits to
  claim counts), Lee, Kim & So (2026; zero-excess counts with stochastic monotonicity of the premium).

## Bibliography pass (third review, 2026-12-01)
Volume, issue, pages and initials of `paper/references.tex` completed from OpenAlex records (title, authors,
venue, volume, issue, pages, DOI) for about 45 entries, and by web search for: Hachemeister (1975) in Kahn (ed.),
*Credibility: Theory and Applications*, 129–163 (two citing ASTIN papers agree); Wang, Fuller & Qu (2008),
Survey Methodology 34(1), 29–36 (Statistics Canada catalogue 12-001-X200800110619); Gerber & Jones (1975), TSA 27,
from p. 31: the end page differs between records (46 or 52, perhaps with discussion), so only the start is given;
also reprinted in Kahn (ed.), 89–105. Not found in an open record, left as they were: the pages of Bühlmann &
Straub (1970) and of Henderson (1963); the pages of Robbin (2013) and Parodi & Bonche (2010) (Variance).


### 10ar. Robbins' identity and a zero-modified analogue (2026-12-05, for Finding 72's span pricer; SciSpace and web search, abstracts only)
Question: the span pricer's cross moments are `h = E[r φψ]`, i.e. moments `E[φ g(N, Z)]` of the rate against
functions of the counts. Can they be written as moments of observables alone (no prior), as Robbins does for Poisson?
- **Robbins (1956)**, *An empirical Bayes approach to statistics*, Berkeley Symp.: `N | λ ~ Poisson(λ)` gives
  `λ p(n | λ) = (n + 1) p(n + 1 | λ)`, so `E[λ g(N)] = E[N g(N − 1)]` for every prior, and the Bayes rule
  `E[λ | N = n] = (n + 1) p(n + 1)/p(n)`. With exposure `W` and `φ = λ/W`: `E[φ g(N)] = E[N g(N − 1)]/W`.
- **Hudson (1978)**, *A natural identity for exponential families…*, Ann. Stat. 6 (§5 above): the discrete version for
  a power series family `p(n | θ) = c(n)θⁿ/B(θ)`: `E[θ g(N)] = E[(c(N − 1)/c(N)) g(N − 1)]` (term 0 at `N = 0`). Covers
  binomial and negative binomial with known size (`θ = p/(1 − p)`, resp. `p`), logarithmic. The identity is for the
  natural parameter θ; the mean `θB'(θ)/B(θ)` is linear in θ only for Poisson.
- **Banerjee, Liu & Mukherjee (2019, arXiv)**, *A general framework for empirical Bayes estimation in discrete linear
  exponential family*: the "generalized Robbins' formula" for that family, the shrinkage factor fitted by a convex
  program (Stein discrepancy). Also Jana, Polyanskiy & Wu (2022–25), Shen & Wu (2026, Ann. Stat.): Robbins is
  minimax but unstable at rare counts; NPMLE ("g-modeling") behaves better. **Used:** none of these is linear
  credibility; they matter only for estimating `h` without a prior.
- **(a, b, 1) analogue: nothing found** (searches on zero-inflated / zero-modified empirical Bayes found only
  parametric EB, e.g. Raweesawat & Jampachaisri 2020 (ZIP odds ratios), Bertoli et al. 2019; and Boucher & Denuit's
  ZIP credibility, §10aq). **Derived here (checked numerically, not proved):** a cohort of `W` policies, counts
  zero-modified with positive part `c(k)θᵏ` (k ≥ 1), `Z` the claim-free policies, `N` the total. Given `Z = z < W`, `N`
  is a power series family in θ with coefficients `c_{W−z}(s)`, the `(W − z)`-fold convolution of `c` on `{1, 2, …}`;
  Hudson given `Z` gives `E[θ g(N, Z); Z < W] = E[(c_{W−Z}(N − 1)/c_{W−Z}(N)) g(N − 1, Z)]` (term 0 when
  `N − 1 < W − Z`), for every prior on (zero mass, θ). ZIP: `c_m(s) = m! S(s, m)/s!` (Stirling numbers of the second
  kind), ratio `N S(N − 1, W − Z)/S(N, W − Z)`; checked to 1e-10 (`W = 3`, three-point prior on (π, λ)). Limits:
  it gives moments against θ (λ), not against the mean rate `φ = (1 − π)λ/W`, and nothing on the all-claim-free
  cohorts (`Z = W`), whose λ is not identified. So `h` stays a prior moment; in practice it is estimated from a
  later period, `E[φ g(N, Z)] = E[N′ g(N, Z)]/W′` (next year's counts), which needs no identity.

### 10as. Linear posterior mean of a Poisson rate characterizes the gamma prior (2026-12-06, for Finding 73; SciSpace, abstracts only)

- Johnson, N. L. (1957), "Uniqueness of a result in the theory of accident proneness", *Biometrika* 44: for a
  mixed Poisson count, `E[λ | N]` linear in `N` holds only for a gamma mixing law. Johnson (1967), "Note on a
  uniqueness relation in certain accident proneness models", *JASA* 62 (https://scispace.com/papers/note-on-a-uniqueness-relation-in-certain-accident-proneness-13jk3ppz4a):
  the regression function determines the prior in general. Ong (1995, *Biometrical Journal*) characterizes the
  negative binomial and gamma by a linear regression.
- Used: Finding 72's ranking (affine posterior mean) covers exactly Poisson–gamma among mixed Poisson laws, so
  Finding 73 bounds the loss elsewhere instead of extending the class.

### 10at. Open policy-level datasets with claim-free counts `Z` (2026-12-06, for S124; web access limited to what the proxy allows)
Search for a public dataset with several policies per cohort and policy-level claim counts over several years, so that the
span pricer's `(N, Z)` (Finding 72, S119–S121) can be held out by year. Checked first in the repo: `studies/data/workerscomp.csv`
(121 classes × 7 years, payroll and loss only: no policy counts) and LGPIF (one policy per entity-year, S123: no `Z`).
Source for all rows below: the R package **CASdatasets** (Dutang, Charpentier et al.; licence GPL (≥ 2); repository
`dutangc/CASdatasets`, `data/*.rda` read from the raw-file mirror, `man/*.Rd` for the descriptions); CRAN, OpenML, UCI and
Kaggle hosts are blocked in the Default environment. The package licence covers the package; the underlying portfolios are
"unknown insurers" and their own terms are not stated, so the repo ships only the derived cohort-year sums
(`studies/data/eumtpl-cells.csv`, built by `studies/runs/eumtpl-data.py`), never policy rows.
| dataset | what | years | cohorts and sizes | usable for (N, Z) held out by year? |
|---|---|---|---|---|
| **euMTPL** | 2,373,197 policy-years, European MTPL, counts and costs for four claim types (nc, cg, fcg, cd); `policy_id` unique per row | 3 (7, 8, 9) | 108 provinces, median 5,242 policies per province-year (min 88); province × gender × fuel: 862 cohorts, median 405 | **Yes: used in S124** (policies not followed across years) |
| pg15training | 100,021 policies, third-party property and bodily-injury counts and amounts (`Numtppd`, `Numtpbi`, `Indtppd`, `Indtpbi`) | 2 (2009, 2010), different policies | `SubGroup2` 471 cells, median 91 per year; `Group1` 20 | Possible with one training year only: the S124 noise estimator (from the policies) makes it feasible; not run. Next candidate |
| pg16trainpol / pg16trainclaim | 87,228 policy rows with claims file | 2 or more (`Year`) | `Area`, `PolicyCateg`, … | Not examined beyond the columns |
| pg17trainpol, pg17testyear1–4 | 100,000 policies per file, `id_year` | train is Year 0 only; test years 1–4 are separate files | `vh_make`, `pol_insee_code`, … | Training claims only for year 0: no held-out year with claims |
| fremotor2/3/4freq9907b (+ `u`) | French private motor, 366k policy-years per part, `NbClaim`, `Expo`, policies followed | 9 (1999–2007) | `Usage` 18 × `VehType` 15 × `VehPower` 8: 667 cells, median 4 policies per year (too sparse; coarser keys needed) | Counts and `Z` yes; **severity file `fremotor2sev9907` has only Year, ClaimAmount, ClaimNb (no policy key), so no loss per cohort**: counts-only test possible |
| freMTPL2freq / freMTPLfreq | 677,991 / 413,169 policies, `ClaimNb`, `Exposure`, `Region` (22) | one year, no calendar year | — | No year to hold out (a random split only) |
| ausprivauto0405, beMTPL97, sgautonb, freMPL1–10 | one year each | 1 | — | No |
| beMTPL16 | 70,791 rows, 58,723 contracts, `policy_year` 1–4, claim indicator 0/1 | 4 | `vehicle_brand` 66 | Rejected: `claim_value` is independent of the claim indicator (mean 82,107 on rows with a claim, 80,070 on rows without; min 2, max 169,694: anonymised or synthetic amounts) |
| swmotorcycle | 64,548 aggregated cells, 1994–98 (Ohlsson & Johansson) | 5 | — | No `Z` (cells, not policies) |
euMTPL's own description: "compiles three years of experience from a European MTPL portfolio, including frequency and severity values for
different types of losses … first decade of the 21st century"; source "unknown non-life insurers from European Union" (`man/euMTPL.Rd`).
Its claim types overlap (a CARD claim of type cg also carries a flat-rate fcg record): N = 2 is more frequent than N = 1 (87,293
against 75,614 policy-years), so summed counts are claim records, not accidents, and the claim-free share is 92.26% against 87.5%
under Poisson (S124). What the literature search did not do: look for other multi-year policy-level sets outside CASdatasets (the hosts
of the Wisconsin LGPIF, the Swedish and Australian sets were covered in §10ag and S123).

### 10ao. Connector test: SciSpace and alphaXiv (2026-12-04; abstracts and metadata only, nothing read in full)
Five searches (3 SciSpace `search`, 2 alphaXiv `discover_papers`, plus one more of each) on: Bühlmann–Straub with
dependence over risks or years; multivariate and hierarchical credibility; EBLUP, shrinkage and small areas.
Only items not already in this file are listed. "OA" = open-access flag or arXiv. Not used in the paper yet.
**Credibility with dependence (closest relatives of the thesis model):**
- Angelica, Nurrohmah & Fithriani (2021), *Bühlmann credibility model with correlated risk parameters*, J. Phys.
  Conf. Ser. 1725, 012099, doi:10.1088/1742-6596/1725/1/012099 (SciSpace; OA). Orthogonal projection with
  correlated risk parameters θᵢ, parameters estimated, life-insurance data: RMSE falls as the correlation rises.
  Same idea as our correlated levels; small applied paper, to check against `Core` if cited.
- Ong & Wang (2010), *The Bühlmann credibility models with dependent risk structure*, Acta Math. Appl. Sin. 26
  (SciSpace; flag unknown). General risk dependence over risks; inhomogeneous and homogeneous estimators. Same
  line as Wen & Wu (2011), §8.
- Wen, Wang & Yu (2009), *Credibility models with error uniform dependence*, J. East China Normal Univ. (SciSpace).
  Uniform (equal) correlation of the errors, normal–normal exact credibility, then BS with natural weights; "only the
  generalized form of credibility". Companion of Ebrahimzadeh et al. (2013) and of §10aj (equicorrelation).
- Wang, Wen & Yang (2020), *Quantile credibility models with common effects* (SciSpace). Common stochastic shock
  across risks, quantile instead of mean. Off our core (distribution-free, second moments) but the same common-effect
  structure.
- Bühlmann & Moriconi (2015), *Credibility claims reserving with stochastic diagonal effects*, ASTIN Bull. 45(2),
  doi:10.1017/ASB.2015.3 (SciSpace `fetch`; OA, doc.rero.ch). Risk parameter = accident-year part + calendar-year
  (diagonal) part: a *common shock to all risks in one period*, closed-form credibility, MSEP, unbiased variance
  estimators extending BS. This is a correlated-across-risks-within-period model with a cohort-by-year effect, the
  nearest published match to our common-shock layer; relevant to the Wen–Wu comparison. **Read, see "Bühlmann &
  Moriconi (2015), read" below.**
- Purcaru & Denuit (2002/2003), *On the dependence induced by frequency credibility models* and *Dependence in
  dynamic claim frequency credibility models*, ASTIN Bull. 33 (SciSpace). Mixed-Poisson random effects give positive
  dependence; dynamic effects give a stochastic ordering of posteriors. Distributional, so only background.
- Denuit, Guillén & Purcaru (2004), *Linear credibility models based on time series for claim counts* (SciSpace):
  time-series dependence over years on Spanish panel data; "consequences of increasing dependence are visible".
- Kudryavtsev (2010), *Credibility and other shrinkage estimators* (SciSpace). Stein-type estimators compared with
  Bühlmann and Hachemeister, "more general dependence structures than the traditional models". Bridge to §1 (GMV,
  shrinkage); not yet read.
**Multivariate and hierarchical credibility:**
- Bühlmann (1974), *A comparison of three credibility formulae using multidimensional techniques*, ASTIN Bull. 8
  (SciSpace). Level-2 multidimensional credibility (losses and claim numbers); historical.
- Jewell (1975) *The use of collateral data in credibility theory: a hierarchical model* (SciSpace listing; the
  record is already cited elsewhere in this file, so only its OA status is new).
- Panjer & Li (1995), *Credibility models: an estimating function approach* (SciSpace). BS, Jewell and Hachemeister
  as estimating-function solutions; new models with higher moments. Near §10l (higher moments).
- Zhang & Wen (2010), *Multidimensional credibility models with random common effects*, J. East China Normal
  Univ. (SciSpace). Vector credibility with a common random effect, credibility factor *matrices*; our `CoreVector`
  with a common effect.
- Pechon, Denuit & Trufin (2021), *Home and Motor insurance joined at a household level using multivariate
  credibility*, Ann. Actuar. Sci. (SciSpace). Multivariate Poisson mixture with hierarchically correlated random
  effects (line × household). A practitioner case for correlated multivariate levels.
- Wu (2018), *A hierarchical credibility approach to modelling mortality rates for multiple populations* (SciSpace).
  Jewell tree with 3 to 5 levels against Lee–Carter variants; a use of §10y/hierarchical, not new theory.
- Atanasiu (2007–2012), several CRAC 2.0 papers (SciSpace). Jewell two- and three-level examples with software;
  teaching material only.
- Schnieper (1995), *On the estimation of the credibility factor: a Bayesian approach*, ASTIN Bull. 25 (SciSpace).
  Treats structure parameters as random: the posterior mean absorbs their uncertainty. Relevant to §4 (plug-in
  error) and §10j (bias of weights estimated from the same data).
**EBLUP, shrinkage, small areas:**
- Ito & Kubokawa (2018), *On measuring the variability of small area estimators in a multivariate Fay–Herriot
  model*, arXiv (SciSpace; OA). Unknown covariance of the random effects (Prasad–Rao type), second-order MSEM and its
  unbiased estimator; same authors: multivariate nested-error EBLUP (arXiv 2018). The vector analogue of §4's
  MSEP for plug-in `Λ`.
- Hirose (2016), *Second-order unbiased naive estimator of MSE for EBLUP* and Hirose & Lahiri (2017), *A new model
  variance estimator for an area-level small area model* (both arXiv, SciSpace). Adjusted-ML variance estimate that
  stays positive and avoids over-shrinkage; near §10z (negative and noisy variance estimates).
- Hindmarsh & Steel (2021), *Estimating the RMSE of small area estimates without the tears* (SciSpace). When the
  software's plug-in RMSE is good enough, against parametric bootstrap. A practitioner's yardstick for §4.
- Moretti, Shlomo & Sakshaug (2020), *Parametric bootstrap MSE of a small area multivariate EBLUP*, Commun. Stat.
  Simul. Comput. (SciSpace). Bootstrap MSE for the multivariate EBLUP.
- Lyu, Berg & Hofmann (2020), *EB small area prediction under a zero-inflated lognormal model with correlated random
  area effects*, Biom. J. (SciSpace). Skewed, zero-inflated claims-like data with correlated area effects; fits §10ag
  (LGPIF) in spirit.
- Barnhard (2026), *Assumption-lean shrinkage and model averaging for spatial parameters*, arXiv 2606.12324
  (alphaXiv; abstract and text seen, OA). SURE-weighted average over a library of shrinkage estimators (spatial,
  adjacency, covariates) with no covariance structure assumed correct; ~27% lower MSE than the best non-spatial EB
  baseline on 20 commuting zones. The same "choose the form of relatedness from data" question as our `K` choice
  (§10i comparing fits); distribution-free, so it fits our core rule.
- arXiv 2601.14752 (2026), *Global-local shrinkage priors for random effects in multivariate spatial small area
  estimation*; 2403.11276 (2024), *Effects of model misspecification on small area estimators*; 2610.11266 (2026),
  *Regularized SAE with graph-Laplacian benchmarking priors* (alphaXiv, abstracts only). Background for a spatial
  `K` and for benchmarking; not read.
**Not new (already above, found again):** Huang & Wu, Ebrahimzadeh et al., Ahn–Jeong–Lu (2109.07956), Englund et
al. (2008), Taylor (2007), Campo & Antonio, Henderson et al. (2020), Goulet (1998), logistic credibility 2606.08692.
**Bühlmann & Moriconi (2015), read (2026-12-04; ASTIN Bull. 45(2), 309–353, doi:10.1017/asb.2015.3).** Read in full
from the owner's copy (ETH Research Collection, doi:10.3929/ethz-b-000101025), except Appendices A and B (derivation of
the estimators). `doc.rero.ch/record/293110` now answers 410 Gone (host added to Default, useless); don't retry.
*Who uses it:* reserving actuaries (run-off triangles) and anyone rating with calendar-year shocks. *Assumption:*
a calendar-year shock common to all accident years is typical. *Generality:* model-to-model, no simulation of ours.
- **Their model (ADR, "additive diagonal risk").** `X_ij = a_iγ_j(η_i + ζ_{i+j}) + √(a_iγ_j) σ ε_ij`, with `a_i` a
  priori ultimate, `γ_j` known development quota, `η_i` accident-year level (mean `μ₀`, var `τ²`), `ζ_t` calendar-year
  effect (mean 0, var `χ²`), all independent. Only first and second moments (A1, A2), so distribution-free like our
  core. For `Z_ij = X_ij/(a_iγ_j)`: `Cov(Z_ij, Z_kl) = τ²·1[i=k] + χ²·1[i+j=k+l] + σ²/(a_iγ_j)·1[same cell]` (their (7), p. 316).
- **It is a special case of our `obsCov`** (`cov(μᵢₜ,μⱼₛ) = δₜₛ(Cᵢⱼ + δᵢⱼsᵢ²/wᵢₜ) + τ²δᵢⱼ`): cohort = accident
  year, period = calendar year, `C = χ²·𝟙𝟙ᵀ` (one shock, every loading 1), `sᵢ² = σ²`, `wᵢₜ = a_iγ_j`, level
  variance `τ²`, levels uncorrelated (`K = τ²I`, Bühlmann–Straub). Their `χ²` does not shrink with `a_iγ_j`: the same
  modelling choice as Finding 23. With `χ² = 0` it is Bühlmann–Straub reserving (their BSCR).
- **What they do that we have in other form.** (a) Predictor: the best linear estimator of `η_i` from *all* cells,
  `η̂_i = μ₀ + τ²δ_i'Ω⁻¹(Z − μ₀1)` (Thm 4.1), a credibility factor `α_i` times a generalized average `Z̿_i`; ours is
  two-step (cohort means with weights `a`, then GLS with `K`, `K_apply`, `bestZ_eq`). Whether the two coincide for the
  best `a` is not checked here. (b) Variance estimators: three sums of squares (accident-year/development-year or
  accident-year/calendar-year arrangement) give a *linear system* for `τ², χ², σ²`, unbiased, negatives set to zero; the
  calendar-year arrangement is more efficient in their simulation. Ours: `crossHat_unbiased` (one number per pair),
  `CdiagHat_unbiased`, `s2Hat_unbiased`, `tauHat_unbiased`. (c) Prediction: a future `ζ` cannot be estimated (mean 0), so
  MSEP gets `χ²a_i²Σγ_j²` plus a cross-year term `2χ²Σ a_ia_kΣγ_jγ_{j−|k−i|}` (Thm 6.1–6.2); our "a held-out year's
  shock cannot be cancelled" (Study 14). (d) Same direction as Finding 23: leaving the shock out is not harmless. Their
  100,000 normal triangles: Bühlmann–Straub estimators biased up (`τ̂` 0.0595 vs true 0.0496, `σ̂` 104 vs 83); ADR
  estimators unbiased; with `χ = 0` the ADR estimators lose little (their Tables 8–9). Their data (Wüthrich–Merz
  Ex. 4.63, 9 years): `χ̂ = 0.0575 > τ̂ = 0.0496`, credibility weights `α_i` 0.30–0.44 against 0.69–0.79 without the
  shock, MSEP +25% (inhomogeneous) and +30% (homogeneous).
- **What we have that they do not.** (1) Any `C ⪰ 0`: cohort-specific loadings and one estimator per pair; theirs is
  one scalar `χ²`, equal for all cohorts. (2) Correlated levels, any positive definite `K`; theirs `τ²I`. (3) Any
  volumes `wⱼₜ` and unequal histories; theirs a known product `a_iγ_j` on a triangle (each cell seen once). Whether
  the triangle is covered by `Shock.lean` with zero weights `aⱼₜ` is not checked. (4) The identification limit:
  with constant volume no unbiased estimator separates shock from process noise (`not_unbiased_s2_of_const`); the
  paper says nothing on this (their system's coefficients are Herfindahl indices of the weights; here the weights vary
  through `γ_j`, my reading, not checked). (5) The blend and the factor results (Findings 3, 17, 18), the moment layer.
  (6) They need no trend: `E ζ = 0`, "remove inflation first", and the development pattern is taken as given.
- **Verdict.** ADR is a published precedent (2015) for noise correlated across risks *within a period* with a shock
  that does not shrink with volume, and for unbiased variance estimators extending Bühlmann–Straub to it. Our
  statement in §10q ("all of the common-effect line is shared over all periods") is true of that line but not of
  the literature as a whole. The shock layer is not "new here" as a model; what stays new is the generality above
  (1)–(5). → `paper/outline.md` Pending: row 2 of the §14 table and the §1 item "correlated noise across risks within a period".

**Which connector found what (and how they behaved).**
- SciSpace `search`: all the credibility-dependence items (Chinese and Indonesian journals, Astin, IME) and the
  1974–1995 classics. It lists OA status only through `fetch` (`open_access_url`). Its small-area hits are mostly
  Indonesian applications; only the arXiv ones (Hirose, Ito–Kubokawa, Henderson) are useful. `fetch` returns the
  abstract and metadata, no full text.
- alphaXiv `discover_papers`: only arXiv, so almost no classical credibility; its credibility hits are 2026
  applications (Dirichlet credibility 2610.05741, credibility clustering 2611.07110). Strong on recent small-area
  and shrinkage work (Barnhard, SAE history 2611.04281, small area learning 2610.15953). `get_paper_content` returns the
  full paper (226k characters, too long for the reply: it spills to a file, grep it).
- Neither found anything new on BS with *within-period correlation across risks* beyond the Wen–Wu / Huang–Wu /
  Ebrahimzadeh line already in §8 and §10q, and Bühlmann–Moriconi (2015) is the one new near-match. Consistent with
  the novelty claim in §10q, with the caveat that both indexes are weak on journals in Chinese.

### 10au. Schedule P and dependence (2026-12-06, for S126; SciSpace, abstracts only)
- Morris (2026), §10l, is the only credibility use of Schedule P found (logistic weights, EWMA); not across-company correlation.
- Avanzi, Taylor, Wong (2016), *Correlations between insurance lines of business: an illusion or a real phenomenon?*, ASTIN Bulletin: Meyers-Shi data,
  correlation between lines can be illusory (common drivers, small samples). Consistent with S126: pooled ρ̂ ≈ 0 once the year effect is divided out.
- Shi and Frees (2011), Abdallah-Boucher-Cossette (2015), Côté-Genest-Abdallah (2016): copulas across run-off triangles (lines of one company).
- Nieto-Barajas and Targino (2019, arXiv): hierarchical priors borrow strength across companies' triangles (a credibility-like step, no BS weights).
Nothing found on Bühlmann-Straub z across companies on Schedule P.

### 10av. AR(1) or trend in a *common* year effect (2026-12-06, for S128; repo search only, no new fetch)
Searched §10b, §10c, §10d and §8 first (see the answer at the top of §10): credibility with a *common* AR(1) or trend factor across risks is not
in the literature found. Per-risk dynamic effects: Gerber-Jones, Sundt, Pinquet (2020; negative per-period weights possible), Chen-Cheung-Choi-Yam
(2020). Per-area AR(1) in small-area estimation: Rao-Yu (1994). A common trend across states: named as future work by Ledolter-Klugman-Lee (1991).
Dynamic factor models: Stock-Watson (2002). Used in S128: Goldberger's BLUP over all cells with cov(eₛ, eₜ) = c φ^|s-t| (the common shock enters the
target), the pair-product fit by year lag as a variogram (a constant shock drops out of any centered statistic, which is why φ → 1 is identified
only through c(1 − φ): the random-walk limit). Not searched beyond the repo.

### 10aw. Area-specific treatment effects as a random slope (2026-12-06; alphaXiv, full text seen, OA)
- Li, Zhang & Jiang (2026), *Small area causal inference*, arXiv 2611.22339. Each area (a sire's offspring) has a
  random intercept and a random treatment slope, correlated within the area (normal LMM, ML fit). They predict the
  area's treatment effect by EBP instead of doubly robust estimation; asymptotic optimality and prediction intervals.
  In our terms: multivariate credibility, where the slope borrows from the correlated intercept (`CoreVector`,
  Hachemeister). Practitioner reading: "what did this rating or underwriting change do in *this* segment?" (niche).
  **For us:** normal, ML, asymptotic; nothing for the moment-only core. Not used. One observation: in their real
  data the fitted intercept–slope correlation is −0.99, which they fix by collapsing to one effect: fitted
  correlation matrices land on the boundary, as in our damping and cone-projection work (`Damping`, `ConeProjection`).

### 10ax. BF/CL credibility: Benktander, Neuhaus, Mack, Hürlimann (2026-12-06, for Finding 76; SciSpace, abstracts only)
- Mack (2000), *Credible claims reserves: the Benktander method*, ASTIN Bulletin 30(2). Model `E(C/U | U) = p`,
  `Var(C/U | U) = p(1 − p)β²(U)`; optimal reserve `Z·R_CL + (1 − Z)·R_BF`, `Z = p/(p + t)`, `t = Eα²(U)/(Var U − Eα²(U))`;
  Benktander (`Z = p`) almost always beats CL and BF in MSE. Abstract seen; the formula from memory, re-derived in
  Lean (`Benktander.bestZ_mack`, our `s² = Eα²`): agrees. **Used**: the noise scaling and the comparison.
- Neuhaus (1992/1993), *Another pragmatic loss reserving method or Bornhuetter-Ferguson revisited*, Scand. Act. J. /
  IME: an approximate credibility weight that needs no exact second moments. Not used (our `Z*` is exact given `K`).
- Hürlimann (2009), *Credible loss ratio claims reserves: the Benktander, Neuhaus and Mack methods revisited*, ASTIN
  Bulletin 39(1): a simple optimal weight between individual (CL) and collective (BF) loss-ratio reserves. Closest to
  Finding 76; not read in full. Venter (1989, IME), three-way credibility (loss-based, exposure-based, BF); Robbin (1986).
- Gisler (2006), *The estimation error in the chain-ladder reserving method: a Bayesian approach*, ASTIN Bulletin
  36(2): estimation error of the CL factors (Mack vs BBMW), **not** the BF/CL weight; the owner's "Gisler 2006" is
  probably this one or Gisler & Wüthrich (2008), *Credibility for the chain ladder reserving method* (§ above:
  credibility for the factors across triangles, exact Bayes in the EDF). Wüthrich (2007, Bayesian EDF reserving):
  credibility-weighted CL and BF reserves under conjugate priors (distribution layer).
- Nothing found on the prior-bias pull `(rZ* + p²δ²)/(r + p²δ²)` stated as such; it is the usual bias-variance
  argument (a biased collective is a noisier portfolio estimate). Open access not checked; nothing fetched.
- *Estimation of the weight* (2026-12-06, for `BenktanderEstimation.lean`; SciSpace, abstracts only): Saluz,
  Bühlmann & Gisler (2014), *Bornhuetter-Ferguson reserving method with repricing* (SSRN): credibility for the
  a-priori ultimate, estimating still-to-come percentages simultaneously; a special case is a CL/BF weighted
  average. Zhang & Wen (2020), *The Bühlmann–Straub estimation of claim means in random B-F reserve model* (Math.
  Probl. Eng.): BS structural parameters for the BF prior by empirical Bayes. Gigante, Picech & Sigalotti (2013, EAJ):
  h-likelihood ODP-gamma, a credible CL/BF mix (distribution layer). Venter (1989, IME): three-way credibility.
  **Used**: none directly; our plug-in estimates the two moments of `Z*` unbiasedly by Henderson III on the cell
  table (`Factor.benktander_bestZ_plugIn`), the step Mack (2000) does with his own estimators of `t` (not read).

### 10ay. Noise that persists across development months: Mack-type variance, Fay–Herriot with a variance scale (2026-12-06, for Finding 85; SciSpace and alphaXiv, abstracts only)
- Mack (1993, ASTIN Bulletin 23(2)), as revisited by Gisler (2019, ASTIN Bulletin, *The reserve uncertainties in the
  chain ladder model of Mack revisited*) and Röhr (2016, *Chain ladder and error propagation*): `σₖ²` is estimated per
  development age from the spread of link ratios **across accident years**, and the process variance is conditional on
  the current cumulative, so claim noise that persists inside a year never enters a within-year residual. Our
  across-month fit is the same move for the BS view: estimate the noise from the spread across accident months.
  **Used**: the idea; not the link-ratio form (our model is additive per volume, eq. (39)).
- Dal Moro (2024), *Unification of stochastic reserving models using individual claims information*: CL/BF/Cape Cod
  on incremental triangles with moments from individual claims (the route of candidate (a)). Not used: the app's fit
  sees only the triangle and the counts.
- Fay–Herriot with sampling variances known only up to a model: the generalized variance function (sampling variance
  `ψⱼ = s/nⱼ`, unknown `s`; Fay & Herriot 1979 smoothed their variances so), *Diagnostics-guided variance-inflated
  Fay–Herriot estimation* (arXiv 2606.13025, 2026: an inflation factor on the sampling variances) and *Global-local
  priors for sampling variances* (arXiv 2607.08720, 2026, Bayesian). **Used**: the GVF form `S̄ⱼ = s·sfacⱼ` with the
  scale fitted jointly with `Λ` by moments (no distribution). The composite estimator (direct and synthetic weighted
  by estimated MSE; Schaible, Purcell & Kish) was tried for the excess over the within estimate and lost (Finding 85).
- Nothing found on testing within-accident-year serial correlation of incremental residuals as a switch for the noise
  estimate; Venter-style residual diagnostics plot it but do not act on it. Open access not checked; nothing fetched.

### 10az. A power-law (log-linear) GVF in Fay–Herriot (2026-12-06, for Finding 87; SciSpace, abstracts only)
- Maples, Bell & Huang (2009), *Small area variance modeling with application to county poverty estimates from the
  American Community Survey* (JSM proceedings): sampling variances smoothed by a GVF log-linear in the sample size, fitted
  with the small-area model. **Used**: the form, in the maturity instead of the sample size: `S̄ⱼₖ ∝ p^γ/(wp)`, `γ`
  profiled in the moment regression (no distribution).
- Milla (2017, AJTAS), GVF-smoothed sampling variances with a Prasad–Rao MSE plus a term for their uncertainty; Watakajaturaphon
  & Fúquene-Patiño (2026), global-local priors with a GVF; Sugasawa, Tamae & Kubokawa (2017, Scand. J. Stat.), shrinking
  means and variances. Not used: they need direct variance estimates per area, which a within-month estimate cannot give
  when the noise persists. The MSE term for the GVF's own parameters is what `risk` lacks (Finding 87, "not covered").


### 10ba. Standard error of an ultimate: Mack, BF, error propagation (2026-12-07, for S136, PLAN-ultimates U4; SciSpace, abstracts only)
- Mack (1993), *Distribution-free calculation of the standard error of chain ladder reserve estimates*, ASTIN Bulletin
  23(2) (§ above): MSE of each CL ultimate = process + parameter error from `σ_k²`, tail rule for the last `σ²`, and
  the total-reserve formula, read here as the covariance of two years' errors (parameter error only). **Used**: as is
  (`mack` in S136), and log-linear smoothing of `σ_k²` (`macks`) as the usual remedy for the tail. Formulas from
  memory, checked against the structure of the abstracts below; nothing fetched.
- Mack (2008), *The prediction error of Bornhuetter/Ferguson*, ASTIN Bulletin 38(1): an additive model for BF
  (incremental mean `U_i y_k`, variance proportional to `U_i`), prediction error of BF with process, parameter and
  prior error. Alai, Merz & Wüthrich (2009, 2011, Annals of Actuarial Science): BF MSEP in the ODP/GLM model;
  Saluz, Gisler & Wüthrich (2011, ASTIN Bulletin 41(2)): which pattern BF should use, and its MSEP. **Used**: Mack
  (2008)'s additive model with a random level `U_s` (variance `ν²w²`, the year's level the BF prior does not see)
  as the covariance model of the delta method; variance proportional to the pattern (`s_k² = σ²|y_k|`). Not used:
  the ODP/GLM route (distribution layer).
- Röhr (2016), *Chain ladder and error propagation*, ASTIN Bulletin 46(2): Mack's and Merz–Wüthrich's estimators come
  out of the error-propagation (delta) formula. Gisler (2019, ASTIN Bulletin, above in §10ay) rederives them simply.
  **Used**: the justification for one delta method for CL, BF and Benktander (`notes/ultimate-se.md` §3).
- Braun (2004, ASTIN Bulletin 34(2)) and Merz & Wüthrich (2007, AAS): CL prediction error for correlated
  triangles. Not used yet: the S136 "sum of the parts" case assumes the covers independent; with correlated
  parts these give the cross terms (Finding 88, not covered).
- Merz & Wüthrich (2008/2015, *Claims run-off uncertainty: the full picture*): one-year vs total view. Not used: the
  pricing question is the total (ultimate) view.
- Lindholm, Lindskog & Wahl (2020, AAS): estimating conditional MSEP without out-of-sample data. Not used.
- Nothing found on calibrating these SEs on many real triangles (coverage of ±1, ±2 SE against later diagonals);
  S136's CAS table is, as far as this search goes, the repo's own check. Open access not checked; nothing fetched.

### 10bb. Estimated ultimates as pricing data (2026-12-07, for Finding 89, PLAN-ultimates U5; SciSpace and alphaXiv, abstracts only)
- Su, Stein & Robertson (2023), *D-Ratios and Credibility in Experience Rating* (NCCI): in NCCI's plan the weight on the
  reported primary loss ratio is `Z_p·D` (`D` the expected share reported), because credibility acts on reported +
  expected unreported (a BF value). **Used**: the closest statement of Finding 89 (iii), the double shrink; we add when
  it is optimal (never, with CL at volume `w·p` available) and its price.
- Riegel (2015), *A quantitative study of chain ladder based pricing approaches for long-tail quota shares*, ASTIN
  Bulletin: pricing from CL-developed accident years; the CL prediction error is part of the pricing uncertainty, with
  first-year volatility and restated premiums added. **Used**: support for feeding the CL error into pricing; not read.
- Saluz, Bühlmann & Gisler (2014, SSRN), *BF reserving with repricing*: credibility for the a-priori (pricing) ultimate
  from claims experience, a CL/BF weighted average in a special case (§10ax): the same bridge seen from reserving.
  De Vylder (1982) and Mack (1990, IME), *(Improved) estimation of IBNR claims by credibility theory*: the accident-year
  factor credibility-weighted; Mack's model is a special case of Bühlmann–Straub. Our "CL at volume `w·p`" is that BS
  reading applied to pricing. Not read in full.
- Wacek (2007, CAS), *The path of the ultimate loss ratio estimate*: CL and BF ultimate loss ratios over time, uncertainty
  for reserving and pricing (lognormal model, distribution layer). Not used.
- Bühlmann & Moriconi (2015, ASTIN Bulletin), *Credibility claims reserving with stochastic diagonal effects*: calendar
  (diagonal) effects in a BS reserving model; the route for the common factor of Finding 88 that also hits next year's
  loss (Finding 89, not covered). Braun (2004) for correlated triangles (§10ba).
- Small-area side (alphaXiv): Fay–Herriot assumes the direct estimator's sampling error is independent of the area
  effect; nothing found on direct estimators that are themselves shrunk (a BF value is one). Measurement error in
  covariates (Ybarra & Lohr 2008, from memory; arXiv 2103.04025, 2608.09626) is a different problem. Not used.
- Nothing found stating the lossless reduction of a year's cells to its CL ultimate (Finding 89 (i)) as a pricing fact;
  it is the GLS reading of CL (CL is the GLS level when the variance is proportional to the pattern, `notes/ultimate-se.md`
  §3). Open access not checked; nothing fetched.

### 10bc. A market factor common to companies in the pricing step (2026-12-07, for S139, PLAN-ultimates U5 / T7 follow-up; SciSpace, abstracts only; §10c above for evolutionary credibility)
- Ledolter & Lee (1993), *Analysis of many short time sequences: forecast improvements achieved by shrinkage*, J. Forecasting:
  `y_it = μ_t + δ_i + ε_it` with `μ_t` a random walk common to all groups, `δ_i` the group offset. **Used**: S139's model is
  this one with chain-ladder volumes `w·p` (Finding 89), a fitted local level or local linear trend for `μ_t` (Harvey's
  structural models, §10b), an optional per-company AR(1) (Rao & Yu 1994, §10c) and the pooled pattern's error in `K`.
  The fit by REML on the cross-section means is ours; not read in full.
- El-Bassiouni (1993), *A mixed model for loss ratio analysis*, IME: loss ratios as company + random time effects, variance
  `∝ 1/volume`, maximum likelihood. The exchangeable-time special case of the same model. Not read.
- Venezian (1985), *Ratemaking methods and profit cycles in property and liability insurance*, JRI: ratemaking by regressing
  loss ratios on time *produces* a quasi-cycle in profit margins. **Used** as the warning that matches S139's cycle world:
  a fitted trend forecast is the worst of the market treatments when the market turns. Lamm-Tennant, Starks & Stokes (1992,
  JRI), an empirical Bayes loss-ratio estimator, cite the US underwriting cycle at about six years (S139 uses eight).
  Wang, Major & Pan (2010, CAS) model the cycle by regime switching; Grace (2023) finds firm-level loss-ratio dynamics heterogeneous. Not used.
- Shi & Hartman (2016, NAAJ), *Credibility in loss reserving*: borrowing strength across insurers' triangles. Not used
  (reserving side; S139 borrows only the market level).

### 10bd. A pooled development pattern as a common shock across cohorts (2026-12-07, for Finding 91; SciSpace and alphaXiv, abstracts only)
- Braun (2004), Merz & Wüthrich (2007, 2008 NAAJ), Zhang (2010, IME), Portugal (2023, Variance): multivariate chain ladder
  for correlated triangles, with each triangle's own (or SUR-linked) factors and the correlation put in the process. Not used:
  they model correlation of the data, not the correlation that one shared factor estimate puts into several segments' estimates.
- Avanzi, Taylor & Wong (2016, ASTIN Bulletin), *Correlations between insurance lines of business: an illusion or a real
  phenomenon?*: measured correlations between lines can be artefacts of the model (common drivers left in the residuals).
  **Used** as the closest precedent in spirit for Finding 91 (ii): a fitted cross-cohort correlation partly produced by the
  estimation, here by a shared pattern. Not read in full.
- Ajne (1994) and Fuchs (2014, SAJ), consistency of CL for a portfolio and its subportfolios: when pooled and per-segment
  CL agree (point estimates only). Not used.
- Nothing found on the parameter error of a pattern pooled over segments as a cross-segment shock in a credibility or
  pricing fit, or on pooled versus per-segment patterns as a variance/correlation trade-off. Open access not checked; nothing fetched.

### 10be. Held-out gain of a better level estimate; two 2026 ASTIN papers (2026-12-08, for Finding 65 and the deep review's A17/B4; SciSpace, abstracts only, no open-access copy fetched)
- Finding 65 (a held-out year's score is the rule's level MSE plus a noise price that is the same for every rule, so a better
  rule wins at most `(1 − 1/κ)·M_B/(M_B + N)` of `B`'s score; Lean `CrossFit.heldOut_gain_div_le`). Searched: prediction error
  = estimation error + irreducible noise; efficiency bounds of BLUE over OLS (Kantorovich).
  - Harville (1985), *Decomposition of prediction error*, JASA: prediction error of an unobserved `w` from `y` decomposed into
    parts, one per missing piece of knowledge; components uncorrelated under conditions. **Closest** decomposition; no bound on
    what a better estimator can win. Abstract only.
  - Afshartous & de Leeuw (2002 report; 2005, Comm. Stat. Simul. Comput.), *Decomposition of prediction error in multilevel
    models*: components of prediction error for a future observation in group `j`, estimated by simulation over group sizes and
    intraclass correlations; analytic part only for bias. Abstract only.
  - Rosset & Tibshirani (2017), random-X vs fixed-X prediction error: the extra error from random design. Not used.
  - Kantorovich-type efficiency bounds, OLSE vs BLUE (Liu & Neudecker 1997; Liu 2000; Wang & Yang 1989; Yang 1996): bound the
    *level* efficiency, as in Finding 19 (Bloomfield & Watson, Styan, already cited). Not used here; nothing found that turns
    such a bound into a cap on the *held-out* gain through the common noise price.
  - Goldberger (1962): the BLUP's gain "may be substantial"; already cited.
  - Verdict: **new here** (row added to the paper's §10 table), read from abstracts.
- Wen & Liu (2026), *A new credibility estimation of process variance with applications*, ASTIN Bulletin (published 2026-04-20,
  doi 10.1017/asb.2026.10094): **real**. Credibility estimators of the process variance by constrained linear projection, known
  and unknown hypothetical mean; affine-optimal, conditionally unbiased, consistent, asymptotically normal; applied to
  variance-related premium principles; moment conditions only. Relevant to our noise variances `σ_j²`, but they estimate the
  variance of one risk by an affine rule in its own and the collective's squared deviations, not the pooled or per-cell
  `σ̂_j²` with correlation. Not cited in the paper (abstract only; no open-access copy found). A future comparison of their
  estimator with ours (Findings 35, 38) is a lead, not a claim.
- Riegel (2026), *A chain ladder method using prior information on calendar year effects*, ASTIN Bulletin (published
  2026-08-10, doi 10.1017/asb.2026.10114): **real**. Log-normal Mack chain ladder extended with external information on the
  *relative* size of calendar-year effects; EM estimation, standard errors; industry data with pronounced effects. Predecessor:
  Riegel (2022, EAJ), incremental loss ratio method with prior calendar-year information. **Cited** in the paper, one sentence
  in §8.4 next to Bühlmann & Moriconi (2015) (read in full 2026-12-09 from an author copy the owner supplied, §10bi). Related, not used: Wüthrich
  (2010, NAAJ), Salzmann & Wüthrich (2012, EAJ), Brydon & Verrall (2009), Kuang, Nielsen & Nielsen (2011): calendar-year effects
  in chain ladder.

### 10bf. Poisson–gamma conjugacy formalized (2026-12-08, for Finding 72's `hpost`; SciSpace and alphaXiv, abstracts only)
- Searched: exact credibility for Poisson–gamma; formalizations of conjugate posteriors / conditional expectation in Lean.
  - Jewell (1974), exact credibility under conjugate priors in exponential families; Kaas, Dannenburg & Goovaerts (1997,
    ASTIN Bull.), weighted (Bühlmann–Straub) version: the statement proved here for one cohort with volume `W`. Ohlsson &
    Johansson (2006, ASTIN Bull.), Tweedie extension with a priori differences; Gerber (1995, ASTIN Bull.), a teacher's
    remark on the classical examples. Bühlmann & Gisler (2005) treat Poisson–gamma as the standard example. Not reproved
    beyond the one-cohort Poisson–gamma case.
  - Lean/Mathlib: Mathlib supplies `gammaPDF`, `gammaMeasure`, `poissonMeasure`, `integral_rpow_mul_exp_neg_mul_Ioi`
    (the gamma integral) and `integrableOn_rpow_mul_exp_neg_mul_rpow`, all **used**. No Mathlib lemma computes `condExp`
    on a σ-algebra generated by a countable random variable (searched `condExp` with countable/discrete); the atom argument
    is reused from `FreqSevSufficiency.condExp_eq_postMean`. Degenne et al. (2025, arXiv 2510.04070, Markov kernels in
    Mathlib) would allow a kernel formulation (`gammaMeasure ⊗ₘ Po(W·)`); not used, the joint law is stated on sets.
  - No prior formalization of a credibility conjugacy found. Verdict: textbook result, **new in Lean** here
    (`Credibility/FreqSevPoissonGamma.lean`).
  - Extension (2026-12-08, binomial–beta and negative binomial–beta, `Credibility/FreqSevConjugatePriors.lean`): Mathlib
    supplies `betaPDF`, `betaPDFReal`, `lintegral_betaPDF_eq_one`, `beta` (as `Γ(a)Γ(b)/Γ(a+b)`), `binomial` with
    `binomial_singleton`, and the real binomial series `Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero`
    (`Σ (ρ+k−1 choose k) yᵏ = (1−y)^{−ρ}`, used for the negative binomial law, which Mathlib lacks with real size), all
    **used**; `ascPochhammer_succ_eval` for the sign of the generalized binomial coefficient. A single
    Diaconis–Ylvisaker power-series statement was not attempted: the three families share the atom lemma
    `condExp_comap_nat_eq_of_setIntegral`, and each needs only its kernel algebra (two `Γ(z+1) = zΓ(z)` ratios).

### 10bg. Misstated variance components and the shift's excess (2026-12-08, for Findings 16 and 95; SciSpace, abstracts only)
- Searched: effect of an estimated variance ratio on EBLUP / credibility MSE; asymmetric loss for variance estimates.
  - Hirose & Lahiri (2018, Ann. Statist.), a `τ²` estimator that protects EBLUP from over-shrinkage (a low `τ̂²` pulls
    every area to the mean): the same asymmetry one level up. Das, Jiang & Rao (2004, Ann. Statist.) and Harville &
    Carriquiry (1992): second-order MSE of the empirical predictor, where the plug-in cost is `E gap·(ẑ − z)²` to first
    order. Longford (2013, S. Afr. Statist. J.): variance estimates under asymmetric losses (aversion to understating).
  - Not found: the exact two-sided statement for `z = τ²/(τ² + s)` on additive and multiplicative scales, with the
    `z = 1/2` switch. Proved here (`Credibility/NoiseMisstated.lean`, Finding 95); it is elementary, the literature
    works at second order in the estimator's distribution.
  - Shift vs best balanced correction: Wang, Fuller & Qu (2008) (already §G7b); no world-free relative bound in the
    literature either; the counterexample of Finding 16's 2026-12-08 note is new.

### 10bh. Sums insured, limits and layers (2026-12-08, for Finding 96 and `notes/sums-insured.md`; SciSpace, abstracts only)
  - Klugman (1990), *Credibility for increased limits*, IME: severity differs by limit and lower-limit data
    cannot give sample means at higher limits; credibility across limits. The ragged-grid problem of the note's item 4.
  - Clark (2011), *Credibility for a tower of excess layers* (CAS): minimum-variance multi-factor blend using lower
    layers' experience for an upper one; the matrix blend of `Layers` in reinsurance form.
  - Mack & Fackler (2003), *Exposure-rating in liability reinsurance*: liability claim sizes do not scale with the
    sum insured (amounts common); Parodi (2020, ASTIN), property exposure rating's scalability (damage ratio
    independent of the sum insured, i.e. shares common) and what to do when it fails.
  - Not found: what the pooled multidimensional B&G estimators estimate when cards' means, `Λⱼ`, `Sⱼ` differ
    (Finding 96); the unit-equivariance of the matrix blend is folklore, stated nowhere we saw.

### 10bi. Reference check for the paper's list (2026-12-08, review item B12; OpenAlex records, open copies where they exist)
Goal: verify every `paper/references.tex` entry that was marked unchecked, and say what of §10's "from memory" /
"abstract only" caveats could be lifted. Method: OpenAlex (title, venue, volume, pages, abstract, `open_access`);
`scripts/fetch_paper.sh` for open copies. All nine now carry title, venue and pages in the list.
- **Confirmed as written** (title and venue match the claim they support, abstract read): Braun (2004), *The prediction
  error of the chain ladder method applied to correlated run-off triangles*, ASTIN Bull. 34(2), 399–423 (Mack's method
  for a portfolio of correlated triangles). Merz & Wüthrich (2007), *Prediction error of the chain ladder reserving
  method applied to correlated run-off triangles*, Ann. Actuar. Sci. 2(1), 25–50 (time-series model, MSEP of N correlated
  triangles). Diaconis & Ylvisaker (1979), *Conjugate priors for exponential families*, Ann. Stat. 7(2), 269–281
  (posterior-linearity characterization, as §10aq says). Consonni & Veronese (1992), *Conjugate priors for exponential
  families having quadratic variance functions*, JASA 87(420), 1123–1127 (prior on the mean; abstract starts from
  posterior linearity). Benavent & Morales (2016), *Multivariate Fay–Herriot models for small area estimation*, CSDA 94,
  372–390 (online 2015). Venter (1989), *A three-way credibility approach to loss reserving*, IME 8(1), 63–69 (no abstract
  in OpenAlex; title matches the three-way description). Hamman et al. (2018) is Hamman, Pappalardo, Bence, Peacor &
  Osenberg, *Ecosphere* 9(9), e02419: "bias ... when the estimated effect size and its weight are correlated", as §10j used it.
- **Corrected:** Doncaster et al. (2017) is **Doncaster & Spake**, *Correction for bias in meta-analysis of
  little-replicated studies*, Methods Ecol. Evol. 9(3), 634–644 (online 2017, print 2018). Abstract: replace each study's
  error variance by its cross-study mean (pooled) and weight by that; matches §10j's use (Finding 35). The paper now cites
  it as 2018.
- **Replaced:** "Datta et al. (1991)" could not be confirmed (not in OpenAlex; no open copy; Ito & Kubokawa's reference
  list, arXiv 1804.09941, read in full, does not cite it). Its role (multivariate Fay–Herriot with a fully unknown random-effect
  covariance) is carried by **Fay (1987)**, *Application of multivariate regression to small domain estimation*, in Platek et al.
  (eds), *Small Area Statistics*, 91–102, and **Datta, Day & Basawa (1999)**, *Empirical best linear unbiased and empirical
  Bayes prediction in multivariate small area estimation*, JSPI 75, 269–279 (both from that reference list, which says this
  situation "has been studied by Fay (1987), Fuller and Harter (1987), Datta et al. (1998)"). Datta, Day & Maiti (1998,
  Sankhyā 60, 344–362) is the same line, not cited in the paper. The paper's row now cites Fay and Datta–Day–Basawa.
- **Copas (1986) was misattributed:** the JRSS B 48(2), 223–237 paper is **Jones & Copas (1986)**, *On the robustness of
  shrinkage predictors in regression to differences between past and future data* (its abstract opens "Copas (1983)
  investigates ..."). Added to the list; the novelty row (§10ah) cites it so. Copas (1983) abstract and van Houwelingen
  & le Cessie (1990) abstract read (OpenAlex): the shrinkage statements in §10ah hold. OpenAlex gives Copas (1983) pages
  311–335 (without the discussion); the list keeps 311–354 (with it).
- **Poon & Lu (2015), NAAJ 19(4), 289–310: still not read in full.** OpenAlex: closed access, no repository copy
  (only publisher and RePEc records); the SFU thesis (Poon 2013, summit.sfu.ca, re-fetched) is the open basis and was read in
  full in §10q. The article stays at pp. 289–293, 296–300, 304–305 (owner's screenshots, §10q). To finish it the owner would
  need to supply pp. 294–295, 301–303, 306–310 (the appendices are in the thesis).
- **Riegel (2026), *A chain ladder method using prior information on calendar year effects*, ASTIN Bull. 56(3), 742–769: read
  in full (2026-12-09; 30-page author copy from ResearchGate, supplied by the owner; not stored in the repo; the online
  supplement with the case study and simulations was not in the copy).** Model (LMCLcy): log-normal Mack chain ladder
  (loss development factors `R = C_k/C_{k-1}`, variance `σ_k²/C_{k-1}`, i.e. volume = previous cumulative claims), each LDF
  scaled by a log-normal calendar-year factor `F` with *known* prior moments `f` (market-wide relative effect) and `t²`
  (how much portfolios differ), comonotonic within a diagonal, independent across diagonals, accident years independent given
  `F`. `t = ρ|f−1|`: ρ = 0 takes the market effect as fully applying, larger ρ gives it less credibility. Estimation by EM
  (MLE of `μ_k, σ_k` and posterior means of the diagonal effects), closed-form MSEP, a robustified variant (common variance
  structure) with proved EM convergence. Result as stated in the conclusions: with the market prior the method helps for
  low-volatility triangles, does not improve on classical chain ladder for medium and high volatility, can be unstable for
  extremely volatile ones; long-tail only. **Against the paper's §8.4/§8.6:** (1) the same object seen from a different
  side: his `f, t` are an *external, given* second-moment description of the shock; ours is a `C` that is either given (the
  core) or estimated from volume variation (Finding 70), and nothing in the repo uses an external market prior for it; (2)
  multiplicative log-normal on development factors, normal likelihood, EM, against additive, distribution-free, `K = L + C`
  with BLUP; (3) his prior is a *relative* effect with the level (LDFs) free, which is the cross-portfolio information our
  model has no slot for. No contradiction; no result of ours is superseded. Candidate use (not started): a market-wide
  prior on the shock size `C` (shrinking it towards an external value) inside the repo's `K`
  framework; his low-volatility-only finding is consistent with, but does not prove, our limit that a squared residual
  mixes shock and process noise. The paper keeps a one-sentence mention (now "full text").
- **Merz & Wüthrich (2007) full text:** an open repository copy exists (ETH Research Collection, reroDoc) but the ETH host is
  not on the allowlist and `doc.rero.ch` answered 503 twice, so only the abstract was read. Not a "new here" input.
- **Caveats in `paper.tex` §10 lifted:** "some references are from memory" (every title, venue and pages checked) and
  "abstracts, partly from memory (§10ah)" (the three sources behind that row checked; B&G ch. 8 and Zellner/George–Foster
  were not re-checked and are not in the row). The "abstracts" and "not read in full" qualifiers stay where they are true.
- **Avanzi, Taylor & Wong (2016), ASTIN Bull. 46(2), 225–263: read in full (2026-12-09; UNSW open copy, CC BY-NC-ND;
  `unsworks.unsw.edu.au` added to the Default allowlist; fetch via the DSpace `server/api/core/bitstreams/<id>/content`
  URL, the `/download` link serves an HTML shell).** Result: §5 shows that omitting influential covariates from each LoB's
  model makes the fitted errors linear transforms of the same omitted variable, "akin to a common shock (Lindskog and
  McNeil, 2003)" (eq. 5.26–5.27); real data (Meyers–Shi, AUSI): a simple chain ladder gives Home–Motor correlation
  +0.60, near zero once inflation and a seasonal effect are modelled (Tables 6.5–6.6). §7: the effect may persist into
  forecasts. So their mechanism is an omitted common covariate between two triangles, not a development pattern pooled
  over cohorts of one triangle (Finding 91). The paper's row now says that and reads "full (open copy)". No contradiction.
- **Afshartous & de Leeuw (2005), eScholarship copy:** `escholarship.org` added to the allowlist, but the fetch still
  answers 403 (CloudFront challenge on the PDF); stays at abstract. Hürlimann (2009) and Merz & Wüthrich (2007) on
  `doc.rero.ch`: 503 on 2026-12-09 too.

### 10bj. Three open copies read (2026-12-09, owner uploaded the PDFs; read in full except appendix tables: §1–7 of Hürlimann, §1–4.2 and §5 of Merz–Wüthrich, §1–4 of Afshartous–de Leeuw)
- **Hürlimann, *Credible loss ratio claims reserves: the Benktander, Neuhaus and Mack methods revisited*** (file named
  `Huerlimann_Paper_Zurich2005`: the preprint; the paper cites the ASTIN Bull. 39(1) 2009 version, which may differ). Setting:
  exposures `V_i`, loss ratios `m_k`; collective (BF-like) `R^coll = q·U^BC`, individual (CL-like) `R^ind = (q/p)·C`, credible
  `R^c = Z·R^ind + (1 − Z)·R^coll`; Benktander is `Z = p`, Neuhaus `Z = Σm_k`.
  - **Thm 4.1** (only `U^BC` independent of `C`, `R`, `U`, and `E U^BC = E U`): `Z* = (p/q)·(Cov[C,R] + p q Var U^BC)/(Var C + p² Var U^BC)`.
    **Thm 4.2** under `E[C/U | U] = p`, `Var[C/U | U] = p q β²(U)` (Mack's scaling, our `σ² = p(1−p)s²`): `Z* = p/(p + t)`,
    `t = Eα²/(Var U^BC + Var U − Eα²)`. With `Var U^BC = 0` (prior exact) this is our `Benktander.bestZ_mack`; the extra term is the
    prior's own estimation variance. Thm 4.3 gives the three MSEs. **Agrees with Finding 76; no contradiction.**
  - §5–6 estimate it "pragmatically": `Var U^BC` from Mack (1997); `Var U = f·Var U^BC`, `f ≥ 1`; `β` constant (Beta ratio). Choosing
    the parameters to minimise the variance of `R^c` gives `t* = (f − 1 + q + √((f+1)² + q²))/2`, parameter-free; with **`f = 1`**
    `t* = (q + √(q²+4))/2 ≥ 1`, so **`Z* ≤ 1/2`**. `f` and `β` are not estimated from the data (set by a variance-minimising
    argument), so this is not the Henderson-III plug-in of `Factor.benktander_bestZ_plugIn`; `Z* ≤ 1/2` holds only in the `f = 1` corner.
  - Numbers (three examples: Mack 1997 6×6, a real project, A.M. Best GL): MSE ratio to "optimal" (model-based, with the same
    pragmatic parameters, not out of sample): Neuhaus 1.01–1.05, Benktander 1.02–1.06, collective 1.02–1.09, individual (CL) 1.03–2.18
    (worst in the latest year). Conclusion: without data to estimate the weights, the three simple weights are "highly recommended".
  - **Still true:** nothing found on estimating `Z*` from one triangle with unequal volumes by an unbiased moment fit.
- **Merz & Wüthrich (2007), *Prediction error of the chain ladder reserving method applied to correlated run-off triangles*, Ann.
  Actuar. Sci. 2(1), 25–50** (ETH copy). `N` triangles, model T1–T4: `C_{i,j}^{(n)} = f_{j−1}^{(n)} C_{i,j−1}^{(n)} + σ_{j−1}^{(n)}
  √C_{i,j−1}^{(n)} ε_{i,j}^{(n)}`, accident years independent, `Cor(ε^{(n)}, ε^{(m)}) = ρ_{j−1}^{(n,m)}` within the same cell (moments only).
  Conditional MSEP by conditional resampling of the factors; unbiased `ρ̂` (3.18).
  - **Result 3.5 / (4.32):** the MSEP of the aggregate over accident years has a cross term `2 Σ_{i<k} Σ_{n,m} Ĉ_i^{(n)} Ĉ_k^{(m)} Δ^{(n,m)}`
    that is **nonzero although the accident years are independent**, because the estimates share the factors `f̂` (also `n = m`).
    That is exactly the mechanism of Finding 91 (a pooled pattern is a shock common to the cohorts).
  - Braun (2004): its `Δ` is a linear approximation from below (his `ρ^B` is a covariance, not a correlation); differences small in the example.
  - **Correction to §10bd:** it said these papers "model correlation of the data, not the correlation that one shared factor estimate
    puts into several segments' estimates". For the *aggregate MSEP* they do (also Mack 1993, Buchwalder et al. 2006 for one triangle).
    What is still not found: the consequence for a *fitted cross-cohort correlation / credibility `Ĉ`* reading it as real correlation.
    Finding 91's mechanism is known; its use in a credibility fit stays new. Paper row narrowed (below).
  - Not used: frequentist MSEP of a chain-ladder point estimate, not credibility or a pricing fit.
- **Afshartous & de Leeuw, *Decomposition of prediction error in multilevel models*** (eScholarship, dated 2002: the working paper; the
  paper cites the 2005 Comm. Stat. Simul. Comput. version). Harville (1985) "information states" for predicting a future `y_{*j}`:
  2 = all parameters known, 3 = `γ` estimated, 4 = variance components estimated too, 5 = level-2 covariates `W_j` missing (imputed
  by the average), 6 = level-1 covariates `X_{*j}` missing. Simulation (normal, balanced, two levels, `J` = 10–100 groups, `n` = 5–50,
  ICC 0.2–0.8, 100 replications each). **No analytic decomposition**; the prediction rule is the BLUP/shrinkage `Θ̂β + (I−Θ)Wγ`.
  - Cost of estimating `γ` and the variance components: tiny. Only `n = 5` shows it: `J = 10` goes 0.376 → 0.387 → 0.413 (states 2, 3, 4),
    `J ≥ 50` almost nothing (state 4 at `J = 100`: 0.382 vs 0.381). Cost of a missing `W_j`: moderate for `n = 5` (0.41 → 0.76 at `J = 10`),
    gone at `n = 50`. Cost of a missing `X_{*j}`: about ten times the error (≈ 3.0 vs 0.27), barely helped by more groups or members.
  - **For us:** supports Finding 65's reading that parameter estimation is the small part (`J ≥ 25`, normal, balanced); not a bound
    and not distribution-free, so it stays a precedent for the split into parts, not for the cap. Finding 65 stays **new here**.
    The big cost is missing *individual-level* information, comparable in spirit to a segment's own data being absent.
- Not fetched via the sandbox (blocked, 403/503); these came from the owner's uploads, so no allowlist change is needed for them.

### 10bk. Three open copies read: Buchwalder et al., Gisler–Wüthrich, Mack (2000) (2026-12-09, owner uploaded the PDFs; read in full except data tables)
- **Mack (2000), *Credible claims reserves: the Benktander method*, ASTIN Bull. 30(2), 333–347** (with the correction note to §5).
  Replaces the "abstract seen, formula from memory" of §10ax. One accident year, payout pattern `p` known, prior `U₀` independent of `C, R, U`
  with `E U₀ = E U`. `R_BF = qU₀`, `R_CL = qC/p`, `R_c = cR_CL + (1−c)R_BF`.
  - **Thm 1:** iterating `R = qU`, `U = C + R` from any `U₀` gives `U^(m) = (1−q^m)U_CL + q^m U₀`: BF → Benktander (`m = 1`, `c = p`) → CL.
  - **Thm 2** (only second moments): `c* = (p/q)·(Cov(C,R) + p q Var U₀)/(Var C + p² Var U₀)`. **Thm 3** under `E(C/U | U) = p`,
    `Var(C/U | U) = p q β²(U)`, `α² = U²β²`: `c* = p/(p+t)`, `t = Eα²/(Var U₀ + Var U − Eα²)`. **Thm 4:** `mse(R_BF) = Eα² q(1 + q/t)`,
    `mse(R_CL) = Eα² q/p`, `mse(R_c) = Eα²(c²/p + 1/q + (1−c)²/t) q²`. So BF beats CL iff `p < t`; Benktander beats BF iff `t < 2 − p`
    and CL iff `t > pq/(1+p)`. These are *unconditional* (averaged over `C`) mean squared errors.
  - **Thm 5:** the Bühlmann–Straub model over *development periods* of one accident year (`S_j | Θ` independent, `E(S_j/m_j | Θ) = μ(Θ)`,
    `Var = σ²(Θ)/m_j`) gives the same formulas with `Eα² → Eσ²(Θ)`; `Eσ²` has the unbiased within-year estimate
    `(1/(k−1)) Σ m_j (S_j/m_j − U_CL)²`. Model (2)–(3) needs several accident years to estimate `Eα²`.
  - Example (`U₀ = 90%`, `p = 0.5`, `C = 55%`): `t = 0.346`, s.e. BF 21.3%, CL 19.3%, GB 17.3%, `R_c*` 17.2% (`c* = 0.59`); a lognormal exact-Bayes
    model has 16.8% on average (after the correction note: its `E[Var(R|C)]` is 16.8%, not 17.0%), i.e. the exact model gains little
    over GB or `c*`. Conclusion: GB beats BF and CL unless `t` is extreme; `t` is essentially `Var(C/U | U)/Var U`.
  - **Reconciles with Finding 76 (new):** Thm 2 *is* `Benktander.bestZ_biased` with `δ² := Var U₀`. In Finding 76's notation (reported `R`, unseen `V`)
    Mack's `c*` is `(r·Z* + p²v₀)/(r + p²v₀)`, `v₀ = Var U₀`: the random, unbiased prior's variance plays the role of the squared bias
    of a wrong prior mean. So the "prior-bias pull towards CL" of §10ax ("nothing found") **is** in Mack (2000) and Hürlimann Thm 4.1, as prior
    *variance*. The `t` quoted in §10ax and Finding 76 (`t = s²/(τ² − s²)`) is the `Var U₀ = 0` case. What Lean has not: the
    random-prior form (a one-line corollary of `bestZ_biased`; now stated, `Benktander.bestZ_randomPrior`). What stays new: the multi-cell `Z*` on a table, the moment layer,
    and the unbiased plug-in of the two moments.
- **Buchwalder, Bühlmann, Merz & Wüthrich (2006), *The mean square error of prediction in the chain ladder reserving method (Mack and Murphy
  revisited)*, ASTIN Bull. 36(2), 521–542.** Time-series form of Mack's model: `X_{k,j} = f_{j−1}X_{k,j−1} + σ_{j−1}√X_{k,j−1} ε_{k,j}`
  (T1–T2), moments only. MSEP = process variance `Γ²` (recursion 4.9) + estimation error `Δ²` (recursion 4.22).
  Estimation error by resampling the factors `f̂` given the data: Approach 1 unconditional, 2 partly, **3 conditional** (their choice,
  multiplicative). Result: `Δ² = X² (Π(f̂² + σ̂²/S) − Π f̂²)`; Mack's (1993) estimation term is its linear (first-order) approximation
  `X² Π f̂² Σ σ̂²/(S f̂²)`, from below. Murphy (1994, Model IV) reaches the same recursion although his assumption that `f̂`'s are
  uncorrelated is inconsistent (the squares are negatively correlated). Example (Mack's triangle): total s.e. 2 447 618 vs 2 447 095 (0.02%).
  - **Aggregate over accident years** (4.36–4.37): cross term `2 Σ_{k<l} X_k X̂_l Δ²…` is nonzero although accident years are independent,
    because the estimates share `f̂`: the Finding 91 mechanism, already there (also in Merz–Wüthrich 2007, §10bj). Accounting-year
    (diagonal) forms for cumulative and incremental payments (Results 4.3, 4.4). Their §3.2: `2J − 2` parameters for `J(J+1)/2` cells,
    "overparameterised", suggests `σ² = const` or a smooth curve for `f_j`; no remedy given.
  - Not used: frequentist MSEP of the CL point estimate; no credibility.
- **Gisler & Wüthrich, *Credibility for the chain ladder reserving method*** (the Orlando 2007 preprint of ASTIN Bull. 38(2), 2008; §10ax, §1
  cited the journal title). Bayesian chain ladder: `F_j` independent random factors; given `F`, Mack's M1–M2 with `Var(Y_{ij} | F, B_j) = σ_j²(F_j)/C_{ij}`.
  - **Thm 3.2:** the `F_j` are *posteriorly independent* given the triangle (likelihood factorises). **Thm 3.6:** Bayes ultimate
    `C Π E[F_j | D]`. **Thm 3.7:** `mse = CΓ + C²·Var(Π F_j | D)`; the "process" and "estimation" parts are averages over `F`, not Mack's.
  - **Thm 4.3:** credibility for `F_j` is plain **Bühlmann–Straub over the accident years of column `j`**, observations `Y_{ij}` with weights `C_{ij}`:
    `F_j^Cred = α_j F̂_j + (1−α_j) f_j`, `α_j = S_j/(S_j + σ_j²/τ_j²)`, `f_j = E F_j`; the prior is the *portfolio* (other triangles). The
    product `C Π F_j^Cred` is "credibility *based*", not a credibility estimator (not linear). **Thm 4.4:** approximate MSE (`≃`: `F^Bayes ≈ F^Cred`,
    posterior variance `≈ α σ²/S`), `Γ*`, `Δ* = Π((F^Cred)² + α σ²/S) − Π (F^Cred)²`; Cor. 4.5 adds the cross term for the total.
  - **Thm 5.4–5.5:** exact credibility: `Y | Θ` in the one-parameter exponential dispersion family (Tweedie `p = 0`, `1 < p < 2`; `p = 2` needs `η² < 1`;
    `p > 2` fails) with conjugate priors gives `F^Bayes = F^Cred` (Jewell 1974) and the MSE formulas. **Thm 6.1–6.2:** `τ² → ∞` (`α → 1`)
    gives classical CL and a new MSEP estimator `Γ̂ + Δ̂` whose `Δ̂` equals the conditional-resampling one of Buchwalder et al.; their `Γ̂`
    is a bit larger by the `σ̂_n²/S_n` terms.
  - Example (six business units, building engineering, `I = 20`): structural parameters by the standard (Bühlmann–Gisler §4.8) estimators;
    `τ̂₀² < 0` → `α₀ = 1` (truncation, no further comment). Reserves: all BU CL 2 987 vs credibility 2 810 (6%; per BU 4–38%); the
    development patterns are smoothed towards the portfolio. Estimated `√mse`: sum 1 254 vs 1 261; per BU the credibility figure is *higher*
    for B, C, E, F: it is an *estimate* of each method's own MSEP, not an out-of-sample comparison, so it does not rank the two. Sum over BU
    *assumes independent business units*; the CL of the pooled triangle (2 746, s.e. 48.4%) differs from the sum (the CL is not additive).
  - **For us:** (i) it is our Core with independent accident years: a diagonal `K`, `Y_{ij}` as observations of the column's mean `F_j`,
    prior = other triangles; the extension that is ours is *dependent* triangles (calendar-year or market effects, cf. Merz–Wüthrich 2007,
    Bühlmann–Moriconi 2015), so cross-BU independence is the assumption we would drop. (ii) The `Δ` formula is exact only given the posterior
    independence of Thm 3.2; the products `Π F_j` are why the ultimate is not a linear predictor, which is why the BLUP framework of
    Finding 76 works on one ratio or one cell at a time. (iii) `τ̂² < 0` truncation: compare our truncation findings (`FINDINGS.md` around lines 1059–1064 and 1093), not re-derived here.
  - Gisler (2006), Mack–Quarg–Braun (2006) and Venter (2006), the comments in the same issue, are read in §10bl.
- Fetch: none; these came from the owner's uploads, so no allowlist change is needed.

### 10bl. Four open copies read: the Mack-vs-BBMW debate and Merz–Wüthrich (2008) (2026-12-09, owner uploaded the PDFs; read in full except data tables)
Closes the "not read" line of §10bk. `www.cambridge.org` and `cambridge.org` added to the Default allowlist today; `scripts/fetch_paper.sh`
no longer refuses `cambridge.org` (CLAUDE.md note). Tested: article page → `citation_pdf_url` → `content/view/…pdf` returns the PDF (Gisler–Wüthrich 2008
fetched as a check). `casact.org` already worked (Merz–Wüthrich fetched with the script). Same issue as BBMW (§10bk), ASTIN Bull. 36(2), 2006.
- **Mack, Quarg & Braun (2006), *The mean square error of prediction in the chain ladder reserving method – a comment*, 543–552.**
  Their BBMW critique in one line: BBMW's conditional-resampling estimation error `Δ²` treats `f̂_l²` as uncorrelated, but they are negatively correlated.
  - **Theorem (their §5):** in Mack's model, `Cov(f̂²_{l−1}, f̂²_l | B_{l−1}) ≤ −σ²_{l−1}σ²_l/(S²_{l−1} f_{l−1}) < 0`. Reason: a high `f̂_{l−1}`
    makes column `l` large, and with `Var ∝ 1/X` that lowers the next factor's variance. The resampled `f̂^{D_K}` have covariance 0 by construction, and
    are not the factors of any run-off triangle (they reuse the old `X_{k,j−1}` as denominator). Hence BBMW (and Murphy 1994, numerically identical,
    Venter) *overstate* `e_{k,j}`; Mack (1993) approximates `E(Σ T_l² + 2ΣT_mT_l | B_l)` by the diagonal terms (it drops the cross terms `E(T_mT_l|B_l)`, which vanish by Mack's uncorrelated-factors theorem).
  - **Two factors, exact (§6):** average estimation error `Var(f̂₁f̂₂|B₁) = f₁²Var f̂₂ + Var f̂₁ f₂² + Var f̂₁ Var f̂₂ + Cov(f̂₁², f̂₂²)`;
    `E CEE_BBMW = Var(f̂₁f̂₂) − Cov(f̂₁²,f̂₂²)` (too high); `E CEE_Mack = Var(f̂₁f̂₂) − (Var f̂₁Var f̂₂ + Cov(f̂₁²,f̂₂²))`: the two correction terms are
    similar in size, opposite in sign, nearly cancel. Enumerated example (3 accident years, `ε = ±1`, 32 triangles): true 2.37, Mack 2.53, BBMW 2.70;
    Mack closer in 22 of 32.
  - Also: BBMW's time-series model is Mack's with `ε` *independent within the accident year*; positivity cannot be repaired without making the `ε`
    dependent on `X_{k,j−1}`, so simulation from it can give negative payments.
  - **For us:** a clean, checkable instance of "shrinking a product of estimated ratios": the first-order (linear) error is the honest one, the
    exact product form needs a joint law the moments do not give. Compare (not checked line by line) Finding 76, which works with one linear predictor at a time
    and not with `Π F_j`.
- **Gisler (2006), *The estimation error in the chain-ladder reserving method: a Bayesian approach*, 554–565.** Same non-informative-prior limit as
  Gisler–Wüthrich (§10bk), for one triangle. `F` random, given `F` Mack/BBMW structure, `a → ∞` prior.
  - **Model I (normal `Y_{kj}|F` with `Var = σ_j²/X_{kj}`, flat prior):** posterior `F_j ~ N(f̂_j, σ_j²/S_j)`, independent across `j`; Bayes MSE
    `X²(Π(f̂² + σ²/S) − Πf̂²)` is exactly BBMW's formula. A Taylor step (3.8) gives Mack's. Drawback: negative `X` possible.
  - **Model II (gamma, `Var = τ_j²F_j²/X`):** posterior `Θ_j = 1/F_j` gamma; `E[F²|D] = f̂²(1 + τ²/(S − τ²))`, infinite if `S ≤ τ²`; estimator
    (3.19) is a bit higher than BBMW. Not exactly BBMW because `σ²_j = τ²_jF_j²` depends on the parameter.
  - **Conclusion:** posterior independence of the `F_j` is *not* a special feature but follows from "Markov given `F`" plus independent priors, so
    `E[ΠF²|D] = ΠE[F²|D]` is legitimate in a Bayesian reading. Which formula is better is "a question of philosophy": average over *triangles* given `B`
    (then Mack, BBMW has an upward bias) or over *true `f`* given the triangle (then BBMW). The difference is practically small. Process variance
    would also change under the strict conditional reading.
  - **For us:** it settles *where* the BBMW/Mack disagreement lives: the reference class of the average, not a mistake in algebra. Our Core is the
    second reading (given data, random parameters); the moment layer is the first (average over data given the parameters). A statement of both in
    Lean-style generality would be a one-page remark; not planned.
- **Venter (2006), *Discussion of The mean square error of prediction in the chain ladder reserving method*, 566–571.** Practitioner's reading.
  - Murphy and Mack differ only in independent vs uncorrelated `f̂`: testable by correlating *squared deviations of the factors* from column
    means; he finds them significantly positive for the 3rd–4th with the 2nd–3rd and 4th–5th factors in BBMW's triangle, which rules out independence
    (consistent with MQB, who prove negative correlation of the squares).
  - Tests of the chain-ladder model (regress incremental on cumulative divided by `√x`; intercept should be 0, slope significant): fail in all
    first five columns; adjacent factors 3→4 and 4→5 significantly negatively correlated; diagonal (calendar-year) effects visible in the last three
    diagonals (average residual −160 758 / 22 930 / 74 814; 1, 3, 6 positive of 7, 8, 8).
  - **Alternative:** multiplicative fixed-effects (Poisson-constant-severity, over-dispersed Poisson MLE = chain-ladder reserve; Hachemeister–Stanard 1975,
    Kremer 1985, Mack 1991, Renshaw–Verrall 1998, Clark 2003). Same reserve, better fit, but standard error 2 827 000 vs Mack 2 447 000 for BBMW's triangle:
    process sd falls ~50%, parameter sd rises ~70%. Reading: fit has to be paid for in parameter variance; PCS is "a parameterised BF".
  - **For us:** the cheap diagnostics (correlation of consecutive factors, residual by diagonal) are the data checks for the independence of accident
    years and the absence of a calendar effect, the two assumptions Findings 91 and 76 lean on; candidates for the app's "check your data" panel
    (Pending line in `studies/PLAN.md`).
- **Merz & Wüthrich (2008), *Modelling the claims development result for solvency purposes*, CAS E-Forum Fall, 542–568.** One-year view of the CL
  model (Mack's M1–M2, Markov). Claims development result `CDR_i(I+1) = E[C_{iJ}|D_I] − E[C_{iJ}|D_{I+1}]` (true), observable `Ĉ^I − Ĉ^{I+1}`.
  - `E[CDR|D_I] = 0` (martingale), so the budget prediction is 0; `Var(CDR_i|D_I) = E[C_{iJ}|D_I]² (σ²_{I−i}/f²_{I−i})/C_{i,I−i}` (2.18).
  - **Results 3.1–3.3** (linearised with `Π(1+a) − 1 ≈ Σa`, A.1): `msep(0) = Ĉ²(Γ̂ + Δ̂)`, `msep(CDR̂) = Ĉ²(Φ̂ + Δ̂)`, with `Ψ̂ = (σ̂²/f̂²)_{I−i}/C_{i,I−i}`,
    `Γ̂ = Φ̂ + Ψ̂`; aggregate adds `2Σ_{k>i}Ĉ_iĈ_k(Φ̂ + Λ̂)` (Λ̂ 3.13): the cross-accident-year term appears again because estimates share `f̂`.
    `msep(0) = msep(CDR̂) + Var(CDR)` (3.11), decoupling prospective (solvency) from retrospective (is the observed result an outlier).
  - **Result 3.5 vs Mack:** the one-year `msep` is Mack's with only the next diagonal's process and estimation error fully kept; later cells are scaled
    by `C_{i,I−i}/S^{I+1}_j ≤ 1`. Corrects a redundant term in (4.25) of Merz–Wüthrich (2007).
  - Example (9 accident years, short-tailed; table of `f̂`, `σ̂²`): observed aggregate CDR −40 075; sd of true CDR 65 412; `msep(CDR̂)^½` 33 856,
    `msep(0)^½` 81 080, Mack total 108 401. Long-tailed lines: one-year about 2/3 of full run-off (AISAM-ACME).
  - **For us:** extends the "which error do you quote" question to a horizon: a pricing actuary asking next-year reserve risk wants Result 3.1, not
    Mack. Not used in Lean (frequentist MSEP of CL, no credibility); the closest piece is the decoupling (3.11), a Pythagoras identity like our
    `BalanceCost`.
- Fetch notes: `fetch_paper.sh` on `casact.org` worked; on `cambridge.org` use the article page's `citation_pdf_url`; `doi.org` stays blocked (403).


### 10bm. Twelve free ASTIN and CAS papers read: correlated triangles, Mack's error, diagnostics, common shocks (2026-12-09, from cambridge.org and casact.org)
Search: at most 6 queries per source. Every paper below opened without a login (ASTIN Bulletin PDFs via the article page's `citation_pdf_url`;
CAS monographs on casact.org). Cambridge search results mark paywalled items "Get access"; free ones carry no marker. Read in full unless noted.
- **Braun (2004), *Prediction error of the chain ladder method applied to correlated run-off triangles*, ASTIN 34(2), 399–423.** Mack for two
  triangles. Assumption: `Cov(F_ik, G_ik | past) = r_k/√(C_{i,k−1}D_{i,k−1})`, accident years independent, `r̂_k` with divisor `n−k−1+w_k²`.
  - Recursions give the covariance of the random error (27), of the estimation error (29)/(31)/(32), and of the sum over accident years (30).
  - RAA general vs auto liability, 14×14: implied factor correlations about 0.25–0.7 in early columns. Portfolio prediction error 509 075 (GL 427 289,
    AL 162 872), implied correlation 0.36; bounds ρ=1: 590 161, ρ=0: 457 278, ρ=−1: 264 417. Pooled chain ladder gives 483 274 and a reserve about
    265 Mio lower; he calls it unusable because the patterns differ.
  - Simplified `r_k = c·s_k t_k`: all implied correlations of ultimates, estimates and totals are ≤ ĉ, so correlation measured on reserves
    understates the correlation of the development. Warns that calendar-year correlation breaks the independence of accident years; remove calendar
    effects first. Cites Brehm (2002), Kirschner et al. (2002), not read.
  - **For us:** the correlation-of-factors route (one parameter per development year, no credibility). Comparator for Finding 88 and S136's "sum of
    parts with correlated covers". It models correlated data, not shared parameter estimates (Finding 91).
- **Mack (1993), *Distribution-free calculation of the standard error of chain ladder reserve estimates*, ASTIN 23(2), 213–225.** Thm 1: the two
  assumptions are exactly what the CL algorithm implies. Thm 2: `f̂_k` unbiased and uncorrelated, though neighbours share data. Thm 3 and Corollary: MSE per
  accident year and total; the cross term goes through the common `f̂`, `σ̂`. Conditional MSE given the data. Taylor–Ashe: Mack s.e. 13% vs 15–16% for
  log-linear models. Notes calendar effects can distort independence of accident years; specification error is not covered. (Replaces the abstract-only
  mention near line 126.)
  - **For us:** the cross term of the total is the Finding 91 mechanism, in the original source.
- **Mack (1999), *The standard error of chain ladder reserve estimates: recursive calculation and inclusion of a tail factor*, ASTIN 29(2), 361–366.**
  Recursive s.e. form; weights `w_ik` with α ∈ {0,1,2}; tail factor with its own estimation and random error (tail 1.05 ± 0.02/0.03 raises the s.e.).
  Total s.e. 4054 on 48 906. **For us:** the tail factor is the one place a prior enters Mack's frame; no credibility.
- **Ajne (1994), *Additivity of chain-ladder projections*, ASTIN 24(2), 311–318.** Thm 1: pooled CL equals the sum of the parts iff, for each accident
  year, (a) equal cumulative-pattern lag or (b) equal rate of volume increase. Thm 2: if one part is at least as long-tailed and at least as fast
  growing, pooled ≤ sum. Lesson: segment when parts differ in both. **For us:** the exact conditions behind the §10bk fact that pooled CL is not the sum.
- **Schmidt & Schnaus (1996), *An extension of Mack's model for the chain ladder method*, ASTIN 26(2), 247–262** (some formulas garbled in extraction).
  Decision-theoretic model with random `F_k`, `E(F_ik|G_k)=F_k`, `Var=V_k/S`. The CL factor is the optimal conditional-MSE predictor of unobserved
  development factors iff weights ∝ 1/var; Mack is a special case. Optimality is for the first unobserved calendar year only; for the ultimate (a product
  of factors) it is left open. **For us:** same logic as Finding 76's single-cell BLP, and the open problem is ours too: products of factors are not linear.
- **Taylor (2003), *Chain ladder bias*, ASTIN 33(2), 313–330.** Under independent increments (`E X(i,j) = α_i β_j`) the CL forecast is biased upward
  (Jensen, convex `Π n̂(k)`; Thm 3); under Mack's dependent model it is unbiased (Thm 1). Consistent with Stanard (1985). **For us:** the two model
  worlds give different CL behaviour; one-line caution for any study that simulates cross-classified data and fits CL.
- **Taylor (1978), *Statistical models for claims run-off*… goodness-of-fit test, ASTIN 10(1), 78–86.** Chi-square test with a compound-Poisson variance
  correction; needs claim counts. **For us:** historical only.
- **Wüthrich (2003), *Claims reserving using Tweedie's compound Poisson model*, ASTIN 33(2), 331–346.** Variance function `μ^p`, `p ∈ (1,2)`, between
  ODP and gamma; mean parameters orthogonal to `(φ, p)`; MSEP = process + estimation with cross-cell covariance from the GLM parameters. Swiss motor:
  p̂ = 1.1741, reserve 1 451 299, MSEP^½ 271 503 (18.7%); ODP 371 208 (21.7%); gamma 336 842 (24.3%); Mack 286 752; lognormal 271 252.
  **For us:** the exponential-dispersion alternative; matches the families where credibility is exact (Gisler–Wüthrich Thm 5.4–5.5).
- **Bühlmann–Merz–Wüthrich et al. (2006), *Final remark*, ASTIN 36(2), 553.** The dispute with Mack is the right form of resampling (complete,
  conditional, compromise), not an algebra error; it applies to bootstrap too. Confirms the §10bl reading.
- **Purcaru & Denuit (2003), *Dependence in dynamic claim frequency credibility models*, ASTIN 33(1), 23–40.** Poisson counts given random effects
  with E=1; static, lognormal, AR(1), exchangeable and copula effects. Latent MPLRD or association passes to the counts; the posterior is stochastically
  increasing in the whole history, not only the total (static model: total only). Distributional. **For us:** observed dependence is inherited from
  the latent effects; background for Finding 88/91.
- **Hardy & Panjer (1998), *A credibility approach to mortality risk*, ASTIN 28(2), 269–283.** Bühlmann–Straub on mortality ratios (19 Canadian
  companies); assumption A4 rules out a common year effect, so they remove the industry trend each year first. **For us:** a published instance of "no
  common calendar effect" in a BS model, the opposite of our common-shock extension; also how to detrend.
- **Lindskog & McNeil (2003), *Common Poisson shock models*, ASTIN 33(2), 209–238** (§§1–5.2 and 5.6 read; 5.3–5.5 unread). Counts driven by m
  independent Poisson shock processes with Bernoulli indicators: `Cov(N_j,N_k) = t Σ_e λ^(e) p_jk^(e)(1,1)`; independent iff all joint terms are 0;
  equivalent fatal-shock form; Panjer recursion. Aggregates: `Cov(Z_j,Z_k) = E(X_j X_k)·Cov(N_j,N_k)` (Prop 7). Dependent severities change the tail
  far more than shocks alone. **For us:** a clean second-moment-only common-shock covariance (a sum over shock types), a candidate template for the
  moment layer; complements Finding 91's pooled-pattern shock.
- **Meyers, CAS Monograph 8 (2nd ed., 2019, `08-Meyers.pdf`)** (read: preface, Ch. 1, 3, 4, 7 definition, 8, 10 intro and summary, 12 summary; unread: Ch. 2, 5, 6, 9, 11, rest of 10, appendix).
  200 Schedule P triangles, p-p plots and KS tests. Mack on incurred has a light tail; Mack and ODP bootstrap on paid over-estimate the ultimate.
  CAY model: `Corr(log C_w, log C_{w−1}) = r/(1+r²)`, zero beyond lag 1; `r > 0` in a large majority, widening the s.e. (1859 vs 1057 for Mack).
  CAY beats independence in 26 of 200 by elpd_loo, but 121 of 200 by elpd_test. CSR (settlement speed-up, a calendar effect) is common. Dependence
  between lines is hard to detect from the upper triangle; main source found is a missed accident-year effect.
  **For us:** empirical support that Mack understates risk through a missing cross-cohort effect, and a benchmark data set and predictive-percentile
  validation for the app.
- **Taylor & McGuire, CAS Monograph 3 (`03-Taylor.pdf`)** (read: Ch. 5 Table 5-4, Ch. 6 §6.2–6.3, Ch. 7 calendar-period passage; rest unread).
  Cross-classified CL total RMSEP 14 076 vs 10 275 from the root of summed accident-year MSEPs: the gap is the shared-parameter covariance (Finding 91
  mechanism). Diagnostics: standardised deviance residuals by accident, development and calendar period, an actual/expected heat map, p-p plot;
  diagonal clusters mean calendar effects. Accident, development, calendar terms are collinear, so impose a simple structure.
  **For us:** the checklist for the app's "check your data" panel (see §10bl).
- **Conclusions.** Nothing free does Bühlmann–Straub across correlated triangles with a closed-form credibility weight: nearest are Gisler–Wüthrich
  (independent triangles) and Braun (correlated factors, no credibility). The shared-estimate cross terms (Mack 1993, Taylor–McGuire) are Finding 91's
  mechanism; Lindskog–McNeil and Purcaru–Denuit are structural precedents for the dependence part of Findings 88 and 91.
- **Seen in search, not fetched or read** (titles only): Cambridge hits on common-shock models for claim arrays, dependence modelling in multivariate
  run-off triangles, one-year and ultimate correlations in dependent triangles, multivariate latent risk (a credibility approach), calendar-year effects
  and the chain ladder, prior information on calendar-year effects, Bayesian chain ladder, double chain ladder. Next batch.
- **Unread or not found:** paywalled items; Meyers Monograph 1; Shapland's ERM monograph and the Clark–Ding–Zhou copula bootstrap (webinar page only);
  Brehm (2002), Kirschner et al. (2002); Mack (1994) CAS Forum and IME papers; Murphy (1994); Venter (1998).
- Fetch notes: `casact.org` site search returns site pages, not PDFs; monograph pages link `/sites/default/files/2021-02/08-Meyers.pdf`, `01-Meyers.PDF`,
  `03-Taylor.pdf`. `doi.org` stays blocked (403).

### 10bn. The §10bm "not fetched" batch: five papers (two open on Cambridge, two supplied PDFs, one arXiv stand-in for a paywalled one) (2026-12-09)
Same procedure as §10bm: Cambridge search by title, `citation_pdf_url` from the article page, `bash scripts/fetch_paper.sh`. Three of the five show
"Get access" on the article page and were **not fetched** from Cambridge; two open without a login and were read. Refers to Finding 88 (delta covariance of the
parameter error across years), Finding 91 (pooled-pattern shock common to cohorts) and Finding 76 (single-cell BLP `Z*`) in `FINDINGS.md`.
- **Delong & Szatkowski (2025), *One-year and ultimate correlations in dependent claims run-off triangles*, Annals of Actuarial Science 19(1), 159–192**
  (open access, CC BY; read §§1–4 and the conclusions in full, §5 numerics and Appendix proofs skimmed; some formulas garbled in extraction).
  Multivariate Hertig lognormal model (Merz–Wüthrich–Hashorva 2012; Wüthrich 2015): `C_{i,j,n} = C_{i,j−1,n} e^{ξ_{i,j,n}}`, `ξ | Θ` Gaussian,
  `Θ ~ N(μ, T)`. Three noise dependences: A cell-wise `ρ`, B plus same-calendar-year `ρ`, C plus AR(1) in calendar year. Parameter uncertainty
  `T = τ²·diag(μ²)`, independent across lines and development years.
  - Thm 2.1 / Cor 2.1: the conditional law of the unseen `ξ` given the seen is the Gaussian BLP; under A or B with **`τ = 0` the unseen noise is
    independent of the seen**, so every cross-year dependence of the reserve comes from `τ > 0` (the shared parameter), not from the noise.
  - §3.3: with `τ ∈ (0,∞)`, `E[Θ₁ | X₁] ≠ E[Θ₁ | X₁, X₂]`, so the prediction and its MSE for one line change with the information set (one line or
    both). To get proper correlations one must use the same information for the stand-alone and the joint risk.
  - Thm 4.5 (any model with the one-year decomposition (4.9), the authors say; the chain ladder only approximately): `ρ^Ult = Σ_k R¹_k R²_k ρ^{1Y}_k`,
    `R^n_k` the sd share of the one-year loss in calendar year `k` in the ultimate sd (root sign lost in extraction), so the ultimate correlation is a weighted
    mean of the one-year correlations, `C·min ρ^{1Y} ≤ ρ^Ult ≤ max ρ^{1Y}` with `C = 2√L/(1+L²)` from Cassels' inequality; the two cannot all be equal unless
    the run-off patterns are proportional. Thm 4.6 (exponential volatility `σ_j = σ₀e^{−αj}`): `ρ^Ult ≈ √((1−e^{−2α₁})(1−e^{−2α₂}))/(1−e^{−(α₁+α₂)}) · ρ^{1Y}`,
    equal only if `α₁ = α₂`. Polish Solvency II data, 11 lines: capital misestimated by up to 4% from using the wrong one; a synthetic case gives 7.5%.
  - **For us:** (a) *F88*: dependence B is a calendar-year shock on the new diagonal, the same object as the calendar effect Finding 88 notes but does not separate;
    their `τ = 0 ⇒ independent` is the exact counterpart of F88's statement that without parameter error the neighbouring periods' errors are uncorrelated,
    and `τ > 0` plays the role of the delta covariance. (b) *F91*: their `T` is diagonal, **independent across lines**; Finding 91 is the case with a shared
    pattern, i.e. `T` with non-zero cross-line blocks. Nothing here treats it (S150 simulates it: a cross-line block is a flat cohort-level correlation, not F91's nested pattern-error factor). (c) *F76*: §3.3 is the Finding 76 point (the BLP depends on what is
    conditioned on) for two lines. (d) New usable fact, moments only: ultimate covariance = sum of one-year covariances when the yearly increments are
    uncorrelated, so a correlation between covers is horizon-dependent; relevant to S136's "sum of parts with correlated covers". Gaussian world, correlations
    are inputs (never fitted); no credibility.
- **Englund, Guillén, Gustafsson, Nielsen & Nielsen (2008), *Multivariate latent risk: a credibility approach*, ASTIN 38(1), 137–146** (open; read in full, 10 pages; already
  logged in §10b, no change to that entry).
  Poisson counts `N_{ijp}` with a-priori means `λ_{ijp}`, latent `Q_i = (Q_{i1},…,Q_{iP})`, `E Q = 1`, `Cov Q = T` (one latent risk per line, correlation not 1),
  customers independent. Estimator = the generic vector BLP, eq. (2): `Q̂_i = E Q_i + Cov(Q_i, Ȳ_i) Var(Ȳ_i)⁻¹ (Ȳ_i − E Ȳ_i)`. Time-dependent version (§3):
  `Cov(Q_{ijp}, Q_{ij*p*}) = r_{pp*}^{|j−j*|} τ²_{pp*}` (same customer), a stationary vector process. Structural parameters by numerical weighted least squares (3), starting
  from the one-dimensional fits. Danish commercial water damage and theft, 7 656 policies: `τ²₁₂ = 0.619` (so latent correlation `0.619/√(0.447·1.702) ≈ 0.71`
  in the simple model; the paper says "0.6"), `r₁₂ = 0.351`; the two-dimensional models beat the one-dimensional in a hold-out year only "slightly" (no test given).
  - **Does it give a closed-form credibility weight for correlated risks? No.** Only the one-dimensional Bühlmann–Straub weight `a_i = λ_i·/(λ_i· + τ⁻²)` is explicit (eq. 1).
    For correlated latent risks the answer is the matrix BLP (2), a closed form only in the sense "covariance times inverse covariance": no scalar `Z`, no
    expression of the cross-line weight in terms of `ρ`, `τ²` and exposures, no moment estimators (the `τ²`, `r` come from a numerical optimisation).
    The correlation is between the *latent risks of one customer's lines*, customers independent; **correlation between different risks' data**, the thesis's
    setting, is not treated.
  - **For us:** a published instance of the Core/`K` level (BLP with a given positive definite covariance): with `T ⊗` exposure structure it should be a corollary
    of the Core results (not checked in Lean here); the explicit cross-line weight that the paper lacks is what our Core formulas supply for the 2-line, equal-exposure case.
    Relation to Finding 76: same projection `Cov(target, data)·Var(data)⁻¹`, there with `Cov(V,R)/Var R` for a single row and known `p`; here with a vector of lines.
    Not related to F88/F91 (no parameter error, no shared estimates).
- **Three more, read after the first pass (2026-12-09).** The paywalled Cambridge pages were replaced by: the arXiv preprint Taylor & Vu (a follow-up on common shocks, **not** the
  Avanzi–Taylor–Wong 2018 paper itself, which stays unread), and two PDFs supplied by the owner (Merz et al.; Brydon & Verrall; both Cambridge copies, not fetched by
  `fetch_paper.sh`, not stored in the repo). All three read in full except Taylor–Vu §6 numerics and appendices (skimmed).
  - **Taylor & Vu (2021), *Auto-balanced common shock claim models*, arXiv 2112.14715** (fetched `.papers/arxiv-2112.14715.*`). Common shocks on claim arrays in the
    general frame of Avanzi–Taylor–Wong (2018): `X^{(n)}_{ij} = α W_{π(i,j)} + β W^{(n)}_{π(i,j)} + Z^{(n)}_{ij}`, an *umbrella* shock common to all arrays (lines), an
    *array-specific* shock, and an idiosyncratic part, on any partition of the cells (cell, row, column, calendar diagonal, or several at once, eq. 5.4). Tweedie
    shocks stay Tweedie iff the mixing constants are `α = θ_W/θ_Z` (Lemma 3.1); cell moments `E X = μ(1 + v/v_π + v/v^{(n)}_π)`, `Var X = σ²(…)` (Lemma 4.1).
    **Auto-balance** (Prop 5.1, 5.7): the shocks' proportional share of each cell's mean is the same in every cell iff the coefficients of variation obey
    `v_{ij} = C^{(n)} v_π`, `v_{ij}= K^{(n)} v^{(n)}_π` (shock CoVs constant over connected classes of cells, Prop 5.8; congruent arrays not needed, Prop 5.13).
    Numerics: two synthetic 15×15 triangles, `p = 1.8`; shock shares 1–11% of the mean.
    - **For us:** (a) *F91*: the pooled-pattern error of Finding 91 enters the loss ratio as `−m_j δ_t`, i.e. a common factor whose weight is proportional to the cell level
      `m_j`: that is exactly an auto-balanced shock (constant proportional share), so Prop 5.1 says when a Tweedie common-shock simulator can mimic it; the paper's *umbrella
      across arrays* is the cross-cohort part F91 needs, but its shock is a *given random variable*, not the estimation error of a fitted pattern, so it does not say
      what a fit reads. (b) *F88*: the diagonal partition (Ex. 5.11) is a calendar-year shock. (c) Cross-cell covariance is not stated in the text read (only marginals);
      it follows as `αα' Var W` within a shared subset. (d) Distributional (Tweedie), balance is a modelling convenience, not a statistical property. Background only.
  - **Merz, Wüthrich & Hashorva (2013), *Dependence modelling in multivariate claims run-off triangles*, Annals of Actuarial Science 7(1), 3–25** (owner's PDF; read in
    full, appendix proofs skimmed). The source of the Hertig-type model used by Delong–Szatkowski: `ξ_{i,j,n} = log(C_{ijn}/C_{i,j−1,n})`, `ξ | Θ ~ N(AΘ, Σ)`,
    `Θ ~ N(μ, T)`. Unconditional law `N(Aμ, Σ + A T A')` (Thm 3.1): **the parameter prior adds `A T A'`, i.e. the same covariance block `T_{(j,n),(z,m)}` between *every* two
    accident years**, a shared-parameter term (no accident-year parameter). Predictive law is the Gaussian BLP (Thm 3.4), ultimate predictor and MSEP in closed form (Thm 4.1, 4.3),
    claims development result Thm 5.2. Case study = Braun (2004)'s GL and MTPL triangles, `T = τ²·1`, `τ = 1` (diagonal: independent prior across lines); `Σ = diag(ρ_σ) Λ diag(ρ_σ)`
    with accounting-year correlation `r` and cell-wise cross-line correlation. Conclusions 1–5: accounting-year dependence raises the prediction error a lot and non-linearly;
    the "average implied correlation between accident years" can exceed 1 (it divides a covariance from one model by a variance from another) and need not rise with `r`;
    cell-wise cross-line dependence adds only moderately; a top-down overall correlation (Solvency II, SST) tends to understate the error; correlation is only reliable bottom-up.
    - **For us:** (a) *F88*: `A T A'` is the Bayesian, Gaussian form of the delta covariance (shared estimated parameter ⇒ correlated errors across accident years);
      MWH have no accident-year parameter and no estimation of `Σ`, `T`, so no fitted-`K` analogue. (b) *F91*: the cross-line blocks of `T` are free in the theory and set to zero in
      the study; **taking them non-zero is the pooled-pattern shock of Finding 91** (a pattern shared by lines/cohorts), so the framework contains F91 as a case nobody ran.
      (c) *F76*: Thm 3.4 is the same conditional-mean-given-data projection as the BLP of Finding 76, in logs and with Gaussian `T`. (d) Conclusion 2 is a caution for any
      "implied correlation" read-off from reserves: Braun's bound result (§10bm) says the same.
  - **Brydon & Verrall (2009), *Calendar year effects, claims inflation and the chain-ladder technique*, Annals of Actuarial Science 4(2), 287–301** (owner's PDF; read in full).
    Fits an over-dispersed Poisson age-period-cohort model `E C_{ij} = exp(μ + α_i + β_j + γ_{i+j−1})` (identified by Kuang–Nielsen–Nielsen 2008) to the *completed square* from
    the chain ladder, to read off the calendar-year effects the chain ladder implicitly projects, in 10×10 synthetic experiments. Findings: with a constant past calendar trend the
    CL projects it; with a varying trend it does **not** project a constant (not I(1)), nor a linear trend (not I(2), I(3)): it behaves like a weighted average of past
    calendar effects with the most recent weighted most; a shock in the latest diagonal pulls the future trend up and is followed by an "inflationary dip" in the next year, so a
    1-year VaR from a CL bootstrap may be understated; correlations arise "purely from the arithmetic" of the CL. Advice: examine calendar effects, model them unless the trend is
    constant or absent, and treat CL as a back-of-the-envelope method. Point forecasts only, synthetic data, no standard errors.
    - **For us:** (a) *F88*: the empirical side of F88's note that a calendar effect on the latest diagonal acts like a common shock the CL reads and carries forward; their
      "most weight on the latest diagonal" is the same structure as a fitted `p̂` weighted to recent years. (b) *F91*: the CL's implicit calendar projection is a
      second route by which a fitted pattern carries common (diagonal) information; not the pooled-over-cohorts route. (c) *F76*: none directly. For the app's "check your data"
      panel (§10bm Taylor–McGuire): add a latest-diagonal shock test.
- **Conclusions.** None of the five has a closed-form cross-risk credibility weight with parameter error (Englund et al.: matrix BLP only), and none runs the pooled-pattern shock of
  Finding 91 or a fitted-parameter delta covariance (Finding 88). The nearest structure is Merz–Wüthrich–Hashorva's `Σ + A T A'`: the `A T A'` term is the Gaussian counterpart of Finding 88's
  cross-year covariance, and **its cross-line blocks of `T` are the Finding 91 case**, free in the theory and set to zero in every study read (MWH, Delong–Szatkowski). Taylor–Vu's
  auto-balance says a shock with constant proportional share (as F91's `−m_jδ_t`) is a well-formed Tweedie common shock. Brydon–Verrall: the CL itself reads the latest calendar diagonal
  with most weight. Delong–Szatkowski's horizon identity (Thm 4.5) is the one new second-moment fact. Unread still: Avanzi–Taylor–Wong (2018), paywalled.
  Possible next step (exploration, Lean-free): a simulation with a non-zero cross-line block of `T` in the MWH model, compared with Finding 91's S143.
- **Fetch notes:** `https://www.cambridge.org/core/search?q=<title>` works without a filter; adding `&filters[journalTitle]=ASTIN` returned nothing. Two of the five papers are in
  *Annals of Actuarial Science*, not ASTIN (Merz et al., Delong–Szatkowski, Brydon–Verrall). Access status: the page contains the text "Get access" only for paywalled items (free ones show
  `has-access`). Saved: `.papers/one-cambridge.*`, `.papers/mlr-cambridge.*` (gitignored).

### 10bo. Exposure curves and low-rank structure for S153 (2026-12-09; abstracts only, SciSpace / alphaXiv)
- *Bernegger (1997), "The Swiss Re exposure curves and the MBBEFD distribution class", ASTIN Bull. 27(1); Dutang et al. (2016) vignette; Gatti–Wüthrich (2023/24).* The exposure curve `G(x) = E[min(Y, x)]/E[Y]` is a function of the *damage ratio* `Y/MPL` only: the scale-family assumption (claims `s·Y`, the same law up to the sum insured) that Finding 98 turns into a rank-one `Λ`. Used for the idea, not the curves: S153 needs only `h(s) = E g(sY)`.
- *Mack–Fackler (2003), exposure rating in liability; Parodi (2020), generalised exposure rating.* Both say scalability breaks down in liability and for large risks (claim sizes not scaled by the sum insured; uncertain MPL), which is the misspecified world S153 prices: a cohort-varying tail shape.
- *Low-rank covariance (alphaXiv search).* Factor/spiked-covariance and group-shrinkage work (2023–26) is high-dimensional (`p ≫ n`); nothing found on a rank-constrained between-group matrix in credibility with `P ≈ 3–6`. The rank-`k` PSD fit used (truncated eigendecomposition, also after whitening by `Ŝ̄`) is the standard Frobenius/generalized-eigen one, not new.
- **For us.** S153: the geometry is right (rank ≤ 2 within 3–5%) but truncation does not pay at `P = 3`; retest at `P ≥ 6`.

### 10bp. The winner's curse of a data-chosen cut: clustering tests, selective inference, fission (2026-12-09, for Finding 99 and review lead L1; SciSpace and alphaXiv, abstracts only)
- **Engelman & Hartigan (1969, JASA), Hartigan (1978, Ann. Statist. 6, "Asymptotic distributions for clustering
  criteria"), Bock (1985, J. Classification)**: the best two-group split of a univariate sample maximises the
  between-group sum of squares; for a normal sample with no clusters it explains `2/π` of the total, and the max-F
  statistic gives a test for clusters. García-Escudero, Gordaliza & Matrán (2009) robustify it by trimming.
  **Used:** the null constant `2/π`, which Finding 99's pathwise floor `(Σw|x − x̄|)²/W` attains asymptotically
  (Geary's ratio squared). **New here:** the floor holds for every data set and any weights, and its null mean
  is a distribution-free lower bound for independent noise (`CutCurse.lean`); read as search degrees of freedom of a
  credibility cut and as the fake group credibility it induces.
- **Selective inference after clustering.** Gao, Bien & Witten (2024, JASA; §10x); Selective inference for
  clustering under unknown covariance (arXiv 2610.17458, 2026), exact selective inference for spectral clustering
  (arXiv 2611.04995, 2026), a review of inference conditional on selection (arXiv 2604.09779, 2026); FDR control via
  data splitting for testing after clustering (arXiv 2410.06451). All condition on the chosen clusters under normal
  noise (or split the sample). Not used: they test a gap, they do not price a blend; a selection-adjusted merge test
  would go in a `*Normal.lean` file.
- **Data fission / thinning in practice.** Leiner et al. (arXiv 2112.11079), Neufeld et al. (arXiv 2301.07276, §10x);
  limits for post-clustering analysis (arXiv 2405.13591: fission needs the noise law and loses power); data thinning
  for small-area model validation (arXiv 2604.04141, 2026): the SAE analogue of choosing on one half and blending on
  the other. Not used: distribution layer only; held-out years remain the distribution-free split.
- **Insurance clustering with soft membership.** Xie, Gan & Lawniczak (2024, Asia-Pacific J. Risk Ins.; Gaussian
  mixture regression for territories), Xie & Gan (2023, Risks; fuzzy c-means + GLMM), Abed & Payandeh Najafabadi (2025,
  AAS, mixture credibility formulas), Lee & Jeong (2024, AAS, fused intercepts by ADMM), Lindholm (2023, SAJ, tariff
  cells from a partition of predictions); van Rijn, Weber & Merz (2026, §5) cluster credibility estimates hard. None
  corrects for the selection. Not used yet; candidates for "soft membership as remedy" if that thread opens.

### 10bq. Choosing between pooling and a data-chosen cut: modality tests, search degrees of freedom, NPMLE (2026-12-09, for S157 and Finding 100; SciSpace and alphaXiv, abstracts only)
- **Modality and cluster tests.** Hartigan & Hartigan (1985, Ann. Statist. 13, the dip test), Hartigan (1985, J.
  Classification, review: likelihood tests for the number of mixture components fail), Engelman & Hartigan (1969) max-F
  and its trimmed version (García-Escudero et al. 2009; §10bp), SigClust and its relative-fit test (Liu et al. 2008;
  Chakravarti, Balakrishnan & Wasserman 2019, arXiv: low power over large regions), Z-Dip (2025, simulated null),
  Hennig (2010, merging mixture components: "not identifiable, needs a cluster concept"). **Used:** the max-F share
  `B*/T` with a simulated normal null (scale-free, so exact under normal levels at every `Z`) as rule (a) of S157. All
  are tests, so they need a level: the 5% is a hand-set number.
- **Selection-aware risk.** Efron (2004) covariance penalties, Ye (1998) GDF, Tibshirani (2015) search df (§10x).
  **Used:** the cut's df `Σ cov(gⱼ, xⱼ)/σ²` by parametric bootstrap, as a penalty (rule CP) and inside the
  group credibility (rule hierD). The bootstrap centre matters: centred at `x` the spread is doubled and the penalty for
  a hierarchical fit is too small (CP picked it at the null); centred at the moment-matched fit `x̄ + √Ẑ(x − x̄)`
  (Louis 1984, JASA 79, constrained Bayes; Ghosh 1992) it works.
- **Nonparametric empirical Bayes (normal noise).** Kiefer–Wolfowitz NPMLE of the level law, Jiang & Zhang (2009,
  Ann. Statist. 37, GMLEB), Koenker & Mizera (2014, JASA); adaptivity to finitely discrete mixing laws (arXiv
  2604.12087), smooth NPMLE (arXiv 2603.27843), NPMLE minimax for compound decisions (arXiv 2309.11401). It adapts to
  both a step and a spread with no selection step, so it is the literature's answer to "step or spread". **Used:** as a
  reference column (S157, NPEB). It needs the noise law and is not linear, so it belongs to a `*Normal.lean` layer at most.


### 10br. Structured covariance of many cohorts (`K = L + C + S`): spatial small-area models, low-rank plus tapered, decision-loss covariance estimation (2026-12-10, for S158 and review lead L2; SciSpace and alphaXiv, abstracts only; Fonseca's paper read as alphaXiv's summary report, OA)
Searched first in the repo: §6 (tapering, S33–S35), §10ai (crop-insurance spatial credibility, S106/S107), §10q (Poon & Lu 2015; "spatial line, for later": nothing more found then), §10h/§10bo (low-rank `P ≈ 3–6`), MINQUE/REML lines (~l. 711, 806–870, 1692), §10am (totals, systemic risk). What follows is only what those did not hold.
- **Spatial small-area models (area level; the SAR/CAR line).** Petrucci, Pratesi & Salvati (2005), Pratesi & Salvati (2008, *Stat. Methods Appl.* 17, "SEBLUP"), Pratesi & Salvati (2009, *J. Official Stat.*), Singh, Shukla & Kundu (2005, spatio-temporal, Kalman), Saei & Chambers (2003/2005, out-of-sample areas, REML), Chandra, Salvati & Chambers (2007), Pratesi, Salvati & Molina (2007, bootstrap MSE of the spatial EBLUP), Pereira & Coelho (2012, *Revstat*, spatio-temporal FH), Porter, Wikle & Holan (2014–15, multivariate and ICAR FH). One model throughout: the **area effects** `vᵢ` get a SAR or CAR covariance `σ²_v (I − ρW)⁻¹(I − ρWᵀ)⁻¹` with one `ρ` and a contiguity `W`; fitted by ML/REML; scored by the MSE of each area's EBLUP (area by area). Result stated in the abstracts: modest gains when `ρ` is large and the areas' own variance is small (Pratesi & Salvati: "reduces variance and bias of the EBLUP" on lattice simulations). **Not seen:** any score of the **sum** of the areas' predictions, any noise (sampling-error) correlation across areas (sampling errors `eᵢ` are independent in all of these), a comparison of the spatial structure with a diagonal-plus-constant one. So the models put the dependence in the **levels** (our `τ²`-side) and ours (thesis, S106) in the **noise** (`Σ` side); the premium under the two is the same BLUP formula with a different matrix. **Used:** as the name for what S107/S158 call `dist` (a one-parameter spatial fit, here exponential in great-circle distance, on the noise).
- **Spatial random effects, reduced rank, and low-rank plus tapered.** Cressie & Johannesson (2008, fixed-rank kriging); Zammit-Mangion & Cressie (2021, *JSS*, FRK: `K = SᵀMS + diag`, ML/EM); Bradley, Cressie & Shi (2011, rank and basis selection by generalized degrees of freedom and information criteria) and (2016, *Statistics Surveys*, comparison of seven spatial predictors: kriging, FRK, predictive process, SPDE, lattice kriging, splines, distance weighting); Pazdernik, Maitra & Nychka (2018) and Pazdernik & Maitra (2021): REML for the SRE model, basis range estimated by AECM; Rivera (2015/2019): the FRK `M` need not be positive definite, an iterative fix; **Katzfuss (2013, *Environmetrics*, "Bayesian nonstationary spatial modeling for very large datasets")**: **low-rank component for medium-to-long range plus a tapered (compactly supported) remainder for local dependence** = exactly `K = C + (L ∘ taper) + S` in our naming, used there for speed and for a nonstationary field, scored by kriging error; Romary & Desassis (2018): the same combination with a lasso-chosen low-rank part. **Used:** the sum of a low-rank and a tapered part is standard in kriging; our `dist+rank` is that combination with the factor part on the residual of a decay fit; **not new**. Rank is chosen there by information criteria or generalized d.f.; S158 uses leave-one-year-out loss on the cross products, the only tuning.
- **Totals and benchmarking.** The small-area literature treats the sum of area predictions as a **constraint**, not a quantity to be scored: benchmarking (Datta, Ghosh, Steorts & Maples 2011, *Test*, Bayesian benchmarking; Ugarte, Militino & Goicoa 2009, restricted LMM; Kubokawa 2012 and Kubokawa, Hasukawa & Takahashi 2014, constrained EBLUP and its MSE; Steorts & Ghosh 2013/2022: the **excess MSE from benchmarking is `O(m⁻¹)`**; Berg & Fuller 2018; Chikamatsu & Kubokawa 2022, benchmarked linear shrinkage without normality) forces `Σᵢ ŷᵢ` to equal a reliable direct estimate of the larger area. That is a different route to the same worry (a sum of shrunk predictions need not be right): it needs an external total, which a pricing book has not. **Not seen:** the effect of the *covariance model* on the error of the aggregate with no benchmark; this is S158's question.
- **Covariance estimators judged by the decision, not the matrix.** Fonseca (2026, arXiv 2606.27462, alphaXiv report; OA): the regret of the global-minimum-variance portfolio from a plug-in `Σ̂` is **exactly** `(ŵ − w)ᵀΣ(ŵ − w)`, `ŵ − w` depends on the error `E = Σ̂ − Σ` only through `Ew` to first order, so `p − 1` of the `p²` error directions are invisible (scale `E = cΣ` is one), and the bound is `‖w‖²‖E‖²cond(Σ)`; the abstract's complaint is the one of review lead L2 ("estimators are universally evaluated by matrix-norm loss"). Also Kourtis, Dotsis & Markellos (2011, shrink the inverse by out-of-sample portfolio variance), Liu (2014, cross-validated Ledoit–Wolf intensity), Dutta & Jain (2023/24, portfolio risk as the loss for GGM, shrinkage and thresholding, RMT), Senneret, Malevergne & Abry (2016, covariance against precision, direct/factor/shrinkage/sparse), Ledoit & Wolf (2003, 2017). Matrix-aware proper scoring rules for forecast covariances: arXiv 2609.01648 (abstract only). **Used:** the GMVP is the same object as our GLS mean `b` (§1: our `b` *is* the GMV portfolio), and the same blind-subspace geometry should hold for it: the first-order effect of `K̂ − K` on `b` runs through `(K̂ − K)·(GLS weights)`. For the **total premium** the relevant vector is the volume-share vector, not the GLS weights; that is S158's general target (in its LOG entry; no Finding number yet). Not read beyond the report.
- **Other.** arXiv 2411.04520 (2024), a structured estimator for large covariance matrices with pairwise and spatial covariates (abstract only; `p ≫ n`); arXiv 2609.09944 (2026), hierarchically rank-structured covariance from few samples (abstract only; CFD); arXiv 2610.11266 (2026), regularized SAE with graph-Laplacian *benchmarking* priors; 2404.12463 (2024), spatially *selected* and dependent random effects in area-level SAE (abstracts only, background).
- **For us.** (1) `K = L + C + S` is the standard menu; there is no new estimator in it. (2) The small-area papers put spatial dependence in the levels, score areas one by one and treat the total as a constraint; none scores the unconstrained total under a mis-specified `K̂`. (3) Decision-loss covariance estimation is a live line (2026) with an exact identity for the GMVP; the credibility analogue (our `b` and the total premium) is what S158 and the Finding it leads to state.
