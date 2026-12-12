# Roadmap: what is open, and where it is planned

The one document for future points; the README links here. It is a map, not a
plan: each thread says in a few lines where it stands and points to the file
that holds the detail (so nothing is restated). Rewritten 2026-12-07 (the first
version, 2026-11-11, had fallen behind: most of its items are done). Finished
work lives in `PROGRESS.md` (every theorem) and `FINDINGS.md` (every result that
went beyond the thesis); the document queues are in `studies/PLAN.md`,
`handbook/outline.md`, `paper/outline.md` and `studies/thesis-topics/outline.md`.

**Aim.** Results useful to a pricing actuary with real portfolio data: correlated
cohorts, unequal volumes, short histories, skewed claims; proved for every world
where possible, illustrated in the app.

## 1. Where the project stands

The thesis model and everything built on it is proved, with no `sorry`:
- **Core and models** (`Core`, `Model`, `Unequal`, `Blend`), estimators and their
  moments, damping, plug-in predictors (`PlugIn*`, distribution-free, with a normal-noise layer).
- **Extensions done:** k-means bridge (`KMeansBridge`: pooling is weighted k-means,
  optimal cohorts are intervals; unequal `V` is a counterexample, Finding 14),
  group levels (`Hierarchical*`), crossed levels (`Crossed*`, Henderson's equations),
  period shock and process noise (`Shock*`), common factor, season and cohorts
  entering and leaving (`Factor*`, `Season`; general autocovariance, AR(1) as the
  example, so "serial correlation" is covered), known trend (`Trend`),
  vector levels with Hachemeister and Jewell-type frequency × severity (`CoreVector`,
  `FreqSev*`), claim-size layers and XoL (`Layers`, `Layer*`), variance and tariff
  blends, and Benktander / BF / chain-ladder weights with pooled plug-in
  (`Benktander*`, `BlupPrice`).
- **Documents:** handbook, paper, blueprint, app (`/app/`), thesis proposal.

## 2. Open threads

### 2a. Ultimates for pricing (the active thread)
Ultimates of past and current accident years as noisy, correlated inputs to
pricing. Plan with chat-sized steps: [`studies/PLAN-ultimates.md`](../studies/PLAN-ultimates.md);
background: [`ultimates-pricing.md`](ultimates-pricing.md), [`ultimate-se.md`](ultimate-se.md).
- Open: **U5** (estimated ultimates into the pricing BLUP; Opus; the main prize,
  Findings 89–91 so far), **U1b–U1d** (public data sets in the app), **U3**
  (no hand-set `φ`, only if U5 needs it), **U7** (diagnostics), **R6** (split `engine.js`).
- Parked by the owner (2026-12-06): the pooled-MINQUE / `Ẑ`-shrinkage side
  threads (Findings 78–81), listed under "Parked" in `studies/PLAN.md`.

### 2b. Classical extensions without correlation (Lean, not started)
Correlation is one choice of `K`; these extend the linear second-moment theory itself.
- **Scalar inhomogeneous credibility.** Known collective mean `μ`: best `z` for
  `μ + z(μ̂ⱼ − μ)`, a short Core corollary (the vector version exists:
  `CoreVector.moments_bestZ_buhlmannGisler`). Compare with the homogeneous `z` of eq. (26).
- **General target (evolutionary credibility).** Predict a random `Y` with known
  `Cov(Y, μ̂)`: next period under random-walk or AR(1) levels (Gerber & Jones 1975;
  Bühlmann & Gisler ch. 9, Kalman filter). Much is already there (`Core.Target`,
  `Blup`); check first what is genuinely new.
- **Balanced loss.** `ω(δ − X̄)² + (1 − ω)(δ − target)²` (Zhang & Chen 2018,
  `studies/literature.md` §3): still quadratic, so the best `z` should be a convex
  shift of eq. (26); prove at Core level.
- **Period shocks, interpreted.** One short theorem: a common period effect is an
  equal correlation `ρ`; loadings `λᵢλⱼ` give the rank-one `K` (`Shock.posSemidef_loadings`
  is the building block; check whether the interpretation is already stated).

### 2c. The app
Plan and queue: [`studies/PLAN.md`](../studies/PLAN.md). Open: step 4 (page switches
and offline for `gainPrice`, `covTheta`, `corrTheta` on ragged data), step 5 (prove
the gaps the app shows to matter; badges turn "proved"), step 6 (handbook link and
screenshots). The app illustrates the framework; it is not a tool (no upload).

### 2d. Practice
- **Reference implementation** in R (the thesis code is R): data → estimators →
  damped `K̂` → `b`, `z` → premiums, tested by the proved identities (balance,
  Bühlmann–Straub at `ρ = 0`) on a public dataset. Not started; the JS engine
  (`app/engine.js`) is the working implementation so far.
- **Card data and the thesis proposal.** Student-facing plan: `notes/card-data.md`
  (Step 7b data comparison, Step 8 documents) and `studies/thesis-topics/`.
  Left to the student: number of factors, equal loadings, pandemic, reporting
  delay, grain, new cardholders.
- **XoL, experience against exposure rating.** Eq. (7) applies as is; the layer
  files cover the claims-size side. Not done: the experience-MLE plus rating-tool
  worked example and the tool's bias estimate ([`xol-blend.md`](xol-blend.md)).
- **Plug-in honesty.** Proved: the exact MSE identity, normal and symmetric cases,
  truncation of `τ̂²` (damping). Open: efficiency of the fitted weights in general
  (REML, variance of the fitted `z`), PLAN G-items.

### 2e. Deterministic trend and further papers
Hachemeister's regression model is proved in `CoreVector`; what is open is the
*estimated* trend (known common trend is done in `Trend`): [`time-trends.md`](time-trends.md).
Further credibility papers to formalize in thesis notation, each its own
`Credibility/<Topic>.lean` and blueprint chapter, come from the weekly scan
(`studies/weekly/`) and `studies/literature.md`.

### 2f. Unifying the framework (owner, 2026-12-12)
Organise files, blueprint and Findings by one spine (seven parts: models, restricted rules,
moments, fitting, price of fitting, selection, beyond second moments) and prove three general
results whose instances are now separate proofs (generic Henderson III, restricted classes in
the `K`-metric, one MSE primitive). Plan, steps U0–U6: [`unification.md`](unification.md).

## 3. Open problems (research questions)

- **Choosing cohorts from the data.** Choose the partition that minimises the total
  credibility MSE itself, not a Euclidean clustering of credibility estimates (van Rijn,
  Weber, Merz, arXiv:2611.07110). Known: for exposure-weighted pooling and for the
  blend with a common variance the optimum is intervals of the sorted levels (dynamic
  programming); with unequal variances it need not be (Finding 14,
  [`kmeans-bridge.md`](kmeans-bridge.md), [`merging-cohorts.md`](merging-cohorts.md)).
  Open: how choosing cohorts from the same data biases the second-stage estimate
  (winner's curse), and how correlation between cohorts changes the optimal partition.
  Starting points: Diao & Weng, NAAJ 23(2) (2019); Campo & Antonio, AAS 18(3) (2024),
  arXiv:2304.09046.
- **Hierarchical credibility.** Open: consistency of the assumptions and efficient
  estimation of `φ` from all pairs (PLAN G4).
- **Crossed levels beyond the balanced case.** The proofs cover the general design
  (`Crossed*`); open: estimation of the three variances from unbalanced tables in
  practice, and the app world for it ([`crossed-2x2.md`](crossed-2x2.md)).
- **Skewed claims.** Third and fourth moments of the noise (`fourth-moments.md`,
  `Cumulants`, `VarianceFunction`): what a fitted blend loses when the second-moment
  fit is unstable (Findings 68, 82).

## 4. Low priority

- **Complex numbers.** Remark now: `b = K⁻¹1 / 1ᵀK⁻¹1` is the minimum-variance
  distortionless-response (Capon) beamformer of array signal processing, where the
  data are complex; worth one blueprint remark. Later, one file: Core for Hermitian `K`
  over `RCLike`. Catch: complex variables also have a pseudo-covariance, so "only first
  and second moments" splits into a proper and a general case.

## 5. Suggested order

1. The ultimates thread (2a), U5 first; it is the active direction.
2. The three short Core results of 2b (Sonnet-sized except the general target), each
   with its blueprint entry.
3. The R reference implementation and the handbook link for the app (2d, 2c).
4. Research questions (3) when a study or the weekly scan gives a starting point.

Keep this file current: when a thread closes, delete it here and let `PROGRESS.md`
and `FINDINGS.md` carry the record.
