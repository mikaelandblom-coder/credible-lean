# Roadmap: what is open, and where it is planned

The one document for future points; the README links here. It is a map, not a
plan: each thread says in a few lines where it stands and points to the file
that holds the detail (so nothing is restated). Rewritten 2026-12-13 (§1, §2, §5; earlier
2026-12-07). Finished work lives in `PROGRESS.md` (every theorem) and `FINDINGS.md` (every result that
went beyond the thesis); the document queues are in `studies/PLAN.md`,
`handbook/outline.md`, `paper/outline.md` and `studies/thesis-topics/outline.md`.

**Aim.** Results useful to a pricing actuary with real portfolio data: correlated
cohorts, unequal volumes, short histories, skewed claims; proved for every world
where possible, illustrated in the app.

## 1. Where the project stands

The thesis model and everything built on it is proved, with no `sorry`
(2,173 theorems, `PROGRESS.md`; 132 Findings, `FINDINGS.md`; 210 studies, `studies/LOG.md`).
One spine, seven parts A–G (`unification.md` §2): predict a target from data with
`E x = Xβ`, `Cov x = K`; every rule costs its `K`-distance to the best one.
- **Folders by part** (`layout.md`, done U5/U5b, 2026-12-13): `Credibility/` has `Models/` (A),
  `Core/` (B), `Moments/` (C), `Fitting/` (D), `Price/` (E), `Selection/` (F), `HigherMoments/`
  and `Distribution/` (G, distribution-free and the optional distribution layer;
  `scripts/check_distribution_layer.py`), `Reserving/`, `ForMathlib/`. Declaration names did not change.
- **Unification U0–U6 done** (`unification.md`): parts tagged everywhere (U0), one Henderson III /
  `Core.UnbiasedMean` (U1), restricted classes priced in general (U2), one MSE primitive
  `Core.predMse` (U3), folders (U5), blueprint under `\part` A–G (U6). Open: **unification U4** (the cross
  term beyond Bühlmann–Straub) and two scalar-estimator corollaries under U1.
- **Ultimates for pricing:** CL loss ratios with volume `w·p` lose nothing against all cells,
  any level covariance, past and current year (**T8**, `Reserving/UltimatesPricing`,
  Finding 89); Gluck's Generalized Cape Cod against the BLUP is the fixed-weight price
  (**S162**); standard errors, market factor, paid/incurred in the app (`PLAN-ultimates.md`).
- **Models, estimators, price, selection:** the thesis model, unequal lengths, groups, crossed
  levels, period shock / common factor / season (`Models/`); their moments, true covariances of
  any variables (`Moments/`); unbiased quadratic estimators, damping, valid PSD estimates
  (`Fitting/`); plug-in against true moments, BLUP's first-order price (`Price/`); held-out and
  data-chosen cuts (`Selection/`); k-means bridge, Kalman form, tariff blend, claim-size layers,
  BF / chain ladder / Benktander (`Reserving/`).
- **Documents:** handbook, paper, blueprint (24 chapters), app (`/app/`), thesis proposal.
  Their queues are the "Pending" lists (`SessionStart` prints their state).
- **Releases:** v1.0.0, v2.0.0, v3.0.0 (2026-11-30); v4.0.0 drafted in
  [`release-v4.md`](release-v4.md), released only after the journal paper's external review (2f).

## 2. Open threads

### 2a. Ultimates for pricing (the active thread)
Plan with chat-sized steps: [`studies/PLAN-ultimates.md`](../studies/PLAN-ultimates.md);
background: [`ultimates-pricing.md`](ultimates-pricing.md), [`ultimate-se.md`](ultimate-se.md).
- Done (that plan's numbering): U0, U2, U4, U6, T5–T8 (Lean), S162, the estimated-ultimates and smoothed-ultimates cards.
- Open: **U5** is proved for a known pattern; what is left is first order or numerical
  (moment-layer twin, independent estimated pattern, calendar-effect counterexample: parked
  unless the owner asks). **U1b–U1d** (public data sets in the app), **U3** (no hand-set `φ`,
  only if needed), **U7** (diagnostics), **U8** (handbook and paper catch-up), **R6** (split `engine.js`).
- Parked by the owner (2026-12-06): the pooled-MINQUE / `Ẑ`-shrinkage side threads
  (Findings 78–81), under "Parked" in `studies/PLAN.md`.

### 2b. Classical extensions without correlation (Lean, not started)
Correlation is one choice of `K`; these extend the linear second-moment theory itself.
Each names its part first (B) and the Core result it instantiates.
- **Scalar inhomogeneous credibility.** Known collective mean `μ`: best `z` for
  `μ + z(μ̂ⱼ − μ)`, a short Core corollary (the vector version exists:
  `CoreVector.moments_bestZ_buhlmannGisler`).
- **General target (evolutionary credibility).** Predict a random `Y` with known
  `Cov(Y, μ̂)` (Gerber & Jones 1975; Bühlmann & Gisler ch. 9). `Core.Target`, `Blup`, and the
  Kalman forms (`Models/Kalman`, `KalmanMean`, Findings 103–104) already cover much; check what is new.
- **Balanced loss.** `ω(δ − X̄)² + (1 − ω)(δ − target)²` (Zhang & Chen 2018,
  `studies/literature.md` §3): the best `z` should be a convex shift of eq. (26).
- **Period shocks, interpreted.** One short theorem: a common period effect is an
  equal correlation `ρ`; loadings `λᵢλⱼ` give the rank-one `K` (`Shock.posSemidef_loadings`).

### 2c. The app
Plan and queue: [`studies/PLAN.md`](../studies/PLAN.md). Open: step 4 (page switches
and offline for `gainPrice`, `covTheta`, `corrTheta` on ragged data), step 5 (prove
the gaps the app shows to matter), step 6 (handbook link and screenshots). The app
illustrates the framework; it is not a tool (no upload).

### 2d. Practice
- **Reference implementation** in R (the thesis code is R): data → estimators → damped `K̂` →
  `b`, `z` → premiums, tested by the proved identities on a public dataset. Not started; the JS
  engine (`app/engine.js`) is the working implementation so far.
- **Card data and the thesis proposal.** `notes/card-data.md`, `studies/thesis-topics/`.
  Left to the student: number of factors, equal loadings, pandemic, reporting delay, grain,
  new cardholders.
- **XoL, experience against exposure rating.** Not done: the worked example and the tool's
  bias estimate ([`xol-blend.md`](xol-blend.md)).
- **Plug-in honesty.** Proved: exact MSE identity, normal and symmetric cases, damping.
  Open: efficiency of the fitted weights in general (REML), unification U4.

### 2e. Deterministic trend and further papers
Known common trend is done (`Models/Trend`), Hachemeister in `CoreVector`; open is the
*estimated* trend: [`time-trends.md`](time-trends.md). Further credibility papers to formalize
come from the weekly scan (`studies/weekly/`) and `studies/literature.md`; each is a new file in
its part's folder and a blueprint chapter.

### 2f. Publication
Plan: "Publication plan" in `paper/outline.md`. Order (owner, 2026-12-13): tie up loose ends →
plan and draft the journal paper (plan and steps: `paper/journal/PLAN.md`, awaiting the owner's approval; review triage `paper/reviews/2026-12-13-chatgpt-review.md`) → external review (ChatGPT,
Google Deep Review) → fix the feedback → release v4.0.0 (`release-v4.md`) → the journal cites that
release, as the very last step.

### 2g. General statements the Findings point to (2026-12-22)
From a pass over the `FINDINGS.md` index: older Findings now contained in a newer one are struck there
(`~~claim~~ ⊂ n`). These patterns have no general statement in Lean yet.
- **(b) One cross term** (Findings 38, 39, 94, 109, 110). Bühlmann–Straub's own `σ̂²`, `τ̂²` (untruncated) are unbiased
  invariant quadratic forms, so on paper they are Finding 110's case with `H = 1`, and 38's balanced value is 109's
  year-shock value. In Lean `Cumulants.crossTerm_bs_of_cumulants` still has its own proof. A consolidation: no new claim.
- **(c) The cost of a wrong covariance** (Findings 20, 45, 49, 50, 102). Finding 102 gives the exact excess
  `ĝᵀQĝ`, `ĝ = ΔK d̂ − Δℓ`, for any working model; the others bound it for particular `ΔK`. Open: a sharp bound for the
  *fitted* Bühlmann–Straub with three or more correlated cohorts (49: worst case found 1.635 at `r = 0.5`, above 20's 1.5625).
- **(d) Is the fitted rate worth it?** (Findings 127, 128, 129, 131, 132.) Exact for balanced data (127, 128), a limit for any
  noise covariance (129, normal data). A whole estimated table: 131 (exact moments for any
  `Σ`; the border for equal independent cohorts). A *damped* table: 132 (a condition for any table; `notes/worth-damped-table.md`). Open: 132 (a), (b) in Lean; the same for the blend; a bound for finite `J`.

### 2h. Main goal: when is a fitted rate safe? (owner, 2026-12-22)
One theorem for every model: wrong or estimated second moments against the tariff or the average. Would take in 2g (c) and (d)
in part. Factor two and the stated error are in Lean (Finding 133), and the factor fitted on the same portfolio (Finding 135). Open points and steps: [`goal-safety.md`](goal-safety.md).

### 2i. Rankings that moved with a default: settle them by general statements (owner, 2026-12-23)
Rerunning every study on today's engine (`studies/PLAN-engine.md` §5) changed these simulated conclusions, because two defaults of the fit had
changed. A ranking in simulated worlds can always do that; a statement for every world cannot. Per thread: what is proved, and the statement that would end it.
"Unverified idea" is a suggestion, not a claim.

1. **A common year effect in raw data (S144; most useful in practice).** *By hand, checked numerically on 3,000 random tables to 12 digits
   (`const_shock_identity.js`):* adding `c·11ᵀ` to the noise table changes neither `b`, `z`, the BLUP weights nor the `τ̂²` of eq. (39) or
   one-step MINQUE, and every rule whose weights sum to 1 loses exactly the same `c`. In Lean so far, with `X` the column of ones: the BLUP and GLS weights and the `+ c` (`Core.blup_add_of_mem_range`,
   `Core.predMse_blup_add_of_mem_range`; Finding 124); not yet `z` and the two `τ̂²`.
   So an effect that hits every region equally cannot cause S144's breakdown through the weights when the table is right; the fit's one-ρ table `ρσ̂σ̂ᵀ`, which
   loads the effect by `σ̂ⱼ`, is the suspect (S144's own reading). *Open:* (a) `z` and the `τ̂²` in Lean; (b) a fit whose variances and `ρ̂` are
   computed from year-centred data does not see the effect at all: true for which estimators, and at what cost without an effect (Finding 64: centring forces the mean residual correlation to `−1/(J − 1)`)?
   (c) for the one-ρ fit on raw data: does its excess grow without bound in the size of the effect? (d) an effect proportional to the level (S144 finds that this loading does not repair the fit).
2. **Shrinking the noise variances (S50, S57, S58, S72, S228, S229).** Proved: the volume-based credibility of a variance is at most `(T − 1)/(T + 1)`
   (Finding 51). *Open:* when does shrinking beat the region's own variance, as a condition on the spread of the variances and `T`? *Unverified idea:* the rule is
   best linear for squared error in `σⱼ²`, which the large variances dominate, while the weights depend on `1/σⱼ²`, where the small ones matter; shrinking on the scale the price uses
   may remove S229's loss. A price for shrunken variances (S228) is the same question at first order.
3. **BLUP or blend (S72, S50).** Proved: the extra price has no sign in general (Finding 45), so no ranking of the two holds everywhere. *Open:* a condition in terms of `K` and the fit's error that decides it.
4. **Balance: always, never or by rule (S76, S84).** Proved: the price of balance (handbook res:balanceCost). *Open:* a bound on the regret of any rule that decides
   from an estimated bias, in terms of that estimate's error.
5. **Groups or none on held-out years (S77).** Finding 125 bounds the cost of any choice on held-out data by the noise in the directions where the rules
   differ, for rules fixed before the scored years. *Open:* rules refitted for each held-out year, which is what the app does.
6. **The Fay–Herriot `τ̂²` (S100).** *Open:* the sign of its bias with estimated variances (`E Q(τ²) ≥ J − 1`, Jensen; the entry's candidate).
7. **Small companies and small classes (S86, S126).** Each is one data set, so no ranking follows. Finding 135 gives the exact condition for a fitted factor to be
   safe. *Open:* the same per size of company; nothing more is to be had from these data.

Order: 1, then 2; both are met in ordinary pricing data. 3 to 7 wait.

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

1. Loose ends (thesis proposal catch-up; U1 leftovers, U4 parked), then the journal route (2f):
   plan, draft, external review, fixes, release v4.0.0, citation last.
2. The ultimates thread (2a): U1b–U1d and U8 are Sonnet-sized; U3 only if needed.
3. **Unification U4** (Opus, Lean, parked): the cross term beyond Bühlmann–Straub; reopen if the journal paper needs it.
4. The short Core results of 2b, each with its blueprint entry.
5. The R reference implementation and the handbook link for the app (2d, 2c).
6. Research questions (3) when a study or the weekly scan gives a starting point.

Keep this file current: when a thread closes, delete it here and let `PROGRESS.md`
and `FINDINGS.md` carry the record.
