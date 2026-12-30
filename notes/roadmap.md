# Roadmap: what is open, and where it is planned

The one document for future points; the README links here. It is a map, not a
plan: each thread says in a few lines where it stands and points to the file
that holds the detail (so nothing is restated). Rewritten 2026-12-13 (§1, §2, §5; earlier
2026-12-07); §1 brought up to date 2026-12-26. Finished work lives in `PROGRESS.md` (every theorem) and `FINDINGS.md` (every result that
went beyond the thesis); the document queues are in `studies/PLAN.md`,
`handbook/outline.md`, `paper/outline.md` and `studies/thesis-topics/outline.md`.

**Aim.** Results useful to a pricing actuary with real portfolio data: correlated
cohorts, unequal volumes, short histories, skewed claims; proved for every world
where possible, illustrated in the app.

## 1. Where the project stands

Every theorem in the Lean library is proved, with no `sorry`. Current counts are in the
files themselves: theorems in `PROGRESS.md`, Findings with their status (proved, partly,
numerical, remark) in `FINDINGS.md`, studies in `studies/LOG.md`.
One spine, seven parts A–G (`unification.md` §2): predict a target from data with
`E x = Xβ`, `Cov x = K`; every rule costs its `K`-distance to the best one.
- **Folders by part** (`layout.md`, done U5/U5b, 2026-12-13): `Credibility/` has `Models/` (A),
  `Core/` (B), `Moments/` (C), `Fitting/` (D), `Price/` (E), `Selection/` (F), `HigherMoments/`
  and `Distribution/` (G, distribution-free and the optional distribution layer;
  `scripts/check_distribution_layer.py`), `Reserving/`, `ForMathlib/`. Declaration names did not change.
- **Unification U0–U6 done** (`unification.md`): parts tagged everywhere (U0), one Henderson III /
  `Core.UnbiasedMean` (U1), restricted classes priced in general (U2), one MSE primitive
  `Core.predMse` (U3), folders (U5), blueprint under `\part` A–G (U6). U4 (the cross term beyond Bühlmann–Straub) is done
  but for an explicit balanced form (`unification.md`). Open: two scalar-estimator corollaries under U1.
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
- **Safety of fitted rates** (§2h, §2k–§2p; Findings 157–190, mostly `Selection/`): which fits have a
  guarantee against own experience, what choosing `k` costs, what the data can show about a gain,
  and one rule with one bound for a realistic portfolio (Finding 184).
- **Documents:** handbook, paper, blueprint, app (`/app/`), thesis proposal, the companion
  "The 2023 thesis, formalized" (frozen), and the article series (`paper/journal/`: article 1
  posted, 2 and 3 drafts, 8 and 10 retired).
  Their queues are the "Pending" lists (`SessionStart` prints their state).
- **Releases:** v1.0.0, v2.0.0, v3.0.0 (2026-11-30), v4.0.0 (2026-12-19,
  [`release-v4.md`](release-v4.md)), v4.1.0 (2026-12-30, [`release-v4.1.md`](release-v4.1.md)).

## 2. Open threads

### 2a. Ultimates for pricing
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
- **Price of a fixed weighting of the years under drift** (owner, 2026-12-29; small, only when something needs it). Goal: the extra
  error of any fixed year weights over the best linear rule when the level drifts, any drift and volumes, with the geometric rule
  of Sundt (1988) (`studies/literature.md` §10fa) as a special case. Known mathematics, credit Sundt; no novelty claim. In Lean
  already: the best weights and their error (`Models/Kalman`: `weight_eq_blup`, `predMse_weight`) and the general excess formula
  (`Core/Blup`: `predMse_eq_blup_add`). Unverified idea, not tried in Lean: a short corollary of these. Needed by: a real-data
  study comparing year weightings, a theorem on the price of a wrong drift, or the paper's part on time trends. The worst case
  over all drifts is not part of it: only grid numbers exist (`notes/next-goal.md` §§9–10).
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
- **Reference implementation:** our own library (`app/engine.js`, `studies/runs/lib.js`, guide `studies/ENGINE.md`), developed further
  instead of a second version in R (owner, 2026-12-26). The thesis's R code stays as it is in `thesis/original/`.
- **Card data and the thesis proposal.** `notes/card-data.md`, `studies/thesis-topics/`.
  Left to the student: number of factors, equal loadings, pandemic, reporting delay, grain,
  new cardholders.
- **XoL, experience against exposure rating.** Not done: the worked example and the tool's
  bias estimate ([`xol-blend.md`](xol-blend.md)).
- **Plug-in honesty.** Proved: exact MSE identity, normal and symmetric cases, damping.
  Open: efficiency of the fitted weights in general (REML).

### 2e. Deterministic trend and further papers
Known common trend is done (`Models/Trend`), Hachemeister in `CoreVector`; open is the
*estimated* trend: [`time-trends.md`](time-trends.md). Further credibility papers to formalize
come from the weekly scan (`studies/weekly/`) and `studies/literature.md`; each is a new file in
its part's folder and a blueprint chapter.

### 2f. Publication
- **Release v4.0.0** (2026-12-19, [`release-v4.md`](release-v4.md)): done; article 1 cites it.
- **Article 1** (*factor, efficiency and balance*): posted on SSRN 2026-12-19, frozen. SSRN's review was not finished on 2026-12-23
  and no SSRN link is in `series.json`. Version 2 is drafted (2026-12-27, `paper/journal/v2/`) and
  goes up after approval (`paper/journal/article1-next-version.md`). arXiv is a later, separate option (`paper/ARXIV.md`).
- **Article 3** (*the cohort mean, immature years*): draft, next to post, around 2027-01-19 (about one a month), on alphaXiv's AI Track
  unless the owner reads it properly (`paper/journal/ALPHAXIV.md`, checklist in §3). Audited and corrected 2026-12-26
  (`notes/audit-articles-2-3.md`); the last replacement sentences have had no second read. No further study of volume `w` against `w·p` (owner, 2026-12-28).
- **Article 2** (*fitting*): draft, after article 3; same audit.
- **Articles 8 and 10:** retired; content in the paper and article 2.
- Order, scores and later candidates: `paper/journal/SERIES.md`. Publication plan of the paper itself: `paper/outline.md`.

### 2g. General statements the Findings point to (2026-12-22)
From a pass over the `FINDINGS.md` index: older Findings now contained in a newer one are struck there
(`~~claim~~ ⊂ n`). These patterns have no general statement in Lean yet.
- **(b) One cross term** (Findings 38, 39, 94, 109, 110). Bühlmann–Straub's own `σ̂²`, `τ̂²` (untruncated) are unbiased
  invariant quadratic forms, so on paper they are Finding 110's case with `H = 1`, and 38's balanced value is 109's
  year-shock value. In Lean `Cumulants.crossTerm_bs_of_cumulants` still has its own proof. A consolidation: no new claim.
- **(c) The cost of a wrong covariance** (Findings 20, 45, 49, 50, 102). Finding 102 gives the exact excess
  `ĝᵀQĝ`, `ĝ = ΔK d̂ − Δℓ`, for any working model; the others bound it for particular `ΔK`. The
  *fitted* Bühlmann–Straub with three or more correlated cohorts, `τ̂²` at its expected value: at most `A/a` (194, `c̄ ≥ 0`). Open: the
  sharp constant (about a third of `A/a` for many equally correlated cohorts, numerical). The random `τ̂²`: bounded for two cohorts and for equal volumes, no constant for
  very unequal volumes (195; the good constants need normal-like claims). Skewness is not the condition, tails are; unbiased claims with `σ²` from elsewhere: 5/2 instead of 4 (197). Open: three or more correlated cohorts of unequal volume; a kurtosis cap. **Parked** (owner, 2026-12-26).
- **(d) Is the fitted rate worth it?** (Findings 127, 128, 129, 131, 132.) Exact for balanced data (127, 128), a limit for any
  noise covariance (129, normal data). A whole estimated table: 131 (exact moments for any
  `Σ`; the border for equal independent cohorts). A *damped* table: 132 (a condition for any table; `notes/worth-damped-table.md`). 132 (a), (b) are in Lean; the blend: 196 (the condition holds for an average weighted by credibility, and for no other). Open: a bound for finite `J`.

### 2h. Main goal: when is a fitted rate safe? (owner, 2026-12-22)
One theorem for every model: wrong or estimated second moments against the tariff or the average. Would take in 2g (c) and (d)
in part. Factor two and the stated error are in Lean (Finding 133), and the factor fitted on the same portfolio (Finding 135). Open points and steps: [`goal-safety.md`](goal-safety.md).

### 2i. Rankings that moved with a default: settle them by general statements (owner, 2026-12-23)
Rerunning every study on today's engine (`studies/PLAN-engine.md` §5) changed these simulated conclusions, because two defaults of the fit had
changed. A ranking in simulated worlds can always do that; a statement for every world cannot. Per thread: what is proved, and the statement that would end it.
"Unverified idea" is a suggestion, not a claim.

1. **A common year effect in raw data (S144): done 2026-12-23, Finding 143** (`Fitting/YearShift.lean`, `Fitting/YearShiftOneRho.lean`). (a) `z` and both `τ̂²` are in Lean. (b) Immune are the fits made from
   year-centred data; Bühlmann–Straub with a year-centred `σ̂²` is one, and its `τ̂²` is eq. (39)'s; needs the same year profile of volumes for all cohorts. (c) Yes: with own variances and one `ρ̂` the weights grow without bound.
   (d) An effect loaded by the level makes the best weights ignore differences between levels. *Left:* (i) corrBS with its shrunken variances (numerically the weights level off and `τ̂²` goes to 0; no proof);
   (ii) different year profiles: the size of the damage, and whether a mean per year (Finding 124) is worth its price there; (iii) ~~Bühlmann–Straub with the year-centred `σ̂²` on S144's crop data~~ done 2026-12-26 (S245, fit `BSy/1`): no better than plain BS there (4.0 ± 2.6 points of the pool, the wrong way), so (ii) is now the question that matters for data.
2. **Shrinking the noise variances (S50, S57, S58, S72, S228, S229): half done, Finding 150** (`Price/NoiseShrink.lean`). No fixed weight below one on the own variance is safe in every portfolio; a pool that is exactly right never
   hurts. With Finding 51: the volume-based weight is such a weight. How much spread makes shrinking wrong, and what is safe: Finding 155 (2j item 1).
3. **BLUP or blend (S72, S50): a sufficient condition, Finding 152** (`Price/WorkingBound.lean`): the BLUP on a wrong table beats any rule whose error exceeds the best by `(a + A)²/(4aA)`. No sign otherwise (Finding 45). Averaging the two: Finding 147.
4. **Balance: always, never or by rule (S76, S84): done, Finding 153** (`Selection/ChooseByScore.lean`): at most half a standard deviation of the estimate when it comes from other data; on the same data only the difference of the scoring errors.
5. **Groups or none on held-out years (S77): done, Finding 153**, refitted rules included, by the difference of the scoring errors. *Open:* a bound on that difference for refitted rules in terms of the data.
6. **The Fay–Herriot `τ̂²` (S100): done, Finding 145** (`Fitting/PrecisionTau2.lean`), truncation included, for variances unbiased given the means; for skewed claims from the same cells the sign can reverse.
7. **Small companies and small classes (S86, S126).** Each is one data set, so no ranking follows. Finding 135 gives the exact condition for a fitted factor to be
   safe. *Open:* the same per size of company; nothing more is to be had from these data.

All studies are mapped in [`general-map.md`](general-map.md): what is settled, what is open and worth trying, what is only about one data set.
Next, by the map's section 4: the open half of 2; the tariff loop for crossed tariffs and its convergence.

### 2j. More general: from rankings to formulas (2026-12-24)
The hunt of 2i settled single rankings. These targets would settle whole families. Nothing here is proved unless a Finding is cited; "unverified idea" is a suggestion.

1. **When does shrinking a noise variance pay? Done, Finding 155** (`Price/SafeShrink.lean`): safe against the own estimate iff the factor of the change is bounded; a border for a given pool and weight. The default's variance step has no such bound.
   *Left:* the border with a pool and weight fitted from the same data; a rule that is safe and still protects cohorts without claims (a bounded pull gives that up); S231 (run 2026-12-24): a cap of one standard error beat the default in 37 of 56 worlds but lost up to 21 points with equal variances and short histories; the default stays.
2. **One formula that ranks any two fits: only a bound, Finding 156** (`Price/WeightError.lean`). The weight error of any fit is between `a²` and `A²` times a quadratic form in its mismatch, but that form alone ranks nothing (it depends on the table's scale) and the
   bounds seldom decide when variances differ. *Left:* the explicit price of the package's own fits. *Unverified idea:* take the scale out first, by the factor on `(K̂, ℓ̂)` that makes the form smallest.
3. **Is there a fit with a guarantee? Done, Finding 157** (`Selection/SafetyMultiplier.lean`): yes as an amount for the portfolio's total error, no as a factor of the reference. *Left:* a bound on the mean without the squared level difference (keep `max(S, N)`; the reviewer's
   numbers suggest it), the average of the same data as reference on average, an estimated total noise; whether the factor is a good fit (no study yet).
4. **Stated errors for the fits people use: half done, Finding 158** (`Price/StatedErrorCorrected.lean`): bounds for a cut `τ̂²` and, separately, a refitted average; a correction that needs moments from another portfolio. *Left:* both at once, a fitted `ρ̂`,
   shrunken variances, and a correction from the portfolio's own other years (levels shared: likely true for the portfolio's average given the levels, not proved).
5. **The tariff loop beyond one factor. Done at fixed `κ`, Finding 160** (`Core/TariffLoopConverges.lean`): at most one fixed point for any tariff, `1 ≤ p < 2`, and convergence whenever there is one. Existence iff by hand.
   *Left:* the size of the balance gap in a crossed tariff (its sign is open by Finding 151's counterexample); `κ` re-estimated in each round.
6. **Crossed totals against the tariff: done, Finding 159** (`Price/CrossedTotals.lean`): true for two factors, false for three. How much three and more can lose: Finding 166.

### 2k. More general, next round (2026-12-24)
What 2j left open, in order of use for pricing. Goals and questions only; "unverified idea" is a suggestion.

1. **A bound for the portfolio safety factor without `wδ²`: done, Finding 162** (`Selection/PortfolioRegret.lean`). A number of cohorts' noise set by the kurtosis, independent cohorts, reference and noise estimated from the same data. *Left:* the constant (16 against 1 to 2.4 found for normal data and five years); one factor per volume class instead of one for all.
2. **When does shrinking noise variances pay with pool and weight fitted from the same data? Answered in parts, Finding 163** (`Price/ShrinkBorder.lean`, `Distribution/ErrorEstimateNormal.lean`). For the variances: a border with a fitted pool, and a bound on what a fitted weight can lose to either extreme (informative above about 35 cohorts). For the rates: no border in the noise variances alone (the sign turns twice with `τ²`); under normal noise an unbiased estimate of the difference for the whole fit, too noisy for one small portfolio.
   *Left:* the rates under skewed claims; how many cohorts the estimate needs (its variance); (S232, run 2026-12-24: one fitted weight gains little over the default; real portfolios not tried).
3. **A stated error that is not too small, from the portfolio itself** (158 left). Other years of the same cohorts fail for the total error, because levels are shared. Does it hold for the portfolio's average error given the levels? Then: cut `τ̂²` and refitted average at once.
4. **Crossed factors: which range is safe for `m` of them?** (159 left.) Within a factor two is enough for two factors and not for three. Is there a range `r(m) > 1` that is, and how large can the loss be at a factor two?
5. **Several level variances against an average fitted on the same data: done, Finding 161** (`Price/PortfolioSafe.lean`). For the total in volume weights: safe if no level is overstated by more than twice as much as the noise is (left out: harmless; invented: not). For a single cohort no margin holds for all portfolios; its own can be computed.
   *Left:* working variances fitted on the same data; the sharp loss of one cohort against an average (at most 1/8 at a factor two, 11 % found).
6. **The loop with `κ` re-estimated each round** (160 left; what is published). Start with a counterexample: one dominant entity (S214).

### 2l. More general, round four (2026-12-24): items 1 to 3 done
What 2k left open, in order of use for pricing. The questions as asked, then the answer.

1. **Does the credibility formula in daily use have a guarantee with its own fitted `k̂`?** Rates `wⱼ/(wⱼ + k̂)`, unequal volumes, `k̂` and the average from the same data. Finding 162 covers one common factor only; 157 (d) covers a `k` chosen by a score, with an amount that grows like `√J`; 161 needs given variances.
   Seen against it (157, simulated by a reviewer): with one small cohort far out, Bühlmann–Straub's own `k̂` exceeded own experience by 8 to 56 cohorts' noise. So: is there a portfolio that makes its price unbounded, which property of an estimator of `k` prevents that, and is there an estimator with a bounded price for all volumes? Findings 157, 161, 162.
   *Answer (Finding 164):* yes for Fay–Herriot's `k̂`, no for Bühlmann–Straub's and one-step MINQUE's. A bound on the weighted spread is enough. For any `k̂` the damage is at most the levels' own weighted square. *Left:* `J + ν + 2` for any noise law and unequal volumes (by hand for equal volumes and uncorrelated cohorts, false for dependent ones; 164 has `(√J + √ν)²`); the price against the *best* `k` for any `k̂` (guess: order `√J`); REML and maximum likelihood (computed: grow like `log M`); a trial, protocol S233 (`studies/runs/spread-guard.js`, not run).
2. **A stated error that is not too small, from the portfolio itself** (2k item 3; Findings 144, 158). Does it hold for the portfolio's average error given the levels? With `τ̂²` cut at zero and the average refitted?
   *Answer (Finding 165):* yes for the portfolio's average error given the levels, normal noise, known `σ²`, Fay–Herriot's `τ̂²`; on average at most four cohorts' noise too large; noisy for one portfolio. *Left:* an estimated `σ²` (a covariance is ignored, small only with many degrees of freedom); skewed noise, where it fails with `σ²` known; correlations fitted on the same data.
3. **Crossed factors: which range is safe for `m` of them?** (2k item 4; Finding 159.) Within a factor two is enough for two factors and not for three. Is there a range `r(m) > 1` that is, and how large can the loss be at a factor two?
   *Answer (Finding 166):* no range from three factors on. With the noise right and each variance understated by at most a factor two the loss is at most 1/8, approached with many factors. *Left:* the largest loss for exactly three factors (1.1 % in the best design found, not proved largest); variances wrong in both directions (cap 25/16, 6 % found with three factors).

Not now: 2k item 6 (the loop with `κ` re-estimated); the sharp constants of 161 to 163.

### 2m. More general, round five (2026-12-24): what does it cost not to know `k`? items 1 to 4 answered, with gaps named
What 2l left open, in order of use for pricing. Goals and questions only. Setting throughout: unequal volumes, short histories,
skewed claims, `k` and the average fitted on the same data.

1. **The price of not knowing `k`** (main target). A fitted `k̂` against the best `k` for the same portfolio, not against own experience
   (Findings 153, 157 (d), 162, 164, 165).
   (a) *A floor:* how much must every estimator of `k` lose in some portfolio, as a function of the number of cohorts and the volumes?
   (b) *A ceiling:* is there an estimator that stays within a constant of that floor for all volumes and levels, for which claims laws, and
   is it one we already have? (c) If the two do not meet: exactly what is open? Known so far: a guess by hand of order `√J`, not proved.
   *Answer (Findings 167, 168, 169):* order `√J` cohorts' noise. (a) Normal noise: every rule that chooses one `k` loses `√n/60 − 1` in some portfolio. (b) The unbiased score stays within a constant times `√J`, any claims law with a bounded kurtosis; no named fit uses it.
   (c) *Left:* the constant (computed 0.35 to 0.56 below, 0.9 to 1.4 above); the floor as a function of the volumes: guess, bounded in `J` when they lie within a factor four, where the mean error has one valley (169; needs a bound on the kurtosis); the ceiling for the average in the
   rates' own weights (sketch: an extra `(log J)^¼`) and for unequal noise variances with each cohort's own `sⱼ` in the score (with a pooled one it is false, `J/4`); a rule on the separate years that guards better than own experience for all claims laws (computed for one cohort, 0.80 against 1).
   Mixing several `k` avoids the `√J` under normal noise with known variance (Bellec & Yang 2019): not tried here for claims.
2. **The fit we use.** Finding 164's guarantee has one common noise variance and no correlations. What survives when each cohort's noise
   variance and a common correlation are fitted on the same data, as in `corrBS/3` with either `τ̂²`? What breaks it, and what is the least change that
   restores a guarantee?
   *Answer (Finding 170):* per cohort, in the fit's own noise units, everything survives; for the total in volumes the factor 4 breaks with own noise variances (6.8 at 10 cohorts), and with a correlation for rare large claims. One factor on all adjustments restores it for any fit.
   *Left:* the blend with correlations in Lean (by hand); (What the factor costs: S234, at most 1.3 points in ordinary worlds.)
3. **One cohort instead of the total.** Findings 164 and 165 say nothing about a single cohort. How badly can one cohort be treated,
   against its own experience and against the average? Is there a limit an actuary can set or read off the data that protects each cohort, and what
   does it cost the total?
   *Answer (Finding 171):* up to `√(J − 1) − 1` of its standard errors. A limit of `c` standard errors caps its error at `(1 + c)²` times own experience's, any fit and claims law. The standard error is read off the data, `c` is chosen. *Left:* the cost with an estimated standard error for a class of claims laws (computed only).
4. **Stretch.** Finding 165's `2J + 1` for skewed claims with unequal volumes and independent cohorts; and a stated portfolio error that
   stays safe when `σ²` is estimated.
   *Answer (Finding 172):* the bound is false for some skewed laws and very unequal volumes, from 56 cohorts, by very little; a modified stated error is safe on average under normal noise. *Left:* the order of the excess for any law (guess `log J`; proved only `(√J + √(J − 1))²`); the last step of the stated error in Lean
   (a joint measurability of the pull in `s` and the data); correlated years; skewed claims.
   *Tried and stopped:* the best constant of the floor (five kinds of portfolio pairs), a bound on the price below ratio four (heuristic only), the fitted average in the rates' own weights.

### 2n. More general, round six (2026-12-24): when can the data show that credibility gains?
What 2m left open, in order of use for pricing. Goals and questions only. Setting throughout: unequal volumes, short histories,
skewed claims, `k` and the average fitted on the same data.

1. **A gain the data can show** (main target). Findings 164, 167, 170 and 171 only cap losses; 165 (c) has a border for a gain, under normal noise only.
   (a) Is there a number computed from the portfolio that tells an actuary credibility beats own experience, or the average, *there*? On average, or with a stated
   error probability? (b) For which claims laws, and from how many cohorts and years, does it say yes in a portfolio with real differences? (c) If no such number can
   exist for skewed claims: a proof, and the least extra assumption that saves it. (d) How large a gain can it show, compared with the true gain?
   *Answer (Findings 173, 174):* (a) Yes for the mean gain over own experience, with a stated error for any claims law, if the noise variance per unit of volume is common and `k` is fixed beforehand. (b) About 100 cohorts for a cautious `k`, 300 to 1000 or more for the right one (computed). (c) None for the gain in this one portfolio, nor against the average; a kurtosis bound is enough. (d) At most the gain if all seen differences were real: half to all of the true one for equal volumes.
   *Left:* a sharper inequality than Cantelli's; own variances that differ (by hand: no such number); one common law for all cohort-years; a `k` chosen on the same data (→ 2o, 1); that the extra assumptions are the least.
2. **The score with each cohort's own noise variance.** Finding 167 needs one noise variance per unit of volume; with unequal ones and a pooled estimate the price can be
   `J/4`. Does a repair exist that keeps a bound of order `√J`, with variances estimated from a few years, and at what price in the constant?
   *Answer (Finding 175):* yes, the score with own estimates: order `√(V·v_max)`; with independent years of equal volume the leading constant (20.4 at two years, 19.2 at five) needs no kurtosis. *Left:* unequal year volumes; estimates shrunk towards each other; correlated years. In 48 worlds (S235): 0.7 points better than the pooled one, almost only with very skewed claims, and behind the default.
3. **The years, not only the mean.** Finding 168: over all claims laws no rule on the cohorts' own means has a smaller guaranteed price than own experience. A rule using
   two separate years did better for one cohort (0.80 against 1; 22 laws; computed). Is that true for every law? How much can be gained as a function of the number of
   years, and does it add up over cohorts?
   *Answer (Finding 176):* yes, for every law with a variance: price at most 0.93 of own experience's, from two years on, given tariff, known variance of the mean; it adds up. *Left:* the best constant (9/16 computed at two years, a floor there); more years than two; the variance not known (→ 2o, 4); the fitted average in Lean.
4. **Stretch: years that share a common shock.** Which of Findings 167, 170 and 171 survive when all cohorts have correlated noise and the correlation is fitted on the
   same data?
   *Answer (Finding 177):* an added common shock: all three survive with the average fitted, if the noise estimates are free of the shock (167, 175; with a shock each year a pooled two-way estimate is, the usual own ones are not) or right on average (170, 171); with a given tariff 167 fails. *Left:* own estimates under a year shock (→ 2o, 3); shocks that multiply the levels (→ 2o, 2), year volumes that are not proportional, equal correlation with unequal volumes: order `J` returns; a score that knows the correlation is not studied.

### 2o. More general, round seven (2026-12-24): does the gain survive real data?
What 2n left open, in order of use for pricing. Goals and questions only. Setting throughout: unequal volumes, 2 to 10 years,
skewed claims, the average fitted on the same data.

1. **A gain shown for the `k` actually used** (main target). Finding 173 gives a lower limit for credibility's mean gain over own experience for any claims law,
   but only for a `k` fixed before looking at the data.
   (a) Is there such a limit when `k` is chosen on the same data, by the score or by a fitted variance ratio? (b) What does the choice cost, in cohorts needed and in gain
   shown? (c) If none exists for every claims law: a proof, and an extra assumption that is enough. (d) 173 rarely says yes for the right `k` below 300 cohorts: how much of
   that is the method, and how much is unavoidable?
   *Answer (Findings 178, 179, 180):* (a) Yes, from separate years, for any claims law. For the gain a fixed `k` equal to the chosen one would have: go up from a small `k` and stop at the first no, at no cost, or all `k` at once. For the mean gain of the whole procedure: the same less the price of choosing. (b) At equal volumes about 1000 cohorts, at volumes 1 to 5 about 10,000 (computed), and the gain shown is a small part of the true one. (c) From the own means alone none exists for a fitted `k` (proved); separate years, or a `k` fixed or bounded away from zero, are enough. (d) With `σ²` known 173 needs 186 to 277 cohorts, no test can do with fewer than about 50; for a fixed common `k` its bound is the best possible unless independence is used. On the way: the price of choosing `k` needs no fourth moment (178).
   *Left:* whether independence closes the gap between 50 and 190; a limit for unequal volumes that speaks below 10,000 cohorts; the best constant and the true growth with the volumes' spread in 178; a common claims law for all cohort-years.
   *Tried and stopped:* no constant times `√J` for all volumes and all laws (counterexample); an all-`k` bound at 173's own `t` with unequal volumes (`D` = 5/2 is the best found by this route).
2. **Year effects that multiply.** Finding 177 covers a shock added to every cohort's mean. Inflation or weather probably multiplies claims instead, and there a computed
   example loses the `√J` order. For which volumes, levels and shock sizes does choosing `k` stay safe? Is there a check on the data, or a change of the rule, that restores
   a bound? What happens to 173 under such a shock?
   *Answer (Finding 181):* add one constant to all rates so that the total stays own experience's. Then choosing `k` costs at most `2√2·φ·√(AV)` more than without a shock against own experience, given any shock: safe where `φ√(A/V)` is well below 0.35, for all volumes and levels. Order `√J` does not come back (counterexample). 173's test is wrong under such a shock (up to 50 % computed) and right again with its middle term over `(1 − g)²` for a drop of at most `g`; it then says yes later or never (`g` above 18 % at credibility one half).
   *Left:* a new multiplying shock every year with estimates from the same years (computed only: residuals or a year index are nearly harmless, the plain spread between years is not); the constant `2√2`; shocks of different size for different cohorts.
   *Tried and stopped:* `φ²A` against `v√J` as the border (false).
3. **Own noise estimates under a year effect.** By 177 neither usual own estimate meets the conditions of 175 when each year has its own shock. Is there an estimate that
   does, or a version of 175 that allows the dependence between cohorts? At what price in the constant, and what do unequal year volumes do?
   *Answer (Finding 182):* no estimate meets 175's condition (proved), but the bound holds without it: residuals after each year's volume-weighted average raise the cap by 18 times the noisiest cohort's noise, not by anything that grows with `J`, for any claims law with a variance and any common added shocks. Unequal years without a shock: a kurtosis-free estimate exists if and only if no year has more than half of the cohort's volume (by hand). In 40 worlds (S236): better where cohorts differ, a little worse where all are equal.
   *Left:* unequal year volumes *with* a shock (weighted least squares did well in computations, no proof); the unequal-years estimate in Lean; the constant 18 (largest seen 1.6).
   *Tried and stopped:* the plain instead of the volume-weighted year average (counterexample).
4. **Stretch, only if 1 to 3 are done or stopped.** Finding 176 with the variance of the cohort's mean unknown. By hand no rule beats own experience at two years, and from
   three years on a rule did better in computations. Is that true for every claims law, and with what constant?
   *Answer (Finding 183):* yes, from three years on, for every law with a variance: price at most `0.982v` for every number of years; with two years no rule can (both in Lean).
   *Left:* the constant (computed about 0.76 to 0.82 for a stronger step, floors by hand 0.75 at three years falling to `1/e`); unequal volumes; a fitted average.
### 2p. More general, round eight (2026-12-24): one guarantee for a real portfolio?
What 2o left open, in order of use for pricing. Goals and questions only. Setting throughout: 20 to 2000 cohorts, unequal volumes that change
from year to year, 2 to 10 years, skewed claims, own noise variances, a year effect that multiplies, the average fitted on the same data.

1. **One theorem for the realistic portfolio** (main target). Findings 178, 181 and 182 each remove one idealization and keep others (equal year volumes, an added
   shock, one shock for the whole history). (a) Is there one rule and one bound on the price of choosing `k` that holds with all of these at once: volumes that change
   differently between cohorts, a new multiplying shock every year, own variances, any claims law with a variance? (b) If not: which combination breaks it, by how much, and
   what is the largest family where it holds? (c) Can the data show on which side of the border a portfolio is?
   **Answer** (Finding 184, 2026-12-25). (a) Yes: index with a fixed basket, noise numbers from separate years, `k` by the score, total kept; one bound of order `√J` for all of them at once, given the year factors.
   It caps a loss and speaks only from about 7000 to 10,000 cohorts; the rule itself was better than raw own means at every size computed. (b) What breaks it: no index (order `J`), a shock that hits cohorts
   differently, a year with no cohorts in common, a cohort or a claim as large as the basket. (c) The data show the volumes, the shares of the basket and the common cohorts; not whether the factor is the same for all.
   *Left.* A sharper constant (what is seen is far below the bound in all 117 extreme cases tried). The factor `T` in `E` (by hand it should not be there: independent years, bias of one over the index is second
   order). Against the best fixed `k` with the index together written out. Factors that differ between groups of cohorts. Choosing `Γ` from the data. An index from marginal totals (cohort
   and year effects fitted together) was the safest of all in a hunter's runs, also with a small basket: no proof.
   *Tried and stopped.* The average level of 178's proof for tables with uncentred errors: false, `−2d̄·Σwĉa` is of order `J` at unequal volumes (hunter); the constant that keeps the total removes it. The index
   without the cohort itself as the only rule: right for every law with a variance, but worse than no index at 20 to 50 cohorts.
2. **A gain shown in ordinary portfolios.** Finding 179 says yes from about 1000 cohorts at equal volumes and 10,000 at volumes 1 to 5; by 180 it is open for known noise
   variance between about 50 and 190. Can independence between cohorts and years, separate years, unequal volumes used better, or a mild and checkable assumption on the
   claims (large claims capped, say) bring a valid test down to a few hundred cohorts? The test, or the floor. Does it survive the year effect of 1?
   **Answer** (Finding 185, 2026-12-25). Yes, with a changed question: the year that follows can show that the table made before it beat own experience, from about 500 cohorts for counts and 1000 for amounts capped at 50
   times the mean, or 100 to 200 with three years in a row, whatever the year shock. The assumption is a known largest amount in cohorts whose rate was lowered; without it no honest test exists (proved).
   *Left.* For the table made from all years (179's question) between about 190 and 1000 cohorts it is still open. A sharper choice of `η`; units that depend on each other; the floor for how many cohorts a test with a cap needs.
   *Tried and stopped.* Single claims as units without the Poisson assumption: the number of claims carries information and the proof fails. Keeping the total, to help the test in shock years: no effect.
3. **What does today's default guarantee?** `corrBS/3` is what the package recommends, but the bounds are for other rules. Is its loss against own experience, or against the
   best `k`, bounded for any claims law? Finding 164: some fitted variance ratios have no guarantee; does that reach the default? If so: the smallest change with a guarantee,
   and its cost in ordinary portfolios.
   **Answer** (Finding 186, 2026-12-25). Nothing: its loss against own experience, and against the best `k`, is unbounded for any claims law, with correlations and own variances (proved for the fit as coded; the formulas agree with the engine to rounding). The case: one small cohort that differs from many large ones that agree. In ordinary portfolios it was not seen.
   A small change with a guarantee is the budget of 170: at most four times own experience's error, at most 1.3 points in ordinary worlds (S234). The case for and against is in `studies/PLAN.md`; nothing changed.
   *Left.* A budget per cohort size, so that the small cohort itself is protected; the budget with noise estimates that are too low; how common one cohort apart is in real portfolios.
   *Tried and stopped.* An event on which `ρ̂` and the spread of the variances are both estimated as zero: works, but has almost no probability for rare claims; the general table made it unnecessary.
4. **Next year, not the average level.** The bounds measure the error against a level that is the same in all years; a tariff is for next year. If levels drift, which of
   173, 178, 179, 181 and 182 survive for next year's level, with what extra term, and can the data show a gain for next year?
   **Answer** (Finding 187, 2026-12-25). A drift with mean zero that does not depend on the data changes no comparison: 164, 167, 173, 178, 179, 181, 182, 184, 186 all hold for next year. A drift away from (or towards) the average by a share `λ` adds at most `λ(4R + 2√(2R))` times own experience's error to the price of choosing `k` (total kept), however far apart the cohorts are; any other drift adds the term `G` of `robust_balanced_le`. A gain shown for the average level (179) does not reach next year if levels move apart; the test of 185 judges the year that followed under any drift. No data show which drift comes next.
   S238 (real data): no table shows a general movement away from the average; seven of ten cannot tell.
   *Left.* Levels that move within the fitted years as part of 184's index bound; the extra term with corrections for a chosen `k` in 179.
   A rule that weighs recent years needs no new theorem: any list of rules, weights on recent years included, chosen by the last years' claims, has 125's bound for the level of those years; what is not covered is refitting with the last year included.
   *Tried and stopped.* Nothing failed; a sharper average version of (c) (computed 0.31 of the bound) was not tried.
5. **The evidence.** (a) S234, S235 and S236 exactly as committed. (b) A new protocol, then a run, on real data: how far do real portfolios meet the assumptions (volume
   changes, year effects that add or multiply, own variances, drift, skewness)? What does the gain test say on early years, and does credibility then beat own experience on the
   held-out later years? (c) The gain report line as an opt-in in the package; the switch that keeps the total, only if S236 does not count against it.
   **Answer to (a)** (2026-12-24). S234: the budget of 170 costs at most 1.3 points in ordinary worlds. S235: own noise estimates in the score pass, but the default stays ahead in most worlds. S236: residual noise estimates pass by a hair; the constant that keeps the total is not counted against.
   **Answer to (b)** (S237, 2026-12-25; exploration, the results were seen before the protocol was committed). On ten tables from five sources credibility's held-out error is 73 to 106 % of own experience's, half of the intervals reach 100. Volumes are 686 to 77,000 to one, year effects 3 to 17 % (flood far more), two CAS lines drift. The gain test of 179 cannot say yes on any of them.
   *Left.* A gain test for volumes spread over a factor of hundreds and under 300 cohorts; units that share a catastrophe. The motor data with claims' squares not divided by exposure, so that 185's test can be read.
   *Answer to (c)* (2026-12-25): built as opt-ins, no default changed. `E.gainShown` reports 173's and 179's limits and says when it is silent and why; the line for a fixed `k` works at any volumes, the one for the whole method only at equal years and volumes within 5 to 1. The switch that keeps the total existed as the exposure balance; it is now `E.keepTotal`. S236 does not count against it, nor much for it.
6. **Stretch.** Finding 183 with a constant worth having (proved 0.982; computed about 0.76 to 0.82; floor by hand 0.75 at three years), for the volume-weighted mean, and for
   a whole portfolio with a fitted average.
   **Answer** (Finding 188, 2026-12-25). Constant: yes, `15/16` for any number of years from three on and `43/48` when it is divisible by three, against 0.982; the largest found for this rule is 0.855, so little is left without another rule. The price: up to 56–60 % more error than own experience for a cohort far below its tariff. Fitted average: yes, if it is the average of the *other* cohorts.
   Volume-weighted mean: yes, if the years split into three blocks of nearly equal volume (Finding 189): 10 % at equal blocks, 7 / 4 / 1 % when a share is 5 / 10 / 20 % from a third; six or nine years usually do, four and five seldom.
   **One theorem for all of it** (Finding 190): any volumes, any list of cuts, three years or more; the guarantee is a number computed from the volumes before any claim is seen: with real cohorts' volumes about 3 % at three to five years, 8 % at seven (medians; it can be nil when the volumes split badly). 188 and 189 are special cases.
   *Left.* A better constant for this rule (certificates that also use the squared step). An average that contains the cohort itself.
   *Tried and stopped.* The volume-weighted mean by a bound on the slope of `y³/(S + y²)` in one year: the slope is above one for every weight, so noise terms do not cancel. Shares above 1/2: the middle range needs several certificates at once. Computed for the weighted rule at half the step, three years: largest price 0.79 to 0.90 at volumes 1:1:2 to 1:5:5 if a year's variance is one over its volume, up to 0.95 for free variances (search, no proof).


**2m to 2p parked** (owner, 2026-12-25; `notes/decisions.md`). What each "Left" names stays as a list; reopen only for a question from practice.

### 2q. When does shrinking a cohort's noise variance pay? (2026-12-25, owner's choice)
Goals and questions only. The package's default (`corrBS/3`) pulls each cohort's noise variance towards the pooled one, on simulation alone. It is question 1 in
`notes/simulation-claims.md`, "Hypotheses, ranked". Setting: unequal volumes, 2 to 10 years, skewed claims, `τ²`, the average and the variances fitted on the same data.

*Known.* Never hurts if the pool is exactly right, but no fixed weight is safe (150). Bounded regret iff the pull is bounded (155). No border in the noise variances alone,
the sign turns twice with `τ²`; under normal noise an unbiased error estimate, too noisy for one small portfolio (163). Simulated: the default loses where variances
are up to 256 apart (S229); a capped pull and one fitted weight did not replace it (S231, S232; history in `studies/PLAN.md`, item "Finding 150").

1. For the error of the *rates*, not of the variances: is there a condition in `τ²`, volumes, number of years and spread of the noise variances under which pulling helps,
   or is guaranteed not to cost more than a stated amount, for any claims law with the moments needed?
2. Can a portfolio's own data tell which side it is on, and from how many cohorts and years? If not, prove that.
3. What does the answer say about the default: keep it, bound it or switch it off, and for which portfolios? No default is changed here; a change needs a protocol and held-out real data.

   **Answer** (Finding 191, 2026-12-25; one cohort, known mean and `τ²`). *1.* Not in those quantities: with heavy tails an exactly right pool can cost any multiple. If the own variance is independent of the own mean, any pull is safe when the pool is within a factor of about 1.5 (three years) to 1.3 (ten).
   For every claims law, *full* pooling within a factor `H` costs at most `(H − 1)²/(4H)` of the best error (12.5 % at 2). *2.* Not always: an example with two yes/no years where any number of cohorts leaves it open; that is a corner (bounded data, extreme cohorts), and for claim counts it is not shown. *3.* Keep the default for cohorts of one kind with many or limited claims; limit or split off rare large claims first; separate pools for kinds of business whose noise per unit of volume differs by a known factor of about 2 or more; do not switch it off for all.
   **Levels that multiply claim counts** (Finding 192, 2026-12-25): near full pooling the sign is a closed form in the skewness of the level and of the claims. The claims' side wins, so a little trust in the own variance helps, for every level no more skewed than a gamma law; a more skewed level can reverse it.
   It is local: explored, the gain is at most 3 % without rare large claims and up to 33 % with them, and a positive sign does not mean that `W` = 0.5 or 1 beats full pooling.
   **A larger pull** (Finding 193, 2026-12-25): for any fixed `W`, half or the own variance alone, there is a condition in the same moments under which it beats an exactly right pool (nearly all the noise from rare claims of about one very large size), but it is a limit without a usable threshold;
   and no condition in those moments decides every case for `W` = 1/2 or 1 (an example with equal moments and opposite answers, not of Poisson claims; for those only computed).
   **The whole fit** (Finding 202, 2026-12-27; `τ̂²`, average and pool from the same claims, many cohorts): full pooling reaches the best linear rule for any claims law when noise per unit of volume is the same on average at every volume, and keeps the ceiling (12.5 % at a factor 2) otherwise.
   For a pull no condition found with known `τ²` carries over by itself: with rare large years it can win there and lose in the whole fit, by the default's MINQUE step for `τ̂²`; with eq. (39) it does not turn. Explored (S253): with about 2 claims a year, a few of them very large, and 100 cohorts or more the default had 41 to 56 % more error than plain Bühlmann–Straub.
   *Proposed: park the theory here* (the owner decides). *Left.* A study with a protocol, fresh worlds and held-out real data: the default's `τ̂²` step against eq. (39) and against MINQUE with weights from the pooled variance (`studies/PLAN.md`, Pending). Low value: opposite answers for Poisson claims as a proof; a threshold that ordinary portfolios can meet; a rate in the number of cohorts.

### 2r. When is volume `w` better than `w·p` for young years? (2026-12-26, owner's question; answered in Lean the same day, Finding 201)
**Setting.** One company, chain-ladder ultimates of years `t` with developed shares `p_t`; noise variance of a year about the company's level `A + φ/(w_t p_t)`, uncorrelated between years.

**Answers** (Finding 201 has the statements, limits and Lean names).
1. *The hand result* for equal premiums is right. Any premiums: `w` is better for the company's mean iff `φ(J(w) − J(wp)) < A(H(wp) − H(w))`, `H(v) = Σv²/(Σv)²`, `J(v) = Σv²/(wp)/(Σv)²`. There may be no border: with the CAS workers' compensation pattern over ten years it goes from 2.93 (level premiums) to 9.4 (5 % yearly growth), and from 7.6 % growth `w·p` is never worse. **2.93 is not a general threshold.**
2. *The whole rate:* no border in `A·w/φ` and the pattern alone (two counterexamples). With equal premiums over the years and the same years for all, `w·p` gives every company more credibility than `w`, and `w` is at least as good for companies of at least average size above their border.
3. *Safer?* Not in every sense. `w·p` has the smaller worst case of the mean when most years are developed; `w` always gives less credibility, which helps large companies and hurts small ones. Safe against `w·p`, for the mean: weights `1/(q + 1/(wp))` with a guess `q` of `A/φ` that is not too high.

**What article 3 should say** (not edited; for a Default chat with the owner's yes). It has not been checked whether the article is posted; if it is, it is frozen and this goes to the next version.
- *Section 5, after "Volume $w$ with one noise level is better than $w\,p$ with one noise level in four of the five models."* add: "Neither rule is better in general. Let the noise of a year be $A+\varphi/(w_tp_t)$, uncorrelated between years. With $H(v)=\sum v_t^2/(\sum v_t)^2$ and $J(v)=\sum v_t^2(w_tp_t)^{-1}/(\sum v_t)^2$, weights $w$ give the company's mean the smaller error variance exactly when $\varphi\,(J(w)-J(wp))<A\,(H(wp)-H(w))$. If the volumes $wp$ are spread over the years at least as evenly as the premiums, $H(wp)\le H(w)$, then $wp$ is never worse, however large the year part; with this triangle's development pattern over ten years that happens from about $8\%$ yearly premium growth. For the whole credibility rate, with one noise level for all companies, the answer depends also on $\tau^2$ and on the mix of company sizes."
- *Same place, next sentence:* "If a year part common in size to all years is suspected, the weights $1/(q+1/(w_tp_t))$ with a cautious guess $q\le A/\varphi$ are never worse for the company's mean than $wp$ (proved in Lean, for known $p$)."
- *Conclusion 1, replace* "that $w\,p$ is the best weight does not." *by* "that $w\,p$ is the best weight does not: whether $w$ or $w\,p$ is better depends on the size of the year part, the premium growth, the pattern and the company's size."
- *Credit, where the rule with one noise level is first named:* "In meta-analysis this rule is known as unrestricted weighted least squares (Stanley and Doucouliagos 2015)." Read the paper first (only its abstract and a 2026 follow-up have been read). *Concordance:* `VolumeRule.meanVar_volume_lt_iff`, `VolumeRule.meanVar_volume_mul_le_of_le`, `VolumeRule.meanVar_lowGuess_le`.

**Left.**
- *Literature (Default):* read Cochran (1954), Biometrics 10, 101–129, for the border of the mean, and Stanley and Doucouliagos (2015); then update N74.
- *Lean:* a worst case for the whole rate; companies with different years, where the order of the credibility factors can turn; unequal premiums in (c); the noise level as a random estimate; year effects shared by companies or correlated over time; next year's loss ratio as target.
- *When are there enough data to estimate `A/φ`?* Not touched. By (f) an estimate that is too low does no harm against `w·p`, so a lower confidence limit is a candidate rule (an idea, not studied).
- *Real data* (Default, protocol first): predict from early years which companies are above **their own** border (premiums included), score on later years; companies above it that do no better with `w` count against it. Workers' compensation has been used to find the pattern and cannot confirm it.
  `studies/data/cas-comauto.csv` and `cas-othliab.csv` hold lag 10 only, and S126 and S127 used them; the earlier lags are not in the repo and would have to be built from the CAS files. The lines share calendar years, so they are not independent tests.

### 2s. Main goal: when is an estimated correlation worth modelling? (owner, 2026-12-27)
For the rates, a border against Bühlmann–Straub; for the total, an honest stated error; and what no method can know from `T` years. Plan, bars and what would count against it:
[`estimated-correlation.md`](estimated-correlation.md). Stages 0 to 3 done 2026-12-28 (Findings 203 to 205, by hand). 203 (a) and 204 (a) in Lean since 2026-12-28. Real data for the total: S257, a weak test, no confirmation. **Parked by the owner 2026-12-28**; what came out and when to return: "Parked" in that note.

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

Agreed with the owner 2026-12-26.

1. **Article 3 ready to post** (around 2027-01-19): a second read of the
   sentences changed on 2026-12-26, the checklist in `paper/journal/ALPHAXIV.md` §3, the owner's own read.
2. **Article 1, version 2:** drafted 2026-12-27 (`paper/journal/v2/`). Left: the owner's read, then upload when SSRN has approved version 1 (`paper/journal/article1-next-version.md`, "How").
3. **Our own code library** (before the app page, and in place of an R version, 2d): the open package items in `studies/PLAN.md`. First the stated errors that leave
   out the price of fitting (Finding 165; the jackknife extension of Finding 144 was tried 2026-12-26 and not adopted, S248), then a range beside the fitted `k` and what its ends would cost (Finding 141).
4. **Article 2:** post about a month after article 3.
5. **Document catch-ups** when the SessionStart hook says one is due.
6. **Later:** public data sets in the app (U1b–U1d, 2a) and its handbook link (2c), the short Core results (2b), the research questions (3) when a study or
   the weekly scan gives a starting point.

Keep this file current: when a thread closes, delete it here and let `PROGRESS.md`
and `FINDINGS.md` carry the record.
