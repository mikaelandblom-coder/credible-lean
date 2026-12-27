# Article 3: statement concordance

Companion to `paper/journal/a3/article.tex` (*Bühlmann–Straub credibility with correlated cohorts: what
the cohort mean costs, and immature years as pricing data*), draft of 2026-12-27. For each numbered result of the
article, the Lean declarations that prove it. The numbers are the article's own (Section.item, checked against the
build of the draft). Create-before-posting rule: the posted PDF links to this file on `main`, so it must never move.

- All names lie in the namespace `Credibility` (omitted), in <https://github.com/mikaelandblom-coder/credible-lean>.
- The CI build checks that every theorem listed is free of unfinished proofs and of axioms beyond `propext`,
  `Classical.choice`, `Quot.sound`.
- Names checked to exist as declarations on 2026-12-20, and **compared with the article's wording** by an AI pass
  (Claude Opus, 2026-12-20; the owner skips the hand check, as for article 1): every Lean statement below is the
  article's claim or a more general form of it (a general design matrix `X` in place of the common mean `1`; no
  full-rank or sum-to-one hypothesis on `A` in Theorem 3.1(i)–(ii); claims instead of loss ratios in Section 5).
  Differences: Corollary 3.2 is an "if and only if" for every target, in Lean for the cohort means
  (`Core.blup_cells_eq_cohortAgg_mulVec_forall_iff`) and for both models; the remark's one-target counterexample (Finding 120)
  is a numerical check, not in Lean. Remark 5.4 (pooled pattern): Lean has the covariance identity and the sign under the
  independence the article assumes.
- Theorem 3.1(iv), added 2026-12-21, is not covered by these two dated passes; its row records how the Lean statement differs.
- **Second statement pass** (Claude Opus, 2026-12-20, after the owner asked whether every proof has a Lean proof that says the same):
  every declaration in the tables was read in the source (`Credibility/`) and set against the article's wording. Three
  differences, all resolved: Proposition 5.5 assumed unconditional moments, Lean assumes conditional ones (the article now uses
  Lean's, which also allow level-dependent noise); Proposition 5.2(iii) is an affine recode, now in Lean (`Benktander.errVar_bfLevelPrior`; `Core.blup_congr` is its linear part); Proposition 5.1 now lists the model-specific identities, not only the generic lemmas. Hand
  steps that remain: "zero iff `Ac = d*`" in Theorem 3.1(ii) (from `K̄ ≻ 0`), the "in particular" cases
  of Corollary 3.2, and the sum of two prices in Section 4 (composed from three declarations). No `lake build` in this pass (docs
  environment); CI builds every listed declaration and checks it for `sorry` and axioms.
- **Split, 2026-12-20:** Proposition 5.5 (size belongs in the factor), its CAS evidence and the drift sentence moved to article 8
  (`paper/journal/a8/concordance.md`); this file keeps the numbering of the article after the split (Section 5 now ends with Remark 5.4).
- **2026-12-21:** Theorem 3.1(iv) added (when a compression is free for a whole family of targets); Corollary 3.2's "only if" and
  Proposition 5.1(ii) are now proved from it in the article, and in Lean the cohort converse goes through it. No other number moved.
- Not in Lean: remarks, examples (numbers recomputed by `studies/runs/article3-numbers.js`, output
  `article3-numbers.out.txt`, log entry S179), and the items marked *hand algebra* below.

## Section 2: setting

| Result | Lean |
|--------|------|
| Lemma 2.1 (best unbiased weights, any target) | `Core.mulVec_blup`, `Core.eq_blup_of_normal`, `Core.predMse_eq_blup_add` (`Core/Blup.lean`) |
| Lemma 2.2 (vertex form; article 1, Lemma 4.1, cited without proof) | article 1's: `BlendMoments.variance_blend_sub` (the error of the blend is `errVar` of six moments), `BlendMoments.errVar_eq` (its vertex form) |
| Lemma 2.3 (inverse-variance weights; article 1, Lemma 3.1, cited without proof) | article 1's: `invVarWeight_optimal`, `invVarWeight_value`, `invVarWeight_unique` |
| the cell covariance `K̄` of the (M2) model | `Model.cellCov`, `Model.cellCov_posDef` (needs `ρ ≻ 0`) |

## Section 3: what aggregation costs

| Result | Lean |
|--------|------|
| Theorem 3.1 (i) error from the compressed moments | `Core.predMse_mulVec` |
| Theorem 3.1 (ii) exact price | `Core.predMse_aggregate_eq_blup_add`; cohort means under (M2): `Model.predMse_cohortMeans_eq_cells_add` |
| Theorem 3.1 (iii) exact test for one target | Lean, `Core.blup_cells_eq_cohortAgg_mulVec_iff` (any `K̄ ≻ 0`, any cohort weights summing to one; from the general `Core.blup_eq_mulVec_blup_aggregate_iff`: `d* = Ac*` iff `K̄Ac*` lies in the range of the cohort indicator); as a price under (M2): `Model.predMse_blupWeight_eq_cells_iff` |
| Theorem 3.1 (iv) free for a family of targets (added 2026-12-21) | `Core.blup_eq_mulVec_blup_aggregate_forall_iff` (`Core/Blup.lean`): with `X = BN` and `AᵀB` invertible, `d* = Ac*` for every target `ℓ = Bl` and every target mean `x₀` iff `KA = BM`; the "if" part is `Core.blup_eq_mulVec_blup_aggregate`. Lean takes `V = col B` with a basis `B` and a general design; the article's `V` of dimension `m` containing `1` is `X = 1 = Bg`, and its target mean is fixed at `1`: the step from that to every mean (the lossless set is linear in target and mean) is carried out in Lean for the cohort case (`Core.mul_eq_of_blup_eq_mulVec_blup_aggregate`), by hand in general. Classical: the one-target column-space criterion (Isotalo and Puntanen 2006) and `K⁻¹1 ∈ col A` for the mean (Baksalary and Kala 1981); the family form may be no more than Isotalo and Puntanen's criterion for a vector of new observations (read in abstract only). Also by hand: the article does not assume `AᵀB` invertible; either side of its equivalence implies it |
| Corollary 3.2 (free aggregation, iff for every target) | `Core.blup_cells_eq_cohortAgg_mulVec_forall_iff` (any `K̄ ≻ 0`; the "if" part is `Core.blup_cells_eq_cohortAgg_mulVec`, from `Core.blup_eq_mulVec_blup_aggregate`, `Core.predMse_blup_aggregate_eq`; the "only if" part is `Core.mul_eq_of_blup_eq_mulVec_blup_aggregate`, `Core/CohortMeans.lean`, which reaches every target in the cohort-constant space from the `J` levels by linearity and `Core.blup_add_mulVec`, then applies Theorem 3.1(iv)'s `Core.blup_eq_mulVec_blup_aggregate_forall_iff`); (a) under (M2): `Model.cellCov_mul_aggMat_const_iff` (the "if and only if" for `K̄A`), `Model.blup_cells_eq_aggMat_mulVec_blupWeight_iff`, `Model.blup_cells_eq_aggMat_mulVec_blupWeight`, `Model.predMse_blupWeight_eq_cells` |
| Corollary 3.2 (b) common shock | Lean: `Shock.cellCov_mul_cohortAgg_const_iff` (the "if and only if" for `K̄A`, any weights summing to one), `Shock.blup_cells_eq_cohortAgg_mulVec_blupWeight_iff` (the predictor), `Shock.blup_cells_eq_cohortAgg_mulVec_blupWeight`, `Shock.predMse_blupWeight_eq_cells` (then lossless); `K̄ ≻ 0` for every `C ⪰ 0`: `Shock.cellCov_posDef` (`Models/ShockCells.lean`; Lean allows a noise level `sⱼ²` per cohort, the article's common `σ²` is the case `sⱼ² = σ²`). The "in particular" cases are hand algebra |
| Remark 3.3, Example 3.4 | not in Lean (S179; the 3.99 % for uncorrelated cohorts with an own shock is in the same script). The four-cell example printed in Remark 3.3 since 2026-12-27 is checked in exact fractions by `studies/runs/article3-figure.py`; the two-cohort one-target argument is hand algebra (Finding 120) |
| Figure 1 | not in Lean: exact calculation, `studies/runs/article3-figure.py`, checked there against the full linear system |
| Appendix A (computations on real data) | not in Lean: a description of the scripts named in this table |
| Example 3.5 (Hachemeister, at fitted moments) | not in Lean: script `studies/runs/article3-realdata.js` (Part 1), output `article3-realdata.out.txt`, log entry S181; held-out quarters `article3-heldout.js` (S182); uses `E.fitVC`, `E.fitBS` of `app/engine.js` |
| Section 4, "Article 1's blend against the cells: two prices that add" | composed from `Core.predMse_mulVec` (Theorem 3.1(i)), `Core.predMse_eq_blup_add` on the means and `Core.predMse_aggregate_eq_blup_add`; the second term is article 1's `Core.errVar_eq_blupWeight_add` (its Theorem 6.2). No single declaration states the sum |
| Section 4, "A price in data" (`f = r/((1+r)z)`) | hand algebra, checked by the script (S179) |

## Section 5: immature years

The Lean cell model is stated in claims rather than loss ratios, with `G ⪰ 0` any covariance of the row levels; the
statements of the article are its instances after the recode by the volumes `w_u y_i` (`Core.blup_congr`).

| Result | Lean |
|--------|------|
| Proposition 5.1 (chain-ladder ultimates lose nothing; since 2026-12-21 its proof is Theorem 3.1(i), (ii), (iv) with `V` the row-constant vectors) | the identities: `UltimatesPricing.cellCov_mul_clMat` (`ΣΓ = HK_x`), `UltimatesPricing.clMat_transpose_mul_cellCov_mul_clMat` (`ΓᵀΣΓ = K_x`), `UltimatesPricing.clMat_transpose_mulVec_cellTarget` (`Γᵀℓ = ℓ_x`); (i) `Core.predMse_mulVec`, `Core.predMse_aggregate_eq_blup_add`; (ii) `Core.blup_eq_mulVec_blup_aggregate`, `Core.predMse_blup_aggregate_eq`; the cell model: `UltimatesPricing.blup_cells_eq_clMat_mulVec_blup`, `UltimatesPricing.predMse_blup_clRatios_eq_cells` |
| Section 5, paragraph "On a real triangle" (CAS workers' compensation, paid) | not in Lean: script `studies/runs/article3-realdata.js` (Part 2), log entry S181; year effect S191, S192, weights of a lag-1 year S217 (Finding 123, corrected); bootstrap intervals S183; the `w p` rule under a year effect S192, S247; later accident years S137; link ratios and ultimates as in `cas-bf.js` (S131) |
| Proposition 5.2 (BF used as independent data shrinks twice) | (i) `Benktander.cov_bf_sub_level`, `Benktander.var_bf_sub_level`; (iii) `Benktander.errVar_bfLevelPrior`, `Benktander.bestZ_bfLevelPrior`, `Benktander.errVar_bfLevelPrior_best` (linear part in general: `Core.blup_congr`); (ii) `Benktander.bestZ_sub_bfObsWeight`, `Benktander.bestZ_sub_bfObsWeight_pos_iff`, excess `Benktander.errVar_bfObsWeight` |
| Text after Proposition 5.2, "with mature noise the shrinkage is always double" | hand algebra: `z* − pτ²/(τ² + pv) = τ⁴(1 − p)/((τ² + v)(τ² + pv))`; the threshold `1/(3 − p)` is `Benktander.bestZ_sub_bfObsWeight_pos_iff` with `pv = ν/w` |
| Corollary 5.3 (a year's ultimate) | (i) `UltimatesPricing.blup_trueRatio_eq_bf`, `UltimatesPricing.predMse_trueRatio_bf`; (ii) `UltimatesPricing.blup_level_eq_update`, `UltimatesPricing.blup_trueRatio_eq_mack`; (iii) `UltimatesPricing.predMse_bf_sub_blup`. In (ii)–(iii) Lean takes the prior weights `a` through their first-order condition off row `u`; that the best weights on the other rows satisfy it is Lemma 2.1 on those rows, by hand |
| Remark 5.4 (pooled pattern; was Proposition 5.4, made a remark 2026-12-20, its proof kept in the remark) | `Factor.cov_mul_mul_inSample_sameYear`, the sign `Factor.cov_mul_mul_inSample_sameYear_pos` (positive means, `Var ρ > 0`); the fitted correlation: `Factor.integral_crossHat_pattern` |
| Text after Remark 5.4, price of keeping the volume rule under a shared pattern term | `Core.isGreatest_predMse_sub_blup_add_sandwich` (`Core/Blup.lean`): any `K ≻ 0` and `K + AGAᵀ ≻ 0`, no sign condition on `G`, `A` and the design `X = AB` of full column rank; the article is `K = K_x`, `A = D`, `X = 1`, and `g = 0` (the target does not load the pattern term) |
| Text after Remark 5.4, the common tilt | `PooledPattern.blup_pooledPattern` (`Reserving/PooledPattern.lean`): Bühlmann–Straub blocks with one `τ²` and one `ν`, one common mean, a target constant on each company's cells; `θ = G Dᵀa'` |
| Text after Remark 5.4, sizes on the CAS paid triangle | not in Lean: script `studies/runs/article3-pattern-price.js`, log entry S194; `G` is first order (Finding 91 (i), (v)) |
| Proposition 5.5 (volume `w` against `w·p`, added 2026-12-27) | (i) `VolumeRule.meanVar_volume_lt_iff` (any `A`, `φ`), `VolumeRule.meanVar_volume_mul_le_of_le` (`A, φ ≥ 0`); (ii) `VolumeRule.meanVar_lowGuess_le` (`φ > 0`, `0 ≤ q ≤ A/φ`); `Reserving/VolumeRule.lean`. The error variance is `VolumeRule.variance_weightedMean` |
| Text after Proposition 5.5 | the two comparisons at premiums (1, 10) and at one company with `τ² = 1`: `VolumeRule.small_company`, `VolumeRule.below_border`; `τ² = 100`, two companies of premium 1, and the 7.6 % growth threshold: arithmetic, `studies/runs/article3-outside.py` |
| the "treating young years as mature" price and its example | Proposition 5.1(ii) with a wrong `K_x` (no declaration of its own); example by script |

## Findings in scope (SERIES.md lesson: account for every Finding before drafting)

The article cites no Finding number (arXiv rule); this is the account.

| Finding | Where used, or why not |
|---------|------------------------|
| **92** cost of aggregating cells to cohort means | Section 3 core: Theorem 3.1, Corollary 3.2(a), Example 3.4 numbers (S170, recomputed in S179). Two corrections found while checking (S179): proportional volumes are lossless under (M2) only (Corollary 3.2(b)), and "under 1% for realistic drift" holds for ρ ≤ 0.6 only |
| **119** cohort means under a common shock need flat weighted cell variances | Corollary 3.2(b) and its remark (proportional volumes are not enough); Lean `Shock.cellCov_mul_cohortAgg_const_iff` |
| 18 price of the blend against the BLUP | cited as article 1's result; Theorem 3.1(ii) is its analogue for a compression of the data |
| 23 a common shock does not shrink with volume | the noise-model split (M2)/(S) of Sections 1–3 and 5 |
| 56 one common covariance needs nearly equal volumes | same lesson in another form (volume decides which model's conditions hold); not used |
| 89 estimated ultimates as pricing data (`w·p`) | Proposition 5.1 and the paragraph on mature-noise weights; its numerical part (CAS paid, fitted order lost at three-year histories) is **not** reproduced: fitted moments are outside the article |
| 76 BF, chain ladder, Benktander are one blend | Proposition 5.2 (BF as a recode); the Benktander `Z* = pCov(V,R)/((1−p)Var R)` form is not stated (reserving) |
| 113 a year's ultimate: BF with the credibility prior (Mack) | Corollary 5.3 |
| 91 a pooled pattern is a common factor | Remark 5.4 (exact case, pattern fitted outside the pricing cells); the in-sample first-order case and the sign under the chain-ladder mean are not stated |
| 90 a fitted market factor in the pricing BLUP | not used: numerical, no ranking for every world, needs fitting |
| 88, 97 standard error of ultimates; delta-method covariance | not used: reserving, out of scope (stated in Section 5 and the conclusion) |
| 77–80 fitting `Z*` on a triangle | not used: estimation (article 2) |
| 45 the fitted BLUP's extra price has no sign; 49, 50 fitted BS; 57, 58 fitting a zero correlation | Section 4 and the conclusion: every price is with true moments on both sides; none of these is claimed |
| 105 a cost is an average over cohorts | Section 4 "What is compared" (an average, not one outcome); Example 3.4 says its target |
| 19 the cost of ignoring correlation | article 1 |
| 114 two cohorts under a shock with loadings | not used (factor range, article 1) |
| 24, 26, 103 season, persistent factor, Kalman | not used: monthly factor models, article 4 |
| **121** size belongs in `z`, not in the within-company weights | moved to article 8 (Proposition 2.3 there); article 3 points to it in one sentence (Section 5, "On a real triangle") |
| **122** a drifting level moves the best factor to `ρz*` | moved to article 8 (end of its Section 3) |
| 69 class noise: premium weights with `z` from the class noise are the BLUP | moved to article 8 (the model of its Proposition 2.3) |
| 116, 117 zero-heavy cohorts; noise growing with the level biases the fitted mean | not used: estimation (article 2) |
| 118 a client blended with a market that contains it | not used: factor range (article 1's territory) |
| 8–10, 12 unequal observation periods | not used: the cells here are a full `J × T` grid |

Lean statements for Theorem 3.1(iii) and Corollary 3.2(b) added 2026-12-20; the shock-model condition is Finding 119, the converse of Corollary 3.2 is Finding 120.
**2026-12-27:** Proposition 5.5 added at the end of Section 5 (Finding 201); no other number moved, so Section 5 now ends with it, not with Remark 5.4.
The wording was compared with the Lean statements by the assistant that wrote it and, separately, by the `sceptic` agent (both AI).
The condition "the same `A` in every year" is in the article's text before the proposition.

Open follow-up: the corrected summary of Finding 92 (`paper/outline.md` Pending).
