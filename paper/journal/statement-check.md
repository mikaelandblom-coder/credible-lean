# Owner's statement check of the journal article (PLAN step 7)

Source: `paper/reviews/2026-12-13-chatgpt-review.md` C and D. For each numbered result
the owner reads the article's wording next to the Lean statement(s) named in Appendix A
of `article.tex` and says whether they say the same thing. Lean checks the proof; this
checks the statement. Started 2026-12-13 (Default chat, Lean files read, not built).

Owner decision (2026-12-13): the owner skips the hand check of statements; all 14 groups were reviewed by an AI (Claude Opus) only. The Status column therefore reads `skipped` (owner) and the Opus verdicts are in the section below.

Status: `-` not yet shown, `shown` walked through, awaiting owner, `ok` owner says
same, `differs` logged in `FINDINGS.md`, `skipped` owner chose not to check.

| # | Result (article) | Lean (Appendix A) | Status |
|---|------------------|-------------------|--------|
| 1 | Prop 2.1 `K = L+N`, `K ≻ 0` | `Model.K_apply`, `Model.K_posDef`, `Moments.cov_cohortEst` | skipped (owner); Opus reviewed |
| 2 | Lemma 3.1 inverse-variance weights | `invVarWeight_optimal` | skipped (owner); Opus reviewed |
| 3 | Thm 3.2 GLS weights | `glsWeight_optimal`, `mulVec_glsWeight` | skipped (owner); Opus reviewed |
| 4 | Lemma 4.1 vertex form | `BlendMoments.errVar_eq` | skipped (owner); Opus reviewed |
| 5 | Thm 4.2 best factor | `Core.bestZ_eq` | skipped (owner); Opus reviewed |
| 6 | Cor 4.3 special cases; Prop 4.x converse | `Core.b_of_diag`, `Core.b_eq_of_equalCov`, `Core.equalCov_of_b_eq_z` | skipped (owner); Opus reviewed |
| 7 | Lemma BLUP; Prop cost of ignoring correlation | `Core.blupWeight_optimal`, `Core.linMse_blupWeight_working_le` | skipped (owner); Opus reviewed |
| 8 | Thm two cohorts; Prop smooth blend | `TwoCohorts.*` | skipped (owner); Opus reviewed |
| 9 | Thm own-data weight (`c_j`); Prop clipping | `Core.abs_bestZ_mul_one_sub_le_eigenvalues`, `BlendMoments.errVar_clipZ_le` | skipped (owner); Opus reviewed |
| 10 | Lemma constant residual; Thm price of the blend; Cor; Prop three-term | `Core.errVar_eq_blupWeight_add`, `Core.exists_blendWeight_eq_blupWeight_iff`, `Core.blupWeight_diag_add_rankOne` | skipped (owner); Opus reviewed |
| 11 | Thm balance; Cor | `Core.balanced_iff`, `Core.balanced_iff_of_diag` | skipped (owner); Opus reviewed |
| 12 | Thm best correction; Cor shift; Thm shift vs price | `Core.bestCorrection_optimal`, `Core.commonShift_le_add_blendPrice` | skipped (owner); Opus reviewed |
| 13 | Thm unbiased estimators; Prop damping | `Unequal.KHat_unbiasedMean`, `Unequal.dampedK_posDef` | skipped (owner); Opus reviewed |
| 14 | (moved out 2026-12-14 to `next/immature-years.tex`) §9 immature years: CL, BF, pooled pattern | `Core.predMse_aggregate_eq_blup_add`, `Benktander.cov_bfErr_level`, `Factor.cov_mul_mul_inSample_sameYear` | skipped (owner); Opus reviewed |

Not checked by hand regardless: proofs line by line; the example's numbers beyond the
recomputation; remarks.

## Notes per result

### 1. Prop 2.1 (shown 2026-12-13)
- Article: model (M1)–(M3) with any weights `a_jt`, `Σ_t a_jt = 1`; `K_ij = σ²_ij ρ_ij + τ²δ_ij`; `K ≻ 0` if `ρ ⪰ 0`; `cov(μ̂_i, μ_j) = τ²δ_ij`.
- Lean: `Model` has `τ² > 0`, `σ_jt > 0`, `ρ_jj = 1`, symmetric `ρ`. `K` is *defined* as `Σ a a K̄` (eq. 16), then `K_apply` gives the entries and `K_posDef` takes `ρ ⪰ 0`. That `K` is the actual covariance of any random variables with these moments is `Moments.cov_cohortEst` (moment layer).
- Differences to flag (not contradictions): (a) Lean fixes `a_jt` to the inverse-variance weights (`Model.a`); the article's proposition allows any weights summing to 1 (the Lean proof does not use the form of `a`, but the stated theorem is for these `a`). (b) `cov(μ̂_i, μ_j) = τ²δ_ij` is a field of `Model.moments` and proved as a covariance in the moment layer, not in `K_posDef`.

## Opus review (AI, 2026-12-13)

Independent read of the article's wording (`article.tex` §§3–9) against the Lean statements
named in Appendix A (and a few unlisted ones found on the way). Lean files read, not built.
Verdicts: **same**, **article-stronger** (the article claims something no listed declaration
states), **differs** (different quantity or hypothesis), **unclear**. "Numbers layer" means
the Lean statement is about given second moments; the link to actual random variables is a
moment-layer lemma (e.g. `Core.Estimates.mse_blend`, `Credibility/Moments/CoreMoments.lean:198`),
which Appendix A does not list for §§3–8.

### 2. Lemma 3.1 inverse-variance weights — article-stronger
- Lean `invVarWeight_optimal` (`Core/Weights.lean:45`) gives only `Σa²σ² ≤ Σc²σ²`;
  `invVarWeight_value` (`:33`) the value `(Σσ⁻²)⁻¹` (needs `Nonempty T`).
- Not stated in Lean: "equality only for `c = a`" (uniqueness). The proof's identity
  `Σ(c−a)²σ² = Σc²σ² − 1/S` is inside the proof, not a declaration.
- *Closed 2026-12-13:* `invVarWeight_unique`, `invVarWeight_excess`.

### 3. Thm 3.2 GLS weights — article-stronger
- `sum_glsWeight` (`Weights.lean:89`), `mulVec_glsWeight` (`:102`, `Kb = s²1`),
  `glsWeight_value` (`:109`, `bᵀKb = s²`), `glsWeight_optimal` (`:115`, `bᵀKb ≤ cᵀKc` for `Σc = 1`).
- Not stated: the identity `cᵀKc = s² + (c−b)ᵀK(c−b)` and "equality only for `c = b`"
  (both only inside the proof). `cov(μ̂ᵢ, μ̂) = s² = Var μ̂` is the numbers-layer `Kb = s²1`.
- *Closed 2026-12-13:* `glsWeight_excess`, `glsWeight_unique`.

### 4. Lemma 4.1 vertex form — article-stronger (two parts)
- `BlendMoments.errVar_eq` (`Core/Blend.lean:60`) needs only `g ≠ 0` (article `g > 0`; Lean
  more general there); `bestZ_optimal` (`:74`), `bestZ_unique` (`:80`) need `g > 0`. Numbers
  layer: `A, B, Y` are six given numbers, not random variables.
- Not stated: `E(z*) = E(0) − g z*²` (it is `errVar_eq` at `z = 0`, one line) and the case
  `g = 0 ⇒ E(z) = E(0)`, which needs Cauchy–Schwarz on actual covariances and is false for
  arbitrary numbers. No listed declaration covers the `g = 0` sentence.
- *Closed 2026-12-14:* the six-numbers point. `BlendMoments.variance_blend_sub` (`CoreMoments.lean`): for random variables with the six moments and *any* means, `Var(zA + (1−z)B − Y) = errVar z`; with `errVar_eq` this is Lemma 4.1 for `g ≠ 0`. (`BlendMoments.integral_sq_blend_sub` alone needed a common mean, the article's `Var` form does not.)
- *Closed 2026-12-13:* `BlendMoments.errVar_bestZ` (`E(z*) = E(0) − g z*²`);
  `variance_blend_sub_of_variance_sub_eq_zero`, `BlendMoments.errVar_eq_of_gap_eq_zero` (`CoreMoments.lean`,
  the `g = 0` case, for random variables).

### 5. Thm 4.2 best factor — article-stronger
- `Core.gap_eq` (`Core/Core.lean:76`): `g = τ² + vⱼ − s²`; `Core.bestZ_eq` (`:81`): eq. (26);
  `quadForm_single_sub_glsWeight` (`:102`): `(eⱼ−b)ᵀK(eⱼ−b) = Kⱼⱼ − s²`.
- Lean's `Core.moments` puts `Var μ̂ⱼ = τ² + vⱼ` as a separate number; it equals `Kⱼⱼ` only under
  the article's `Kⱼⱼ = τ² + vⱼ` (true in the model, not a hypothesis of `bestZ_eq`).
- Not stated by a listed declaration: (i) `g ≥ 0` and `g = 0 ⇔ b = eⱼ`; (ii) the error
  value `E(zⱼ) = s² + τ² − 2bⱼτ² − (1−bⱼ)²τ⁴/g` and the optimality/uniqueness of `zⱼ` for `E_j`
  (optimality is in the unlisted `Core.blendWeight_bestZ_optimal`, `Core.lean:1213`, with
  `b ≠ eⱼ`); (iii) "`μ̂ = μ̂ⱼ` a.s. if `b = eⱼ`" (a moment-layer statement; none listed).
  Suggest listing `blendWeight_bestZ_optimal` and `CoreMoments.mse_blend`.
- *Closed 2026-12-13:* `Core.gap_nonneg`, `Core.gap_eq_zero_iff` (i, with `Kⱼⱼ = τ² + vⱼ`),
  `Core.errVar_bestZ_eq` (ii, the error value; holds also at `g = 0` by Lean's `x/0 = 0`),
  `BlendMoments.errVar_bestZ` (`E(z*) = E(0) − g z*²` of Lemma 4.1);
  `Core.portEst_of_glsWeight_eq_single`, `Core.blend_of_glsWeight_eq_single` (iii; `CoreMoments.lean`,
  pointwise, so a fortiori a.s.).

### 6. Cor 4.3 equal covariances; Prop 4.4 converse — article-stronger (Cor), same (Prop)
- `Core.b_eq_of_equalCov` (`Core.lean:274`) has the extra hypothesis `τ² ≠ 0` (it states
  `bⱼ = zⱼ/z*`; the article's `bⱼ = (1/dⱼ)/Σ1/dᵢ` needs no `τ²`, the "consequently" does).
- `Core.bestZ_of_equalCov` (`:285`) has the **extra hypothesis `bⱼ ≠ 1`**; the article derives
  `b ≠ eⱼ` from `J ≥ 2`. No Lean statement of "`J ≥ 2 ⇒ b ≠ eⱼ`" here, nor of
  `s² = c + (Σ1/dᵢ)⁻¹`.
- *Closed 2026-12-13:* `Core.invTotal_inv_of_equalCov` (`s² = c + (Σ1/dᵢ)⁻¹`, any `τ²`).
  `Core.glsWeight_ne_single_of_equalCov` (`J ≥ 2 ⇒ b ≠ eⱼ` and `bⱼ ≠ 1`); `Core.bestZ_of_equalCov` and
  `Model.bestZ_of_equalCov` now take `[Nontrivial J]` instead of `bⱼ ≠ 1`.
- Diagonal case: `b_of_diag` (`:203`), `bestZ_of_diag` (`:208`, with `J ≥ 2`): same.
- Two-cohort bullet: `TwoCohorts.b1_eq_z` (`Core/TwoCohorts.lean:84`) needs both
  `Aⱼ ≠ 0` (= article's "neither at its singularity") and `ρ ≤ 1`; same.
- Prop 4.4: `Core.equalCov_of_b_eq_z` (`Core.lean:340`): `J = Fin 3`, `K ≻ 0`, `Kⱼⱼ = τ²+vⱼ`,
  all `bⱼ ≠ 0`, `bⱼ = zⱼ/z*` ⇒ equal off-diagonals. Same (Lean's `x/0 = 0` makes `z* ≠ 0` automatic).

### 7. Lemma 4.5 BLUP; Prop 4.6 cost of ignoring correlation — same (Lemma), differs in form (Prop)
- Lemma: `Core.blupWeight_optimal` (`Core.lean:922`), `sum_blupWeight` (`:879`),
  `mulVec_blupWeight` (`:886`), `predMse_eq_blupWeight_add` (`:931`); uniqueness
  `blupWeight_unique` (`:950`). `ℓ` is row `j` of `L`; `predMse d = dᵀKd − 2dᵀℓ + v`
  (`Core/Blup.lean:30`). Same.
- Prop (a): the listed `linMse_blupWeight_working_le` (`Core.lean:1309`) is an abstract
  sandwich (`a·Q̃ ≤ Q ≤ A·Q̃` as hypotheses), not the eigenvalue statement. The statement that
  matches (a) is the **unlisted** `Core.linMse_ignoreCorr_le_two_sided` (`Core.lean:1510`):
  factor `(2+δ₊−δ₋)²/(4(1−δ₋)(1+δ₊))`, i.e. `(λmax+λmin)²/(4λminλmax)` with `δ₋ = 1−λmin`,
  `δ₊ = λmax−1`. In Lean `δ±` are defined by quadratic-form bounds `yᵀVy − Σvᵢyᵢ² ∈ [−δ₋,δ₊]Σvᵢyᵢ²`,
  not eigenvalues of `C`; equivalent by Rayleigh, but that step is not a declaration.
  `linMse_ignoreCorr_le` (`:1529`) gives the `1/(1−δ²)` bound with `δ` the same way (one `δ`
  for both sides; article's `δ = max(...)` — same). Lean needs `vᵢ ≥ 0` (article `vᵢ > 0`).
- *Closed 2026-12-14:* `Core.linMse_ignoreCorr_le_two_sided` is now listed in the Appendix A row of Prop 4.6 (a), with the note that `δ±` are quadratic-form bounds, equivalent to the eigenvalues by Rayleigh (Finding 112 (c)).
- (b): `linMse_noiseWorking_stated` (`:1544`) for every `d`, with `a ≤ 1 ≤ A` as hypotheses
  and quadratic-form bounds in place of eigenvalues: same up to Rayleigh.
- (c): paper only (as disclosed). Note "the factor in (a) is exactly `1/(1−r²)`" means the
  bound, not the attained loss; wording could say "the bound".

### 8. Thm 5.1 two cohorts; Prop 5.2 smooth blend — article-stronger (parts now in Lean, 2026-12-13: see Update)
- Range of `ρ`: the article states `ρ ∈ [−1, 1]`; `TwoCohorts.gls_two` (`TwoCohorts.lean:37`),
  `bestZ_eq` (`:119`) and `bestZ_mul_one_sub_b1` (`:132`) assume **`|ρ| < 1`**. At `ρ = ±1`
  `K` is still positive definite (`τ² > 0`), so (i), (ii) and Prop 5.2 at
  `|ρ| = 1` are not covered. (`z1_eq` itself needs only `ρ ≤ 1`, but is an identity of formulas.)
- (i): Lean gives `b₁` and `s²` (in the form `det K / D`); not stated: `g₁ = A₁²/D`,
  `s² = τ²+σ₁²−A₁²/D`, "`b = e₁ ⇔ ρ = ρ*`", "`s² ≤ τ²+σ₁²` with equality iff `ρ = ρ*`".
- (iii): `z1_neg_iff` (`:149`) and `z1_gt_one_iff` (`:182`, with `ρ < ρ*` as hypothesis) are
  about the closed form `τ²/A₁`. The article's `z₁ ∈ (0,1] ⇔ ρσ₂ ≤ σ₁` is not stated (it
  follows from the two). Same content otherwise.
- (iv): `singularity_reachable_iff` (`:160`) states `ρ* ≤ 1 ⇔ (1+κ₁)²/κ₁ ≤ κ₂` (`κ = σ²/τ²`),
  equivalent to the article's `τ²+σ₁² ≤ σ₁σ₂` (comment in the proof, not a declaration).
  "`z₁ > 1` needs `σ₁ < σ₂`": not stated (trivial).
- **Update 2026-12-14:** `gls_two`, `K_posDef`, `bestZ_eq`, `bestZ_mul_one_sub_b1`, `blendWeight_eq`, `one_lt_blendWeight_iff` now assume `|ρ| ≤ 1`: `|ρ| = 1` is covered. The limit at `ρ*` is now `TwoCohorts.tendsto_blendWeight_bestZ` (at every `ρ₀ ∈ [−1, 1]`), with `blupWeight_eq` (BLUP weights `(c₁, 1−c₁)` for all `|ρ| ≤ 1`), `blendWeight_bestZ_eq_blupWeight` (blend = BLUP off `ρ*`) and `not_exists_blendWeight_eq_blupWeight` (no blend at `ρ*`). Nothing of item 8 is open.
- **Update 2026-12-13:** added `b1_eq_one_iff`, `s2_eq`, `s2_le`, `s2_eq_iff` (all `ρ ≤ 1`), `z1_mem_Ioc_iff`, `blendWeight_eq`, `one_lt_blendWeight_iff` (`|ρ| < 1`); `g₁ = A₁²/D` itself is only via `s2_eq`. Open: `|ρ| = 1`, the limit.
- Prop 5.2 (before the update): only `z₁(1−b₁) = τ²/D` was in Lean. Not stated: `c₁ = (τ²+A₂)/D = 1 − σ₁(σ₁−ρσ₂)/D`,
  "`c₁ > 1 ⇔ σ₁ < ρσ₂`", and the limit (disclosed as paper only).

### 9. Thm 5.3 own-data weight; Prop 5.4 clipping — article-stronger (Thm), same (Prop)
- `abs_bestZ_mul_norm_le_eigenvalues` (`Core.lean:167`), `abs_bestZ_mul_one_sub_le_eigenvalues`
  (`:176`): `|zⱼ|‖eⱼ−b‖ ≤ τ²/λmin` and `|zⱼ(1−bⱼ)| ≤ τ²/λmin`, with `Kⱼⱼ = τ²+vⱼ`, `τ² ≥ 0`.
  Same for the upper bounds. At `b = eⱼ` Lean's `zⱼ(1−bⱼ) = 0`, consistent with the
  Definition's `cⱼ = 1`.
- Not stated: `cⱼ − bⱼ ≥ 0` (disclosed in Appendix A as a two-line consequence) and
  "in the model `K ⪰ τ²I`, so `τ²/λmin ≤ 1`" (no listed declaration).
- Prop 5.4: `errVar_clipZ_le_iff` (`Blend.lean:128`, `g > 0`), `errVar_clipZ_bestZ` (`:122`,
  `g·(clip zⱼ − zⱼ)²` = `g·dist²`), `errVar_clipZ_le` (`:114`). Same (numbers layer); last
  sentence paper only, as disclosed.

### 10. Lemma 6.1; Thm 6.2 price; Cor 6.3; Prop 6.4 three-term — same, with notes
- Lemma 6.1: `blupWeight_unique` (`Core.lean:950`) is stated as uniqueness of the minimiser;
  the article's form (sum one and `Kd − ℓ` constant ⇒ `d = d*`) is the unlisted
  `eq_blupWeight_of_mulVec` (`Core.lean:941`, a `lemma`). Same content; suggest listing it.
- Thm 6.2: `errVar_eq_blupWeight_add` (`:995`) is eq. (price) for `E_j` built from
  `levelMoments K L (Kⱼⱼ)`. `exists_blendWeight_eq_blupWeight_iff` (`:1040`, `τ² ≠ 0`):
  "some `z` gives the BLUP ⇔ `∃c ≠ Kⱼⱼ`, `Kᵢⱼ = c` for `i ≠ j`". The article says "`πⱼ(zⱼ) = 0`
  ⇔ equal column" under `b ≠ eⱼ`; identifying "some `z`" with `zⱼ` uses uniqueness of the
  best factor, not a single declaration. `blendWeight_eq_blupWeight_of_equalCol` (`:1023`) gives
  the BLUP at `z = τ²/(Kⱼⱼ−c)`; "`= zⱼ`" again by uniqueness. "`zⱼ` minimises `πⱼ`" not stated
  separately (immediate from the identity). Article's `J ≥ 2` is not needed by Lean.
- Cor 6.3: `linMse_add_smul_blupWeight_sub` (`:1227`). Same.
- Prop 6.4: `blupWeight_equicorr` (`Models/Equicorr.lean:158`) needs `σᵢ ≥ 0` and some
  `σᵢ > 0` (article `σᵢ > 0`; Lean more general); `one_add_mul_pos_of_posDef` (`:46`) gives
  `1+ρQ > 0`. Same. The equal-`σ` sentence is `blupWeight_equicorr_const` (`:183`, unlisted;
  the listed `loadWeight_eq_glsWeight_of_const` gives only `μ̄_σ = μ̂`). Suggest listing it.

### 11. Thm 7.1 balance; Cor 7.2 — same
- `Core.balanced_iff` (`Core.lean:470`): `Σb = 1` ⇒ (balanced ⇔ `∃k, uⱼ(1−zⱼ) = k bⱼ`). Same.
- `Core.balanced_iff_of_diag` (`:497`): extra hypothesis `vⱼ ≠ 0` (implicit in "`uⱼ ∝ 1/vⱼ`");
  conclusion `uⱼ = c/(Kⱼⱼ−τ²)` with `c` possibly `0`. Same.

### 12. Thm 7.3 best correction; Cor 7.4 shift; Thm 7.5 shift vs price — article-stronger (7.3, 7.4)
- Thm 7.3: `bestCorrection_optimal` (`Core.lean:721`): `Σuγ* = 1` and `L(γ*) ≤ L(γ)` for balanced
  `γ`; `u ≠ 0` as `∃j, uⱼ ≠ 0`. **Not stated**: the identity `L(γ) = L(γ*) + VΣφ(γ−γ*)²` and
  uniqueness (both inside the proof via `predMse_eq_add_of_normal`). `ψ` and `L` are numbers
  (`correctionLoss`, `imbalanceCov` definitions); their meaning as covariances/MSE is in
  `CoreMoments.bestCorrection_mse_optimal` (`Moments/CoreMoments.lean:381`, unlisted).
- Cor 7.4: the "**if and only if** `ψⱼ` constant" has only the "if" direction in Lean
  (`commonShift_optimal`, `:761`). "Only if" needs the exact excess, which Appendix A says is
  not formalized; so the converse of the iff is also unformalized (Appendix A mentions the
  excess but not that the iff depends on it). `imbalanceCov_of_diag` (`:686`, `J ≥ 2`): same.
- *Closed 2026-12-14:* `Core.correctionLoss_eq_bestCorrection_add` (the identity of Thm 7.3; now also the proof
  of `bestCorrection_optimal`), `Core.bestCorrection_unique`; `Core.commonShift_excess` (the exact excess of Cor 7.4),
  `Core.commonShift_optimal_iff` (the iff, `J` nonempty).
- Thm 7.5: `commonShift_le_add` (`Core/BalanceShift.lean:38`, any constant `k`, `u ≥ 0`) gives
  the first bound (`k = ψ̄`) and the second (`k = 0`); `commonShift_le_add_blendPrice` (`:116`)
  gives `L(shift) ≤ L(γ) + Σuⱼπⱼ`. The middle link `(1/V)Σuψ² ≤ Σuπ` is only inside that
  proof (via `imbalanceCov_eq_blendPrice_cov`, `sq_dotProduct_mulVec_le`). Same content.

### 13. Thm 8.1 unbiased estimators; Prop 8.2 damping — differs in details
- `Unequal.sigRhoHat_unbiasedMean`, `cHat_…`, `tauHat_…`, `KHat_unbiasedMean`
  (`Fitting/UnequalEstimation.lean:320, 328, 435, 508`) hold for **any** noise table `N` and
  `τ²` (article: `Nᵢⱼ = σᵢσⱼρᵢⱼ`-form); Lean's `Nᵢⱼ` is the article's `σᵢσⱼρᵢⱼ`, and the target
  `muCov = Sᵢⱼ/(wᵢ*wⱼ*)·N` is the article's `Nᵢⱼ`. Lean asks `Dᵢⱼ ≠ 0` (article `> 0`).
- `τ̂²`, `K̂`: ~~Lean hypothesis is `w** − Σw²/w** ≠ 0`, not `J ≥ 2`~~ (2026-12-14: `tauHat_`, `KHat_`,
  `tauHatCommon_unbiasedMean` now take `J ≥ 2` and derive the denominator by `wall_sub_ne_zero`; for
  `w > 0` the two hypotheses are equivalent, `wall_sub_pos_iff`, so the claim is the article's).
  The per-pair hypothesis stays `Dᵢⱼ ≠ 0` (article `> 0`). On paper they agree for nonempty `Tᵢⱼ`
  (`|Tᵢⱼ| ≥ 2` gives `> 0`, `|Tᵢⱼ| = 1` gives `(1−ωᵢ)(1−ωⱼ) ≥ 0`); that `Dᵢⱼ ≥ 0` is not a Lean statement.
- "For equal histories the condition on `Dᵢⱼ` is `T ≥ 2`": `den_pos_of_two_le` (`:141`) gives
  `T ≥ 2 ⇒ D > 0`; "`T = 1 ⇒ D = 0`" is not stated. `count_self` gives `n_jj = |Tⱼ| − 2` (diagonal
  only; the article's `nᵢⱼ = T−2` for all pairs under equal histories is not a listed statement).
- *Closed 2026-12-14:* `Unequal.wall_sub_pos_iff` (denominator of `τ̂²` positive iff `J ≥ 2`, volumes `> 0`;
  `wall_sub_ne_zero` now follows from it), `Model.toUnequal_den_pos_iff` (equal histories: `D > 0` iff `T ≥ 2`),
  `Model.toUnequal_den_eq_zero` (`T = 1 ⇒ D = 0`).
- `UnbiasedMean` is the repo's predicate "expectation of a quadratic form under this covariance
  table and a common mean"; distribution-free as claimed.
- Prop 8.2: `posDef_shrinkOffDiag` (`Fitting/OffDiagonal.lean:104`): `N̂ ⪰ 0`, `N̂ⱼⱼ > 0`,
  `0 ≤ θ < 1` ⇒ `N̂^θ ≻ 0`. Adding `τ̂²₊I` is not in it. `Unequal.dampedK_posDef`
  (`Models/Unequal.lean:233`) includes `+τ̂²I` but for a table of model form `σ²ᵢⱼρ̂ᵢⱼ` with
  `ρ̂ ⪰ 0` (a different hypothesis from the article's `N̂ ⪰ 0`). Same in substance; one step
  (`≻0 + ⪰0`) is between the two declarations.

### 14. §9 immature years — Prop 9.1 same (recoded), Prop 9.2 differs, Prop 9.3 same-ish
- Prop 9.1: `predMse_mulVec`, `predMse_aggregate_eq_blup_add`, `blup_eq_mulVec_blup_aggregate`,
  `predMse_blup_aggregate_eq` (`Core/Blup.lean:364–449`) are general (any `K, X, ℓ, A, B`);
  the cell model `UltimatesPricing.blup_cells_eq_clMat_mulVec_blup` (`Reserving/UltimatesPricing.lean:195`)
  in claims, `G ⪰ 0`, `w, s², y > 0`, every row has a cell. Recode disclosed. Same.
- Prop 9.2 (i): `Benktander.cov_bfErr_level` (`Reserving/BenktanderMoments.lean:178`) is in a
  specific model `R = pU + ε`, `V = (1−p)U + η` (all uncorrelated), and states
  `cov(BF − (R+V), U) = −(1−p)τ²`: the error is taken against the **ultimate** `R+V`, not
  against the level `μⱼ` as in the article's `cov(Û^BF − μⱼ, μⱼ)`. Same number (since
  `R+V−U` is uncorrelated with `U`), different quantity. The second half of (i),
  `V_BF = p²v + (1−p)²τ²`, is not in any listed declaration. (ii) arithmetic, (iii) `blup_congr`: as disclosed.
- *Closed 2026-12-14:* in the article's own setting (`Û`, `μⱼ` in L², `Var(Û−μⱼ) = v`, `Var μⱼ = τ²`,
  `cov(Û−μⱼ, μⱼ) = 0`): `Benktander.cov_bf_sub_level` (`cov(Û^BF − μⱼ, μⱼ) = −(1−p)τ²`, the level, not the ultimate)
  and `Benktander.var_bf_sub_level` (`V_BF`).
- Prop 9.3: `Factor.cov_mul_mul_inSample_sameYear` (`Moments/PatternMoments.lean:283`) as described
  in Appendix A (weaker independence, measurability, `Uⱼ` integrable, `ρₜ ∈ L²`). The "`> 0` if
  `Var ρₜ > 0` and means positive" is arithmetic, not stated.

### 1. (Opus) Prop 2.1 the matrix K — article-stronger (weights), same otherwise
**Update 2026-12-14:** the pointer for `cov(μ̂ᵢ, μⱼ) = τ²δᵢⱼ` is fixed in Appendix A (`Unequal.Noise.cov_cohortLin_trueMean`, any weights; Finding 112 (d)). Both differences of form below are closed: `Model.Kw` (any weights) with `Kw_eq_errCovW`, `Kw_apply`, `errCovW_posSemidef`, `Kw_sub_posSemidef` (`K ⪰ τ²I`), `Kw_posDef` (`Models/Model.lean`); `K_apply`/`K_posDef` remain the inverse-variance case.
Checks the earlier notes in "### 1." above.
- **Weights: the earlier note (a) is right.** `Model.a` (`Models/Model.lean:21`) is
  `invVarWeight` (eq. 23), `Unequal.a` (`Models/Unequal.lean:36`) inverse-variance on `Tⱼ`;
  `Model.K` (`Model.lean:27`) and `σ2` (`:24`) are built from these `a`. So `K_apply`
  (`Model.lean:111`, `Unequal.lean:73`) and `K_posDef` (`Model.lean:123`, `Unequal.lean:188`)
  are stated only for inverse-variance weights. The article's "any `aⱼₜ` with `Σₜ aⱼₜ = 1`"
  (and `E μ̂ⱼ = μ`) is not a stated declaration. Closest: `Unequal.Noise.cov_cohortLin`
  (`Moments/UnequalMoments.lean:172`, any weights `c, c'`, gives the raw double sum, not the
  closed form `σ²ᵢⱼρᵢⱼ + τ²δᵢⱼ`) and `integral_cohortLin` (`:164`, mean `(Σc)μ`). The
  `K_apply` proof uses only `sum_a` (`Unequal.lean:49`), so the general form is a restatement, not new math.
- **`cov(μ̂ᵢ, μⱼ) = τ²δᵢⱼ`: earlier note (b) is half right; Appendix A's pointer is wrong.**
  `Model.moments` (`Model.lean:86`) is a numbers-layer record: `covCohortTarget := M.τ2` is a
  *definition* (`moments_eq_mk`, `:89`), not a proof about random variables, and only the
  diagonal `i = j`. As actual covariances: diagonal in `Model.Noise.moments_eq`
  (`Moments/Moments.lean:221`, 5th conjunct, needs `K ≻ 0`); full `δᵢⱼ` only as the field
  proof `cov_level_est` of `Unequal.Noise.toEstimates` (`UnequalMoments.lean:229`, stated as
  `cov(μᵢ, μ̂ⱼ) = (τ²I)ᵢⱼ`, i.e. `Core.Estimates` field `CoreMoments.lean:106`), and as lemma
  `cov_cohortLin_trueMean` (`UnequalMoments.lean:183`): `(Σₜ cₜ)τ²δᵢⱼ` for **any** weights `c`.
  No named theorem states it; Appendix A should cite `cov_cohortLin_trueMean` or `toEstimates`.
- **M1/M2 vs `Noise`: same.** `Model.Noise` (`Moments.lean:38`) has exactly: `η_mean`, `ε_mean`
  (mean 0), `cov_η_η = δ` (unit variance, uncorrelated), `cov_η_ε = 0` (η uncorrelated with every
  ε), `cov_ε_ε = ρᵢⱼδₜₛ` (M2; unit variance of ε via `ρ_self`). Extras implicit in the article:
  `MemLp 2` for each variable, `IsProbabilityMeasure P`. M3 = `Model` fields `τ2_pos`, `σ_pos`,
  `ρ_self`, `ρ_symm` (`Models/Data.lean:18–28`); `μ` is a plain parameter. `K = cov(μ̂ᵢ, μ̂ⱼ)`:
  `Model.Noise.cov_cohortEst` (`Moments.lean:171`), via `Unequal.Noise.cov_cohortEst`
  (`UnequalMoments.lean:207`); entries `cov(μᵢₜ, μⱼₛ)` in `cov_obs` (`Moments.lean:155`).
- **Positivity: same in substance.** `Model.K_apply`/`K_posDef` need `[Nonempty T]` (article
  implicitly `T ≥ 1`). `N ⪰ 0` is `Unequal.errCov_posSemidef` (`Unequal.lean:156`, under the
  weaker per-period block hypothesis), `K = N + τ²I` is `K_eq_errCov` (`:149`); `K ⪰ τ²I` itself
  is not stated (one step from these two). Neither is in Appendix A. Remark 2.x (`ρ ⪰ 0` iff
  such variables exist) is `Model.exists_noise_iff` (`Moments.lean:277`, needs `Nonempty T`).

### Not read
Proofs (beyond locating where an identity lives); `Model.*`/`Unequal.*` wrappers other than those
quoted; `Core.blup`, `eq_blup_of_normal`, `predMse_eq_add_of_normal` statements; definitions of
`shrinkOffDiag`, `UnbiasedMean`, `unequalCov` beyond their docstrings; `Factor.integral_crossHat_pattern`,
`UltimatesPricing.predMse_blup_clRatios_eq_cells` hypotheses in detail; `Unequal.unbiased_dev`
beyond its statement; `Model.unbiased_dev`, `Model.sigRhoHat_self`, `bs_balance`;
`linMse_damped_le`. Example §10 and all remarks not checked.

## Statements added after the Opus pass (AI, Claude Sonnet, 2026-12-14)
Covers what the 2026-12-13 Opus review above could not see: the Lean declarations added in commits
`4dd0783..21a63e0` and Corollary 9.3 (Finding 113, `4648063`). Method: the article's wording read next to the
Lean statement (signature, hypotheses, docstring), same as above. Default chat: **not built** (no `lake`);
existence checked by `grep` (all are `theorem`, no `sorry` in the two files). Not checked by the owner, not
a proof check. No contradiction found; the differences are listed.

- **Thm 5.5, lower bound `c_j ≥ b_j`** (`Core.bestZ_mul_one_sub_nonneg`, `Core/Core.lean:224`): same.
  Lean states `0 ≤ z_j(1 − b_j)` (for `c_j = b_j + z_j(1 − b_j)`), hypotheses `K ≻ 0`, `0 ≤ τ²`,
  `K_jj = τ² + v_j` (weaker than the article's `τ² > 0`). At `b = e_j` it reads `0 ≤ 0`, consistent with
  the convention `c_j = 1`. Not stated: the sentence "in the model `K ⪰ τ²I`, so `b_j ≤ c_j ≤ b_j + 1`"
  (`Model.Kw_sub_posSemidef` gives `K ⪰ τ²I`; `τ²/λ_min ≤ 1` is arithmetic). The upper bound is
  `Core.abs_bestZ_mul_one_sub_le_eigenvalues`, unchanged.
- **Prop 4.8(c), two cohorts, factor `1/(1 − r²)`** (`Core.linMse_ignoreCorr_le_two_cohorts`, `Core/Core.lean:1847`):
  same consequence, stated directly: `(1 − r²)·mse(ignoring correlation) ≤ mse(BLUP)`, i.e. the first is at
  most `1/(1 − r²)` times the second, for `V` Hermitian with `V₀₁² ≤ r² v₀ v₁` and `0 ≤ r < 1`. Differences:
  (a) Lean takes `r` as a bound on `|corr|`; the article's `r = C₁₂` is covered with `|r|`; (b) the article says
  "the factor in (a) is *exactly* `1/(1 − r²)`": that is the arithmetic `(λ_max+λ_min)²/(4λ_minλ_max)` with
  eigenvalues `1 ± |r|` of the `2×2` correlation matrix, not a declaration; Lean does not state (a) for `J = 2`
  through the eigenvalue form. No tightness claim is in Lean.
- **Prop 5.7, last sentence** (`BlendMoments.errVar_lt_errVar_clipZ_of_one_lt`, `_of_lt_zero`, `Core/Blend.lean:145,155`):
  same. For `0 < gap`, `1 < z < 2z* − 1` gives `errVar z < errVar (clipZ z)`; symmetric for `z* < 0`,
  `2z* < z < 0`. The case `z_j > 1` is implied by the hypotheses. Stated on the six-moment record, so `g_j > 0`
  comes from `Core.gap_eq_zero_iff`, `Core.gap_nonneg` as for the rest of Prop 5.7.
- **Prop 9.2(ii), BF shrinks twice** (`Benktander.bestZ_sub_bfObsWeight`, `_pos_iff`, `errVar_bfObsWeight`,
  `Reserving/Benktander.lean:275–292`): same formulas (the identity, "positive iff `pv < (2 − p)τ²`" for `p < 1`,
  excess `(difference)²(τ² + v)`). It is a statement about numbers: `levelPrior τ² v` encodes `Û = μ_j + e`,
  `e ⟂ μ_j`, `Var μ_j = τ²`, `Var e = v`, `μ` known. Not in Lean: the modelling step that entering
  `Û^BF` with independent noise `V_BF` puts weight `p τ²/(τ² + V_BF)` on `Û` is the *definition* `bfObsWeight`
  (the algebra "a blend of `Û^BF` and `μ` with factor `z̃` is a blend of `Û` and `μ` with factor `p z̃`" is in the
  article's proof only). `V_BF` is `vBF`, tied to `Var(Û^BF − μ_j)` by `var_bf_sub_level` (Prop 9.2(i)).
- **Cor 9.3** (`UltimatesPricing.blup_trueRatio_eq_bf`, `predMse_trueRatio_bf`, `blup_level_eq_update`,
  `blup_trueRatio_eq_mack`, `predMse_bf_sub_blup`, `Reserving/UltimateBF.lean:115–222`): same content, more
  general: any `G ⪰ 0` for the covariance of the year levels and any injective design `N` (the article's single
  common mean is `N = 1`); claims scale (`reported` is claims so far over `w_s`, which is `p_s Û_s` after the
  recode in Appendix A); predictors `reported + (1 − p_s)d` for *every* `d`, not only `Σd = 1`. Differences:
  (a) the article defines `a` as the best unbiased weights from the other rows; Lean takes `a` through
  hypotheses (`a_s = 0`, `Nᵀa = N_s`, first-order condition off `s`), equivalent by uniqueness (the constant-residual lemma, `lem:constant`) but
  that equivalence is not a declaration; (b) (ii)'s displayed form `ZÛ + (1 − Z)(pÛ + (1 − p)m)` is algebra from
  `blup_trueRatio_eq_mack` (`reported + (1 − p)(m + Z(Û − m))`), not stated; (c) `V` is `predMse` of `a` on the
  ratios (`ratioCov`), as in the article; (d) Lean assumes every year has a cell (`hcell`), `w, s², y > 0`.

Still not covered after this pass: the proofs line by line, the owner's hand check of any statement.

## Proposal: back-translation pass (Sonnet draft, 2026-12-19; for the owner to accept or drop)
Source: `studies/literature.md` §10bx. Not run yet; nothing below changes a row's status.
- **Why.** The Opus review above reads the article *next to* the Lean, so it sees what the article says and tends to
  read the Lean as agreeing. 2026 work (Beyond Compilation, Khaitan et al.) measures exactly that blind spot: compiling
  is not faithful, and a judge that sees the source is lenient on added hypotheses and changed scope.
- **The pass.** Per row of the table: (1) a *translator* gets only the Lean declarations of the row plus the
  definitions they unfold (`K`, `bestZ`, `blupWeight`, ...), docstrings and equation numbers stripped, and writes the
  claim in plain actuarial language with explicit lines `HYPOTHESES`, `CONCLUSION`, `QUANTIFIERS`, `TYPES`. (2) A second
  chat, which sees the article's wording, lists every difference between the two texts. Different chats, so the
  translator cannot copy the article. Output per row: a few lines appended under "Notes per result" as
  "BT: same" or "BT: differs (what)". A new column `BT` in the table (`-` / `same` / `differs`).
- **Calibrate first, once.** The 14 Opus notes already name real differences (row 1: Lean fixes `a_jt`; row 8, 13, 14).
  Run the pass on those rows and count how many it rediscovers; also seed 5 errors (drop `K ≻ 0`, flip `≤`, swap
  `∀ ∃`, `ℝ → ℚ`, weaken `τ² > 0` to `≥ 0`) and count detections. If it finds fewer than the Opus review, it is a
  second opinion, not a replacement. Literature rates (58.9% for back-translation vs 89.6% for proof-backed probes on one
  self-made benchmark) say expect misses on type coercions and vacuity.
- **What it cannot see, so keep apart.** Vacuous or unsatisfiable hypotheses: pair each row with one instance (the two-cohort
  numbers of article Example §10 or a `Fin 2` case) that satisfies every hypothesis, a *lean* chat job. Consequence checks
  (our known special cases `Core.b_of_diag`, `Core.b_eq_of_equalCov` follow from the general row) are the proof-backed
  complement and also belong in lean.
- **Refactor guard (later).** After a refactor that renames or regeneralizes a theorem, store the elaborated pre-refactor
  statement and check the new form against it (ProofPatch's fingerprint idea; SemantEq for equivalence); fits "claim frozen,
  Lean form free" in `CLAUDE.md`. Needs a lean chat; not proposed for now.
- **Cost.** Default environment (reading `.lean` by `grep`, no build), Sonnet for translation, Opus only for the
  differences it flags. About one chat per 4 to 5 rows.
