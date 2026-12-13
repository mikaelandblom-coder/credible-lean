# Owner's statement check of the journal article (PLAN step 7)

Source: `paper/reviews/2026-12-13-chatgpt-review.md` C and D. For each numbered result
the owner reads the article's wording next to the Lean statement(s) named in Appendix A
of `article.tex` and says whether they say the same thing. Lean checks the proof; this
checks the statement. Started 2026-12-13 (Default chat, Lean files read, not built).

Status: `-` not yet shown, `shown` walked through, awaiting owner, `ok` owner says
same, `differs` logged in `FINDINGS.md`, `skipped` owner chose not to check.

| # | Result (article) | Lean (Appendix A) | Status |
|---|------------------|-------------------|--------|
| 1 | Prop 2.1 `K = L+N`, `K ≻ 0` | `Model.K_apply`, `Model.K_posDef`, `Moments.cov_cohortEst` | shown |
| 2 | Lemma 3.1 inverse-variance weights | `invVarWeight_optimal` | - |
| 3 | Thm 3.2 GLS weights | `glsWeight_optimal`, `mulVec_glsWeight` | - |
| 4 | Lemma 4.1 vertex form | `BlendMoments.errVar_eq` | - |
| 5 | Thm 4.2 best factor | `Core.bestZ_eq` | - |
| 6 | Cor 4.3 special cases; Prop 4.x converse | `Core.b_of_diag`, `Core.b_eq_of_equalCov`, `Core.equalCov_of_b_eq_z` | - |
| 7 | Lemma BLUP; Prop cost of ignoring correlation | `Core.blupWeight_optimal`, `Core.linMse_blupWeight_working_le` | - |
| 8 | Thm two cohorts; Prop smooth blend | `TwoCohorts.*` | - |
| 9 | Thm own-data weight (`c_j`); Prop clipping | `Core.abs_bestZ_mul_one_sub_le_eigenvalues`, `BlendMoments.errVar_clipZ_le` | - |
| 10 | Lemma constant residual; Thm price of the blend; Cor; Prop three-term | `Core.errVar_eq_blupWeight_add`, `Core.exists_blendWeight_eq_blupWeight_iff`, `Core.blupWeight_diag_add_rankOne` | - |
| 11 | Thm balance; Cor | `Core.balanced_iff`, `Core.balanced_iff_of_diag` | - |
| 12 | Thm best correction; Cor shift; Thm shift vs price | `Core.bestCorrection_optimal`, `Core.commonShift_le_add_blendPrice` | - |
| 13 | Thm unbiased estimators; Prop damping | `Unequal.KHat_unbiasedMean`, `Unequal.dampedK_posDef` | - |
| 14 | §9 immature years: CL, BF, pooled pattern | `Core.predMse_aggregate_eq_blup_add`, `Benktander.cov_bfErr_level`, `Factor.cov_mul_mul_inSample_sameYear` | - |

Not checked by hand regardless: proofs line by line; the example's numbers beyond the
recomputation; remarks.

## Notes per result

### 1. Prop 2.1 (shown 2026-12-13)
- Article: model (M1)–(M3) with any weights `a_jt`, `Σ_t a_jt = 1`; `K_ij = σ²_ij ρ_ij + τ²δ_ij`; `K ≻ 0` if `ρ ⪰ 0`; `cov(μ̂_i, μ_j) = τ²δ_ij`.
- Lean: `Model` has `τ² > 0`, `σ_jt > 0`, `ρ_jj = 1`, symmetric `ρ`. `K` is *defined* as `Σ a a K̄` (eq. 16), then `K_apply` gives the entries and `K_posDef` takes `ρ ⪰ 0`. That `K` is the actual covariance of any random variables with these moments is `Moments.cov_cohortEst` (moment layer).
- Differences to flag (not contradictions): (a) Lean fixes `a_jt` to the inverse-variance weights (`Model.a`); the article's proposition allows any weights summing to 1 (the Lean proof does not use the form of `a`, but the stated theorem is for these `a`). (b) `cov(μ̂_i, μ_j) = τ²δ_ij` is a field of `Model.moments` and proved as a covariance in the moment layer, not in `K_posDef`.
