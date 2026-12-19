# Definitions audit: which structure fields are assumptions

Read-only audit (2026-12-19, no `.lean` edits). For each model structure: every field
that is an assumption (positivity, nonnegativity, `PosSemidef`), where the thesis
(`thesis/original/main.tex`) has it, and where the thesis treats it as a hypothesis of
one result instead of part of the model.

**Equation numbers.** The thesis labels are given with the number the Lean docstrings use
(`eq:data_model` = (15), `eq:k_matrix` = (16), `eq:sigma_ij` = (18), `eq:K_bar` = (21),
`eq:a_jt` = (23), `eq:b_best` = (25), `eq:s2_cov_var` = (26), `eq:proposed` = (27),
`eq:special_case_1` = (28)). Line numbers refer to `main.tex`.

**Source column.** *thesis* = stated there; *thesis, implicit* = the thesis uses it but
never states it; *extension* = not in the thesis.

## Summary

1. **`ρ ⪰ 0` is not a field of `Model`.** `ρ_self` and `ρ_symm` are fields, but the thesis
   needs `ρ` to be the correlation matrix of unit-variance variables (§2.3), i.e. `⪰ 0`.
   Lean takes it as `hρ : (of M.ρ).PosSemidef` on each result that needs it (27 occurrences
   in 6 files). A `Model` can therefore be built with a `ρ` that is no correlation matrix.
2. **`σ_pos` is a field, but the thesis states `σ²ⱼₜ > 0` as the reason in two results**
   (convexity of `σ²ⱼⱼ`, line 424; `0 < aⱼₜ ≤ 1` for eq. (23), line 541), not in the model
   definition §2.3, which only says "non-random scalars".
3. **`τ2_pos` is not in the thesis.** The thesis asserts "since `K` is a covariance matrix
   it is positive definite" (line 438), which is true only for `⪰ 0`. Lean's `K ≻ 0` needs
   `τ² > 0` and `ρ ⪰ 0` (`Model.K_posDef`). The two-cohort section divides by `τ²`
   (`κⱼ`, §2.7), so `τ² > 0` is used there.
4. **`C_posSemidef` / `Γ_posSemidef` / `q_nonneg` / `p0_nonneg` are extension assumptions**
   (Shock, Factor, Kalman). In `Shock` the estimator layer uses none of the signs
   (`shockCov_eq_linCov`); they matter only for `K ≻ 0` and optimality.
5. **`FreqSev.levelCross` and `cross` have no assumption at all**: no symmetry, no `⪰ 0`.
   `K ≻ 0` is proved only under `Separate` (`K_posDef_of_separate`).
6. **About 170 of about 530 theorems in `Core/` take a `PosDef` hypothesis** (section "Core"
   below); the rest need only `0 < gap` or algebraic facts.

## `Model` (`Models/Data.lean`; `Unequal` extends it)

| field | assumption | source | note |
|---|---|---|---|
| `τ2_pos : 0 < τ2` | positivity | thesis, implicit | (15) only says `τ` is a non-random scalar. Needed by `Kw_posDef`/`K_posDef`. See summary 3. |
| `σ_pos : ∀ j t, 0 < σ j t` | positivity | thesis §2.4 line 424, §2.5 line 541 | **Flag: hypothesis of single results in the thesis** (convexity, eq. (23), `0 < a ≤ 1`). Used by `Unequal.a`, `sum_a`, `a_optimal`. |
| `ρ_self : ρ j j = 1` | definition | thesis §2.3 line 356 ("by definition `ρⱼⱼ = 1`") | |
| `ρ_symm : ρ i j = ρ j i` | symmetry | thesis, implicit | `cov(εᵢₜ,εⱼₜ) = cov(εⱼₜ,εᵢₜ)`. |
| *(missing)* `(of ρ).PosSemidef` | `⪰ 0` | thesis, implicit | Hypothesis `hρ` on `Model.K_posDef`, `Kw_posDef`, `errCovW_posSemidef`, `Unequal.K_posDef_of_posSemidef`, `dampedK_posDef`. The thesis only needs it for `ρ` in its simulation, line 1027 (`ρ ≥ -1/(J-1)` for equicorrelation). `|ρ| ≤ 1` follows from `⪰ 0` with `ρ_self`. |

`Unequal` adds one field:

| field | assumption | source | note |
|---|---|---|---|
| `obs_nonempty : ∀ j, (obs j).Nonempty` | non-empty | extension | The thesis has `Tⱼ = T`, `T ≥ 1` (implicit). `Model.K_posDef` takes `[Nonempty T]` instead (`Model.nonempty_of_posDef` shows it is needed). |

## `Shock` (`Models/Shock.lean`, extension, Finding 23)

| field | assumption | source | note |
|---|---|---|---|
| `τ2_pos` | positivity | thesis, implicit (as above) | **Stronger than needed here**: `noise = C + diag(s²/w)` is already `≻ 0`, so `τ² ≥ 0` would give `K ≻ 0` (`Shock.K_posDef`). Not tried in Lean. |
| `C_posSemidef` | `⪰ 0` | extension | Replaces the thesis's `σᵢₜσⱼₜρᵢⱼ` between cohorts (§2.3), which shrinks with volume. Unused by the estimator layer. |
| `s2_pos : 0 < s2 j` | positivity | thesis §2.8 line 833, implicit (`σⱼ²` in `σ²ⱼₜ = σⱼ²/wⱼₜ`) | The thesis never states `σⱼ² > 0`; see `σ_pos` above. |
| `w_pos : 0 < w j t` | positivity | thesis, implicit | `wⱼₜ` is "known" (lines 833–838); positivity never stated. Together with `s2_pos` it gives the thesis's `σⱼₜ² > 0`. |

## `Factor` (`Models/Factor.lean`, extension, `notes/card-data.md` Step 3)

Same four assumptions as `Shock` (`toShock` forgets the rest), plus:

| field | assumption | source | note |
|---|---|---|---|
| `Γ_posSemidef` | `⪰ 0` | extension | Autocovariance of the common factor. `load` has no assumption. |

`τ2_pos` is used only as `0 ≤ τ²` (`levelPart_posSemidef`); `K ≻ 0` comes from
`s2_pos`, `w_pos` (positive diagonal) plus three `⪰ 0` parts (`KL_posDef`). It also needs
`hc : Function.Injective c` for the observed cells (a theorem hypothesis, not a field).

## `Kalman` (`Models/Kalman.lean`, extension, review lead L3)

| field | assumption | source | note |
|---|---|---|---|
| `q_nonneg : 0 ≤ q t` | nonnegativity | extension | Innovation variance. |
| `p0_nonneg : 0 ≤ p0` | nonnegativity | extension | |
| `r_pos : 0 < r t` | positivity | extension | Noise variance `s²/wₜ`. Gives `K ≻ 0` (`Kalman.K_posDef`, no extra hypothesis). |

`φ` has no assumption. `weight_nonneg` takes `φ ≥ 0` as a theorem hypothesis, which is the
right place for it (Finding 25).

## `FreqSev` (`Models/FreqSev.lean`, extension, `notes/card-data.md` Step 6)

| field | assumption | source | note |
|---|---|---|---|
| `comp : P → Factor J T` | inherits the five `Factor` assumptions per component | extension | |
| `levelCross`, `cross` | **none** | extension | **Flag**: no symmetry (`levelCross p q` vs `q p`), no `⪰ 0`. I found no such hypothesis in the file. `K_posDef_of_separate` needs `Separate` (a `Prop` definition: all cross terms are `0`), so joint `K ≻ 0` with cross-component covariance is not covered. |

## `LevelNoisePortfolio` (`HigherMoments/VarianceBlend.lean:747`, extension, Finding 69)

A pack of probabilistic hypotheses, not a covariance table.

| field | assumption | source | note |
|---|---|---|---|
| `nonempty` | non-empty years | thesis, implicit | |
| `w_pos` | positivity | thesis, implicit | |
| `L_mean : E[Lⱼ] = μ` | first moment | thesis (15) | |
| `cov_L : cov(Lᵢ,Lⱼ) = δᵢⱼ τ2` | uncorrelated levels, variance `τ²` | thesis (15) | `τ2` is a plain parameter with no sign field (`τ² ≥ 0` follows from `cov_L`). |
| `cond1`, `cond2` | `E[e|m] = 0`, `E[eₜeₛ|m] = δₜₛ Sⱼ/wⱼₜ` | extension | Level-dependent noise `Sⱼ` (random), where the thesis has fixed `σⱼₜ`. `Sⱼ ≥ 0` follows from `cond2`. |
| `cond_cross` | `E[eᵢₜeⱼₛ|m] = 0`, `i ≠ j` | thesis special case (28) | This is `ρᵢⱼ = δᵢⱼ`, the Bühlmann–Straub corner. The thesis's point is `ρ ≠ δ`. |
| `hm`, `L_meas`, `L_memLp`, `e_memLp` | measurability, `L²` | extension (moment layer) | Technical. |

The single-class results above it (`section LevelNoise`, line 567) state the same
hypotheses as theorem arguments, not as a structure; not audited line by line.

## Core: theorems that take `K.PosDef` explicitly

Counted by script (`Core/*.lean`, theorem or lemma whose signature, up to `:=`, has a
`(h… : … PosDef …)` binder). It includes `Φ.PosDef`, `D.PosDef`, `M.cellCov.PosDef`
versions; the count is approximate.

| file | with `PosDef` hypothesis / all |
|---|---|
| `Core.lean` | 56 / 117 |
| `CoreVector.lean` | 49 / 76 |
| `Blup.lean` | 28 / 45 (+1 with `PosSemidef` only) |
| `Weights.lean` | 7 / 17 |
| `Henderson.lean` | 7 / 9 |
| `TariffBlend.lean` | 6 / 20 |
| `BalanceShift.lean` | 4 / 5 |
| `CohortMeans.lean` | 4 / 14 |
| `BlupUpdate.lean` | 3 / 9 |
| `NonnegWeights.lean` | 2 / 9 |
| `BalanceCost.lean`, `FactorRelativity.lean`, `TwoCohorts.lean` | 1 each |
| other 11 files | 0 |

The four entry points in the README:

* `glsWeight_optimal` (`Weights.lean:163`): `hK : K.PosDef`.
* `Core.bestZ_eq` (`Core.lean:81`): `hK : K.PosDef`.
* `Core.blup_optimal` (`Blup.lean:134`): `hK : K.PosDef`, plus `X` injective.
* `BlendMoments.bestZ_optimal` (`Blend.lean:74`): **no** `K.PosDef`; it takes `0 < m.gap`.

Where the hypothesis comes from, per model: `Model.K_posDef` (`τ² > 0`, `ρ ⪰ 0`,
`Nonempty T`), `Shock.K_posDef` (cohort weights sum to one), `Factor.K_posDef`
(`Injective c`), `Kalman.K_posDef` (none), `FreqSev.K_posDef_of_separate` (`Separate`,
weights sum to one).

## Open points (no action taken)

* Make `ρ ⪰ 0` a field or a bundled predicate on `Model`, instead of 27 repeated `hρ`
  (rule of three is met). It would not change any claim; it would change how `Model` is
  built. For the owner to decide.
* `Shock.τ2_pos` could be `0 ≤ τ2`: a statement weakening, to be tried in a Lean chat
  (the claim stays as strong; the Finding numbers are unaffected).
* `FreqSev`: decide whether `levelCross`/`cross` need symmetry and `⪰ 0` as fields, or
  `Separate`-like hypotheses on the theorems (a `K ≻ 0` result with cross covariance is
  missing).
