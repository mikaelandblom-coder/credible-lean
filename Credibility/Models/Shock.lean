import Credibility.Core.Core
import Credibility.Core.TwoCohorts
import Credibility.Fitting.Expectation
/-!
# Shock plus process noise (extension, Finding 23)

The thesis takes `cov(μᵢₜ, μⱼₜ) = σᵢₜσⱼₜρᵢⱼ` with `ρᵢⱼ` fixed over periods and, in §2.8,
`σⱼₜ² = σⱼ²/wⱼₜ`: the covariance between cohorts then shrinks with volume. A period shock
(travel demand, thesis §2.2) does not. Here each period has a shock with covariance `C ⪰ 0`
across cohorts and, on top of it, process noise `sⱼ²/wⱼₜ` that does shrink with volume:

`cov(μᵢₜ, μⱼₛ) = δₜₛ(Cᵢⱼ + δᵢⱼ sᵢ²/wᵢₜ) + τ²δᵢⱼ`  (`obsCov`).

One shock with loadings `λⱼ` is `C = λλᵀ` (`posSemidef_loadings`).

* For any cohort weights `aⱼₜ` summing to one, `μ̂ⱼ = Σₜ aⱼₜμⱼₜ` has covariance
  `Kᵢⱼ = (Σₜ aᵢₜaⱼₜ)Cᵢⱼ + δᵢⱼ(sᵢ²Σₜ aᵢₜ²/wᵢₜ + τ²)` (`K_apply`), and `K ≻ 0` (`K_posDef`).
  The Core results (GLS weights, `bestZ`) then apply as they stand (`bestZ_eq`).
* Estimation (§2.8): within-cohort residuals `rⱼₜ = μⱼₜ - μ̂ⱼ` remove `τ²` and the mean.
  Same-period cross products give `Cᵢⱼ` for `i ≠ j` (`crossHat_unbiasedMean`). On the diagonal
  `E rⱼₜ² = dⱼⱼₜCⱼⱼ + hⱼₜsⱼ²` mixes the shock and the process noise; two weightings of
  the squared residuals separate them when a 2×2 determinant is nonzero
  (`CdiagHat_unbiasedMean`, `s2Hat_unbiasedMean`). With a constant volume no estimator can
  separate them (`not_unbiased_s2_of_const`): `sⱼ²` is identified only through volume
  variation. With exposure weights, weightings `1` and `w`, `|T| ≥ 3` and varying volumes
  suffice: the determinant is negative (`det_expo_neg`).
* Between cohorts: for portfolio weights `x` summing to one,
  `E Σⱼ xⱼ(μ̂ⱼ - Σᵢ xᵢμ̂ᵢ)² = τ²(1 - Σⱼ xⱼ²) + Σⱼ xⱼΣⱼⱼ - xᵀΣx` (`between_unbiasedMean`). With
  any entrywise unbiased `Σ̂` (from `Ĉ`, `ŝ²`: `errCovHat_unbiasedMean`) this gives an unbiased
  `τ̂²` (`tauHat_unbiasedMean`) and `K̂ = Σ̂ + τ̂²I` (`KHat_unbiasedMean`). `K̂` needs only `Σⱼⱼ`,
  which one weighting gives (`errVar_unbiasedMean`), also at a constant volume
  (`errVar_unbiasedMean_of_const`); one common shock covariance is pooled over the pairs by
  `pooledShock_unbiasedMean`.
* **As `Core.UnbiasedMean`** (`notes/unification.md` §3 U1, part D). The covariance is linear in
  `(C, s², τ²)` once `w` is known (`shockCov_eq_linCov`) and the mean is one number (`oneMean`),
  so every estimator above is a quadratic form unbiased in the Core's sense, for *every* real
  `(C, s², τ²)` (no `C ⪰ 0`, no signs): `unbiasedMean_res`, `crossHat_unbiasedMean`,
  `sqSum_unbiasedMean`, `CdiagHat_unbiasedMean`, `s2Hat_unbiasedMean`, `CHat_unbiasedMean`,
  `unbiasedMean_contrast`, `between_unbiasedMean`, `errCovHat_unbiasedMean`, `errVar_unbiasedMean`,
  `errVar_unbiasedMean_of_const`, `pooledShock_unbiasedMean`,
  `tauHat_unbiasedMean`, `KHat_unbiasedMean`, and that is their only statement: the model `M` is the
  case `(M.C, M.s2, M.τ2)` (`cov_eq`). None is a non-form; the one negative
  result, `not_unbiased_s2_of_const`, is about no unbiased form at all (the table is not
  identifiable), not about an estimator of another shape.
-/

open Finset Matrix

namespace Credibility

/-- One shock with loadings `λⱼ`: `C = λλᵀ ⪰ 0`. -/
theorem posSemidef_loadings {J : Type*} [Fintype J] (l : J → ℝ) :
    (vecMulVec l l).PosSemidef := by
  simpa using posSemidef_vecMulVec_self_star l

/-- The volume identity behind `Shock.det_expo_neg`. With `W = Σₜwₜ`, `Q = Σₜwₜ²`,
`R = Σₜ1/wₜ` and `n = |T|`,
`2((W² - Q)(WR - n²) - 2(n-1)(nQ - W²)) = Σᵢₖ (wᵢ-wₖ)²/(wᵢwₖ)·((W - wᵢ - wₖ)² + (Q - wᵢ² - wₖ²))`. -/
theorem two_mul_detGap_eq {T : Type*} [Fintype T] (w : T → ℝ) (hw : ∀ t, 0 < w t) :
    2 * (((∑ t, w t) ^ 2 - ∑ t, w t ^ 2) * ((∑ t, w t) * ∑ t, (w t)⁻¹ - (Fintype.card T : ℝ) ^ 2)
      - 2 * ((Fintype.card T : ℝ) - 1) * (Fintype.card T * ∑ t, w t ^ 2 - (∑ t, w t) ^ 2))
      = ∑ i, ∑ k, (w i - w k) ^ 2 / (w i * w k)
          * ((∑ t, w t - w i - w k) ^ 2 + (∑ t, w t ^ 2 - w i ^ 2 - w k ^ 2)) := by
  set W := ∑ t, w t
  set Q := ∑ t, w t ^ 2
  set R := ∑ t, (w t)⁻¹
  have hpt : ∀ i k, (w i - w k) ^ 2 / (w i * w k) * ((W - w i - w k) ^ 2 + (Q - w i ^ 2 - w k ^ 2))
      = (W ^ 2 + Q) * (w i * (w k)⁻¹) + (W ^ 2 + Q) * (w k * (w i)⁻¹) - 2 * (W ^ 2 + Q)
        - 2 * W * (w i ^ 2 * (w k)⁻¹) - 2 * W * (w k ^ 2 * (w i)⁻¹) + 2 * W * w i + 2 * W * w k
        + 2 * w i ^ 2 + 2 * w k ^ 2 - 4 * (w i * w k) := fun i k => by
    have := (hw i).ne'; have := (hw k).ne'
    field_simp; ring
  simp only [hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
    nsmul_eq_mul]
  simp only [← sum_mul, ← mul_sum]
  rw [show ∑ i, w i = W from rfl, show ∑ i, w i ^ 2 = Q from rfl, show ∑ i, (w i)⁻¹ = R from rfl]
  ring

/-- The right side of `two_mul_detGap_eq` is positive once there are three periods and the
volumes vary: every term is `≥ 0`, and for `wₜ ≠ wₜ'` a third period makes
`Q - wₜ² - wₜ'² > 0`. -/
theorem detGap_pos {T : Type*} [Fintype T] [DecidableEq T] (w : T → ℝ) (hw : ∀ t, 0 < w t)
    (hT : 3 ≤ Fintype.card T) {t t' : T} (htt : w t ≠ w t') :
    0 < ((∑ t, w t) ^ 2 - ∑ t, w t ^ 2) * ((∑ t, w t) * ∑ t, (w t)⁻¹ - (Fintype.card T : ℝ) ^ 2)
      - 2 * ((Fintype.card T : ℝ) - 1) * (Fintype.card T * ∑ t, w t ^ 2 - (∑ t, w t) ^ 2) := by
  refine pos_of_mul_pos_right (a := 2) ?_ zero_le_two
  rw [two_mul_detGap_eq w hw]
  -- `Σₜ wₜ² ≥ wᵢ² + wₖ²` for `i ≠ k`, strictly when a third index exists.
  have hpair : ∀ i k, i ≠ k → ∑ s ∈ {i, k}, w s ^ 2 = w i ^ 2 + w k ^ 2 :=
    fun i k h => sum_pair h
  have hQ : ∀ i k, i ≠ k → 0 ≤ ∑ s, w s ^ 2 - w i ^ 2 - w k ^ 2 := fun i k h => by
    have := sum_le_sum_of_subset_of_nonneg (f := fun s => w s ^ 2) (subset_univ {i, k})
      fun s _ _ => sq_nonneg (w s)
    rw [hpair i k h] at this; linarith
  have hD : ∀ i k, 0 ≤ (w i - w k) ^ 2 / (w i * w k) :=
    fun i k => div_nonneg (sq_nonneg _) (mul_pos (hw i) (hw k)).le
  have hterm : ∀ i k, 0 ≤ (w i - w k) ^ 2 / (w i * w k)
      * ((∑ t, w t - w i - w k) ^ 2 + (∑ t, w t ^ 2 - w i ^ 2 - w k ^ 2)) := fun i k => by
    by_cases h : i = k
    · subst h; simp
    · exact mul_nonneg (hD i k) (add_nonneg (sq_nonneg _) (hQ i k h))
  have hne : t ≠ t' := fun h => htt (h ▸ rfl)
  obtain ⟨m, -, hm⟩ := exists_mem_notMem_of_card_lt_card (s := {t, t'}) (t := univ)
    (by rw [card_univ, card_pair hne]; exact lt_of_lt_of_le (by norm_num) hT)
  have hQs : 0 < ∑ s, w s ^ 2 - w t ^ 2 - w t' ^ 2 := by
    have := sum_lt_sum_of_subset (f := fun s => w s ^ 2) (subset_univ {t, t'})
      (mem_univ m) hm (pow_pos (hw m) 2) fun s _ _ => sq_nonneg (w s)
    rw [hpair t t' hne] at this; linarith
  refine sum_pos' (fun i _ => sum_nonneg fun k _ => hterm i k) ⟨t, mem_univ _, ?_⟩
  refine sum_pos' (fun k _ => hterm t k) ⟨t', mem_univ _, ?_⟩
  exact mul_pos (div_pos ((pow_pos (abs_pos.mpr (sub_ne_zero.mpr htt)) 2).trans_eq (sq_abs _)) (mul_pos (hw t) (hw t')))
    (add_pos_of_nonneg_of_pos (sq_nonneg _) hQs)

/-- Shock plus process noise: per period a shock with covariance `C ⪰ 0` across cohorts,
process noise `sⱼ²/wⱼₜ` shrinking with the volume `wⱼₜ`, and cohort levels with
variance `τ²`. Distribution-free: only these second moments are assumed. -/
structure Shock (J T : Type*) where
  /-- Heterogeneity between cohorts. -/
  τ2 : ℝ
  /-- Covariance of the period shock across cohorts. -/
  C : Matrix J J ℝ
  /-- Process noise per unit of volume. -/
  s2 : J → ℝ
  /-- Volume of cohort `j` in period `t`. -/
  w : J → T → ℝ
  τ2_pos : 0 < τ2
  C_posSemidef : C.PosSemidef
  s2_pos : ∀ j, 0 < s2 j
  w_pos : ∀ j t, 0 < w j t

namespace Shock

variable {J T : Type*} [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T]
variable (M : Shock J T)

omit [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T] in
lemma C_symm (i j : J) : M.C j i = M.C i j := by
  simpa using M.C_posSemidef.1.apply i j

/-- `cov(μᵢₜ, μⱼₛ) = δₜₛ(Cᵢⱼ + δᵢⱼ sᵢ²/wᵢₜ) + τ²δᵢⱼ`. -/
noncomputable def obsCov (i j : J) (t s : T) : ℝ :=
  (if t = s then M.C i j + (if i = j then M.s2 i / M.w i t else 0) else 0)
    + M.τ2 * (if i = j then 1 else 0)

/-- The covariance table of the data, indexed by cells `p = (j, t)`. -/
noncomputable def cov (p q : J × T) : ℝ := M.obsCov p.1 q.1 p.2 q.2

omit [Fintype J] [Fintype T] in
lemma cov_symm (p q : J × T) : M.cov q p = M.cov p q := by
  simp only [cov, obsCov, M.C_symm q.1 p.1, eq_comm (a := q.2), eq_comm (a := q.1)]
  split_ifs <;> simp_all

end Shock

/-! ### The estimators as `Core.UnbiasedMean` (U1, part D)

Every estimator below is a quadratic form in the data `X : J × T → ℝ` with mean `Xₚ ≡ μ`
(the design `oneMean`, one column of ones) and a covariance table that is **linear in the
parameters** `(C, s², τ²)` once the volumes `w` are known: `shockCov_eq_linCov`. So each is a
`Core.UnbiasedMean (shockCov w C s² τ²) oneMean f θ` on its own index `J × T`, and the
statement holds for *every* real `(C, s², τ²)`: the signs and `C ⪰ 0` of the `Shock`
structure are never used (the `Shock` theorems are the case `(M.C, M.s2, M.τ2)`, `M.cov_eq`).
The volumes enter only through `M.w`: `M` below stands for the volumes (and `M.h`, `M.hSum`,
`M.det`). The proofs use the Core tools `unbiasedMean_mul`, `UnbiasedMean.{congr, add,
const_mul, sum}`. -/

/-- The covariance table of the data for any parameters: the covariance
`δₜₛ(Cᵢⱼ + δᵢⱼ sᵢ²/wᵢₜ) + τ²δᵢⱼ` of `μᵢₜ, μⱼₛ` (`Shock.obsCov` is the case of a `Shock`). -/
noncomputable def shockCov {J T : Type*} [DecidableEq J] [DecidableEq T] (w : J → T → ℝ)
    (C : Matrix J J ℝ) (s2 : J → ℝ) (τ2 : ℝ) (p q : J × T) : ℝ :=
  (if p.2 = q.2 then C p.1 q.1 + (if p.1 = q.1 then s2 p.1 / w p.1 p.2 else 0) else 0)
    + τ2 * (if p.1 = q.1 then 1 else 0)

/-- The volume tables of `shockCov`: the covariance is `Σₗ θₗVₗ` for the parameters
`θ = (Cᵢⱼ, sₖ², τ²)`, `L = (J × J) ⊕ (J ⊕ Unit)`. -/
noncomputable def shockV {J T : Type*} [DecidableEq J] [DecidableEq T] (w : J → T → ℝ) :
    (J × J) ⊕ (J ⊕ Unit) → Matrix (J × T) (J × T) ℝ
  | .inl (i, j) => Matrix.of fun p q => if p.2 = q.2 ∧ p.1 = i ∧ q.1 = j then 1 else 0
  | .inr (.inl k) => Matrix.of fun p q =>
      if p.2 = q.2 ∧ p.1 = k ∧ q.1 = k then 1 / w k p.2 else 0
  | .inr (.inr _) => Matrix.of fun p q => if p.1 = q.1 then 1 else 0

/-- The parameters `θₗ`: the entries of `C`, the `sₖ²`, and `τ²`. -/
def shockParam {J : Type*} (C : Matrix J J ℝ) (s2 : J → ℝ) (τ2 : ℝ) : (J × J) ⊕ (J ⊕ Unit) → ℝ
  | .inl (i, j) => C i j
  | .inr (.inl k) => s2 k
  | .inr (.inr _) => τ2

/-- **The covariance is linear in the parameters**: `shockCov = Σₗ θₗVₗ` (`Core.linCov`), the form
`Core.UnbiasedMean` and `Core.henderson_unbiased` are about. -/
theorem shockCov_eq_linCov {J T : Type*} [Fintype J] [DecidableEq J] [DecidableEq T]
    (w : J → T → ℝ) (C : Matrix J J ℝ) (s2 : J → ℝ) (τ2 : ℝ) :
    shockCov w C s2 τ2 = Core.linCov (shockV w) (shockParam C s2 τ2) := by
  funext p q
  simp only [Core.linCov, Fintype.sum_sum_type, Fintype.sum_prod_type, shockV, shockParam,
    Matrix.of_apply, shockCov]
  obtain ⟨j, t⟩ := p
  obtain ⟨i, s⟩ := q
  by_cases hts : t = s <;> by_cases hji : j = i
  · subst hts hji; simp [div_eq_mul_inv, ite_and]; ring
  · subst hts; simp [hji, div_eq_mul_inv, ite_and, eq_comm]
  · subst hji; simp [hts]
  · simp [hts, hji]

namespace Shock

variable {J T : Type*} [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T]
variable (M : Shock J T)

omit [Fintype J] [Fintype T] in
/-- The covariance table of a `Shock` is `shockCov` at its parameters. -/
theorem cov_eq : M.cov = shockCov M.w M.C M.s2 M.τ2 := rfl

/-- The period-`t` noise covariance `C + diag(sⱼ²/wⱼₜ)`: shock plus process noise. -/
noncomputable def noise (t : T) : Matrix J J ℝ := M.C + diagonal fun j => M.s2 j / M.w j t

omit [Fintype J] [Fintype T] [DecidableEq T] in
lemma noise_apply (t : T) (i j : J) :
    M.noise t i j = M.C i j + (if i = j then M.s2 i / M.w i t else 0) := by
  by_cases h : i = j <;> simp [noise, h]

omit [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T] in
lemma noise_posSemidef [DecidableEq J] [Fintype J] (t : T) : (M.noise t).PosSemidef :=
  M.C_posSemidef.add (PosSemidef.diagonal fun j => (div_pos (M.s2_pos j) (M.w_pos j t)).le)

variable (a : J → T → ℝ)

/-- `Kᵢⱼ = cov(μ̂ᵢ, μ̂ⱼ)` for `μ̂ⱼ = Σₜ aⱼₜμⱼₜ`. -/
noncomputable def K : Matrix J J ℝ :=
  of fun i j => ∑ t, ∑ s, a i t * a j s * M.obsCov i j t s

/-- The error covariance `Σᵢⱼ = Σₜ aᵢₜaⱼₜ(Cᵢⱼ + δᵢⱼsᵢ²/wᵢₜ)`: `K` without the level variance. -/
noncomputable def errCov : Matrix J J ℝ := of fun i j => ∑ t, a i t * a j t * M.noise t i j

variable {a}

omit [Fintype J] in
/-- `K = Σ + τ²I` when each cohort's weights sum to one. -/
theorem K_eq_errCov (ha : ∀ j, ∑ t, a j t = 1) : M.K a = M.errCov a + M.τ2 • (1 : Matrix J J ℝ) := by
  ext i j
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp only [K, of_apply, obsCov, errCov, of_apply, noise_apply, mul_add, sum_add_distrib, mul_ite,
    mul_zero, sum_ite_eq, mem_univ, ite_true]
  congr 1
  split_ifs with h
  · subst h
    simp only [mul_one, ← sum_mul, ← mul_sum, ha, one_mul]
  · simp

omit [Fintype J] in
/-- `Kᵢⱼ = (Σₜ aᵢₜaⱼₜ)Cᵢⱼ + δᵢⱼ(sᵢ²Σₜ aᵢₜ²/wᵢₜ + τ²)`. -/
theorem K_apply (ha : ∀ j, ∑ t, a j t = 1) (i j : J) :
    M.K a i j = (∑ t, a i t * a j t) * M.C i j
      + (if i = j then M.s2 i * ∑ t, a i t ^ 2 / M.w i t + M.τ2 else 0) := by
  rw [M.K_eq_errCov ha, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp only [errCov, noise_apply, of_apply, mul_add, sum_add_distrib, ← sum_mul]
  split_ifs with h
  · subst h
    rw [mul_sum]
    simp only [mul_one]
    rw [add_assoc]
    congr 2
    exact sum_congr rfl fun t _ => by ring
  · simp

omit [DecidableEq T] in
theorem errCov_posSemidef : (M.errCov a).PosSemidef :=
  posSemidef_weightedSum M.noise M.noise_posSemidef a

/-- `K ≻ 0` for any cohort weights summing to one: `K = Σ + τ²I` with `Σ ⪰ 0`. -/
theorem K_posDef (ha : ∀ j, ∑ t, a j t = 1) : (M.K a).PosDef := by
  rw [M.K_eq_errCov ha, add_comm]
  exact (PosDef.one.smul M.τ2_pos).add_posSemidef M.errCov_posSemidef

/-! ### The blend: Core results for this `K` -/

variable (a) in
/-- The moments entering the blend for cohort `j`: those of `Core` for this `K`, `τ²`
and `vⱼ = Σⱼⱼ = (Σₜ aⱼₜ²)Cⱼⱼ + sⱼ²Σₜ aⱼₜ²/wⱼₜ`. -/
noncomputable def moments (j : J) : BlendMoments :=
  Core.moments (M.K a) M.τ2 (fun j => M.errCov a j j) j

/-- Eqs. (26)/(27) under shock plus process noise: the Core formula for this `K`. -/
theorem bestZ_eq (ha : ∀ j, ∑ t, a j t = 1) (j : J) :
    (M.moments a j).bestZ = (1 - glsWeight (M.K a) j) * M.τ2
      / (M.τ2 + M.errCov a j j - (invTotal (M.K a))⁻¹) :=
  Core.bestZ_eq (M.K_posDef ha) j

/-- Inverse-variance cohort weights (eq. (23)) for the per-cell variance
`σⱼₜ² = Cⱼⱼ + sⱼ²/wⱼₜ`. -/
noncomputable def invVarA (j : J) (t : T) : ℝ :=
  invVarWeight (fun s => M.C j j + M.s2 j / M.w j s) t

omit [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T] in
lemma sigmaSq_pos (j : J) (t : T) : 0 < M.C j j + M.s2 j / M.w j t :=
  add_pos_of_nonneg_of_pos (M.C_posSemidef.diag_nonneg)
    (div_pos (M.s2_pos j) (M.w_pos j t))

omit [Fintype J] [DecidableEq J] [DecidableEq T] in
lemma sum_invVarA [Nonempty T] (j : J) : ∑ t, M.invVarA j t = 1 :=
  sum_invVarWeight _ (M.sigmaSq_pos j)

/-! ### Estimation (§2.8): residuals within each cohort

`Core.UnbiasedMean` for the table `shockCov` (of this model: `cov_eq`). The cohort weights `a` are any
fixed weights summing to one (not estimated), e.g. the exposure weights `wⱼₜ/wⱼ*`. -/

variable (a)

/-- The residual `rⱼₜ = μⱼₜ - μ̂ⱼ`, `μ̂ⱼ = Σₛ aⱼₛμⱼₛ`. -/
def res (X : J × T → ℝ) (j : J) (t : T) : ℝ := X (j, t) - ∑ s, a j s * X (j, s)

/-- The shock coefficient `dᵢⱼₜ = 1 - aᵢₜ - aⱼₜ + Σₛ aᵢₛaⱼₛ` of `E[rᵢₜrⱼₜ]`. -/
def d (i j : J) (t : T) : ℝ := 1 - a i t - a j t + ∑ s, a i s * a j s

/-- The process-noise coefficient `hⱼₜ = (1 - 2aⱼₜ)/wⱼₜ + Σₛ aⱼₛ²/wⱼₛ` of `E[rⱼₜ²]`. -/
noncomputable def h (j : J) (t : T) : ℝ := (1 - 2 * a j t) / M.w j t + ∑ s, a j s ^ 2 / M.w j s

variable {a}

/-- **Same-period residual products, for any parameters** (`Core.UnbiasedMean`):
`E[rᵢₜrⱼₜ] = dᵢⱼₜCᵢⱼ + δᵢⱼ hᵢₜsᵢ²`. The level variance `τ²` and the mean cancel within each
cohort; only the period shock links two cohorts. -/
theorem unbiasedMean_res (ha : ∀ j, ∑ t, a j t = 1) (C : Matrix J J ℝ) (s2 : J → ℝ) (τ2 : ℝ)
    (i j : J) (t : T) :
    Core.UnbiasedMean (shockCov M.w C s2 τ2) (oneMean J T) (fun X => res a X i t * res a X j t)
      (d a i j t * C i j + (if i = j then s2 i * M.h a i t else 0)) := by
  -- Coefficients of `rₖₜ`: `cₖ(t') = δₜₜ' - aₖₜ'` on cohort `k`; the table is
  -- `[t = s](Cᵢⱼ + δᵢⱼsᵢ²/wᵢₜ) + τ²δᵢⱼ`, so `Core.unbiasedMean_res` applies.
  let c : J → T → ℝ := fun k t' => (if t' = t then 1 else 0) - a k t'
  have hc0 : ∑ t', c i t' = 0 := by simp [c, sum_sub_distrib, ha]
  have hlin : ∀ k (X : J × T → ℝ), ∑ s, c k s * X (k, s) = res a X k t := fun k X => by
    simp [c, res, sub_mul, sum_sub_distrib]
  refine (Core.unbiasedMean_res (fun i j t => C i j + (if i = j then s2 i / M.w i t else 0))
    (fun i j => τ2 * (if i = j then 1 else 0)) (fun _ _ => rfl) (d := c j) hc0).congr
    (fun X => by rw [hlin, hlin]) ?_
  have hd : ∑ t', c i t' * c j t' = d a i j t := by
    simp only [c, d, sub_mul, mul_sub, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
      sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
    ring
  have hh : ∑ t', c i t' * c i t' * (s2 i / M.w i t') = s2 i * M.h a i t := by
    simp only [c, h]
    simp only [sub_mul, mul_sub, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
      sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
    rw [mul_add, mul_sum, show ∑ x, a i x * a i x * (s2 i / M.w i x)
      = ∑ x, s2 i * (a i x ^ 2 / M.w i x) from sum_congr rfl fun x _ => by ring]
    ring
  simp only [mul_add, sum_add_distrib]
  rw [← sum_mul, hd]
  congr 1
  split_ifs with hij
  · subst hij; exact hh
  · simp

variable (a) in
/-- `Ĉᵢⱼ = Σₜ rᵢₜrⱼₜ / Σₜ dᵢⱼₜ`, the estimator of the shock covariance for `i ≠ j`. -/
noncomputable def crossHat (X : J × T → ℝ) (i j : J) : ℝ :=
  (∑ t, res a X i t * res a X j t) / ∑ t, d a i j t

/-- `Ĉᵢⱼ` is unbiased for `Cᵢⱼ` (`i ≠ j`) whenever `Σₜ dᵢⱼₜ ≠ 0` (`sum_d_pos`), for any
parameters (`Core.UnbiasedMean`). -/
theorem crossHat_unbiasedMean (ha : ∀ j, ∑ t, a j t = 1) (C : Matrix J J ℝ) (s2 : J → ℝ)
    (τ2 : ℝ) {i j : J} (hij : i ≠ j) (hd : ∑ t, d a i j t ≠ 0) :
    Core.UnbiasedMean (shockCov M.w C s2 τ2) (oneMean J T) (fun X => crossHat a X i j) (C i j) := by
  refine (Core.UnbiasedMean.const_mul (∑ t, d a i j t)⁻¹
    (Core.UnbiasedMean.sum univ fun t _ => M.unbiasedMean_res ha C s2 τ2 i j t)).congr
    (fun X => by rw [crossHat, div_eq_inv_mul]) ?_
  simp only [hij, ite_false, add_zero, ← sum_mul]
  rw [inv_mul_cancel_left₀ hd]

omit [Fintype J] [DecidableEq J] [DecidableEq T] in
/-- `Σₜ dᵢⱼₜ = |T| - 2 + |T|Σₜ aᵢₜaⱼₜ > 0` for positive weights and `|T| ≥ 2`. -/
theorem sum_d_pos (ha : ∀ j, ∑ t, a j t = 1) (hpos : ∀ j t, 0 < a j t)
    (hT : 2 ≤ Fintype.card T) (i j : J) : 0 < ∑ t, d a i j t := by
  have hne : (univ : Finset T).Nonempty := univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega))
  have hg : 0 < ∑ s, a i s * a j s := sum_pos (fun s _ => mul_pos (hpos i s) (hpos j s)) hne
  have h2 : (2 : ℝ) ≤ Fintype.card T := by exact_mod_cast hT
  have : ∑ t, d a i j t = (Fintype.card T : ℝ) - 2 + Fintype.card T * ∑ s, a i s * a j s := by
    simp only [d, sum_add_distrib, sum_sub_distrib, ha, sum_const, card_univ, nsmul_eq_mul,
      mul_one]
    ring
  rw [this]
  nlinarith

/-! #### The diagonal: shock and process noise separated by two weightings -/

variable (a) (u : J → T → ℝ)

/-- A weighted sum of squared residuals `Σₜ uⱼₜ rⱼₜ²`. -/
noncomputable def sqSum (X : J × T → ℝ) (j : J) : ℝ := ∑ t, u j t * res a X j t ^ 2

/-- Its shock coefficient `Σₜ uⱼₜ dⱼⱼₜ`. -/
def dSum (j : J) : ℝ := ∑ t, u j t * d a j j t

/-- Its process-noise coefficient `Σₜ uⱼₜ hⱼₜ`. -/
noncomputable def hSum (j : J) : ℝ := ∑ t, u j t * M.h a j t

variable {a u}

/-- `E Σₜ uⱼₜ rⱼₜ² = (Σₜ uⱼₜdⱼⱼₜ)Cⱼⱼ + (Σₜ uⱼₜhⱼₜ)sⱼ²`, for any parameters
(`Core.UnbiasedMean`). -/
theorem sqSum_unbiasedMean (ha : ∀ j, ∑ t, a j t = 1) (C : Matrix J J ℝ) (s2 : J → ℝ) (τ2 : ℝ)
    (j : J) :
    Core.UnbiasedMean (shockCov M.w C s2 τ2) (oneMean J T) (fun X => sqSum a u X j)
      (dSum a u j * C j j + M.hSum a u j * s2 j) := by
  refine (Core.UnbiasedMean.sum univ fun t _ =>
    (M.unbiasedMean_res ha C s2 τ2 j j t).const_mul (u j t)).congr
    (fun X => by simp only [sqSum, sq]) ?_
  simp only [ite_true, dSum, hSum, mul_add, sum_add_distrib]
  rw [sum_mul, sum_mul]
  congr 1 <;> exact sum_congr rfl fun t _ => by ring

variable (a u) (v : J → T → ℝ)

/-- The determinant of the 2×2 system for `(Cⱼⱼ, sⱼ²)` from the weightings `u`, `v`. -/
noncomputable def det (j : J) : ℝ := dSum a u j * M.hSum a v j - dSum a v j * M.hSum a u j

/-- `Ĉⱼⱼ`, by Cramer's rule from `Σₜ uⱼₜrⱼₜ²` and `Σₜ vⱼₜrⱼₜ²`. -/
noncomputable def CdiagHat (X : J × T → ℝ) (j : J) : ℝ :=
  (M.hSum a v j * sqSum a u X j - M.hSum a u j * sqSum a v X j) / M.det a u v j

/-- `ŝⱼ²`, by Cramer's rule from `Σₜ uⱼₜrⱼₜ²` and `Σₜ vⱼₜrⱼₜ²`. -/
noncomputable def s2Hat (X : J × T → ℝ) (j : J) : ℝ :=
  (dSum a u j * sqSum a v X j - dSum a v j * sqSum a u X j) / M.det a u v j

variable {a u v}

/-- `Ĉⱼⱼ` is unbiased for `Cⱼⱼ` when the determinant is nonzero, for any parameters
(`Core.UnbiasedMean`). -/
theorem CdiagHat_unbiasedMean (ha : ∀ j, ∑ t, a j t = 1) (C : Matrix J J ℝ) (s2 : J → ℝ)
    (τ2 : ℝ) {j : J} (hdet : M.det a u v j ≠ 0) :
    Core.UnbiasedMean (shockCov M.w C s2 τ2) (oneMean J T) (fun X => M.CdiagHat a u v X j)
      (C j j) := by
  refine (Core.UnbiasedMean.const_mul (M.det a u v j)⁻¹
    (((M.sqSum_unbiasedMean (u := u) ha C s2 τ2 j).const_mul (M.hSum a v j)).add
      ((M.sqSum_unbiasedMean (u := v) ha C s2 τ2 j).const_mul (-M.hSum a u j)))).congr
    (fun X => by rw [CdiagHat, div_eq_inv_mul]; ring) ?_
  rw [inv_mul_eq_iff_eq_mul₀ hdet, det]
  ring

/-- `ŝⱼ²` is unbiased for `sⱼ²` when the determinant is nonzero, for any parameters
(`Core.UnbiasedMean`). -/
theorem s2Hat_unbiasedMean (ha : ∀ j, ∑ t, a j t = 1) (C : Matrix J J ℝ) (s2 : J → ℝ)
    (τ2 : ℝ) {j : J} (hdet : M.det a u v j ≠ 0) :
    Core.UnbiasedMean (shockCov M.w C s2 τ2) (oneMean J T) (fun X => M.s2Hat a u v X j)
      (s2 j) := by
  refine (Core.UnbiasedMean.const_mul (M.det a u v j)⁻¹
    (((M.sqSum_unbiasedMean (u := v) ha C s2 τ2 j).const_mul (dSum a u j)).add
      ((M.sqSum_unbiasedMean (u := u) ha C s2 τ2 j).const_mul (-dSum a v j)))).congr
    (fun X => by rw [s2Hat, div_eq_inv_mul]; ring) ?_
  rw [inv_mul_eq_iff_eq_mul₀ hdet, det]
  ring

variable (a u v) in
/-- The estimated shock covariance: `Ĉⱼⱼ` on the diagonal, `Ĉᵢⱼ` off it. -/
noncomputable def CHat (X : J × T → ℝ) (i j : J) : ℝ :=
  if i = j then M.CdiagHat a u v X i else crossHat a X i j

/-- Every entry of `Ĉ` is unbiased for the shock covariance `C`, for any parameters
(`Core.UnbiasedMean`). -/
theorem CHat_unbiasedMean (ha : ∀ j, ∑ t, a j t = 1) (C : Matrix J J ℝ) (s2 : J → ℝ) (τ2 : ℝ)
    (hd : ∀ i j, i ≠ j → ∑ t, d a i j t ≠ 0) (hdet : ∀ j, M.det a u v j ≠ 0) (i j : J) :
    Core.UnbiasedMean (shockCov M.w C s2 τ2) (oneMean J T) (fun X => M.CHat a u v X i j)
      (C i j) := by
  by_cases hij : i = j
  · subst hij
    simpa [CHat] using M.CdiagHat_unbiasedMean ha C s2 τ2 (hdet i)
  · simpa [CHat, hij] using M.crossHat_unbiasedMean ha C s2 τ2 hij (hd i j hij)

/-! #### Identification needs volume variation -/

/-- **No estimator separates shock and process noise at a constant volume.** If cohort `j`
has the same volume in every period, no function of the data is unbiased for `sⱼ²` in
every model with these volumes: the data see only `Cⱼⱼ + sⱼ²/wⱼ`. -/
theorem not_unbiased_s2_of_const [Nonempty T] (j : J) (hw : ∀ t t', M.w j t = M.w j t')
    (f : (J × T → ℝ) → ℝ) :
    ¬ ∀ M' : Shock J T, M'.w = M.w → Core.UnbiasedMean M'.cov (oneMean J T) f (M'.s2 j) := by
  intro H
  obtain ⟨t₀⟩ := (inferInstance : Nonempty T)
  set e := M.s2 j / 2 with he
  have he0 : 0 < e := half_pos (M.s2_pos j)
  -- Move half of `sⱼ²/wⱼ` from the process noise into the shock variance `Cⱼⱼ`.
  let M' : Shock J T :=
    { M with
      s2 := Function.update M.s2 j e
      C := M.C + diagonal (Pi.single j (e / M.w j t₀))
      C_posSemidef := M.C_posSemidef.add (PosSemidef.diagonal fun k => by
        by_cases hk : k = j
        · subst hk; simp [(div_pos he0 (M.w_pos k t₀)).le]
        · simp [hk])
      s2_pos := fun k => by
        by_cases hk : k = j
        · subst hk; simp [he0]
        · simp [hk, M.s2_pos k] }
  have hcov : M'.cov = M.cov := by
    funext p q
    simp only [cov, obsCov, M']
    by_cases hpq : p.1 = q.1
    · rw [hpq]
      by_cases hq : q.1 = j
      · rw [hq]
        simp only [Matrix.add_apply, diagonal_apply_eq, Pi.single_eq_same, Function.update_self,
          ite_true]
        split_ifs with ht
        · rw [hw p.2 t₀, he]; ring
        · rfl
      · simp [hq, diagonal_apply_eq]
    · simp [hpq]
  have h1 := H M rfl
  have h2 := H M' rfl
  rw [hcov] at h2
  have := Core.UnbiasedMean.unique M.cov_symm h1 h2
  simp only [M', Function.update_self] at this
  linarith

/-! #### Exposure weights: the coefficients in closed form -/

/-- `wⱼ* = Σₜ wⱼₜ`. -/
def wtot (j : J) : ℝ := ∑ t, M.w j t

/-- Exposure weights `wⱼₜ/wⱼ*`. -/
noncomputable def expo (j : J) (t : T) : ℝ := M.w j t / M.wtot j

omit [Fintype J] [DecidableEq J] [DecidableEq T] in
lemma wtot_pos [Nonempty T] (j : J) : 0 < M.wtot j :=
  sum_pos (fun t _ => M.w_pos j t) univ_nonempty

omit [Fintype J] [DecidableEq J] [DecidableEq T] in
lemma sum_expo [Nonempty T] (j : J) : ∑ t, M.expo j t = 1 := by
  simp only [expo, ← sum_div]; exact div_self (M.wtot_pos j).ne'

omit [Fintype J] [DecidableEq J] [DecidableEq T] in
/-- Exposure weights, residuals weighted by volume (the Bühlmann–Straub sum):
`E Σₜ wⱼₜrⱼₜ² = (wⱼ* - Σₜ wⱼₜ²/wⱼ*)Cⱼⱼ + (|T| - 1)sⱼ²`; first the shock coefficient… -/
theorem dSum_expo_w [Nonempty T] (j : J) :
    dSum M.expo M.w j = M.wtot j - (∑ t, M.w j t ^ 2) / M.wtot j := by
  have hW := (M.wtot_pos j).ne'
  simp only [dSum, d, expo, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul]
  rw [show ∑ t, M.w j t = M.wtot j from rfl]
  simp only [mul_div_assoc', sum_div]
  simp only [← sum_div, show ∑ t, M.w j t * M.w j t = ∑ t, M.w j t ^ 2 from
    sum_congr rfl fun t _ => (sq _).symm, mul_one]
  rw [show ∑ i, M.w j i / M.wtot j * M.w j i = (∑ t, M.w j t ^ 2) / M.wtot j by
    rw [sum_div]; exact sum_congr rfl fun t _ => by ring]
  field_simp
  ring

omit [Fintype J] [DecidableEq J] [DecidableEq T] in
/-- …and the process-noise coefficient `|T| - 1`. -/
theorem hSum_expo_w [Nonempty T] (j : J) :
    M.hSum M.expo M.w j = (Fintype.card T : ℝ) - 1 := by
  have hW := (M.wtot_pos j).ne'
  have hterm : ∀ t, M.w j t * M.h M.expo j t = 1 - M.w j t / M.wtot j := fun t => by
    have hs : ∑ s, M.expo j s ^ 2 / M.w j s = (M.wtot j)⁻¹ := by
      rw [show (M.wtot j)⁻¹ = ∑ s, M.w j s / M.wtot j ^ 2 by
        rw [← sum_div, show ∑ s, M.w j s = M.wtot j from rfl]; field_simp]
      exact sum_congr rfl fun s _ => by
        have := (M.w_pos j s).ne'; simp only [expo]; field_simp
    have := (M.w_pos j t).ne'
    rw [h, hs]; simp only [expo]; field_simp; ring
  simp only [hSum, hterm, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, ← sum_div]
  rw [show ∑ t, M.w j t = M.wtot j from rfl, div_self hW]

omit [Fintype J] [DecidableEq J] [DecidableEq T] in
/-- Exposure weights, unweighted residuals: shock coefficient `|T| - 2 + |T|Σₜ(wⱼₜ/wⱼ*)²`… -/
theorem dSum_expo_one [Nonempty T] (j : J) :
    dSum M.expo (fun _ _ => 1) j
      = (Fintype.card T : ℝ) - 2 + Fintype.card T * ∑ t, M.expo j t ^ 2 := by
  simp only [dSum, d, one_mul, sum_add_distrib, sum_sub_distrib, M.sum_expo, sum_const,
    card_univ, nsmul_eq_mul, mul_one, sq]
  ring

omit [Fintype J] [DecidableEq J] [DecidableEq T] in
/-- …and process-noise coefficient `Σₜ 1/wⱼₜ - |T|/wⱼ*`. -/
theorem hSum_expo_one [Nonempty T] (j : J) :
    M.hSum M.expo (fun _ _ => 1) j = ∑ t, (M.w j t)⁻¹ - Fintype.card T / M.wtot j := by
  have hW := (M.wtot_pos j).ne'
  have hs : ∑ s, M.expo j s ^ 2 / M.w j s = (M.wtot j)⁻¹ := by
    rw [show (M.wtot j)⁻¹ = ∑ s, M.w j s / M.wtot j ^ 2 by
      rw [← sum_div, show ∑ s, M.w j s = M.wtot j from rfl]; field_simp]
    exact sum_congr rfl fun s _ => by
      have := (M.w_pos j s).ne'; simp only [expo]; field_simp
  have hterm : ∀ t, M.h M.expo j t = (M.w j t)⁻¹ - (M.wtot j)⁻¹ := fun t => by
    have := (M.w_pos j t).ne'
    rw [h, hs]; simp only [expo]; field_simp; ring
  simp only [hSum, one_mul, hterm, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  ring

omit [Fintype J] [DecidableEq J] in
/-- **The determinant is negative** for exposure weights and the weightings `1` and `w`, once
`|T| ≥ 3` and the volumes of cohort `j` vary: `Δⱼ = -F/wⱼ*²` with `F > 0` (`detGap_pos`).
So `Ĉⱼⱼ` and `ŝⱼ²` exist (`CdiagHat_unbiasedMean`, `s2Hat_unbiasedMean`). At `|T| = 2`, `F = 0`. -/
theorem det_expo_neg (hT : 3 ≤ Fintype.card T) (j : J) {t t' : T} (htt : M.w j t ≠ M.w j t') :
    M.det M.expo (fun _ _ => 1) M.w j < 0 := by
  have : Nonempty T := ⟨t⟩
  have hW := M.wtot_pos j
  have he : ∑ s, M.expo j s ^ 2 = (∑ s, M.w j s ^ 2) / M.wtot j ^ 2 := by
    simp only [expo, div_pow, ← sum_div]
  have hF := detGap_pos (M.w j) (M.w_pos j) hT htt
  rw [det, M.dSum_expo_one, M.hSum_expo_w, M.dSum_expo_w, M.hSum_expo_one, he]
  rw [show ∑ s, M.w j s = M.wtot j from rfl] at hF
  have key : ((Fintype.card T : ℝ) - 2 + Fintype.card T * ((∑ s, M.w j s ^ 2) / M.wtot j ^ 2))
        * ((Fintype.card T : ℝ) - 1)
      - (M.wtot j - (∑ s, M.w j s ^ 2) / M.wtot j)
        * (∑ s, (M.w j s)⁻¹ - Fintype.card T / M.wtot j)
      = -((M.wtot j ^ 2 - ∑ s, M.w j s ^ 2)
            * (M.wtot j * ∑ s, (M.w j s)⁻¹ - (Fintype.card T : ℝ) ^ 2)
          - 2 * ((Fintype.card T : ℝ) - 1)
            * (Fintype.card T * ∑ s, M.w j s ^ 2 - M.wtot j ^ 2)) / M.wtot j ^ 2 := by
    field_simp; ring
  rw [key]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hF) (pow_pos hW 2)

/-! #### Between cohorts: `τ̂²` and `K̂`

With cohort estimates `μ̂ⱼ = Σₜ aⱼₜμⱼₜ` and portfolio weights `xⱼ` summing to one, the spread
`Σⱼ xⱼ(μ̂ⱼ - Σᵢ xᵢμ̂ᵢ)²` has expectation `Σⱼ xⱼKⱼⱼ - xᵀKx = τ²(1 - Σⱼ xⱼ²) + Σⱼ xⱼΣⱼⱼ - xᵀΣx`.
Subtracting an estimate `Σ̂` of the error part gives `τ̂²`, and then `K̂ = Σ̂ + τ̂²I`: any
entrywise unbiased `Σ̂` will do (`errCovHat` from `Ĉ`, `ŝ²`; `errVar_unbiasedMean_of_const` or
`pooledShock_unbiasedMean` where those do not exist). -/

variable (a) in
/-- The cohort estimate `μ̂ⱼ = Σₜ aⱼₜμⱼₜ`. -/
def muHat (X : J × T → ℝ) (j : J) : ℝ := ∑ t, a j t * X (j, t)

variable (a) in
/-- `Kᵢⱼ = cov(μ̂ᵢ, μ̂ⱼ)` for any parameters: `Σₜₛ aᵢₜaⱼₛ shockCov` (`M.K a` is the case of `M`). -/
noncomputable def covOf (w : J → T → ℝ) (C : Matrix J J ℝ) (s2 : J → ℝ) (τ2 : ℝ) (i j : J) : ℝ :=
  ∑ t, ∑ s, a i t * a j s * shockCov w C s2 τ2 (i, t) (j, s)

variable (a) in
/-- `Σᵢⱼ = (Σₜ aᵢₜaⱼₜ)Cᵢⱼ + δᵢⱼ sᵢ²Σₜ aᵢₜ²/wᵢₜ` for any parameters (`M.errCov a` is the case
of `M`, `errCov_apply`). -/
noncomputable def errCovOf (w : J → T → ℝ) (C : Matrix J J ℝ) (s2 : J → ℝ) (i j : J) : ℝ :=
  (∑ t, a i t * a j t) * C i j + (if i = j then s2 i * ∑ t, a i t ^ 2 / w i t else 0)

omit [Fintype J] in
/-- `K = Σ + τ²I` for any parameters, when each cohort's weights sum to one. -/
theorem covOf_eq (ha : ∀ j, ∑ t, a j t = 1) (w : J → T → ℝ) (C : Matrix J J ℝ) (s2 : J → ℝ)
    (τ2 : ℝ) (i j : J) :
    covOf a w C s2 τ2 i j = errCovOf a w C s2 i j + τ2 * (if i = j then 1 else 0) := by
  simp only [covOf, shockCov, errCovOf, mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq,
    mem_univ, ite_true]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true, mul_one, ← sum_mul, ← mul_sum, ha, one_mul]
    rw [add_assoc, add_assoc]
    congr 2
    rw [mul_sum]
    exact sum_congr rfl fun t _ => by ring
  · simp [hij, ← sum_mul]

/-- Products of contrasts of the cohort estimates: if `Σⱼ cⱼ = 0`, then
`E[(Σⱼ cⱼμ̂ⱼ)(Σⱼ c'ⱼμ̂ⱼ)] = Σᵢⱼ cᵢc'ⱼKᵢⱼ`, for any parameters (`Core.UnbiasedMean`). -/
theorem unbiasedMean_contrast (ha : ∀ j, ∑ t, a j t = 1) (C : Matrix J J ℝ) (s2 : J → ℝ)
    (τ2 : ℝ) (c c' : J → ℝ) (hc : ∑ j, c j = 0) :
    Core.UnbiasedMean (shockCov M.w C s2 τ2) (oneMean J T)
      (fun X => (∑ j, c j * muHat a X j) * (∑ j, c' j * muHat a X j))
      (∑ i, ∑ j, c i * c' j * covOf a M.w C s2 τ2 i j) := by
  have hlin : ∀ (e : J → ℝ) (X : J × T → ℝ),
      ∑ p : J × T, e p.1 * a p.1 p.2 * X p = ∑ j, e j * muHat a X j := fun e X => by
    simp only [Fintype.sum_prod_type, muHat, mul_sum, mul_assoc]
  have hsum : ∑ p : J × T, c p.1 * a p.1 p.2 = 0 := by
    simp only [Fintype.sum_prod_type, ← mul_sum, ha, mul_one, hc]
  refine (Core.unbiasedMean_mul (shockCov M.w C s2 τ2) (oneMean J T) (fun p => c p.1 * a p.1 p.2)
    (fun p => c' p.1 * a p.1 p.2) ((oneMean_mulVec_eq_zero _).2 hsum)).congr
    (fun X => by rw [hlin, hlin]) ?_
  simp only [Fintype.sum_prod_type, covOf, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun t _ => sum_congr rfl fun s _ => by ring

variable (a) in
/-- The spread between cohorts `Σⱼ xⱼ(μ̂ⱼ - Σᵢ xᵢμ̂ᵢ)²`. -/
def between (x : J → ℝ) (X : J × T → ℝ) : ℝ :=
  ∑ j, x j * (muHat a X j - ∑ i, x i * muHat a X i) ^ 2

omit [Fintype J] [DecidableEq T] in
/-- `Σᵢⱼ = (Σₜ aᵢₜaⱼₜ)Cᵢⱼ + δᵢⱼ sᵢ²Σₜ aᵢₜ²/wᵢₜ`. -/
theorem errCov_apply (i j : J) :
    M.errCov a i j = (∑ t, a i t * a j t) * M.C i j
      + (if i = j then M.s2 i * ∑ t, a i t ^ 2 / M.w i t else 0) := by
  simp only [errCov, noise_apply, of_apply, mul_add, sum_add_distrib, ← sum_mul]
  split_ifs with h
  · subst h
    rw [mul_sum]
    exact congrArg _ (sum_congr rfl fun t _ => by ring)
  · simp

/-- **The between-cohort spread, for any parameters** (`Core.UnbiasedMean`). For weights `x`
summing to one, `E Σⱼ xⱼ(μ̂ⱼ - Σᵢ xᵢμ̂ᵢ)² = τ²(1 - Σⱼ xⱼ²) + Σⱼ xⱼΣⱼⱼ - xᵀΣx`. -/
theorem between_unbiasedMean (ha : ∀ j, ∑ t, a j t = 1) (C : Matrix J J ℝ) (s2 : J → ℝ)
    (τ2 : ℝ) {x : J → ℝ} (hx : ∑ j, x j = 1) :
    Core.UnbiasedMean (shockCov M.w C s2 τ2) (oneMean J T) (fun X => between a x X)
      (τ2 * (1 - ∑ j, x j ^ 2) + ∑ j, x j * errCovOf a M.w C s2 j j
        - ∑ i, ∑ j, x i * x j * errCovOf a M.w C s2 i j) := by
  let c : J → J → ℝ := fun j k => (if k = j then 1 else 0) - x k
  have hc : ∀ j, ∑ k, c j k = 0 := fun j => by simp [c, sum_sub_distrib, hx]
  have hlin : ∀ j X, ∑ k, c j k * muHat a X k = muHat a X j - ∑ i, x i * muHat a X i :=
    fun j X => by simp [c, sub_mul, sum_sub_distrib]
  refine (Core.UnbiasedMean.sum univ fun j _ =>
    (M.unbiasedMean_contrast ha C s2 τ2 (c j) (c j) (hc j)).const_mul (x j)).congr
    (fun X => by simp only [between, hlin, sq]) ?_
  -- `Σⱼ xⱼ Σₖₗ cⱼₖcⱼₗKₖₗ = Σⱼ xⱼKⱼⱼ - xᵀKx`, then `K = Σ + τ²I`.
  have pull : ∀ (j : J) (g : J → J → ℝ),
      ∑ k, ∑ l, (if k = j then g k l else 0) = ∑ l, g j l := fun j g => by
    rw [sum_comm]; simp [sum_ite_eq']
  have hK : ∀ k l, covOf a M.w C s2 τ2 k l = errCovOf a M.w C s2 k l + τ2 * (if k = l then 1 else 0) :=
    covOf_eq ha M.w C s2 τ2
  simp only [c, hK, sub_mul, mul_sub, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    sum_sub_distrib, sum_ite_eq', sum_ite_eq, mem_univ, ite_true, mul_add, sum_add_distrib, pull]
  simp only [← sum_mul, hx, mul_sum, one_mul]
  have h3 : ∑ m, ∑ k, ∑ l, x m * (x k * x l * errCovOf a M.w C s2 k l)
      = ∑ k, ∑ l, x k * (x l * errCovOf a M.w C s2 k l) := by
    simp only [mul_assoc, ← mul_sum]; rw [← sum_mul, hx, one_mul]
  have hB : ∑ k, ∑ i, x k * (x i * errCovOf a M.w C s2 i k) = ∑ i, ∑ k, x i * (x k * errCovOf a M.w C s2 i k) := by
    rw [sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
  have hτ : ∀ y : ℝ, ∑ k, x k * (x k * y) = (∑ k, x k ^ 2) * y := fun y => by
    rw [sum_mul]; exact sum_congr rfl fun k _ => by ring
  have hτ' : ∑ k, τ2 * x k ^ 2 = (∑ k, x k ^ 2) * τ2 := by
    rw [sum_mul]; exact sum_congr rfl fun k _ => by ring
  have hxx : ∑ i, x i * x i = ∑ k, x k ^ 2 := sum_congr rfl fun k _ => by ring
  have hE : ∑ i, ∑ j, x i * x j * errCovOf a M.w C s2 i j = ∑ i, ∑ k, x i * (x k * errCovOf a M.w C s2 i k) :=
    sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
  rw [h3, hB, hτ, hτ', hxx, hE]
  ring

variable (a u v) in
/-- `Σ̂ᵢⱼ = (Σₜ aᵢₜaⱼₜ)Ĉᵢⱼ + δᵢⱼ ŝᵢ²Σₜ aᵢₜ²/wᵢₜ`, the estimated error covariance. -/
noncomputable def errCovHat (X : J × T → ℝ) (i j : J) : ℝ :=
  (∑ t, a i t * a j t) * M.CHat a u v X i j
    + (if i = j then M.s2Hat a u v X i * ∑ t, a i t ^ 2 / M.w i t else 0)

/-- Every entry of `Σ̂` is unbiased for `Σ`, for any parameters (`Core.UnbiasedMean`). -/
theorem errCovHat_unbiasedMean (ha : ∀ j, ∑ t, a j t = 1) (C : Matrix J J ℝ) (s2 : J → ℝ)
    (τ2 : ℝ) (hd : ∀ i j, i ≠ j → ∑ t, d a i j t ≠ 0) (hdet : ∀ j, M.det a u v j ≠ 0)
    (i j : J) :
    Core.UnbiasedMean (shockCov M.w C s2 τ2) (oneMean J T) (fun X => M.errCovHat a u v X i j)
      (errCovOf a M.w C s2 i j) := by
  rw [errCovOf]
  by_cases hij : i = j
  · subst hij
    refine (((M.CHat_unbiasedMean ha C s2 τ2 hd hdet i i).const_mul (∑ t, a i t * a i t)).add
      ((M.s2Hat_unbiasedMean ha C s2 τ2 (hdet i)).const_mul (∑ t, a i t ^ 2 / M.w i t))).congr
      (fun X => by simp only [errCovHat, ite_true]; ring) (by simp only [ite_true]; ring)
  · simpa [errCovHat, hij] using
      (M.CHat_unbiasedMean ha C s2 τ2 hd hdet i j).const_mul (∑ t, a i t * a j t)

/-! #### `Σⱼⱼ` alone: one weighting, and one common shock covariance

The blend needs `C` and `s²` only through `Σ`. On the diagonal one weighting of the squared
residuals suffices when its two coefficients match those of `Σⱼⱼ`, which a constant volume gives
for free: `Σⱼⱼ` is identified where `sⱼ²` is not (`not_unbiased_s2_of_const`). -/

/-- **`Σⱼⱼ` from one weighting** (`Core.UnbiasedMean`): if `u` has shock coefficient
`Σₜ aⱼₜ²` and process-noise coefficient `Σₜ aⱼₜ²/wⱼₜ`, then `Σₜ uⱼₜrⱼₜ²` is unbiased for `Σⱼⱼ`,
for any parameters. -/
theorem errVar_unbiasedMean (ha : ∀ j, ∑ t, a j t = 1) (C : Matrix J J ℝ) (s2 : J → ℝ) (τ2 : ℝ)
    {j : J} (h1 : dSum a u j = ∑ t, a j t * a j t)
    (h2 : M.hSum a u j = ∑ t, a j t ^ 2 / M.w j t) :
    Core.UnbiasedMean (shockCov M.w C s2 τ2) (oneMean J T) (fun X => sqSum a u X j)
      (errCovOf a M.w C s2 j j) := by
  refine (M.sqSum_unbiasedMean (u := u) ha C s2 τ2 j).congr (fun _ => rfl) ?_
  rw [errCovOf, h1, h2, ite_eq_left rfl]; ring

/-- **A constant volume identifies `Σⱼⱼ`**: `(Σₜ aⱼₜ²) Σₜ rⱼₜ² / Σₜ dⱼⱼₜ` is unbiased for it,
for any parameters; `Σₜ dⱼⱼₜ > 0` for positive weights and `|T| ≥ 2` (`sum_d_pos`). -/
theorem errVar_unbiasedMean_of_const (ha : ∀ j, ∑ t, a j t = 1) (C : Matrix J J ℝ) (s2 : J → ℝ)
    (τ2 : ℝ) {j : J} {W : ℝ} (hw : ∀ t, M.w j t = W) (hd : ∑ t, d a j j t ≠ 0) :
    Core.UnbiasedMean (shockCov M.w C s2 τ2) (oneMean J T)
      (fun X => (∑ t, a j t * a j t) / (∑ t, d a j j t) * sqSum a (fun _ _ => 1) X j)
      (errCovOf a M.w C s2 j j) := by
  set k := (∑ t, a j t * a j t) / ∑ t, d a j j t with hk
  have hkd : k * ∑ t, d a j j t = ∑ t, a j t * a j t := div_mul_cancel₀ _ hd
  have hh : ∀ t, M.h a j t = d a j j t / W := fun t => by
    have e : ∑ s, a j s ^ 2 / M.w j s = (∑ s, a j s * a j s) / W := by
      rw [sum_div]; exact sum_congr rfl fun s _ => by rw [hw, sq]
    rw [h, d, e, hw]; ring
  refine (M.errVar_unbiasedMean (u := fun _ _ => k) ha C s2 τ2 (j := j) ?_ ?_).congr
    (fun X => by simp only [sqSum, one_mul, mul_sum]) rfl
  · rw [dSum, ← mul_sum, hkd]
  · simp only [hSum, hh, ← mul_sum, ← sum_div]
    rw [← mul_div_assoc, hkd, sum_div]
    exact sum_congr rfl fun t _ => by rw [hw, sq]

/-- **One common shock covariance, pooled over the pairs** (`Core.UnbiasedMean`): if
`Cᵢⱼ = c mᵢⱼ` for `i ≠ j` with known `m` (`m = 1`: every pair alike; `mᵢⱼ = σᵢσⱼ`: one shock
correlation with given shock SDs), then `Σ_{i≠j} Ĉᵢⱼ / Σ_{i≠j} mᵢⱼ` is unbiased for `c`.
No volume variation is needed. -/
theorem pooledShock_unbiasedMean (ha : ∀ j, ∑ t, a j t = 1) (C : Matrix J J ℝ) (s2 : J → ℝ)
    (τ2 : ℝ) (hd : ∀ i j, i ≠ j → ∑ t, d a i j t ≠ 0) (m : J → J → ℝ) {c : ℝ}
    (hC : ∀ i j, i ≠ j → C i j = c * m i j) (hm : ∑ p ∈ univ.offDiag, m p.1 p.2 ≠ 0) :
    Core.UnbiasedMean (shockCov M.w C s2 τ2) (oneMean J T)
      (fun X => (∑ p ∈ univ.offDiag, crossHat a X p.1 p.2) / ∑ p ∈ univ.offDiag, m p.1 p.2) c := by
  refine (Core.UnbiasedMean.const_mul (∑ p ∈ univ.offDiag, m p.1 p.2)⁻¹
    (Core.UnbiasedMean.sum univ.offDiag fun p hp =>
      M.crossHat_unbiasedMean ha C s2 τ2 (mem_offDiag.mp hp).2.2
        (hd _ _ (mem_offDiag.mp hp).2.2))).congr (fun X => by rw [div_eq_inv_mul]) ?_
  rw [sum_congr rfl fun p hp => hC p.1 p.2 (mem_offDiag.mp hp).2.2, ← mul_sum, mul_comm c,
    inv_mul_cancel_left₀ hm]

variable (a) in
/-- `τ̂² = (Σⱼ xⱼ(μ̂ⱼ - Σᵢ xᵢμ̂ᵢ)² - Σⱼ xⱼΣ̂ⱼⱼ + xᵀΣ̂x) / (1 - Σⱼ xⱼ²)`, for an estimate `S = Σ̂`
of the error covariance. -/
noncomputable def tauHat (S : (J × T → ℝ) → J → J → ℝ) (x : J → ℝ) (X : J × T → ℝ) : ℝ :=
  (between a x X - ∑ j, x j * S X j j + ∑ i, ∑ j, x i * x j * S X i j) / (1 - ∑ j, x j ^ 2)

/-- **`τ̂²` is unbiased** for every entrywise unbiased `Σ̂` (e.g. `errCovHat_unbiasedMean`) when
`Σⱼ xⱼ = 1` and `Σⱼ xⱼ² ≠ 1` (`sum_sq_lt_one`), for any parameters (`Core.UnbiasedMean`). -/
theorem tauHat_unbiasedMean (ha : ∀ j, ∑ t, a j t = 1) (C : Matrix J J ℝ) (s2 : J → ℝ) (τ2 : ℝ)
    {S : (J × T → ℝ) → J → J → ℝ}
    (hS : ∀ i j, Core.UnbiasedMean (shockCov M.w C s2 τ2) (oneMean J T) (fun X => S X i j)
      (errCovOf a M.w C s2 i j))
    {x : J → ℝ} (hx : ∑ j, x j = 1) (hx2 : ∑ j, x j ^ 2 ≠ 1) :
    Core.UnbiasedMean (shockCov M.w C s2 τ2) (oneMean J T) (fun X => tauHat a S x X) τ2 := by
  have hne : 1 - ∑ j, x j ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx2)
  refine (Core.UnbiasedMean.const_mul (1 - ∑ j, x j ^ 2)⁻¹
    (((M.between_unbiasedMean ha C s2 τ2 hx).add ((Core.UnbiasedMean.sum univ fun j _ =>
      (hS j j).const_mul (x j)).const_mul (-1))).add
      (Core.UnbiasedMean.sum univ fun i _ => Core.UnbiasedMean.sum univ fun j _ =>
        (hS i j).const_mul (x i * x j)))).congr
    (fun X => by rw [tauHat, div_eq_inv_mul]; ring) ?_
  rw [inv_mul_eq_iff_eq_mul₀ hne]
  ring

omit [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T] in
/-- Positive weights summing to one over at least two cohorts have `Σⱼ xⱼ² < 1`. -/
theorem sum_sq_lt_one [Fintype J] {x : J → ℝ} (hx : ∑ j, x j = 1) (hpos : ∀ j, 0 < x j)
    (hJ : 2 ≤ Fintype.card J) : ∑ j, x j ^ 2 < 1 := by
  classical
  have hx1 : ∀ k, x k < 1 := fun k => by
    obtain ⟨l, hl⟩ := Fintype.exists_ne_of_one_lt_card (by omega) k
    rw [← hx, ← add_sum_erase _ _ (mem_univ k)]
    have : 0 < ∑ m ∈ univ.erase k, x m :=
      sum_pos (fun m _ => hpos m) ⟨l, mem_erase.mpr ⟨hl, mem_univ _⟩⟩
    linarith
  rw [← hx]
  exact sum_lt_sum_of_nonempty (univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega)))
    fun k _ => by nlinarith [hpos k, hx1 k]

variable (a) in
/-- `K̂ = Σ̂ + τ̂²I`. -/
noncomputable def KHat (S : (J × T → ℝ) → J → J → ℝ) (x : J → ℝ) (X : J × T → ℝ) (i j : J) : ℝ :=
  S X i j + (if i = j then tauHat a S x X else 0)

/-- **Every entry of `K̂` is unbiased for `K`** for every entrywise unbiased `Σ̂`, for any
parameters (`Core.UnbiasedMean`). -/
theorem KHat_unbiasedMean (ha : ∀ j, ∑ t, a j t = 1) (C : Matrix J J ℝ) (s2 : J → ℝ) (τ2 : ℝ)
    {S : (J × T → ℝ) → J → J → ℝ}
    (hS : ∀ i j, Core.UnbiasedMean (shockCov M.w C s2 τ2) (oneMean J T) (fun X => S X i j)
      (errCovOf a M.w C s2 i j))
    {x : J → ℝ} (hx : ∑ j, x j = 1) (hx2 : ∑ j, x j ^ 2 ≠ 1) (i j : J) :
    Core.UnbiasedMean (shockCov M.w C s2 τ2) (oneMean J T) (fun X => KHat a S x X i j)
      (covOf a M.w C s2 τ2 i j) := by
  rw [covOf_eq ha]
  by_cases hij : i = j
  · subst hij
    simpa [KHat] using (hS i i).add (M.tauHat_unbiasedMean ha C s2 τ2 hS hx hx2)
  · simpa [KHat, hij] using hS i j

end Shock

/-! ### Two cohorts: when is the factor above one? (article Remark 2.4, Finding 23)

With constant volumes and period weights `1/n`, `K` and the cohort noise are explicit. One shock
with loadings `λ` is `Cᵢⱼ = λᵢλⱼc`; the cohorts are indexed `0, 1` here (`1, 2` in the article). -/

namespace Shock

variable {J T : Type*} [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T]

/-- Thm 5.1 under shock plus process noise, for any cohort weights summing to one: for two
cohorts the best factor of cohort `0` exceeds one iff `v₀ < K₀₁ < τ² + v₀`, where
`v₀ = Σ₀₀` is the cohort's own noise (the shared noise exceeds it, below the singularity). -/
theorem one_lt_bestZ_iff (M : Shock (Fin 2) T) {a : Fin 2 → T → ℝ} (ha : ∀ j, ∑ t, a j t = 1) :
    1 < (M.moments a 0).bestZ ↔
      M.errCov a 0 0 < M.K a 0 1 ∧ M.K a 0 1 < M.τ2 + M.errCov a 0 0 := by
  have h0 : M.K a 0 0 = M.τ2 + M.errCov a 0 0 := by
    rw [M.K_eq_errCov ha]; simp [add_comm]
  exact TwoCohorts.one_lt_bestZ_iff (M.K_posDef ha) M.τ2_pos h0

omit [DecidableEq T] in
/-- Period weights `1/n` sum to one. -/
lemma sum_unif [Nonempty T] : ∑ _t : T, (Fintype.card T : ℝ)⁻¹ = 1 := by
  have : (Fintype.card T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [this]

omit [Fintype J] in
/-- With period weights `1/n` and a constant volume `Wⱼ`, the cohort noise is
`Σⱼⱼ = (Cⱼⱼ + sⱼ²/Wⱼ)/n` and `Kᵢⱼ = Cᵢⱼ/n` for `i ≠ j`. -/
lemma errCov_unif [Nonempty T] (M : Shock J T) (W : J → ℝ) (hw : ∀ j t, M.w j t = W j)
    (j : J) :
    M.errCov (fun _ _ => (Fintype.card T : ℝ)⁻¹) j j
      = (M.C j j + M.s2 j / W j) / Fintype.card T := by
  have hn : (Fintype.card T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have := M.K_apply (a := fun _ _ => (Fintype.card T : ℝ)⁻¹) (fun _ => sum_unif) j j
  rw [M.K_eq_errCov (fun _ => sum_unif)] at this
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    hw, ite_true, sum_const, card_univ, nsmul_eq_mul] at this
  field_simp at this ⊢
  linarith

/-- Remark 2.4, the lower condition: for one shock with loadings `λ` (`Cᵢⱼ = λᵢλⱼc`), constant
volumes `Wⱼ` and period weights `1/n`, the shared noise exceeds cohort `0`'s own noise
(`v₀ < K₀₁`) iff `λ₀(λ₁ - λ₀)c > s₀²/W₀`: the cohort must be hit less by the shock than the
other, and by more than its own process noise. -/
theorem errCov_lt_K_iff_loadings [Nonempty T] (M : Shock (Fin 2) T) (W l : Fin 2 → ℝ) (c : ℝ)
    (hC : ∀ i j, M.C i j = l i * l j * c) (hw : ∀ j t, M.w j t = W j) :
    M.errCov (fun _ _ => (Fintype.card T : ℝ)⁻¹) 0 0 < M.K (fun _ _ => (Fintype.card T : ℝ)⁻¹) 0 1
      ↔ M.s2 0 / W 0 < l 0 * (l 1 - l 0) * c := by
  have hn : (0 : ℝ) < Fintype.card T := Nat.cast_pos.mpr Fintype.card_pos
  have hK := M.K_apply (a := fun _ _ => (Fintype.card T : ℝ)⁻¹) (fun _ => sum_unif) 0 1
  simp only [sum_const, card_univ, nsmul_eq_mul, show (0 : Fin 2) ≠ 1 by decide, ite_false,
    add_zero] at hK
  rw [errCov_unif M W hw 0, hK, hC, hC]
  have e : (Fintype.card T : ℝ) * ((Fintype.card T : ℝ)⁻¹ * (Fintype.card T : ℝ)⁻¹)
      * (l 0 * l 1 * c) = (l 0 * l 1 * c) / Fintype.card T := by field_simp
  rw [e, div_lt_div_iff_of_pos_right hn]
  constructor <;> intro h <;> nlinarith [h]

/-- Remark 2.4, equal loadings: if the shock hits every cohort alike (`Cᵢⱼ = λ²c`) and each
volume is constant, the cohort estimates have equal covariances, `Kᵢⱼ = λ²c/n` for `i ≠ j`
(Corollary 4.5), and every factor lies in `(0, 1)`: `zⱼ = τ²/(τ² + sⱼ²/(nWⱼ))`. -/
theorem bestZ_mem_Ioo_of_equal_loadings [Nontrivial J] [Nonempty T] (M : Shock J T) (W : J → ℝ)
    (lam c : ℝ) (hC : ∀ i j, M.C i j = lam * lam * c) (hw : ∀ j t, M.w j t = W j) (j : J) :
    0 < (M.moments (fun _ _ => (Fintype.card T : ℝ)⁻¹) j).bestZ
      ∧ (M.moments (fun _ _ => (Fintype.card T : ℝ)⁻¹) j).bestZ < 1 := by
  have hn : (0 : ℝ) < Fintype.card T := Nat.cast_pos.mpr Fintype.card_pos
  have hKpd := M.K_posDef (a := fun _ _ => (Fintype.card T : ℝ)⁻¹) (fun _ => sum_unif)
  have hWj : ∀ i, 0 < W i := fun i => by
    obtain ⟨t⟩ := ‹Nonempty T›; rw [← hw i t]; exact M.w_pos i t
  have hoff : ∀ i k : J, i ≠ k →
      M.K (fun _ _ => (Fintype.card T : ℝ)⁻¹) i k = lam * lam * c / Fintype.card T := by
    intro i k hik
    rw [M.K_apply (fun _ => sum_unif)]
    simp only [hik, ite_false, add_zero, sum_const, card_univ, nsmul_eq_mul, hC]
    field_simp
  have hdiag : ∀ i, M.K (fun _ _ => (Fintype.card T : ℝ)⁻¹) i i
      = M.τ2 + M.errCov (fun _ _ => (Fintype.card T : ℝ)⁻¹) i i := by
    intro i; rw [M.K_eq_errCov (fun _ => sum_unif)]; simp [add_comm]
  have hf : ∀ i, M.τ2 + M.errCov (fun _ _ => (Fintype.card T : ℝ)⁻¹) i i
      - lam * lam * c / Fintype.card T = M.τ2 + M.s2 i / W i / Fintype.card T := by
    intro i; rw [errCov_unif M W hw i, hC]; ring
  have hfpos : ∀ i, 0 < M.τ2 + M.s2 i / W i / Fintype.card T := fun i => by
    have := div_pos (div_pos (M.s2_pos i) (hWj i)) hn
    linarith [M.τ2_pos]
  have hz := Core.bestZ_of_equalCov hKpd M.τ2_pos.ne' (lam * lam * c / Fintype.card T) hoff hdiag
    (fun i h => by have := hfpos i; rw [← hf i] at this; linarith) j
  have hz' : (M.moments (fun _ _ => (Fintype.card T : ℝ)⁻¹) j).bestZ
      = M.τ2 / (M.τ2 + M.s2 j / W j / Fintype.card T) := by rw [← hf j]; exact hz
  rw [hz']
  have := div_pos (div_pos (M.s2_pos j) (hWj j)) hn
  exact ⟨div_pos M.τ2_pos (hfpos j), (div_lt_one (hfpos j)).mpr (by linarith)⟩

end Shock

end Credibility
