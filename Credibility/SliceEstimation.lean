import Credibility.LayerEstimation

/-!
# Fitting the slices of a triangle: unbiased `σ̂ₖ²` and `Λ̂` (Finding 83)

A triangle split into slices `k` (cover × layer). Increment `t` of accident month `j` in slice
`k`, divided by its volume `vⱼₜₖ = wⱼΔpₜₖ`, is a cell `Xⱼₜₖ` that estimates the month's ultimate
per volume: with increments of variance `σₖ²·w·Δp` (a Mack-type variance-function noise) and a
known pattern, `E Xⱼₜₖ = mₖ` and
`cov(Xⱼₜₖ, Xᵢₛᵣ) = δⱼᵢ(Λₖᵣ + δₜₛδₖᵣ σₖ²/vⱼₜₖ)`: the months' levels covary across slices by `Λ`,
the noise is uncorrelated across development months and slices (`Slices`). The development months
are the "years" of a multivariate Bühlmann–Straub model with a volume per slice: the
`vⱼₜₖ`-weighted mean `yⱼₖ = Σₜ (vⱼₜₖ/vⱼₖ)Xⱼₜₖ`, `vⱼₖ = wⱼpⱼₖ`, is the chain ladder, and
`cov(yⱼ, yᵢ) = δⱼᵢ(Λ + S̄ⱼ)`, `S̄ⱼ = diag(σₖ²/vⱼₖ)` (`cov_y`).

* `sigmaHat_unbiased`: `σ̂ₖ² = Σⱼ Σₜ vⱼₜₖ(Xⱼₜₖ − yⱼₖ)² / Σⱼ(nⱼ − 1)` has `E σ̂ₖ² = σₖ²`
  (per slice it is `LayerEstimation.Cells.withinS_unbiased`). On a triangle of `S` months
  `Σⱼ(nⱼ − 1) = S(S − 1)/2` (`triangle_df`).
* `lambdaHat_eq`: `Λ̂ = [Σπⱼ(yⱼ − ȳ)(yⱼ − ȳ)ᵀ − Σπⱼ(1 − πⱼ)Ŝ̄ⱼ] / Σπⱼ(1 − πⱼ)`, `ȳ = Σπⱼyⱼ`,
  `Ŝ̄ⱼ = diag(σ̂ₖ²/vⱼₖ)`, is `CoreVector.correctedLambda` with weights `π`.
* `lambdaHat_unbiased`: `E Λ̂ = Λ` for any weights with `Σπ = 1` (and `Σπ² ≠ 1`).

Given the pattern; its estimation error is not covered (Finding 91). Distribution-free.
-/

open Finset Matrix MeasureTheory ProbabilityTheory

namespace Credibility.SliceEstimation

variable {Ω J T P : Type*} [MeasurableSpace Ω]

/-- The scaled increments of a triangle's slices, as moment assumptions only:
`E Xⱼₜₖ = mₖ`, `cov(Xⱼₜₖ, Xᵢₛᵣ) = δⱼᵢ(Λₖᵣ + δₜₛδₖᵣ σₖ²/vⱼₜₖ)` on observed cells. -/
structure Slices [DecidableEq J] [DecidableEq T] [DecidableEq P] (obs : J → Finset T)
    (v : J → T → P → ℝ) (m : P → ℝ) (Λ : Matrix P P ℝ) (σ2 : P → ℝ) (Pr : Measure Ω) where
  /-- The cell `Xⱼₜₖ`: increment over `wⱼΔpₜₖ`. -/
  X : J → T → P → Ω → ℝ
  memLp : ∀ j, ∀ t ∈ obs j, ∀ k, MemLp (X j t k) 2 Pr
  mean : ∀ j, ∀ t ∈ obs j, ∀ k, Pr[X j t k] = m k
  cov : ∀ j, ∀ t ∈ obs j, ∀ i, ∀ s ∈ obs i, ∀ k r,
    cov[X j t k, X i s r; Pr] =
      if j = i then Λ k r + (if t = s ∧ k = r then σ2 k / v j t k else 0) else 0

variable (obs : J → Finset T) (v : J → T → P → ℝ)

/-- `vⱼₖ = Σ_{t∈Tⱼ} vⱼₜₖ` (`= wⱼpⱼₖ`). -/
def vtot (j : J) (k : P) : ℝ := ∑ t ∈ obs j, v j t k

/-- The chain-ladder ultimate per volume `yⱼₖ = Σₜ (vⱼₜₖ/vⱼₖ)Xⱼₜₖ`. -/
noncomputable def y (X : J → T → P → Ω → ℝ) (j : J) (k : P) (ω : Ω) : ℝ :=
  ∑ t ∈ obs j, v j t k / vtot obs v j k * X j t k ω

/-- The pooled noise estimate `σ̂ₖ² = Σⱼ Σₜ vⱼₜₖ(Xⱼₜₖ − yⱼₖ)² / Σⱼ(nⱼ − 1)`. -/
noncomputable def sigmaHat [Fintype J] (X : J → T → P → Ω → ℝ) (k : P) (ω : Ω) : ℝ :=
  (∑ j, ((#(obs j) : ℝ) - 1))⁻¹ *
    ∑ j, ∑ t ∈ obs j, v j t k * (X j t k ω - y obs v X j k ω) ^ 2

/-- The estimated noise of `yⱼ`: `Ŝ̄ⱼ = diag(σ̂ₖ²/vⱼₖ)`. -/
noncomputable def noiseHat [Fintype J] [DecidableEq P] (X : J → T → P → Ω → ℝ) (ω : Ω) (j : J) :
    Matrix P P ℝ :=
  diagonal fun k => sigmaHat obs v X k ω / vtot obs v j k

/-- The between estimator with weights `π`: `CoreVector.correctedLambda` on the `yⱼ` with noise
estimates `Ŝ̄ⱼ` within a month and `0` between months. -/
noncomputable def lambdaHat [Fintype J] [DecidableEq J] [DecidableEq P] (π : J → ℝ)
    (X : J → T → P → Ω → ℝ) (ω : Ω) : Matrix P P ℝ :=
  CoreVector.correctedLambda π (fun x => y obs v X x.1 x.2)
    (fun ω i l => if i = l then noiseHat obs v X ω i else 0) ω

omit [MeasurableSpace Ω] in
/-- **Finding 83's form of `Λ̂`**: for `Σπ = 1`,
`Λ̂ = [Σπⱼ(yⱼ − ȳ)(yⱼ − ȳ)ᵀ − Σπⱼ(1 − πⱼ)Ŝ̄ⱼ] / Σπⱼ(1 − πⱼ)`. -/
theorem lambdaHat_eq [Fintype J] [DecidableEq J] [DecidableEq P] (π : J → ℝ)
    (hπ : ∑ j, π j = 1) (X : J → T → P → Ω → ℝ) (ω : Ω) :
    lambdaHat obs v π X ω
      = (∑ j, π j * (1 - π j))⁻¹ • (CoreVector.spread π (fun x => y obs v X x.1 x.2) ω
          - ∑ j, (π j * (1 - π j)) • noiseHat obs v X ω j) := by
  have h3 : ∑ j, π j * (1 - π j) = 1 - ∑ j, π j ^ 2 := by
    simp only [mul_sub, mul_one, sum_sub_distrib, hπ, sq]
  rw [h3]
  unfold lambdaHat CoreVector.correctedLambda
  congr 1
  simp only [ite_true, smul_ite, smul_zero, sum_ite_eq, mem_univ, mul_sub, mul_one, sub_smul,
    sum_sub_distrib, ← sq]
  abel

variable {obs v}

lemma vtot_pos (hv : ∀ j, ∀ t ∈ obs j, ∀ k, 0 < v j t k) (hobs : ∀ j, (obs j).Nonempty) (j : J)
    (k : P) : 0 < vtot obs v j k :=
  sum_pos (fun t ht => hv j t ht k) (hobs j)

section Slices

variable [DecidableEq J] [DecidableEq T] [DecidableEq P] {m : P → ℝ} {Λ : Matrix P P ℝ}
  {σ2 : P → ℝ} {Pr : Measure Ω} (C : Slices obs v m Λ σ2 Pr)

namespace Slices

/-- Slice `k` alone is a one-layer `LayerEstimation.Cells` with volumes `vⱼₜₖ`. -/
def slice (k : P) :
    LayerEstimation.Cells obs (fun j t => v j t k) (fun _ : Unit => m k) (fun _ _ => Λ k k)
      (fun _ _ => σ2 k) Pr where
  X := fun j t _ => C.X j t k
  memLp := fun j t ht _ => C.memLp j t ht k
  mean := fun j t ht _ => C.mean j t ht k
  cov := fun j t ht i s hs _ _ => by
    rw [C.cov j t ht i s hs k k]
    simp

lemma y_eq_cohortMean (k : P) (j : J) (ω : Ω) :
    y obs v C.X j k ω = LayerEstimation.cohortMean obs (fun j t => v j t k) (C.slice k).X j () ω :=
  rfl

lemma memLp_lin (j : J) (c : T → ℝ) (k : P) :
    MemLp (fun ω => ∑ t ∈ obs j, c t * C.X j t k ω) 2 Pr :=
  memLp_finsetSum _ fun t ht => (C.memLp j t ht k).const_mul (c t)

lemma memLp_y (j : J) (k : P) : MemLp (y obs v C.X j k) 2 Pr := C.memLp_lin j _ k

variable [IsProbabilityMeasure Pr]

/-- The covariance of two linear combinations of cells: within one month
`(Σ c)(Σ d)Λₖᵣ + δₖᵣσₖ² Σₜ cₜdₜ/vⱼₜₖ`, across months `0`. -/
lemma cov_lin (j i : J) (c d : T → ℝ) (k r : P) :
    cov[fun ω => ∑ t ∈ obs j, c t * C.X j t k ω, fun ω => ∑ s ∈ obs i, d s * C.X i s r ω; Pr]
      = if j = i then (∑ t ∈ obs j, c t) * (∑ s ∈ obs j, d s) * Λ k r
          + (if k = r then σ2 k * ∑ t ∈ obs j, c t * d t / v j t k else 0) else 0 := by
  rw [covariance_fun_sum_fun_sum' (fun t ht => (C.memLp j t ht k).const_mul (c t))
    (fun s hs => (C.memLp i s hs r).const_mul (d s))]
  simp_rw [covariance_const_mul_left, covariance_const_mul_right]
  rw [sum_congr rfl fun t ht => sum_congr rfl fun s hs => by rw [C.cov j t ht i s hs k r]]
  split_ifs with h hkr
  · subst h hkr
    simp only [and_true, mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq, sum_mul, mul_sum]
    congr 1
    · rw [sum_comm]; exact sum_congr rfl fun t _ => sum_congr rfl fun s _ => by ring
    · exact sum_congr rfl fun t ht => by simp only [ht, ite_true]; ring
  · subst h
    simp only [hkr, and_false, ite_false, add_zero, sum_mul, mul_sum]
    rw [sum_comm]; exact sum_congr rfl fun t _ => sum_congr rfl fun s _ => by ring
  · simp

variable (hv : ∀ j, ∀ t ∈ obs j, ∀ k, 0 < v j t k) (hobs : ∀ j, (obs j).Nonempty)

include hv hobs in
/-- `E yⱼₖ = mₖ`. -/
theorem integral_y (j : J) (k : P) : Pr[y obs v C.X j k] = m k := by
  exact (C.slice k).integral_cohortMean (fun j t ht => hv j t ht k) hobs j ()

include hv hobs in
/-- **The chain-ladder ultimates per volume**: `cov(yⱼ, yᵢ) = δⱼᵢ(Λ + S̄ⱼ)`,
`S̄ⱼ = diag(σₖ²/vⱼₖ)`. -/
theorem cov_y (j i : J) (k r : P) :
    cov[y obs v C.X j k, y obs v C.X i r; Pr]
      = (if j = i then Λ k r else 0)
        + (if j = i then diagonal (fun q => σ2 q / vtot obs v j q) k r else 0) := by
  show cov[fun ω => ∑ t ∈ obs j, v j t k / vtot obs v j k * C.X j t k ω,
    fun ω => ∑ s ∈ obs i, v i s r / vtot obs v i r * C.X i s r ω; Pr] = _
  rw [C.cov_lin]
  by_cases h : j = i
  · subst h
    have h1 : ∀ q, ∑ t ∈ obs j, v j t q / vtot obs v j q = 1 := fun q => by
      rw [← sum_div]; exact div_self (vtot_pos hv hobs j q).ne'
    simp only [ite_true, h1, one_mul]
    by_cases hkr : k = r
    · subst hkr
      have h2 : ∑ t ∈ obs j, v j t k / vtot obs v j k * (v j t k / vtot obs v j k) / v j t k
          = 1 / vtot obs v j k := by
        rw [sum_congr rfl fun t ht => show v j t k / vtot obs v j k * (v j t k / vtot obs v j k)
            / v j t k = v j t k / vtot obs v j k / vtot obs v j k by
              field_simp [(hv j t ht k).ne'], ← sum_div, h1]
      simp only [ite_true, h2, diagonal_apply_eq]
      ring
    · simp only [hkr, ite_false, diagonal_apply_ne _ hkr]
  · simp [h]

variable [Fintype J]

omit [IsProbabilityMeasure Pr] in
lemma integrable_sigmaHat (k : P) : Integrable (sigmaHat obs v C.X k) Pr := by
  have hj : ∀ j, Integrable (fun ω => ∑ t ∈ obs j, v j t k * (C.X j t k ω - y obs v C.X j k ω) ^ 2)
      Pr := fun j => by
    refine integrable_finsetSum (obs j) (f := fun t ω => v j t k * (C.X j t k ω - y obs v C.X j k ω) ^ 2)
      fun t ht => ?_
    have h : Integrable (fun ω => (C.X j t k ω - y obs v C.X j k ω) ^ 2) Pr :=
      MemLp.integrable_sq (f := fun ω => C.X j t k ω - y obs v C.X j k ω)
        ((C.memLp j t ht k).sub (C.memLp_y j k))
    exact h.const_mul _
  have hs := (integrable_finsetSum univ (f := fun j ω =>
    ∑ t ∈ obs j, v j t k * (C.X j t k ω - y obs v C.X j k ω) ^ 2) fun j _ => hj j).const_mul
      (∑ j, ((#(obs j) : ℝ) - 1))⁻¹
  exact hs

include hv hobs in
/-- **The pooled noise estimate is unbiased**: `E σ̂ₖ² = σₖ²`, provided some month has two
development months (`Σⱼ(nⱼ − 1) ≠ 0`). -/
theorem sigmaHat_unbiased (hdf : ∑ j, ((#(obs j) : ℝ) - 1) ≠ 0) (k : P) :
    Pr[sigmaHat obs v C.X k] = σ2 k := by
  have h := (C.slice k).withinS_unbiased (fun j t ht => hv j t ht k) hobs hdf
  have e := congrFun (congrFun h ()) ()
  simp only [Matrix.of_apply] at e
  rw [← e]
  congr 1
  funext ω
  simp only [sigmaHat, LayerEstimation.withinS, LayerEstimation.withinSum, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul, sq]
  rfl

include hv hobs in
/-- **Finding 83's `Λ̂` is unbiased**: for any weights with `Σπ = 1`, `Σπ² ≠ 1`, and some month
with two development months, `E Λ̂ = Λ`. Distribution-free, given the pattern. -/
theorem lambdaHat_unbiased (π : J → ℝ) (hπ : ∑ j, π j = 1) (hπ2 : ∑ j, π j ^ 2 ≠ 1)
    (hdf : ∑ j, ((#(obs j) : ℝ) - 1) ≠ 0) :
    Matrix.of (fun k r => Pr[fun ω => lambdaHat obs v π C.X ω k r]) = Λ := by
  refine CoreVector.integral_correctedLambda (fun x => y obs v C.X x.1 x.2) m Λ
    (fun j i => if j = i then diagonal (fun q => σ2 q / vtot obs v j q) else 0)
    (fun x => C.memLp_y x.1 x.2) (fun x => C.integral_y hv hobs x.1 x.2)
    (fun j i k r => by rw [C.cov_y hv hobs]; by_cases h : j = i <;> simp [h])
    π hπ hπ2 _ (fun i l k r => ?_) (fun i l k r => ?_)
  · by_cases h : i = l
    · by_cases hkr : k = r
      · simp only [h, ite_true, noiseHat, hkr, diagonal_apply_eq]
        exact (C.integrable_sigmaHat r).div_const _
      · simp [h, noiseHat, diagonal_apply_ne _ hkr]
    · simp [h]
  · by_cases h : i = l
    · by_cases hkr : k = r
      · simp only [h, ite_true, noiseHat, hkr, diagonal_apply_eq]
        rw [integral_div, C.sigmaHat_unbiased hv hobs hdf]
      · simp [h, noiseHat, diagonal_apply_ne _ hkr]
    · simp [h]

end Slices

end Slices

/-- The months of a triangle of `S` accident months: month `j` is seen at the development months
`t` with `j + t < S`. -/
def triangleObs (S : ℕ) (j : Fin S) : Finset (Fin S) := univ.filter fun t => j.val + t.val < S

/-- **A triangle's degrees of freedom**: `Σⱼ(nⱼ − 1) = S(S − 1)/2`. -/
theorem triangle_df (S : ℕ) :
    ∑ j : Fin S, ((#(triangleObs S j) : ℝ) - 1) = S * (S - 1) / 2 := by
  have hc : ∀ j : Fin S, (#(triangleObs S j) : ℝ) - 1 = ((S - 1 - j.val : ℕ) : ℝ) := by
    intro j
    have hcard : #(triangleObs S j) = S - j.val := by
      have e : triangleObs S j = univ.filter fun t : Fin S => (t : ℕ) < S - j.val := by
        ext t; simp only [triangleObs, mem_filter, mem_univ, true_and]; omega
      rw [e, Fin.card_filter_val_lt, min_eq_right (Nat.sub_le _ _)]
    have hj := j.isLt
    rw [hcard, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  rw [sum_congr rfl fun j _ => hc j, ← Nat.cast_sum,
    Fin.sum_univ_eq_sum_range (fun i => S - 1 - i) S,
    sum_range_reflect (fun i => i) S]
  rcases Nat.eq_zero_or_pos S with h | h
  · subst h; simp
  · have e := Finset.sum_range_id_mul_two S
    have e' : ((∑ i ∈ range S, i : ℕ) : ℝ) * 2 = (S : ℝ) * ((S - 1 : ℕ) : ℝ) := by
      exact_mod_cast e
    rw [Nat.cast_sub (by omega)] at e'
    push_cast at e' ⊢
    linarith

end Credibility.SliceEstimation
