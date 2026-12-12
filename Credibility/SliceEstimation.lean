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

**As Core instances** (`notes/unification.md` §3 U1; section "The estimators as Core instances"):
the data are indexed by the observed cells × slices (`LayerEstimation.Idx`), the mean is `Xβ` (a
level per slice) and the covariance is linear in `(Λ, σ²)` (`sliceCov_eq_linCov`). Both estimators
are quadratic forms of that kind: `sigmaHatI_unbiased` (`σ̂ₖ²`, via slice `k` as a one-layer
`LayerEstimation.Cells`) and `lambdaHatSI_unbiased` (`Λ̂`, any weights), the spread being
`Core.unbiasedMean_weighted_spread` over the months (`spreadSI_unbiased`). Not of that form: the
chain-ladder ultimates `yⱼₖ` themselves (linear in the cells, inputs of `Λ̂`).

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

/-! ### The estimators as Core instances (part D)

Both estimators are quadratic forms in the cells with mean `Xβ` (a level `mₖ` per slice) and a
covariance table linear in `(Λ, σ²)` (`sliceCov_eq_linCov`), so `Core.UnbiasedMean`
(`CoreHenderson`) applies; the data live on `LayerEstimation.Idx` (observed cells × slices).
* `σ̂ₖ²` reads slice `k` only, and slice `k` is a one-layer `LayerEstimation.Cells` (`Slices.slice`):
  `sigmaHatI` is `LayerEstimation.withinSI` of it, and `sigmaHatI_unbiased` is
  `withinSI_unbiased_common` restricted to the sub-index (`Core.UnbiasedMean.comap`).
* `Λ̂` (any weights) needs all slices at once with a volume per slice, so `LayerEstimation.layerCov`
  (one volume per cell) does not hold the data: the table is `sliceCov`. Its spread of the `yⱼ`
  is `Core.unbiasedMean_weighted_spread` over the months (`spreadSI_unbiased`), its noise
  correction is `σ̂ₖ²` (`sigmaHatI_unbiased`), so `lambdaHatSI_unbiased` is a sum of the two.
* `lambdaHat_unbiased` and `sigmaHat_unbiased` keep their proofs: the index needs `Fintype P`
  (`sigmaHat_unbiased` is the case `P = Unit` of `LayerEstimation.withinS_unbiased` already).
  `sigmaHat_eq_sigmaHatI` and `lambdaHat_eq_lambdaHatSI` tie the definitions to the instances;
  with `UnbiasedMean.integral_eq` they give the moment statements when `P` is finite.
* Not of that form: the ultimates `yⱼₖ` (linear in the cells, an input of `Λ̂`). -/

section CoreInstances

open LayerEstimation (Idx idx)

variable [DecidableEq J] [DecidableEq T] [Fintype J] [Fintype P] [DecidableEq P]
  (obs : J → Finset T) (v : J → T → P → ℝ)

/-- **The covariance table of `Slices`** on the index: `cov(Xⱼₜₖ, Xᵢₛᵣ) = δⱼᵢ(Λₖᵣ + δₜₛδₖᵣσₖ²/vⱼₜₖ)`.
Linear in `(Λ, σ²)`: `sliceCov_eq_linCov`. -/
noncomputable def sliceCov (Λ : Matrix P P ℝ) (σ2 : P → ℝ) : Idx obs P → Idx obs P → ℝ :=
  fun x y => if x.1 = y.1 then Λ x.2.2 y.2.2
    + (if (x.2.1 : T) = y.2.1 ∧ x.2.2 = y.2.2 then σ2 x.2.2 / v x.1 x.2.1 x.2.2 else 0) else 0

/-- Slice `k` as a sub-index: its cells `(j, t)` are the entries `(j, t, k)`. -/
def sliceIdx (k : P) : Idx obs Unit → Idx obs P := fun x => idx x.1 x.2.1 k

omit [Fintype J] [Fintype P] in
/-- The table of slice `k` is the table of a one-layer `LayerEstimation.Cells` with volumes
`vⱼₜₖ`. -/
lemma sliceCov_sliceIdx (Λ : Matrix P P ℝ) (σ2 : P → ℝ) (k : P) (x y : Idx obs Unit) :
    sliceCov obs v Λ σ2 (sliceIdx obs k x) (sliceIdx obs k y)
      = LayerEstimation.layerCov obs (fun j t => v j t k) (fun _ _ => Λ k k) (fun _ _ => σ2 k)
          x y := by
  simp [sliceCov, sliceIdx, idx, LayerEstimation.layerCov]

omit [DecidableEq J] [DecidableEq T] [Fintype J] [Fintype P] in
/-- The design restricted to slice `k`: one level, `commonDesign` of one layer, times the
inclusion of that level among the slices'. -/
lemma commonDesign_submatrix (k : P) :
    (LayerEstimation.commonDesign obs : Matrix (Idx obs P) P ℝ).submatrix (sliceIdx obs k) id
      = (LayerEstimation.commonDesign obs : Matrix (Idx obs Unit) Unit ℝ)
        * (Matrix.of (fun (_ : Unit) (b : P) => if k = b then 1 else 0) : Matrix Unit P ℝ) := by
  ext x b
  simp [LayerEstimation.commonDesign, sliceIdx, idx, Matrix.mul_apply]

/-- `σ̂ₖ²` of data on the index: `LayerEstimation.withinSI` of slice `k`
(`sigmaHat_eq_sigmaHatI`). -/
noncomputable def sigmaHatI (y : Idx obs P → ℝ) (k : P) : ℝ :=
  LayerEstimation.withinSI obs (fun j t => v j t k) (fun x => y (sliceIdx obs k x)) () ()

/-- The tables `Vₗ` of the parameters `l`: `Λₖᵣ` (`l = inl (k, r)`) and `σₖ²` (`l = inr k`). -/
noncomputable def sliceV : P × P ⊕ P → Matrix (Idx obs P) (Idx obs P) ℝ :=
  Sum.elim
    (fun kr => Matrix.of fun x y => if x.1 = y.1 ∧ x.2.2 = kr.1 ∧ y.2.2 = kr.2 then 1 else 0)
    (fun k => Matrix.of fun x y =>
      if x.1 = y.1 ∧ x.2.2 = k ∧ y.2.2 = k ∧ (x.2.1 : T) = y.2.1 then 1 / v x.1 x.2.1 k else 0)

/-- The parameters `θₗ`: the entries of `Λ` and the noise variances `σₖ²`. -/
def sliceParam (Λ : Matrix P P ℝ) (σ2 : P → ℝ) : P × P ⊕ P → ℝ :=
  Sum.elim (fun kr => Λ kr.1 kr.2) σ2

omit [Fintype J] in
/-- **The covariance is linear in the parameters**: `sliceCov = Σₗ θₗVₗ` (`Core.linCov`), the form
`Core.henderson_unbiased` and `Core.UnbiasedMean` are about. -/
theorem sliceCov_eq_linCov (Λ : Matrix P P ℝ) (σ2 : P → ℝ) :
    sliceCov obs v Λ σ2 = Core.linCov (sliceV obs v) (sliceParam Λ σ2) := by
  funext x y
  simp only [Core.linCov, sliceV, sliceParam, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Sum.elim_inl, Sum.elim_inr, Matrix.of_apply, sliceCov]
  by_cases h : x.1 = y.1
  · simp only [h, ite_true, mul_ite, ite_and, div_eq_mul_inv, mul_one, mul_zero, sum_ite_eq,
      mem_univ, one_mul]
    by_cases h1 : (x.2.1 : T) = y.2.1 <;> by_cases h2 : x.2.2 = y.2.2
    · simp [h1, h2]
    · simp [h1, h2, Ne.symm h2]
    · simp [h1, h2]
    · simp [h1, Ne.symm h2]
  · simp [h]

variable {obs v}

/-- **`σ̂ₖ²` is unbiased** (`Core.UnbiasedMean`): `E σ̂ₖ² = σₖ²` under the table `sliceCov` and a
level per slice, whatever `Λ`. Slice `k` is a one-layer `Cells`: this is
`LayerEstimation.withinSI_unbiased_common` on the sub-index (`Core.UnbiasedMean.comap`). -/
theorem sigmaHatI_unbiased (hv : ∀ j, ∀ t ∈ obs j, ∀ k, 0 < v j t k)
    (hobs : ∀ j, (obs j).Nonempty) (hdf : ∑ j, ((#(obs j) : ℝ) - 1) ≠ 0)
    (Λ : Matrix P P ℝ) (σ2 : P → ℝ) (k : P) :
    Core.UnbiasedMean (sliceCov obs v Λ σ2) (LayerEstimation.commonDesign obs)
      (fun y => sigmaHatI obs v y k) (σ2 k) := by
  have h := (LayerEstimation.withinSI_unbiased_common (P := Unit) (obs := obs)
    (v := fun j t => v j t k) (fun j t ht => hv j t ht k) hobs hdf (fun _ _ => Λ k k)
    (fun _ _ => σ2 k) () ()).of_mul (Matrix.of (fun (_ : Unit) (b : P) => if k = b then 1 else 0))
  rw [← commonDesign_submatrix] at h
  exact Core.UnbiasedMean.comap (sliceIdx obs k) h
    (fun x y => sliceCov_sliceIdx obs v Λ σ2 k x y)

/-! #### The spread of the chain-ladder ultimates -/

section Spread

variable (obs v)

/-- The chain-ladder ultimate `yⱼₖ = Σₜ (vⱼₜₖ/vⱼₖ)Xⱼₜₖ` as a linear form `ymvᵀy` in the data. -/
noncomputable def ymv (j : J) (k : P) : Idx obs P → ℝ := fun x =>
  if x.1 = j ∧ x.2.2 = k then v j x.2.1 k / vtot obs v j k else 0

omit [Fintype J] [Fintype P] in
/-- The table at two entries. -/
lemma sliceCov_idx (Λ : Matrix P P ℝ) (σ2 : P → ℝ) (j i : J) (t : ↥(obs j)) (s : ↥(obs i))
    (k r : P) :
    sliceCov obs v Λ σ2 (idx j t k) (idx i s r)
      = if j = i then Λ k r + (if (t : T) = s ∧ k = r then σ2 k / v j t k else 0) else 0 := rfl

omit [DecidableEq T] in
/-- Applying the form of `yⱼₖ` to anything: a weighted sum over the month's cells in slice `k`. -/
lemma sum_ymv (j : J) (k : P) (h : Idx obs P → ℝ) :
    ∑ x, ymv obs v j k x * h x = ∑ t : ↥(obs j), v j t k / vtot obs v j k * h (idx j t k) := by
  rw [Fintype.sum_sigma, sum_eq_single j]
  · rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_eq_single k]
    · simp [ymv, idx]
    · intro q _ hq; simp [ymv, hq]
    · simp
  · intro i _ hi
    refine sum_eq_zero fun z _ => ?_
    simp [ymv, hi]
  · simp

/-- `yⱼₖ` of data on the index (`y_eq_yI`). -/
noncomputable def yI (y : Idx obs P → ℝ) (j : J) (k : P) : ℝ :=
  ∑ t : ↥(obs j), v j t k / vtot obs v j k * y (idx j t k)

variable {obs v}
  (hv : ∀ j, ∀ t ∈ obs j, ∀ k, 0 < v j t k) (hobs : ∀ j, (obs j).Nonempty)

omit [DecidableEq J] [DecidableEq T] [Fintype J] [DecidableEq P] [Fintype P] in
include hv hobs in
/-- The weights of `yⱼₖ` add to one. -/
lemma sum_ymv_one (j : J) (k : P) : ∑ t : ↥(obs j), v j t k / vtot obs v j k = 1 := by
  rw [← sum_div, LayerEstimation.sum_coe_vtot (v := fun j t => v j t k) j]
  exact div_self (vtot_pos hv hobs j k).ne'

include hv hobs in
/-- **The covariance of the chain-ladder ultimates, at table level**:
`cov(yⱼₖ, yᵢᵣ) = δⱼᵢ(Λₖᵣ + δₖᵣσₖ²/vⱼₖ)`. -/
lemma bil_ymv (Λ : Matrix P P ℝ) (σ2 : P → ℝ) (j i : J) (k r : P) :
    Core.bil (sliceCov obs v Λ σ2) (ymv obs v j k) (ymv obs v i r)
      = if j = i then Λ k r + (if k = r then σ2 k / vtot obs v j k else 0) else 0 := by
  unfold Core.bil
  have h1 : ∀ x : Idx obs P, ∑ y, ymv obs v j k x * ymv obs v i r y * sliceCov obs v Λ σ2 x y
      = ymv obs v j k x * ∑ s : ↥(obs i), v i s r / vtot obs v i r
          * sliceCov obs v Λ σ2 x (idx i s r) := by
    intro x
    rw [← sum_ymv obs v i r (fun y => sliceCov obs v Λ σ2 x y), mul_sum]
    exact sum_congr rfl fun y _ => by ring
  simp_rw [h1]
  rw [sum_ymv obs v j k (fun x => ∑ s : ↥(obs i), v i s r / vtot obs v i r
    * sliceCov obs v Λ σ2 x (idx i s r))]
  simp only [sliceCov_idx]
  by_cases h : j = i
  · subst h
    simp only [ite_true]
    by_cases hkr : k = r
    · subst hkr
      have hV := (vtot_pos hv hobs j k).ne'
      have inner : ∀ t : ↥(obs j), ∑ s : ↥(obs j), v j s k / vtot obs v j k
          * (Λ k k + if (t : T) = s ∧ k = k then σ2 k / v j t k else 0)
          = Λ k k + v j t k / vtot obs v j k * (σ2 k / v j t k) := by
        intro t
        have := (hv j t t.2 k).ne'
        simp only [mul_add, sum_add_distrib, ← sum_mul, sum_ymv_one hv hobs j k, one_mul,
          and_true, Subtype.coe_inj, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
      refine (sum_congr rfl fun (t : ↥(obs j)) _ =>
        congrArg (fun z => v j t k / vtot obs v j k * z) (inner t)).trans ?_
      have hVk : ∑ t : ↥(obs j), v j t k = vtot obs v j k :=
        LayerEstimation.sum_coe_vtot (v := fun j t => v j t k) j
      have h2 : ∑ t : ↥(obs j), v j t k / vtot obs v j k * (v j t k / vtot obs v j k
          * (σ2 k / v j t k)) = σ2 k / vtot obs v j k := by
        rw [sum_congr rfl fun (t : ↥(obs j)) _ => show v j t k / vtot obs v j k
            * (v j t k / vtot obs v j k * (σ2 k / v j t k)) = σ2 k / vtot obs v j k ^ 2 * v j t k by
          have := (hv j t t.2 k).ne'
          field_simp, ← mul_sum, hVk]
        field_simp
      simp only [mul_add, sum_add_distrib, h2, ← sum_mul, sum_ymv_one hv hobs j k, one_mul,
        ite_true]
    · simp only [hkr, and_false, ite_false, add_zero, ← sum_mul, sum_ymv_one hv hobs j r, one_mul]
      simp only [sum_ymv_one hv hobs j k, one_mul]
  · simp [h]

variable (obs v) in
/-- The spread `Σⱼ πⱼ(yⱼ − ȳ)(yⱼ − ȳ)ᵀ`, `ȳ = Σπⱼyⱼ`, of the chain-ladder ultimates, entry
`(k, r)`, for data on the index (`CoreVector.spread`, `lambdaHat_eq_lambdaHatSI`). -/
noncomputable def spreadSI (π : J → ℝ) (y : Idx obs P → ℝ) (k r : P) : ℝ :=
  ∑ j, π j * ((yI obs v y j k - ∑ i, π i * yI obs v y i k)
    * (yI obs v y j r - ∑ i, π i * yI obs v y i r))

omit [DecidableEq T] in
include hv hobs in
/-- The design sees no difference between two months' ultimates: both are unbiased for the level
`mₖ`. -/
lemma commonDesign_ymv (j i : J) (k : P) :
    (LayerEstimation.commonDesign obs : Matrix (Idx obs P) P ℝ)ᵀ
      *ᵥ (ymv obs v j k - ymv obs v i k) = 0 := by
  ext b
  have e : ∀ l, ∑ x, LayerEstimation.commonDesign obs x b * ymv obs v l k x
      = if k = b then 1 else 0 := by
    intro l
    rw [sum_congr rfl fun x _ => mul_comm (LayerEstimation.commonDesign obs x b) (ymv obs v l k x),
      sum_ymv obs v l k (fun x => LayerEstimation.commonDesign obs x b)]
    have : ∀ t : ↥(obs l), LayerEstimation.commonDesign obs (idx l t k) b
        = if k = b then (1 : ℝ) else 0 := fun t => rfl
    simp only [this, ← sum_mul, sum_ymv_one hv hobs l k, one_mul]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.sub_apply, mul_sub,
    sum_sub_distrib, Pi.zero_apply]
  rw [e j, e i, sub_self]

include hv hobs in
/-- **The spread of the chain-ladder ultimates is an unbiased quadratic form** under a level per
slice, for weights `Σπ = 1`: mean `Σⱼ πⱼ(1 − πⱼ)(Λ + S̄ⱼ)ₖᵣ`, `S̄ⱼ = diag(σₖ²/vⱼₖ)`. The case of
`Core.unbiasedMean_weighted_spread` with the months' ultimates as the estimates. -/
theorem spreadSI_unbiased (π : J → ℝ) (hπ : ∑ j, π j = 1) (Λ : Matrix P P ℝ) (σ2 : P → ℝ)
    (k r : P) :
    Core.UnbiasedMean (sliceCov obs v Λ σ2) (LayerEstimation.commonDesign obs)
      (fun y => spreadSI obs v π y k r)
      ((∑ j, π j * (1 - π j)) * Λ k r
        + (if k = r then ∑ j, π j * (1 - π j) * (σ2 k / vtot obs v j k) else 0)) := by
  have h := Core.unbiasedMean_weighted_spread (sliceCov obs v Λ σ2)
    (LayerEstimation.commonDesign obs) π 1 hπ one_ne_zero (fun j => ymv obs v j k)
    (fun j => ymv obs v j r) (fun j i => commonDesign_ymv hv hobs j i k)
  refine h.congr (fun y => ?_) ?_
  · simp only [sum_ymv, div_one]; rfl
  · obtain ⟨A, hA⟩ : ∃ A : J → ℝ,
        ∀ j, A j = Λ k r + (if k = r then σ2 k / vtot obs v j k else 0) := ⟨_, fun _ => rfl⟩
    have hb : ∀ t s, Core.bil (sliceCov obs v Λ σ2) (ymv obs v t k) (ymv obs v s r)
        = if t = s then A t else 0 := fun t s => by rw [bil_ymv hv hobs, hA]
    simp only [Core.bil_sub_sub, hb, ite_true]
    have key : ∀ t s, π t * π s * (A t - (if t = s then A t else 0) - (if s = t then A s else 0)
        + A s) = π t * π s * A t + π t * π s * A s - (if t = s then 2 * (π t * π t * A t) else 0) := by
      intro t s
      by_cases h : t = s
      · subst h; simp; ring
      · simp [h, Ne.symm h]; ring
    simp only [key, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, hπ, sum_ite_eq,
      mem_univ, ite_true]
    have e : ∑ x, ∑ x1, π x * π x1 * A x1 = ∑ x, π x * A x := by
      simp only [mul_assoc, ← mul_sum, ← sum_mul, hπ, one_mul]
    have hR : ∑ j, π j * (1 - π j) * A j = (∑ j, π j * (1 - π j)) * Λ k r
        + (if k = r then ∑ j, π j * (1 - π j) * (σ2 k / vtot obs v j k) else 0) := by
      simp only [hA, mul_add, sum_add_distrib, ← sum_mul]
      congr 1
      by_cases hkr : k = r <;> simp [hkr]
    have hS : ∑ j, π j * (1 - π j) * A j = ∑ x, π x * A x - ∑ i, π i * π i * A i := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
    rw [e, ← hR, hS]
    simp only [mul_one]
    ring

end Spread

section Lambda

variable (obs v) in
/-- `Λ̂ₖᵣ` of data on the index: `(Σπⱼ(1 − πⱼ))⁻¹ (spread − δₖᵣ(Σⱼπⱼ(1 − πⱼ)/vⱼₖ) σ̂ₖ²)`, the spread of
the ultimates less the estimated noise `Σπⱼ(1 − πⱼ)Ŝ̄ⱼ` (`lambdaHat_eq_lambdaHatSI`). -/
noncomputable def lambdaHatSI (π : J → ℝ) (y : Idx obs P → ℝ) (k r : P) : ℝ :=
  (∑ j, π j * (1 - π j))⁻¹ * (spreadSI obs v π y k r
    - (if k = r then (∑ j, π j * (1 - π j) / vtot obs v j k) * sigmaHatI obs v y k else 0))

variable (hv : ∀ j, ∀ t ∈ obs j, ∀ k, 0 < v j t k) (hobs : ∀ j, (obs j).Nonempty)

include hv hobs in
/-- **Finding 83's `Λ̂` is unbiased** (`Core.UnbiasedMean`), for any weights with `Σπ = 1`,
`Σπ² ≠ 1`, and some month with two development months: the spread of the ultimates
(`spreadSI_unbiased`) less the noise correction `σ̂ₖ²` (`sigmaHatI_unbiased`). -/
theorem lambdaHatSI_unbiased (π : J → ℝ) (hπ : ∑ j, π j = 1) (hπ2 : ∑ j, π j ^ 2 ≠ 1)
    (hdf : ∑ j, ((#(obs j) : ℝ) - 1) ≠ 0) (Λ : Matrix P P ℝ) (σ2 : P → ℝ) (k r : P) :
    Core.UnbiasedMean (sliceCov obs v Λ σ2) (LayerEstimation.commonDesign obs)
      (fun y => lambdaHatSI obs v π y k r) (Λ k r) := by
  have hD : ∑ j, π j * (1 - π j) ≠ 0 := by
    have : ∑ j, π j * (1 - π j) = 1 - ∑ j, π j ^ 2 := by
      simp only [mul_sub, mul_one, sum_sub_distrib, hπ, sq]
    rw [this]; exact sub_ne_zero.2 (Ne.symm hπ2)
  have hs := spreadSI_unbiased hv hobs π hπ Λ σ2 k r
  by_cases hkr : k = r
  · subst hkr
    have hE : ∑ j, π j * (1 - π j) * (σ2 k / vtot obs v j k)
        = (∑ j, π j * (1 - π j) / vtot obs v j k) * σ2 k := by
      rw [sum_mul]; exact sum_congr rfl fun j _ => by ring
    refine ((hs.add ((sigmaHatI_unbiased hv hobs hdf Λ σ2 k).const_mul
      (-(∑ j, π j * (1 - π j) / vtot obs v j k)))).const_mul
      (∑ j, π j * (1 - π j))⁻¹).congr (fun y => ?_) ?_
    · simp only [lambdaHatSI, ite_true]; ring
    · simp only [ite_true, hE]
      field_simp
      ring
  · refine (hs.const_mul (∑ j, π j * (1 - π j))⁻¹).congr (fun y => ?_) ?_
    · simp only [lambdaHatSI, hkr, ite_false, sub_zero]
    · simp only [hkr, ite_false, add_zero]
      field_simp

end Lambda

section Link

omit [MeasurableSpace Ω] [DecidableEq J] [DecidableEq T] [Fintype P] [DecidableEq P] in
/-- `σ̂ₖ²` is `sigmaHatI` of the cells. -/
lemma sigmaHat_eq_sigmaHatI (X : J → T → P → Ω → ℝ) (k : P) (ω : Ω) :
    sigmaHat obs v X k ω = sigmaHatI obs v (LayerEstimation.cellData X ω) k := by
  have e := LayerEstimation.withinS_eq (obs := obs) (v := fun j t => v j t k)
    (fun j t (_ : Unit) => X j t k) ω () ()
  have e2 : sigmaHat obs v X k ω = LayerEstimation.withinS obs (fun j t => v j t k)
      (fun j t (_ : Unit) => X j t k) ω () () := by
    simp only [sigmaHat, LayerEstimation.withinS, LayerEstimation.withinSum, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, sq]
    rfl
  rw [e2, e]
  rfl

omit [MeasurableSpace Ω] [DecidableEq J] [DecidableEq T] [Fintype J] [DecidableEq P] [Fintype P] in
/-- `yⱼₖ` is `yI` of the cells. -/
lemma y_eq_yI (X : J → T → P → Ω → ℝ) (j : J) (k : P) (ω : Ω) :
    y obs v X j k ω = yI obs v (LayerEstimation.cellData X ω) j k :=
  (sum_coe_sort (obs j) fun t => v j t k / vtot obs v j k * X j t k ω).symm

omit [MeasurableSpace Ω] [DecidableEq T] [Fintype P] in
/-- **`Λ̂` is `lambdaHatSI` of the cells**, for weights with `Σπ = 1` (by `lambdaHat_eq`). -/
lemma lambdaHat_eq_lambdaHatSI (π : J → ℝ) (hπ : ∑ j, π j = 1) (X : J → T → P → Ω → ℝ) (ω : Ω)
    (k r : P) :
    lambdaHat obs v π X ω k r = lambdaHatSI obs v π (LayerEstimation.cellData X ω) k r := by
  rw [lambdaHat_eq obs v π hπ X ω]
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Matrix.sum_apply, noiseHat,
    diagonal_apply, lambdaHatSI, spreadSI, CoreVector.spread, Matrix.of_apply, y_eq_yI,
    sigmaHat_eq_sigmaHatI]
  congr 2
  by_cases hkr : k = r
  · subst hkr
    simp only [ite_true]
    rw [sum_mul]
    exact sum_congr rfl fun j _ => by ring
  · simp [hkr]

end Link

end CoreInstances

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
