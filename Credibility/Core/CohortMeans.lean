import Credibility.Core.Blup
import Credibility.Models.Model
/-!
# The cost of aggregating cells to cohort means

The thesis predicts the level `μₖ` from the cohort means `μ̂ⱼ = Σₜ aⱼₜ μⱼₜ` (eq. (22), weights
eq. (23)). The cells `μⱼₜ` themselves, `J·T` numbers with covariance `K̄` of eq. (16)
(`cellCov`), could do better: when volume shares move over time, a cell-level predictor can
weight each period differently in each cohort and so hedge the period's correlated noise.

* `predMse_cohortMeans_eq_cells_add`: any unbiased rule on the cohort means loses against the
  best predictor from the cells exactly `(Ac - d*)ᵀK̄(Ac - d*)` (`A` the aggregation; Handbook
  `res:blup`).
* `cellCov_posDef`: `K̄ ≻ 0` when `ρ ≻ 0` (`ρ ⪰ 0` is not enough for the cells).
* `blup_cells_eq_aggMat_mulVec_blupWeight`, `predMse_blupWeight_eq_cells`: the loss is zero, and
  the cell-level best predictor *is* the thesis's best predictor on the cohort means, whenever
  `σᵢₜ/σⱼₜ` does not depend on `t` for every pair with `ρᵢⱼ ≠ 0`. This covers both cases of the
  conjecture: uncorrelated cohorts (`ρᵢⱼ = 0`, `i ≠ j`), and proportional volumes
  `wⱼₜ = uⱼpₜ` with `σⱼₜ² = sⱼ²/wⱼₜ` (then `σᵢₜ/σⱼₜ = (sᵢ/sⱼ)√(uⱼ/uᵢ)`).

The proof is the lifting lemma `Core.blup_eq_mulVec_blup_aggregate`: under the condition,
`K̄A` is constant over the periods of each cohort, so it lies in the range of the cohort
indicator, as do the target covariances `τ²δⱼₖ` and the design `1`.
-/

open Finset Matrix

namespace Credibility.Model

variable {J T : Type*} [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T]
variable (M : Model J T)

/-- The covariance `K̄` of the cells `μⱼₜ`, eq. (16), as a matrix over `J × T`. -/
def cellCov : Matrix (J × T) (J × T) ℝ := fun x y => M.obsCov x.1 y.1 x.2 y.2

/-- The aggregation to cohort means: `μ̂ⱼ = Σₜ aⱼₜ μⱼₜ = (Aᵀμ)ⱼ`, eq. (22). -/
noncomputable def aggMat : Matrix (J × T) J ℝ := fun x j => if x.1 = j then M.a j x.2 else 0

/-- The cohort indicator: cell `(i, t)` belongs to cohort `i`. -/
def cohortInd : Matrix (J × T) J ℝ := fun x j => if x.1 = j then 1 else 0

/-- `cov(μⱼₜ, μₖ) = τ²δⱼₖ`: the covariances of the cells with the target level `μₖ`. -/
def cellTarget (k : J) : J × T → ℝ := fun x => M.τ2 * if x.1 = k then 1 else 0

omit [Fintype J] [DecidableEq J] [DecidableEq T] in
/-- The weights of a cohort sum to one: the case `Tⱼ = T` of `Unequal.sum_a`. -/
lemma sum_a [Nonempty T] (j : J) : ∑ t, M.a j t = 1 := by
  classical
  have h := M.toUnequal.sum_a j
  rw [M.toUnequal_a] at h
  simpa [Model.toUnequal] using h

/-- The cohort means have covariance `AᵀK̄A = K`, eq. (21). -/
theorem aggMat_transpose_mul_cellCov_mul_aggMat : M.aggMatᵀ * M.cellCov * M.aggMat = M.K := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.mul_apply, transpose_apply, Fintype.sum_prod_type, aggMat, cellCov, K, ite_mul,
    zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
  simp only [ite_true, Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
  simp only [ite_true]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => by ring

omit [DecidableEq T] in
/-- `AᵀB = 1`: the weights of each cohort sum to one. -/
theorem aggMat_transpose_mul_cohortInd [Nonempty T] :
    M.aggMatᵀ * (cohortInd : Matrix (J × T) J ℝ) = 1 := by
  ext i j
  simp only [Matrix.mul_apply, transpose_apply, Fintype.sum_prod_type, aggMat, cohortInd, mul_ite,
    mul_one, mul_zero]
  by_cases h : i = j
  · subst h; simp [M.sum_a]
  · simp [Matrix.one_apply_ne h]
    intro h'; exact absurd h'.symm h

/-- `K̄A`, entry `((i, t), j)`: `σᵢₜσⱼₜρᵢⱼaⱼₜ + τ²δᵢⱼ`. -/
lemma cellCov_mul_aggMat_apply [Nonempty T] (i : J) (t : T) (j : J) :
    (M.cellCov * M.aggMat) (i, t) j
      = M.σ i t * M.σ j t * M.ρ i j * M.a j t + M.τ2 * if i = j then 1 else 0 := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, cellCov, aggMat, obsCov, mul_ite, mul_zero]
  rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk]) (by simp)]
  simp only [ite_true, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
    mem_univ, mul_one]
  by_cases h : i = j <;> simp [h, ← Finset.mul_sum, M.sum_a]

/-- Under the condition, `K̄A` is constant over the periods of each cohort. -/
lemma cellCov_mul_aggMat_apply_eq [Nonempty T]
    (hσ : ∀ i j t s, M.ρ i j ≠ 0 → M.σ i t * M.σ j s = M.σ i s * M.σ j t)
    (i : J) (t s : T) (j : J) :
    (M.cellCov * M.aggMat) (i, t) j = (M.cellCov * M.aggMat) (i, s) j := by
  rw [M.cellCov_mul_aggMat_apply, M.cellCov_mul_aggMat_apply]
  congr 1
  have e : ∀ u, M.σ i u * M.σ j u * M.ρ i j * M.a j u
      = M.ρ i j * (M.σ i u / M.σ j u) * (∑ x, (M.σ j x ^ 2)⁻¹)⁻¹ := by
    intro u
    have := (M.σ_pos j u).ne'
    simp only [a, invVarWeight]
    field_simp
  by_cases hρ : M.ρ i j = 0
  · simp [hρ]
  rw [e t, e s, (div_eq_div_iff (M.σ_pos j t).ne' (M.σ_pos j s).ne').2 (hσ i j t s hρ)]

omit [DecidableEq T] in
/-- `Aᵀℓ = τ²eₖ`: the cohort means covary with `μₖ` as in the thesis, `L = τ²I`. -/
lemma aggMat_transpose_mulVec_cellTarget [Nonempty T] (k : J) :
    M.aggMatᵀ *ᵥ M.cellTarget k = (M.τ2 • (1 : Matrix J J ℝ)) k := by
  funext i
  simp only [mulVec, dotProduct, transpose_apply, Fintype.sum_prod_type, aggMat, cellTarget,
    ite_mul, zero_mul]
  simp only [mul_ite, mul_one, mul_zero]
  by_cases h : i = k
  · subst h; simp [← Finset.sum_mul, M.sum_a]
  · simp [h, Matrix.one_apply_ne (Ne.symm h)]

omit [DecidableEq T] in
/-- The aggregation `A` is injective (`AᵀB = 1`). -/
lemma aggMat_mulVec_injective [Nonempty T] : Function.Injective M.aggMat.mulVec := by
  intro u v h
  have e : ∀ w, (M.aggMatᵀ * (cohortInd : Matrix (J × T) J ℝ))ᵀ *ᵥ w
      = (cohortInd : Matrix (J × T) J ℝ)ᵀ *ᵥ (M.aggMat *ᵥ w) := fun w => by
    rw [transpose_mul, transpose_transpose, mulVec_mulVec]
  have hu := e u
  have hv := e v
  rw [M.aggMat_transpose_mul_cohortInd, transpose_one, one_mulVec] at hu hv
  rw [hu, hv, h]

/-- The cells determine `K`: if `K̄ ≻ 0` then `K = AᵀK̄A ≻ 0`. -/
theorem K_posDef_of_cellCov [Nonempty T] (hK : M.cellCov.PosDef) : M.K.PosDef := by
  rw [← M.aggMat_transpose_mul_cellCov_mul_aggMat]
  simpa [conjTranspose_eq_transpose_of_trivial] using
    hK.conjTranspose_mul_mul_same M.aggMat_mulVec_injective

omit [DecidableEq T] in
/-- `Aᵀ1 = 1`. -/
lemma aggMat_transpose_mul_replicateCol [Nonempty T] :
    M.aggMatᵀ * replicateCol Unit (1 : J × T → ℝ) = replicateCol Unit (1 : J → ℝ) := by
  refine Matrix.ext fun i u => ?_
  simp only [Matrix.mul_apply, transpose_apply, Fintype.sum_prod_type, aggMat, replicateCol,
    of_apply, Pi.one_apply, mul_one]
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
  simp [M.sum_a]

/-- **Aggregating to cohort means has an exact price** (Handbook `res:blup`): any unbiased
rule `Σⱼ cⱼμ̂ⱼ` (`Σⱼ cⱼ = 1`) on the cohort means predicts `μₖ` with the error of the best
predictor from the cells plus exactly `(Ac - d*)ᵀK̄(Ac - d*)`, `A` the aggregation of eq. (22). -/
theorem predMse_cohortMeans_eq_cells_add [Nonempty T] (hK : M.cellCov.PosDef) (k : J)
    {c : J → ℝ} (hc : ∑ j, c j = 1) :
    Core.predMse M.K ((M.τ2 • (1 : Matrix J J ℝ)) k) M.τ2 c
      = Core.predMse M.cellCov (M.cellTarget k) M.τ2
          (Core.blup M.cellCov (replicateCol Unit (1 : J × T → ℝ)) (M.cellTarget k) 1)
        + (M.aggMat *ᵥ c - Core.blup M.cellCov (replicateCol Unit 1) (M.cellTarget k) 1)
          ⬝ᵥ (M.cellCov *ᵥ (M.aggMat *ᵥ c
            - Core.blup M.cellCov (replicateCol Unit 1) (M.cellTarget k) 1)) := by
  have : Nonempty J := ⟨k⟩
  have hX : Function.Injective (replicateCol Unit (1 : J × T → ℝ)).mulVec :=
    Core.replicateCol_one_mulVec_injective
  have hℓ := M.aggMat_transpose_mulVec_cellTarget k
  have hc' : (M.aggMatᵀ * replicateCol Unit (1 : J × T → ℝ))ᵀ *ᵥ c = 1 := by
    rw [Core.transpose_mul_mulVec, Core.replicateCol_one_transpose_mulVec]
    funext u
    simp only [Pi.one_apply, mulVec, dotProduct, aggMat, Fintype.sum_prod_type, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [← Finset.sum_mul, M.sum_a, one_mul, hc]
  have h := Core.predMse_aggregate_eq_blup_add hK hX (M.cellTarget k) M.τ2 1 M.aggMat hc'
  rwa [M.aggMat_transpose_mul_cellCov_mul_aggMat, hℓ] at h

/-- **Cohort means lose nothing when the noise keeps its shape across correlated cohorts**:
if `σᵢₜ/σⱼₜ` does not depend on `t` whenever `ρᵢⱼ ≠ 0` (uncorrelated cohorts, or proportional
volumes `wⱼₜ = uⱼpₜ`), the best linear unbiased predictor of `μₖ` from all `J·T` cells is the
best one from the cohort means, lifted: `d* = A d*_K` with `d*_K = Core.blupWeight K (τ²I) k`. -/
theorem blup_cells_eq_aggMat_mulVec_blupWeight [Nonempty T] (hK : M.cellCov.PosDef)
    (hσ : ∀ i j t s, M.ρ i j ≠ 0 → M.σ i t * M.σ j s = M.σ i s * M.σ j t) (k : J) :
    Core.blup M.cellCov (replicateCol Unit (1 : J × T → ℝ)) (M.cellTarget k) 1
      = M.aggMat *ᵥ Core.blupWeight M.K (M.τ2 • 1) k := by
  have : Nonempty J := ⟨k⟩
  let t₀ := Classical.arbitrary T
  let N : Matrix J J ℝ := fun i j => (M.cellCov * M.aggMat) (i, t₀) j
  have hKA : M.cellCov * M.aggMat = (cohortInd : Matrix (J × T) J ℝ) * N := by
    refine Matrix.ext fun x j => ?_
    have e : ((cohortInd : Matrix (J × T) J ℝ) * N) x j = N x.1 j := by
      rw [Matrix.mul_apply, Finset.sum_eq_single x.1
        (fun b _ hb => by simp [cohortInd, Ne.symm hb]) (by simp)]
      simp [cohortInd]
    rw [e]
    exact M.cellCov_mul_aggMat_apply_eq hσ x.1 x.2 t₀ j
  have hℓ : M.cellTarget k
      = (cohortInd : Matrix (J × T) J ℝ) *ᵥ (M.τ2 • (1 : Matrix J J ℝ)) k := by
    funext x
    rw [mulVec, dotProduct, Finset.sum_eq_single x.1 (fun b _ hb => by simp [cohortInd, Ne.symm hb])
      (by simp)]
    by_cases h : x.1 = k
    · simp [cohortInd, cellTarget, h]
    · simp [cohortInd, cellTarget, h, Matrix.one_apply_ne (Ne.symm h)]
  have hXB : replicateCol Unit (1 : J × T → ℝ)
      = (cohortInd : Matrix (J × T) J ℝ) * replicateCol Unit (1 : J → ℝ) := by
    refine Matrix.ext fun x u => ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single x.1 (fun b _ hb => by simp [cohortInd, Ne.symm hb])
      (by simp)]
    simp [cohortInd, replicateCol]
  have hAB : IsUnit (M.aggMatᵀ * (cohortInd : Matrix (J × T) J ℝ)) := by
    rw [M.aggMat_transpose_mul_cohortInd]; exact isUnit_one
  rw [Core.blup_eq_mulVec_blup_aggregate hK Core.replicateCol_one_mulVec_injective _ _ hKA hℓ hXB
    hAB, M.aggMat_transpose_mul_cellCov_mul_aggMat, M.aggMat_transpose_mul_replicateCol,
    M.aggMat_transpose_mulVec_cellTarget, Core.blupWeight_eq_blup (M.K_posDef_of_cellCov hK)]

/-- …so then the thesis's best predictor on the cohort means has the error of the best
predictor from the cells. -/
theorem predMse_blupWeight_eq_cells [Nonempty T] (hK : M.cellCov.PosDef)
    (hσ : ∀ i j t s, M.ρ i j ≠ 0 → M.σ i t * M.σ j s = M.σ i s * M.σ j t) (k : J) :
    Core.predMse M.K ((M.τ2 • (1 : Matrix J J ℝ)) k) M.τ2 (Core.blupWeight M.K (M.τ2 • 1) k)
      = Core.predMse M.cellCov (M.cellTarget k) M.τ2
          (Core.blup M.cellCov (replicateCol Unit (1 : J × T → ℝ)) (M.cellTarget k) 1) := by
  rw [M.blup_cells_eq_aggMat_mulVec_blupWeight hK hσ k, ← Core.predMse_mulVec,
    M.aggMat_transpose_mul_cellCov_mul_aggMat, M.aggMat_transpose_mulVec_cellTarget]

/-- The quadratic form of `K̄`: one `ρ`-form per period plus `τ²` times the squared cohort sums. -/
lemma dotProduct_cellCov_mulVec (x : J × T → ℝ) :
    x ⬝ᵥ (M.cellCov *ᵥ x) = ∑ t, (fun j => M.σ j t * x (j, t)) ⬝ᵥ
        (of M.ρ *ᵥ fun j => M.σ j t * x (j, t)) + M.τ2 * ∑ j, (∑ t, x (j, t)) ^ 2 := by
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, cellCov, obsCov, of_apply, add_mul,
    mul_add, Finset.sum_add_distrib, Finset.mul_sum, sq]
  congr 1
  · simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm, Finset.sum_eq_single i (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp only [ite_true, mul_one, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring

/-- **`K̄ ≻ 0`** when the correlations `ρ` are positive definite (with `ρ` only semidefinite the
cells can be singular: two perfectly correlated cohorts, two periods). -/
theorem cellCov_posDef (hρ : (of M.ρ).PosDef) : M.cellCov.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (Matrix.IsHermitian.ext fun x y => ?_) fun x hx => ?_
  · simp only [cellCov, obsCov, star_trivial, M.ρ_symm y.1 x.1, eq_comm (a := y.2),
      eq_comm (a := y.1)]
    ring
  simp only [star_trivial]
  rw [M.dotProduct_cellCov_mulVec]
  obtain ⟨⟨j, t⟩, hjt⟩ := Function.ne_iff.1 hx
  have hy : (fun i => M.σ i t * x (i, t)) ≠ 0 := fun h =>
    hjt (by simpa [(M.σ_pos j t).ne'] using congrFun h j)
  have h1 : 0 < (fun i => M.σ i t * x (i, t)) ⬝ᵥ (of M.ρ *ᵥ fun i => M.σ i t * x (i, t)) := by
    simpa using hρ.dotProduct_mulVec_pos hy
  have h2 : ∀ s, 0 ≤ (fun i => M.σ i s * x (i, s)) ⬝ᵥ (of M.ρ *ᵥ fun i => M.σ i s * x (i, s)) :=
    fun s => by simpa using hρ.posSemidef.dotProduct_mulVec_nonneg (fun i => M.σ i s * x (i, s))
  have h3 : 0 ≤ M.τ2 * ∑ j, (∑ t, x (j, t)) ^ 2 :=
    mul_nonneg M.τ2_pos.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h4 := Finset.single_le_sum (fun s _ => h2 s) (Finset.mem_univ t)
  linarith

end Credibility.Model
