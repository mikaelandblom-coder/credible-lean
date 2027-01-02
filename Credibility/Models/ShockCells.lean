import Credibility.Core.CohortMeans
import Credibility.Models.Shock
import Credibility.Reserving.PooledPattern
/-!
# Cohort means under a common shock: when they lose nothing (article 3, Corollary 3.2(b))

The cells `μⱼₜ` of the shock model (`Shock`, Finding 23) have covariance
`K̄_{(i,s),(j,t)} = δₛₜ(Cᵢⱼ + δᵢⱼsⱼ²/wⱼₜ) + τ²δᵢⱼ` (`cellCov`), positive definite for every
`C ⪰ 0` (`cellCov_posDef`). For cohort weights `a` summing to one, the cohort means have
covariance `Shock.K a` (`cohortAgg_transpose_mul_cellCov_mul_cohortAgg`).

* `cellCov_mul_cohortAgg_apply`: `(K̄A)_{(i,s),j} = τ²δᵢⱼ + aⱼₛ(Cᵢⱼ + δᵢⱼsⱼ²/wⱼₛ)`.
* `cellCov_mul_cohortAgg_const_iff`: `K̄A` is constant over periods iff each cohort's weighted
  cell variance `aⱼₜ(Cⱼⱼ + sⱼ²/wⱼₜ)` is, and `aⱼₜ` is whenever some `Cᵢⱼ ≠ 0`, `i ≠ j`.
* `blup_cells_eq_cohortAgg_mulVec_blupWeight`, `predMse_blupWeight_eq_cells`: then the best
  predictor on the cohort means is the best one from the cells (`Core.blup_cells_eq_cohortAgg_mulVec`).
* `blup_cells_eq_cohortAgg_mulVec_blupWeight_iff`: and only then, if it is to hold for every
  target (Finding 120).
* `volumeMeans_best_iff`: for volume-weighted means this says: iff every cohort whose
  shock has positive variance has constant volumes (book, `prop:shockmeans`).
* `blup_cellCov_add_perDesign`: with one mean per period, a further shared period term (any `G`) moves
  no weight (Finding 124).

With volume shares `aⱼₜ = wⱼₜ/wⱼ*` the conditions need constant volumes as soon as `Cⱼⱼ > 0`:
proportional volumes, enough under the thesis's model (`Model.blup_cells_eq_aggMat_mulVec_blupWeight`),
are not enough here (S179).
-/

open Finset Matrix

namespace Credibility

/-- Weights with sum one have the smallest error among all such weights iff they are `blup` at the
design `1`. -/
theorem Core.forall_predMse_le_iff_blup_eq {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {K : Matrix n n ℝ} (hK : K.PosDef) (ℓ : n → ℝ) (v : ℝ) {e : n → ℝ} (he : ∑ i, e i = 1) :
    (∀ d : n → ℝ, ∑ i, d i = 1 → Core.predMse K ℓ v e ≤ Core.predMse K ℓ v d)
      ↔ Core.blup K (replicateCol Unit (1 : n → ℝ)) ℓ 1 = e := by
  have hone : ∀ d : n → ℝ, (replicateCol Unit (1 : n → ℝ))ᵀ *ᵥ d = 1 ↔ ∑ i, d i = 1 := fun d => by
    rw [Core.replicateCol_one_transpose_mulVec]
    exact ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩
  constructor
  · intro h
    exact (Core.blup_unique hK Core.replicateCol_one_mulVec_injective ℓ v 1 ((hone e).2 he)
      (h _ ((hone _).1 (Core.transpose_mulVec_blup hK Core.replicateCol_one_mulVec_injective ℓ 1)))).symm
  · rintro rfl d hd
    exact Core.blup_optimal hK Core.replicateCol_one_mulVec_injective ℓ v 1 ((hone d).2 hd)

namespace Shock

variable {J T : Type*} [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T]
variable (M : Shock J T)

/-- The covariance `K̄` of the cells under shock plus process noise, as a matrix over `J × T`. -/
noncomputable def cellCov : Matrix (J × T) (J × T) ℝ := of M.cov

/-- `K̄A`, entry `((i, s), j)`: `τ²δᵢⱼ + aⱼₛ(Cᵢⱼ + δᵢⱼsⱼ²/wⱼₛ)`. -/
lemma cellCov_mul_cohortAgg_apply {a : J → T → ℝ} (ha : ∀ j, ∑ t, a j t = 1) (i : J) (s : T)
    (j : J) :
    (M.cellCov * Core.cohortAgg a) (i, s) j
      = M.τ2 * (if i = j then 1 else 0)
        + a j s * (M.C i j + if i = j then M.s2 j / M.w j s else 0) := by
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, cellCov, of_apply, cov, obsCov, Core.cohortAgg,
    mul_ite, mul_zero]
  rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk]) (by simp)]
  simp only [ite_true, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
    mem_univ]
  by_cases h : i = j
  · subst h; simp [← Finset.mul_sum, ha]; ring
  · simp [h]; ring

/-- **When `K̄A` is constant over periods under a common shock** (article 3, Corollary 3.2(b)):
iff every cohort's weighted cell variance `aⱼₜ(Cⱼⱼ + sⱼ²/wⱼₜ)` does not depend on `t`, and
`aⱼₜ` does not depend on `t` for every cohort `j` sharing a shock with another (`Cᵢⱼ ≠ 0`). -/
theorem cellCov_mul_cohortAgg_const_iff {a : J → T → ℝ} (ha : ∀ j, ∑ t, a j t = 1) :
    (∀ i t s j, (M.cellCov * Core.cohortAgg a) (i, t) j = (M.cellCov * Core.cohortAgg a) (i, s) j)
      ↔ (∀ j t s, a j t * (M.C j j + M.s2 j / M.w j t) = a j s * (M.C j j + M.s2 j / M.w j s))
        ∧ ∀ i j, i ≠ j → M.C i j ≠ 0 → ∀ t s, a j t = a j s := by
  simp only [M.cellCov_mul_cohortAgg_apply ha]
  constructor
  · intro h
    refine ⟨fun j t s => by simpa using h j t s j, fun i j hij hC t s => ?_⟩
    have := h i t s j
    simp only [hij, ite_false, add_zero, mul_zero, zero_add] at this
    exact mul_right_cancel₀ hC this
  · rintro ⟨h1, h2⟩ i t s j
    by_cases hij : i = j
    · subst hij; simpa using h1 i t s
    · simp only [hij, ite_false, add_zero, mul_zero, zero_add]
      by_cases hC : M.C i j = 0
      · simp [hC]
      · rw [h2 i j hij hC t s]

/-- The quadratic form of `K̄`: one noise form per period plus `τ²` times the squared cohort
sums. -/
lemma dotProduct_cellCov_mulVec (x : J × T → ℝ) :
    x ⬝ᵥ (M.cellCov *ᵥ x) = ∑ t, (fun j => x (j, t)) ⬝ᵥ (M.noise t *ᵥ fun j => x (j, t))
      + M.τ2 * ∑ j, (∑ t, x (j, t)) ^ 2 := by
  have e : ∀ p q : J × T, M.cellCov p q
      = (if p.2 = q.2 then M.noise p.2 p.1 q.1 else 0) + M.τ2 * (if p.1 = q.1 then 1 else 0) :=
    fun p q => by simp [cellCov, cov, obsCov, noise_apply]
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, e, add_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum, sq]
  congr 1
  · simp only [ite_mul, mul_ite, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm, Finset.sum_eq_single i (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp only [ite_true, mul_one, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring

/-- **`K̄ ≻ 0` for every shock covariance `C ⪰ 0`**: each period's noise `C + diag(sⱼ²/wⱼₜ)` is
positive definite. -/
theorem cellCov_posDef : M.cellCov.PosDef := by
  have hnoise : ∀ t, (M.noise t).PosDef := fun t =>
    (PosDef.diagonal fun j => div_pos (M.s2_pos j) (M.w_pos j t)).posSemidef_add
      M.C_posSemidef |> fun h => by simpa [noise, add_comm] using h
  refine PosDef.of_dotProduct_mulVec_pos (Matrix.IsHermitian.ext fun x y => ?_) fun x hx => ?_
  · simpa [cellCov] using M.cov_symm x y
  simp only [star_trivial]
  rw [M.dotProduct_cellCov_mulVec]
  obtain ⟨⟨j, t⟩, hjt⟩ := Function.ne_iff.1 hx
  have hy : (fun i => x (i, t)) ≠ 0 := fun h => hjt (by simpa using congrFun h j)
  have h1 : 0 < (fun i => x (i, t)) ⬝ᵥ (M.noise t *ᵥ fun i => x (i, t)) := by
    simpa using (hnoise t).dotProduct_mulVec_pos hy
  have h2 : ∀ s, 0 ≤ (fun i => x (i, s)) ⬝ᵥ (M.noise s *ᵥ fun i => x (i, s)) :=
    fun s => by simpa using (hnoise s).posSemidef.dotProduct_mulVec_nonneg (fun i => x (i, s))
  have h3 : 0 ≤ M.τ2 * ∑ j, (∑ t, x (j, t)) ^ 2 :=
    mul_nonneg M.τ2_pos.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h4 := Finset.single_le_sum (fun s _ => h2 s) (Finset.mem_univ t)
  linarith

/-- The cohort means have covariance `AᵀK̄A = Shock.K a`. -/
theorem cohortAgg_transpose_mul_cellCov_mul_cohortAgg (a : J → T → ℝ) :
    (Core.cohortAgg a)ᵀ * M.cellCov * Core.cohortAgg a = M.K a := by
  classical
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.mul_apply, transpose_apply, Fintype.sum_prod_type, Core.cohortAgg, cellCov,
    cov, K, of_apply, ite_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
  simp only [ite_true, Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
  simp only [ite_true]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => by ring

/-- **Cohort means lose nothing under a common shock when the weighted cell variances are flat**
(article 3, Corollary 3.2(b)): under the conditions of `cellCov_mul_cohortAgg_const_iff`, the best
linear unbiased predictor of `μₖ` from all cells is the best one on the cohort means `Aᵀμ`,
lifted: `d* = A d*_K`, `d*_K = Core.blupWeight (Shock.K a) (τ²I) k`. -/
theorem blup_cells_eq_cohortAgg_mulVec_blupWeight [Nonempty T] {a : J → T → ℝ}
    (ha : ∀ j, ∑ t, a j t = 1)
    (hvar : ∀ j t s, a j t * (M.C j j + M.s2 j / M.w j t) = a j s * (M.C j j + M.s2 j / M.w j s))
    (hshare : ∀ i j, i ≠ j → M.C i j ≠ 0 → ∀ t s, a j t = a j s) (k : J) :
    Core.blup M.cellCov (replicateCol Unit (1 : J × T → ℝ)) (Core.cohortTarget M.τ2 k) 1
      = Core.cohortAgg a *ᵥ Core.blupWeight (M.K a) (M.τ2 • 1) k := by
  rw [Core.blupWeight_eq_blup (M.K_posDef ha), ← M.cohortAgg_transpose_mul_cellCov_mul_cohortAgg]
  exact Core.blup_cells_eq_cohortAgg_mulVec M.cellCov_posDef ha
    ((M.cellCov_mul_cohortAgg_const_iff ha).2 ⟨hvar, hshare⟩) M.τ2 k

/-- **Under a common shock, cohort means lose nothing for every target iff the weighted cell
variances are flat** (Finding 120): the best predictor of every `μₖ` from the cells is the best
one on the cohort means, lifted, iff the conditions of `cellCov_mul_cohortAgg_const_iff` hold
(`Core.blup_cells_eq_cohortAgg_mulVec_forall_iff`). -/
theorem blup_cells_eq_cohortAgg_mulVec_blupWeight_iff [Nonempty T] [Nonempty J] {a : J → T → ℝ}
    (ha : ∀ j, ∑ t, a j t = 1) :
    (∀ k, Core.blup M.cellCov (replicateCol Unit (1 : J × T → ℝ)) (Core.cohortTarget M.τ2 k) 1
        = Core.cohortAgg a *ᵥ Core.blupWeight (M.K a) (M.τ2 • 1) k)
      ↔ (∀ j t s, a j t * (M.C j j + M.s2 j / M.w j t) = a j s * (M.C j j + M.s2 j / M.w j s))
        ∧ ∀ i j, i ≠ j → M.C i j ≠ 0 → ∀ t s, a j t = a j s := by
  have e : ∀ k, Core.blupWeight (M.K a) (M.τ2 • 1) k
      = Core.blup ((Core.cohortAgg a)ᵀ * M.cellCov * Core.cohortAgg a)
          (replicateCol Unit (1 : J → ℝ)) ((M.τ2 • (1 : Matrix J J ℝ)) k) 1 := fun k => by
    rw [Core.blupWeight_eq_blup (M.K_posDef ha), M.cohortAgg_transpose_mul_cellCov_mul_cohortAgg]
  simp only [e]
  rw [Core.blup_cells_eq_cohortAgg_mulVec_forall_iff M.cellCov_posDef ha M.τ2_pos.ne',
    M.cellCov_mul_cohortAgg_const_iff ha]

/-- **Means under a shock** (book, `prop:shockmeans`): volume-weighted cohort means, all cohorts
observed in the same years, any shock covariance `C` between the cohorts, new in every year. For
every cohort the best premium from the means is best among all premiums from the single observations
iff every cohort whose shock has positive variance `Cⱼⱼ` has the same volume in every year. One
shock with loadings `λⱼ` is `C = ω²λλᵀ`, where `Cⱼⱼ > 0` says `λⱼ ≠ 0`. Noise per unit of volume
may differ between cohorts, as in the book. -/
theorem volumeMeans_best_iff [Nonempty T] [Nonempty J] :
    let a : J → T → ℝ := fun j t => M.w j t / ∑ s, M.w j s
    (∀ k, ∀ d : J × T → ℝ, ∑ x, d x = 1 →
        Core.predMse M.cellCov (Core.cohortTarget M.τ2 k) M.τ2
            (Core.cohortAgg a *ᵥ Core.blupWeight (M.K a) (M.τ2 • 1) k)
          ≤ Core.predMse M.cellCov (Core.cohortTarget M.τ2 k) M.τ2 d)
      ↔ ∀ j, 0 < M.C j j → ∀ t s, M.w j t = M.w j s := by
  intro a
  have hW : ∀ j, 0 < ∑ s, M.w j s := fun j => sum_pos (fun s _ => M.w_pos j s) univ_nonempty
  have ha : ∀ j, ∑ t, a j t = 1 := fun j => by
    simp only [a, ← sum_div]; exact div_self (hW j).ne'
  have hsum : ∀ k, ∑ x, (Core.cohortAgg a *ᵥ Core.blupWeight (M.K a) (M.τ2 • 1) k) x = 1 := by
    intro k
    have h1 := Core.transpose_mulVec_blup (M.K_posDef ha) Core.replicateCol_one_mulVec_injective
      ((M.τ2 • (1 : Matrix J J ℝ)) k) 1
    rw [← Core.blupWeight_eq_blup (M.K_posDef ha), Core.replicateCol_one_transpose_mulVec] at h1
    have h2 : ∑ j, Core.blupWeight (M.K a) (M.τ2 • 1) k j = 1 := congrFun h1 ()
    rw [Fintype.sum_prod_type, ← h2]
    refine sum_congr rfl fun j _ => ?_
    simp [Core.cohortAgg, mulVec, dotProduct, ← sum_mul, ha]
  simp only [Core.forall_predMse_le_iff_blup_eq M.cellCov_posDef _ M.τ2 (hsum _)]
  rw [M.blup_cells_eq_cohortAgg_mulVec_blupWeight_iff ha]
  -- a cohort whose shock has no variance shares no shock
  have hpos : ∀ j, M.C j j = 0 → ∀ i, M.C i j = 0 := fun j hj i => by
    have h0 : M.C *ᵥ Pi.single j 1 = 0 :=
      M.C_posSemidef.dotProduct_mulVec_zero_iff.1 (by simpa using hj)
    simpa using congrFun h0 i
  have hnn : ∀ j, M.C j j ≠ 0 → 0 < M.C j j := fun j hj =>
    (M.C_posSemidef.diag_nonneg (i := j)).lt_of_ne' hj
  -- `aⱼₜ(Cⱼⱼ + σⱼ²/wⱼₜ) = (Cⱼⱼwⱼₜ + σⱼ²)/wⱼ•`
  have hv : ∀ j t, a j t * (M.C j j + M.s2 j / M.w j t)
      = (M.C j j * M.w j t + M.s2 j) / ∑ s, M.w j s := fun j t => by
    have := (M.w_pos j t).ne'
    simp only [a]
    field_simp
  simp only [hv]
  constructor
  · rintro ⟨h, -⟩ j hj t s
    have := (div_left_inj₀ (hW j).ne').1 (h j t s)
    exact mul_left_cancel₀ hj.ne' (add_right_cancel this)
  · intro h
    refine ⟨fun j t s => ?_, fun i j _ hij t s => ?_⟩
    · by_cases hj : M.C j j = 0
      · simp [hj]
      · rw [h j (hnn j hj) t s]
    · have hj : M.C j j ≠ 0 := fun h0 => hij (hpos j h0 i)
      simp only [a, h j (hnn j hj) t s]

/-- …so then the best predictor on the cohort means has the error of the best one from the
cells. -/
theorem predMse_blupWeight_eq_cells [Nonempty T] {a : J → T → ℝ} (ha : ∀ j, ∑ t, a j t = 1)
    (hvar : ∀ j t s, a j t * (M.C j j + M.s2 j / M.w j t) = a j s * (M.C j j + M.s2 j / M.w j s))
    (hshare : ∀ i j, i ≠ j → M.C i j ≠ 0 → ∀ t s, a j t = a j s) (k : J) :
    Core.predMse (M.K a) ((M.τ2 • (1 : Matrix J J ℝ)) k) M.τ2
        (Core.blupWeight (M.K a) (M.τ2 • 1) k)
      = Core.predMse M.cellCov (Core.cohortTarget M.τ2 k) M.τ2
          (Core.blup M.cellCov (replicateCol Unit (1 : J × T → ℝ)) (Core.cohortTarget M.τ2 k) 1) := by
  rw [M.blup_cells_eq_cohortAgg_mulVec_blupWeight ha hvar hshare k, ← Core.predMse_mulVec,
    M.cohortAgg_transpose_mul_cellCov_mul_cohortAgg, Core.cohortAgg_transpose_mulVec_cohortTarget ha]

/-- One mean per period for the cells `μⱼₜ`: `(j, t) ↦ t`. -/
abbrev perDesign (J T : Type*) [DecidableEq T] : Matrix (J × T) T ℝ :=
  PooledPattern.perMat fun x : J × T => x.2

/-- **With one mean per period, a shared period term on top of the shock model moves no weight**
and raises every error by `x₀ᵀGx₀` (Finding 124): `PooledPattern.blup_add_perMat` for the cells
`μⱼₜ`, any `G` that keeps the covariance positive definite. -/
theorem blup_cellCov_add_perDesign [Nonempty J] {G : Matrix T T ℝ}
    (hK' : (M.cellCov + perDesign J T * G * (perDesign J T)ᵀ).PosDef)
    (ℓ : J × T → ℝ) (v : ℝ) (x₀ : T → ℝ) :
    Core.blup (M.cellCov + perDesign J T * G * (perDesign J T)ᵀ) (perDesign J T) ℓ x₀
        = Core.blup M.cellCov (perDesign J T) ℓ x₀ ∧
      Core.predMse (M.cellCov + perDesign J T * G * (perDesign J T)ᵀ) ℓ v
          (Core.blup (M.cellCov + perDesign J T * G * (perDesign J T)ᵀ) (perDesign J T) ℓ x₀)
        = Core.predMse M.cellCov ℓ v (Core.blup M.cellCov (perDesign J T) ℓ x₀)
          + x₀ ⬝ᵥ (G *ᵥ x₀) :=
  PooledPattern.blup_add_perMat Prod.snd_surjective M.cellCov_posDef hK' ℓ v x₀

end Shock

end Credibility
