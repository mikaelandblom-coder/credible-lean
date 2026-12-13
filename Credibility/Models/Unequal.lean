import Credibility.Models.Data
import Credibility.Core.Core
import Credibility.Fitting.OffDiagonal
/-!
# Cohort-dependent series lengths (extension, not in the thesis)

Cohort `j` is observed only in the periods `Tⱼ ⊆ T` (`obs j`). Correlations act
only on periods two cohorts share, `Tᵢⱼ = Tᵢ ∩ Tⱼ` (`overlap i j`). The model
itself is `Model` (eqs. (15)–(16)); only the weights `aⱼₜ`, hence `σ²ᵢⱼ` and
`K`, change. See `notes/unequal-lengths.md`.

The thesis model is the case `Tⱼ = T` (`Model.toUnequal`): its `K`, positive
definiteness and credibility factor are corollaries of the results here.
Estimation and balance are in `UnequalEstimation.lean`.
-/

open Finset Matrix

namespace Credibility

/-- The correlated model with cohort `j` observed in `Tⱼ = obs j ≠ ∅`. -/
structure Unequal (J T : Type*) extends Model J T where
  /-- The periods `Tⱼ` in which cohort `j` is observed. -/
  obs : J → Finset T
  obs_nonempty : ∀ j, (obs j).Nonempty

namespace Unequal

variable {J T : Type*} [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T]
variable (M : Unequal J T)

/-- The shared periods `Tᵢⱼ = Tᵢ ∩ Tⱼ`. -/
def overlap (i j : J) : Finset T := M.obs i ∩ M.obs j

/-- Cohort weights: inverse-variance on `Tⱼ`, zero elsewhere (eq. (23) on `Tⱼ`). -/
noncomputable def a (j : J) (t : T) : ℝ :=
  if t ∈ M.obs j then (M.σ j t ^ 2)⁻¹ / ∑ s ∈ M.obs j, (M.σ j s ^ 2)⁻¹ else 0

/-- `σ²ᵢⱼ = Σ_{t∈Tᵢⱼ} aᵢₜ aⱼₜ σᵢₜ σⱼₜ`, eq. (18) over the shared periods. -/
noncomputable def σ2 (i j : J) : ℝ :=
  ∑ t ∈ M.overlap i j, M.a i t * M.a j t * M.σ i t * M.σ j t

/-- `Kᵢⱼ = cov(μ̂ᵢ, μ̂ⱼ) = Σ_{t∈Tᵢ} Σ_{s∈Tⱼ} aᵢₜ aⱼₛ K̄ᵢⱼᵗˢ`, eq. (21) on the observed cells. -/
noncomputable def K : Matrix J J ℝ :=
  fun i j => ∑ t ∈ M.obs i, ∑ s ∈ M.obs j, M.a i t * M.a j s * M.toModel.obsCov i j t s

omit [Fintype J] [DecidableEq J] [Fintype T] in
/-- The cohort weights sum to one over `Tⱼ`. -/
theorem sum_a (j : J) : ∑ t ∈ M.obs j, M.a j t = 1 := by
  have hpos : 0 < ∑ s ∈ M.obs j, (M.σ j s ^ 2)⁻¹ :=
    sum_pos (fun s _ => inv_pos.mpr (pow_pos (M.σ_pos j s) 2)) (M.obs_nonempty j)
  simp only [a]
  rw [sum_ite_of_true (fun t ht => ht), ← sum_div, div_self hpos.ne']

omit [Fintype J] [DecidableEq J] [Fintype T] in
/-- Eq. (23) on `Tⱼ` minimises `Σ_{t∈Tⱼ} aₜ² σⱼₜ²` among weights on `Tⱼ` summing to one. -/
theorem a_optimal (j : J) (c : T → ℝ) (hc : ∑ t ∈ M.obs j, c t = 1) :
    ∑ t ∈ M.obs j, M.a j t ^ 2 * M.σ j t ^ 2 ≤ ∑ t ∈ M.obs j, c t ^ 2 * M.σ j t ^ 2 := by
  -- `invVarWeight_optimal` on the periods `Tⱼ`, where `aⱼ` is eq. (23).
  have key := invVarWeight_optimal (T := M.obs j) (fun t => M.σ j t ^ 2)
    (fun t => pow_pos (M.σ_pos j t) 2) (fun t => c t)
    (by rw [Finset.sum_coe_sort (M.obs j) c]; exact hc)
  have ha : ∀ t : M.obs j, invVarWeight (fun t : M.obs j => M.σ j t ^ 2) t = M.a j t := by
    intro t
    simp only [invVarWeight, a, t.2, ite_true]
    rw [Finset.sum_coe_sort (M.obs j) fun s => (M.σ j s ^ 2)⁻¹]
  simp only [ha] at key
  rwa [Finset.sum_coe_sort (M.obs j) fun t => M.a j t ^ 2 * M.σ j t ^ 2,
    Finset.sum_coe_sort (M.obs j) fun t => c t ^ 2 * M.σ j t ^ 2] at key

omit [Fintype J] [Fintype T] in
/-- `Kᵢⱼ = σ²ᵢⱼρᵢⱼ + τ²δᵢⱼ`, as in eq. (27); no `T ≥ 1` needed since `Tⱼ ≠ ∅`. -/
theorem K_apply (i j : J) :
    M.K i j = M.σ2 i j * M.ρ i j + M.τ2 * (if i = j then 1 else 0) := by
  simp only [K, Model.obsCov, mul_add, sum_add_distrib]
  congr 1
  · simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, ← sum_filter, filter_mem_eq_inter]
    rw [σ2, overlap, sum_mul]
    exact sum_congr rfl fun t _ => by ring
  · split_ifs with h
    · subst h
      calc ∑ x ∈ M.obs i, ∑ y ∈ M.obs i, M.a i x * M.a i y * (M.τ2 * 1)
          = (∑ x ∈ M.obs i, M.a i x) * (∑ y ∈ M.obs i, M.a i y) * M.τ2 := by
            rw [sum_mul_sum, sum_mul]; simp_rw [sum_mul, mul_one]
        _ = M.τ2 * 1 := by rw [M.sum_a]; ring
    · simp

omit [Fintype J] [DecidableEq J] [Fintype T] in
/-- Cohorts with no shared period have `σ²ᵢⱼ = 0`. -/
theorem σ2_eq_zero_of_disjoint {i j : J} (h : Disjoint (M.obs i) (M.obs j)) :
    M.σ2 i j = 0 := by
  simp [σ2, overlap, disjoint_iff_inter_eq_empty.mp h]

omit [Fintype J] [Fintype T] in
theorem K_symm : M.Kᵀ = M.K := by
  ext i j
  simp only [transpose_apply, K, Model.obsCov]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => sum_congr rfl fun s _ => ?_
  rw [M.ρ_symm j i]
  simp only [eq_comm (a := s), eq_comm (a := j)]
  ring

omit [Fintype J] [DecidableEq J] in
/-- `aⱼₜ = 0` off `Tⱼ`, so sums over `Tⱼ` are sums over all of `T`. -/
lemma sum_a_mul (j : J) (F : T → ℝ) : ∑ t ∈ M.obs j, M.a j t * F t = ∑ t, M.a j t * F t :=
  sum_subset (subset_univ _) fun t _ ht => by simp [a, ht]

omit [Fintype J] [DecidableEq J] in
/-- The cohort weights sum to one over all of `T`. -/
lemma sum_a_univ (j : J) : ∑ t, M.a j t = 1 := by
  have := M.sum_a_mul j (fun _ => 1)
  simp only [mul_one] at this
  rw [← this, M.sum_a]

omit [Fintype J] [DecidableEq J] in
/-- `σ²ᵢⱼ` as a sum over all periods. -/
lemma σ2_eq_sum (i j : J) : M.σ2 i j = ∑ t, M.a i t * M.a j t * M.σ i t * M.σ j t := by
  refine sum_subset (subset_univ _) fun t _ ht => ?_
  rcases not_and_or.mp (mt mem_inter.mpr ht) with h | h <;> simp [a, h]

omit [Fintype J] in
/-- `K` as a double sum over all periods. -/
lemma K_eq_sum (i j : J) :
    M.K i j = ∑ t, ∑ s, M.a i t * M.a j s * M.toModel.obsCov i j t s := by
  simp only [K]
  rw [sum_subset (subset_univ (M.obs i)) fun t _ ht => by simp [a, ht]]
  exact sum_congr rfl fun t _ => sum_subset (subset_univ _) fun s _ hs => by simp [a, hs]

/-! ### The error covariance and positive definiteness -/

/-- The correlation block of the cohorts observed in period `t`. -/
def block (t : T) : Matrix {j // t ∈ M.obs j} {j // t ∈ M.obs j} ℝ :=
  (Matrix.of M.ρ).submatrix Subtype.val Subtype.val

omit [DecidableEq J] [Fintype T] in
/-- Sums over `J` of terms vanishing off `Jₜ = {j : t ∈ Tⱼ}` are sums over `Jₜ`. -/
lemma sum_eq_sum_block (t : T) (f : J → ℝ) (hf : ∀ j, t ∉ M.obs j → f j = 0) :
    ∑ j, f j = ∑ j : {j // t ∈ M.obs j}, f j := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun j => t ∈ M.obs j) f,
    Fintype.sum_eq_zero (fun j : {j // ¬t ∈ M.obs j} => f j) fun j => hf j j.2, add_zero]

/-- The error covariance `Σᵢⱼ = σ²ᵢⱼρᵢⱼ` of the cohort estimates: `K` without the
level variance. -/
noncomputable def errCov : Matrix J J ℝ := of fun i j => M.σ2 i j * M.ρ i j

omit [Fintype J] [Fintype T] in
/-- `K = Σ + τ²I`. -/
theorem K_eq_errCov : M.K = M.errCov + M.τ2 • (1 : Matrix J J ℝ) := by
  ext i j
  rw [M.K_apply]
  by_cases h : i = j <;> simp [errCov, h]

/-- The error covariance is positive semidefinite when every block is:
`xᵀΣx = Σₜ yₜᵀ R yₜ` with `(yₜ)ⱼ = aⱼₜ σⱼₜ xⱼ`, supported on `Jₜ`. -/
theorem errCov_posSemidef (hρ : ∀ t, (M.block t).PosSemidef) : M.errCov.PosSemidef := by
  have ha0 : ∀ j t, t ∉ M.obs j → M.a j t = 0 := fun j t ht => by simp [a, ht]
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · have hK : M.K.IsHermitian := by
      rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, M.K_symm]
    rw [show M.errCov = M.K - M.τ2 • (1 : Matrix J J ℝ) by rw [M.K_eq_errCov, add_sub_cancel_right]]
    have h1 : (M.τ2 • (1 : Matrix J J ℝ)).IsHermitian := by
      simp [IsHermitian]
    exact hK.sub h1
  set y : T → J → ℝ := fun t j => M.a j t * M.σ j t * x j
  have hy : ∀ t j, t ∉ M.obs j → y t j = 0 := fun t j h => by simp [y, ha0 _ _ h]
  have key : star x ⬝ᵥ (M.errCov *ᵥ x) = ∑ t, star (y t) ⬝ᵥ (Matrix.of M.ρ *ᵥ y t) := by
    simp only [dotProduct, mulVec, errCov, M.σ2_eq_sum, star_trivial, of_apply, y, mul_sum,
      sum_mul]
    symm
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun t _ => by ring
  rw [key]
  refine sum_nonneg fun t _ => ?_
  have := (hρ t).dotProduct_mulVec_nonneg (fun j => y t j.1)
  convert this using 1
  simp only [dotProduct, mulVec, star_trivial, block, submatrix_apply, of_apply]
  rw [M.sum_eq_sum_block t _ fun j h => by simp [hy t j h]]
  refine sum_congr rfl fun i _ => ?_
  rw [M.sum_eq_sum_block t _ fun j h => by simp [hy t j h]]

/-- `K` stays positive definite for any overlap pattern. It suffices that for
every period `t` the correlations of the cohorts observed at `t` form a
positive-semidefinite matrix: pairs that never overlap do not matter.
`K = Σ + τ²I` with `Σ ⪰ 0` (`errCov_posSemidef`). -/
theorem K_posDef
    (hρ : ∀ t, ((Matrix.of M.ρ).submatrix (Subtype.val : {j // t ∈ M.obs j} → J)
      Subtype.val).PosSemidef) :
    M.K.PosDef := by
  rw [M.K_eq_errCov, add_comm]
  exact (PosDef.one.smul M.τ2_pos).add_posSemidef (M.errCov_posSemidef hρ)

/-- …in particular under the hypothesis of `Model.K_posDef`. -/
theorem K_posDef_of_posSemidef (hρ : (Matrix.of M.ρ).PosSemidef) : M.K.PosDef :=
  M.K_posDef fun _ => hρ.submatrix _

/-! ### A damped plug-in `K̂` (with `OffDiagonal.lean`)

Read `M` as the plug-in model: estimates `σ̂ⱼₜ` and `ρ̂ᵢⱼ` in place of `σⱼₜ`, `ρᵢⱼ`.
The estimate `τ̂²` may be `≤ 0`; truncated at zero, `K̂ = Σ̂ + τ̂²I` need not be
positive definite. Damping the correlations repairs this. -/

omit [Fintype J] [DecidableEq J] [Fintype T] in
/-- `σ²ⱼⱼ > 0`: every cohort is observed at least once. -/
lemma σ2_self_pos (j : J) : 0 < M.σ2 j j := by
  obtain ⟨t, ht⟩ := M.obs_nonempty j
  have hS : 0 < ∑ s ∈ M.obs j, (M.σ j s ^ 2)⁻¹ :=
    sum_pos (fun s _ => inv_pos.mpr (pow_pos (M.σ_pos j s) 2)) ⟨t, ht⟩
  have term : ∀ s, M.a j s * M.a j s * M.σ j s * M.σ j s = (M.a j s * M.σ j s) ^ 2 :=
    fun s => by ring
  refine sum_pos' (fun s _ => by rw [term]; exact sq_nonneg _) ⟨t, by simp [overlap, ht], ?_⟩
  rw [term]
  have ha : 0 < M.a j t := by
    simp only [a, ht, ite_true]
    exact div_pos (inv_pos.mpr (pow_pos (M.σ_pos j t) 2)) hS
  exact pow_pos (mul_pos ha (M.σ_pos j t)) 2

omit [Fintype J] [Fintype T] in
/-- Damping the correlations damps `Σ`: off the diagonal `σ²ᵢⱼ(θρᵢⱼ) = θ(σ²ᵢⱼρᵢⱼ)`, and the
diagonal `σ²ⱼⱼρⱼⱼ` is kept. -/
theorem shrinkOffDiag_errCov (θ : ℝ) :
    shrinkOffDiag θ M.errCov = of fun i j => M.σ2 i j * shrinkOffDiag θ (of M.ρ) i j := by
  ext i j
  by_cases h : i = j <;> simp [shrinkOffDiag, errCov, h]
  ring

/-- **Damped plug-in `K̂`.** If the estimated correlations `ρ̂` form a positive
semidefinite matrix, damping them by `θ ∈ [0,1)` gives `K̂ = Σ̂^θ + τ̂²I ≻ 0` for every
`τ̂² ≥ 0`, including `τ̂²` truncated at zero: the weights `b` and the credibility
factors `z` are always defined. -/
theorem dampedK_posDef (hρ : (of M.ρ).PosSemidef) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1)
    {τ2' : ℝ} (hτ : 0 ≤ τ2') :
    (shrinkOffDiag θ M.errCov + τ2' • (1 : Matrix J J ℝ)).PosDef := by
  have hE : M.errCov.PosSemidef := M.errCov_posSemidef fun _ => hρ.submatrix _
  have hd : ∀ j, 0 < M.errCov j j := fun j => by
    simpa [errCov, M.ρ_self] using M.σ2_self_pos j
  exact (posDef_shrinkOffDiag hE h0 h1 hd).add_posSemidef (PosSemidef.one.smul hτ)

/-! ### Weights and the credibility factor (eqs. (24)–(26)): only `K` changes -/

/-- Portfolio weights `bⱼ`, eq. (25) with the new `K`. -/
noncomputable def b : J → ℝ := glsWeight M.K

/-- Portfolio error variance `s²`, eq. (24) with the new `K`. -/
noncomputable def s2 : ℝ := (invTotal M.K)⁻¹

/-- The moments entering the blend for cohort `j` (§2.4): those of `Core` for this
model's `K`, `τ²` and `vⱼ = σ²ⱼⱼ` (`Var(μ̂ⱼ) = τ² + σ²ⱼⱼ`, `s²`, `cov(μ̂ⱼ, μ̂) = (K b)ⱼ`,
`cov(μ̂, μⱼ) = bⱼτ²`). -/
noncomputable def moments (j : J) : BlendMoments := Core.moments M.K M.τ2 (fun j => M.σ2 j j) j

omit [Fintype T] in
/-- The blend moments are those of `Core` for this model's `K`, `τ²` and `vⱼ = σ²ⱼⱼ`. -/
theorem moments_eq_core : M.moments = Core.moments M.K M.τ2 (fun j => M.σ2 j j) := rfl

omit [Fintype T] in
/-- Eqs. (26)/(27) with unequal lengths: the same formula, with the new `σ²ⱼⱼ`, `b`, `s²`. -/
theorem bestZ_eq (hK : M.K.PosDef) (j : J) :
    (M.moments j).bestZ = (1 - M.b j) * M.τ2 / (M.τ2 + M.σ2 j j - M.s2) :=
  Core.bestZ_eq hK j


/-! ### Diagonal `K`: equal covariances (Finding 5) and Bühlmann–Straub -/

omit [Fintype J] [DecidableEq J] [Fintype T] in
/-- `σ²ⱼⱼ = Σ_{t∈Tⱼ} (aⱼₜσⱼₜ)² ≥ 0`. -/
lemma σ2_self_nonneg (j : J) : 0 ≤ M.σ2 j j :=
  sum_nonneg fun t _ => by
    rw [show M.a j t * M.a j t * M.σ j t * M.σ j t = (M.a j t * M.σ j t) ^ 2 by ring]
    exact sq_nonneg _

omit [Fintype J] [Fintype T] in
/-- If distinct cohorts never covary, `K = diag(τ² + σ²ⱼⱼ)`. -/
theorem K_eq_diagonal (h0 : ∀ i j, i ≠ j → M.σ2 i j * M.ρ i j = 0) :
    M.K = diagonal fun j => M.τ2 + M.σ2 j j := by
  ext i j
  rw [M.K_apply, diagonal_apply]
  by_cases h : i = j
  · subst h; simp [M.ρ_self, add_comm]
  · simp [h0 i j h, h]

omit [Fintype J] [DecidableEq J] [Fintype T] in
/-- `τ² + σ²ⱼⱼ > 0`, the diagonal of `K`. -/
lemma τ2_add_σ2_pos (j : J) : 0 < M.τ2 + M.σ2 j j :=
  add_pos_of_pos_of_nonneg M.τ2_pos (M.σ2_self_nonneg j)

omit [Fintype T] in
/-- For diagonal `K`, `K⁻¹u = (τ² + σ²ⱼⱼ)⁻¹`. -/
theorem Kinv_one_of_diag (h0 : ∀ i j, i ≠ j → M.σ2 i j * M.ρ i j = 0) :
    M.K⁻¹ *ᵥ 1 = fun j => (M.τ2 + M.σ2 j j)⁻¹ :=
  Core.Kinv_one_of_diag (M.K_eq_diagonal h0) fun j => (M.τ2_add_σ2_pos j).ne'

omit [Fintype T] in
/-- For diagonal `K`, `bⱼ = (τ² + σ²ⱼⱼ)⁻¹ / Σᵢ (τ² + σ²ᵢᵢ)⁻¹`. -/
theorem b_of_diag (h0 : ∀ i j, i ≠ j → M.σ2 i j * M.ρ i j = 0) (j : J) :
    M.b j = (M.τ2 + M.σ2 j j)⁻¹ / ∑ i, (M.τ2 + M.σ2 i i)⁻¹ :=
  Core.b_of_diag (M.K_eq_diagonal h0) (fun j => (M.τ2_add_σ2_pos j).ne') j

omit [Fintype T] in
/-- For diagonal `K` and `J ≥ 2`, `zⱼ = τ²/(τ² + σ²ⱼⱼ)`. -/
theorem bestZ_of_diag (h0 : ∀ i j, i ≠ j → M.σ2 i j * M.ρ i j = 0)
    (hJ : 1 < Fintype.card J) (j : J) :
    (M.moments j).bestZ = M.τ2 / (M.τ2 + M.σ2 j j) :=
  Core.bestZ_of_diag (M.K_eq_diagonal h0) M.τ2_add_σ2_pos hJ j

omit [Fintype J] [DecidableEq J] [Fintype T] in
/-- Finding 5 with unequal lengths: if all distinct pairs have the same covariance
`σ²ᵢⱼρᵢⱼ = c` and some two cohorts share no period, then `c = 0`. -/
theorem equalCov_eq_zero (c : ℝ) (hc : ∀ i j, i ≠ j → M.σ2 i j * M.ρ i j = c) {i k : J}
    (hik : i ≠ k) (hdisj : Disjoint (M.obs i) (M.obs k)) : c = 0 := by
  rw [← hc i k hik, M.σ2_eq_zero_of_disjoint hdisj, zero_mul]

omit [Fintype T] in
/-- …so the equal-covariance weights are `bⱼ ∝ (τ² + σ²ⱼⱼ - c)⁻¹` with `c = 0`. -/
theorem b_of_equalCov (c : ℝ) (hc : ∀ i j, i ≠ j → M.σ2 i j * M.ρ i j = c) {i k : J}
    (hik : i ≠ k) (hdisj : Disjoint (M.obs i) (M.obs k)) (j : J) :
    M.b j = (M.τ2 + M.σ2 j j - c)⁻¹ / ∑ i, (M.τ2 + M.σ2 i i - c)⁻¹ := by
  obtain rfl := M.equalCov_eq_zero c hc hik hdisj
  simp only [sub_zero]
  exact M.b_of_diag hc j

omit [Fintype T] in
/-- …and `zⱼ = τ²/(τ² + σ²ⱼⱼ - c)`, eq. (32) with `σ₁σ₂ρ` replaced by `c = 0`. The
disjoint pair already gives `J ≥ 2`. -/
theorem bestZ_of_equalCov (c : ℝ) (hc : ∀ i j, i ≠ j → M.σ2 i j * M.ρ i j = c) {i k : J}
    (hik : i ≠ k) (hdisj : Disjoint (M.obs i) (M.obs k)) (j : J) :
    (M.moments j).bestZ = M.τ2 / (M.τ2 + M.σ2 j j - c) := by
  obtain rfl := M.equalCov_eq_zero c hc hik hdisj
  rw [sub_zero]
  exact M.bestZ_of_diag hc (Fintype.one_lt_card_iff.mpr ⟨i, k, hik⟩) j

/-! ### A partial correlation table: `ρᵢⱼ` only on overlapping pairs

Correlations act only on shared periods, so `ρᵢⱼ` should not be needed for
pairs with `Tᵢ ∩ Tⱼ = ∅`. `AgreeOnOverlaps` says two models differ at most in
those values; then `K`, `b`, `s²` and `z` agree. `PartialCorr` is the model with
`ρ` given only on overlapping pairs; `extend` fills the rest arbitrarily. -/

/-- `M` and `M'` differ at most in `ρᵢⱼ` for pairs with no shared period. -/
structure AgreeOnOverlaps (M M' : Unequal J T) : Prop where
  τ2_eq : M.τ2 = M'.τ2
  σ_eq : M.σ = M'.σ
  obs_eq : M.obs = M'.obs
  ρ_eq : ∀ i j, (M.overlap i j).Nonempty → M.ρ i j = M'.ρ i j

variable {M} {M' : Unequal J T}

omit [Fintype J] [DecidableEq J] [Fintype T] in
theorem AgreeOnOverlaps.σ2_eq (h : M.AgreeOnOverlaps M') : M.σ2 = M'.σ2 := by
  funext i j
  simp only [σ2, overlap, a, h.σ_eq, h.obs_eq]

omit [Fintype J] [Fintype T] in
/-- `K` does not see `ρᵢⱼ` on disjoint pairs: there `σ²ᵢⱼ = 0`. -/
theorem AgreeOnOverlaps.K_eq (h : M.AgreeOnOverlaps M') : M.K = M'.K := by
  ext i j
  rw [M.K_apply, M'.K_apply, h.τ2_eq, ← h.σ2_eq]
  rcases (M.overlap i j).eq_empty_or_nonempty with h0 | h0
  · simp [σ2, h0]
  · rw [h.ρ_eq i j h0]

omit [Fintype T] in
theorem AgreeOnOverlaps.b_eq (h : M.AgreeOnOverlaps M') : M.b = M'.b := by
  simp only [b, h.K_eq]

omit [Fintype T] in
theorem AgreeOnOverlaps.s2_eq (h : M.AgreeOnOverlaps M') : M.s2 = M'.s2 := by
  simp only [s2, h.K_eq]

omit [Fintype T] in
/-- All moments of the blend, hence `zⱼ`, agree. -/
theorem AgreeOnOverlaps.moments_eq (h : M.AgreeOnOverlaps M') : M.moments = M'.moments := by
  funext j
  simp only [moments, h.τ2_eq, h.σ2_eq, h.K_eq]

omit [Fintype T] in
theorem AgreeOnOverlaps.bestZ_eq (h : M.AgreeOnOverlaps M') (j : J) :
    (M.moments j).bestZ = (M'.moments j).bestZ := by
  rw [h.moments_eq]

omit [Fintype J] [DecidableEq J] [Fintype T] in
/-- The block hypothesis of `K_posDef` only reads `ρᵢⱼ` with `t ∈ Tᵢ ∩ Tⱼ`. -/
theorem AgreeOnOverlaps.blocks_iff (h : M.AgreeOnOverlaps M') (t : T) :
    ((Matrix.of M.ρ).submatrix (Subtype.val : {j // t ∈ M.obs j} → J)
      (Subtype.val : {j // t ∈ M.obs j} → J)).PosSemidef ↔
    ((Matrix.of M'.ρ).submatrix (Subtype.val : {j // t ∈ M.obs j} → J)
      Subtype.val).PosSemidef := by
  have : (Matrix.of M.ρ).submatrix (Subtype.val : {j // t ∈ M.obs j} → J)
      (Subtype.val : {j // t ∈ M.obs j} → J)
      = (Matrix.of M'.ρ).submatrix (Subtype.val : {j // t ∈ M.obs j} → J)
      (Subtype.val : {j // t ∈ M.obs j} → J) := by
    ext i j
    exact h.ρ_eq i j ⟨t, mem_inter.mpr ⟨i.2, j.2⟩⟩
  rw [this]

end Unequal

/-- The unequal-lengths model with a *partial* correlation table: `ρᵢⱼ` is
given only for pairs that share a period, `Tᵢ ∩ Tⱼ ≠ ∅`. -/
structure PartialCorr (J T : Type*) [DecidableEq T] where
  τ2 : ℝ
  σ : J → T → ℝ
  obs : J → Finset T
  /-- `ρᵢⱼ`, defined only when `Tᵢ ∩ Tⱼ ≠ ∅`. -/
  ρ : (i j : J) → (obs i ∩ obs j).Nonempty → ℝ
  τ2_pos : 0 < τ2
  σ_pos : ∀ j t, 0 < σ j t
  obs_nonempty : ∀ j, (obs j).Nonempty
  ρ_self : ∀ j h, ρ j j h = 1
  ρ_symm : ∀ i j h h', ρ i j h = ρ j i h'

namespace PartialCorr

variable {J T : Type*} [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T]
variable (P : PartialCorr J T)

/-- Complete the table with any symmetric values `fᵢⱼ` on disjoint pairs. -/
noncomputable def extend (f : J → J → ℝ) (hf : ∀ i j, f i j = f j i) : Unequal J T where
  τ2 := P.τ2
  σ := P.σ
  ρ i j := if h : (P.obs i ∩ P.obs j).Nonempty then P.ρ i j h else f i j
  τ2_pos := P.τ2_pos
  σ_pos := P.σ_pos
  ρ_self j := by
    have h : (P.obs j ∩ P.obs j).Nonempty := by rw [inter_self]; exact P.obs_nonempty j
    simp only [h, ↓reduceDIte, P.ρ_self]
  ρ_symm i j := by
    by_cases h : (P.obs i ∩ P.obs j).Nonempty
    · have h' : (P.obs j ∩ P.obs i).Nonempty := by rwa [inter_comm]
      simp only [h, h', ↓reduceDIte, P.ρ_symm i j h h']
    · have h' : ¬(P.obs j ∩ P.obs i).Nonempty := by rwa [inter_comm]
      simp only [h, h', ↓reduceDIte, hf i j]
  obs := P.obs
  obs_nonempty := P.obs_nonempty

/-- The canonical completion, with `ρᵢⱼ = 0` on disjoint pairs. -/
noncomputable def toUnequal : Unequal J T := P.extend (fun _ _ => 0) fun _ _ => rfl

omit [Fintype J] [DecidableEq J] [Fintype T] in
/-- Any two completions differ only on disjoint pairs. -/
theorem extend_agree (f g : J → J → ℝ) (hf : ∀ i j, f i j = f j i)
    (hg : ∀ i j, g i j = g j i) : (P.extend f hf).AgreeOnOverlaps (P.extend g hg) where
  τ2_eq := rfl
  σ_eq := rfl
  obs_eq := rfl
  ρ_eq i j h := by
    have h' : (P.obs i ∩ P.obs j).Nonempty := h
    change (if h : _ then _ else _) = (if h : _ then _ else _)
    simp only [h', ↓reduceDIte]

omit [Fintype J] [Fintype T] in
/-- `K`, `b`, `s²` and `zⱼ` do not depend on how the table is completed. -/
theorem K_extend (f : J → J → ℝ) (hf : ∀ i j, f i j = f j i) :
    (P.extend f hf).K = P.toUnequal.K :=
  (P.extend_agree _ _ hf _).K_eq

omit [Fintype T] in
theorem b_extend (f : J → J → ℝ) (hf : ∀ i j, f i j = f j i) :
    (P.extend f hf).b = P.toUnequal.b :=
  (P.extend_agree _ _ hf _).b_eq

omit [Fintype T] in
theorem s2_extend (f : J → J → ℝ) (hf : ∀ i j, f i j = f j i) :
    (P.extend f hf).s2 = P.toUnequal.s2 :=
  (P.extend_agree _ _ hf _).s2_eq

omit [Fintype T] in
theorem bestZ_extend (f : J → J → ℝ) (hf : ∀ i j, f i j = f j i) (j : J) :
    ((P.extend f hf).moments j).bestZ = (P.toUnequal.moments j).bestZ :=
  (P.extend_agree _ _ hf _).bestZ_eq j

omit [Fintype J] [DecidableEq J] [Fintype T] in
/-- The block of the partial table at period `t`: cohorts in `Jₜ` pairwise share `t`. -/
lemma mem_inter_of_block {t : T} (i j : {j : J // t ∈ P.obs j}) :
    (P.obs i.1 ∩ P.obs j.1).Nonempty :=
  ⟨t, mem_inter.mpr ⟨i.2, j.2⟩⟩

/-- `K_posDef` with the block hypothesis stated on the partial table alone:
if every block `(ρᵢⱼ)_{i,j∈Jₜ}` is positive semidefinite, every completion has
`K ≻ 0` (and they all have the same `K`). -/
theorem K_posDef
    (hρ : ∀ t, (Matrix.of fun i j : {j : J // t ∈ P.obs j} =>
      P.ρ i j (P.mem_inter_of_block i j)).PosSemidef)
    (f : J → J → ℝ) (hf : ∀ i j, f i j = f j i) :
    (P.extend f hf).K.PosDef := by
  refine Unequal.K_posDef _ fun t => ?_
  have : ((Matrix.of (P.extend f hf).ρ).submatrix
      (Subtype.val : {j // t ∈ P.obs j} → J) (Subtype.val : {j // t ∈ P.obs j} → J))
      = Matrix.of fun i j : {j : J // t ∈ P.obs j} => P.ρ i j (P.mem_inter_of_block i j) := by
    ext i j
    change (if h : _ then _ else _) = _
    simp only [P.mem_inter_of_block i j, ↓reduceDIte, of_apply]
  exact this ▸ hρ t

end PartialCorr

variable {J T : Type*} [DecidableEq T] in
/-- Every full model is a completion of its own partial table. -/
theorem Unequal.eq_extend (M : Unequal J T) :
    M = (PartialCorr.mk M.τ2 M.σ M.obs (fun i j _ => M.ρ i j) M.τ2_pos M.σ_pos
      M.obs_nonempty (fun j _ => M.ρ_self j) (fun i j _ _ => M.ρ_symm i j)).extend M.ρ
      M.ρ_symm := by
  obtain ⟨⟨τ2, σ, ρ, _, _, _, _⟩, obs, _⟩ := M
  simp only [PartialCorr.extend, Unequal.mk.injEq, Model.mk.injEq, true_and, and_true]
  funext i j
  split_ifs <;> rfl

end Credibility
