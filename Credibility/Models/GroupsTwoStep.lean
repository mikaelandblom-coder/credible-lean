import Credibility.Core.LevelTotal
import Credibility.Models.Hierarchical
/-!
# Groups in two steps [A]

Book, `book/chapters/ch05.tex`, Theorem `thm:groups`. Cohort `j` lies in group `grp j`, and
`μⱼ = μ + g_k + aⱼ` with `Var g_k = γ² > 0`, `Var aⱼ = τ² > 0`; the means `Ȳⱼ = μⱼ + εⱼ` have
uncorrelated errors with `Var εⱼ = vⱼ > 0`. So the levels have the covariances
`L = τ²I + γ² Σ_k 1_k1_kᵀ` (`levelCov`) and the means `K = L + diag(v)` (`cov`). With

`zⱼ = τ²/(τ² + vⱼ)`, `z_(k) = Σ_{j in k} zⱼ`, `Z_k = γ²/(γ² + τ²/z_(k))`, `Z• = Σ_k Z_k`,

* `collective_best`: `μ̂ = Σ_k (Z_k/Z•)Ȳ_(k)` is best for `μ`, with error `γ²/Z•`;
* `groupRate_best`: `G_k = Z_kȲ_(k) + (1 - Z_k)μ̂` is best for `μ + g_k`, with error
  `γ²(1 - Z_k) + γ²(1 - Z_k)²/Z•`;
* `twoStep_best`: `zⱼȲⱼ + (1 - zⱼ)G_k` is best for `μⱼ`, with error
  `τ²(1 - zⱼ) + (1 - zⱼ)² MSE(G_k)`; `blupWeight_eq_twoStep`: these are the weights `blupWeight`.

A new cohort, whose own part is uncorrelated with the data (`cor:newcohort`):
`newCohort_best` (known group: `G_k`, error `τ² + MSE(G_k)`), `newGroup_best` (new group: `μ̂`,
error `τ² + γ² + γ²/Z•`).

Every group has at least one cohort (`grp` surjective). Known: Jewell (1975), as reported by
Taylor (1979).
-/

open Finset Matrix

namespace Credibility

namespace Core

/-- One unknown mean, `K ≻ 0`: weights `e` with sum one for which `Ke - ℓ` is a constant `c` are
**the** best weights, with error `v - ℓᵀe + c`. -/
lemma best_of_normal_one {J : Type*} [Fintype J] [DecidableEq J] {K : Matrix J J ℝ}
    (hK : K.PosDef) {ℓ e : J → ℝ} {c : ℝ} (v : ℝ) (he : ∀ i, (K *ᵥ e) i = ℓ i + c)
    (h1 : ∑ i, e i = 1) :
    (∀ d : J → ℝ, ∑ i, d i = 1 → predMse K ℓ v e ≤ predMse K ℓ v d)
      ∧ predMse K ℓ v e = v - ℓ ⬝ᵥ e + c := by
  have hn : K *ᵥ e - ℓ = replicateCol Unit (1 : J → ℝ) *ᵥ fun _ => c := by
    funext i
    rw [Pi.sub_apply, he, add_sub_cancel_left]
    simp [mulVec, dotProduct]
  have hX : ∀ d : J → ℝ, ∑ i, d i = 1 → (replicateCol Unit (1 : J → ℝ))ᵀ *ᵥ d = 1 := fun d hd => by
    rw [replicateCol_one_transpose_mulVec, hd]; rfl
  refine ⟨fun d hd => (forall_predMse_le_iff_normal hK.posSemidef _ ℓ v e).2 ⟨_, hn⟩ d
    ((hX d hd).trans (hX e h1).symm), ?_⟩
  rw [predMse_of_normal v hn (hX e h1)]
  simp

end Core

open Credibility.Core

namespace Groups

variable {J G : Type*} [Fintype J] [DecidableEq J] [Fintype G] [DecidableEq G]
variable (grp : J → G) (τ2 γ2 : ℝ) (v : J → ℝ)

/-- The covariances of the levels, `τ²I + γ² Σ_k 1_k1_kᵀ`. -/
noncomputable def levelCov : Matrix J J ℝ := τ2 • 1 + γ2 • Model.sameGroup grp

/-- The covariances of the means, `K = L + diag(v)`. -/
noncomputable def cov : Matrix J J ℝ := levelCov grp τ2 γ2 + diagonal v

/-- The own factor `zⱼ = τ²/(τ² + vⱼ)`. -/
noncomputable def ownZ (j : J) : ℝ := τ2 / (τ2 + v j)

/-- The sum of the own factors of a group, `z_(k)`. -/
noncomputable def sumZ (k : G) : ℝ := ∑ j, if grp j = k then ownZ τ2 v j else 0

/-- The factor of a group, `Z_k = γ²/(γ² + τ²/z_(k))`. -/
noncomputable def groupZ (k : G) : ℝ := γ2 / (γ2 + τ2 / sumZ grp τ2 v k)

/-- The weights of the group mean, `Ȳ_(k) = Σ_{j in k} (zⱼ/z_(k)) Ȳⱼ`. -/
noncomputable def groupMean (k : G) : J → ℝ :=
  fun j => if grp j = k then ownZ τ2 v j / sumZ grp τ2 v k else 0

/-- The weights of the collective estimate, `μ̂ = Σ_k (Z_k/Z•) Ȳ_(k)`. -/
noncomputable def collective : J → ℝ :=
  ∑ k, (groupZ grp τ2 γ2 v k / ∑ l, groupZ grp τ2 γ2 v l) • groupMean grp τ2 v k

/-- The weights of the rate of a group, `G_k = Z_kȲ_(k) + (1 - Z_k)μ̂`. -/
noncomputable def groupRate (k : G) : J → ℝ :=
  groupZ grp τ2 γ2 v k • groupMean grp τ2 v k
    + (1 - groupZ grp τ2 γ2 v k) • collective grp τ2 γ2 v

/-- The weights of the premium in two steps, `Pⱼ = zⱼȲⱼ + (1 - zⱼ)G_k`, `k` the group of `j`. -/
noncomputable def twoStep (j : J) : J → ℝ :=
  ownZ τ2 v j • Pi.single j 1 + (1 - ownZ τ2 v j) • groupRate grp τ2 γ2 v (grp j)

variable {grp τ2 γ2 v}

omit [Fintype J] [Fintype G] in
lemma levelCov_apply (i j : J) : levelCov grp τ2 γ2 i j
    = γ2 * (if grp j = grp i then 1 else 0) + τ2 * (Pi.single i 1 : J → ℝ) j := by
  have h1 : (1 : Matrix J J ℝ) i j = (Pi.single i 1 : J → ℝ) j := by
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  have h2 : Model.sameGroup grp i j = if grp j = grp i then 1 else 0 := by
    simp only [Model.sameGroup, of_apply, eq_comm]
  rw [levelCov, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, h1, h2, smul_eq_mul,
    smul_eq_mul, add_comm]

lemma levelCov_posSemidef (hτ : 0 < τ2) (hγ : 0 < γ2) : (levelCov grp τ2 γ2).PosSemidef :=
  (PosSemidef.one.smul hτ.le).add ((Model.sameGroup_posSemidef grp).smul hγ.le)

lemma cov_posDef (hτ : 0 < τ2) (hγ : 0 < γ2) (hv : ∀ j, 0 < v j) : (cov grp τ2 γ2 v).PosDef :=
  posDef_add_diagonal (levelCov_posSemidef hτ hγ) hv

omit [Fintype G] in
/-- `(Ke)ᵢ = (τ² + vᵢ)eᵢ + γ² Σ_{j in the group of i} eⱼ`. -/
lemma cov_mulVec (e : J → ℝ) (i : J) : (cov grp τ2 γ2 v *ᵥ e) i
    = (τ2 + v i) * e i + γ2 * ∑ j, if grp j = grp i then e j else 0 := by
  rw [cov, add_mulVec, Pi.add_apply, mulVec_diagonal]
  simp only [mulVec, dotProduct, levelCov_apply, add_mul, sum_add_distrib, Pi.single_apply,
    mul_assoc, ite_mul, one_mul, zero_mul, ← mul_sum, sum_ite_eq', mem_univ, ite_true]
  ring

section
variable (hτ : 0 < τ2) (hv : ∀ j, 0 < v j)
include hτ hv

omit [Fintype J] [DecidableEq J] in
lemma ownZ_pos (j : J) : 0 < ownZ τ2 v j := div_pos hτ (add_pos hτ (hv j))

omit [DecidableEq J] [Fintype G] in
lemma sumZ_pos (hgrp : Function.Surjective grp) (k : G) : 0 < sumZ grp τ2 v k := by
  obtain ⟨j, hj⟩ := hgrp k
  refine sum_pos' (fun i _ => ?_) ⟨j, mem_univ j, ?_⟩
  · split_ifs
    exacts [(ownZ_pos hτ hv i).le, le_rfl]
  · rw [ite_eq_left hj]; exact ownZ_pos hτ hv j

omit [DecidableEq J] [Fintype G] in
/-- The weights of a group mean add up to one in its own group and to zero in the others. -/
lemma sum_groupMean_group (hgrp : Function.Surjective grp) (k l : G) :
    (∑ j, if grp j = l then groupMean grp τ2 v k j else 0) = if l = k then 1 else 0 := by
  have hs := (sumZ_pos hτ hv hgrp k).ne'
  split_ifs with h
  · subst h
    rw [← div_self hs]
    conv_rhs => rw [sumZ, sum_div]
    exact sum_congr rfl fun j _ => by unfold groupMean; split_ifs <;> simp_all [sumZ]
  · refine sum_eq_zero fun j _ => ?_
    unfold groupMean
    split_ifs with h1 h2
    exacts [absurd (h1.symm.trans h2) h, rfl, rfl]

omit [DecidableEq J] [Fintype G] in
lemma sum_groupMean (hgrp : Function.Surjective grp) (k : G) :
    ∑ j, groupMean grp τ2 v k j = 1 := by
  have := sum_groupMean_group hτ hv hgrp k k
  rw [ite_eq_left rfl] at this
  rw [← this]
  exact sum_congr rfl fun j _ => by unfold groupMean; split_ifs <;> rfl

variable (hγ : 0 < γ2)
include hγ

omit [DecidableEq J] [Fintype G] in
lemma groupZ_pos (hgrp : Function.Surjective grp) (k : G) : 0 < groupZ grp τ2 γ2 v k :=
  div_pos hγ (add_pos hγ (div_pos hτ (sumZ_pos hτ hv hgrp k)))

omit [DecidableEq J] in
lemma sum_groupZ_pos (hgrp : Function.Surjective grp) (k : G) :
    0 < ∑ l, groupZ grp τ2 γ2 v l :=
  sum_pos (fun l _ => groupZ_pos hτ hv hγ hgrp l) ⟨k, mem_univ k⟩

omit [Fintype G] in
/-- `Cov(Ȳ_(k), Ȳᵢ) = γ²/Z_k` for `i` in group `k`, and zero for the others. -/
lemma cov_mulVec_groupMean (hgrp : Function.Surjective grp) (k : G) (i : J) :
    (cov grp τ2 γ2 v *ᵥ groupMean grp τ2 v k) i
      = γ2 / groupZ grp τ2 γ2 v k * if grp i = k then 1 else 0 := by
  have hs := (sumZ_pos hτ hv hgrp k).ne'
  have hi := (add_pos hτ (hv i)).ne'
  have hd := (add_pos hγ (div_pos hτ (sumZ_pos hτ hv hgrp k))).ne'
  rw [cov_mulVec, sum_groupMean_group hτ hv hgrp, groupZ, div_div_cancel₀ hγ.ne', groupMean]
  split_ifs
  · rw [ownZ]; field_simp; ring
  · ring

/-- `Cov(μ̂, Ȳᵢ) = γ²/Z•` for every `i`. -/
lemma cov_mulVec_collective (hgrp : Function.Surjective grp) (i : J) :
    (cov grp τ2 γ2 v *ᵥ collective grp τ2 γ2 v) i = γ2 / ∑ l, groupZ grp τ2 γ2 v l := by
  rw [collective, mulVec_sum, Finset.sum_apply, sum_eq_single (grp i)]
  · rw [mulVec_smul, Pi.smul_apply, cov_mulVec_groupMean hτ hv hγ hgrp, ite_eq_left rfl, smul_eq_mul]
    have := (groupZ_pos hτ hv hγ hgrp (grp i)).ne'
    field_simp
  · intro k _ hk
    rw [mulVec_smul, Pi.smul_apply, cov_mulVec_groupMean hτ hv hγ hgrp, ite_eq_right hk.symm]
    simp
  · simp

omit [DecidableEq J] hγ in
/-- `μ̂` puts the weight `Z_k/Z•` on group `k`. -/
lemma sum_collective_group (hgrp : Function.Surjective grp) (k : G) :
    (∑ j, if grp j = k then collective grp τ2 γ2 v j else 0)
      = groupZ grp τ2 γ2 v k / ∑ l, groupZ grp τ2 γ2 v l := by
  have h : ∀ j, (if grp j = k then collective grp τ2 γ2 v j else 0)
      = ∑ l, groupZ grp τ2 γ2 v l / (∑ m, groupZ grp τ2 γ2 v m)
          * if grp j = k then groupMean grp τ2 v l j else 0 := fun j => by
    split_ifs <;> simp [collective, Finset.sum_apply]
  simp only [h]
  rw [sum_comm]
  simp only [← mul_sum, sum_groupMean_group hτ hv hgrp]
  simp

omit [DecidableEq J] in
lemma sum_collective (hgrp : Function.Surjective grp) [Nonempty G] :
    ∑ j, collective grp τ2 γ2 v j = 1 := by
  obtain ⟨k⟩ := ‹Nonempty G›
  simp only [collective, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [sum_comm]
  simp only [← mul_sum, sum_groupMean hτ hv hgrp, mul_one, ← sum_div]
  exact div_self (sum_groupZ_pos hτ hv hγ hgrp k).ne'

omit [DecidableEq J] in
lemma sum_groupRate (hgrp : Function.Surjective grp) (k : G) :
    ∑ j, groupRate grp τ2 γ2 v k j = 1 := by
  have : Nonempty G := ⟨k⟩
  simp only [groupRate, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
    sum_groupMean hτ hv hgrp, sum_collective hτ hv hγ hgrp]
  ring

omit [DecidableEq J] hγ in
/-- `G_k` puts the weight `Z_k + (1 - Z_k)Z_k/Z•` on its own group. -/
lemma sum_groupRate_group (hgrp : Function.Surjective grp) (k : G) :
    (∑ j, if grp j = k then groupRate grp τ2 γ2 v k j else 0)
      = groupZ grp τ2 γ2 v k + (1 - groupZ grp τ2 γ2 v k)
          * (groupZ grp τ2 γ2 v k / ∑ l, groupZ grp τ2 γ2 v l) := by
  have h : ∀ j, (if grp j = k then groupRate grp τ2 γ2 v k j else 0)
      = groupZ grp τ2 γ2 v k * (if grp j = k then groupMean grp τ2 v k j else 0)
        + (1 - groupZ grp τ2 γ2 v k) * if grp j = k then collective grp τ2 γ2 v j else 0 :=
    fun j => by split_ifs <;> simp [groupRate]
  simp only [h, sum_add_distrib, ← mul_sum, sum_groupMean_group hτ hv hgrp,
    sum_collective_group hτ hv hgrp, ite_true, mul_one]

/-- `Cov(G_k, Ȳᵢ) = γ²·[i in k] + (1 - Z_k)γ²/Z•`. -/
lemma cov_mulVec_groupRate (hgrp : Function.Surjective grp) (k : G) (i : J) :
    (cov grp τ2 γ2 v *ᵥ groupRate grp τ2 γ2 v k) i
      = γ2 * (if grp i = k then 1 else 0)
        + (1 - groupZ grp τ2 γ2 v k) * (γ2 / ∑ l, groupZ grp τ2 γ2 v l) := by
  have := (groupZ_pos hτ hv hγ hgrp k).ne'
  rw [groupRate, mulVec_add, mulVec_smul, mulVec_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    cov_mulVec_groupMean hτ hv hγ hgrp, cov_mulVec_collective hτ hv hγ hgrp, smul_eq_mul,
    smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ this]

/-- **Groups in two steps (a)** (book, `thm:groups`): `μ̂ = Σ_k (Z_k/Z•)Ȳ_(k)` is the best premium
for `μ`, with mean squared error `γ²/Z•`. -/
theorem collective_best (hgrp : Function.Surjective grp) [Nonempty G] :
    ∑ j, collective grp τ2 γ2 v j = 1
      ∧ (∀ d : J → ℝ, ∑ j, d j = 1 → predMse (cov grp τ2 γ2 v) 0 0 (collective grp τ2 γ2 v)
          ≤ predMse (cov grp τ2 γ2 v) 0 0 d)
      ∧ predMse (cov grp τ2 γ2 v) 0 0 (collective grp τ2 γ2 v)
          = γ2 / ∑ l, groupZ grp τ2 γ2 v l := by
  have h1 := sum_collective hτ hv hγ hgrp
  obtain ⟨hb, he⟩ := best_of_normal_one (cov_posDef hτ hγ hv) (ℓ := 0) 0
    (fun i => by rw [cov_mulVec_collective hτ hv hγ hgrp, Pi.zero_apply, zero_add]) h1
  exact ⟨h1, hb, by rw [he]; simp⟩

/-- **Groups in two steps (b)** (book, `thm:groups`, `eq:groupmse`): `G_k = Z_kȲ_(k) + (1 - Z_k)μ̂`
is the best premium for the group level `μ + g_k`, whose covariance with `Ȳᵢ` is `γ²` in group `k`
and zero elsewhere. Its mean squared error is `γ²(1 - Z_k) + γ²(1 - Z_k)²/Z•`. -/
theorem groupRate_best (hgrp : Function.Surjective grp) (k : G) :
    let ℓ : J → ℝ := fun i => γ2 * if grp i = k then 1 else 0
    ∑ j, groupRate grp τ2 γ2 v k j = 1
      ∧ (∀ d : J → ℝ, ∑ j, d j = 1 → predMse (cov grp τ2 γ2 v) ℓ γ2 (groupRate grp τ2 γ2 v k)
          ≤ predMse (cov grp τ2 γ2 v) ℓ γ2 d)
      ∧ predMse (cov grp τ2 γ2 v) ℓ γ2 (groupRate grp τ2 γ2 v k)
          = γ2 * (1 - groupZ grp τ2 γ2 v k)
            + γ2 * (1 - groupZ grp τ2 γ2 v k) ^ 2 / ∑ l, groupZ grp τ2 γ2 v l := by
  intro ℓ
  have h1 := sum_groupRate hτ hv hγ hgrp k
  obtain ⟨hb, he⟩ := best_of_normal_one (cov_posDef hτ hγ hv) (ℓ := ℓ) γ2
    (cov_mulVec_groupRate hτ hv hγ hgrp k) h1
  refine ⟨h1, hb, ?_⟩
  have hℓ : ℓ ⬝ᵥ groupRate grp τ2 γ2 v k
      = γ2 * ∑ j, if grp j = k then groupRate grp τ2 γ2 v k j else 0 := by
    simp only [ℓ, dotProduct, mul_assoc, ite_mul, one_mul, zero_mul, ← mul_sum]
  rw [he, hℓ, sum_groupRate_group hτ hv hgrp]
  ring

/-- `Cov(Pⱼ, Ȳᵢ) = Cov(μⱼ, Ȳᵢ) + (1 - zⱼ)(1 - Z_k)γ²/Z•`. -/
lemma cov_mulVec_twoStep (hgrp : Function.Surjective grp) (j i : J) :
    (cov grp τ2 γ2 v *ᵥ twoStep grp τ2 γ2 v j) i
      = levelCov grp τ2 γ2 j i + (1 - ownZ τ2 v j) * ((1 - groupZ grp τ2 γ2 v (grp j))
          * (γ2 / ∑ l, groupZ grp τ2 γ2 v l)) := by
  have hj := (add_pos hτ (hv j)).ne'
  have hs : (∑ x, if grp x = grp i then (Pi.single j 1 : J → ℝ) x else 0)
      = if grp i = grp j then 1 else 0 := by
    rw [sum_eq_single j (fun x _ hx => by simp [hx]) (by simp)]
    simp [eq_comm]
  have hz : (τ2 + v i) * (Pi.single j 1 : J → ℝ) i * ownZ τ2 v j
      = τ2 * (Pi.single j 1 : J → ℝ) i := by
    by_cases h : i = j
    · subst h; rw [ownZ]; field_simp
    · simp [h]
  rw [twoStep, mulVec_add, mulVec_smul, mulVec_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    cov_mulVec_groupRate hτ hv hγ hgrp, cov_mulVec, hs, levelCov_apply, smul_eq_mul, smul_eq_mul]
  linear_combination hz

lemma sum_twoStep (hgrp : Function.Surjective grp) (j : J) :
    ∑ i, twoStep grp τ2 γ2 v j i = 1 := by
  simp only [twoStep, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
    sum_groupRate hτ hv hγ hgrp, sum_pi_single', mem_univ, ite_true]
  ring

/-- The premium in two steps has the weights of the best premium for `μⱼ`. -/
theorem blupWeight_eq_twoStep (hgrp : Function.Surjective grp) (j : J) :
    blupWeight (cov grp τ2 γ2 v) (levelCov grp τ2 γ2) j = twoStep grp τ2 γ2 v j :=
  (eq_blupWeight_of_mulVec (cov_posDef hτ hγ hv) _ j
    (fun i => by rw [cov_mulVec_twoStep hτ hv hγ hgrp, add_sub_cancel_left])
    (sum_twoStep hτ hv hγ hgrp j)).symm

/-- **Groups in two steps (c)** (book, `thm:groups`, `eq:twostepmse`): for cohort `j` in group `k`,
`Pⱼ* = zⱼȲⱼ + (1 - zⱼ)G_k` is the best premium for `μⱼ`, with mean squared error
`τ²(1 - zⱼ) + (1 - zⱼ)² MSE(G_k)`. -/
theorem twoStep_best (hgrp : Function.Surjective grp) (j : J) :
    let K := cov grp τ2 γ2 v
    let L := levelCov grp τ2 γ2
    ∑ i, twoStep grp τ2 γ2 v j i = 1
      ∧ (∀ d : J → ℝ, ∑ i, d i = 1 →
          predMse K (L j) (L j j) (twoStep grp τ2 γ2 v j) ≤ predMse K (L j) (L j j) d)
      ∧ predMse K (L j) (L j j) (twoStep grp τ2 γ2 v j)
          = τ2 * (1 - ownZ τ2 v j) + (1 - ownZ τ2 v j) ^ 2
              * predMse K (fun i => γ2 * if grp i = grp j then 1 else 0) γ2
                  (groupRate grp τ2 γ2 v (grp j)) := by
  intro K L
  have h1 := sum_twoStep hτ hv hγ hgrp j
  refine ⟨h1, (best_of_normal_one (cov_posDef hτ hγ hv) _
    (cov_mulVec_twoStep hτ hv hγ hgrp j) h1).1, ?_⟩
  -- the error is the own weight times `vⱼ`
  have hown := predMse_blupWeight_eq_own (levelCov_posSemidef (grp := grp) hτ hγ) hv j
  change predMse K (L j) (L j j) (blupWeight (cov grp τ2 γ2 v) (levelCov grp τ2 γ2) j)
    = blupWeight (cov grp τ2 γ2 v) (levelCov grp τ2 γ2) j j * v j at hown
  rw [blupWeight_eq_twoStep hτ hv hγ hgrp] at hown
  have hcol : collective grp τ2 γ2 v j = groupZ grp τ2 γ2 v (grp j)
      / (∑ l, groupZ grp τ2 γ2 v l) * (ownZ τ2 v j / sumZ grp τ2 v (grp j)) := by
    simp [collective, Finset.sum_apply, groupMean]
  rw [hown, (groupRate_best hτ hv hγ hgrp (grp j)).2.2]
  simp only [twoStep, groupRate, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, hcol,
    groupMean, ite_true]
  have hS := (sum_groupZ_pos hτ hv hγ hgrp (grp j)).ne'
  set S := ∑ l, groupZ grp τ2 γ2 v l
  have hs := sumZ_pos hτ hv hgrp (grp j)
  have hd := (add_pos (mul_pos hγ hs) hτ).ne'
  have hj := (add_pos hτ (hv j)).ne'
  have hs' := hs.ne'
  have hZ : groupZ grp τ2 γ2 v (grp j)
      = γ2 * sumZ grp τ2 v (grp j) / (γ2 * sumZ grp τ2 v (grp j) + τ2) := by
    rw [groupZ]; field_simp
  rw [hZ, ownZ]
  field_simp
  ring

/-- **A new cohort in a known group** (book, `cor:newcohort` (a)): the level `μ + g_k + a₀`, with
`a₀` uncorrelated with all data, has the covariances of the group level `μ + g_k` with the means and
the variance `γ² + τ²`. So `G_k` stays best, with mean squared error `τ² + MSE(G_k)`. -/
theorem newCohort_best (hgrp : Function.Surjective grp) (k : G) :
    let ℓ : J → ℝ := fun i => γ2 * if grp i = k then 1 else 0
    ∑ j, groupRate grp τ2 γ2 v k j = 1
      ∧ (∀ d : J → ℝ, ∑ j, d j = 1 →
          predMse (cov grp τ2 γ2 v) ℓ (γ2 + τ2) (groupRate grp τ2 γ2 v k)
            ≤ predMse (cov grp τ2 γ2 v) ℓ (γ2 + τ2) d)
      ∧ predMse (cov grp τ2 γ2 v) ℓ (γ2 + τ2) (groupRate grp τ2 γ2 v k)
          = τ2 + predMse (cov grp τ2 γ2 v) ℓ γ2 (groupRate grp τ2 γ2 v k) := by
  intro ℓ
  obtain ⟨h1, hb, -⟩ := groupRate_best hτ hv hγ hgrp k
  have hadd : ∀ d : J → ℝ, predMse (cov grp τ2 γ2 v) ℓ (γ2 + τ2) d
      = τ2 + predMse (cov grp τ2 γ2 v) ℓ γ2 d := fun d => by unfold predMse; ring
  refine ⟨h1, fun d hd => ?_, hadd _⟩
  rw [hadd, hadd]
  exact add_le_add_right (hb d hd) _

/-- **A new cohort in a new group** (book, `cor:newcohort` (b)): the level `μ + g₀ + a₀`, with `g₀`
and `a₀` uncorrelated with all data, has covariance zero with every mean and the variance
`γ² + τ²`. So `μ̂` stays best, with mean squared error `τ² + γ² + γ²/Z•`. -/
theorem newGroup_best (hgrp : Function.Surjective grp) [Nonempty G] :
    ∑ j, collective grp τ2 γ2 v j = 1
      ∧ (∀ d : J → ℝ, ∑ j, d j = 1 →
          predMse (cov grp τ2 γ2 v) 0 (γ2 + τ2) (collective grp τ2 γ2 v)
            ≤ predMse (cov grp τ2 γ2 v) 0 (γ2 + τ2) d)
      ∧ predMse (cov grp τ2 γ2 v) 0 (γ2 + τ2) (collective grp τ2 γ2 v)
          = τ2 + γ2 + γ2 / ∑ l, groupZ grp τ2 γ2 v l := by
  obtain ⟨h1, hb, he⟩ := collective_best hτ hv hγ hgrp
  have hadd : ∀ d : J → ℝ, predMse (cov grp τ2 γ2 v) 0 (γ2 + τ2) d
      = (τ2 + γ2) + predMse (cov grp τ2 γ2 v) 0 0 d := fun d => by unfold predMse; ring
  refine ⟨h1, fun d hd => ?_, by rw [hadd, he]⟩
  rw [hadd, hadd]
  exact add_le_add_right (hb d hd) _

end

end Groups

end Credibility
