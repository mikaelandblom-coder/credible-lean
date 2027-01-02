import Credibility.Models.GroupsTwoStep
import Credibility.Reserving.PooledPattern
/-!
# An error shared within regions, and a region with both an error and a level [A]

Book, `book/chapters/ch06.tex`, Definition `def:regionshock`, Theorem `thm:regionshock`, Corollary
`cor:both`. Cohort `j` lies in region `grp j`. The levels are `μⱼ = μ + aⱼ`, `Var aⱼ = τ² > 0`, and the
errors of the means have `Var εⱼ = vⱼ` and the covariance `c_k ≥ 0` for any two cohorts of region `k`,
zero across regions, with `c_k < τ² + vⱼ`. So the means have the covariances `cov`, and with

`zⱼ = τ²/(τ² + vⱼ - c_k)`, `z_(k) = Σ_{j in k} zⱼ`, `S_k = c_k + τ²/z_(k)`, `Z_k = c_k/S_k`,
`V = 1/Σ_k (1/S_k)`, `μ̂ = V Σ_k Ȳ_(k)/S_k`, `G_k = Z_kȲ_(k) + (1 - Z_k)μ̂`:

* `overall_best`: `μ̂` is the best premium for `μ`, with error `V`;
* `premium_best`: `μ̂ + zⱼ(Ȳⱼ - G_k)` is the best premium for `μⱼ`, with error
  `τ²(1 - zⱼ) + zⱼ²c_k(1 - Z_k) + V(1 - zⱼ(1 - Z_k))²`;
* `both_best`: if the level also has a region part, `μⱼ = μ + g_k + aⱼ` with `Var g_k = γ_k² ≥ 0`, the best
  premium is `μ̂ + γ_k²/(γ_k² + c_k)·(G_k - μ̂) + zⱼ(Ȳⱼ - G_k)`, computed with `c_k + γ_k²` for `c_k`.

Each is *the* best: any other weights with sum one have a larger error. Every region has a cohort
(`grp` surjective). `GroupsTwoStep` is the case `c = 0` of `both_best`, one `γ² > 0` for all groups,
with the error written out. Second moments are numbers; credit in the book's chapter 6.
-/

open Finset Matrix

namespace Credibility

namespace Core

/-- One unknown mean, `K ≻ 0`: weights `e` with sum one for which `Ke - ℓ` is a constant are the only
best ones. -/
lemma lt_of_normal_one {J : Type*} [Fintype J] {K : Matrix J J ℝ} (hK : K.PosDef) {ℓ e : J → ℝ}
    {c : ℝ} (v : ℝ) (he : ∀ i, (K *ᵥ e) i = ℓ i + c) (h1 : ∑ i, e i = 1) {d : J → ℝ}
    (hd : ∑ i, d i = 1) (hne : d ≠ e) : predMse K ℓ v e < predMse K ℓ v d := by
  have h0 : (d - e) ⬝ᵥ (K *ᵥ e - ℓ) = 0 := by
    have : K *ᵥ e - ℓ = fun _ => c := funext fun i => by rw [Pi.sub_apply, he, add_sub_cancel_left]
    rw [this]
    simp [dotProduct, ← sum_mul, hd, h1]
  rw [predMse_eq_add_of_orthogonal hK.isHermitian ℓ v h0]
  have := hK.dotProduct_mulVec_pos (x := d - e) (sub_ne_zero.2 hne)
  rw [star_trivial] at this
  linarith

end Core

open Credibility.Core PooledPattern

namespace RegionShock

variable {J G : Type*} [Fintype J] [DecidableEq J] [Fintype G] [DecidableEq G]
variable (grp : J → G) (τ2 : ℝ) (v : J → ℝ) (c : G → ℝ)

/-- The covariances of the means: `τ² + vⱼ` on the diagonal, `c_k` within region `k`, zero across. -/
def cov : Matrix J J ℝ := of fun i j =>
  if i = j then τ2 + v i else if grp i = grp j then c (grp i) else 0

/-- `zⱼ = τ²/(τ² + vⱼ - c_k)`. -/
noncomputable def ownZ (j : J) : ℝ := τ2 / (τ2 + v j - c (grp j))

/-- `z_(k)`, the sum of the `zⱼ` of a region. -/
noncomputable def sumZ (k : G) : ℝ := ∑ j, if grp j = k then ownZ grp τ2 v c j else 0

/-- `S_k = c_k + τ²/z_(k)`, the variance of `Ȳ_(k)`. -/
noncomputable def regVar (k : G) : ℝ := c k + τ2 / sumZ grp τ2 v c k

/-- `Z_k = c_k/S_k`. -/
noncomputable def regZ (k : G) : ℝ := c k / regVar grp τ2 v c k

/-- `V = 1/Σ_k (1/S_k)`. -/
noncomputable def overallVar : ℝ := 1 / ∑ k, 1 / regVar grp τ2 v c k

/-- The weights of the region's mean, `Ȳ_(k) = Σ_{j in k} (zⱼ/z_(k))Ȳⱼ`. -/
noncomputable def regMean (k : G) : J → ℝ :=
  fun j => if grp j = k then ownZ grp τ2 v c j / sumZ grp τ2 v c k else 0

/-- The weights of the overall figure, `μ̂ = V Σ_k Ȳ_(k)/S_k`. -/
noncomputable def overall : J → ℝ :=
  overallVar grp τ2 v c • ∑ k, (1 / regVar grp τ2 v c k) • regMean grp τ2 v c k

/-- The weights of the region's figure, `G_k = Z_kȲ_(k) + (1 - Z_k)μ̂`. -/
noncomputable def regFigure (k : G) : J → ℝ :=
  regZ grp τ2 v c k • regMean grp τ2 v c k + (1 - regZ grp τ2 v c k) • overall grp τ2 v c

/-- The weights of the premium under a shared error, `μ̂ + zⱼ(Ȳⱼ - G_k)`, `k` the region of `j`. -/
noncomputable def premium (j : J) : J → ℝ :=
  overall grp τ2 v c + ownZ grp τ2 v c j • (Pi.single j 1 - regFigure grp τ2 v c (grp j))

variable {grp τ2 v c}

omit [Fintype J] in
/-- `cov = Σ_k c_k 1_k1_kᵀ + diag(τ² + vⱼ - c_k)`. -/
lemma cov_eq : cov grp τ2 v c = perMat grp * diagonal c * (perMat grp)ᵀ
    + diagonal fun j => τ2 + v j - c (grp j) := by
  ext i j
  by_cases h : i = j
  · subst h; simp [cov, perMat, Matrix.mul_apply, diagonal_apply]
  · by_cases hg : grp i = grp j <;>
      simp [cov, perMat, Matrix.mul_apply, diagonal_apply, h, hg, eq_comm]

omit [Fintype G] in
/-- `(Ke)ᵢ = (τ² + vᵢ - c_k)eᵢ + c_k Σ_{j in k} eⱼ`, `k` the region of `i`. -/
lemma cov_mulVec [Finite G] (e : J → ℝ) (i : J) : (cov grp τ2 v c *ᵥ e) i
    = (τ2 + v i - c (grp i)) * e i + c (grp i) * ∑ j, if grp j = grp i then e j else 0 := by
  have := Fintype.ofFinite G
  rw [cov_eq, add_mulVec, Pi.add_apply, mulVec_diagonal, ← mulVec_mulVec, ← mulVec_mulVec,
    perMat_mulVec, mulVec_diagonal, add_comm]
  simp [perMat, mulVec, dotProduct]

section
variable (hτ : 0 < τ2) (hc : ∀ k, 0 ≤ c k) (hv : ∀ j, c (grp j) < τ2 + v j)

include hc hv in
lemma cov_posDef : (cov grp τ2 v c).PosDef := by
  rw [cov_eq]
  refine posDef_add_diagonal ?_ fun j => sub_pos.2 (hv j)
  have := (posSemidef_diagonal_iff.2 hc).mul_mul_conjTranspose_same (perMat grp)
  rwa [conjTranspose_eq_transpose_of_trivial] at this

include hτ hv

omit [Fintype J] [DecidableEq J] [Fintype G] [DecidableEq G] in
lemma ownZ_pos (j : J) : 0 < ownZ grp τ2 v c j := div_pos hτ (sub_pos.2 (hv j))

variable (hgrp : Function.Surjective grp)
include hgrp

omit [DecidableEq J] [Fintype G] in
lemma sumZ_pos (k : G) : 0 < sumZ grp τ2 v c k := by
  obtain ⟨j, hj⟩ := hgrp k
  refine sum_pos' (fun i _ => ?_) ⟨j, mem_univ j, ?_⟩
  · split_ifs
    exacts [(ownZ_pos hτ hv i).le, le_rfl]
  · rw [ite_eq_left hj]; exact ownZ_pos hτ hv j

omit [DecidableEq J] [Fintype G] in
lemma sum_regMean_region (k l : G) :
    (∑ j, if grp j = l then regMean grp τ2 v c k j else 0) = if l = k then 1 else 0 := by
  have hs := (sumZ_pos hτ hv hgrp k).ne'
  split_ifs with h
  · subst h
    rw [← div_self hs]
    conv_rhs => rw [sumZ, sum_div]
    exact sum_congr rfl fun j _ => by unfold regMean; split_ifs <;> simp_all [sumZ]
  · refine sum_eq_zero fun j _ => ?_
    unfold regMean
    split_ifs with h1 h2
    exacts [absurd (h1.symm.trans h2) h, rfl, rfl]

omit [DecidableEq J] [Fintype G] in
lemma sum_regMean (k : G) : ∑ j, regMean grp τ2 v c k j = 1 := by
  have := sum_regMean_region hτ hv hgrp k k
  rw [ite_eq_left rfl] at this
  rw [← this]
  exact sum_congr rfl fun j _ => by unfold regMean; split_ifs <;> rfl

include hc

omit [DecidableEq J] [Fintype G] in
lemma regVar_pos (k : G) : 0 < regVar grp τ2 v c k :=
  add_pos_of_nonneg_of_pos (hc k) (div_pos hτ (sumZ_pos hτ hv hgrp k))

omit [DecidableEq J] in
lemma sum_regVar_pos [Nonempty G] : 0 < ∑ k, 1 / regVar grp τ2 v c k :=
  sum_pos (fun k _ => one_div_pos.2 (regVar_pos hτ hc hv hgrp k)) univ_nonempty

omit [Fintype G] hc in
/-- `Cov(Ȳ_(k), Ȳᵢ) = S_k` for `i` in region `k`, and zero for the others. -/
lemma cov_mulVec_regMean [Finite G] (k : G) (i : J) :
    (cov grp τ2 v c *ᵥ regMean grp τ2 v c k) i
      = regVar grp τ2 v c k * if grp i = k then 1 else 0 := by
  have hs := (sumZ_pos hτ hv hgrp k).ne'
  have hi := (sub_pos.2 (hv i)).ne'
  rw [cov_mulVec, sum_regMean_region hτ hv hgrp, regMean]
  split_ifs with h
  · subst h; rw [ownZ, regVar]; field_simp; ring
  · ring

/-- `Cov(μ̂, Ȳᵢ) = V` for every `i`. -/
lemma cov_mulVec_overall (i : J) :
    (cov grp τ2 v c *ᵥ overall grp τ2 v c) i = overallVar grp τ2 v c := by
  have := (regVar_pos hτ hc hv hgrp (grp i)).ne'
  rw [overall, mulVec_smul, Pi.smul_apply, mulVec_sum, Finset.sum_apply, sum_eq_single (grp i)]
  · rw [mulVec_smul, Pi.smul_apply, cov_mulVec_regMean hτ hv hgrp, ite_eq_left rfl, smul_eq_mul,
      smul_eq_mul]
    field_simp
  · intro k _ hk
    rw [mulVec_smul, Pi.smul_apply, cov_mulVec_regMean hτ hv hgrp, ite_eq_right hk.symm]
    simp
  · simp

omit [DecidableEq J] in
lemma sum_overall [Nonempty G] : ∑ j, overall grp τ2 v c j = 1 := by
  simp only [overall, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← mul_sum]
  rw [sum_comm]
  simp only [← mul_sum, sum_regMean hτ hv hgrp, mul_one, overallVar]
  exact one_div_mul_cancel (sum_regVar_pos hτ hc hv hgrp).ne'

/-- `Cov(G_k, Ȳᵢ) = c_k·[i in k] + (1 - Z_k)V`. -/
lemma cov_mulVec_regFigure (k : G) (i : J) :
    (cov grp τ2 v c *ᵥ regFigure grp τ2 v c k) i
      = c k * (if grp i = k then 1 else 0)
        + (1 - regZ grp τ2 v c k) * overallVar grp τ2 v c := by
  have := (regVar_pos hτ hc hv hgrp k).ne'
  rw [regFigure, mulVec_add, mulVec_smul, mulVec_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    cov_mulVec_regMean hτ hv hgrp, cov_mulVec_overall hτ hc hv hgrp, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, regZ, div_mul_cancel₀ _ this]

omit [DecidableEq J] in
lemma sum_regFigure (k : G) : ∑ j, regFigure grp τ2 v c k j = 1 := by
  have : Nonempty G := ⟨k⟩
  simp only [regFigure, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
    sum_regMean hτ hv hgrp, sum_overall hτ hc hv hgrp]
  ring

/-- `Cov(Pⱼ, Ȳᵢ) = τ²·[i = j] + V(1 - zⱼ(1 - Z_k))`. -/
lemma cov_mulVec_premium (j i : J) :
    (cov grp τ2 v c *ᵥ premium grp τ2 v c j) i
      = τ2 * (Pi.single j 1 : J → ℝ) i + overallVar grp τ2 v c
          * (1 - ownZ grp τ2 v c j * (1 - regZ grp τ2 v c (grp j))) := by
  have hj := (sub_pos.2 (hv j)).ne'
  have hs : (∑ x, if grp x = grp i then (Pi.single j 1 : J → ℝ) x else 0)
      = if grp i = grp j then 1 else 0 := by
    rw [sum_eq_single j (fun x _ hx => by simp [hx]) (by simp)]
    simp [eq_comm]
  have hz : (τ2 + v i - c (grp i)) * (Pi.single j 1 : J → ℝ) i * ownZ grp τ2 v c j
      = τ2 * (Pi.single j 1 : J → ℝ) i := by
    by_cases h : i = j
    · subst h; rw [ownZ]; field_simp
    · simp [h]
  have hg : c (grp i) * (if grp i = grp j then (1 : ℝ) else 0)
      = c (grp j) * if grp i = grp j then 1 else 0 := by
    split_ifs with h
    · rw [h]
    · simp
  rw [premium, mulVec_add, mulVec_smul, mulVec_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
    cov_mulVec_overall hτ hc hv hgrp, cov_mulVec_regFigure hτ hc hv hgrp, cov_mulVec, hs,
    smul_eq_mul, hg]
  linear_combination hz

lemma sum_premium (j : J) : ∑ i, premium grp τ2 v c j i = 1 := by
  have : Nonempty G := ⟨grp j⟩
  simp only [premium, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, sum_add_distrib,
    ← mul_sum, sum_sub_distrib, sum_overall hτ hc hv hgrp, sum_regFigure hτ hc hv hgrp,
    sum_pi_single', mem_univ, ite_true]
  ring

/-- **An error shared within regions (a)** (book, `thm:regionshock`): `μ̂` is the best premium for `μ`
from the means, with mean squared error `V`. -/
theorem overall_best [Nonempty G] :
    let MSE := predMse (cov grp τ2 v c) 0 0
    ∑ j, overall grp τ2 v c j = 1
      ∧ (∀ d : J → ℝ, ∑ j, d j = 1 → d ≠ overall grp τ2 v c → MSE (overall grp τ2 v c) < MSE d)
      ∧ MSE (overall grp τ2 v c) = overallVar grp τ2 v c := by
  have hn : ∀ i, (cov grp τ2 v c *ᵥ overall grp τ2 v c) i
      = (0 : J → ℝ) i + overallVar grp τ2 v c := fun i => by
    rw [cov_mulVec_overall hτ hc hv hgrp, Pi.zero_apply, zero_add]
  have h1 := sum_overall hτ hc hv hgrp
  exact ⟨h1, fun d hd hne => lt_of_normal_one (cov_posDef hc hv) 0 hn h1 hd hne,
    by rw [(best_of_normal_one (cov_posDef hc hv) 0 hn h1).2]; simp⟩

/-- **An error shared within regions (b)** (book, `thm:regionshock`): for cohort `j` in region `k`,
`μ̂ + zⱼ(Ȳⱼ - G_k)` is the best premium for `μⱼ` from the means, with mean squared error
`τ²(1 - zⱼ) + zⱼ²c_k(1 - Z_k) + V(1 - zⱼ(1 - Z_k))²`. -/
theorem premium_best (j : J) :
    let MSE := predMse (cov grp τ2 v c) (τ2 • Pi.single j 1) τ2
    let z := ownZ grp τ2 v c j
    let Z := regZ grp τ2 v c (grp j)
    ∑ i, premium grp τ2 v c j i = 1
      ∧ (∀ d : J → ℝ, ∑ i, d i = 1 → d ≠ premium grp τ2 v c j →
          MSE (premium grp τ2 v c j) < MSE d)
      ∧ MSE (premium grp τ2 v c j) = τ2 * (1 - z) + z ^ 2 * c (grp j) * (1 - Z)
          + overallVar grp τ2 v c * (1 - z * (1 - Z)) ^ 2 := by
  intro MSE z Z
  have h1 := sum_premium hτ hc hv hgrp j
  have hn := cov_mulVec_premium hτ hc hv hgrp j
  refine ⟨h1, fun d hd hne => lt_of_normal_one (cov_posDef hc hv) _ hn h1 hd hne, ?_⟩
  rw [show MSE (premium grp τ2 v c j) = _ from
    (best_of_normal_one (cov_posDef hc hv) τ2 hn h1).2]
  -- the own weight
  have hov : overall grp τ2 v c j = overallVar grp τ2 v c
      * (1 / regVar grp τ2 v c (grp j) * (ownZ grp τ2 v c j / sumZ grp τ2 v c (grp j))) := by
    simp [overall, Finset.sum_apply, regMean]
  have hd : (τ2 • Pi.single j 1 : J → ℝ) ⬝ᵥ premium grp τ2 v c j
      = τ2 * premium grp τ2 v c j j := by
    rw [smul_dotProduct, single_one_dotProduct, smul_eq_mul]
  have hs := (sumZ_pos hτ hv hgrp (grp j)).ne'
  have hS := (regVar_pos hτ hc hv hgrp (grp j)).ne'
  -- `τ²/(z_(k)S_k) = 1 - Z_k` and `Z_k = c_k/S_k`
  have hR : τ2 * (1 / regVar grp τ2 v c (grp j) * (1 / sumZ grp τ2 v c (grp j))) = 1 - Z := by
    simp only [Z, regZ]
    rw [eq_sub_iff_add_eq, ← sub_eq_zero]
    field_simp
    rw [regVar]
    field_simp
    ring
  have hZ : Z = c (grp j) * (1 / regVar grp τ2 v c (grp j)) := by
    simp only [Z, regZ]; ring
  rw [show (fun i => τ2 * (Pi.single j 1 : J → ℝ) i) ⬝ᵥ premium grp τ2 v c j
    = τ2 * premium grp τ2 v c j j from hd]
  simp only [premium, regFigure, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_eq_same, hov, regMean, ite_true]
  change τ2 - τ2 * (_ + z * (1 - (Z * (z / _) + (1 - Z) * _))) + _ * (1 - z * (1 - Z)) = _
  linear_combination (-overallVar grp τ2 v c * z + z ^ 2 * (1 - Z) * overallVar grp τ2 v c
    + z ^ 2 * c (grp j)) * hR + z ^ 2 * τ2 * (1 / sumZ grp τ2 v c (grp j)) * hZ

/-- **A region with both a shared error and a level of its own** (book, `cor:both`): the level is
`μⱼ = μ + g_k + aⱼ`, `Var g_k = γ_k² ≥ 0`. The means then have the covariances `cov` with `c_k + γ_k²` and
`vⱼ + γ_k²` in the place of `c_k` and `vⱼ`, the target has the covariance `τ²[i = j] + γ_k²[i in k]` with
`Ȳᵢ` and the variance `τ² + γ_k²`, and `zⱼ` is as before. The best premium keeps the part
`γ_k²/(γ_k² + c_k)` of the region's difference `G_k - μ̂` (zero if `γ_k² + c_k = 0`). -/
theorem both_best {γ2 : G → ℝ} (hγ : ∀ k, 0 ≤ γ2 k) (j : J) :
    let v' : J → ℝ := fun i => v i + γ2 (grp i)
    let c' := c + γ2
    let k := grp j
    let P := overall grp τ2 v' c'
      + (γ2 k / (γ2 k + c k)) • (regFigure grp τ2 v' c' k - overall grp τ2 v' c')
      + ownZ grp τ2 v c j • (Pi.single j 1 - regFigure grp τ2 v' c' k)
    let MSE := predMse (cov grp τ2 v' c')
      (fun i => τ2 * (Pi.single j 1 : J → ℝ) i + γ2 k * if grp i = k then 1 else 0) (τ2 + γ2 k)
    ∑ i, P i = 1 ∧ ∀ d : J → ℝ, ∑ i, d i = 1 → d ≠ P → MSE P < MSE d := by
  intro v' c' k P MSE
  have hc' : ∀ k, 0 ≤ c' k := fun k => add_nonneg (hc k) (hγ k)
  have hv' : ∀ j, c' (grp j) < τ2 + v' j := fun j => by
    simp only [c', v', Pi.add_apply]; linarith [hv j]
  have hz : ownZ grp τ2 v c j = ownZ grp τ2 v' c' j := by
    simp only [ownZ, c', v', Pi.add_apply]; congr 1; ring
  have hP : P = premium grp τ2 v' c' j
      + (γ2 k / (γ2 k + c k)) • (regFigure grp τ2 v' c' k - overall grp τ2 v' c') := by
    simp only [P, premium, hz, k]; abel
  have : Nonempty G := ⟨k⟩
  have h1 : ∑ i, P i = 1 := by
    simp only [hP, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, sum_add_distrib,
      ← mul_sum, sum_sub_distrib, sum_premium hτ hc' hv' hgrp, sum_regFigure hτ hc' hv' hgrp,
      sum_overall hτ hc' hv' hgrp, sub_self, mul_zero, add_zero]
  have hg : γ2 k / (γ2 k + c k) * c' k = γ2 k := by
    rcases (add_nonneg (hγ k) (hc k)).eq_or_lt with h | h
    · have : γ2 k = 0 := by linarith [hγ k, hc k]
      simp [this]
    · simp only [c', Pi.add_apply]; rw [add_comm (c k)]; exact div_mul_cancel₀ _ h.ne'
  refine ⟨h1, fun d hd hne => lt_of_normal_one (cov_posDef hc' hv') _
    (c := overallVar grp τ2 v' c' * (1 - ownZ grp τ2 v' c' j * (1 - regZ grp τ2 v' c' k))
      - γ2 k / (γ2 k + c k) * (regZ grp τ2 v' c' k * overallVar grp τ2 v' c'))
    (fun i => ?_) h1 hd hne⟩
  rw [hP, mulVec_add, mulVec_smul, mulVec_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
    cov_mulVec_premium hτ hc' hv' hgrp, cov_mulVec_regFigure hτ hc' hv' hgrp,
    cov_mulVec_overall hτ hc' hv' hgrp, smul_eq_mul]
  linear_combination (if grp i = k then (1 : ℝ) else 0) * hg

end

end RegionShock

end Credibility
