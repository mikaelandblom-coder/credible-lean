import Credibility.Price.SafeFit
import Credibility.Models.Crossed
import Credibility.Models.Kalman
import Credibility.Core.CoreVector
/-!
# When a fitted rate is safe, model by model (Finding 133; extension)

`Price/SafeFit` compares a rate on wrong second moments with the tariff, with the volume-weighted
average and with own experience, for `K = L + V`. Each half needs one pattern: against the tariff
and the average the levels' `L`, against own experience the noise's `V`. What is part of the target
goes into `L`, the rest into `V`. This file states the models a reader would look up by name; the
table of all of them is in `notes/goal-safety.md`, BF against chain ladder in
`Reserving/Benktander` (`mack_factorTwo`).

* **Groups, crossed levels**: several level variances. Against own experience each may be wrong on
  its own, as long as none is understated by more than two (`Model.predMse_blup_groups_le_own`,
  `Crossed.predMse_blup_crossed_le_own`). Against the tariff their *ratio* matters: a cohort without data,
  predicted from one neighbour in its group, is no worse than the tariff **iff** the group share is
  not overstated by more than two (`Model.predMse_neighbour_le_iff`), however right the rest is.
* **Kalman**: own experience is last year's observation carried forward, `φ_N x_N`. Start and drift
  variances may each be wrong (`Kalman.predMse_le_last_year`); against the known mean only by one
  common factor (`Kalman.predMse_le_mean`).
* **Matrix credibility**: every premium `aᵀμⱼ` is a scalar target, so nothing new is needed; the
  level matrix may have any shape with `νL ⪯ 2L̂` (`CoreVector.linMse_blupW_le_own`).

The working moments are given numbers, not fitted on the same data. Second moments only.
-/

open Matrix

namespace Credibility

/-! ### Groups and crossed levels -/

namespace Crossed

variable {n A T q : Type*} [Fintype n] [DecidableEq n] [DecidableEq A] [DecidableEq T]
  [Fintype A] [Fintype T] [Fintype q] [DecidableEq q] (row : n → A) (col : n → T)

/-- **Crossed levels against own experience**: noise `νΣ` with the right pattern, and row, column
and cell variances each at least `ν/2` times the right one, their ratios free. The plug-in BLUP is
never worse than `wᵀy`, for every cell and every total `w`, any cells, any design. -/
theorem predMse_blup_crossed_le_own {α β γ α' β' γ' ν : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hν : 0 < ν) (h1 : ν * α ≤ 2 * α') (h2 : ν * β ≤ 2 * β') (h3 : ν * γ ≤ 2 * γ')
    {S : Matrix n n ℝ} (hS : S.PosDef) {X : Matrix n q ℝ} (hX : Function.Injective X.mulVec)
    (w : n → ℝ) :
    Core.predMse (K row col α β γ S) (levelCov row col α β γ *ᵥ w)
        (w ⬝ᵥ (levelCov row col α β γ *ᵥ w))
        (Core.blup (K row col α' β' γ' (ν • S)) X (levelCov row col α' β' γ' *ᵥ w) (Xᵀ *ᵥ w))
      ≤ w ⬝ᵥ (S *ᵥ w) := by
  have h0 : ∀ {x x' : ℝ}, 0 ≤ x → ν * x ≤ 2 * x' → 0 ≤ x' := fun hx h => by
    nlinarith [mul_nonneg hν.le hx]
  refine Core.predMse_blup_le_own_of_level (levelCov_posSemidef row col hα hβ hγ).1 hS.posSemidef
    hν (fun c _ => ?_)
    (K_posDef row col (h0 hα h1) (h0 hβ h2) (h0 hγ h3) (hS.smul hν)) hX w
  have hq : ∀ {Q : Matrix n n ℝ}, Q.PosSemidef → 0 ≤ c ⬝ᵥ (Q *ᵥ c) := fun h => by
    simpa using h.dotProduct_mulVec_nonneg c
  simp only [levelCov, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_right h1 (hq (Model.sameGroup_posSemidef row)),
    mul_le_mul_of_nonneg_right h2 (hq (Model.sameGroup_posSemidef col)),
    mul_le_mul_of_nonneg_right h3 (hq (PosSemidef.one (n := n) (R := ℝ)))]

end Crossed

namespace Model

variable {J G q : Type*} [Fintype J] [DecidableEq J] [Fintype G] [DecidableEq G]
  [Fintype q] [DecidableEq q] (grp : J → G)

/-- **Groups against own experience**: the group share `φ` may be wrong. It is enough that the
cohorts' own variance `(1-φ)τ²` and the groups' `φτ²` are each at least `ν/2` times the right one. -/
theorem predMse_blup_groups_le_own {τ2 φ τ2' φ' ν : ℝ} (hτ : 0 ≤ τ2) (h0 : 0 ≤ φ) (h1 : φ ≤ 1)
    (hν : 0 < ν) (hown : ν * ((1 - φ) * τ2) ≤ 2 * ((1 - φ') * τ2'))
    (hgrp : ν * (φ * τ2) ≤ 2 * (φ' * τ2')) {S : Matrix J J ℝ} (hS : S.PosDef)
    {X : Matrix J q ℝ} (hX : Function.Injective X.mulVec) (w : J → ℝ) :
    Core.predMse (levelCovG grp τ2 φ + S) (levelCovG grp τ2 φ *ᵥ w)
        (w ⬝ᵥ (levelCovG grp τ2 φ *ᵥ w))
        (Core.blup (levelCovG grp τ2' φ' + ν • S) X (levelCovG grp τ2' φ' *ᵥ w) (Xᵀ *ᵥ w))
      ≤ w ⬝ᵥ (S *ᵥ w) := by
  have e : ∀ t f : ℝ, levelCovG grp t f = Crossed.levelCov grp grp (f * t) 0 ((1 - f) * t) :=
    fun t f => by
      rw [levelCovG_eq_add_sameGroup, Crossed.levelCov, zero_smul, add_zero, add_comm]
  simp only [e]
  exact Crossed.predMse_blup_crossed_le_own grp grp (mul_nonneg h0 hτ) le_rfl
    (mul_nonneg (sub_nonneg.2 h1) hτ) hν hgrp (by simp) hown hS hX w

omit [Fintype J] [Fintype G] in
/-- **Against the tariff the group share has its own factor two.** Cohort `j` has no data and is
predicted from cohort `i ≠ j` of the same group (noise variance `s`), with `τ²` and `s` right and
the group share taken as `φ̂ > 0`. The rule is no worse than the known tariff **iff** `φ̂ ≤ 2φ`. -/
theorem predMse_neighbour_le_iff {i j : J} (hij : i ≠ j) (hg : grp i = grp j) {τ2 φ φ' s : ℝ}
    (hτ : 0 < τ2) (hφ' : 0 < φ') (hs : 0 ≤ s) :
    Core.predMse (of fun _ _ : Unit => levelCovG grp τ2 φ i i + s)
        (fun _ => levelCovG grp τ2 φ i j) τ2
        (Core.blup (of fun _ _ : Unit => levelCovG grp τ2 φ' i i + s) (0 : Matrix Unit (Fin 0) ℝ)
          (fun _ => levelCovG grp τ2 φ' i j) 0) ≤ τ2
      ↔ φ' ≤ 2 * φ := by
  have hd : 0 < τ2 + s := by linarith
  have hb : Core.blup (of fun _ _ : Unit => levelCovG grp τ2 φ' i i + s)
      (0 : Matrix Unit (Fin 0) ℝ) (fun _ => levelCovG grp τ2 φ' i j) 0
      = fun _ => φ' * τ2 / (τ2 + s) := by
    have hK : (of fun _ _ : Unit => levelCovG grp τ2 φ' i i + s).PosDef := by
      have e : (of fun _ _ : Unit => levelCovG grp τ2 φ' i i + s) = (τ2 + s) • (1 : Matrix Unit Unit ℝ) := by
        ext; simp [levelCovG_apply]
      rw [e]; exact PosDef.one.smul hd
    refine (Core.eq_blup_of_normal (c := 0) hK (fun _ _ _ => Subsingleton.elim _ _) _ _ ?_
      (Subsingleton.elim _ _)).symm
    ext
    simp [mulVec, dotProduct, levelCovG_apply, hij, hg]
    field_simp
    ring
  have e : Core.predMse (of fun _ _ : Unit => levelCovG grp τ2 φ i i + s)
      (fun _ => levelCovG grp τ2 φ i j) τ2 (fun _ => φ' * τ2 / (τ2 + s))
      = τ2 + φ' * τ2 ^ 2 / (τ2 + s) * (φ' - 2 * φ) := by
    simp [Core.predMse, levelCovG_apply, hij, hg, mulVec, dotProduct]
    field_simp
    ring
  rw [hb, e, add_le_iff_nonpos_right, ← mul_zero (φ' * τ2 ^ 2 / (τ2 + s)),
    mul_le_mul_iff_right₀ (by positivity), sub_nonpos]

end Model

/-! ### Kalman -/

namespace Kalman

variable (M M' : Kalman) (N : ℕ)

/-- The state covariance is monotone in the start and drift variances: if `a·σ²ᵤ ≤ b·σ̂²ᵤ` for each
year's innovation and the persistence is the same, then `a·cᵀLc ≤ b·cᵀL̂c`. -/
theorem quad_stateCovMat_le (hφ : M'.φ = M.φ) {a b : ℝ} (h0 : a * M.p0 ≤ b * M'.p0)
    (hq : ∀ t, a * M.q t ≤ b * M'.q t) (c : Fin N → ℝ) :
    a * (c ⬝ᵥ (M.stateCovMat N *ᵥ c)) ≤ b * (c ⬝ᵥ (M'.stateCovMat N *ᵥ c)) := by
  let D : Kalman :=
    { φ := M.φ, q := fun t => b * M'.q t - a * M.q t, p0 := b * M'.p0 - a * M.p0, r := M.r
      q_nonneg := fun t => sub_nonneg.2 (hq t), p0_nonneg := sub_nonneg.2 h0, r_pos := M.r_pos }
  have hi : ∀ u, D.innov u = b * M'.innov u - a * M.innov u := fun u => by cases u <;> rfl
  have ht : ∀ u t, M'.trans u t = M.trans u t := fun u t => by simp only [trans, hφ]
  have e : D.stateCovMat N = b • M'.stateCovMat N - a • M.stateCovMat N := by
    ext t s
    simp only [stateCovMat, stateCov, of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hD : ∀ x y, D.trans x y = M.trans x y := fun _ _ => rfl
    rw [hi, ht, ht, hD, hD]
    ring
  have := (D.stateCovMat_posSemidef N).dotProduct_mulVec_nonneg c
  rw [e] at this
  simp only [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul] at this
  linarith

/-- The covariance with next year's shock is `φ_N` times that with this year's:
`ℓ = L(φ_N e_N)`. -/
theorem ell_succ_eq :
    M.ell (N + 1) = M.stateCovMat (N + 1) *ᵥ Pi.single (Fin.last N) (M.φ N) := by
  ext t
  rw [mulVec_single, ell, M.stateCov_succ_right (Nat.lt_succ_iff.1 t.isLt)]
  exact mul_comm _ _

/-- **Kalman against the known mean**: working start and drift variances `λ` times the right ones
(one common factor), the right persistence, yearly noise `r̂` of any shape with `λr ≤ 2r̂`. The
working Kalman predictor of next year's shock is never worse than predicting no shock. -/
theorem predMse_le_mean {lam : ℝ} (hl : 0 < lam) (hφ : M'.φ = M.φ) (h0 : M'.p0 = lam * M.p0)
    (hq : ∀ t, M'.q t = lam * M.q t) (hr : ∀ t, lam * M.r t ≤ 2 * M'.r t) :
    Core.predMse (M.K N) (M.ell N) (M.var N) (M'.kalmanWeight N) ≤ M.var N := by
  have hs : ∀ t s, M'.stateCov t s = lam * M.stateCov t s := fun t s => by
    have hi : ∀ u, M'.innov u = lam * M.innov u := fun u => by
      cases u with
      | zero => exact h0
      | succ u => exact hq u
    simp only [stateCov, trans, hφ, hi, Finset.mul_sum, mul_assoc]
  have hL : M'.stateCovMat N = lam • M.stateCovMat N := by ext t s; exact hs t s
  have hK : M'.K N = lam • M.stateCovMat N + diagonal fun t : Fin N => M'.r t := by
    rw [K_eq, hL]
  have h1 := Core.predMse_blup_le_average (X := (0 : Matrix (Fin N) (Fin 0) ℝ)) (a := 0) (γ := 0)
    (γ' := 0) (V := diagonal fun t : Fin N => M.r t) (M.stateCovMat_posSemidef N)
    (isHermitian_diagonal _) hl (fun c _ => ?_) (hK ▸ M'.K_posDef N)
    (fun _ _ _ => Subsingleton.elim _ _) (by simp) (by simp) (M.ell N) (M.var N)
  · rw [← hK, ← K_eq, show lam • M.ell N = M'.ell N from funext fun t => (hs t N).symm,
      mulVec_zero, ← weight_eq_blup] at h1
    simpa [Core.predMse] using h1
  · simp only [mulVec_diagonal, dotProduct, Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ => by nlinarith [hr t, mul_self_nonneg (c t)]

/-- **Kalman against last year's observation.** The right persistence and noise pattern
(`r̂ = νr`), start and drift variances each at least `ν/2` times the right ones, their ratios free.
The working Kalman predictor of next year's shock is never worse than last year's observation
carried forward, `φ_N x_N`. -/
theorem predMse_le_last_year {ν : ℝ} (hν : 0 < ν) (hφ : M'.φ = M.φ) (h0 : ν * M.p0 ≤ 2 * M'.p0)
    (hq : ∀ t, ν * M.q t ≤ 2 * M'.q t) (hr : ∀ t, M'.r t = ν * M.r t) :
    Core.predMse (M.K (N + 1)) (M.ell (N + 1)) (M.var (N + 1)) (M'.kalmanWeight (N + 1))
      ≤ Core.predMse (M.K (N + 1)) (M.ell (N + 1)) (M.var (N + 1))
          (Pi.single (Fin.last N) (M.φ N)) := by
  set w : Fin (N + 1) → ℝ := Pi.single (Fin.last N) (M.φ N) with hw
  have hK : M'.K (N + 1) = M'.stateCovMat (N + 1)
      + ν • diagonal fun t : Fin (N + 1) => M.r t := by
    rw [K_eq, ← diagonal_smul]; congr 2; exact funext fun t => hr t
  have hℓ : M'.stateCovMat (N + 1) *ᵥ w = M'.ell (N + 1) := by rw [ell_succ_eq, hφ]
  have h1 := Core.predMse_blup_le_own_of_level (X := (0 : Matrix (Fin (N + 1)) (Fin 0) ℝ))
    (M.stateCovMat_posSemidef (N + 1)).1
    (PosSemidef.diagonal fun t : Fin (N + 1) => (M.r_pos t).le) hν
    (fun c _ => M.quad_stateCovMat_le M' (N + 1) hφ h0 hq c) (hK ▸ M'.K_posDef (N + 1))
    (fun _ _ _ => Subsingleton.elim _ _) w
  rw [← Core.predMse_own (M.stateCovMat_posSemidef (N + 1)).1
    (diagonal fun t : Fin (N + 1) => M.r t) w, ← hK, ← K_eq, hℓ, ← ell_succ_eq,
    Subsingleton.elim ((0 : Matrix (Fin (N + 1)) (Fin 0) ℝ)ᵀ *ᵥ w) 0, ← weight_eq_blup] at h1
  simp only [Core.predMse] at h1 ⊢
  linarith

end Kalman

/-! ### Matrix credibility -/

namespace CoreVector

variable {J P : Type*} [Fintype J] [DecidableEq J] [Fintype P] [DecidableEq P] [Nonempty J]

/-- **Matrix credibility against own experience**: working noise `νV` (right pattern), working
levels `L̂` of any shape with `νL ⪯ 2L̂`. For every premium `aᵀμⱼ` the plug-in matrix BLUP, its
collective included, is never worse than the cohort's own `aᵀμ̂ⱼ`. -/
theorem linMse_blupW_le_own {L V L' : Matrix (J × P) (J × P) ℝ} (hL : L.IsHermitian)
    (hV : V.PosSemidef) {ν : ℝ} (hν : 0 < ν) (h : ((2 : ℝ) • L' - ν • L).PosSemidef)
    (hK' : (L' + ν • V).PosDef) (j : J) (a : P → ℝ) :
    a ⬝ᵥ (linMse (L + V) L j (blupW (L' + ν • V) L' j) *ᵥ a)
      ≤ a ⬝ᵥ (((sel P j)ᵀ * V * sel P j) *ᵥ a) := by
  have hLt : Lᵀ = L := by simpa [conjTranspose_eq_transpose_of_trivial] using hL.eq
  have ha : (stack J P)ᵀ *ᵥ (sel P j *ᵥ a) = a := by
    rw [mulVec_mulVec, ← transpose_transpose (sel P j), ← transpose_mul,
      sel_transpose_mul_stack, transpose_one, one_mulVec]
  have h1 := Core.predMse_blup_le_own_of_level hL hV hν (fun c _ => by
    have := h.dotProduct_mulVec_nonneg c
    simp only [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul] at this
    linarith) hK' (stack_mulVec_injective (J := J) (P := P)) (sel P j *ᵥ a)
  rw [ha] at h1
  rw [dotProduct_linMse_mulVec hLt, blupW_mulVec_eq_blup hK']
  refine h1.trans_eq ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, Core.dotProduct_mulVec_eq_transpose_mulVec (sel P j)ᵀ,
    transpose_transpose]

end CoreVector
end Credibility
