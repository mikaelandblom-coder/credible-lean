import Credibility.Price.SafeFitModels
/-!
# Levels of the wrong shape against the tariff (Finding 137; extension)

Several level variances (cohort and group, row and column, start and drift), each misjudged in its
own way, and a known tariff. `Price/SafeFit` asks for *one* common factor on all of them. Here is
what replaces that.

* **One target** (`Core.predMse_le_of_cov`): no combination of the data has more than `2σ` times its
  working variance, and the rule's true covariance with the target is at least `σ` times the working
  one. Then the rule is no worse than the tariff.
* **In models**: if every level variance, true over working, lies in `[σ, 2σ]` for one `σ > 0` and
  the noise is at most `2σ` times the working (independent) noise, the rule is never worse than the
  tariff for: any total with weights `≥ 0`, groups (`Model.predMse_blup_groups_le_tariff`); any single
  cell, crossed levels (`Crossed.predMse_blup_crossed_le_tariff`); next year, Kalman with a persistence
  `≥ 0` (`Kalman.predMse_le_mean_of_layers`). So the variances may be off by any *common* factor, and by a
  factor two against each other.
* **Every target at once** (`Core.forall_predMse_level_le_iff`): one matrix inequality.
* **Counterexamples**: `L̂ ⪯ L ⪯ 2L̂` with the right noise does not protect even one cohort, if the
  working model invents a correlation (`Core.lt_predMse_of_level_order`); two level variances within
  two in opposite directions (factor four against each other) lose in the *sum* over 101 independent
  cohorts (`Core.lt_sumMse_two_levels`).

The working moments are given numbers, not fitted on the same data. Second moments only.
-/

open Matrix Finset

namespace Credibility
namespace Core

variable {n q : Type*} [Fintype n] [Fintype q] [DecidableEq n] [DecidableEq q]
  {K K' L V : Matrix n n ℝ} {X : Matrix n q ℝ}

/-! ### One target -/

omit [DecidableEq n] in
/-- **One target, known mean.** `c` solves the working equations `K̂c = ℓ̂`. If `c` has at most `2σ`
times its working variance and at least `σ` times its working covariance with the target, the rule
is no worse than the tariff. With `ℓ̂ = λℓ`, `σ = 1/λ`, this is the factor two. -/
theorem predMse_le_of_cov {ℓ ℓ' c : n → ℝ} (hc : K' *ᵥ c = ℓ') {σ : ℝ}
    (h : c ⬝ᵥ (K *ᵥ c) ≤ 2 * σ * (c ⬝ᵥ (K' *ᵥ c))) (hcov : σ * (c ⬝ᵥ ℓ') ≤ c ⬝ᵥ ℓ) (v : ℝ) :
    predMse K ℓ v c ≤ v := by
  rw [hc] at h
  simp only [predMse]
  linarith

/-- The same on top of any reference without own data (`Ka ∈ range X`: a known tariff, or the true
GLS average), any design. -/
theorem predMse_add_residK_le_of_cov (hK : K.IsHermitian) (hK' : K'.PosDef)
    (hX : Function.Injective X.mulVec) {a : n → ℝ} {γ : q → ℝ} (ha : K *ᵥ a = X *ᵥ γ)
    {ℓ ℓ' : n → ℝ} {σ : ℝ}
    (h : ∀ c, Xᵀ *ᵥ c = 0 → c ⬝ᵥ (K *ᵥ c) ≤ 2 * σ * (c ⬝ᵥ (K' *ᵥ c)))
    (hcov : σ * ((residK K' X *ᵥ ℓ') ⬝ᵥ ℓ') ≤ (residK K' X *ᵥ ℓ') ⬝ᵥ ℓ) (v : ℝ) :
    predMse K ℓ v (a + residK K' X *ᵥ ℓ') ≤ predMse K ℓ v a := by
  have hc := transpose_mulVec_residK hK' hX ℓ'
  have h1 := h _ hc
  rw [residK_quad hK' hX] at h1
  rw [← sub_nonpos, predMse_add_sub_of_range hK _ _ ha hc]
  linarith

/-- With a known mean the BLUP solves the working equations. -/
lemma mulVec_blup_known (hK' : K'.PosDef) (ℓ' : n → ℝ) :
    K' *ᵥ blup K' (0 : Matrix n (Fin 0) ℝ) ℓ' 0 = ℓ' := by
  have := mulVec_blup hK' (0 : Matrix n (Fin 0) ℝ) ℓ' 0
  rwa [zero_mulVec, sub_eq_zero] at this

/-- Independent working noise: a cohort's own weight in its own rate is never negative, whatever the
level covariance `L̂ ⪰ 0`. -/
lemma own_weight_nonneg {L' : Matrix n n ℝ} (hL' : L'.PosSemidef) {v : n → ℝ} (hv : ∀ i, 0 < v i)
    (j : n) {c : n → ℝ} (hc : (L' + diagonal v) *ᵥ c = L' *ᵥ Pi.single j 1) : 0 ≤ c j := by
  have h1 : diagonal v *ᵥ c = L' *ᵥ (Pi.single j 1 - c) := by
    rw [mulVec_sub, ← hc, add_mulVec, add_sub_cancel_left]
  have h2 := hL'.dotProduct_mulVec_nonneg (Pi.single j 1 - c)
  rw [star_trivial, ← h1, sub_dotProduct, single_dotProduct, one_mul, mulVec_diagonal] at h2
  have h3 : 0 ≤ c ⬝ᵥ (diagonal v *ᵥ c) := by
    simpa using (PosDef.diagonal hv).posSemidef.dotProduct_mulVec_nonneg c
  exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ v j * c j) (hv j)

/-! ### Every target at once -/

/-- **Safe for every target, known mean.** Working levels `L̂ ≻ 0` of any shape, any working noise.
The rule is no worse than the tariff for every `wᵀθ` **iff**
`cᵀVc ≤ cᵀLc + 2 cᵀL L̂⁻¹V̂c` for every `c`. -/
theorem forall_predMse_level_le_iff {L' V' : Matrix n n ℝ} (hL' : L'.PosDef)
    (hK' : (L' + V').PosDef) :
    (∀ w : n → ℝ, predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w))
        (blup (L' + V') (0 : Matrix n (Fin 0) ℝ) (L' *ᵥ w) 0) ≤ w ⬝ᵥ (L *ᵥ w))
      ↔ ∀ c, c ⬝ᵥ (V *ᵥ c) ≤ c ⬝ᵥ (L *ᵥ c) + 2 * (c ⬝ᵥ (L *ᵥ (L'⁻¹ *ᵥ (V' *ᵥ c)))) := by
  have hu : IsUnit L'.det := isUnit_iff_ne_zero.2 hL'.det_pos.ne'
  have key : ∀ c : n → ℝ, blup (L' + V') (0 : Matrix n (Fin 0) ℝ)
      (L' *ᵥ (c + L'⁻¹ *ᵥ (V' *ᵥ c))) 0 = c := fun c => by
    refine (eq_blup_of_normal (c := 0) hK' (fun _ _ _ => Subsingleton.elim _ _) _ _ ?_
      (Subsingleton.elim _ _)).symm
    rw [mulVec_add, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec, add_mulVec, sub_self,
      mulVec_zero]
  have ex : ∀ c : n → ℝ, ∀ v, predMse (L + V) (L *ᵥ (c + L'⁻¹ *ᵥ (V' *ᵥ c))) v c
      = c ⬝ᵥ (V *ᵥ c) - (c ⬝ᵥ (L *ᵥ c) + 2 * (c ⬝ᵥ (L *ᵥ (L'⁻¹ *ᵥ (V' *ᵥ c))))) + v :=
    fun c v => by
      simp only [predMse, add_mulVec, mulVec_add, dotProduct_add]; ring
  constructor
  · intro h c
    have h1 := h (c + L'⁻¹ *ᵥ (V' *ᵥ c))
    rw [key, ex] at h1
    linarith
  · intro h w
    set c := blup (L' + V') (0 : Matrix n (Fin 0) ℝ) (L' *ᵥ w) 0 with hc
    have h1 : (L' + V') *ᵥ c = L' *ᵥ w := mulVec_blup_known hK' _
    have hw : w = c + L'⁻¹ *ᵥ (V' *ᵥ c) := by
      have h2 : L'⁻¹ *ᵥ ((L' + V') *ᵥ c) = w := by
        rw [h1, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
      rw [← h2, add_mulVec, mulVec_add, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
    have h3 := ex c (w ⬝ᵥ (L *ᵥ w))
    rw [← hw] at h3
    rw [h3]
    linarith [h c]

/-! ### Counterexamples -/

/-- **An order between the level matrices protects no one.** Two cohorts, truly independent levels
`diag(3/2, 96)`, working levels `[1, 2; 2, 64]` (an invented correlation `1/4`), the right noise
`100·I`. Every combination has a true level variance between once and twice the working one, yet
the rule for cohort 1 is worse than the tariff. -/
theorem lt_predMse_of_level_order :
    let L : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![3 / 2, 96]
    let L' : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 2, 64]
    let V : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![100, 100]
    let e : Fin 2 → ℝ := ![1, 0]
    (∀ c, c ⬝ᵥ (L' *ᵥ c) ≤ c ⬝ᵥ (L *ᵥ c) ∧ c ⬝ᵥ (L *ᵥ c) ≤ 2 * (c ⬝ᵥ (L' *ᵥ c))) ∧
      (L' + V) *ᵥ ![4 / 414, 5 / 414] = L' *ᵥ e ∧
      e ⬝ᵥ (L *ᵥ e) < predMse (L + V) (L *ᵥ e) (e ⬝ᵥ (L *ᵥ e)) ![4 / 414, 5 / 414] := by
  intro L L' V e
  refine ⟨fun c => ?_, ?_, ?_⟩
  · simp only [L, L', mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one, diagonal_apply_eq, ne_eq, zero_ne_one, one_ne_zero,
      not_false_eq_true, diagonal_apply_ne, zero_mul, add_zero, zero_add]
    constructor <;>
      nlinarith [sq_nonneg (c 0 - 4 * c 1), sq_nonneg (c 0 + 8 * c 1), sq_nonneg (c 1)]
  · funext i; fin_cases i <;> simp [L', V, e, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  · simp [predMse, L, V, e, mulVec, dotProduct, Fin.sum_univ_two]
    norm_num

/-- Levels `aI + b·11ᵀ` (a cohort's own part and one shared by all), independent noise: the error of
weights `d` for cohort `j`, relative to the tariff. -/
lemma predMse_two_levels (a b : ℝ) (v : n → ℝ) (j : n) (d : n → ℝ) :
    predMse (a • 1 + b • vecMulVec 1 1 + diagonal v) ((a • 1 + b • vecMulVec 1 1) *ᵥ Pi.single j 1)
        (a + b) d
      = ∑ i, (a + v i) * d i ^ 2 + b * (∑ i, d i) ^ 2 - 2 * (a * d j + b * ∑ i, d i) + (a + b) := by
  have h1 : ∀ x : n → ℝ, vecMulVec (1 : n → ℝ) 1 *ᵥ x = fun _ => ∑ i, x i := fun x => by
    funext i; simp [mulVec, dotProduct, vecMulVec_apply]
  simp only [predMse, add_mulVec, smul_mulVec, one_mulVec, h1, dotProduct_add, dotProduct_smul,
    dotProduct_single, smul_eq_mul, mul_one]
  have h2 : ∀ s : ℝ, d ⬝ᵥ (fun _ => s) = (∑ i, d i) * s := fun s => by
    simp [dotProduct, sum_mul]
  have h3 : ∑ i, (a + v i) * d i ^ 2 = a * (d ⬝ᵥ d) + d ⬝ᵥ (diagonal v *ᵥ d) := by
    simp only [dotProduct, mulVec_diagonal, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [h2, h2, h3, sum_pi_single']
  simp
  ring

/-- **Within two is not enough, not even in the sum.** 101 independent cohorts in one group: one
with noise variance 1, a hundred with 999. Working level variances: own 1, shared 1; true ones: own
2, shared 1/2, each within a factor two. The noise is right. The rule (weights `B j`, solving the
working equations) has a larger summed error than the tariff: every small cohort leans too hard on
the large one. -/
theorem lt_sumMse_two_levels :
    let v : Unit ⊕ Fin 100 → ℝ := Sum.elim (fun _ => 1) fun _ => 999
    let S : ℝ → ℝ → Matrix (Unit ⊕ Fin 100) (Unit ⊕ Fin 100) ℝ :=
      fun a b => a • 1 + b • vecMulVec 1 1
    ∃ B : Unit ⊕ Fin 100 → Unit ⊕ Fin 100 → ℝ,
      (∀ j, (S 1 1 + diagonal v) *ᵥ B j = S 1 1 *ᵥ Pi.single j 1) ∧
      ∑ _j : Unit ⊕ Fin 100, (2 + 1 / 2 : ℝ)
        < ∑ j, predMse (S 2 (1 / 2) + diagonal v) (S 2 (1 / 2) *ᵥ Pi.single j 1) (2 + 1 / 2)
            (B j) := by
  intro v S
  let B : Unit ⊕ Fin 100 → Unit ⊕ Fin 100 → ℝ := Sum.elim
    (fun _ => Sum.elim (fun _ => 21 / 32) fun _ => 1 / 3200)
    fun j => Sum.elim (fun _ => 999 / 3200)
      fun i => 999 / 1600000 + if i = j then 1 / 1000 else 0
  have hv : ∀ x : Unit ⊕ Fin 100 → ℝ, vecMulVec (1 : Unit ⊕ Fin 100 → ℝ) 1 *ᵥ x
      = fun _ => ∑ i, x i := fun x => by
    funext i; simp [mulVec, dotProduct, vecMulVec_apply]
  have s0 : ∀ u, ∑ i, B (Sum.inl u) i = 11 / 16 := fun u => by
    simp [B, Fintype.sum_sum_type]; norm_num
  have s1 : ∀ j, ∑ i, B (Sum.inr j) i = 601 / 1600 := fun j => by
    simp [B, Fintype.sum_sum_type, sum_add_distrib]; norm_num
  refine ⟨B, ?_, ?_⟩
  · rintro (j | j) <;> funext i <;>
      simp only [S, add_mulVec, one_mulVec, hv, s0, s1, one_smul, Pi.add_apply,
        mulVec_diagonal, sum_pi_single']
    · rcases i with i | i <;> simp [B, v] <;> norm_num
    · rcases i with i | i
      · simp [B, v]; norm_num
      · by_cases h : i = j
        · subst h; simp [B, v]; norm_num
        · simp [B, v, h]; norm_num
  · have q1 : ∀ j : Fin 100, ∑ i : Fin 100,
        (2 + 999 : ℝ) * (999 / 1600000 + if i = j then 1 / 1000 else 0) ^ 2
          = 1001 * (99 * (999 / 1600000) ^ 2 + (2599 / 1600000) ^ 2) := fun j => by
      rw [← add_sum_erase _ _ (mem_univ j), sum_congr rfl
        (g := fun _ => (1001 : ℝ) * (999 / 1600000) ^ 2)
        fun i hi => by simp [ne_of_mem_erase hi]; norm_num]
      simp; norm_num
    simp only [S, predMse_two_levels]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [s0, s1]
    simp only [Fintype.sum_sum_type, B, v, Sum.elim_inl, Sum.elim_inr, q1, ite_true]
    simp
    norm_num

end Core

/-! ### Groups -/

namespace Model

variable {J G : Type*} [Fintype J] [DecidableEq J] [Fintype G] [DecidableEq G] (grp : J → G)

omit [DecidableEq J] [Fintype G] in
lemma sameGroup_mulVec_apply (x : J → ℝ) (i : J) :
    (sameGroup grp *ᵥ x) i = ∑ m, if grp i = grp m then x m else 0 := by
  simp [mulVec, dotProduct, sameGroup]

omit [Fintype G] in
lemma sameGroup_mulVec_single (i j : J) :
    (sameGroup grp *ᵥ Pi.single j 1) i = if grp i = grp j then 1 else 0 := by
  simp [sameGroup]

omit [Fintype G] in
lemma dotProduct_sameGroup_single (c : J → ℝ) (j : J) :
    c ⬝ᵥ (sameGroup grp *ᵥ Pi.single j 1) = ∑ m, if grp j = grp m then c m else 0 := by
  simp only [dotProduct, sameGroup_mulVec_single, mul_ite, mul_one, mul_zero, eq_comm]

omit [DecidableEq J] [Fintype G] in
/-- Groups with independent working noise: every weight in a rate for a total with weights `≥ 0` is
`≥ 0`. `a`, `b` are the working own and group variances. -/
lemma weight_nonneg_of_groups {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {v : J → ℝ} (hv : ∀ i, 0 < v i)
    {w c : J → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hc : ∀ i, (a + v i) * c i = a * w i + b * ∑ m, if grp i = grp m then w m - c m else 0)
    (i : J) : 0 ≤ c i := by
  have hE : 0 ≤ b * ∑ m, if grp i = grp m then w m - c m else 0 := by
    by_contra! hneg
    refine hneg.not_ge (mul_nonneg hb (sum_nonneg fun m _ => ?_))
    split_ifs with h
    · have h1 := hc m
      rw [← h] at h1
      have h2 : a * c m + v m * c m ≤ a * w m := by linarith
      by_contra! h3
      nlinarith [mul_nonneg ha (by linarith : 0 ≤ c m - w m), mul_pos (hv m) (by linarith [hw m] : 0 < c m)]
    · exact le_rfl
  have h1 : 0 ≤ (a + v i) * c i := by rw [hc]; exact add_nonneg (mul_nonneg ha (hw i)) hE
  exact nonneg_of_mul_nonneg_right h1 (by linarith [hv i])

/-- **Groups against the tariff.** Independent working noise. If the cohorts' own variance
`(1-φ)τ²` and the groups' `φτ²`, true over working, both lie in `[σ, 2σ]`, and the true noise `S`
(any shape) is at most `2σ` times the working one, the rule is never worse than the known tariff,
for each cohort and each total with weights `≥ 0`. -/
theorem predMse_blup_groups_le_tariff {τ2 φ τ2' φ' σ : ℝ}
    (h1 : 0 ≤ (1 - φ') * τ2') (h2 : 0 ≤ φ' * τ2')
    (hown : σ * ((1 - φ') * τ2') ≤ (1 - φ) * τ2) (hown' : (1 - φ) * τ2 ≤ 2 * σ * ((1 - φ') * τ2'))
    (hgrp : σ * (φ' * τ2') ≤ φ * τ2) (hgrp' : φ * τ2 ≤ 2 * σ * (φ' * τ2'))
    {S : Matrix J J ℝ} {v : J → ℝ} (hv : ∀ i, 0 < v i)
    (hS : ∀ c : J → ℝ, c ⬝ᵥ (S *ᵥ c) ≤ 2 * σ * (c ⬝ᵥ (diagonal v *ᵥ c)))
    {w : J → ℝ} (hw : ∀ i, 0 ≤ w i) (V0 : ℝ) :
    Core.predMse (levelCovG grp τ2 φ + S) (levelCovG grp τ2 φ *ᵥ w) V0
        (Core.blup (levelCovG grp τ2' φ' + diagonal v) (0 : Matrix J (Fin 0) ℝ)
          (levelCovG grp τ2' φ' *ᵥ w) 0) ≤ V0 := by
  have e : ∀ t f : ℝ, levelCovG grp t f
      = (f * t) • sameGroup grp + ((1 - f) * t) • (1 : Matrix J J ℝ) := fun t f => by
    rw [levelCovG_eq_add_sameGroup, add_comm]
  have hK' : (levelCovG grp τ2' φ' + diagonal v).PosDef := by
    rw [e]
    exact PosDef.posSemidef_add (((sameGroup_posSemidef grp).smul h2).add (PosSemidef.one.smul h1))
      (PosDef.diagonal hv)
  have hc := Core.mulVec_blup_known hK' (levelCovG grp τ2' φ' *ᵥ w)
  set c := Core.blup (levelCovG grp τ2' φ' + diagonal v) (0 : Matrix J (Fin 0) ℝ)
    (levelCovG grp τ2' φ' *ᵥ w) 0
  have hc0 : ∀ i, 0 ≤ c i := by
    refine weight_nonneg_of_groups grp h1 h2 hv hw fun i => ?_
    have h := congrFun hc i
    simp only [e, add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      mulVec_diagonal] at h
    have h3 : (∑ m, if grp i = grp m then w m - c m else 0)
        = (sameGroup grp *ᵥ w) i - (sameGroup grp *ᵥ c) i := by
      rw [sameGroup_mulVec_apply, sameGroup_mulVec_apply, ← sum_sub_distrib]
      exact sum_congr rfl fun m _ => by split_ifs <;> simp
    rw [h3]; linarith
  have hq : ∀ {Q : Matrix J J ℝ}, Q.PosSemidef → 0 ≤ c ⬝ᵥ (Q *ᵥ c) := fun h => by
    simpa using h.dotProduct_mulVec_nonneg c
  have hg : 0 ≤ c ⬝ᵥ (sameGroup grp *ᵥ w) := dotProduct_nonneg_of_nonneg hc0 fun i =>
    sum_nonneg fun m _ => mul_nonneg (by simp only [sameGroup, of_apply]; split_ifs <;> simp) (hw m)
  refine Core.predMse_le_of_cov hc (σ := σ) ?_ ?_ V0
  · have := hS c
    simp only [e, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_right hgrp' (hq (sameGroup_posSemidef grp)),
      mul_le_mul_of_nonneg_right hown' (hq (PosSemidef.one (n := J) (R := ℝ)))]
  · simp only [e, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_right hgrp hg,
      mul_le_mul_of_nonneg_right hown (dotProduct_nonneg_of_nonneg hc0 hw)]

end Model

/-! ### Crossed levels -/

namespace Crossed

variable {n A T : Type*} [Fintype n] [DecidableEq n] [DecidableEq A] [DecidableEq T]
  (row : n → A) (col : n → T)

/-- **A row never counts against its own cell** (maximum principle). The weights `c` of the rate for
cell `j`, independent working noise: the rule's covariance with the target through the row effect,
`α·∑ c` over the row of `j`, is `≥ 0`, though single weights may be negative. -/
lemma row_layer_nonneg {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) {v : n → ℝ}
    (hv : ∀ i, 0 < v i) (j : n) {c : n → ℝ}
    (hc : ∀ i, (v i + γ) * c i = γ * (if i = j then 1 else 0)
      + α * ((if row i = row j then 1 else 0) - ∑ m, if row i = row m then c m else 0)
      + β * ((if col i = col j then 1 else 0) - ∑ m, if col i = col m then c m else 0)) :
    0 ≤ α * ∑ m, if row j = row m then c m else 0 := by
  set a : n → ℝ := fun i =>
    α * ((if row i = row j then 1 else 0) - ∑ m, if row i = row m then c m else 0) with ha
  set b : n → ℝ := fun i =>
    β * ((if col i = col j then 1 else 0) - ∑ m, if col i = col m then c m else 0) with hb
  have hc' : ∀ i, (v i + γ) * c i = γ * (if i = j then 1 else 0) + a i + b i := hc
  have hd : ∀ i, 0 < v i + γ := fun i => by linarith [hv i]
  have : Nonempty n := ⟨j⟩
  obtain ⟨i₁, h₁⟩ := Finite.exists_max a
  obtain ⟨i₂, h₂⟩ := Finite.exists_min b
  by_cases h0 : a i₁ ≤ 0
  · have := (h₁ j).trans h0
    simp only [ha, ite_true] at this
    nlinarith
  push Not at h0
  rcases le_total (-b i₂) (a i₁) with h | h
  · -- the largest effect is a row's: that row has weights `≥ 0`
    have hpos : 0 ≤ ∑ m, if row i₁ = row m then c m else 0 := sum_nonneg fun m _ => by
      split_ifs with hm
      · have e : a m = a i₁ := by simp only [ha, hm]
        refine nonneg_of_mul_nonneg_right (?_ : 0 ≤ (v m + γ) * c m) (hd m)
        rw [hc', e]
        have : 0 ≤ γ * (if m = j then (1 : ℝ) else 0) := mul_nonneg hγ (by split_ifs <;> simp)
        linarith [h₂ m]
      · exact le_rfl
    by_cases hr : row i₁ = row j
    · rw [← hr]; exact mul_nonneg hα hpos
    · exfalso
      simp only [ha, ite_eq_right hr] at h0
      nlinarith [mul_nonneg hα hpos]
  · -- the largest is a column's, negative: impossible
    exfalso
    have hle : (∑ m, if col i₂ = col m then c m else 0) ≤ if col i₂ = col j then 1 else 0 := by
      calc (∑ m, if col i₂ = col m then c m else 0)
          ≤ ∑ m, if m = j then (if col i₂ = col j then (1 : ℝ) else 0) else 0 := by
            refine sum_le_sum fun m _ => ?_
            by_cases hm : col i₂ = col m
            · have e : b m = b i₂ := by simp only [hb, hm]
              have h3 : (v m + γ) * c m ≤ γ * (if m = j then 1 else 0) := by
                rw [hc', e]; linarith [h₁ m]
              rw [ite_eq_left hm]
              by_cases hj : m = j
              · subst hj
                simp only [ite_true, hm] at h3 ⊢
                by_contra! h4
                nlinarith [mul_pos (hv m) (by linarith : 0 < c m)]
              · simp only [hj, ite_false, mul_zero] at h3 ⊢
                exact nonpos_of_mul_nonpos_right h3 (hd m)
            · rw [ite_eq_right hm]
              split_ifs <;> simp
        _ = _ := by simp
    have : 0 ≤ b i₂ := mul_nonneg hβ (sub_nonneg.2 hle)
    linarith

/-- **Crossed levels against the tariff, one cell.** Independent working noise. If the row, column and
cell variances, true over working, all lie in `[σ, 2σ]`, and the true noise `S` (any shape) is at
most `2σ` times the working one, the rule for any single cell is never worse than the known tariff,
any set of cells, balanced or not. -/
theorem predMse_blup_crossed_le_tariff [Fintype A] [Fintype T] {α β γ α' β' γ' σ : ℝ}
    (hα' : 0 ≤ α') (hβ' : 0 ≤ β') (hγ' : 0 ≤ γ')
    (h1 : σ * α' ≤ α) (h1' : α ≤ 2 * σ * α') (h2 : σ * β' ≤ β) (h2' : β ≤ 2 * σ * β')
    (h3 : σ * γ' ≤ γ) (h3' : γ ≤ 2 * σ * γ') {S : Matrix n n ℝ} {v : n → ℝ} (hv : ∀ i, 0 < v i)
    (hS : ∀ c : n → ℝ, c ⬝ᵥ (S *ᵥ c) ≤ 2 * σ * (c ⬝ᵥ (diagonal v *ᵥ c))) (j : n) (V0 : ℝ) :
    Core.predMse (K row col α β γ S) (levelCov row col α β γ *ᵥ Pi.single j 1) V0
        (Core.blup (K row col α' β' γ' (diagonal v)) (0 : Matrix n (Fin 0) ℝ)
          (levelCov row col α' β' γ' *ᵥ Pi.single j 1) 0) ≤ V0 := by
  have hc := Core.mulVec_blup_known (K_posDef row col hα' hβ' hγ' (PosDef.diagonal hv))
    (levelCov row col α' β' γ' *ᵥ Pi.single j 1)
  set c := Core.blup (K row col α' β' γ' (diagonal v)) (0 : Matrix n (Fin 0) ℝ)
    (levelCov row col α' β' γ' *ᵥ Pi.single j 1) 0
  have hown : 0 ≤ c j := Core.own_weight_nonneg (levelCov_posSemidef row col hα' hβ' hγ') hv j hc
  have heq : ∀ i, (v i + γ') * c i = γ' * (if i = j then 1 else 0)
      + α' * ((if row i = row j then 1 else 0) - ∑ m, if row i = row m then c m else 0)
      + β' * ((if col i = col j then 1 else 0) - ∑ m, if col i = col m then c m else 0) :=
    fun i => by
      have h := congrFun hc i
      simp only [K, levelCov, add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, mulVec_diagonal, Model.sameGroup_mulVec_single, Pi.single_apply] at h
      simp only [Model.sameGroup_mulVec_apply] at h
      linarith
  have hr := row_layer_nonneg row col hα' hβ' hγ' hv j heq
  have hk := row_layer_nonneg col row hβ' hα' hγ' hv j fun i => by rw [heq]; ring
  -- `σα'x ≤ αx` when `α'x ≥ 0`, also if `α' = 0`
  have lay : ∀ {s s' x : ℝ}, 0 ≤ s' → σ * s' ≤ s → s ≤ 2 * σ * s' → 0 ≤ s' * x →
      σ * (s' * x) ≤ s * x := fun {s s' x} h0 ha hb hx => by
    rcases h0.eq_or_lt with h | h
    · subst h
      have : s = 0 := le_antisymm (by simpa using hb) (by simpa using ha)
      simp [this]
    · nlinarith [mul_le_mul_of_nonneg_right ha (nonneg_of_mul_nonneg_right hx h)]
  have hq : ∀ {Q : Matrix n n ℝ}, Q.PosSemidef → 0 ≤ c ⬝ᵥ (Q *ᵥ c) := fun h => by
    simpa using h.dotProduct_mulVec_nonneg c
  refine Core.predMse_le_of_cov hc (σ := σ) ?_ ?_ V0
  · have := hS c
    simp only [K, levelCov, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_right h1' (hq (Model.sameGroup_posSemidef row)),
      mul_le_mul_of_nonneg_right h2' (hq (Model.sameGroup_posSemidef col)),
      mul_le_mul_of_nonneg_right h3' (hq (PosSemidef.one (n := n) (R := ℝ)))]
  · simp only [levelCov, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, Model.dotProduct_sameGroup_single, dotProduct_single, mul_one]
    linarith [lay hα' h1 h1' hr, lay hβ' h2 h2' hk, lay hγ' h3 h3' (mul_nonneg hγ' hown)]

end Crossed

/-! ### Kalman -/

namespace Kalman

variable (M M' : Kalman) (N : ℕ)

/-- **Kalman against the known mean, start and drift misjudged separately.** The right persistence,
`φₜ ≥ 0`. If the start variance and every year's drift variance, true over working, lie in `[σ, 2σ]`,
and the yearly noise is at most `2σ` times the working one, the working Kalman predictor of next
year's shock is never worse than predicting no shock. -/
theorem predMse_le_mean_of_layers {σ : ℝ} (hφ : M'.φ = M.φ) (hφ0 : ∀ t, 0 ≤ M.φ t)
    (h0 : σ * M'.p0 ≤ M.p0) (h0' : M.p0 ≤ 2 * σ * M'.p0)
    (hq : ∀ t, σ * M'.q t ≤ M.q t) (hq' : ∀ t, M.q t ≤ 2 * σ * M'.q t)
    (hr : ∀ t, M.r t ≤ 2 * σ * M'.r t) :
    Core.predMse (M.K N) (M.ell N) (M.var N) (M'.kalmanWeight N) ≤ M.var N := by
  refine Core.predMse_le_of_cov (M'.K_mulVec_weight N) (σ := σ) ?_ ?_ _
  · have h1 := M.quad_stateCovMat_le M' N hφ (a := 1) (b := 2 * σ) (by simpa using h0')
      (by simpa using hq') (M'.kalmanWeight N)
    rw [K_eq, K_eq, add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, mul_add]
    refine add_le_add (by simpa using h1) ?_
    simp only [mulVec_diagonal, dotProduct, mul_sum]
    exact sum_le_sum fun t _ => by nlinarith [hr t, mul_self_nonneg (M'.kalmanWeight N t)]
  · have ht : ∀ u t, 0 ≤ M.trans u t := fun u t => prod_nonneg fun k _ => hφ0 k
    rw [dotProduct, dotProduct, mul_sum]
    refine sum_le_sum fun t _ => ?_
    have hw : 0 ≤ M'.kalmanWeight N t := M'.weight_nonneg (by simpa [hφ] using hφ0) N t
    have hℓ : σ * M'.ell N t ≤ M.ell N t := by
      have e : ∀ u t, M'.trans u t = M.trans u t := fun u t => by simp only [trans, hφ]
      simp only [ell, stateCov, mul_sum, e]
      refine sum_le_sum fun u _ => ?_
      have hi : σ * M'.innov u ≤ M.innov u := by cases u with
        | zero => exact h0
        | succ u => exact hq u
      nlinarith [mul_le_mul_of_nonneg_right hi (mul_nonneg (ht u t) (ht u N))]
    nlinarith [mul_le_mul_of_nonneg_left hℓ hw]

end Kalman
end Credibility
