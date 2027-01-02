import Credibility.Core.MeansSuffice
import Credibility.Models.YearTotals
/-!
# An equal shock when the cohorts grow together [B, E]

Book, `book/chapters/ch06.tex`, Theorem `thm:growth`. The classical model from single observations
(`cellsCov` with uncorrelated levels of variance `τ² > 0`, `σ² > 0`), every cohort observed in all
years, with volumes in proportion, `w_jt = W_j u_t`, `W_j, u_t > 0`, `Σu_t = 1`; the target is
`μ_j = μ + a_j`. `W = Σ_j W_j`, `Ȳ_•t = Σ_j W_j Y_jt/W`. An equal shock has variance `ω²`.

`yearShift W u q` are the weights of `Σ_t (q_t - u_t) Ȳ_•t` (`yearShift_dotProduct`), and
`yearWeight` is `p_t`, proportional to `1/(ω² + σ²/(Wu_t))`.

* (a) `ignored_eq`, `yearTotal_ignored`: `P⁰` is the classical rule and has the year totals `u_t`.
  `best_eq`, `yearOut_eq`: `P*` and `Pᶠ` are `P⁰` plus `yearShift` with `q = p` and `q = 1/T`; the
  year totals are `q` (`yearTotal_add_yearShift`). The correction is the same for all cohorts.
* (b) `predMse_add_yearShift`: the error of `P⁰ + yearShift q` for every `q` with sum one; from it
  `predMse_ignored`, `predMse_best`, `predMse_yearOut_eq`.
* (c) `border_eq`: the border is the average of `σ²/(Wu_t)` with weights `(u_t - 1/T)²`, which does
  not depend on the cohort.

The printed proof, by the normal equations. Credit in the book's chapter 6. Second moments are numbers.
-/

open Finset Matrix

namespace Credibility.EqualShock

open Credibility.Core PooledPattern

variable {J T : Type*} [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T]
variable (τ2 σ2 ω2 : ℝ) (W : J → ℝ) (u : T → ℝ)

/-- The covariances of the single observations without the shock, volumes `W_j u_t`. -/
noncomputable def growthCov : Matrix (Σ _ : J, T) (Σ _ : J, T) ℝ :=
  cellsCov (τ2 • (1 : Matrix J J ℝ)) σ2 fun p => W p.1 * u p.2

/-- The covariances of the observations with the level of cohort `j`. -/
noncomputable def levelTarget (j : J) : (Σ _ : J, T) → ℝ :=
  fun p => (τ2 • (Pi.single j 1 : J → ℝ)) p.1

/-- The weights of `Σ_t (q_t - u_t) Ȳ_•t`. -/
noncomputable def yearShift (q : T → ℝ) : (Σ _ : J, T) → ℝ :=
  fun p => (q p.2 - u p.2) * W p.1 / ∑ j, W j

/-- `p_t`, the weight of year `t` in the best premium: proportional to one over the variance
`ω² + σ²/(Wu_t)` of the year's average, shock included. -/
noncomputable def yearWeight (t : T) : ℝ :=
  (ω2 + σ2 / ((∑ j, W j) * u t))⁻¹ / ∑ s, (ω2 + σ2 / ((∑ j, W j) * u s))⁻¹

/-- The error of the classical model (book, `eq:bsmse`), with `v_j = σ²/W_j`. -/
noncomputable def classicalMse (j : J) : ℝ :=
  let z := fun i => τ2 / (τ2 + σ2 / W i)
  τ2 * (1 - z j) + τ2 * (1 - z j) ^ 2 / ∑ i, z i

omit [DecidableEq J] [DecidableEq T] in
/-- `yearShift` as a premium: `Σ_t (q_t - u_t) Ȳ_•t`. -/
theorem yearShift_dotProduct (q : T → ℝ) (y : (Σ _ : J, T) → ℝ) :
    yearShift W u q ⬝ᵥ y = ∑ t, (q t - u t) * ((∑ j, W j * y ⟨j, t⟩) / ∑ j, W j) := by
  simp only [dotProduct, yearShift, Fintype.sum_sigma]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_div, mul_sum]
  exact sum_congr rfl fun j _ => by ring

omit [DecidableEq J] in
/-- A year total is a sum over the cohorts. -/
lemma yearTotal_snd (d : (Σ _ : J, T) → ℝ) (t : T) :
    yearTotal Sigma.snd d t = ∑ j, d ⟨j, t⟩ := by
  simp [yearTotal, Fintype.sum_sigma]

omit [Fintype T] in
/-- `K₀d` at `(i, t)`: `τ²` times the weight of cohort `i`, plus the noise. -/
lemma growthCov_mulVec [Fintype T] (d : (Σ _ : J, T) → ℝ) (p : Σ _ : J, T) :
    (growthCov τ2 σ2 W u *ᵥ d) p
      = τ2 * ∑ s, d ⟨p.1, s⟩ + σ2 / (W p.1 * u p.2) * d p := by
  rw [growthCov, cellsCov, add_mulVec, Pi.add_apply, mulVec_diagonal]
  congr 1
  simp only [mulVec, dotProduct, submatrix_apply, Fintype.sum_sigma]
  rw [sum_eq_single p.1 (fun i _ h => by simp [h.symm]) (by simp)]
  simp [mul_sum]

variable {τ2 σ2 ω2 W u} (hτ : 0 < τ2) (hσ : 0 < σ2) (hW : ∀ j, 0 < W j) (hu : ∀ t, 0 < u t)
  (hu1 : ∑ t, u t = 1)

include hW in
omit [DecidableEq J] in
lemma sum_W_pos [Nonempty J] : 0 < ∑ j, W j := sum_pos (fun j _ => hW j) univ_nonempty

include hτ hσ hW hu in
omit [Fintype J] [Fintype T] in
lemma growthCov_posDef : (growthCov τ2 σ2 W u).PosDef := by
  refine PosDef.posSemidef_add ((PosSemidef.one.smul hτ.le).submatrix _) ?_
  rw [posDef_diagonal_iff]
  exact fun p => div_pos hσ (mul_pos (hW _) (hu _))

include hu1 in
omit [DecidableEq T] in
lemma nonempty_years : Nonempty T := by
  by_contra h
  rw [not_nonempty_iff] at h
  simp at hu1

section
include hτ hσ hW hu hu1

/-- **The classical rule** (book, `thm:growth` (a)): without the shock the best premium for cohort `j` has
the weight `d_i u_t` on `Y_it`, `d_i` the weight of the blend `z_jȲ_j + (1 - z_j)μ̂` on the mean of
cohort `i`; its error is `classicalMse`. -/
theorem ignored_eq (j : J) :
    ignored (growthCov τ2 σ2 W u) (levelTarget τ2 j)
        = (fun p => blendWeight (diagonal fun i => τ2 + σ2 / W i) j (τ2 / (τ2 + σ2 / W j)) p.1
            * u p.2)
      ∧ predMse (growthCov τ2 σ2 W u) (levelTarget τ2 j) τ2
          (ignored (growthCov τ2 σ2 W u) (levelTarget τ2 j)) = classicalMse τ2 σ2 W j := by
  have : Nonempty J := ⟨j⟩
  have : Nonempty T := nonempty_years hu1
  have : Nonempty (Σ _ : J, T) := ⟨⟨j, Classical.arbitrary T⟩⟩
  have hw : ∀ p : Σ _ : J, T, 0 < W p.1 * u p.2 := fun p => mul_pos (hW _) (hu _)
  have hs : ∀ i, ∑ t, W i * u t = W i := fun i => by rw [← mul_sum, hu1, mul_one]
  have hpos : ∀ i, 0 < τ2 + σ2 / W i := fun i => add_pos hτ (div_pos hσ (hW i))
  have h := forall_predMse_blend_cells_le (T := fun _ : J => T) hτ hσ.le hw j
  simp only [hs] at h
  set b := blendWeight (diagonal fun i => τ2 + σ2 / W i) j (τ2 / (τ2 + σ2 / W j))
  set A := meanMat fun p : Σ _ : J, T => W p.1 * u p.2
  have hK := growthCov_posDef hτ hσ hW hu
  have hd : A *ᵥ b = ignored (growthCov τ2 σ2 W u) (levelTarget τ2 j) :=
    blup_unique hK replicateCol_one_mulVec_injective _ τ2 1 (one_tr.2 h.1)
      (h.2 _ (sum_ignored _ hK))
  constructor
  · rw [← hd]
    funext p
    have : (A *ᵥ b) p = W p.1 * u p.2 / (∑ t, W p.1 * u t) * b p.1 := by
      simp [A, mulVec, dotProduct, meanMat, ite_mul]
    rw [this, hs, mul_div_cancel_left₀ _ (hW _).ne', mul_comm]
  · have hℓ : Aᵀ *ᵥ levelTarget τ2 j = τ2 • (Pi.single j 1 : J → ℝ) :=
      meanMat_transpose_mulVec_comp hw _
    have hKm : Aᵀ * growthCov τ2 σ2 W u * A = diagonal fun i => τ2 + σ2 / W i := by
      rw [growthCov, meanMat_transpose_mul_cellsCov _ _ hw, smul_one_eq_diagonal, diagonal_add]
      simp only [hs]
    rw [← hd, ← predMse_mulVec, hKm, hℓ]
    exact (predMse_blend_diag (v := fun i => σ2 / W i) hτ.ne' hpos j).2

/-- **The year totals of the classical rule are `u_t`** (book, `thm:growth` (a)). -/
theorem yearTotal_ignored (j : J) (t : T) :
    yearTotal Sigma.snd (ignored (growthCov τ2 σ2 W u) (levelTarget τ2 j)) t = u t := by
  have : Nonempty J := ⟨j⟩
  have hD : (diagonal fun i => τ2 + σ2 / W i).PosDef := by
    rw [posDef_diagonal_iff]; exact fun i => add_pos hτ (div_pos hσ (hW i))
  rw [(ignored_eq hτ hσ hW hu hu1 j).1, yearTotal_snd]
  simp only [← sum_mul, sum_blendWeight hD, one_mul]

/-- With the correction the year totals are `q_t`. -/
theorem yearTotal_add_yearShift (j : J) (q : T → ℝ) (t : T) :
    yearTotal Sigma.snd (ignored (growthCov τ2 σ2 W u) (levelTarget τ2 j) + yearShift W u q) t
      = q t := by
  have : Nonempty J := ⟨j⟩
  have h := yearTotal_ignored hτ hσ hW hu hu1 j t
  rw [yearTotal_snd] at h ⊢
  simp only [Pi.add_apply, sum_add_distrib, h, yearShift, ← sum_div, ← mul_sum]
  rw [mul_div_cancel_right₀ _ (sum_W_pos hW).ne']
  ring

omit hτ hσ in
/-- The levels cancel in the correction: `K₀` times it is `σ²/W·(q_t/u_t - 1)` in year `t`. -/
lemma growthCov_mulVec_yearShift {q : T → ℝ} (hq : ∑ t, q t = 1) (p : Σ _ : J, T) :
    (growthCov τ2 σ2 W u *ᵥ yearShift W u q) p
      = σ2 * q p.2 / ((∑ j, W j) * u p.2) - σ2 / ∑ j, W j := by
  have : Nonempty J := ⟨p.1⟩
  have h0 : ∑ s, yearShift W u q ⟨p.1, s⟩ = 0 := by
    simp only [yearShift, ← sum_div, ← sum_mul, sum_sub_distrib, hq, hu1]
    simp
  rw [growthCov_mulVec, h0, yearShift]
  have h1 := (sum_W_pos hW).ne'
  have h2 := (hW p.1).ne'
  have h3 := (hu p.2).ne'
  field_simp
  ring

/-- `K₀d - ℓ` for `P⁰` with the correction (book, `eq:growthtest`). -/
lemma growth_test (j : J) : ∃ c : ℝ, ∀ q : T → ℝ, ∑ t, q t = 1 → ∀ p,
    (growthCov τ2 σ2 W u *ᵥ
        (ignored (growthCov τ2 σ2 W u) (levelTarget τ2 j) + yearShift W u q)) p
      - levelTarget τ2 j p = c + σ2 * q p.2 / ((∑ j, W j) * u p.2) - σ2 / ∑ j, W j := by
  obtain ⟨c, hc⟩ : ∃ c : Unit → ℝ, growthCov τ2 σ2 W u *ᵥ
      ignored (growthCov τ2 σ2 W u) (levelTarget τ2 j) - levelTarget τ2 j
        = replicateCol Unit 1 *ᵥ c := ⟨_, mulVec_blup (growthCov_posDef hτ hσ hW hu) _ _ 1⟩
  refine ⟨c (), fun q hq p => ?_⟩
  have h1 : (growthCov τ2 σ2 W u *ᵥ ignored (growthCov τ2 σ2 W u) (levelTarget τ2 j)) p
      - levelTarget τ2 j p = c () := by
    simpa [mulVec, dotProduct] using congrFun hc p
  rw [mulVec_add, Pi.add_apply, growthCov_mulVec_yearShift hW hu hu1 hq]
  linarith

/-- The weights with the correction have sum one. -/
lemma sum_add_yearShift (j : J) {q : T → ℝ} (hq : ∑ t, q t = 1) :
    ∑ p, (ignored (growthCov τ2 σ2 W u) (levelTarget τ2 j) + yearShift W u q) p = 1 := by
  rw [← sum_yearTotal (yr := Sigma.snd)]
  simp only [yearTotal_add_yearShift hτ hσ hW hu hu1, hq]

omit hτ hu1 [DecidableEq J] [DecidableEq T] [Fintype T] in
/-- `1/(ω² + σ²/(Wu_t)) > 0`. -/
lemma yearVar_pos [Nonempty J] (hω : 0 ≤ ω2) (t : T) : 0 < ω2 + σ2 / ((∑ j, W j) * u t) :=
  add_pos_of_nonneg_of_pos hω (div_pos hσ (mul_pos (sum_W_pos hW) (hu t)))

omit hτ [DecidableEq J] [DecidableEq T] in
lemma sum_inv_yearVar_pos [Nonempty J] (hω : 0 ≤ ω2) :
    0 < ∑ s, (ω2 + σ2 / ((∑ j, W j) * u s))⁻¹ :=
  have := nonempty_years hu1
  sum_pos (fun t _ => inv_pos.2 (yearVar_pos hσ hW hu hω t)) univ_nonempty

omit hτ [DecidableEq J] [DecidableEq T] in
lemma sum_yearWeight [Nonempty J] (hω : 0 ≤ ω2) : ∑ t, yearWeight σ2 ω2 W u t = 1 := by
  simp only [yearWeight, ← sum_div]
  exact div_self (sum_inv_yearVar_pos hσ hW hu hu1 hω).ne'

omit hτ hu1 [DecidableEq J] [DecidableEq T] in
/-- `(ω² + σ²/(Wu_t)) p_t` is the same in every year. -/
lemma yearVar_mul_yearWeight [Nonempty J] (hω : 0 ≤ ω2) (t : T) :
    (ω2 + σ2 / ((∑ j, W j) * u t)) * yearWeight σ2 ω2 W u t
      = 1 / ∑ s, (ω2 + σ2 / ((∑ j, W j) * u s))⁻¹ := by
  rw [yearWeight, mul_div_assoc', mul_inv_cancel₀ (yearVar_pos hσ hW hu hω t).ne']

/-- **The best premium when the cohorts grow together** (book, `thm:growth` (a)):
`P*_j = P⁰_j + Σ_t (p_t - u_t) Ȳ_•t`. -/
theorem best_eq (hω : 0 ≤ ω2) (j : J) :
    best Sigma.snd (growthCov τ2 σ2 W u) (levelTarget τ2 j) ω2
      = ignored (growthCov τ2 σ2 W u) (levelTarget τ2 j)
        + yearShift W u (yearWeight σ2 ω2 W u) := by
  have : Nonempty J := ⟨j⟩
  have : Nonempty T := nonempty_years hu1
  have : Nonempty (Σ _ : J, T) := ⟨⟨j, Classical.arbitrary T⟩⟩
  have hq := sum_yearWeight hσ hW hu hu1 hω
  obtain ⟨c, hc⟩ := growth_test hτ hσ hW hu hu1 j
  refine (eq_blup_of_normal (shockCov_posDef (growthCov_posDef hτ hσ hW hu) hω)
    replicateCol_one_mulVec_injective _ 1
    (c := fun _ => c + 1 / (∑ s, (ω2 + σ2 / ((∑ j, W j) * u s))⁻¹) - σ2 / ∑ j, W j) ?_
    (one_tr.2 (sum_add_yearShift hτ hσ hW hu hu1 j hq))).symm
  funext p
  have h1 := hc _ hq p
  have h2 := yearVar_mul_yearWeight hσ hW hu hω p.2
  have hX : ∀ a : ℝ, (replicateCol Unit (1 : (Σ _ : J, T) → ℝ) *ᵥ fun _ => a) p = a := fun a => by
    simp [mulVec, dotProduct]
  rw [Pi.sub_apply, shockCov_mulVec, yearTotal_add_yearShift hτ hσ hW hu hu1, hX, ← h2]
  rw [add_mul, div_mul_eq_mul_div]
  linarith

/-- **The year taken out when the cohorts grow together** (book, `thm:growth` (a)):
`Pᶠ_j = P⁰_j + Σ_t (1/T - u_t) Ȳ_•t`. -/
theorem yearOut_eq (j : J) :
    yearOut Sigma.snd (growthCov τ2 σ2 W u) (levelTarget τ2 j)
      = ignored (growthCov τ2 σ2 W u) (levelTarget τ2 j)
        + yearShift W u fun _ => 1 / (Fintype.card T : ℝ) := by
  have : Nonempty J := ⟨j⟩
  have : Nonempty T := nonempty_years hu1
  have hT : (Fintype.card T : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨c, hc⟩ := growth_test hτ hσ hW hu hu1 j
  refine (eq_blup_of_normal (growthCov_posDef hτ hσ hW hu)
    (perMat_mulVec_injective fun t => ⟨⟨j, t⟩, rfl⟩) _ _
    (c := fun t => c + σ2 * (1 / (Fintype.card T : ℝ)) / ((∑ j, W j) * u t) - σ2 / ∑ j, W j) ?_ ?_).symm
  · funext p
    rw [Pi.sub_apply, hc _ (by simp [hT]) p, perMat_mulVec]
  · rw [perMat_transpose_mulVec]
    exact funext fun t => yearTotal_add_yearShift hτ hσ hW hu hu1 j _ t

/-- **The error for any year totals** (behind book, `thm:growth` (b)): for `q` with sum one, `P⁰_j` with the
correction has the error `M_j + Σ_t (ω² + σ²/(Wu_t)) q_t² - σ²/W`. -/
theorem predMse_add_yearShift (ω2 : ℝ) (j : J) {q : T → ℝ} (hq : ∑ t, q t = 1) :
    predMse (shockCov Sigma.snd (growthCov τ2 σ2 W u) ω2) (levelTarget τ2 j) τ2
        (ignored (growthCov τ2 σ2 W u) (levelTarget τ2 j) + yearShift W u q)
      = classicalMse τ2 σ2 W j + ∑ t, (ω2 + σ2 / ((∑ j, W j) * u t)) * q t ^ 2
        - σ2 / ∑ j, W j := by
  have : Nonempty J := ⟨j⟩
  have : Nonempty T := nonempty_years hu1
  have : Nonempty (Σ _ : J, T) := ⟨⟨j, Classical.arbitrary T⟩⟩
  have hS := (sum_W_pos hW).ne'
  have hQ : yearShift W u q ⬝ᵥ (growthCov τ2 σ2 W u *ᵥ yearShift W u q)
      = ∑ t, σ2 / ((∑ j, W j) * u t) * q t ^ 2 - σ2 / ∑ j, W j := by
    rw [yearShift_dotProduct]
    have h1 : ∀ t, (q t - u t) * ((∑ i, W i * (growthCov τ2 σ2 W u *ᵥ yearShift W u q) ⟨i, t⟩)
        / ∑ j, W j) = σ2 / ((∑ j, W j) * u t) * q t ^ 2 - σ2 / (∑ j, W j) * (2 * q t - u t) :=
      fun t => by
        simp only [growthCov_mulVec_yearShift hW hu hu1 hq, ← sum_mul]
        have := (hu t).ne'
        field_simp
        ring
    simp only [h1, sum_sub_distrib, ← mul_sum, hq, hu1]
    ring
  rw [predMse_shockCov, predMse_eq_blup_add (growthCov_posDef hτ hσ hW hu)
    replicateCol_one_mulVec_injective _ _ 1 (one_tr.2 (sum_add_yearShift hτ hσ hW hu hu1 j hq))]
  change predMse _ _ _ (ignored _ _) + (ignored _ _ + _ - ignored _ _) ⬝ᵥ
    (_ *ᵥ (ignored _ _ + _ - ignored _ _)) + _ = _
  rw [add_sub_cancel_left, hQ, (ignored_eq hτ hσ hW hu hu1 j).2]
  simp only [yearTotal_add_yearShift hτ hσ hW hu hu1, add_mul, sum_add_distrib, mul_sum]
  ring

/-- **The error when the shock is ignored** (book, `thm:growth` (b)): `M_j + ω² Σ_t u_t²`. -/
theorem predMse_ignored (ω2 : ℝ) (j : J) :
    predMse (shockCov Sigma.snd (growthCov τ2 σ2 W u) ω2) (levelTarget τ2 j) τ2
        (ignored (growthCov τ2 σ2 W u) (levelTarget τ2 j))
      = classicalMse τ2 σ2 W j + ω2 * ∑ t, u t ^ 2 := by
  rw [predMse_shockCov, (ignored_eq hτ hσ hW hu hu1 j).2]
  simp only [yearTotal_ignored hτ hσ hW hu hu1]

/-- **The smallest error** (book, `thm:growth` (b)): `M_j + 1/Σ_t (ω² + σ²/(Wu_t))⁻¹ - σ²/W`. -/
theorem predMse_best (hω : 0 ≤ ω2) (j : J) :
    predMse (shockCov Sigma.snd (growthCov τ2 σ2 W u) ω2) (levelTarget τ2 j) τ2
        (best Sigma.snd (growthCov τ2 σ2 W u) (levelTarget τ2 j) ω2)
      = classicalMse τ2 σ2 W j + 1 / (∑ t, (ω2 + σ2 / ((∑ j, W j) * u t))⁻¹)
        - σ2 / ∑ j, W j := by
  have : Nonempty J := ⟨j⟩
  have hq := sum_yearWeight hσ hW hu hu1 hω
  rw [best_eq hτ hσ hW hu hu1 hω, predMse_add_yearShift hτ hσ hW hu hu1 ω2 j hq]
  simp only [sq, ← mul_assoc, yearVar_mul_yearWeight hσ hW hu hω]
  rw [← mul_sum, hq, mul_one]

/-- **The error with the year taken out** (book, `thm:growth` (b)):
`M_j + ω²/T + σ²/W · Σ_t (u_t - 1/T)²/u_t`. -/
theorem predMse_yearOut_eq (ω2 : ℝ) (j : J) :
    predMse (shockCov Sigma.snd (growthCov τ2 σ2 W u) ω2) (levelTarget τ2 j) τ2
        (yearOut Sigma.snd (growthCov τ2 σ2 W u) (levelTarget τ2 j))
      = classicalMse τ2 σ2 W j + ω2 / (Fintype.card T : ℝ)
        + σ2 / (∑ j, W j) * ∑ t, (u t - 1 / (Fintype.card T : ℝ)) ^ 2 / u t := by
  have : Nonempty J := ⟨j⟩
  have : Nonempty T := nonempty_years hu1
  have hT : (Fintype.card T : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hS := (sum_W_pos hW).ne'
  rw [yearOut_eq hτ hσ hW hu hu1, predMse_add_yearShift hτ hσ hW hu hu1 ω2 j (by simp [hT])]
  have h1 : ∀ t, σ2 / (∑ j, W j) * ((u t - 1 / (Fintype.card T : ℝ)) ^ 2 / u t)
      = σ2 / ((∑ j, W j) * u t) * (1 / (Fintype.card T : ℝ)) ^ 2
        + σ2 / (∑ j, W j) * (u t - 2 / (Fintype.card T : ℝ)) := fun t => by
    have := (hu t).ne'
    field_simp
    ring
  rw [mul_sum]
  simp only [h1, add_mul, sum_add_distrib, ← mul_sum, sum_sub_distrib, hu1, sum_const, card_univ,
    nsmul_eq_mul]
  field_simp
  ring

/-- **The border when the cohorts grow together** (book, `thm:growth` (c)): the average of the noise
variances `σ²/(Wu_t)` of the yearly averages with weights `(u_t - 1/T)²`; the right side does not
contain the cohort. (For equal `u_t` both sides are `0/0 = 0` in Lean and say nothing.) -/
theorem border_eq (j : J) :
    border Sigma.snd (growthCov τ2 σ2 W u) (levelTarget τ2 j) τ2
      = (∑ t, (u t - 1 / (Fintype.card T : ℝ)) ^ 2 * (σ2 / ((∑ j, W j) * u t)))
        / ∑ t, (u t - 1 / (Fintype.card T : ℝ)) ^ 2 := by
  have : Nonempty J := ⟨j⟩
  have : Nonempty T := nonempty_years hu1
  have : Nonempty (Σ _ : J, T) := ⟨⟨j, Classical.arbitrary T⟩⟩
  have hK := growthCov_posDef hτ hσ hW hu
  have h0 : ∀ d, predMse (growthCov τ2 σ2 W u) (levelTarget τ2 j) τ2 d
      = predMse (shockCov Sigma.snd (growthCov τ2 σ2 W u) 0) (levelTarget τ2 j) τ2 d := fun d => by
    rw [predMse_shockCov, zero_mul, add_zero]
  rw [border, sum_sq_yearTotal (sum_ignored _ hK), h0, h0,
    predMse_yearOut_eq hτ hσ hW hu hu1, predMse_ignored hτ hσ hW hu hu1]
  simp only [yearTotal_ignored hτ hσ hW hu hu1]
  congr 1
  · rw [zero_div, zero_mul, add_zero, add_sub_cancel_left, mul_sum]
    exact sum_congr rfl fun t _ => by rw [div_mul_div_comm, mul_div_assoc', mul_comm σ2]
  · ring

end

end Credibility.EqualShock
