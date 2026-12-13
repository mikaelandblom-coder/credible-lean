import Credibility.Fitting.BlupCrossTerm
/-!
# Which fit? The plug-in's cross term depends on the Henderson forms (Finding 110)

`Core.Target.crossTerm_blup_deriv` gives the BLUP's first-order cross term `2E[AB]` for **any**
invariant Henderson III / MINQUE forms `Q`. Here: how it changes with the forms.

* `hendersonEst`: the **estimator matrices** `𝒬ₗ = Σₖ (H⁻¹)ₗₖ Qₖ`, so that `θ̂ₗ = yᵀ𝒬ₗy` (less the
  known part); their Henderson matrix is `1` (`hendersonMat_hendersonEst`) and they give the same
  fit (`hendersonKnown_hendersonEst`). Two sets of forms give the same fit iff they give the same
  `𝒬` ("same span").
* `crossTable`: the fourth-cumulant table `Fₗ(i, j) = Σₒ Σ_b aₒ (gₗ)_b κ₄(i, j, o, b)`
  (`a = (d*, −1)`, `gₗ = ∂d*/∂θₗ`); it depends on the model, the target and the cumulants, not on
  the fit.
* `Target.crossTerm_fit_eq`: **the cross term is linear in the estimator matrices**,
  `2E[AB] = 2 Σₗ ⟨𝒬ₗ, Fₗ⟩` (`⟨A, F⟩ = Σᵢⱼ Aᵢⱼ Fᵢⱼ`).
* `Target.crossTerm_fit_sub`: **two fits differ by `2 Σₗ ⟨𝒬ₗ − 𝒬'ₗ, Fₗ⟩`**; the difference
  `Δₗ = 𝒬ₗ − 𝒬'ₗ` is symmetric, invariant (`ΔₗX = 0`) and blind to the model
  (`⟨Δₗ, Vₘ⟩ = 0` for all `m`, `hendersonMat_sub_hendersonEst`).
* `Target.crossTerm_fit_surj`: conversely, **if one such direction `Δ` has
  `Σₗ ⟨Δₗ, Fₗ⟩ ≠ 0`, invariant unbiased Henderson fits reach every real cross term**. So the
  cross term is a property of the fit, not of the model: unbiasedness and invariance pin it down
  only when every `Fₗ` is orthogonal to all such `Δ` (equivalently, the invariant part of `Fₗ`
  lies in the span of the invariant parts of the `Vₘ`).

No distribution is assumed: only the cells' fourth cumulants enter.
-/

open MeasureTheory ProbabilityTheory Finset Matrix

namespace Credibility
namespace Core

variable {n q L : Type*} [Fintype n] [Fintype q] [DecidableEq n] [DecidableEq q]
  [Fintype L] [DecidableEq L]

/-- The **estimator matrices** of a Henderson III fit: `𝒬ₗ = Σₖ (H⁻¹)ₗₖ Qₖ`, so that
`θ̂ₗ = yᵀ𝒬ₗy` (less `⟨𝒬ₗ, D⟩` for a known part `D`). -/
noncomputable def hendersonEst (Q V : L → Matrix n n ℝ) : L → Matrix n n ℝ :=
  recombine (hendersonMat Q V)⁻¹ Q

omit [DecidableEq n] in
/-- The estimator matrices have Henderson matrix `1`: `⟨𝒬ₗ, Vₘ⟩ = [l = m]`. -/
lemma hendersonMat_hendersonEst {Q V : L → Matrix n n ℝ} (hH : IsUnit (hendersonMat Q V).det) :
    hendersonMat (hendersonEst Q V) V = 1 := by
  rw [hendersonEst, hendersonMat_recombine, nonsing_inv_mul _ hH]

omit [DecidableEq n] in
/-- The estimator matrices give the same fit as the forms. -/
lemma hendersonKnown_hendersonEst {Q V : L → Matrix n n ℝ} (hH : IsUnit (hendersonMat Q V).det)
    (D : Matrix n n ℝ) : hendersonKnown (hendersonEst Q V) V D = hendersonKnown Q V D :=
  hendersonKnown_recombine (isUnit_nonsing_inv_det _ hH) Q V D

omit [DecidableEq n] [Fintype L] [DecidableEq L] in
lemma hendersonMat_add (Q Q' V : L → Matrix n n ℝ) :
    hendersonMat (Q + Q') V = hendersonMat Q V + hendersonMat Q' V := by
  ext k l
  simp [hendersonMat, add_mul, sum_add_distrib]

omit [DecidableEq n] [Fintype L] [DecidableEq L] in
lemma hendersonMat_smul (t : ℝ) (Q V : L → Matrix n n ℝ) :
    hendersonMat (t • Q) V = t • hendersonMat Q V := by
  ext k l
  simp [hendersonMat, mul_sum, mul_assoc]

omit [DecidableEq n] [Fintype L] [DecidableEq L] in
lemma hendersonMat_sub (Q Q' V : L → Matrix n n ℝ) :
    hendersonMat (Q - Q') V = hendersonMat Q V - hendersonMat Q' V := by
  ext k l
  simp [hendersonMat, sub_mul, sum_sub_distrib]

omit [DecidableEq n] in
/-- The difference of two fits' estimator matrices is blind to the model:
`⟨𝒬ₗ − 𝒬'ₗ, Vₘ⟩ = 0` for all `l`, `m`. -/
lemma hendersonMat_sub_hendersonEst {Q Q' V : L → Matrix n n ℝ}
    (hH : IsUnit (hendersonMat Q V).det) (hH' : IsUnit (hendersonMat Q' V).det) :
    hendersonMat (hendersonEst Q V - hendersonEst Q' V) V = 0 := by
  rw [hendersonMat_sub, hendersonMat_hendersonEst hH, hendersonMat_hendersonEst hH', sub_self]

omit [DecidableEq n] in
lemma hendersonEst_symm {Q V : L → Matrix n n ℝ} (hQs : ∀ k a b, Q k b a = Q k a b) (l : L)
    (a b : n) : hendersonEst Q V l b a = hendersonEst Q V l a b := by
  simp only [hendersonEst, recombine_apply, hQs]

omit [DecidableEq n] [Fintype q] [DecidableEq q] in
lemma hendersonEst_mul {Q V : L → Matrix n n ℝ} {X : Matrix n q ℝ} (hQX : ∀ k, Q k * X = 0)
    (l : L) : hendersonEst Q V l * X = 0 := by
  simp [hendersonEst, recombine, Matrix.sum_mul, Matrix.smul_mul, hQX]

omit [DecidableEq n] [DecidableEq L] in
/-- `Σₗₖ (H⁻¹)ₗₖ ⟨Qₖ, Fₗ⟩ = Σₗ ⟨𝒬ₗ, Fₗ⟩`. -/
lemma sum_inv_mul_pair (Q : L → Matrix n n ℝ) (M : Matrix L L ℝ) (F : L → n → n → ℝ) :
    ∑ l, ∑ k, M l k * ∑ i, ∑ j, Q k i j * F l i j
      = ∑ l, ∑ i, ∑ j, recombine M Q l i j * F l i j := by
  refine sum_congr rfl fun l _ => ?_
  simp only [recombine_apply, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

/-- The fourth-cumulant table of the BLUP's cross term in direction `l`:
`Fₗ(i, j) = Σₒ Σ_b aₒ (gₗ)_b κ₄(i, j, o, b)`, `a = (d*, −1)` the joint error weights,
`gₗ = blupDeriv K Vₗ X ℓ wₗ x₀` the derivative of the BLUP weights. It does not depend on the fit. -/
noncomputable def crossTable (K : Matrix n n ℝ) (V : L → Matrix n n ℝ) (X : Matrix n q ℝ)
    (ℓ : n → ℝ) (w : L → n → ℝ) (x₀ : q → ℝ)
    (κ₄ : Option n → Option n → Option n → Option n → ℝ) (l : L) (i j : n) : ℝ :=
  ∑ o, ∑ b, padVec (blup K X ℓ x₀) (-1) o * blupDeriv K (V l) X ℓ (w l) x₀ b
    * κ₄ (some i) (some j) o (some b)

namespace Target

variable {Ω : Type*} [MeasurableSpace Ω] {K : Matrix n n ℝ} {ℓ : n → ℝ} {v : ℝ}
  {X : Matrix n q ℝ} {x₀ β : q → ℝ} {P : Measure Ω}

/-- The BLUP's first-order cross term `2E[AB]` for the fit by forms `Q` (with known part `D`,
true parameters `θ`, target directions `w`): `A = d*ᵀy − θᵢ`,
`B = Σₗ (θ̂ₗ − θₗ) gₗᵀy`. -/
noncomputable def crossTermFit (T : Target K ℓ v X x₀ β P) (Q V : L → Matrix n n ℝ)
    (D : Matrix n n ℝ) (θ : L → ℝ) (w : L → n → ℝ) : ℝ :=
  2 * ∫ ω, (portLin T.x (blup K X ℓ x₀) ω - T.Y ω)
      * ∑ l, (hendersonKnown Q V D (fun i => T.x i ω) l - θ l)
        * portLin T.x (blupDeriv K (V l) X ℓ (w l) x₀) ω ∂P

/-- **The cross term is linear in the estimator matrices**: for any invariant symmetric forms
with `H` invertible, `2E[AB] = 2 Σₗ ⟨𝒬ₗ, Fₗ⟩`, `𝒬ₗ = Σₖ (H⁻¹)ₗₖ Qₖ` (`hendersonEst`),
`Fₗ` the fourth-cumulant table (`crossTable`). -/
theorem crossTerm_fit_eq [IsProbabilityMeasure P]
    (T : Target K ℓ v X x₀ β P) (hx : ∀ i, MemLp (T.x i) 4 P) (hY : MemLp T.Y 4 P)
    (κ₄ : Option n → Option n → Option n → Option n → ℝ)
    (h4 : Cumulants.HasFourthCumulant T.joint (jointMean X x₀ β) (jointCov K ℓ v) κ₄ P)
    {Q V : L → Matrix n n ℝ} (hQs : ∀ k i j, Q k j i = Q k i j) (hQX : ∀ k, Q k * X = 0)
    (hH : IsUnit (hendersonMat Q V).det) (D : Matrix n n ℝ) (θ : L → ℝ)
    (hKV : K = D + ∑ l, θ l • V l)
    (hK : IsUnit K.det) (hM : IsUnit (Xᵀ * K⁻¹ * X).det) (w : L → n → ℝ) :
    T.crossTermFit Q V D θ w
      = 2 * ∑ l, ∑ i, ∑ j, hendersonEst Q V l i j * crossTable K V X ℓ w x₀ κ₄ l i j := by
  rw [crossTermFit, T.crossTerm_blup_deriv hx hY κ₄ h4 hQs hQX hH D θ hKV hK hM w, hendersonEst,
    ← sum_inv_mul_pair]
  congr 1
  refine sum_congr rfl fun l _ => sum_congr rfl fun k _ => congrArg _ ?_
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [crossTable, mul_sum]
  exact sum_congr rfl fun o _ => sum_congr rfl fun b _ => by ring

/-- **How the cross term changes with the fit**: for two sets of invariant symmetric forms
`Q`, `Q'` (both `H` invertible), `2E[AB]` differs by `2 Σₗ ⟨𝒬ₗ − 𝒬'ₗ, Fₗ⟩`. The difference
`𝒬ₗ − 𝒬'ₗ` is invariant and blind to the model (`hendersonMat_sub_hendersonEst`); it is `0`
iff the two fits coincide (same span of forms). -/
theorem crossTerm_fit_sub [IsProbabilityMeasure P]
    (T : Target K ℓ v X x₀ β P) (hx : ∀ i, MemLp (T.x i) 4 P) (hY : MemLp T.Y 4 P)
    (κ₄ : Option n → Option n → Option n → Option n → ℝ)
    (h4 : Cumulants.HasFourthCumulant T.joint (jointMean X x₀ β) (jointCov K ℓ v) κ₄ P)
    {Q Q' V : L → Matrix n n ℝ} (hQs : ∀ k i j, Q k j i = Q k i j) (hQX : ∀ k, Q k * X = 0)
    (hH : IsUnit (hendersonMat Q V).det)
    (hQs' : ∀ k i j, Q' k j i = Q' k i j) (hQX' : ∀ k, Q' k * X = 0)
    (hH' : IsUnit (hendersonMat Q' V).det) (D : Matrix n n ℝ) (θ : L → ℝ)
    (hKV : K = D + ∑ l, θ l • V l)
    (hK : IsUnit K.det) (hM : IsUnit (Xᵀ * K⁻¹ * X).det) (w : L → n → ℝ) :
    T.crossTermFit Q V D θ w - T.crossTermFit Q' V D θ w
      = 2 * ∑ l, ∑ i, ∑ j, (hendersonEst Q V l i j - hendersonEst Q' V l i j)
          * crossTable K V X ℓ w x₀ κ₄ l i j := by
  rw [T.crossTerm_fit_eq hx hY κ₄ h4 hQs hQX hH D θ hKV hK hM w,
    T.crossTerm_fit_eq hx hY κ₄ h4 hQs' hQX' hH' D θ hKV hK hM w, ← mul_sub, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

/-- **Unbiasedness and invariance do not fix the cross term.** Let `Q` be invariant symmetric
forms with `H` invertible, and `Δ` a direction of symmetric, invariant (`ΔₗX = 0`) matrices
blind to the model (`⟨Δₗ, Vₘ⟩ = 0`, i.e. `hendersonMat Δ V = 0`) with `Σₗ ⟨Δₗ, Fₗ⟩ ≠ 0`. Then
for every real `r` there are invariant symmetric forms `Q'` with `H'` invertible (indeed
`H' = 1`: `θ̂` stays unbiased) whose cross term is `r`: `Q' = 𝒬 + tΔ`. -/
theorem crossTerm_fit_surj [IsProbabilityMeasure P]
    (T : Target K ℓ v X x₀ β P) (hx : ∀ i, MemLp (T.x i) 4 P) (hY : MemLp T.Y 4 P)
    (κ₄ : Option n → Option n → Option n → Option n → ℝ)
    (h4 : Cumulants.HasFourthCumulant T.joint (jointMean X x₀ β) (jointCov K ℓ v) κ₄ P)
    {Q V : L → Matrix n n ℝ} (hQs : ∀ k i j, Q k j i = Q k i j) (hQX : ∀ k, Q k * X = 0)
    (hH : IsUnit (hendersonMat Q V).det) (D : Matrix n n ℝ) (θ : L → ℝ)
    (hKV : K = D + ∑ l, θ l • V l)
    (hK : IsUnit K.det) (hM : IsUnit (Xᵀ * K⁻¹ * X).det) (w : L → n → ℝ)
    {Δ : L → Matrix n n ℝ} (hΔs : ∀ k i j, Δ k j i = Δ k i j) (hΔX : ∀ k, Δ k * X = 0)
    (hΔV : hendersonMat Δ V = 0)
    (hΔF : ∑ l, ∑ i, ∑ j, Δ l i j * crossTable K V X ℓ w x₀ κ₄ l i j ≠ 0) (r : ℝ) :
    ∃ Q' : L → Matrix n n ℝ, (∀ k i j, Q' k j i = Q' k i j) ∧ (∀ k, Q' k * X = 0) ∧
      hendersonMat Q' V = 1 ∧ T.crossTermFit Q' V D θ w = r := by
  set p := ∑ l, ∑ i, ∑ j, Δ l i j * crossTable K V X ℓ w x₀ κ₄ l i j
  set t := (r - T.crossTermFit Q V D θ w) / (2 * p)
  have hs' : ∀ k i j, (hendersonEst Q V + t • Δ) k j i = (hendersonEst Q V + t • Δ) k i j :=
    fun k i j => by simp [hendersonEst_symm hQs, hΔs]
  have hX' : ∀ k, (hendersonEst Q V + t • Δ) k * X = 0 := fun k => by
    simp [Matrix.add_mul, hendersonEst_mul hQX, hΔX]
  have hH1 : hendersonMat (hendersonEst Q V + t • Δ) V = 1 := by
    rw [hendersonMat_add, hendersonMat_smul, hendersonMat_hendersonEst hH, hΔV, smul_zero,
      add_zero]
  refine ⟨hendersonEst Q V + t • Δ, hs', hX', hH1, ?_⟩
  have hsub := T.crossTerm_fit_sub hx hY κ₄ h4 hs' hX' (by rw [hH1]; simp) hQs hQX hH D θ hKV
    hK hM w
  have hEst : hendersonEst (hendersonEst Q V + t • Δ) V = hendersonEst Q V + t • Δ := by
    rw [hendersonEst, hH1, inv_one]
    funext k
    simp [recombine, Matrix.one_apply, ite_smul, sum_add_distrib]
  rw [hEst] at hsub
  have hval : 2 * ∑ l, ∑ i, ∑ j, ((hendersonEst Q V + t • Δ) l i j - hendersonEst Q V l i j)
      * crossTable K V X ℓ w x₀ κ₄ l i j = 2 * t * p := by
    simp only [Pi.add_apply, Matrix.add_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
      add_sub_cancel_left, mul_assoc, ← mul_sum, p]
  have hp : (2 : ℝ) * p ≠ 0 := mul_ne_zero two_ne_zero hΔF
  rw [hval] at hsub
  have : T.crossTermFit (hendersonEst Q V + t • Δ) V D θ w
      = T.crossTermFit Q V D θ w + 2 * t * p := by linarith
  rw [this, show 2 * t * p = t * (2 * p) by ring, div_mul_cancel₀ _ hp]
  ring

end Target

end Core
end Credibility
