import Credibility.Price.SafeFit
/-!
# The weight error of a fit, bounded by its mismatch at the best rule (Finding 156) [E]

`d` the best weights for the true moments `(K, ℓ)`, `d̂` the weights a fit gets from its table `(K̂, ℓ̂)`, both the
best of the same class (best linear unbiased for a design `X`, or any other linear class). The *mismatch*
of the fit is `e = (K̂ − K)d − (ℓ̂ − ℓ)`: by how much the fitted table fails the normal equations at the
best rule. `R = residK K X`.

* `blup_sub_blup_eq_residK`: `d̂ − d = −R̂e`, exactly, whatever the fit.
* `sq_mul_mismatch_le_excess`, `excess_le_sq_mul_mismatch`: if the true variance of every contrast (`Xᵀc = 0`) is
  between `a` and `A` times its working variance, the fit's excess error lies between `a²·eᵀRe` and
  `A²·eᵀRe`. No expansion, any table `K̂ ≻ 0` for the same design and target: shrunken, truncated, one correlation, a wrong model.
* `excess_lt_excess_of_mismatch`: so fit 1 beats fit 2 whenever `A₁²·e₁ᵀRe₁ < a₂²·e₂ᵀRe₂`. A sufficient condition, seldom
  decisive when the cohorts' variances differ much. **`eᵀRe` alone does not rank fits**: the table `c(K̂, ℓ̂)` gives the same
  rates and `c²` times the number; `a²` and `A²` carry `c⁻²`, so the bounds do not depend on `c`.
* `integral_mismatch`: for a table linear in parameters, `K̂ − K = Σ (θ̂ₗ − θₗ)Vₗ`, the number is on average
  `Σₗₘ Sₗₘ (Cov(θ̂ₗ, θ̂ₘ) + bₗbₘ)`, `b` the bias of `θ̂`, `Sₗₘ = uₗᵀRuₘ`: squared bias and variance of the parameters in one
  metric that belongs to the portfolio, not to the fit. The mean mismatch, not the mean excess: `a` and `A` depend on the fitted table.
* `mismatch_level_noise`: independent cohorts, target cohort `j`: `eᵢ = δvᵢ dᵢ + δτ²(dᵢ − 1[i = j])`: an error in a
  noise variance enters in proportion to the cohort's weight in the best rule, an error in `τ²` through every cohort.
* `ofClass_*`: the same for any linear class of rules in which both solve their normal equations (a blend with a given average, not a
  refitted one).

For totals over cohorts with one mean, Finding 102 (`CoreTotal`) has the exact weight error, the upper bound and an exact excess in the
fitted weights; new here are any design, the lower bound, contrasts only, the comparison and the mean formula.

The table is a given number, or fitted; then the excess is the distance `(d̂ − d)ᵀK(d̂ − d)`, realized table by realized
table. It is the excess *error* when the fit is independent of the data the weights multiply; from the
same data the cross term is missing (Findings 109, 110).
-/

open Finset Matrix MeasureTheory ProbabilityTheory

namespace Credibility
namespace Core

variable {n q : Type*} [Fintype n] [Fintype q] [DecidableEq n] [DecidableEq q]
  {K K' : Matrix n n ℝ} {X : Matrix n q ℝ} {ℓ ℓ' : n → ℝ} {a A : ℝ}

/-- The mismatch of the table `(K', ℓ')` at the weights `d`. -/
def mismatch (K K' : Matrix n n ℝ) (ℓ ℓ' d : n → ℝ) : n → ℝ := (K' - K) *ᵥ d - (ℓ' - ℓ)

omit [DecidableEq n] in
/-- `(x + cy)ᵀK(x + cy)`. -/
lemma quad_add_smul (hK : K.IsHermitian) (x y : n → ℝ) (c : ℝ) :
    (x + c • y) ⬝ᵥ (K *ᵥ (x + c • y))
      = x ⬝ᵥ (K *ᵥ x) + 2 * c * (x ⬝ᵥ (K *ᵥ y)) + c ^ 2 * (y ⬝ᵥ (K *ᵥ y)) := by
  have hs : y ⬝ᵥ (K *ᵥ x) = x ⬝ᵥ (K *ᵥ y) := by
    rw [dotProduct_mulVec_eq_transpose_mulVec, ← conjTranspose_eq_transpose_of_trivial, hK.eq,
      dotProduct_comm]
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, hs]
  ring

omit [DecidableEq n] in
/-- **Upper bound, any linear class `W` of steps**: `h` the step from the best to the fitted rule, `g` the
step that solves the true normal equations for the mismatch `e`. -/
theorem ofClass_excess_le (hK : K.PosSemidef) (W : Submodule ℝ (n → ℝ)) {h g e : n → ℝ}
    (hh : h ∈ W) (h1 : ∀ w ∈ W, w ⬝ᵥ (K' *ᵥ h) = -(w ⬝ᵥ e))
    (h2 : ∀ w ∈ W, w ⬝ᵥ (K *ᵥ g) = w ⬝ᵥ e)
    (hhi : ∀ w ∈ W, w ⬝ᵥ (K *ᵥ w) ≤ A * (w ⬝ᵥ (K' *ᵥ w))) :
    h ⬝ᵥ (K *ᵥ h) ≤ A ^ 2 * (g ⬝ᵥ (K *ᵥ g)) := by
  have p : 0 ≤ (h + A • g) ⬝ᵥ (K *ᵥ (h + A • g)) := by
    simpa using hK.dotProduct_mulVec_nonneg (h + A • g)
  rw [quad_add_smul hK.isHermitian, h2 h hh] at p
  have := hhi h hh
  rw [h1 h hh] at this
  linarith

omit [DecidableEq n] in
/-- **Lower bound, any linear class.** -/
theorem ofClass_le_excess (hK' : K'.PosSemidef) (W : Submodule ℝ (n → ℝ)) (ha : 0 ≤ a) {h g e : n → ℝ}
    (hh : h ∈ W) (hg : g ∈ W) (h1 : ∀ w ∈ W, w ⬝ᵥ (K' *ᵥ h) = -(w ⬝ᵥ e))
    (h2 : ∀ w ∈ W, w ⬝ᵥ (K *ᵥ g) = w ⬝ᵥ e)
    (hlo : ∀ w ∈ W, a * (w ⬝ᵥ (K' *ᵥ w)) ≤ w ⬝ᵥ (K *ᵥ w)) :
    a ^ 2 * (g ⬝ᵥ (K *ᵥ g)) ≤ h ⬝ᵥ (K *ᵥ h) := by
  have p : 0 ≤ (h + a • g) ⬝ᵥ (K' *ᵥ (h + a • g)) := by
    simpa using hK'.dotProduct_mulVec_nonneg (h + a • g)
  have hs : h ⬝ᵥ (K' *ᵥ g) = g ⬝ᵥ (K' *ᵥ h) := by
    rw [dotProduct_mulVec_eq_transpose_mulVec, ← conjTranspose_eq_transpose_of_trivial,
      hK'.isHermitian.eq, dotProduct_comm]
  rw [quad_add_smul hK'.isHermitian, hs, h1 g hg, ← h2 g hg] at p
  have p1 := hlo h hh
  have p2 := mul_le_mul_of_nonneg_left (hlo g hg) (sq_nonneg a)
  have p3 := mul_nonneg ha p
  nlinarith

/-- **The weight error of any fit, exactly**: `d̂ − d = −R̂e`. -/
theorem blup_sub_blup_eq_residK (hK : K.PosDef) (hK' : K'.PosDef) (hX : Function.Injective X.mulVec)
    (x₀ : q → ℝ) : blup K' X ℓ' x₀ - blup K X ℓ x₀
      = -(residK K' X *ᵥ mismatch K K' ℓ ℓ' (blup K X ℓ x₀)) := by
  rw [← mulVec_neg]
  refine eq_residK_mulVec hK' hX
    (c := (Xᵀ * K'⁻¹ * X)⁻¹ *ᵥ (x₀ - Xᵀ *ᵥ (K'⁻¹ *ᵥ ℓ'))
      - (Xᵀ * K⁻¹ * X)⁻¹ *ᵥ (x₀ - Xᵀ *ᵥ (K⁻¹ *ᵥ ℓ))) ?_ ?_
  · rw [mulVec_sub, transpose_mulVec_blup hK' hX, transpose_mulVec_blup hK hX, sub_self]
  · have e1 := mulVec_blup hK' (X := X) (ℓ := ℓ') (x₀ := x₀)
    have e2 := mulVec_blup hK (X := X) (ℓ := ℓ) (x₀ := x₀)
    rw [mismatch, sub_mulVec, mulVec_sub, mulVec_sub, ← e1, ← e2]
    abel

/-- What both bounds need about the step to the fitted rule and about `Re`. -/
lemma mismatch_steps (hK : K.PosDef) (hK' : K'.PosDef) (hX : Function.Injective X.mulVec)
    (x₀ : q → ℝ) (e : n → ℝ) (he : e = mismatch K K' ℓ ℓ' (blup K X ℓ x₀)) :
    let W := LinearMap.ker (Xᵀ).mulVecLin
    (blup K' X ℓ' x₀ - blup K X ℓ x₀ ∈ W ∧ residK K X *ᵥ e ∈ W) ∧
      (∀ w ∈ W, w ⬝ᵥ (K' *ᵥ (blup K' X ℓ' x₀ - blup K X ℓ x₀)) = -(w ⬝ᵥ e)) ∧
      (∀ w ∈ W, w ⬝ᵥ (K *ᵥ (residK K X *ᵥ e)) = w ⬝ᵥ e) := by
  intro W
  have h0 : ∀ w ∈ W, ∀ c : q → ℝ, w ⬝ᵥ (X *ᵥ c) = 0 := fun w hw c => by
    have : Xᵀ *ᵥ w = 0 := hw
    rw [dotProduct_mulVec_eq_transpose_mulVec, this, zero_dotProduct]
  refine ⟨⟨?_, ?_⟩, fun w hw => ?_, fun w hw => ?_⟩
  · change Xᵀ *ᵥ _ = 0
    rw [mulVec_sub, transpose_mulVec_blup hK' hX, transpose_mulVec_blup hK hX, sub_self]
  · exact transpose_mulVec_residK hK hX e
  · rw [blup_sub_blup_eq_residK hK hK' hX, ← he, mulVec_neg, dotProduct_neg, mulVec_residK hK',
      dotProduct_sub, h0 w hw, sub_zero]
  · rw [mulVec_residK hK, dotProduct_sub, h0 w hw, sub_zero]

/-- **The excess error of any fit is at most `A²·eᵀRe`.** -/
theorem excess_le_sq_mul_mismatch (hK : K.PosDef) (hK' : K'.PosDef)
    (hX : Function.Injective X.mulVec) (v : ℝ) (x₀ : q → ℝ)
    (hhi : ∀ w, Xᵀ *ᵥ w = 0 → w ⬝ᵥ (K *ᵥ w) ≤ A * (w ⬝ᵥ (K' *ᵥ w))) :
    predMse K ℓ v (blup K' X ℓ' x₀) - predMse K ℓ v (blup K X ℓ x₀)
      ≤ A ^ 2 * (mismatch K K' ℓ ℓ' (blup K X ℓ x₀)
          ⬝ᵥ (residK K X *ᵥ mismatch K K' ℓ ℓ' (blup K X ℓ x₀))) := by
  obtain ⟨⟨m1, -⟩, h1, h2⟩ := mismatch_steps (ℓ := ℓ) (ℓ' := ℓ') hK hK' hX x₀ _ rfl
  rw [predMse_eq_blup_add hK hX ℓ v x₀ (transpose_mulVec_blup hK' hX ℓ' x₀), add_sub_cancel_left,
    dotProduct_comm (mismatch _ _ _ _ _), ← residK_quad hK hX]
  exact ofClass_excess_le hK.posSemidef _ m1 h1 h2 fun w hw => hhi w hw

/-- **…and at least `a²·eᵀRe`.** -/
theorem sq_mul_mismatch_le_excess (hK : K.PosDef) (hK' : K'.PosDef)
    (hX : Function.Injective X.mulVec) (v : ℝ) (x₀ : q → ℝ) (ha : 0 ≤ a)
    (hlo : ∀ w, Xᵀ *ᵥ w = 0 → a * (w ⬝ᵥ (K' *ᵥ w)) ≤ w ⬝ᵥ (K *ᵥ w)) :
    a ^ 2 * (mismatch K K' ℓ ℓ' (blup K X ℓ x₀)
          ⬝ᵥ (residK K X *ᵥ mismatch K K' ℓ ℓ' (blup K X ℓ x₀)))
      ≤ predMse K ℓ v (blup K' X ℓ' x₀) - predMse K ℓ v (blup K X ℓ x₀) := by
  obtain ⟨⟨m1, m2⟩, h1, h2⟩ := mismatch_steps (ℓ := ℓ) (ℓ' := ℓ') hK hK' hX x₀ _ rfl
  rw [predMse_eq_blup_add hK hX ℓ v x₀ (transpose_mulVec_blup hK' hX ℓ' x₀), add_sub_cancel_left,
    dotProduct_comm (mismatch _ _ _ _ _), ← residK_quad hK hX]
  exact ofClass_le_excess hK'.posSemidef _ ha m1 m2 h1 h2 fun w hw => hlo w hw

/-- **Which of two fits is better**: compare mismatch times scale bound; the mismatch alone does not rank fits. -/
theorem excess_lt_excess_of_mismatch {K₁ K₂ : Matrix n n ℝ} {ℓ₁ ℓ₂ : n → ℝ} (hK : K.PosDef)
    (hK₁ : K₁.PosDef) (hK₂ : K₂.PosDef) (hX : Function.Injective X.mulVec) (v : ℝ) (x₀ : q → ℝ)
    (ha : 0 ≤ a)
    (h₁ : ∀ w, Xᵀ *ᵥ w = 0 → w ⬝ᵥ (K *ᵥ w) ≤ A * (w ⬝ᵥ (K₁ *ᵥ w)))
    (h₂ : ∀ w, Xᵀ *ᵥ w = 0 → a * (w ⬝ᵥ (K₂ *ᵥ w)) ≤ w ⬝ᵥ (K *ᵥ w))
    (h : A ^ 2 * (mismatch K K₁ ℓ ℓ₁ (blup K X ℓ x₀)
          ⬝ᵥ (residK K X *ᵥ mismatch K K₁ ℓ ℓ₁ (blup K X ℓ x₀)))
      < a ^ 2 * (mismatch K K₂ ℓ ℓ₂ (blup K X ℓ x₀)
          ⬝ᵥ (residK K X *ᵥ mismatch K K₂ ℓ ℓ₂ (blup K X ℓ x₀)))) :
    predMse K ℓ v (blup K₁ X ℓ₁ x₀) < predMse K ℓ v (blup K₂ X ℓ₂ x₀) := by
  have := excess_le_sq_mul_mismatch (ℓ := ℓ) (ℓ' := ℓ₁) hK hK₁ hX v x₀ h₁
  have := sq_mul_mismatch_le_excess (ℓ := ℓ) (ℓ' := ℓ₂) hK hK₂ hX v x₀ ha h₂
  linarith

omit [DecidableEq n] in
/-- The mismatch is linear in the parameters: `e = Σ δₗ uₗ`, `uₗ = Vₗd − λₗ`. -/
lemma mismatch_linear {m : Type*} [Fintype m] (V : m → Matrix n n ℝ) (l : m → n → ℝ) (δ : m → ℝ)
    (K : Matrix n n ℝ) (ℓ d : n → ℝ) :
    mismatch K (K + ∑ i, δ i • V i) ℓ (ℓ + ∑ i, δ i • l i) d = ∑ i, δ i • (V i *ᵥ d - l i) := by
  simp only [mismatch, add_sub_cancel_left, smul_sub, sum_sub_distrib, sum_mulVec, smul_mulVec]

omit [DecidableEq n] in
/-- **The mean mismatch: squared bias plus variance of the fitted parameters, in one metric `S`** that does
not depend on the fit. No bound on the mean excess follows without uniform `a`, `A`. `S i k = uᵢᵀRuₖ`; the parameters may be biased, shrunken or truncated. -/
theorem integral_mismatch {Ω m : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype m] {θh : m → Ω → ℝ} (hθ : ∀ i, MemLp (θh i) 2 P) (θ : m → ℝ) (u : m → n → ℝ)
    (R : Matrix n n ℝ) :
    P[fun ω => (∑ i, (θh i ω - θ i) • u i) ⬝ᵥ (R *ᵥ ∑ i, (θh i ω - θ i) • u i)]
      = ∑ i, ∑ k, (u i ⬝ᵥ (R *ᵥ u k)) * (cov[θh i, θh k; P] + (P[θh i] - θ i) * (P[θh k] - θ k)) := by
  have hd : ∀ i, MemLp (fun ω => θh i ω - θ i) 2 P := fun i => (hθ i).sub (memLp_const _)
  have e : ∀ ω, (∑ i, (θh i ω - θ i) • u i) ⬝ᵥ (R *ᵥ ∑ i, (θh i ω - θ i) • u i)
      = ∑ i, ∑ k, (u i ⬝ᵥ (R *ᵥ u k)) * ((θh i ω - θ i) * (θh k ω - θ k)) := fun ω => by
    simp only [mulVec_sum, mulVec_smul, sum_dotProduct, dotProduct_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hi : ∀ i k, Integrable (fun ω => (θh i ω - θ i) * (θh k ω - θ k)) P := fun i k =>
    (hd i).integrable_mul (hd k)
  simp only [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => (hi i k).const_mul _]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun k _ => (hi i k).const_mul _]
  refine sum_congr rfl fun k _ => ?_
  rw [integral_const_mul]
  congr 1
  have h1 := covariance_eq_sub (hd i) (hd k)
  have h2 : cov[fun ω => θh i ω - θ i, fun ω => θh k ω - θ k; P] = cov[θh i, θh k; P] := by
    rw [covariance_sub_const_left ((hθ i).integrable one_le_two),
      covariance_sub_const_right ((hθ k).integrable one_le_two)]
  rw [h2] at h1
  have m1 : ∀ i, P[fun ω => θh i ω - θ i] = P[θh i] - θ i := fun i => by
    rw [integral_sub ((hθ i).integrable one_le_two) (integrable_const _)]; simp
  rw [m1, m1] at h1
  have h3 : P[(fun ω => θh i ω - θ i) * fun ω => θh k ω - θ k]
      = P[fun ω => (θh i ω - θ i) * (θh k ω - θ k)] := rfl
  rw [h3] at h1
  linarith

/-- **Independent cohorts**, `K = τ²I + diag v`, target the level of cohort `j`: a noise-variance error
enters times the cohort's weight in the best rule. -/
theorem mismatch_level_noise (τ2 δτ : ℝ) (v δv d : n → ℝ) (j i : n) :
    mismatch (diagonal fun i => τ2 + v i) (diagonal fun i => (τ2 + δτ) + (v i + δv i))
        (Pi.single j τ2) (Pi.single j (τ2 + δτ)) d i
      = δv i * d i + δτ * (d i - if i = j then 1 else 0) := by
  simp only [mismatch, Pi.sub_apply, sub_mulVec, mulVec_diagonal, Pi.single_apply]
  split_ifs <;> ring

end Core
end Credibility
