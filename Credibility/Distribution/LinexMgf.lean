import Credibility.Distribution.LinexNormal
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Independence.Integration

/-!
# The LINEX loss of a linear premium for any level law: the level's right tail decides (Finding 107 (a))

**Optional distribution layer** (owner, 2026-11-15): this file is about the *law* of the level
(its moment generating function), not only its first two moments, so nothing in the core depends
on it. No noise family is assumed: level `θ` and noise `ε` are any real random variables, only
independent.

A cohort's estimate is `x̄ = θ + ε`. A linear premium is `w x̄ + (1 − w)μ + ℓ` (any weight `w`,
collective mean `μ`, loading `ℓ`), and the shortfall `θ − premium` is priced by the LINEX loss
`LinexNormal.linex a e = exp(a e) − a e − 1`.

* **The exponential part factorizes** (`integral_exp_shortfall`): the shortfall is
  `(1 − w)θ − wε − ((1 − w)μ + ℓ)`, so
  `E exp(a(θ − premium)) = exp(−a((1 − w)μ + ℓ)) · M_θ(a(1 − w)) · M_ε(−aw)`;
  it is integrable iff both moment generating functions are finite there
  (`integrable_exp_shortfall_iff`).
* **No exponential moment, infinite loss** (`not_integrable_linex_of_no_exp_moment`): if
  `exp(tθ)` is integrable for no `t > 0` (lognormal or Pareto levels), every premium that shrinks
  (`w < 1`) has non-integrable LINEX loss for `a > 0`, whatever its loading: the blend (`w = z`)
  as much as the collective (`w = 0`).
-/

open MeasureTheory ProbabilityTheory Real

namespace Credibility
namespace LinexMgf

open LinexNormal

/-- The shortfall's exponential splits into a constant, a level factor and a noise factor. -/
lemma exp_shortfall (a w μ ℓ t e : ℝ) :
    exp (a * (t - (w * (t + e) + (1 - w) * μ + ℓ)))
      = exp (-(a * ((1 - w) * μ + ℓ))) * (exp (a * (1 - w) * t) * exp (-(a * w) * e)) := by
  rw [← exp_add, ← exp_add]; congr 1; ring

/-- `2x ≤ eˣ` for every real `x` (from `x ≤ e^{x−1}` and `e ≥ 2`). -/
lemma two_mul_le_exp (x : ℝ) : 2 * x ≤ exp x := by
  have h1 := add_one_le_exp (x - 1)
  have h2 : exp (x - 1) * exp 1 = exp x := by rw [← exp_add]; ring_nf
  have h3 : (2 : ℝ) ≤ exp 1 := by have := add_one_le_exp (1 : ℝ); linarith
  have h4 := exp_pos (x - 1)
  nlinarith

/-- The LINEX loss dominates the exponential: `exp(a e) ≤ 2 linex a e + 2`. -/
lemma exp_le_two_mul_linex_add_two (a e : ℝ) : exp (a * e) ≤ 2 * linex a e + 2 := by
  have := two_mul_le_exp (a * e)
  unfold linex; linarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {θ ε : Ω → ℝ}

/-- **Finding 107 (a), integrability.** For independent level `θ` and noise `ε`, the exponential of
the scaled shortfall of the premium `w(θ + ε) + (1 − w)μ + ℓ` is integrable iff the level has an
exponential moment at `a(1 − w)` and the noise at `−aw`. -/
theorem integrable_exp_shortfall_iff (hθ : AEMeasurable θ P) (hε : AEMeasurable ε P)
    (hind : IndepFun θ ε P) (a w μ ℓ : ℝ) :
    Integrable (fun ω => exp (a * (θ ω - (w * (θ ω + ε ω) + (1 - w) * μ + ℓ)))) P ↔
      Integrable (fun ω => exp (a * (1 - w) * θ ω)) P ∧
        Integrable (fun ω => exp (-(a * w) * ε ω)) P := by
  have hI := hind.exp_mul (a * (1 - w)) (-(a * w))
  have hX : AEStronglyMeasurable (fun ω => exp (a * (1 - w) * θ ω)) P :=
    ((hθ.const_mul _).exp).aestronglyMeasurable
  have hY : AEStronglyMeasurable (fun ω => exp (-(a * w) * ε ω)) P :=
    ((hε.const_mul _).exp).aestronglyMeasurable
  have hne : ∀ s : ℝ, ∀ Z : Ω → ℝ, ¬ (fun ω => exp (s * Z ω)) =ᵐ[P] 0 := by
    intro s Z h
    obtain ⟨ω, hω⟩ := h.exists
    exact (exp_pos _).ne' hω
  simp_rw [exp_shortfall]
  rw [integrable_const_mul_iff (isUnit_iff_ne_zero.2 (exp_pos _).ne')]
  have hB : ∀ x y : ℝ, ((1 : NNReal) : ENNReal) * ‖x‖ₑ * ‖y‖ₑ ≤ ‖x * y‖ₑ := by
    intro x y; simp [eNorm_mul]
  constructor
  · intro h
    exact ⟨hI.integrable_left_of_integrable_op (· * ·) 1 one_ne_zero hB h hX hY (hne _ _),
      hI.integrable_right_of_integrable_op (· * ·) 1 one_ne_zero hB h hX hY (hne _ _)⟩
  · rintro ⟨h1, h2⟩
    exact hI.integrable_mul h1 h2

omit [IsProbabilityMeasure P] in
/-- **Finding 107 (a), the factorization.** For independent level `θ` and noise `ε`,
`E exp(a(θ − premium)) = exp(−a((1 − w)μ + ℓ)) · M_θ(a(1 − w)) · M_ε(−aw)` for the premium
`w(θ + ε) + (1 − w)μ + ℓ` (both sides are `0` when a factor is not integrable, by Lean's
convention for integrals). -/
theorem integral_exp_shortfall (hθ : AEMeasurable θ P) (hε : AEMeasurable ε P)
    (hind : IndepFun θ ε P) (a w μ ℓ : ℝ) :
    ∫ ω, exp (a * (θ ω - (w * (θ ω + ε ω) + (1 - w) * μ + ℓ))) ∂P
      = exp (-(a * ((1 - w) * μ + ℓ))) * mgf θ P (a * (1 - w)) * mgf ε P (-(a * w)) := by
  have hI := hind.exp_mul (a * (1 - w)) (-(a * w))
  have hX : AEStronglyMeasurable (fun ω => exp (a * (1 - w) * θ ω)) P :=
    ((hθ.const_mul _).exp).aestronglyMeasurable
  have hY : AEStronglyMeasurable (fun ω => exp (-(a * w) * ε ω)) P :=
    ((hε.const_mul _).exp).aestronglyMeasurable
  simp_rw [exp_shortfall, integral_const_mul]
  rw [mul_assoc]
  congr 1
  exact hI.integral_mul_eq_mul_integral hX hY

/-- **Finding 107 (a), heavy tails.** If the level has no exponential moment (`exp(tθ)` is
integrable for no `t > 0`, e.g. lognormal or Pareto levels), then for `a > 0` every premium
`w(θ + ε) + (1 − w)μ + ℓ` that shrinks (`w < 1`) has non-integrable LINEX loss, whatever its
loading `ℓ` and collective mean `μ`. -/
theorem not_integrable_linex_of_no_exp_moment (hθ : AEMeasurable θ P) (hε : AEMeasurable ε P)
    (hind : IndepFun θ ε P) (hθexp : ∀ t > 0, ¬ Integrable (fun ω => exp (t * θ ω)) P)
    {a w : ℝ} (ha : 0 < a) (hw : w < 1) (μ ℓ : ℝ) :
    ¬ Integrable (fun ω => linex a (θ ω - (w * (θ ω + ε ω) + (1 - w) * μ + ℓ))) P := by
  intro h
  have hm : AEStronglyMeasurable
      (fun ω => exp (a * (θ ω - (w * (θ ω + ε ω) + (1 - w) * μ + ℓ)))) P :=
    ((((hθ.sub ((hθ.add hε).const_mul w |>.add_const _ |>.add_const _))).const_mul a).exp)
      |>.aestronglyMeasurable
  have hexp : Integrable
      (fun ω => exp (a * (θ ω - (w * (θ ω + ε ω) + (1 - w) * μ + ℓ)))) P := by
    refine Integrable.mono' ((h.const_mul 2).add (integrable_const 2)) hm ?_
    refine Filter.Eventually.of_forall fun ω => ?_
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_two_mul_linex_add_two _ _
  exact hθexp (a * (1 - w)) (mul_pos ha (sub_pos.2 hw))
    ((integrable_exp_shortfall_iff hθ hε hind a w μ ℓ).1 hexp).1

end LinexMgf
end Credibility
