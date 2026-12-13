import Mathlib

/-!
# Pulling out what a σ-algebra knows

Field-neutral, stated as it would be in Mathlib: nothing here mentions credibility.

* `MeasureTheory.integral_mul_eq_of_condExp`: `E[f g] = E[f G]` for `f` known to `m` and
  `E[g | m] = G`;
* `MeasureTheory.integral_mul_eq_zero_of_condExp`: the case `G = 0`, a variable known to `m` is
  orthogonal to noise centred given `m`.
-/

open MeasureTheory ProbabilityTheory

namespace MeasureTheory

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {P : @Measure Ω mΩ} [IsProbabilityMeasure P]

/-- `E[f g] = E[f G]` for `f` known to `m` and `E[g | m] = G`. -/
lemma integral_mul_eq_of_condExp (hm : m ≤ mΩ) {f g G : Ω → ℝ} (hf : StronglyMeasurable[m] f)
    (hfg : Integrable (fun ω => f ω * g ω) P) (hg : Integrable g P) (h : P[g | m] =ᵐ[P] G) :
    ∫ ω, f ω * g ω ∂P = ∫ ω, f ω * G ω ∂P := by
  rw [show (fun ω => f ω * g ω) = f * g from rfl, ← integral_condExp hm]
  refine integral_congr_ae ((condExp_mul_of_stronglyMeasurable_left hf hfg hg).trans ?_)
  filter_upwards [h] with ω hω
  simp [hω]

/-- `E[f g] = 0` for `f` known to `m` and `E[g | m] = 0`. -/
lemma integral_mul_eq_zero_of_condExp (hm : m ≤ mΩ) {f g : Ω → ℝ} (hf : StronglyMeasurable[m] f)
    (hfg : Integrable (fun ω => f ω * g ω) P) (hg : Integrable g P) (h : P[g | m] =ᵐ[P] 0) :
    ∫ ω, f ω * g ω ∂P = 0 := by
  rw [integral_mul_eq_of_condExp hm hf hfg hg h]
  simp

end MeasureTheory
