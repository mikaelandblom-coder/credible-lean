import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance

/-!
# Covariance of sums

Field-neutral facts about `ProbabilityTheory.covariance`, stated as they would be
in Mathlib: nothing here mentions credibility.

* `ProbabilityTheory.covariance_add_add`: `cov(X + Y, Z + W)` expanded bilinearly.
* `ProbabilityTheory.covariance_affine_affine`: the covariance of two affine combinations
  `aX + bY + k`, `a'X + b'Y + k'` from `Var X`, `cov(X, Y)`, `Var Y`.
* `ProbabilityTheory.covariance_affine_affine₃`: the same for three variables.
-/

open MeasureTheory

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `cov(X + Y, Z + W)` expanded bilinearly. -/
theorem covariance_add_add {P : Measure Ω} [IsProbabilityMeasure P] {X Y Z W : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hZ : MemLp Z 2 P) (hW : MemLp W 2 P) :
    cov[fun ω => X ω + Y ω, fun ω => Z ω + W ω; P]
      = cov[X, Z; P] + cov[X, W; P] + cov[Y, Z; P] + cov[Y, W; P] := by
  rw [show (fun ω => X ω + Y ω) = X + Y from rfl, show (fun ω => Z ω + W ω) = Z + W from rfl,
    covariance_add_left hX hY (hZ.add hW), covariance_add_right hX hZ hW,
    covariance_add_right hY hZ hW]
  ring

/-- The covariance of two affine combinations of `X` and `Y`, from `Var X`, `cov(X, Y)` and
`Var Y`. -/
theorem covariance_affine_affine {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (a b k a' b' k' : ℝ) :
    cov[fun ω => a * X ω + b * Y ω + k, fun ω => a' * X ω + b' * Y ω + k'; P]
      = a * a' * Var[X; P] + (a * b' + b * a') * cov[X, Y; P] + b * b' * Var[Y; P] := by
  have hl : MemLp (fun ω => a * X ω + b * Y ω) 2 P := (hX.const_mul a).add (hY.const_mul b)
  have hr : MemLp (fun ω => a' * X ω + b' * Y ω) 2 P := (hX.const_mul a').add (hY.const_mul b')
  rw [covariance_add_const_left (hl.integrable (by norm_num)),
    covariance_add_const_right (hr.integrable (by norm_num)),
    covariance_add_add (hX.const_mul a) (hY.const_mul b) (hX.const_mul a') (hY.const_mul b')]
  simp only [covariance_const_mul_left, covariance_const_mul_right]
  rw [covariance_self hX.aestronglyMeasurable.aemeasurable,
    covariance_self hY.aestronglyMeasurable.aemeasurable, covariance_comm Y X]
  ring

/-- The covariance of two affine combinations of `X`, `Y` and `Z`, from their variances and
pairwise covariances. -/
theorem covariance_affine_affine₃ {P : Measure Ω} [IsProbabilityMeasure P] {X Y Z : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hZ : MemLp Z 2 P) (a b c k a' b' c' k' : ℝ) :
    cov[fun ω => a * X ω + b * Y ω + c * Z ω + k,
        fun ω => a' * X ω + b' * Y ω + c' * Z ω + k'; P]
      = a * a' * Var[X; P] + b * b' * Var[Y; P] + c * c' * Var[Z; P]
        + (a * b' + b * a') * cov[X, Y; P] + (a * c' + c * a') * cov[X, Z; P]
        + (b * c' + c * b') * cov[Y, Z; P] := by
  have hl : MemLp (fun ω => a * X ω + b * Y ω + 0) 2 P :=
    ((hX.const_mul a).add (hY.const_mul b)).add (memLp_const 0)
  have hr : MemLp (fun ω => a' * X ω + b' * Y ω + 0) 2 P :=
    ((hX.const_mul a').add (hY.const_mul b')).add (memLp_const 0)
  have hl3 : MemLp (fun ω => (a * X ω + b * Y ω + 0) + c * Z ω) 2 P := hl.add (hZ.const_mul c)
  have hr3 : MemLp (fun ω => (a' * X ω + b' * Y ω + 0) + c' * Z ω) 2 P :=
    hr.add (hZ.const_mul c')
  have e : ∀ (a b c k : ℝ), (fun ω => a * X ω + b * Y ω + c * Z ω + k)
      = fun ω => ((a * X ω + b * Y ω + 0) + c * Z ω) + k := fun a b c k => by
    funext ω; ring
  rw [e a b c k, e a' b' c' k', covariance_add_const_left (hl3.integrable (by norm_num)),
    covariance_add_const_right (hr3.integrable (by norm_num)),
    covariance_add_add hl (hZ.const_mul c) hr (hZ.const_mul c'),
    covariance_affine_affine hX hY]
  have hXZ : ∀ (a b c' : ℝ), cov[fun ω => a * X ω + b * Y ω + 0, fun ω => c' * Z ω; P]
      = a * c' * cov[X, Z; P] + b * c' * cov[Y, Z; P] := fun a b c' => by
    rw [show (fun ω => a * X ω + b * Y ω + 0) = (fun ω => a * X ω) + (fun ω => b * Y ω) by
        funext ω; simp,
      covariance_add_left (hX.const_mul a) (hY.const_mul b) (hZ.const_mul c')]
    simp only [covariance_const_mul_left, covariance_const_mul_right]
    ring
  rw [hXZ, covariance_comm (fun ω => c * Z ω), hXZ]
  simp only [covariance_const_mul_left, covariance_const_mul_right]
  rw [covariance_self hZ.aestronglyMeasurable.aemeasurable]
  ring

end ProbabilityTheory
