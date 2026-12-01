import Mathlib.Probability.Moments.Covariance

/-!
# Covariance of sums

Field-neutral facts about `ProbabilityTheory.covariance`, stated as they would be
in Mathlib: nothing here mentions credibility.

* `ProbabilityTheory.covariance_add_add`: `cov(X + Y, Z + W)` expanded bilinearly.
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

end ProbabilityTheory
