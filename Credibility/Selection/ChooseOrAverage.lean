import Credibility.Price.PlugInMix
/-!
# Choose between two fitted rates, or average them? (Finding 147) [F]

Two rates for the same target, fitted any way at all (blend or BLUP, pooled or own noise variances,
balanced or not, groups or none), with errors `e₀`, `e₁`. `M₀`, `M₁` are their mean squared errors and
`S = E(e₁ − e₀)²` is the mean squared *difference between the two rates*, which contains no unknown
level. For every law and any dependence:

* `abs_sqrt_sub_sqrt_le`: **what is at stake**: `|√M₀ − √M₁| ≤ √S`. Two rates that nearly agree cannot
  differ much in error, whatever a simulation ranks first.
* `integral_sq_select_le`: a rate picked between the two by any rule, using any data, has
  `√M ≤ √M₀ + √S`, and likewise for `M₁`: in root mean squared error no selection rule can cost more
  than the disagreement.
* `mixLoss_half_le_min_iff`: **the plain average is at least as good as both iff `|M₀ − M₁| ≤ S/2`.**
* `half_worst_excess_le`: if it is unknown which of the two is better, the average has, among *fixed*
  mixes, the smallest worst excess over the better one: `|M₀ − M₁|/2 − S/4`
  (`mixLoss_half_sub_min`), less than half of what the wrong choice costs.

So when the better of two fits is unknown, the regret of the average is at most half that of the wrong
choice, in every world. It beats
*both* only if `|M₀ − M₁| ≤ S/2`, which has to be checked: it does **not** follow from the two fits being
close, since for nearby fits `M₁ − M₀` is of first order in their distance and `S` of second. `P` may be
any measure, e.g. a volume-weighted sum over cohorts. The identity behind it is Krogh & Vedelsby's
(`integral_sq_mix`); the border is known for forecasts (Bates & Granger 1969 for the optimal weight).
Not covered: when `M₀` and `M₁` differ by more than `S/2`, the better rate alone beats the average.
-/

open MeasureTheory ProbabilityTheory

namespace Credibility

section Real

variable {M₀ M₁ S : ℝ}

/-- **The average beats both** (is at least as good as both) iff the two errors differ by at most half
the spread. -/
theorem mixLoss_half_le_min_iff : mixLoss M₀ M₁ S (1 / 2) ≤ min M₀ M₁ ↔ |M₀ - M₁| ≤ S / 2 := by
  rw [mixLoss_half, le_min_iff, abs_le]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

/-- The excess of the average over the better of the two: `|M₀ − M₁|/2 − S/4`. -/
theorem mixLoss_half_sub_min : mixLoss M₀ M₁ S (1 / 2) - min M₀ M₁ = |M₀ - M₁| / 2 - S / 4 := by
  rw [mixLoss_half]
  rcases le_total M₀ M₁ with h | h
  · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
  · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring

/-- **When it is unknown which rate is better, the average is the cautious choice**: for errors `M` and
`M + D` in unknown order, any fixed mix `θ` has in one of the two orders at least the average's excess
over the better rate. -/
theorem half_worst_excess_le (hS : 0 ≤ S) (M D θ : ℝ) :
    D / 2 - S / 4 ≤ max (mixLoss M (M + D) S θ - M) (mixLoss (M + D) M S θ - M) := by
  have h : D / 2 - S / 4
      ≤ ((mixLoss M (M + D) S θ - M) + (mixLoss (M + D) M S θ - M)) / 2 := by
    simp only [mixLoss]
    nlinarith [mul_nonneg hS (sq_nonneg (θ - 1 / 2))]
  rcases le_total (mixLoss M (M + D) S θ - M) (mixLoss (M + D) M S θ - M) with h1 | h1
  · rw [max_eq_right h1]; linarith
  · rw [max_eq_left h1]; linarith

end Real

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {e₀ e₁ : Ω → ℝ}

/-- Minkowski's inequality in second moments: `√E(f + g)² ≤ √E f² + √E g²`. -/
lemma sqrt_integral_sq_add_le {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    √(P[fun ω => (f ω + g ω) ^ 2]) ≤ √(P[fun ω => f ω ^ 2]) + √(P[fun ω => g ω ^ 2]) := by
  have key : ∀ {h : Ω → ℝ} (hh : MemLp h 2 P), ‖hh.toLp h‖ = √(P[fun ω => h ω ^ 2]) := by
    intro h hh
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hh.coeFn_toLp] with ω hω
    rw [hω]
    simp [sq]
  rw [← key hf, ← key hg]
  refine le_of_eq_of_le (key (hf.add hg)).symm ?_
  exact norm_add_le (hf.toLp f) (hg.toLp g)

/-- **Any data-driven choice between two rates**: if the chosen error is `e₀` or `e₁` in every data set,
then `√E e² ≤ √M₀ + √S`. How the choice is made does not matter. -/
theorem integral_sq_select_le {e : Ω → ℝ} (h₀ : MemLp e₀ 2 P) (h₁ : MemLp e₁ 2 P)
    (he : MemLp e 2 P) (hsel : ∀ ω, e ω = e₀ ω ∨ e ω = e₁ ω) :
    √(P[fun ω => e ω ^ 2]) ≤ √(P[fun ω => e₀ ω ^ 2]) + √(P[fun ω => (e₁ ω - e₀ ω) ^ 2]) := by
  have h := sqrt_integral_sq_add_le h₀ (he.sub h₀)
  have e1 : (fun ω => (e₀ ω + (e - e₀) ω) ^ 2) = fun ω => e ω ^ 2 := by
    funext ω; simp
  rw [e1] at h
  refine h.trans (add_le_add le_rfl (Real.sqrt_le_sqrt ?_))
  refine integral_mono (he.sub h₀).integrable_sq (h₁.sub h₀).integrable_sq fun ω => ?_
  simp only [Pi.sub_apply]
  rcases hsel ω with h | h <;> rw [h]
  rw [sub_self, sq, mul_zero]; exact sq_nonneg _

/-- **What is at stake between two rates is at most their disagreement**: `|√M₀ − √M₁| ≤ √S`. -/
theorem abs_sqrt_sub_sqrt_le (h₀ : MemLp e₀ 2 P) (h₁ : MemLp e₁ 2 P) :
    |√(P[fun ω => e₀ ω ^ 2]) - √(P[fun ω => e₁ ω ^ 2])|
      ≤ √(P[fun ω => (e₁ ω - e₀ ω) ^ 2]) := by
  have a := integral_sq_select_le h₀ h₁ h₁ fun _ => Or.inr rfl
  have b := integral_sq_select_le h₁ h₀ h₀ fun _ => Or.inr rfl
  have e : (fun ω => (e₀ ω - e₁ ω) ^ 2) = fun ω => (e₁ ω - e₀ ω) ^ 2 := by funext ω; ring
  rw [e] at b
  rw [abs_le]
  constructor <;> linarith

/-- **Average instead of choosing**, for actual rates: the average of two rates with errors `e₀`, `e₁`
has at most the smaller of the two mean squared errors iff these differ by at most half of
`E(e₁ − e₀)²`. -/
theorem integral_sq_average_le_min_iff (h₀ : MemLp e₀ 2 P) (h₁ : MemLp e₁ 2 P) :
    P[fun ω => ((e₀ ω + e₁ ω) / 2) ^ 2] ≤ min (P[fun ω => e₀ ω ^ 2]) (P[fun ω => e₁ ω ^ 2])
      ↔ |P[fun ω => e₀ ω ^ 2] - P[fun ω => e₁ ω ^ 2]| ≤ P[fun ω => (e₁ ω - e₀ ω) ^ 2] / 2 := by
  have h := integral_sq_mix h₀ h₁ (1 / 2)
  have e : (fun ω => ((e₀ ω + e₁ ω) / 2) ^ 2) = fun ω => ((1 - 1 / 2) * e₀ ω + 1 / 2 * e₁ ω) ^ 2 := by
    funext ω; ring
  rw [e, h]
  exact mixLoss_half_le_min_iff

end Credibility
