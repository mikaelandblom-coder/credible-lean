import Credibility.Fitting.Damping
import Credibility.Core.Blup
/-!
# The best damping of the covariance table is not the best damping for the rates (Finding 149) [D]

Damping multiplies the estimated covariances between cohorts by `θ`. `Damping.bestTheta` minimises the
error of the *table*, `E Σ (θŝᵢⱼ − sᵢⱼ)²`. Does it say anything about the error of the *rates*?

* `blup_smul_smul`: the rates see the fitted moments only up to a common factor:
  `blup (cK) (cℓ) = blup K ℓ`. An error common to the whole table costs the rates nothing.
* `bestTheta_common_error`: but it does cost the table: if every estimate is off by one common random
  factor `ĉ` with mean 1 and variance `κ`, the best damping of the table is `1/(1 + κ)`, any number in
  `(0, 1)`, …
* `predMse_damped_common_error`: … while for the rates every `θ` gives the error it would give with the
  true table, so `θ = 1`, no damping, is best for every target among those with `K_θ ≻ 0`.
* `no_theta_from_table_loss`: two cohorts, one covariance `1/2` estimated as `1/4` or `3/4`, target one
  cohort's level (the covariance is in the noise, the levels are independent). If the error is common to
  the whole table, every `θ ≠ 1` in `[0, 2]` is worse than `θ = 1`; if the variances are known and only
  the covariance is off, `θ = 4/5`, the table's best damping, is better than `θ = 1`. The covariance has
  the same signal and the same error variance in both, so its loss is the same.

So **no rule that computes `θ` from the mean squared error of the covariance table alone is right for the
rates in both**, however well that error is estimated. The common factor is an idealized case: `τ̂²`, the
noise variances and the covariances must be off by the *same* factor, as when `k` and the correlations
are known and the scale is not. `K` is at cohort level (one row per cohort).
-/

open Finset Matrix

namespace Credibility

namespace Core

variable {n q : Type*} [Fintype n] [Fintype q] [DecidableEq n] [DecidableEq q]

/-- **The rates see the fitted moments only up to a common factor.** -/
theorem blup_smul_smul {K : Matrix n n ℝ} (hK : K.PosDef) {X : Matrix n q ℝ}
    (hX : Function.Injective X.mulVec) (ℓ : n → ℝ) (x₀ : q → ℝ) {c : ℝ} (hc : 0 < c) :
    blup (c • K) X (c • ℓ) x₀ = blup K X ℓ x₀ := by
  refine (eq_blup_of_normal (hK.smul hc) hX _ x₀
    (c := c • ((Xᵀ * K⁻¹ * X)⁻¹ *ᵥ (x₀ - Xᵀ *ᵥ (K⁻¹ *ᵥ ℓ)))) ?_
    (transpose_mulVec_blup hK hX ℓ x₀)).symm
  rw [smul_mulVec, ← smul_sub, mulVec_blup hK, mulVec_smul]

end Core

namespace Damping

/-- With one common relative error of variance `κ` on every covariance (`Vᵢ = κsᵢ²`), the table's best
damping is `1/(1 + κ)`. -/
theorem bestTheta_common_error {ι : Type*} (S : Finset ι) (s : ι → ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hs : signal S s ≠ 0) : bestTheta S s (fun i => κ * s i ^ 2) = 1 / (1 + κ) := by
  have h : noise S (fun i => κ * s i ^ 2) = κ * signal S s := by
    simp only [noise, signal, mul_sum]
  have h1 : (1 + κ) ≠ 0 := by positivity
  rw [bestTheta, h, div_eq_div_iff (by rw [← one_add_mul]; exact mul_ne_zero h1 hs) h1]
  ring

variable {n q : Type*} [Fintype n] [Fintype q] [DecidableEq n] [DecidableEq q]

/-- **For the rates the common error is invisible at every `θ`, and no damping is best**: `K_θ` is the
true `K` with its off-diagonal entries multiplied by `θ`, the fitted table is `c·K_θ` with any common
factor `c > 0`, and the target's covariance is `c·ℓ`. -/
theorem predMse_damped_common_error {K : Matrix n n ℝ} (hK : K.PosDef) {X : Matrix n q ℝ}
    (hX : Function.Injective X.mulVec) (ℓ : n → ℝ) (v : ℝ) (x₀ : q → ℝ) {θ c : ℝ} (hc : 0 < c)
    (hθ : (shrinkOffDiag θ K).PosDef) :
    Core.predMse K ℓ v (Core.blup (c • shrinkOffDiag θ K) X (c • ℓ) x₀)
        = Core.predMse K ℓ v (Core.blup (shrinkOffDiag θ K) X ℓ x₀)
      ∧ Core.predMse K ℓ v (Core.blup (c • K) X (c • ℓ) x₀)
        ≤ Core.predMse K ℓ v (Core.blup (c • shrinkOffDiag θ K) X (c • ℓ) x₀) := by
  rw [Core.blup_smul_smul hθ hX ℓ x₀ hc, Core.blup_smul_smul hK hX ℓ x₀ hc]
  exact ⟨rfl, Core.blup_optimal hK hX ℓ v x₀ (Core.transpose_mulVec_blup hθ hX ℓ x₀)⟩

/-- The rate of cohort 1 from two cohorts with variances `2` and working covariance `t`, one unknown
mean, target covariance `(1, 0)`. -/
lemma blup_two {t : ℝ} (h0 : 0 ≤ t) (h2 : t < 2) :
    Core.blup !![2, t; t, 2] (fun _ _ => 1 : Matrix (Fin 2) Unit ℝ) ![1, 0] (fun _ => 1)
      = ![1 / 2 + 1 / (4 - 2 * t), 1 / 2 - 1 / (4 - 2 * t)] := by
  have hd : (4 - 2 * t) ≠ 0 := by linarith
  have hK : (!![2, t; t, 2] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · have hx' : 0 < x 0 ^ 2 + x 1 ^ 2 := by
        by_contra hc
        have a := sq_nonneg (x 0); have b := sq_nonneg (x 1)
        have a0 : x 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
        have b0 : x 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
        exact hx (by ext i; fin_cases i <;> simp [a0, b0])
      simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, of_apply, cons_val_zero,
        cons_val_one, cons_val', cons_val_fin_one]
      nlinarith [mul_nonneg h0 (sq_nonneg (x 0 + x 1))]
  have hX : Function.Injective (Matrix.mulVec (fun _ _ => 1 : Matrix (Fin 2) Unit ℝ)) := by
    intro u w h
    funext i
    simpa [mulVec, dotProduct] using congrFun h 0
  refine (Core.eq_blup_of_normal hK hX _ _ (c := fun _ => (1 + t) - 1 / 2 - t / 2) ?_ ?_).symm
  · funext i
    fin_cases i <;> simp [mulVec, dotProduct] <;> field_simp <;> ring
  · funext i
    simp only [mulVec, dotProduct, Fin.sum_univ_two]
    change (1 : ℝ) * (1 / 2 + 1 / (4 - 2 * t)) + 1 * (1 / 2 - 1 / (4 - 2 * t)) = 1
    ring

/-- The true error of that rate when the true covariance is `1/2`. -/
noncomputable def mseTwo (t : ℝ) : ℝ :=
  Core.predMse !![2, 1 / 2; 1 / 2, 2] ![1, 0] 1
    (Core.blup !![2, t; t, 2] (fun _ _ => 1 : Matrix (Fin 2) Unit ℝ) ![1, 0] (fun _ => 1))

lemma mseTwo_eq {t : ℝ} (h0 : 0 ≤ t) (h2 : t < 2) :
    mseTwo t = 11 / 12 + 3 * (1 / (4 - 2 * t) - 1 / 3) ^ 2 := by
  rw [mseTwo, blup_two h0 h2]
  generalize 1 / (4 - 2 * t) = g
  simp [Core.predMse, mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- **The same table loss, different best damping for the rate.** `mseTwo t` is the error of the rate
when the covariance `1/2` is worked as `t`; both worlds estimate it as `1/4` or `3/4`, with equal
probability. (i) If the whole table is off by that factor, the rate sees `t = θ/2` in both cases, and
every `θ ≠ 1` in `[0, 2]` is worse than `θ = 1`. (ii) If only the covariance is off, it sees `θ/4` or
`3θ/4`, and `θ = 4/5` is better than `θ = 1`. -/
theorem no_theta_from_table_loss :
    (∀ θ : ℝ, 0 ≤ θ → θ ≤ 2 → θ ≠ 1 → mseTwo (1 / 2) < mseTwo (θ / 2)) ∧
      (mseTwo (4 / 5 * (1 / 4)) + mseTwo (4 / 5 * (3 / 4))) / 2
        < (mseTwo (1 / 4) + mseTwo (3 / 4)) / 2 := by
  constructor
  · intro θ h0 h2 h1
    rw [mseTwo_eq (by norm_num) (by norm_num), mseTwo_eq (by linarith) (by linarith)]
    have hd : (4 - 2 * (θ / 2)) ≠ 0 := by linarith
    have hne : 1 / (4 - 2 * (θ / 2)) - 1 / 3 ≠ 0 := by
      intro h
      have h3 : 1 / (4 - 2 * (θ / 2)) = 1 / 3 := by linarith
      rw [div_eq_div_iff hd (by norm_num)] at h3
      exact h1 (by linarith)
    have := pow_pos (abs_pos.2 hne) 2
    rw [sq_abs] at this
    norm_num at this ⊢
    linarith
  · rw [mseTwo_eq (by norm_num) (by norm_num), mseTwo_eq (by norm_num) (by norm_num),
      mseTwo_eq (by norm_num) (by norm_num), mseTwo_eq (by norm_num) (by norm_num)]
    norm_num

end Damping
end Credibility
