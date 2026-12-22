import Credibility.Moments.IndependentWeights
import Mathlib.Probability.Independence.Integration
/-!
# A credibility factor fitted on the same portfolio (Finding 135; extension, distribution-free)

`Price/SafeFit` takes the working moments as given numbers. Here the factor `c` of cohort `j` is
random: fitted on the same portfolio, but without cohort `j`. `X` is the cohort's own estimate, `R`
the reference (tariff or average), `T` its level. Any claims law; second moments of `(X, R, T)` and
of `c`. With `a = E(X - R)²`, `t = E(X - R)(T - R)` and the right factor `z* = t/a`:

* **The border** (`mse_blend_le_ref_iff`, `mse_blend_le_own_iff`): if `c` is independent of
  `(X, R, T)`, the blend is no worse than the reference **iff** the root mean square error of `c`
  about `z*` is at most `z*`, and no worse than own experience **iff** it is at most `1 - z*`. In mean
  and spread, `E c + Var c/E c ≤ 2z*` (`mse_blend_le_ref_iff_mean`): `z ≤ 2z*` with a charge for the
  spread. The excess is `a E c² - 2t E c` (`mse_blend_sub_ref`).
* **An average of the other cohorts** (`mse_blend_le_others`): `R` is then not independent of `c`, but
  what `R` adds is in the rule's favour. The tariff's condition is enough, whatever `R`'s weights, also
  with an own weight `b ≤ c` in the average.
* **Correlated cohorts.** If the level is independent of `(c, ε)`, the excess is the formula plus
  `cov(c², ε²)`, `ε` the cohort's own noise (`mse_noise_seen_sub`), at most `M² Var ε` in all for
  `c ≤ M` (`mse_noise_seen_sub_le`). The formula can have the wrong sign, both ways, for two cohorts
  with one common shock and any second moments (`exists_shock_lt`, `exists_shock_gt`).
* **The repair** (`indepFun_of_contrast`): a factor fitted on combinations of the other cohorts in
  which the shocks cancel (differences, for a shock shared equally) is independent again, so the
  border holds exactly.
* **Leaving out periods instead** (`mse_level_seen_sub`): the factor sees the level, not the noise. The
  excess is the formula minus `cov(c(2 - c), T²)`: no worse than the formula if the factor tends to be
  larger for cohorts far from the tariff.
* **Many data, any design** (`mse_lin_le_of_forall`): a comparison that holds for every fixed weight
  vector holds for weights independent of the data, so Findings 133 and 134 apply to `k` fitted on
  another portfolio.
-/

open Finset Matrix MeasureTheory ProbabilityTheory

namespace Credibility
namespace FittedZ

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X R T c : Ω → ℝ}

/-! ### The factor's mean square error decides -/

/-- `E(c - z)² = E c² - 2z E c + z²`. -/
lemma integral_sub_sq (hc : MemLp c 2 P) (z : ℝ) :
    P[fun ω => (c ω - z) ^ 2] = P[fun ω => c ω ^ 2] - 2 * z * P[c] + z ^ 2 := by
  have h1 := hc.integrable_sq
  have h2 := (hc.integrable one_le_two).const_mul (2 * z)
  have h3 : Integrable (fun ω => c ω ^ 2 - 2 * z * c ω) P := h1.sub h2
  rw [show (fun ω => (c ω - z) ^ 2) = fun ω => c ω ^ 2 - 2 * z * c ω + z ^ 2 from
    funext fun ω => by ring, integral_add h3 (integrable_const _), integral_sub h1 h2,
    integral_const_mul, integral_const, probReal_univ, one_smul]

/-- `a E c² - 2t E c = a (E(c - z*)² - z*²)`, `z* = t/a`. -/
lemma quad_excess_eq {a : ℝ} (ha : a ≠ 0) (t : ℝ) (hc : MemLp c 2 P) :
    a * P[fun ω => c ω ^ 2] - 2 * t * P[c]
      = a * (P[fun ω => (c ω - t / a) ^ 2] - (t / a) ^ 2) := by
  rw [integral_sub_sq hc]; field_simp; ring

/-- `E(c - z)² = Var c + (E c - z)²`. -/
lemma integral_sub_sq_eq_variance (hc : MemLp c 2 P) (z : ℝ) :
    P[fun ω => (c ω - z) ^ 2] = Var[c; P] + (P[c] - z) ^ 2 := by
  rw [integral_sub_sq hc, variance_eq_sub hc]; simp only [Pi.pow_apply]; ring

section Border

variable {a t : ℝ} (hX : MemLp X 2 P) (hR : MemLp R 2 P) (hT : MemLp T 2 P) (hc : MemLp c 2 P)
  (hind : IndepFun c (fun ω => (X ω, R ω, T ω)) P) (hA : P[fun ω => (X ω - R ω) ^ 2] = a)
  (ht : P[fun ω => (X ω - R ω) * (T ω - R ω)] = t)

include hX hR hT hc hind hA ht

/-- **The excess over the reference, exactly**: `a E c² - 2t E c`, any claims law. For a tariff known
to be right `a = τ² + vⱼ` and `t = τ²`. -/
theorem mse_blend_sub_ref :
    P[fun ω => (c ω * X ω + (1 - c ω) * R ω - T ω) ^ 2] - P[fun ω => (R ω - T ω) ^ 2]
      = a * P[fun ω => c ω ^ 2] - 2 * t * P[c] := by
  rw [Core.integral_sq_blend_sub_of_indep hX hR hT hc hind, hA, ht]; ring

/-- **The border against the reference**: no worse iff `E(c - z*)² ≤ z*²`. -/
theorem mse_blend_le_ref_iff (ha : 0 < a) :
    P[fun ω => (c ω * X ω + (1 - c ω) * R ω - T ω) ^ 2] ≤ P[fun ω => (R ω - T ω) ^ 2]
      ↔ P[fun ω => (c ω - t / a) ^ 2] ≤ (t / a) ^ 2 := by
  rw [← sub_nonpos, mse_blend_sub_ref hX hR hT hc hind hA ht, quad_excess_eq ha.ne' t hc,
    ← sub_nonpos (b := (t / a) ^ 2)]
  exact ⟨fun h => nonpos_of_mul_nonpos_right h ha, fun h => mul_nonpos_of_nonneg_of_nonpos ha.le h⟩

/-- **The border in mean and spread**: for `E c > 0`, no worse iff `E c + Var c/E c ≤ 2z*`. An
unbiased factor (`E c = z*`) is safe iff its standard deviation is at most its mean. -/
theorem mse_blend_le_ref_iff_mean (ha : 0 < a) (hm : 0 < P[c]) :
    P[fun ω => (c ω * X ω + (1 - c ω) * R ω - T ω) ^ 2] ≤ P[fun ω => (R ω - T ω) ^ 2]
      ↔ P[c] + Var[c; P] / P[c] ≤ 2 * (t / a) := by
  rw [mse_blend_le_ref_iff hX hR hT hc hind hA ht ha, integral_sub_sq_eq_variance hc,
    ← sub_nonneg, ← sub_nonneg (a := 2 * (t / a))]
  have e : (t / a) ^ 2 - (Var[c; P] + (P[c] - t / a) ^ 2)
      = P[c] * (2 * (t / a) - (P[c] + Var[c; P] / P[c])) := by
    field_simp; ring
  rw [e, mul_nonneg_iff_of_pos_left hm]

/-- **The border against own experience**: no worse than `X` iff `E(c - z*)² ≤ (1 - z*)²`. -/
theorem mse_blend_le_own_iff (ha : 0 < a) :
    P[fun ω => (c ω * X ω + (1 - c ω) * R ω - T ω) ^ 2] ≤ P[fun ω => (X ω - T ω) ^ 2]
      ↔ P[fun ω => (c ω - t / a) ^ 2] ≤ (1 - t / a) ^ 2 := by
  have h1 := mse_blend_sub_ref (c := fun _ => 1) hX hR hT (memLp_const 1)
    (indepFun_const_left 1 _) hA ht
  simp only [one_mul, sub_self, zero_mul, add_zero, one_pow, integral_const, probReal_univ,
    one_smul, mul_one] at h1
  have h2 := mse_blend_sub_ref hX hR hT hc hind hA ht
  rw [quad_excess_eq ha.ne' t hc] at h2
  have e : a - 2 * t = a * ((1 - t / a) ^ 2 - (t / a) ^ 2) := by field_simp; ring
  rw [e] at h1
  rw [← sub_nonpos, ← sub_nonpos (b := (1 - t / a) ^ 2)]
  have e2 : P[fun ω => (c ω * X ω + (1 - c ω) * R ω - T ω) ^ 2] - P[fun ω => (X ω - T ω) ^ 2]
      = a * (P[fun ω => (c ω - t / a) ^ 2] - (1 - t / a) ^ 2) := by linarith
  rw [e2]
  exact ⟨fun h => nonpos_of_mul_nonpos_right h ha, fun h => mul_nonpos_of_nonneg_of_nonpos ha.le h⟩

end Border

/-! ### Against an average of the other cohorts -/

omit [IsProbabilityMeasure P] in
/-- A bounded factor times a square-integrable variable is square integrable. -/
lemma memLp_mul_of_le {f g : Ω → ℝ} {M : ℝ} (hf : AEStronglyMeasurable f P)
    (hM : ∀ᵐ ω ∂P, |f ω| ≤ M) (hg : MemLp g 2 P) : MemLp (fun ω => f ω * g ω) 2 P := by
  refine (hg.const_mul M).of_le (hf.mul hg.aestronglyMeasurable) ?_
  filter_upwards [hM] with ω h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (h.trans (le_abs_self M)) (abs_nonneg _)

/-- The exact error when factor and reference both come from the other cohorts: `(c, R)` jointly
independent of the cohort's own `(X, T)`, which have mean `μ`. `R` may depend on `c` in any way. -/
theorem mse_blend_others {μ a t : ℝ} (hX : MemLp X 2 P) (hR : MemLp R 2 P) (hT : MemLp T 2 P)
    (hcm : AEStronglyMeasurable c P) (h01 : ∀ᵐ ω ∂P, 0 ≤ c ω ∧ c ω ≤ 1)
    (hind : IndepFun (fun ω => (c ω, R ω)) (fun ω => (X ω, T ω)) P)
    (hXm : P[X] = μ) (hTm : P[T] = μ) (hA : P[fun ω => (X ω - μ) ^ 2] = a)
    (ht : P[fun ω => (X ω - μ) * (T ω - μ)] = t) :
    P[fun ω => (c ω * X ω + (1 - c ω) * R ω - T ω) ^ 2]
      = P[fun ω => ((1 - c ω) * (R ω - μ)) ^ 2]
        + (a * P[fun ω => c ω ^ 2] - 2 * t * P[c] + P[fun ω => (T ω - μ) ^ 2]) := by
  have hcen : ∀ {W : Ω → ℝ}, MemLp W 2 P → P[W] = μ → P[fun ω => W ω - μ] = 0 := fun h e => by
    rw [integral_sub (h.integrable one_le_two) (integrable_const _), e]; simp
  have hc : MemLp c 2 P := MemLp.of_bound hcm 1 (h01.mono fun ω h => by
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [h.1, h.2])
  have h := Core.integral_sq_add_mul_sub (P := P) (S := fun ω => (1 - c ω) * (R ω - μ))
    (Y := fun ω => X ω - μ) (θ := fun ω => T ω - μ) (c := c) (hX.sub (memLp_const μ))
    (hT.sub (memLp_const μ)) hc
    (memLp_mul_of_le (M := 1) (aestronglyMeasurable_const.sub hcm) (h01.mono fun ω h => by
      rw [abs_le]; constructor <;> linarith [h.1, h.2]) (hR.sub (memLp_const μ)))
    (hind.comp (φ := fun p : ℝ × ℝ => ((1 - p.1) * (p.2 - μ), p.1))
      (ψ := fun p : ℝ × ℝ => (p.2 - μ, p.1 - μ)) (by fun_prop) (by fun_prop))
    (Or.inr ⟨hcen hX hXm, hcen hT hTm⟩)
  rw [hA, ht] at h
  rw [← h]
  congr 1; funext ω; ring

/-- **Against an average of the others the tariff's condition is enough.** `b ≤ c ≤ 1`, and
`(b, c, R)` from the other cohorts (`R` any average of them, with any fitted weights). The blend
`cX + (1 - c)R` is no worse than `bX + (1 - b)R` if `E(c - z*)² ≤ E(b - z*)²`, `z* = t/a` the right
factor against a *known* mean. `b = 0`: the average of the others, and the condition is
`E(c - z*)² ≤ z*²`. `b > 0`: an average in which the cohort itself has weight `b`. -/
theorem mse_blend_le_others {b : Ω → ℝ} {μ a t : ℝ} (hX : MemLp X 2 P) (hR : MemLp R 2 P)
    (hT : MemLp T 2 P) (hbm : AEStronglyMeasurable b P) (hcm : AEStronglyMeasurable c P)
    (hbc : ∀ᵐ ω ∂P, 0 ≤ b ω ∧ b ω ≤ c ω ∧ c ω ≤ 1)
    (hind : IndepFun (fun ω => (b ω, c ω, R ω)) (fun ω => (X ω, T ω)) P)
    (hXm : P[X] = μ) (hTm : P[T] = μ) (ha : 0 < a) (hA : P[fun ω => (X ω - μ) ^ 2] = a)
    (ht : P[fun ω => (X ω - μ) * (T ω - μ)] = t)
    (hsafe : P[fun ω => (c ω - t / a) ^ 2] ≤ P[fun ω => (b ω - t / a) ^ 2]) :
    P[fun ω => (c ω * X ω + (1 - c ω) * R ω - T ω) ^ 2]
      ≤ P[fun ω => (b ω * X ω + (1 - b ω) * R ω - T ω) ^ 2] := by
  have h0c : ∀ᵐ ω ∂P, 0 ≤ c ω ∧ c ω ≤ 1 := hbc.mono fun ω h => ⟨h.1.trans h.2.1, h.2.2⟩
  have h0b : ∀ᵐ ω ∂P, 0 ≤ b ω ∧ b ω ≤ 1 := hbc.mono fun ω h => ⟨h.1, h.2.1.trans h.2.2⟩
  have hL : ∀ {f : Ω → ℝ}, AEStronglyMeasurable f P → (∀ᵐ ω ∂P, 0 ≤ f ω ∧ f ω ≤ 1) →
      MemLp f 2 P ∧ MemLp (fun ω => (1 - f ω) * (R ω - μ)) 2 P := fun hf h =>
    ⟨MemLp.of_bound hf 1 (h.mono fun ω h => by
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [h.1, h.2]),
      memLp_mul_of_le (M := 1) (aestronglyMeasurable_const.sub hf) (h.mono fun ω h => by
        rw [abs_le]; constructor <;> linarith [h.1, h.2]) (hR.sub (memLp_const μ))⟩
  rw [mse_blend_others hX hR hT hcm h0c (hind.comp (φ := fun p : ℝ × ℝ × ℝ => p.2) (ψ := id)
      (by fun_prop) measurable_id) hXm hTm hA ht,
    mse_blend_others hX hR hT hbm h0b (hind.comp (φ := fun p : ℝ × ℝ × ℝ => (p.1, p.2.2))
      (ψ := id) (by fun_prop) measurable_id) hXm hTm hA ht,
    quad_excess_eq ha.ne' t (hL hcm h0c).1, quad_excess_eq ha.ne' t (hL hbm h0b).1]
  have h1 : P[fun ω => ((1 - c ω) * (R ω - μ)) ^ 2] ≤ P[fun ω => ((1 - b ω) * (R ω - μ)) ^ 2] := by
    refine integral_mono_ae (hL hcm h0c).2.integrable_sq (hL hbm h0b).2.integrable_sq
      (hbc.mono fun ω h => ?_)
    simp only [mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by linarith [h.2.2]) (by linarith [h.2.1]) 2) (sq_nonneg _)
  linarith [mul_le_mul_of_nonneg_left hsafe ha.le]

/-! ### The factor sees one part of the cohort's data: its noise, or its level

`T` the level and `ε` the noise, both measured from the tariff, `X = T + ε`, rule `cX`. -/

/-- **One part seen, one not**: `A` centred, `f` bounded.
`E(fB + dA)² = E f²B² + E A² E d²` when `(fB, d)` is independent of `A`. Used for the two ways to
split the error `c(T + ε) - T = cε + (c - 1)T`. -/
lemma mse_split {A B d f : Ω → ℝ} {M : ℝ} (hA : MemLp A 2 P) (hB : MemLp B 2 P)
    (hf : AEStronglyMeasurable f P) (hM : ∀ᵐ ω ∂P, |f ω| ≤ M) (hd : MemLp d 2 P)
    (hA0 : P[A] = 0) (hind : IndepFun (fun ω => (f ω * B ω, d ω)) A P) :
    P[fun ω => (f ω * B ω + d ω * A ω) ^ 2]
      = P[fun ω => f ω ^ 2 * B ω ^ 2] + P[fun ω => A ω ^ 2] * P[fun ω => d ω ^ 2] := by
  have h := Core.integral_sq_add_mul_sub (θ := fun _ => 0) hA (memLp_const 0) hd
    (memLp_mul_of_le hf hM hB)
    (hind.comp (φ := id) (ψ := fun x : ℝ => ((0 : ℝ), x)) measurable_id (by fun_prop))
    (Or.inr ⟨hA0, by simp⟩)
  simpa [mul_pow] using h

section Seen

variable {ε : Ω → ℝ} {M : ℝ}

/-- **Correlated cohorts: the factor sees the noise.** The level `T` is independent of `(c, ε)`, but
`c` and `ε` may depend on each other (a common shock). The excess over the tariff is the formula for
an independent factor plus `cov(c², ε²)`. -/
theorem mse_noise_seen_sub (hT : MemLp T 2 P) (hε : MemLp ε 2 P) (hcm : AEStronglyMeasurable c P)
    (hM : ∀ᵐ ω ∂P, |c ω| ≤ M) (hT0 : P[T] = 0) (hind : IndepFun (fun ω => (c ω, ε ω)) T P) :
    P[fun ω => (c ω * (T ω + ε ω) - T ω) ^ 2] - P[fun ω => T ω ^ 2]
      = ((P[fun ω => T ω ^ 2] + P[fun ω => ε ω ^ 2]) * P[fun ω => c ω ^ 2]
          - 2 * P[fun ω => T ω ^ 2] * P[c])
        + (P[fun ω => c ω ^ 2 * ε ω ^ 2] - P[fun ω => c ω ^ 2] * P[fun ω => ε ω ^ 2]) := by
  have hc : MemLp c 2 P := MemLp.of_bound hcm M hM
  have h := mse_split (d := fun ω => c ω - 1) hT hε hcm hM (hc.sub (memLp_const 1)) hT0
    (hind.comp (φ := fun p : ℝ × ℝ => (p.1 * p.2, p.1 - 1)) (ψ := id) (by fun_prop) measurable_id)
  rw [integral_sub_sq hc] at h
  rw [show (fun ω => (c ω * (T ω + ε ω) - T ω) ^ 2)
    = fun ω => (c ω * ε ω + (c ω - 1) * T ω) ^ 2 from funext fun ω => by ring, h]
  ring

/-- **How bad it can be**: with `0 ≤ c ≤ M ≤ 2` the excess is at most `M² Var ε`, whatever the
dependence. -/
theorem mse_noise_seen_sub_le (hT : MemLp T 2 P) (hε : MemLp ε 2 P)
    (hcm : AEStronglyMeasurable c P) (hM : ∀ᵐ ω ∂P, 0 ≤ c ω ∧ c ω ≤ M) (hM2 : M ≤ 2)
    (hT0 : P[T] = 0) (hind : IndepFun (fun ω => (c ω, ε ω)) T P) :
    P[fun ω => (c ω * (T ω + ε ω) - T ω) ^ 2] - P[fun ω => T ω ^ 2]
      ≤ M ^ 2 * P[fun ω => ε ω ^ 2] := by
  have hM' : ∀ᵐ ω ∂P, |c ω| ≤ M := hM.mono fun ω h => by rw [abs_of_nonneg h.1]; exact h.2
  have hc : MemLp c 2 P := MemLp.of_bound hcm M hM'
  rw [mse_noise_seen_sub hT hε hcm hM' hT0 hind]
  have h1 : P[fun ω => c ω ^ 2 * ε ω ^ 2] ≤ M ^ 2 * P[fun ω => ε ω ^ 2] := by
    rw [← integral_const_mul]
    refine integral_mono_ae ?_ (hε.integrable_sq.const_mul _) (hM.mono fun ω h =>
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.1 h.2 2) (sq_nonneg _))
    simpa [mul_pow] using (memLp_mul_of_le hcm hM' hε).integrable_sq
  have h2 : P[fun ω => c ω ^ 2] ≤ 2 * P[c] := by
    rw [← integral_const_mul]
    exact integral_mono_ae hc.integrable_sq ((hc.integrable one_le_two).const_mul 2)
      (hM.mono fun ω h => by simp only; nlinarith [h.1, h.2])
  have h3 : 0 ≤ P[fun ω => T ω ^ 2] := integral_nonneg fun ω => sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left h2 h3]

/-- **Periods left out: the factor sees the level.** The noise `ε` of the periods that are blended is
independent of `(c, T)`, the factor comes from the cohort's other periods too. The excess is the
formula minus `cov(c(2 - c), T²)`. -/
theorem mse_level_seen_sub (hT : MemLp T 2 P) (hε : MemLp ε 2 P) (hcm : AEStronglyMeasurable c P)
    (hM : ∀ᵐ ω ∂P, |c ω| ≤ M) (hε0 : P[ε] = 0) (hind : IndepFun (fun ω => (c ω, T ω)) ε P) :
    P[fun ω => (c ω * (T ω + ε ω) - T ω) ^ 2] - P[fun ω => T ω ^ 2]
      = ((P[fun ω => T ω ^ 2] + P[fun ω => ε ω ^ 2]) * P[fun ω => c ω ^ 2]
          - 2 * P[fun ω => T ω ^ 2] * P[c])
        - (P[fun ω => c ω * (2 - c ω) * T ω ^ 2]
          - P[fun ω => c ω * (2 - c ω)] * P[fun ω => T ω ^ 2]) := by
  have hc : MemLp c 2 P := MemLp.of_bound hcm M hM
  have ic := (hc.integrable one_le_two).const_mul 2
  have hM1 : ∀ᵐ ω ∂P, |c ω - 1| ≤ M + 1 := hM.mono fun ω h =>
    (abs_sub _ _).trans (by simpa using h)
  have h := mse_split (f := fun ω => c ω - 1) (d := c) hε hT (hcm.sub aestronglyMeasurable_const)
    hM1 hc hε0 (hind.comp (φ := fun p : ℝ × ℝ => ((p.1 - 1) * p.2, p.1)) (ψ := id) (by fun_prop)
      measurable_id)
  have i1 : Integrable (fun ω => (c ω - 1) ^ 2 * T ω ^ 2) P := by
    simpa [mul_pow] using
      (memLp_mul_of_le (hcm.sub aestronglyMeasurable_const) hM1 hT).integrable_sq
  have e1 : P[fun ω => c ω * (2 - c ω) * T ω ^ 2]
      = P[fun ω => T ω ^ 2] - P[fun ω => (c ω - 1) ^ 2 * T ω ^ 2] := by
    rw [← integral_sub hT.integrable_sq i1]; congr 1; funext ω; ring
  have e2 : P[fun ω => c ω * (2 - c ω)] = 2 * P[c] - P[fun ω => c ω ^ 2] := by
    rw [← integral_const_mul, ← integral_sub ic hc.integrable_sq]; congr 1; funext ω; ring
  rw [show (fun ω => (c ω * (T ω + ε ω) - T ω) ^ 2)
    = fun ω => ((c ω - 1) * T ω + c ω * ε ω) ^ 2 from funext fun ω => by ring, h, e1, e2]
  ring

end Seen

/-! ### The repair: fit the factor where the shocks cancel -/

omit [IsProbabilityMeasure P] in
/-- **A factor from contrasts free of the shocks is independent again.** `yᵢ = uᵢ + Σₛ Bᵢₛ Cₛ`, own
part `uᵢ` plus loadings on common shocks. The factor is any function of combinations `Hy` of the
other cohorts (`Hₖⱼ = 0`) in which the shocks cancel (`HB = 0`; for one shock shared equally:
differences). If the other cohorts' own parts are independent of cohort `j`'s own part, its level
and the shocks, the factor is independent of `(yⱼ, Tⱼ)`. -/
theorem indepFun_of_contrast {J S K : Type*} [Fintype J] [Fintype S] [Fintype K]
    {u : J → Ω → ℝ} {C : S → Ω → ℝ} {T : Ω → ℝ} (B : Matrix J S ℝ) (H : Matrix K J ℝ) (j : J)
    (hHB : H * B = 0) (hHj : ∀ k, H k j = 0) {g : (K → ℝ) → ℝ} (hg : Measurable g)
    (hind : IndepFun (fun ω (i : {i // i ≠ j}) => u i ω) (fun ω => (u j ω, T ω, fun s => C s ω)) P) :
    IndepFun (fun ω => g (H *ᵥ fun i => u i ω + (B *ᵥ fun s => C s ω) i))
      (fun ω => (u j ω + (B *ᵥ fun s => C s ω) j, T ω)) P := by
  classical
  have e : (fun ω => g (H *ᵥ fun i => u i ω + (B *ᵥ fun s => C s ω) i))
      = (fun x : {i // i ≠ j} → ℝ => g (H *ᵥ fun i => if h : i ≠ j then x ⟨i, h⟩ else 0))
        ∘ fun ω (i : {i // i ≠ j}) => u i ω := by
    funext ω
    have h0 : (fun i => u i ω + (B *ᵥ fun s => C s ω) i)
      = (fun i => u i ω) + B *ᵥ fun s => C s ω := rfl
    have h1 : (H *ᵥ fun i => u i ω + (B *ᵥ fun s => C s ω) i) = H *ᵥ fun i => u i ω := by
      rw [h0, mulVec_add, mulVec_mulVec, hHB, zero_mulVec, add_zero]
    simp only [Function.comp_apply, h1]
    congr 1; funext k
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i = j
    · simp [hi, hHj]
    · simp [hi]
  rw [e]
  have hm : Measurable fun x : {i // i ≠ j} → ℝ =>
      H *ᵥ fun i => if h : i ≠ j then x ⟨i, h⟩ else 0 := by
    refine Measurable.of_eval fun k => Finset.measurable_fun_sum _ fun i _ => ?_
    refine Measurable.const_mul ?_ _
    by_cases hi : i = j
    · simp [hi]
    · simpa [hi] using measurable_pi_apply (⟨i, hi⟩ : {i // i ≠ j})
  refine hind.comp (hg.comp hm)
    (ψ := fun p : ℝ × ℝ × (S → ℝ) => (p.1 + (B *ᵥ p.2.2) j, p.2.1)) ?_
  simp only [mulVec, dotProduct]
  fun_prop

/-! ### The formula can have the wrong sign: two cohorts and one common shock

`ω 0`, `ω 1` are the levels of the two cohorts, `ω 2` the shock both share, all independent:
`yᵢ = ω i + ω 2`. The shock is rare and large, so cohort 2 far from the tariff means a shock year. -/

/-- The law with mass `1 - p` at `0` and `p/2` at `±e`. -/
noncomputable def rareLaw (p e : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - p) • Measure.dirac 0
    + (ENNReal.ofReal (p / 2) • Measure.dirac e + ENNReal.ofReal (p / 2) • Measure.dirac (-e))

lemma rareLaw_prob {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (e : ℝ) :
    IsProbabilityMeasure (rareLaw p e) := by
  constructor
  simp only [rareLaw, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) (by linarith),
    ← ENNReal.ofReal_add (by linarith) (by linarith), ← ENNReal.ofReal_one]
  congr 1; ring

lemma integrable_rareLaw (p e : ℝ) (f : ℝ → ℝ) : Integrable f (rareLaw p e) := by
  have h : ∀ (q x : ℝ), Integrable f (ENNReal.ofReal q • Measure.dirac x) := fun q x =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  exact (h _ _).add_measure ((h _ _).add_measure (h _ _))

lemma integral_rareLaw {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (e : ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂rareLaw p e = (1 - p) * f 0 + p / 2 * (f e + f (-e)) := by
  have h : ∀ (q x : ℝ), Integrable f (ENNReal.ofReal q • Measure.dirac x) := fun q x =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [rareLaw, integral_add_measure (h _ _) ((h _ _).add_measure (h _ _)),
    integral_add_measure (h _ _) (h _ _)]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
  ring

/-- Two levels `±√τ²` and a shock that is `0` with probability `1 - p`. -/
noncomputable def shockWorld (τ2 v p : ℝ) : Measure (Fin 3 → ℝ) :=
  Measure.pi ![rareLaw 1 √τ2, rareLaw 1 √τ2, rareLaw p √(v / p)]

section World

variable {τ2 v p : ℝ} (hτ : 0 < τ2) (hv : 0 < v) (hp : 0 < p) (hp1 : p ≤ 1)

include hp hp1 in
lemma shockWorld_prob (i : Fin 3) : IsProbabilityMeasure
    ((![rareLaw 1 √τ2, rareLaw 1 √τ2, rareLaw p √(v / p)] : Fin 3 → Measure ℝ) i) := by
  fin_cases i
  · exact rareLaw_prob zero_le_one le_rfl _
  · exact rareLaw_prob zero_le_one le_rfl _
  · exact rareLaw_prob hp.le hp1 _

include hτ hp hp1

/-- The world's second moments: independent coordinates, centred, variances `τ²`, `τ²`, `v`. -/
lemma shockWorld_moments : IsProbabilityMeasure (shockWorld τ2 v p) ∧
    iIndepFun (fun (i : Fin 3) (ω : Fin 3 → ℝ) => ω i) (shockWorld τ2 v p) ∧
    (∀ i, MemLp (fun ω : Fin 3 → ℝ => ω i) 2 (shockWorld τ2 v p)) ∧
    (∀ i, ∫ ω, ω i ∂shockWorld τ2 v p = 0) ∧
    ∫ ω, ω 0 ^ 2 ∂shockWorld τ2 v p = τ2 ∧ ∫ ω, ω 1 ^ 2 ∂shockWorld τ2 v p = τ2 ∧
    (∀ f : ℝ → ℝ, Measurable f → ∫ ω, f (ω 2) ∂shockWorld τ2 v p
      = (1 - p) * f 0 + p / 2 * (f √(v / p) + f (-√(v / p)))) ∧
    (∀ᵐ ω ∂shockWorld τ2 v p, (ω 1 = √τ2 ∨ ω 1 = -√τ2)
      ∧ (ω 2 = 0 ∨ ω 2 = √(v / p) ∨ ω 2 = -√(v / p))) := by
  have := shockWorld_prob (τ2 := τ2) (v := v) hp hp1
  have hmp := fun i => measurePreserving_eval
    (![rareLaw 1 √τ2, rareLaw 1 √τ2, rareLaw p √(v / p)] : Fin 3 → Measure ℝ) i
  have hint : ∀ (i : Fin 3) (f : ℝ → ℝ), Measurable f → ∫ ω, f (ω i) ∂shockWorld τ2 v p
      = ∫ x, f x ∂(![rareLaw 1 √τ2, rareLaw 1 √τ2, rareLaw p √(v / p)] : Fin 3 → Measure ℝ) i :=
    fun i f hf => by
      rw [← (hmp i).map_eq, integral_map (measurable_pi_apply i).aemeasurable
        hf.aestronglyMeasurable]; rfl
  refine ⟨by unfold shockWorld; infer_instance, iIndepFun_pi (X := fun _ x => x)
    fun _ => aemeasurable_id, fun i => ?_, fun i => ?_, ?_, ?_, fun f hf => ?_, ?_⟩
  · refine MemLp.comp_measurePreserving (g := fun x : ℝ => x) ?_ (hmp i)
    refine (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 ?_
    fin_cases i <;> exact integrable_rareLaw _ _ _
  · rw [hint i (fun x => x) measurable_id]
    fin_cases i
    · simp [integral_rareLaw zero_le_one le_rfl]
    · simp [integral_rareLaw zero_le_one le_rfl]
    · simp [integral_rareLaw hp.le hp1]
  · rw [hint 0 (fun x => x ^ 2) (by fun_prop)]
    simp [integral_rareLaw zero_le_one le_rfl, Real.sq_sqrt hτ.le]; ring
  · rw [hint 1 (fun x => x ^ 2) (by fun_prop)]
    simp [integral_rareLaw zero_le_one le_rfl, Real.sq_sqrt hτ.le]; ring
  · rw [hint 2 f hf]; exact integral_rareLaw hp.le hp1 _ _
  · have h1 : ∀ᵐ y ∂rareLaw 1 √τ2, y = √τ2 ∨ y = -√τ2 := by simp [rareLaw, ae_add_measure_iff]
    have h2 : ∀ᵐ y ∂rareLaw p √(v / p), y = 0 ∨ y = √(v / p) ∨ y = -√(v / p) := by
      simp only [rareLaw, ae_add_measure_iff]
      refine ⟨Measure.ae_smul_measure ?_ _, Measure.ae_smul_measure ?_ _,
        Measure.ae_smul_measure ?_ _⟩ <;> simp [ae_dirac_eq]
    exact ((hmp 1).quasiMeasurePreserving.ae h1).and ((hmp 2).quasiMeasurePreserving.ae h2)

include hv in
/-- The factor `A` when cohort 2 is further from the tariff than `√τ²`, else `B`: formula and true
excess for cohort 1, when the shock is large (`4τ²p < v`). -/
lemma shockWorld_excess (hbig : 4 * τ2 * p < v) (A B : ℝ) :
    let P := shockWorld τ2 v p
    let c : (Fin 3 → ℝ) → ℝ := fun ω => if √τ2 < |ω 1 + ω 2| then A else B
    (τ2 + v) * P[fun ω => c ω ^ 2] - 2 * τ2 * P[c]
        = (τ2 + v) * (p * A ^ 2 + (1 - p) * B ^ 2) - 2 * τ2 * (p * A + (1 - p) * B) ∧
      P[fun ω => (c ω * (ω 0 + ω 2) - ω 0) ^ 2] - P[fun ω => ω 0 ^ 2]
        = τ2 * (p * A ^ 2 + (1 - p) * B ^ 2) + A ^ 2 * v - 2 * τ2 * (p * A + (1 - p) * B) := by
  intro P c
  obtain ⟨hP, hind, hL, h0, hm0, -, hf, hae⟩ := shockWorld_moments (v := v) hτ hp hp1
  set e := √(v / p) with he
  have he2 : e ^ 2 = v / p := Real.sq_sqrt (div_pos hv hp).le
  have hs := Real.sqrt_pos.2 hτ
  have hse : 2 * √τ2 < e := by
    rw [he]
    refine Real.lt_sqrt_of_sq_lt ?_
    rw [mul_pow, Real.sq_sqrt hτ.le, lt_div_iff₀ hp]; linarith
  have he0 : 0 < e := by linarith
  let h : ℝ → ℝ := fun x => if x = 0 then B else A
  have hh : Measurable h := Measurable.ite (measurableSet_singleton 0) measurable_const
    measurable_const
  have hc : c =ᵐ[P] fun ω => h (ω 2) := by
    filter_upwards [hae] with ω hω
    simp only [c, h]
    rcases hω.2 with h2 | h2 | h2
    · rcases hω.1 with h1 | h1 <;> simp [h1, h2, abs_of_pos hs]
    · rw [ite_eq_left, ite_eq_right (by rw [h2]; exact he0.ne')]
      rw [h2]; refine lt_of_lt_of_le ?_ (le_abs_self _)
      rcases hω.1 with h1 | h1 <;> rw [h1] <;> linarith
    · rw [ite_eq_left, ite_eq_right (by rw [h2]; exact (neg_neg_of_pos he0).ne)]
      rw [h2]; refine lt_of_lt_of_le ?_ (neg_le_abs _)
      rcases hω.1 with h1 | h1 <;> rw [h1] <;> linarith
  have k0 : h 0 = B := ite_eq_left rfl
  have k1 : h e = A := ite_eq_right he0.ne'
  have k2 : h (-e) = A := ite_eq_right (neg_neg_of_pos he0).ne
  have m1 : P[c] = p * A + (1 - p) * B := by
    rw [integral_congr_ae hc, hf h hh, k0, k1, k2]; ring
  have m2 : P[fun ω => c ω ^ 2] = p * A ^ 2 + (1 - p) * B ^ 2 := by
    rw [integral_congr_ae (hc.mono fun ω h' => by simp only [h'] : _ =ᵐ[P] fun ω => h (ω 2) ^ 2),
      hf (fun x => h x ^ 2) (hh.pow_const 2), k0, k1, k2]; ring
  have m3 : P[fun ω => c ω ^ 2 * ω 2 ^ 2] = A ^ 2 * v := by
    rw [integral_congr_ae (hc.mono fun ω h' => by simp only [h'] :
      _ =ᵐ[P] fun ω => h (ω 2) ^ 2 * ω 2 ^ 2),
      hf (fun x => h x ^ 2 * x ^ 2) ((hh.pow_const 2).mul (by fun_prop)), k0, k1, k2, neg_sq, he2]
    field_simp; ring
  have m4 : P[fun ω => ω 2 ^ 2] = v := by
    rw [hf (fun x => x ^ 2) (by fun_prop), neg_sq, he2]; field_simp; ring
  have hcm : Measurable c := Measurable.ite
    (measurableSet_lt measurable_const (by fun_prop)) measurable_const measurable_const
  have key := mse_noise_seen_sub (P := P) (T := fun ω => ω 0) (ε := fun ω => ω 2) (c := c)
    (M := max |A| |B|) (hL 0) (hL 2) hcm.aestronglyMeasurable
    (.of_forall fun ω => by simp only [c]; split_ifs <;> simp) (h0 0)
    ((hind.indepFun_prodMk (fun i => measurable_pi_apply i) 1 2 0 (by decide) (by decide)).comp
      (φ := fun q : ℝ × ℝ => (if √τ2 < |q.1 + q.2| then A else B, q.2)) (ψ := id)
      ((Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) measurable_const
        measurable_const).prodMk measurable_snd) measurable_id)
  refine ⟨by rw [m1, m2], ?_⟩
  rw [key, hm0, m1, m2, m3, m4]
  ring

end World

/-- **A counterexample for every pair of variances: the formula promises a gain, the rule loses.**
Two cohorts `yᵢ = ω i + ω 2` with independent centred levels of variance `τ²` and one common shock
of variance `v`. For every factor `M` below twice the right one (`M(τ² + v) < 2τ²`, the right one
included) there is a law of the shock such that the factor of cohort 1 that is `M` if cohort 2 is
further than `√τ²` from the tariff, else `0`, has a negative excess by the formula and a positive
true excess. -/
theorem exists_shock_lt {τ2 v M : ℝ} (hτ : 0 < τ2) (hv : 0 < v) (hM : 0 < M)
    (hz : M * (τ2 + v) < 2 * τ2) :
    ∃ P : Measure (Fin 3 → ℝ), IsProbabilityMeasure P ∧
      iIndepFun (fun (i : Fin 3) (ω : Fin 3 → ℝ) => ω i) P ∧
      (∀ i, MemLp (fun ω : Fin 3 → ℝ => ω i) 2 P) ∧ (∀ i, ∫ ω, ω i ∂P = 0) ∧
      ∫ ω, ω 0 ^ 2 ∂P = τ2 ∧ ∫ ω, ω 1 ^ 2 ∂P = τ2 ∧ ∫ ω, ω 2 ^ 2 ∂P = v ∧
      let c : (Fin 3 → ℝ) → ℝ := fun ω => if √τ2 < |ω 1 + ω 2| then M else 0
      (τ2 + v) * P[fun ω => c ω ^ 2] - 2 * τ2 * P[c] < 0 ∧
        P[fun ω => ω 0 ^ 2] < P[fun ω => (c ω * (ω 0 + ω 2) - ω 0) ^ 2] := by
  have hd : 0 < 4 * τ2 + v := by linarith
  set m := min M 1
  have hm : 0 < m := lt_min hM one_pos
  have hm1 : m ≤ 1 := min_le_right _ _
  have hmM : m ≤ M := min_le_left _ _
  set p := v * m / (4 * τ2 + v) with hpdef
  have hp : 0 < p := by positivity
  have hpe : p * (4 * τ2 + v) = v * m := by rw [hpdef]; field_simp
  have hvm : v * m ≤ v := by nlinarith
  have hvM : v * m ≤ v * M := by nlinarith
  have hp1 : p ≤ 1 := by rw [hpdef, div_le_one hd]; linarith
  have hpv := mul_pos hp hv
  have hpt := mul_pos hp hτ
  have hbig : 4 * τ2 * p < v := by nlinarith
  obtain ⟨hP, hind, hL, h0, hm0, hm1', hf, -⟩ := shockWorld_moments (v := v) hτ hp hp1
  obtain ⟨e1, e2⟩ := shockWorld_excess hτ hv hp hp1 hbig M 0
  refine ⟨shockWorld τ2 v p, hP, hind, hL, h0, hm0, hm1', ?_, ?_, ?_⟩
  · rw [hf (fun x => x ^ 2) (by fun_prop), neg_sq, Real.sq_sqrt (div_pos hv hp).le]
    field_simp; ring
  · rw [e1]
    have := mul_pos hp hM
    nlinarith [mul_pos this (sub_pos.2 hz)]
  · rw [← sub_pos, e2]
    have h2 : 0 < M * v - 2 * τ2 * p := by nlinarith
    nlinarith [mul_pos hM h2, mul_pos (mul_pos hpt hM) hM]

/-- **…and the other way round: the formula warns of a loss, the rule gains.** The same world; the
factor is `M` when cohort 2 is *close* to the tariff, else `0`, with `M < 2` more than twice the
right factor. -/
theorem exists_shock_gt {τ2 v M : ℝ} (hτ : 0 < τ2) (hv : 0 < v) (hM : 0 < M) (hM2 : M < 2)
    (hz : 2 * τ2 < M * (τ2 + v)) :
    ∃ P : Measure (Fin 3 → ℝ), IsProbabilityMeasure P ∧
      iIndepFun (fun (i : Fin 3) (ω : Fin 3 → ℝ) => ω i) P ∧
      (∀ i, MemLp (fun ω : Fin 3 → ℝ => ω i) 2 P) ∧ (∀ i, ∫ ω, ω i ∂P = 0) ∧
      ∫ ω, ω 0 ^ 2 ∂P = τ2 ∧ ∫ ω, ω 1 ^ 2 ∂P = τ2 ∧ ∫ ω, ω 2 ^ 2 ∂P = v ∧
      let c : (Fin 3 → ℝ) → ℝ := fun ω => if √τ2 < |ω 1 + ω 2| then 0 else M
      0 < (τ2 + v) * P[fun ω => c ω ^ 2] - 2 * τ2 * P[c] ∧
        P[fun ω => (c ω * (ω 0 + ω 2) - ω 0) ^ 2] < P[fun ω => ω 0 ^ 2] := by
  have hd : 0 < 4 * τ2 + v := by linarith
  set p := v / (4 * τ2 + v) with hpdef
  have hp : 0 < p := by positivity
  have hpe : p * (4 * τ2 + v) = v := by rw [hpdef]; field_simp
  have hp1 : p < 1 := by rw [hpdef, div_lt_one hd]; linarith
  have hbig : 4 * τ2 * p < v := by nlinarith [mul_pos hp hv]
  obtain ⟨hP, hind, hL, h0, hm0, hm1', hf, -⟩ := shockWorld_moments (v := v) hτ hp hp1.le
  obtain ⟨e1, e2⟩ := shockWorld_excess hτ hv hp hp1.le hbig 0 M
  have hq := mul_pos (sub_pos.2 hp1) hM
  refine ⟨shockWorld τ2 v p, hP, hind, hL, h0, hm0, hm1', ?_, ?_, ?_⟩
  · rw [hf (fun x => x ^ 2) (by fun_prop), neg_sq, Real.sq_sqrt (div_pos hv hp).le]
    field_simp; ring
  · rw [e1]
    nlinarith [mul_pos hq (sub_pos.2 hz)]
  · rw [← sub_neg, e2]
    nlinarith [mul_pos (mul_pos hq hτ) (sub_pos.2 hM2)]

/-! ### Any number of data values -/

/-- **What holds for every fixed weight vector holds for weights independent of the data.** If
`predMse(C ω) ≤ predMse(a)` for almost every outcome of the weights, then `Cᵀy` is no worse than
`aᵀy`. Moments are raw (`gram`, `crossMom`); centred data give the covariances. -/
theorem mse_lin_le_of_forall {n : Type*} [Fintype n] {y C : n → Ω → ℝ}
    (hy : ∀ i, MemLp (y i) 2 P) (hT : MemLp T 2 P) (hC : ∀ i, MemLp (C i) 2 P)
    (hind : IndepFun (fun ω i => C i ω) (fun ω => (T ω, fun i => y i ω)) P) (a : n → ℝ)
    (h : ∀ᵐ ω ∂P, Core.predMse (Core.gram y P) (Core.crossMom y T P) P[fun ω => T ω ^ 2]
        (fun i => C i ω)
      ≤ Core.predMse (Core.gram y P) (Core.crossMom y T P) P[fun ω => T ω ^ 2] a) :
    P[fun ω => (∑ i, C i ω * y i ω - T ω) ^ 2] ≤ P[fun ω => (∑ i, a i * y i ω - T ω) ^ 2] := by
  have h1 := Core.integral_sq_add_lin_sub (S := 0) hy hT hC MemLp.zero
    (hind.comp (φ := fun x : n → ℝ => ((0 : ℝ), x)) (ψ := id) (by fun_prop) measurable_id)
  have h2 := Core.integral_sq_portLin_sub hy hT a
  simp only [Core.portLin] at h2
  simp only [Pi.zero_apply, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    integral_zero, zero_mul, sum_const_zero, sub_self, mul_zero, add_zero] at h1
  rw [h1, h2]
  have hi : Integrable (fun ω => Core.predMse (Core.gram y P) (Core.crossMom y T P)
      P[fun ω => T ω ^ 2] fun i => C i ω) P := by
    have i1 : Integrable (fun ω => ∑ i, C i ω * ∑ j, Core.gram y P i j * C j ω) P :=
      integrable_finsetSum _ fun i _ => (hC i).integrable_mul
        (memLp_finsetSum _ fun j _ => (hC j).const_mul _)
    have i2 : Integrable (fun ω => ∑ i, C i ω * Core.crossMom y T P i) P :=
      integrable_finsetSum _ fun i _ => ((hC i).integrable one_le_two).mul_const _
    exact (i1.sub (i2.const_mul 2)).add (integrable_const _)
  exact (integral_mono_ae hi (integrable_const _) h).trans_eq (by simp)

end FittedZ
end Credibility
