import Credibility.Price.ShrinkHeavyTails
/-!
# Noise that grows with the level: does a little trust in the own variance pay? (Finding 192) [E]

One cohort, collective mean `m` and level variance `τ²` known, level `m + θ`. When the level multiplies the claim count, the noise variance, third and fourth cumulant all grow in
proportion to it. Two effects then pull in opposite directions on whether to trust the cohort's own variance estimate `s` or a pooled `p`:
a large claim moves the own mean and `s` together (trust `s`), and a high level makes `s` high just when the own mean deserves credibility (do not).
The plugged-in variance is `Ws + (1 − W)p`; `W = 0` is full pooling.

* `tendsto_pullErr_slope`: the slope of the rate's error at `W = 0` is `−(2z²/τ²)(z·E[x²(s − p)] − E[θx(s − p)])`, any joint law with the moments needed.
* `moments_given`: given the level, `E[εs]` is the third cumulant of the own mean's noise and `E[ε²s]` its fourth plus the squared variance; any volumes.
* `slope_proportional`: hence the slope in closed form, any pool, any volumes, two or more years.
* `pull_near_pool`: with the pool exactly right (the average noise variance over the levels) the sign is that of `skewBalance`
  `= m(φ₄ − φ₂φ₃) + Sτ²(φ₃ + φ₂²(1 − G))`, `S` the total volume, `φₖ = E Xᵏ/E X` for claim size `X`, `G = m·Eθ³/τ⁴` the level's skewness.
* `claims_moments`, `skewBalance_pos`: `φ₂² ≤ φ₃` and `φ₂φ₃ ≤ φ₄` for every claim size law, so the balance is positive if the level is no more skewed than a gamma law (`G ≤ 2`) and the positive claim sizes are not all equal.
* `skewBalance_neg_iff`: the balance is negative, so full pooling is locally best, if `G` exceeds `1 + φ₃/φ₂² + m(φ₄ − φ₂φ₃)/(Sτ²φ₂²)`; below that it is not. At equality the slope is zero and
  the sign does not decide: with a gamma level and claims of one size full pooling is the Bayes rate (known), so best of all.

**Local only.** The sign is about small `W`. It does not say how much trust is best, nor whether the own variance alone beats full pooling: in simulated worlds with a positive balance that goes both ways, and
the gain can be tiny (Finding 192; for a fixed larger `W` see `ShrinkLarge` and `ShrinkUndecided`). That Poisson claim counts meet the assumptions is in `Distribution/ShrinkPoisson`; nothing here assumes a law.
-/

open MeasureTheory ProbabilityTheory Finset Filter Topology

namespace Credibility.NoiseMisstated

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### The slope of the rate's error at full pooling -/

section Slope

/-- The rate's squared error with the variance `Ws + (1 − W)p` plugged in; `x` the own mean, `θ` the level, both measured from the collective mean. -/
noncomputable def pullErr (P : Measure Ω) (τ2 p : ℝ) (θ x s : Ω → ℝ) (W : ℝ) : ℝ :=
  ∫ ω, (zOf τ2 (W * s ω + (1 - W) * p) * x ω - θ ω) ^ 2 ∂P

/-- What decides: `z(p)·E[x²(s − p)] − E[θx(s − p)]`. -/
noncomputable def pullGain (P : Measure Ω) (τ2 p : ℝ) (θ x s : Ω → ℝ) : ℝ :=
  zOf τ2 p * ∫ ω, x ω ^ 2 * (s ω - p) ∂P - ∫ ω, θ ω * x ω * (s ω - p) ∂P

variable {τ2 p : ℝ} {θ x s : Ω → ℝ}

/-- **The slope of the error at full pooling**, any joint law of level, own mean and own estimate `s ≥ 0` with the moments needed. No independence is used. -/
theorem tendsto_pullErr_slope (hτ : 0 < τ2) (hp : 0 ≤ p) (hθm : AEStronglyMeasurable θ P) (hxm : AEStronglyMeasurable x P)
    (hsm : AEStronglyMeasurable s P) (hs : ∀ᵐ ω ∂P, 0 ≤ s ω) (hθ : Integrable (fun ω => θ ω ^ 2) P) (hx : Integrable (fun ω => x ω ^ 2) P)
    (hθs : Integrable (fun ω => θ ω ^ 2 * s ω) P) (hxs : Integrable (fun ω => x ω ^ 2 * s ω) P) :
    Tendsto (fun W => (pullErr P τ2 p θ x s W - pullErr P τ2 p θ x s 0) / W) (𝓝[>] 0)
      (𝓝 (-(2 * zOf τ2 p ^ 2 / τ2) * pullGain P τ2 p θ x s)) := by
  set m : ℝ → Ω → ℝ := fun W ω => W * s ω + (1 - W) * p with hm
  have mz : Measurable (zOf τ2) := by unfold zOf; fun_prop
  set g : ℝ → Ω → ℝ := fun W ω => -(zOf τ2 (m W ω) * zOf τ2 p * (s ω - p) / τ2) * (x ω * ((zOf τ2 (m W ω) + zOf τ2 p) * x ω - 2 * θ ω)) with hg
  have hmm : ∀ W, AEStronglyMeasurable (m W) P := fun W => (hsm.const_mul W).add aestronglyMeasurable_const
  have hzm : ∀ W, AEStronglyMeasurable (fun ω => zOf τ2 (m W ω)) P := fun W =>
    (mz.comp_aemeasurable (hmm W).aemeasurable).aestronglyMeasurable
  have hgm : ∀ W, AEStronglyMeasurable (g W) P := fun W =>
    (((((hzm W).mul_const _).mul (hsm.sub aestronglyMeasurable_const)).mul_const τ2⁻¹).neg).mul
      (hxm.mul ((((hzm W).add aestronglyMeasurable_const).mul hxm).sub (hθm.const_mul 2)))
  have hmem : ∀ W ∈ Set.Ioc (0 : ℝ) 1, ∀ ω, 0 ≤ s ω → 0 ≤ m W ω := fun W hW ω h =>
    add_nonneg (mul_nonneg hW.1.le h) (mul_nonneg (by linarith [hW.2]) hp)
  have hIoc : ∀ᶠ W in 𝓝[>] (0 : ℝ), W ∈ Set.Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
  -- a dominating function
  have hbi : Integrable (fun ω => (s ω + p) / τ2 * (3 * x ω ^ 2 + θ ω ^ 2)) P := by
    have := ((hxs.const_mul 3).add hθs).add (((hx.const_mul 3).add hθ).const_mul p)
    refine (this.const_mul τ2⁻¹).congr (.of_forall fun ω => ?_)
    simp only [Pi.add_apply]; field_simp
  have hbd : ∀ W ∈ Set.Ioc (0 : ℝ) 1, ∀ ω, 0 ≤ s ω → ‖g W ω‖ ≤ (s ω + p) / τ2 * (3 * x ω ^ 2 + θ ω ^ 2) := fun W hW ω h => by
    obtain ⟨a0, a1⟩ := zOf_mem hτ (hmem W hW ω h)
    obtain ⟨b0, b1⟩ := zOf_mem hτ hp
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_div, abs_of_pos hτ]
    refine mul_le_mul (div_le_div_of_nonneg_right ?_ hτ.le) ?_ (abs_nonneg _) (by positivity)
    · rw [abs_mul, abs_of_nonneg (mul_nonneg a0 b0)]
      have c1 : zOf τ2 (m W ω) * zOf τ2 p ≤ 1 := by nlinarith
      have c2 : |s ω - p| ≤ s ω + p := by rw [abs_le]; constructor <;> linarith
      nlinarith [abs_nonneg (s ω - p)]
    · set c := zOf τ2 (m W ω) + zOf τ2 p
      have c0 : 0 ≤ c := add_nonneg a0 b0
      have c2 : c ≤ 2 := by simp only [c]; linarith
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (x ω - θ ω), sq_nonneg (x ω + θ ω), mul_nonneg c0 (sq_nonneg (x ω)),
        mul_nonneg (sub_nonneg.2 c2) (sq_nonneg (x ω))]
  -- the difference quotient is the integral of `g`
  have hE0 : ∀ W ∈ Set.Icc (0 : ℝ) 1, Integrable (fun ω => (zOf τ2 (m W ω) * x ω - θ ω) ^ 2) P := fun W hW => by
    refine ((hx.const_mul 2).add (hθ.const_mul 2)).mono' (((hzm W).mul hxm).sub hθm |>.pow 2) ?_
    filter_upwards [hs] with ω h
    have h0 : 0 ≤ m W ω := add_nonneg (mul_nonneg hW.1 h) (mul_nonneg (by linarith [hW.2]) hp)
    obtain ⟨a0, a1⟩ := zOf_mem hτ h0
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have : zOf τ2 (m W ω) ^ 2 ≤ 1 := by nlinarith
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (zOf τ2 (m W ω) * x ω + θ ω), mul_le_mul_of_nonneg_right this (sq_nonneg (x ω))]
  have hq : ∀ W ∈ Set.Ioc (0 : ℝ) 1, (pullErr P τ2 p θ x s W - pullErr P τ2 p θ x s 0) / W = ∫ ω, g W ω ∂P := fun W hW => by
    unfold pullErr
    rw [← integral_sub (hE0 W ⟨hW.1.le, hW.2⟩) (hE0 0 ⟨le_rfl, zero_le_one⟩), ← integral_div]
    refine integral_congr_ae ?_
    filter_upwards [hs] with ω h
    have h1 : τ2 + m W ω ≠ 0 := by have := hmem W hW ω h; positivity
    have h2 : τ2 + p ≠ 0 := by positivity
    have hW0 : W ≠ 0 := hW.1.ne'
    have e0 : m 0 ω = p := by simp [hm]
    have key : zOf τ2 (m W ω) - zOf τ2 p = -(zOf τ2 (m W ω) * zOf τ2 p * (W * (s ω - p)) / τ2) := by
      rw [zOf_sub_zOf h1 h2]; simp only [zOf, hm] at h1 ⊢; field_simp; ring
    change ((zOf τ2 (m W ω) * x ω - θ ω) ^ 2 - (zOf τ2 (m 0 ω) * x ω - θ ω) ^ 2) / W = _
    rw [e0, div_eq_iff hW0]
    calc _ = (zOf τ2 (m W ω) - zOf τ2 p) * (x ω * ((zOf τ2 (m W ω) + zOf τ2 p) * x ω - 2 * θ ω)) := by ring
      _ = _ := by rw [key]; simp only [hg]; ring
  have lim : Tendsto (fun W => ∫ ω, g W ω ∂P) (𝓝[>] 0) (𝓝 (∫ ω, g 0 ω ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall hgm) ?_ hbi ?_
    · filter_upwards [hIoc] with W hW
      filter_upwards [hs] with ω h using hbd W hW ω h
    · refine .of_forall fun ω => ?_
      have c1 : ContinuousAt (fun W => zOf τ2 (m W ω)) 0 := by
        have : τ2 + m 0 ω ≠ 0 := by simp only [hm, zero_mul, sub_zero, one_mul, zero_add]; positivity
        unfold zOf
        exact continuousAt_const.div (by change ContinuousAt (fun W => τ2 + (W * s ω + (1 - W) * p)) 0; fun_prop) this
      have : ContinuousAt (fun W => g W ω) 0 := by simp only [hg]; fun_prop
      exact this.tendsto.mono_left nhdsWithin_le_nhds
  have e : ∫ ω, g 0 ω ∂P = -(2 * zOf τ2 p ^ 2 / τ2) * pullGain P τ2 p θ x s := by
    have i1 : Integrable (fun ω => x ω ^ 2 * (s ω - p)) P :=
      (hxs.sub (hx.mul_const p)).congr (.of_forall fun ω => by simp only [Pi.sub_apply]; ring)
    have i2 : Integrable (fun ω => θ ω * x ω * (s ω - p)) P := by
      refine (((hxs.add hθs).add ((hx.add hθ).mul_const p))).mono' ((hθm.mul hxm).mul (hsm.sub aestronglyMeasurable_const)) ?_
      filter_upwards [hs] with ω h
      rw [Real.norm_eq_abs, abs_mul]
      have c1 : |θ ω * x ω| ≤ x ω ^ 2 + θ ω ^ 2 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x ω - θ ω), sq_nonneg (x ω + θ ω)]
      have c2 : |s ω - p| ≤ s ω + p := by rw [abs_le]; constructor <;> linarith
      refine (mul_le_mul c1 c2 (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
      simp only [Pi.add_apply]; ring
    unfold pullGain
    rw [← integral_const_mul, ← integral_sub (i1.const_mul _) i2, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    have : m 0 ω = p := by simp [hm]
    simp only [hg, this]
    ring
  rw [← e]
  exact lim.congr' (by filter_upwards [hIoc] with W hW using (hq W hW).symm)

/-- **If the gain is positive, every small enough trust in the own estimate beats full pooling; if it is negative, every small enough trust loses.** -/
theorem eventually_pullErr_lt (hτ : 0 < τ2) (hp : 0 ≤ p) {l : ℝ}
    (h : Tendsto (fun W => (pullErr P τ2 p θ x s W - pullErr P τ2 p θ x s 0) / W) (𝓝[>] 0) (𝓝 (-(2 * zOf τ2 p ^ 2 / τ2) * l))) :
    (0 < l → ∀ᶠ W in 𝓝[>] 0, pullErr P τ2 p θ x s W < pullErr P τ2 p θ x s 0) ∧
      (l < 0 → ∀ᶠ W in 𝓝[>] 0, pullErr P τ2 p θ x s 0 < pullErr P τ2 p θ x s W) := by
  have c : 0 < 2 * zOf τ2 p ^ 2 / τ2 := by unfold zOf; positivity
  constructor <;> intro hl
  · filter_upwards [h.eventually_lt_const (by nlinarith : -(2 * zOf τ2 p ^ 2 / τ2) * l < 0), self_mem_nhdsWithin] with W h1 (h2 : 0 < W)
    have := (div_lt_iff₀ h2).1 h1
    linarith
  · filter_upwards [h.eventually_const_lt (by nlinarith : 0 < -(2 * zOf τ2 p ^ 2 / τ2) * l), self_mem_nhdsWithin] with W h1 (h2 : 0 < W)
    have := (lt_div_iff₀ h2).1 h1
    linarith

end Slope

/-! ### One cohort given its level -/

section Given

open Credibility.VcW Credibility.VcKappa Credibility.Cumulants

variable [IsProbabilityMeasure P] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The volume-weighted mean of a cohort's years. -/
noncomputable def volMean (w y : ι → ℝ) : ℝ := ∑ t, w t / (∑ r, w r) * y t
/-- The own estimate of the noise variance of that mean, `σ̂²/Σw`. -/
noncomputable def ownVarMean (w y : ι → ℝ) : ℝ := sigHat w y / ∑ r, w r

omit [DecidableEq ι] in
lemma volMean_level (w ξ : ι → ℝ) (L : ℝ) (hw : ∑ r, w r ≠ 0) : volMean w (fun t => L + ξ t) = L + volMean w ξ := by
  simp only [volMean, mul_add, sum_add_distrib, ← sum_mul, ← sum_div, div_self hw, one_mul]

lemma ownVarMean_level (w ξ : ι → ℝ) (L : ℝ) (hw : ∑ r, w r ≠ 0) : ownVarMean w (fun t => L + ξ t) = ownVarMean w ξ := by
  have h := sigHat_eq w ξ 0 hw
  simp only [zero_add] at h
  unfold ownVarMean; rw [sigHat_eq w ξ L hw, h]

omit [DecidableEq ι] in
lemma ownVarMean_nonneg {w : ι → ℝ} (hw0 : ∀ t, 0 < w t) (hn : 2 ≤ Fintype.card ι) (y : ι → ℝ) : 0 ≤ ownVarMean w y := by
  have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  exact div_nonneg (div_nonneg (sum_nonneg fun t _ => mul_nonneg (hw0 t).le (sq_nonneg _)) (by linarith)) (sum_nonneg fun t _ => (hw0 t).le)

/-- **Moments of one cohort given its level**: independent centred years with variance `q₂/wₜ`, third cumulant `q₃/wₜ²`, fourth `q₄/wₜ³`; `S = Σw`, `ε` the noise of the own mean,
`s` its own variance estimate. `E ε = 0`, `E ε² = E s = q₂/S`, `E εs = q₃/S²`, `E ε²s = q₄/S³ + (q₂/S)²`. -/
theorem moments_given (ξ : ι → Ω → ℝ) (hind : iIndepFun ξ P) (hmeas : ∀ s, Measurable (ξ s)) (hL : ∀ s, MemLp (ξ s) 4 P)
    (h0 : ∀ s, ∫ ω, ξ s ω ∂P = 0) (w : ι → ℝ) (hw0 : ∀ t, w t ≠ 0) (hw : ∑ r, w r ≠ 0) (hn : 2 ≤ Fintype.card ι) (q2 q3 q4 : ℝ)
    (h2 : ∀ s, ∫ ω, ξ s ω * ξ s ω ∂P = q2 / w s)
    (h3 : ∀ s, ∫ ω, ξ s ω * ξ s ω * ξ s ω ∂P = q3 / w s ^ 2)
    (h4 : ∀ s, ∫ ω, ξ s ω * ξ s ω * ξ s ω * ξ s ω ∂P = q4 / w s ^ 3 + 3 * (q2 / w s) ^ 2) :
    MemLp (fun ω => volMean w (fun t => ξ t ω)) 4 P ∧ MemLp (fun ω => ownVarMean w (fun t => ξ t ω)) 2 P ∧
      ∫ ω, volMean w (fun t => ξ t ω) ∂P = 0 ∧ ∫ ω, volMean w (fun t => ξ t ω) ^ 2 ∂P = q2 / ∑ r, w r ∧
      ∫ ω, ownVarMean w (fun t => ξ t ω) ∂P = q2 / ∑ r, w r ∧
      ∫ ω, volMean w (fun t => ξ t ω) * ownVarMean w (fun t => ξ t ω) ∂P = q3 / (∑ r, w r) ^ 2 ∧
      ∫ ω, volMean w (fun t => ξ t ω) ^ 2 * ownVarMean w (fun t => ξ t ω) ∂P = q4 / (∑ r, w r) ^ 3 + (q2 / ∑ r, w r) ^ 2 := by
  set S := ∑ r, w r with hS
  have n0 : (Fintype.card ι : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
    linarith
  have i1 : ∀ t, Integrable (ξ t) P := fun t => (hL t).integrable (by norm_num)
  have i2 : ∀ s t, Integrable (fun ω => ξ s ω * ξ t ω) P := fun s t => integrable_mul2 (hL s) (hL t)
  have i3 : ∀ s t u, Integrable (fun ω => ξ s ω * ξ t ω * ξ u ω) P := fun s t u => integrable_mul3 (hL s) (hL t) (hL u)
  have eB : ∀ ω, sigHat w (fun t => ξ t ω) = ∑ i, ∑ j, sigForm w i j * ξ i ω * ξ j ω := fun ω => by
    have := sigHat_eq w (fun s => ξ s ω) 0 hw
    simpa only [zero_add] using this
  have dB : ∀ t, sigForm w t t = (w t - w t * w t / S) / ((Fintype.card ι : ℝ) - 1) := fun t => by
    have e := sigForm_mul w hw hn t t
    rw [ite_eq_left rfl] at e
    rw [eq_div_iff n0, mul_comm]; exact e
  have hsum1 : ∑ t, (1 - w t / S) = (Fintype.card ι : ℝ) - 1 := by
    rw [sum_sub_distrib, ← sum_div, ← hS, div_self hw]; simp
  have mε : MemLp (fun ω => volMean w (fun t => ξ t ω)) 4 P := memLp_finsetSum _ fun t _ => (hL t).const_mul _
  have ms : MemLp (fun ω => sigHat w (fun t => ξ t ω)) 2 P := by simp only [eB]; exact memLp_quadForm hL (sigForm w)
  have mv : MemLp (fun ω => ownVarMean w (fun t => ξ t ω)) 2 P := by
    simpa only [ownVarMean, div_eq_inv_mul] using ms.const_mul S⁻¹
  have E1 : ∫ ω, volMean w (fun t => ξ t ω) ∂P = 0 := by
    simp only [volMean]
    rw [integral_finsetSum _ fun t _ => (i1 t).const_mul _]
    simp [integral_const_mul, h0]
  have E2 : ∫ ω, volMean w (fun t => ξ t ω) ^ 2 ∂P = q2 / S := by
    have e : ∀ ω, volMean w (fun t => ξ t ω) ^ 2 = ∑ s, ∑ t, w s / S * (w t / S) * (ξ s ω * ξ t ω) := fun ω => by
      rw [volMean, sq, sum_mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    simp only [e]
    rw [integral_finsetSum _ fun s _ => integrable_finsetSum _ fun t _ => (i2 s t).const_mul _]
    simp only [integral_finsetSum _ fun t _ => (i2 _ t).const_mul _, integral_const_mul,
      integral_mul2_indep ξ hind hmeas h0 (fun s => q2 / w s) h2, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
    have : ∀ s, w s / S * (w s / S) * (q2 / w s) = q2 / S ^ 2 * w s := fun s => by have := hw0 s; field_simp
    simp only [this, ← mul_sum]; rw [← hS]; field_simp
  have E3 : ∫ ω, sigHat w (fun t => ξ t ω) ∂P = q2 := by
    have := integral_sigHat ξ hind hmeas hL h0 (fun s => q2 / w s) h2 (fun _ => 0) w hw
    simp only [zero_add] at this
    rw [this]
    have : ∀ s, sigForm w s s * (q2 / w s) = q2 / ((Fintype.card ι : ℝ) - 1) * (1 - w s / S) := fun s => by
      have := hw0 s; rw [dB]; field_simp
    simp only [this, ← mul_sum]; rw [hsum1]; field_simp
  have E4 : ∫ ω, volMean w (fun t => ξ t ω) * sigHat w (fun t => ξ t ω) ∂P = q3 / S := by
    have e : ∀ ω, volMean w (fun t => ξ t ω) * sigHat w (fun t => ξ t ω)
        = ∑ s, ∑ i, ∑ j, w s / S * sigForm w i j * (ξ s ω * ξ i ω * ξ j ω) := fun ω => by
      rw [eB, volMean, sum_mul]
      refine sum_congr rfl fun s _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    simp only [e]
    rw [integral_finsetSum _ fun s _ => integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (i3 s i j).const_mul _]
    simp only [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (i3 _ i j).const_mul _,
      integral_finsetSum _ fun j _ => (i3 _ _ j).const_mul _, integral_const_mul,
      integral_mul3_indep ξ hind hmeas h0 (fun s => q3 / w s ^ 2) h3]
    have r : ∀ s, ∑ i, ∑ j, w s / S * sigForm w i j * (if s = i ∧ i = j then q3 / w s ^ 2 else 0) = q3 / S / ((Fintype.card ι : ℝ) - 1) * (1 - w s / S) := fun s => by
      have a : ∀ i j, w s / S * sigForm w i j * (if s = i ∧ i = j then q3 / w s ^ 2 else 0)
          = if s = i then (if i = j then w s / S * sigForm w i j * (q3 / w s ^ 2) else 0) else 0 := fun i j => by
        split_ifs <;> simp_all
      simp only [a, sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ite_true]
      have := hw0 s; rw [dB]; field_simp
    simp only [r, ← mul_sum]; rw [hsum1]; field_simp
  have E5 : ∫ ω, volMean w (fun t => ξ t ω) ^ 2 * sigHat w (fun t => ξ t ω) ∂P = q4 / S ^ 2 + q2 / S * q2 := by
    have c := covariance_mean_sq_sigHat ξ hind hmeas hL h0 w hw0 hw hn q2 q4 h2 h4 (fun _ => 0)
    simp only [zero_add] at c
    have m2 : MemLp (fun ω => volMean w (fun t => ξ t ω) ^ 2) 2 P := by
      have := ENNReal.holderTriple_four_four_two
      simp only [sq]; exact mε.mul mε (p := 4) (q := 4) (r := 2)
    have d := covariance_eq_sub m2 ms
    have c' : covariance (fun ω => volMean w (fun t => ξ t ω) ^ 2) (fun ω => sigHat w (fun t => ξ t ω)) P = q4 / S ^ 2 := c
    rw [c', E2, E3] at d
    simp only [Pi.mul_apply] at d
    linarith
  refine ⟨mε, mv, E1, E2, ?_, ?_, ?_⟩
  · simp only [ownVarMean]; rw [← hS, integral_div, E3]
  · simp only [ownVarMean, ← mul_div_assoc]; rw [← hS, integral_div, E4]; field_simp
  · simp only [ownVarMean, ← mul_div_assoc]; rw [← hS, integral_div, E5]; field_simp

end Given

/-! ### Noise proportional to the level -/

section Proportional

open Credibility.VcW

variable {β : Type*} [MeasurableSpace β] {ι : Type*} [Fintype ι]

/-- **A cohort whose claims grow with its level.** The level is `m + θ`, `θ ~ μ` with mean zero, variance `τ²` and third moment `γ`; given it, the years' noise `ξₜ` is independent
and centred with variance `(m + θ)φ₂/wₜ`, third cumulant `(m + θ)φ₃/wₜ²` and fourth `(m + θ)φ₄/wₜ³`. So it is when the level multiplies a Poisson claim count and claim
sizes have the law of `X`, with `φₖ = E Xᵏ/E X` (`Distribution/ShrinkPoisson`); no law is assumed here. -/
structure ProportionalNoise (μ : Measure ℝ) (κ : Kernel ℝ β) (ξ : ι → ℝ → β → ℝ) (w : ι → ℝ) (m τ2 γ φ2 φ3 φ4 : ℝ) : Prop where
  meas : ∀ t, Measurable fun q : ℝ × β => ξ t q.1 q.2
  level : MemLp id 3 μ
  level1 : ∫ θ, θ ∂μ = 0
  level2 : ∫ θ, θ ^ 2 ∂μ = τ2
  level3 : ∫ θ, θ ^ 3 ∂μ = γ
  indep : ∀ᵐ θ ∂μ, iIndepFun (fun t => ξ t θ) (κ θ)
  memLp : ∀ᵐ θ ∂μ, ∀ t, MemLp (ξ t θ) 4 (κ θ)
  mean : ∀ᵐ θ ∂μ, ∀ t, ∫ b, ξ t θ b ∂κ θ = 0
  second : ∀ᵐ θ ∂μ, ∀ t, ∫ b, ξ t θ b * ξ t θ b ∂κ θ = (m + θ) * φ2 / w t
  third : ∀ᵐ θ ∂μ, ∀ t, ∫ b, ξ t θ b * ξ t θ b * ξ t θ b ∂κ θ = (m + θ) * φ3 / w t ^ 2
  fourth : ∀ᵐ θ ∂μ, ∀ t, ∫ b, ξ t θ b * ξ t θ b * ξ t θ b * ξ t θ b ∂κ θ = (m + θ) * φ4 / w t ^ 3 + 3 * ((m + θ) * φ2 / w t) ^ 2

/-- A cohort's level and data: the level's deviation `q.1` and the claims `q.2`; year `t` has the ratio `m + θ + ξₜ`. -/
def ratios (ξ : ι → ℝ → β → ℝ) (m : ℝ) (q : ℝ × β) (t : ι) : ℝ := m + q.1 + ξ t q.1 q.2

/-- Integrate over the claims first, for a function that is not negative. -/
lemma integral_compProd_of_nonneg {μ : Measure ℝ} [IsProbabilityMeasure μ] {κ : Kernel ℝ β} [IsMarkovKernel κ] {f : ℝ × β → ℝ} {g : ℝ → ℝ} (hf : Measurable f) (h0 : ∀ q, 0 ≤ f q)
    (hi : ∀ᵐ θ ∂μ, Integrable (fun b => f (θ, b)) (κ θ)) (he : ∀ᵐ θ ∂μ, ∫ b, f (θ, b) ∂κ θ = g θ) (hg : Integrable g μ) :
    Integrable f (μ ⊗ₘ κ) ∧ ∫ q, f q ∂(μ ⊗ₘ κ) = ∫ θ, g θ ∂μ := by
  have i : Integrable f (μ ⊗ₘ κ) := by
    rw [Measure.integrable_compProd_iff hf.aestronglyMeasurable]
    refine ⟨hi, hg.congr ?_⟩
    filter_upwards [he] with θ h
    simp only [Real.norm_eq_abs, abs_of_nonneg (h0 _), h]
  exact ⟨i, by rw [Measure.integral_compProd i]; exact integral_congr_ae he⟩

/-- Moments of the level up to the third. -/
lemma integral_level_poly {μ : Measure ℝ} [IsProbabilityMeasure μ] {τ2 γ : ℝ} (hL : MemLp id 3 μ) (h1 : ∫ θ, θ ∂μ = 0) (h2 : ∫ θ, θ ^ 2 ∂μ = τ2) (h3 : ∫ θ, θ ^ 3 ∂μ = γ) (a b c d : ℝ) :
    Integrable (fun θ : ℝ => a + b * θ + c * θ ^ 2 + d * θ ^ 3) μ ∧ ∫ θ : ℝ, a + b * θ + c * θ ^ 2 + d * θ ^ 3 ∂μ = a + c * τ2 + d * γ := by
  have i1 : Integrable (fun θ : ℝ => θ) μ := hL.integrable (by norm_num)
  have i2 : Integrable (fun θ : ℝ => θ ^ 2) μ := (hL.mono_exponent (by norm_num : (2 : ENNReal) ≤ 3)).integrable_sq
  have i3 : Integrable (fun θ : ℝ => θ ^ 3) μ := by
    have := hL.integrable_norm_pow (p := 3) (by norm_num)
    exact this.mono' (by fun_prop) (.of_forall fun θ => by simp)
  have j1 := (integrable_const (μ := μ) a).add (i1.const_mul b)
  have j2 := j1.add (i2.const_mul c)
  refine ⟨j2.add (i3.const_mul d), ?_⟩
  rw [integral_add (by exact j2) (i3.const_mul d), integral_add (by exact j1) (i2.const_mul c), integral_add (integrable_const a) (i1.const_mul b)]
  rw [integral_const_mul b fun θ : ℝ => θ, integral_const_mul, integral_const_mul, h1, h2, h3]
  simp only [integral_const, probReal_univ, one_smul]
  ring

variable [DecidableEq ι] {μ : Measure ℝ} [IsProbabilityMeasure μ] {κ : Kernel ℝ β} [IsMarkovKernel κ] {ξ : ι → ℝ → β → ℝ} {w : ι → ℝ} {m τ2 γ φ2 φ3 φ4 p : ℝ}

/-- **What decides at full pooling, in the skewness of the level and of the claims.** `S = Σw`. Any pool `p`. -/
theorem slope_proportional (h : ProportionalNoise μ κ ξ w m τ2 γ φ2 φ3 φ4) (hw0 : ∀ t, 0 < w t) (hn : 2 ≤ Fintype.card ι) (hτ : 0 < τ2) (hp : 0 ≤ p) :
    let e := pullErr (μ ⊗ₘ κ) τ2 p Prod.fst (fun q => volMean w (ratios ξ m q) - m) (fun q => ownVarMean w (ratios ξ m q))
    let S := ∑ t, w t
    Tendsto (fun W => (e W - e 0) / W) (𝓝[>] 0) (𝓝 (-(2 * zOf τ2 p ^ 2 / τ2)
      * ((τ2 * m * φ4 / S ^ 3 + τ2 ^ 2 * φ2 ^ 2 / S ^ 2 + (τ2 - p) * τ2 * φ3 / S ^ 2 - p * φ2 * γ / S + τ2 * (m * φ2 / S - p) ^ 2) / (τ2 + p)))) := by
  intro e S
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hS : 0 < S := sum_pos (fun t _ => hw0 t) univ_nonempty
  set P := μ ⊗ₘ κ with hP
  set ε : ℝ × β → ℝ := fun q => volMean w (fun t => ξ t q.1 q.2) with hε
  set s : ℝ × β → ℝ := fun q => ownVarMean w (fun t => ξ t q.1 q.2) with hs
  have ex : (fun q : ℝ × β => volMean w (ratios ξ m q) - m) = fun q => q.1 + ε q := by
    funext q; change volMean w (fun t => (m + q.1) + ξ t q.1 q.2) - m = _
    rw [volMean_level w _ _ hS.ne']; ring
  have es : (fun q : ℝ × β => ownVarMean w (ratios ξ m q)) = s := by
    funext q; exact ownVarMean_level w _ _ hS.ne'
  have he : e = pullErr P τ2 p Prod.fst (fun q => q.1 + ε q) s := by simp only [e, ex, es, hP]
  have mξ := h.meas
  have mε : Measurable ε := by simp only [hε, volMean]; fun_prop
  have ms : Measurable s := by
    have : ∀ q, s q = (∑ i, ∑ j, sigForm w i j * ξ i q.1 q.2 * ξ j q.1 q.2) / S := fun q => by
      have := sigHat_eq w (fun t => ξ t q.1 q.2) 0 hS.ne'
      simp only [zero_add] at this
      simp only [hs, ownVarMean, this, S]
    rw [funext this]; fun_prop
  have s0 : ∀ q, 0 ≤ s q := fun q => ownVarMean_nonneg hw0 hn _
  -- given the level
  have G : ∀ᵐ θ ∂μ, MemLp (fun b => ε (θ, b)) 4 (κ θ) ∧ MemLp (fun b => s (θ, b)) 2 (κ θ) ∧ ∫ b, ε (θ, b) ∂κ θ = 0 ∧ ∫ b, ε (θ, b) ^ 2 ∂κ θ = (m + θ) * φ2 / S ∧
      ∫ b, s (θ, b) ∂κ θ = (m + θ) * φ2 / S ∧ ∫ b, ε (θ, b) * s (θ, b) ∂κ θ = (m + θ) * φ3 / S ^ 2 ∧
      ∫ b, ε (θ, b) ^ 2 * s (θ, b) ∂κ θ = (m + θ) * φ4 / S ^ 3 + ((m + θ) * φ2 / S) ^ 2 := by
    filter_upwards [h.indep, h.memLp, h.mean, h.second, h.third, h.fourth] with θ a1 a2 a3 a4 a5 a6
    exact moments_given (P := κ θ) (fun t => ξ t θ) a1 (fun t => (mξ t).comp measurable_prodMk_left) a2 a3 w (fun t => (hw0 t).ne') hS.ne' hn _ _ _ a4 a5 a6
  have I : ∀ᵐ θ ∂μ, Integrable (fun b => ε (θ, b)) (κ θ) ∧ Integrable (fun b => ε (θ, b) ^ 2) (κ θ) ∧ Integrable (fun b => s (θ, b)) (κ θ) ∧
      Integrable (fun b => ε (θ, b) * s (θ, b)) (κ θ) ∧ Integrable (fun b => ε (θ, b) ^ 2 * s (θ, b)) (κ θ) := by
    filter_upwards [G] with θ ⟨g1, g2, _⟩
    have g3 : MemLp (fun b => ε (θ, b)) 2 (κ θ) := g1.mono_exponent (by norm_num)
    have g4 : MemLp (fun b => ε (θ, b) ^ 2) 2 (κ θ) := by
      have := ENNReal.holderTriple_four_four_two
      simp only [sq]; exact g1.mul g1 (p := 4) (q := 4) (r := 2)
    exact ⟨g1.integrable (by norm_num), g3.integrable_sq, g2.integrable (by norm_num), g3.integrable_mul g2, g4.integrable_mul g2⟩
  have L := fun a b c d => integral_level_poly h.level h.level1 h.level2 h.level3 a b c d
  -- the four squares
  obtain ⟨A1, B1⟩ := integral_compProd_of_nonneg (μ := μ) (κ := κ) (f := fun q => q.1 ^ 2) (g := fun θ => 0 + 0 * θ + 1 * θ ^ 2 + 0 * θ ^ 3) (by fun_prop) (fun q => sq_nonneg _)
    (.of_forall fun θ => integrable_const _) (.of_forall fun θ => by simp) (L 0 0 1 0).1
  obtain ⟨A2, B2⟩ := integral_compProd_of_nonneg (μ := μ) (κ := κ) (f := fun q => (q.1 + ε q) ^ 2) (g := fun θ => m * φ2 / S + φ2 / S * θ + 1 * θ ^ 2 + 0 * θ ^ 3)
    (by fun_prop) (fun q => sq_nonneg _)
    (by filter_upwards [I] with θ ⟨i1, i2, _⟩
        exact (((integrable_const (θ ^ 2)).add (i1.const_mul (2 * θ))).add i2).congr (.of_forall fun b => by simp only [Pi.add_apply]; ring))
    (by filter_upwards [I, G] with θ ⟨i1, i2, _⟩ ⟨_, _, g3, g4, _⟩
        have : ∀ b, (θ + ε (θ, b)) ^ 2 = θ ^ 2 + 2 * θ * ε (θ, b) + ε (θ, b) ^ 2 := fun b => by ring
        simp only [this]
        rw [integral_add (by exact (integrable_const _).add (i1.const_mul _)) i2, integral_add (integrable_const _) (i1.const_mul _), integral_const_mul, g3, g4]
        simp only [integral_const, probReal_univ, one_smul]; ring) (L _ _ _ _).1
  obtain ⟨A3, B3⟩ := integral_compProd_of_nonneg (μ := μ) (κ := κ) (f := fun q => q.1 ^ 2 * s q) (g := fun θ => 0 + 0 * θ + m * φ2 / S * θ ^ 2 + φ2 / S * θ ^ 3) (by fun_prop)
    (fun q => mul_nonneg (sq_nonneg _) (s0 q))
    (by filter_upwards [I] with θ ⟨_, _, i3, _⟩ using i3.const_mul _)
    (by filter_upwards [G] with θ ⟨_, _, _, _, g5, _⟩
        simp only [integral_const_mul]; rw [g5]; ring) (L _ _ _ _).1
  obtain ⟨A4, B4⟩ := integral_compProd_of_nonneg (μ := μ) (κ := κ) (f := fun q => (q.1 + ε q) ^ 2 * s q)
    (g := fun θ => (m * φ4 / S ^ 3 + m ^ 2 * φ2 ^ 2 / S ^ 2) + (φ4 / S ^ 3 + 2 * m * φ2 ^ 2 / S ^ 2 + 2 * m * φ3 / S ^ 2) * θ
      + (m * φ2 / S + 2 * φ3 / S ^ 2 + φ2 ^ 2 / S ^ 2) * θ ^ 2 + φ2 / S * θ ^ 3) (by fun_prop)
    (fun q => mul_nonneg (sq_nonneg _) (s0 q))
    (by filter_upwards [I] with θ ⟨_, _, i3, i4, i5⟩
        exact (((i3.const_mul (θ ^ 2)).add (i4.const_mul (2 * θ))).add i5).congr (.of_forall fun b => by simp only [Pi.add_apply]; ring))
    (by filter_upwards [I, G] with θ ⟨_, _, i3, i4, i5⟩ ⟨_, _, _, _, g5, g6, g7⟩
        have : ∀ b, (θ + ε (θ, b)) ^ 2 * s (θ, b) = θ ^ 2 * s (θ, b) + 2 * θ * (ε (θ, b) * s (θ, b)) + ε (θ, b) ^ 2 * s (θ, b) := fun b => by ring
        simp only [this]
        rw [integral_add (by exact (i3.const_mul _).add (i4.const_mul _)) i5, integral_add (i3.const_mul _) (i4.const_mul _), integral_const_mul, integral_const_mul, g5, g6, g7]
        ring) (L _ _ _ _).1
  rw [← hP] at A1 A2 A3 A4 B1 B2 B3 B4
  -- the cross terms
  have dom : ∀ q : ℝ × β, |q.1 * (q.1 + ε q)| ≤ (q.1 + ε q) ^ 2 + q.1 ^ 2 := fun q => by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (q.1 + (q.1 + ε q)), sq_nonneg (q.1 - (q.1 + ε q))]
  have C1 : Integrable (fun q : ℝ × β => q.1 * (q.1 + ε q)) P := (A2.add A1).mono' (by fun_prop) (.of_forall dom)
  have C2 : Integrable (fun q : ℝ × β => q.1 * (q.1 + ε q) * s q) P := (A4.add A3).mono' (by fun_prop) (.of_forall fun q => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (s0 q)]
    simpa only [Pi.add_apply, add_mul] using mul_le_mul_of_nonneg_right (dom q) (s0 q))
  have D1 : ∫ q, q.1 * (q.1 + ε q) ∂P = τ2 := by
    rw [hP, Measure.integral_compProd C1]
    have : (fun θ => ∫ b, θ * (θ + ε (θ, b)) ∂κ θ) =ᵐ[μ] fun θ => 0 + 0 * θ + 1 * θ ^ 2 + 0 * θ ^ 3 := by
      filter_upwards [I, G] with θ ⟨i1, _⟩ ⟨_, _, g3, _⟩
      rw [integral_const_mul, integral_add (integrable_const _) i1, g3]
      simp only [integral_const, probReal_univ, one_smul]; ring
    rw [integral_congr_ae this, (L _ _ _ _).2]; ring
  have D2 : ∫ q, q.1 * (q.1 + ε q) * s q ∂P = (m * φ2 / S + φ3 / S ^ 2) * τ2 + φ2 / S * γ := by
    rw [hP, Measure.integral_compProd C2]
    have : (fun θ => ∫ b, θ * (θ + ε (θ, b)) * s (θ, b) ∂κ θ) =ᵐ[μ] fun θ => 0 + m * φ3 / S ^ 2 * θ + (m * φ2 / S + φ3 / S ^ 2) * θ ^ 2 + φ2 / S * θ ^ 3 := by
      filter_upwards [I, G] with θ ⟨_, _, i3, i4, _⟩ ⟨_, _, _, _, g5, g6, _⟩
      have : ∀ b, θ * (θ + ε (θ, b)) * s (θ, b) = θ ^ 2 * s (θ, b) + θ * (ε (θ, b) * s (θ, b)) := fun b => by ring
      simp only [this]
      rw [integral_add (i3.const_mul _) (i4.const_mul _), integral_const_mul, integral_const_mul, g5, g6]; ring
    rw [integral_congr_ae this, (L _ _ _ _).2]; ring
  have key : pullGain P τ2 p Prod.fst (fun q => q.1 + ε q) s
      = (τ2 * m * φ4 / S ^ 3 + τ2 ^ 2 * φ2 ^ 2 / S ^ 2 + (τ2 - p) * τ2 * φ3 / S ^ 2 - p * φ2 * γ / S + τ2 * (m * φ2 / S - p) ^ 2) / (τ2 + p) := by
    unfold pullGain
    have e1 : ∀ q : ℝ × β, (q.1 + ε q) ^ 2 * (s q - p) = (q.1 + ε q) ^ 2 * s q - (q.1 + ε q) ^ 2 * p := fun q => by ring
    have e2 : ∀ q : ℝ × β, q.1 * (q.1 + ε q) * (s q - p) = q.1 * (q.1 + ε q) * s q - q.1 * (q.1 + ε q) * p := fun q => by ring
    simp only [e1, e2]
    rw [integral_sub A4 (A2.mul_const p), integral_sub C2 (C1.mul_const p), integral_mul_const, integral_mul_const, B4, B2, D1, D2, (L _ _ _ _).2, (L _ _ _ _).2]
    have : τ2 + p ≠ 0 := by positivity
    unfold zOf; field_simp; ring
  rw [he, ← key]
  exact tendsto_pullErr_slope hτ hp measurable_fst.aestronglyMeasurable (by fun_prop) (by fun_prop) (.of_forall s0) A1 A2 A3 A4

/-- **What wins when the pool is exactly right.** `G` is the level's third moment over that of a gamma law of the same mean and variance, times two: `γ = Gτ⁴/m` (2 for a gamma level, `3 + τ²/m²` for a lognormal one).
The first term is the claims' own skewness and tail, never negative; the second turns negative only if `G > 1 + φ₃/φ₂²`. -/
def skewBalance (m S τ2 G φ2 φ3 φ4 : ℝ) : ℝ := m * (φ4 - φ2 * φ3) + S * τ2 * (φ3 + φ2 ^ 2 * (1 - G))

/-- **Which effect wins, pool exactly right**: a little trust in the own variance lowers the rate's error if `skewBalance > 0` and raises it if `skewBalance < 0`. Local: it says nothing about how much trust is best. -/
theorem pull_near_pool {G : ℝ} (h : ProportionalNoise μ κ ξ w m τ2 γ φ2 φ3 φ4) (hw0 : ∀ t, 0 < w t) (hn : 2 ≤ Fintype.card ι) (hτ : 0 < τ2)
    (hm : 0 < m) (hφ : 0 ≤ φ2) (hG : γ = G * τ2 ^ 2 / m) :
    let e := pullErr (μ ⊗ₘ κ) τ2 (m * φ2 / ∑ t, w t) Prod.fst (fun q => volMean w (ratios ξ m q) - m) (fun q => ownVarMean w (ratios ξ m q))
    (0 < skewBalance m (∑ t, w t) τ2 G φ2 φ3 φ4 → ∀ᶠ W in 𝓝[>] 0, e W < e 0) ∧
      (skewBalance m (∑ t, w t) τ2 G φ2 φ3 φ4 < 0 → ∀ᶠ W in 𝓝[>] 0, e 0 < e W) := by
  intro e
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hS : 0 < ∑ t, w t := sum_pos (fun t _ => hw0 t) univ_nonempty
  have hp : 0 ≤ m * φ2 / ∑ t, w t := by positivity
  have T := slope_proportional h hw0 hn hτ hp
  dsimp only at T
  set S := ∑ t, w t
  have hs : (τ2 * m * φ4 / S ^ 3 + τ2 ^ 2 * φ2 ^ 2 / S ^ 2 + (τ2 - m * φ2 / S) * τ2 * φ3 / S ^ 2 - m * φ2 / S * φ2 * γ / S + τ2 * (m * φ2 / S - m * φ2 / S) ^ 2) / (τ2 + m * φ2 / S)
      = τ2 / (S ^ 3 * (τ2 + m * φ2 / S)) * skewBalance m S τ2 G φ2 φ3 φ4 := by
    have : τ2 + m * φ2 / S ≠ 0 := by positivity
    rw [hG, skewBalance, div_eq_iff this]; field_simp; ring
  rw [hs] at T
  have c : 0 < τ2 / (S ^ 3 * (τ2 + m * φ2 / S)) := by positivity
  obtain ⟨u1, u2⟩ := eventually_pullErr_lt hτ hp T
  exact ⟨fun hb => u1 (mul_pos c hb), fun hb => u2 (mul_neg_of_pos_of_neg c hb)⟩

end Proportional

/-! ### The claims' side never argues for full pooling -/

section Claims

/-- **For any law of claim sizes**, `φₖ = ∫ xᵏ dν` with `∫ x dν = 1` (`ν` the claim sizes' law over its mean): `φ₂² ≤ φ₃` and `φ₂φ₃ ≤ φ₄`, with equality for claims of one size. -/
theorem claims_moments {ν : Measure ℝ} (h0 : ∀ᵐ x ∂ν, 0 ≤ x) (i1 : Integrable (fun x : ℝ => x) ν) (i2 : Integrable (fun x : ℝ => x ^ 2) ν)
    (i3 : Integrable (fun x : ℝ => x ^ 3) ν) (i4 : Integrable (fun x : ℝ => x ^ 4) ν) (h1 : ∫ x, x ∂ν = 1) :
    (∫ x, x ^ 2 ∂ν) ^ 2 ≤ ∫ x, x ^ 3 ∂ν ∧ (∫ x, x ^ 2 ∂ν) * ∫ x, x ^ 3 ∂ν ≤ ∫ x, x ^ 4 ∂ν := by
  set a := ∫ x, x ^ 2 ∂ν with ha
  have a0 : 0 ≤ a := integral_nonneg fun x => sq_nonneg x
  have e1 : ∫ x, x * (x - a) ^ 2 ∂ν = ∫ x, x ^ 3 ∂ν - a ^ 2 := by
    have : ∀ x : ℝ, x * (x - a) ^ 2 = x ^ 3 - 2 * a * x ^ 2 + a ^ 2 * x := fun x => by ring
    simp only [this]
    rw [integral_add (by exact i3.sub (i2.const_mul _)) (i1.const_mul _), integral_sub i3 (i2.const_mul _), integral_const_mul, integral_const_mul (a ^ 2) fun x : ℝ => x, h1, ← ha]
    ring
  have e2 : ∫ x, x * (x - a) ^ 2 * (x + a) ∂ν = ∫ x, x ^ 4 ∂ν - a * ∫ x, x ^ 3 ∂ν := by
    have : ∀ x : ℝ, x * (x - a) ^ 2 * (x + a) = x ^ 4 - a * x ^ 3 - a ^ 2 * x ^ 2 + a ^ 3 * x := fun x => by ring
    simp only [this]
    rw [integral_add (by exact (i4.sub (i3.const_mul _)).sub (i2.const_mul _)) (i1.const_mul _), integral_sub (by exact i4.sub (i3.const_mul _)) (i2.const_mul _),
      integral_sub i4 (i3.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul (a ^ 3) fun x : ℝ => x, h1, ← ha]
    ring
  have p1 : 0 ≤ ∫ x, x * (x - a) ^ 2 ∂ν := integral_nonneg_of_ae (h0.mono fun x h => mul_nonneg h (sq_nonneg _))
  have p2 : 0 ≤ ∫ x, x * (x - a) ^ 2 * (x + a) ∂ν := integral_nonneg_of_ae (h0.mono fun x h => mul_nonneg (mul_nonneg h (sq_nonneg _)) (add_nonneg h a0))
  constructor <;> linarith

variable {m S τ2 G φ2 φ3 φ4 : ℝ}

/-- **With a level no more skewed than a gamma law (`G ≤ 2`), some trust in the own variance always pays**, for positive claim sizes that are not all equal (`φ₂² < φ₃`). -/
theorem skewBalance_pos (hm : 0 < m) (hS : 0 < S) (hτ : 0 < τ2) (h23 : φ2 ^ 2 < φ3) (h4 : φ2 * φ3 ≤ φ4) (hG : G ≤ 2) : 0 < skewBalance m S τ2 G φ2 φ3 φ4 := by
  have a : 0 < φ3 + φ2 ^ 2 * (1 - G) := by nlinarith [sq_nonneg φ2]
  have b := mul_nonneg hm.le (sub_nonneg.2 h4)
  have c := mul_pos (mul_pos hS hτ) a
  unfold skewBalance; linarith

/-- With claims of one size (`φₖ = 1`) only the level counts: the balance is `Sτ²(2 − G)`, so full pooling is locally best for every level more skewed than a gamma law, and for a gamma level the slope is zero. -/
theorem skewBalance_one_size : skewBalance m S τ2 G 1 1 1 = S * τ2 * (2 - G) := by unfold skewBalance; ring

/-- **The border for a skewed level**: the balance is negative iff the level's skewness exceeds a bound that falls to `1 + φ₃/φ₂²` as the cohort grows. -/
theorem skewBalance_neg_iff (hS : 0 < S) (hτ : 0 < τ2) (hφ : 0 < φ2) :
    skewBalance m S τ2 G φ2 φ3 φ4 < 0 ↔ 1 + φ3 / φ2 ^ 2 + m * (φ4 - φ2 * φ3) / (S * τ2 * φ2 ^ 2) < G := by
  have e : 1 + φ3 / φ2 ^ 2 + m * (φ4 - φ2 * φ3) / (S * τ2 * φ2 ^ 2) - G = skewBalance m S τ2 G φ2 φ3 φ4 / (S * τ2 * φ2 ^ 2) := by
    unfold skewBalance; field_simp; ring
  have c : 0 < S * τ2 * φ2 ^ 2 := by positivity
  rw [← sub_neg (b := G), e]
  exact ⟨fun h => div_neg_of_neg_of_pos h c, fun h => by by_contra k; exact absurd h (not_lt.2 (div_nonneg (not_lt.1 k) c.le))⟩

end Claims

end Credibility.NoiseMisstated
