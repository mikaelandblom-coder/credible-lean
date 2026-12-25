import Credibility.Price.ShrinkProportional
import Credibility.HigherMoments.VcKappa
import Credibility.Selection.ChooseOrAverage
/-!
# Pulling a noise variance halfway, or not at all: when it surely beats full pooling (Finding 193) [E]

The setting of `ShrinkProportional`: one cohort, mean `m` and level variance `τ²` known, noise variance, third and fourth cumulant proportional to the level; `Ws + (1 − W)p` plugged in, `s` the own
estimate. There only a small `W` was settled. Here `W` is any fixed number in `(0, 1]`: half, or the own variance alone (`W = 1`).

* `sqrt_pullErr_le`: a ceiling on the rate's error for any joint law. Write the own mean's noise as `ts` plus a rest: where `s` is large the credibility is small, so `ts` costs little.
* `sqrt_pullErr_proportional_le`: the ceiling in the moments of `ProportionalNoise` alone, any volumes, any pool.
* `pull_beats_pool_of_large`: hence a condition in the same moments. If `φ₃²/(φ₂φ₄)` is close to one and `φ₃/φ₂` is large, `W` beats an exactly right pool. In words: nearly all the noise variance
  comes from rare claims of about one, large, size. How close and how large is not given as a number.

The ceiling is crude: it proves a gain only in extreme cases. That no condition in these moments can settle *every* case is `ShrinkUndecided`.
-/

open MeasureTheory ProbabilityTheory Finset Filter Topology

namespace Credibility.NoiseMisstated

/-! ### A ceiling for any joint law -/

section Ceiling

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {τ2 p W : ℝ} {θ ε s : Ω → ℝ}

/-- How much of the largest credibility is lost to `s`: `Ws/(K + Ws)`, with `K = τ² + (1 − W)p`. -/
noncomputable def lossShare (K W s : ℝ) : ℝ := W * s / (K + W * s)

lemma lossShare_mem {K s : ℝ} (hK : 0 < K) (hW : 0 ≤ W) (hs : 0 ≤ s) : 0 ≤ lossShare K W s ∧ lossShare K W s ≤ 1 := by
  have h : 0 ≤ W * s := mul_nonneg hW hs
  exact ⟨by unfold lossShare; positivity, by unfold lossShare; rw [div_le_one (by positivity)]; linarith⟩

lemma lossShare_sq_le {K s : ℝ} (hK : 0 < K) (hW : 0 ≤ W) (hs : 0 ≤ s) : lossShare K W s ^ 2 ≤ W / (4 * K) * s := by
  have h : 0 ≤ W * s := mul_nonneg hW hs
  unfold lossShare
  rw [div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg h (sq_nonneg (K - W * s))]

/-- **A ceiling on the rate's error for a fixed pull `W`**, any joint law of level, noise of the own mean and own estimate `s ≥ 0`, any `t`. -/
theorem sqrt_pullErr_le (hτ : 0 < τ2) (hp : 0 ≤ p) (h0 : 0 < W) (h1 : W ≤ 1) (hθ : MemLp θ 2 P) (hε : MemLp ε 2 P) (hsL : MemLp s 2 P) (hs1 : Integrable s P)
    (hs : ∀ ω, 0 ≤ s ω) (hsm : Measurable s) (t : ℝ) (ht : 0 ≤ t) :
    let K := τ2 + (1 - W) * p
    √(pullErr P τ2 p θ (fun ω => θ ω + ε ω) s W) ≤ τ2 / K * √(∫ ω, (ε ω - t * s ω) ^ 2 ∂P) + t * τ2 * √((∫ ω, s ω ∂P) / (4 * K * W))
      + (1 - τ2 / K) * √(∫ ω, θ ω ^ 2 ∂P) + τ2 / K * √(∫ ω, θ ω ^ 2 * lossShare K W (s ω) ^ 2 ∂P) := by
  intro K
  have hq : 0 ≤ (1 - W) * p := mul_nonneg (by linarith) hp
  have hK : 0 < K := by positivity
  have hz1 : τ2 / K ≤ 1 := (div_le_one hK).2 (by simp only [K]; linarith)
  have hz0 : 0 ≤ τ2 / K := by positivity
  set y : Ω → ℝ := fun ω => lossShare K W (s ω) with hy
  have my : Measurable y := by simp only [hy, lossShare]; fun_prop
  have ym := fun ω => lossShare_mem hK h0.le (hs ω)
  have hz : ∀ ω, zOf τ2 (W * s ω + (1 - W) * p) = τ2 / K * (1 - y ω) := fun ω => by
    have a : 0 < K + W * s ω := by have := mul_nonneg h0.le (hs ω); positivity
    have b : τ2 + (W * s ω + (1 - W) * p) = K + W * s ω := by simp only [K]; ring
    simp only [zOf, hy, lossShare, b]; field_simp; ring
  have bd : ∀ {g f : Ω → ℝ}, Measurable g → (∀ ω, |g ω| ≤ 1) → MemLp f 2 P → MemLp (fun ω => g ω * f ω) 2 P := fun hg hb hf =>
    hf.mono (hg.aestronglyMeasurable.mul hf.aestronglyMeasurable) (.of_forall fun ω => by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hb ω))
  have b1 : ∀ ω, |1 - y ω| ≤ 1 := fun ω => by rw [abs_le]; constructor <;> linarith [(ym ω).1, (ym ω).2]
  have b2 : ∀ ω, |y ω| ≤ 1 := fun ω => by rw [abs_le]; constructor <;> linarith [(ym ω).1, (ym ω).2]
  -- the four parts
  have L1 : MemLp (fun ω => τ2 / K * ((1 - y ω) * (ε ω - t * s ω))) 2 P := (bd (measurable_const.sub my) b1 (hε.sub (hsL.const_mul t))).const_mul _
  have L2 : MemLp (fun ω => t * (τ2 / K * ((1 - y ω) * s ω))) 2 P := ((bd (measurable_const.sub my) b1 hsL).const_mul _).const_mul _
  have L3 : MemLp (fun ω => (-(1 - τ2 / K)) * θ ω) 2 P := hθ.const_mul _
  have L4 : MemLp (fun ω => (-(τ2 / K)) * (y ω * θ ω)) 2 P := (bd my b2 hθ).const_mul _
  have e : pullErr P τ2 p θ (fun ω => θ ω + ε ω) s W = ∫ ω, (τ2 / K * ((1 - y ω) * (ε ω - t * s ω)) + t * (τ2 / K * ((1 - y ω) * s ω))
      + (-(1 - τ2 / K)) * θ ω + (-(τ2 / K)) * (y ω * θ ω)) ^ 2 ∂P := by
    unfold pullErr
    refine integral_congr_ae (.of_forall fun ω => ?_)
    simp only [hz]; ring
  rw [e]
  refine (sqrt_integral_sq_add_le (L1.add L2 |>.add L3) L4).trans (add_le_add ((sqrt_integral_sq_add_le (L1.add L2) L3).trans
    (add_le_add ((sqrt_integral_sq_add_le L1 L2).trans (add_le_add ?_ ?_)) (le_of_eq ?_))) (le_of_eq ?_))
  · simp only [mul_pow (τ2 / K)]
    rw [integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hz0]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hz0
    refine integral_mono (bd (measurable_const.sub my) b1 (hε.sub (hsL.const_mul t))).integrable_sq (hε.sub (hsL.const_mul t)).integrable_sq fun ω => ?_
    change ((1 - y ω) * (ε ω - t * s ω)) ^ 2 ≤ (ε ω - t * s ω) ^ 2
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by have := ym ω; nlinarith)
  · simp only [mul_pow t]
    rw [integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ ht
    rw [← Real.sqrt_sq hτ.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hτ.le]
    refine Real.sqrt_le_sqrt ?_
    rw [← integral_div, ← integral_const_mul]
    refine integral_mono ((bd (measurable_const.sub my) b1 hsL).const_mul _).integrable_sq ((hs1.div_const _).const_mul _) fun ω => ?_
    have a : 0 ≤ W * s ω := mul_nonneg h0.le (hs ω)
    have c : 1 - y ω = K / (K + W * s ω) := by simp only [hy, lossShare]; field_simp; ring
    simp only [c]
    have d : τ2 / K * (K / (K + W * s ω) * s ω) = τ2 * s ω / (K + W * s ω) := by field_simp
    rw [d, div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg τ2) (hs ω)) (sq_nonneg (K - W * s ω))]
  · simp only [mul_pow (-(1 - τ2 / K))]
    rw [integral_const_mul, Real.sqrt_mul (sq_nonneg _), neg_sq, Real.sqrt_sq (by linarith)]
  · simp only [mul_pow (-(τ2 / K))]
    rw [integral_const_mul, Real.sqrt_mul (sq_nonneg _), neg_sq, Real.sqrt_sq hz0]
    simp only [mul_pow, mul_comm (y _ ^ 2)]; rfl

end Ceiling

/-! ### The ceiling in the moments -/

section Moments

open Credibility.VcW Credibility.VcKappa

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The second moment of the own estimate `σ̂²/Σw` given the level: `((A + 1)q₂² + Cq₄)/S²`, `A = coefA w`, `C = coefC w`. -/
theorem integral_ownVarMean_sq (ξ : ι → Ω → ℝ) (hind : iIndepFun ξ P) (hmeas : ∀ s, Measurable (ξ s)) (hL : ∀ s, MemLp (ξ s) 4 P)
    (h0 : ∀ s, ∫ ω, ξ s ω ∂P = 0) (w : ι → ℝ) (hw0 : ∀ t, w t ≠ 0) (hw : ∑ r, w r ≠ 0) (hn : 2 ≤ Fintype.card ι) (q2 q3 q4 : ℝ)
    (h2 : ∀ s, ∫ ω, ξ s ω * ξ s ω ∂P = q2 / w s)
    (h3 : ∀ s, ∫ ω, ξ s ω * ξ s ω * ξ s ω ∂P = q3 / w s ^ 2)
    (h4 : ∀ s, ∫ ω, ξ s ω * ξ s ω * ξ s ω * ξ s ω ∂P = q4 / w s ^ 3 + 3 * (q2 / w s) ^ 2) :
    ∫ ω, ownVarMean w (fun t => ξ t ω) ^ 2 ∂P = ((coefA w + 1) * q2 ^ 2 + coefC w * q4) / (∑ r, w r) ^ 2 := by
  obtain ⟨-, m, -, -, e, -, -⟩ := moments_given ξ hind hmeas hL h0 w hw0 hw hn q2 q3 q4 h2 h3 h4
  have v := variance_sigHat_kappa ξ hind hmeas hL h0 w hw q2 q4 h2 h4 (fun _ => 0)
  simp only [zero_add] at v
  have r : ∀ ω, sigHat w (fun t => ξ t ω) = (∑ r, w r) * ownVarMean w (fun t => ξ t ω) := fun ω => by unfold ownVarMean; field_simp
  simp only [r] at v
  rw [variance_const_mul, variance_eq_sub m] at v
  simp only [Pi.pow_apply] at v
  rw [e] at v
  rw [eq_div_iff (pow_ne_zero 2 hw)]
  have : (q2 / ∑ r, w r) ^ 2 * (∑ r, w r) ^ 2 = q2 ^ 2 := by field_simp
  linarith

/-- **Given the level**: if `ε` and `s` have the moments of a level `l ≥ 0`, the mean square of the share lost to `s` is at most a constant times `l`; `s` is mostly small when its mean comes from few large values. -/
lemma integral_lossShare_sq_le {Q : Measure Ω} [IsProbabilityMeasure Q] {ε s : Ω → ℝ} {K W l a b d : ℝ} (hK : 0 < K) (hW : 0 < W) (hl : 0 ≤ l) (ha : 0 < a) (hb : b ^ 2 ≤ a * d)
    (hsm : Measurable s) (hs : ∀ ω, 0 ≤ s ω) (i1 : Integrable (fun ω => ε ω ^ 2) Q) (i2 : Integrable s Q) (i4 : Integrable (fun ω => ε ω * s ω) Q)
    (i5 : Integrable (fun ω => ε ω ^ 2 * s ω) Q) (g4 : ∫ ω, ε ω ^ 2 ∂Q = l * a) (g5 : ∫ ω, s ω ∂Q = l * a) (g6 : ∫ ω, ε ω * s ω ∂Q = l * b)
    (g7 : ∫ ω, ε ω ^ 2 * s ω ∂Q = l * d + (l * a) ^ 2) (u : ℝ) :
    ∫ ω, lossShare K W (s ω) ^ 2 ∂Q ≤ (W / (2 * K) * (a - 2 * u * b + u ^ 2 * d) + 2 * u ^ 2 * a + √(W / (2 * K) * (u * a) ^ 2)) * l := by
  have my : Measurable fun ω => lossShare K W (s ω) := by simp only [lossShare]; fun_prop
  have ym := fun ω => lossShare_mem hK hW.le (hs ω)
  set c := W / (2 * K) with hc
  have hc0 : 0 < c := by positivity
  set a1 := c * (a - 2 * u * b + u ^ 2 * d) + 2 * u ^ 2 * a with ha1
  set r := √(c * (u * a) ^ 2) with hr
  have hr2 : r ^ 2 = c * (u * a) ^ 2 := Real.sq_sqrt (by positivity)
  have ha0 : 0 ≤ a1 := by
    have h1 : a - 2 * u * b + u ^ 2 * d = ((a - u * b) ^ 2 + u ^ 2 * (a * d - b ^ 2)) / a := by field_simp; ring
    have h2 : 0 ≤ a - 2 * u * b + u ^ 2 * d := by
      rw [h1]; exact div_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (by linarith))) ha.le
    positivity
  have iy : Integrable (fun ω => lossShare K W (s ω) ^ 2) Q := (integrable_const (1 : ℝ)).mono' (my.pow_const 2).aestronglyMeasurable (.of_forall fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; have := ym ω; nlinarith)
  have k1 : ∫ ω, lossShare K W (s ω) ^ 2 ∂Q ≤ 1 := by
    have := integral_mono iy (integrable_const (1 : ℝ)) fun ω => (by have := ym ω; nlinarith : lossShare K W (s ω) ^ 2 ≤ 1)
    simpa using this
  have k2 : ∫ ω, lossShare K W (s ω) ^ 2 ∂Q ≤ a1 * l + r ^ 2 * l ^ 2 := by
    have j := ((((i2.const_mul c).sub (i4.const_mul (2 * c * u))).add (i5.const_mul (c * u ^ 2))).add (i1.const_mul (2 * u ^ 2)))
    refine (integral_mono iy j fun ω => ?_).trans (le_of_eq ?_)
    · simp only [Pi.add_apply, Pi.sub_apply]
      have ⟨y0, y1⟩ := ym ω
      have k' : lossShare K W (s ω) ^ 2 ≤ c / 2 * s ω := (lossShare_sq_le hK hW.le (hs ω)).trans (le_of_eq (by simp only [hc]; field_simp; ring))
      generalize lossShare K W (s ω) = y at *
      have z1 : y ^ 2 ≤ 2 * (y ^ 2 * (1 - u * ε ω) ^ 2) + 2 * (y ^ 2 * (u * ε ω) ^ 2) := by nlinarith [mul_nonneg (sq_nonneg y) (sq_nonneg (1 - 2 * (u * ε ω)))]
      have z2 := mul_le_mul_of_nonneg_right k' (sq_nonneg (1 - u * ε ω))
      have z3 : y ^ 2 * (u * ε ω) ^ 2 ≤ (u * ε ω) ^ 2 := mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
      linear_combination z1 + 2 * z2 + 2 * z3
    · rw [integral_add' (((i2.const_mul c).sub (i4.const_mul _)).add (i5.const_mul _)) (i1.const_mul _), integral_add' ((i2.const_mul c).sub (i4.const_mul _)) (i5.const_mul _),
        integral_sub' (i2.const_mul c) (i4.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, g4, g5, g6, g7, hr2]
      simp only [ha1]; ring
  have r0 : 0 ≤ r * l := mul_nonneg (Real.sqrt_nonneg _) hl
  have := mul_nonneg ha0 hl
  rcases le_total (r * l) 1 with q | q <;> nlinarith

/-- What is left of the noise variance once the own noise is regressed on `s`, over the levels; least at `t = E εs/E s²`. -/
noncomputable def restVar (A C m S τ2 φ2 φ3 φ4 t : ℝ) : ℝ := m * φ2 / S - 2 * t * (m * φ3 / S ^ 2) + t ^ 2 * (((A + 1) * φ2 ^ 2 * (m ^ 2 + τ2) + C * (m * φ4)) / S ^ 2)

/-- What a cohort loses by a large `s` when its noise was small, per unit of level. -/
noncomputable def levelLoss (K W S φ2 φ3 φ4 u : ℝ) : ℝ :=
  W / (2 * K) * (φ2 / S - 2 * u * (φ3 / S ^ 2) + u ^ 2 * (φ4 / S ^ 3)) + 2 * u ^ 2 * (φ2 / S) + √(W / (2 * K) * (u * (φ2 / S)) ^ 2)

variable {β : Type*} [MeasurableSpace β] {μ : Measure ℝ} [IsProbabilityMeasure μ] {κ : Kernel ℝ β} [IsMarkovKernel κ] {ξ : ι → ℝ → β → ℝ} {w : ι → ℝ} {m τ2 γ φ2 φ3 φ4 p W : ℝ}

/-- **The ceiling in the moments**: the rate's error with `Ws + (1 − W)p` plugged in, any volumes, any pool `p`, any `t, u ≥ 0`. `S = Σw`, `K = τ² + (1 − W)p`. -/
theorem sqrt_pullErr_proportional_le (h : ProportionalNoise μ κ ξ w m τ2 γ φ2 φ3 φ4) (hw0 : ∀ t, 0 < w t) (hn : 2 ≤ Fintype.card ι) (hτ : 0 < τ2) (hp : 0 ≤ p)
    (hφ : 0 < φ2) (h23 : φ3 ^ 2 ≤ φ2 * φ4) (hW0 : 0 < W) (hW1 : W ≤ 1) {t : ℝ} (ht : 0 ≤ t) (u : ℝ) :
    let e := pullErr (μ ⊗ₘ κ) τ2 p Prod.fst (fun q => volMean w (ratios ξ m q) - m) (fun q => ownVarMean w (ratios ξ m q))
    let S := ∑ t, w t
    let K := τ2 + (1 - W) * p
    0 ≤ m * τ2 + γ ∧ e 0 = τ2 * (m * φ2 / S) / (τ2 + m * φ2 / S) + price τ2 (m * φ2 / S) p ∧ √(e W) ≤ τ2 / K * √(restVar (coefA w) (coefC w) m S τ2 φ2 φ3 φ4 t) + t * τ2 * √(m * φ2 / S / (4 * K * W))
      + (1 - τ2 / K) * √τ2 + τ2 / K * √(levelLoss K W S φ2 φ3 φ4 u * (m * τ2 + γ)) := by
  intro e S K
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hS : 0 < S := sum_pos (fun t _ => hw0 t) univ_nonempty
  have hq : 0 ≤ (1 - W) * p := mul_nonneg (by linarith) hp
  have hK : 0 < K := by positivity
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
  have G2 : ∀ᵐ θ ∂μ, ∫ b, s (θ, b) ^ 2 ∂κ θ = ((coefA w + 1) * ((m + θ) * φ2) ^ 2 + coefC w * ((m + θ) * φ4)) / S ^ 2 := by
    filter_upwards [h.indep, h.memLp, h.mean, h.second, h.third, h.fourth] with θ a1 a2 a3 a4 a5 a6
    exact integral_ownVarMean_sq (P := κ θ) (fun t => ξ t θ) a1 (fun t => (mξ t).comp measurable_prodMk_left) a2 a3 w (fun t => (hw0 t).ne') hS.ne' hn _ _ _ a4 a5 a6
  have hl : ∀ᵐ θ ∂μ, 0 ≤ m + θ := by
    filter_upwards [G] with θ ⟨_, _, _, _, g, _⟩
    have a : 0 ≤ (m + θ) * φ2 / S := g ▸ integral_nonneg fun b => s0 _
    rw [mul_div_assoc] at a
    exact nonneg_of_mul_nonneg_left a (by positivity)
  have I : ∀ᵐ θ ∂μ, Integrable (fun b => ε (θ, b) ^ 2) (κ θ) ∧ Integrable (fun b => s (θ, b)) (κ θ) ∧ Integrable (fun b => s (θ, b) ^ 2) (κ θ) ∧
      Integrable (fun b => ε (θ, b) * s (θ, b)) (κ θ) ∧ Integrable (fun b => ε (θ, b) ^ 2 * s (θ, b)) (κ θ) := by
    filter_upwards [G] with θ ⟨g1, g2, _⟩
    have g3 : MemLp (fun b => ε (θ, b)) 2 (κ θ) := g1.mono_exponent (by norm_num)
    have g4 : MemLp (fun b => ε (θ, b) ^ 2) 2 (κ θ) := by
      have := ENNReal.holderTriple_four_four_two
      simp only [sq]; exact g1.mul g1 (p := 4) (q := 4) (r := 2)
    exact ⟨g3.integrable_sq, g2.integrable (by norm_num), g2.integrable_sq, g3.integrable_mul g2, g4.integrable_mul g2⟩
  have L := fun a b c d => integral_level_poly h.level h.level1 h.level2 h.level3 a b c d
  have H0 : 0 ≤ m * τ2 + γ := by
    have := (L 0 0 m 1).2
    rw [show m * τ2 + γ = 0 + m * τ2 + 1 * γ by ring, ← this]
    exact integral_nonneg_of_ae (by filter_upwards [hl] with θ a; change 0 ≤ 0 + 0 * θ + m * θ ^ 2 + 1 * θ ^ 3; nlinarith [mul_nonneg a (sq_nonneg θ)])
  -- the moments over the levels
  obtain ⟨A1, B1⟩ := integral_compProd_of_nonneg (μ := μ) (κ := κ) (f := fun q => ε q ^ 2) (g := fun θ => m * φ2 / S + φ2 / S * θ + 0 * θ ^ 2 + 0 * θ ^ 3) (by fun_prop) (fun q => sq_nonneg _)
    (by filter_upwards [I] with θ i using i.1) (by filter_upwards [G] with θ g; rw [g.2.2.2.1]; ring) (L _ _ _ _).1
  obtain ⟨A2, B2⟩ := integral_compProd_of_nonneg (μ := μ) (κ := κ) (f := s) (g := fun θ => m * φ2 / S + φ2 / S * θ + 0 * θ ^ 2 + 0 * θ ^ 3) ms s0
    (by filter_upwards [I] with θ i using i.2.1) (by filter_upwards [G] with θ g; rw [g.2.2.2.2.1]; ring) (L _ _ _ _).1
  obtain ⟨A3, B3⟩ := integral_compProd_of_nonneg (μ := μ) (κ := κ) (f := fun q => s q ^ 2)
    (g := fun θ => ((coefA w + 1) * φ2 ^ 2 * m ^ 2 + coefC w * (m * φ4)) / S ^ 2 + ((coefA w + 1) * φ2 ^ 2 * (2 * m) + coefC w * φ4) / S ^ 2 * θ + (coefA w + 1) * φ2 ^ 2 / S ^ 2 * θ ^ 2 + 0 * θ ^ 3)
    (by fun_prop) (fun q => sq_nonneg _) (by filter_upwards [I] with θ i using i.2.2.1) (by filter_upwards [G2] with θ g; rw [g]; ring) (L _ _ _ _).1
  have A4 : Integrable (fun q : ℝ × β => q.1 ^ 2) P :=
    (integral_compProd_of_nonneg (μ := μ) (κ := κ) (f := fun q => q.1 ^ 2) (g := fun θ => 0 + 0 * θ + 1 * θ ^ 2 + 0 * θ ^ 3) (by fun_prop) (fun q => sq_nonneg _)
      (.of_forall fun θ => integrable_const _) (.of_forall fun θ => by simp) (L 0 0 1 0).1).1
  have B4 : ∫ q : ℝ × β, q.1 ^ 2 ∂P = τ2 := by
    rw [hP, Measure.integral_compProd A4]; simp [h.level2]
  rw [← hP] at A1 A2 A3 B1 B2 B3
  have M1 : MemLp (Prod.fst : ℝ × β → ℝ) 2 P := (memLp_two_iff_integrable_sq measurable_fst.aestronglyMeasurable).2 A4
  have M2 : MemLp ε 2 P := (memLp_two_iff_integrable_sq mε.aestronglyMeasurable).2 A1
  have M3 : MemLp s 2 P := (memLp_two_iff_integrable_sq ms.aestronglyMeasurable).2 A3
  have A5 : Integrable (fun q => ε q * s q) P := M2.integrable_mul M3
  have B5 : ∫ q, ε q * s q ∂P = m * φ3 / S ^ 2 := by
    rw [hP, Measure.integral_compProd A5]
    have : (fun θ => ∫ b, ε (θ, b) * s (θ, b) ∂κ θ) =ᵐ[μ] fun θ => m * φ3 / S ^ 2 + φ3 / S ^ 2 * θ + 0 * θ ^ 2 + 0 * θ ^ 3 := by
      filter_upwards [G] with θ g; rw [g.2.2.2.2.2.1]; ring
    rw [integral_congr_ae this, (L _ _ _ _).2]; ring
  have B6 : ∫ q : ℝ × β, q.1 * ε q ∂P = 0 := by
    have i6 : Integrable (fun q : ℝ × β => q.1 * ε q) P := M1.integrable_mul M2
    rw [hP, Measure.integral_compProd i6]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [G] with θ g; change ∫ b, θ * ε (θ, b) ∂κ θ = 0; rw [integral_const_mul, g.2.2.1, mul_zero]
  have B2' : ∫ q, ε q ^ 2 ∂P = m * φ2 / S := by rw [B1, (L _ _ _ _).2]; ring
  have E0 : e 0 = τ2 * (m * φ2 / S) / (τ2 + m * φ2 / S) + price τ2 (m * φ2 / S) p := by
    rw [he, ← integral_pooled_rate_sq M1 M2 B4 B2' B6 hτ (B2' ▸ integral_nonneg fun q => sq_nonneg _) hp]
    unfold pullErr; simp only [zero_mul, sub_zero, one_mul, zero_add]
  refine ⟨H0, E0, ?_⟩
  have R : ∫ q, (ε q - t * s q) ^ 2 ∂P = restVar (coefA w) (coefC w) m S τ2 φ2 φ3 φ4 t := by
    have : ∀ q, (ε q - t * s q) ^ 2 = ε q ^ 2 - 2 * t * (ε q * s q) + t ^ 2 * s q ^ 2 := fun q => by ring
    simp only [this]
    rw [integral_add (by exact A1.sub (A5.const_mul _)) (A3.const_mul _), integral_sub A1 (A5.const_mul _), integral_const_mul, integral_const_mul, B1, B3, B5,
      (L _ _ _ _).2, (L _ _ _ _).2]
    unfold restVar; ring
  -- the loss through the level
  have my : Measurable fun q => lossShare K W (s q) := by simp only [lossShare]; fun_prop
  have ym := fun q => lossShare_mem hK hW0.le (s0 q)
  have iy : Integrable (fun q : ℝ × β => q.1 ^ 2 * lossShare K W (s q) ^ 2) P := A4.mono' (by fun_prop) (.of_forall fun q => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (sq_nonneg _) (by have := ym q; nlinarith))
  have Y : ∫ q : ℝ × β, q.1 ^ 2 * lossShare K W (s q) ^ 2 ∂P ≤ levelLoss K W S φ2 φ3 φ4 u * (m * τ2 + γ) := by
    set l := levelLoss K W S φ2 φ3 φ4 u with hl'
    have e1 : l * (m * τ2 + γ) = ∫ θ, 0 + 0 * θ + l * m * θ ^ 2 + l * θ ^ 3 ∂μ := by rw [(L _ _ _ _).2]; ring
    rw [e1, hP, Measure.integral_compProd iy]
    refine integral_mono_ae (((Measure.integrable_compProd_iff iy.aestronglyMeasurable).1 iy).2.congr (.of_forall fun θ => integral_congr_ae (.of_forall fun b => by
      simp only [Real.norm_eq_abs]; exact abs_of_nonneg (by positivity)))) (L _ _ _ _).1 ?_
    filter_upwards [G, I, hl] with θ ⟨_, _, _, g4, g5, g6, g7⟩ ⟨i1, i2, _, i4, i5⟩ l0
    have k := integral_lossShare_sq_le (Q := κ θ) (ε := fun b => ε (θ, b)) (s := fun b => s (θ, b)) (a := φ2 / S) (b := φ3 / S ^ 2) (d := φ4 / S ^ 3) hK hW0 l0 (by positivity)
      (by rw [div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
          have : S * S ^ 3 = (S ^ 2) ^ 2 := by ring
          rw [this]; exact mul_le_mul_of_nonneg_right h23 (by positivity))
      (ms.comp measurable_prodMk_left) (fun b => s0 _) i1 i2 i4 i5 (g4.trans (mul_div_assoc _ _ _)) (g5.trans (mul_div_assoc _ _ _)) (g6.trans (mul_div_assoc _ _ _))
      (g7.trans (by rw [mul_div_assoc, mul_div_assoc])) u
    change ∫ b, θ ^ 2 * lossShare K W (s (θ, b)) ^ 2 ∂κ θ ≤ _
    rw [integral_const_mul]
    calc _ ≤ θ ^ 2 * (l * (m + θ)) := mul_le_mul_of_nonneg_left k (sq_nonneg _)
      _ = _ := by ring
  have main := sqrt_pullErr_le (P := P) hτ hp hW0 hW1 M1 M2 M3 A2 s0 ms t ht
  rw [he]
  refine main.trans ?_
  rw [R, B4, B2, (L _ _ _ _).2]
  have : m * φ2 / S + 0 * τ2 + 0 * γ = m * φ2 / S := by ring
  rw [this]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt Y) (by positivity))

/-- **When any fixed pull surely beats an exactly right pool.** Fix `W ∈ (0, 1]` (half pooling, or the own variance alone), the volumes, `m`, `τ²`, `γ` and `φ₂`. There is a `δ > 0` such that every cohort
with `φ₃² ≥ (1 − δ)φ₂φ₄` and `φ₃ ≥ φ₂/δ` has a lower error with `W` than with full pooling: nearly all the noise variance comes from rare claims of about one, large, size. (`φ₃² ≤ φ₂φ₄` holds for all claim sizes.)
`hvol` holds for equal yearly volumes, where its left side is `(1 − τ²/K)√τ²`; unequal ones pass if a large claim in the largest year still shows in `s`. -/
theorem pull_beats_pool_of_large (hw0 : ∀ t, 0 < w t) (hn : 2 ≤ Fintype.card ι) (hτ : 0 < τ2) (hm : 0 < m) (hφ : 0 < φ2) (hW0 : 0 < W) (hW1 : W ≤ 1) (γ : ℝ)
    (hvol : τ2 / (τ2 + (1 - W) * (m * φ2 / ∑ t, w t)) * √(m * φ2 / (∑ t, w t) * (coefC w * (∑ t, w t) - 1)) + (1 - τ2 / (τ2 + (1 - W) * (m * φ2 / ∑ t, w t))) * √τ2
      < √(τ2 * (m * φ2 / ∑ t, w t) / (τ2 + m * φ2 / ∑ t, w t))) :
    ∃ δ > 0, ∀ {β : Type*} [MeasurableSpace β] {μ : Measure ℝ} [IsProbabilityMeasure μ] {κ : Kernel ℝ β} [IsMarkovKernel κ] {ξ : ι → ℝ → β → ℝ} {φ3 φ4 : ℝ},
      ProportionalNoise μ κ ξ w m τ2 γ φ2 φ3 φ4 → 0 < φ3 → φ3 ^ 2 ≤ φ2 * φ4 → (1 - δ) * (φ2 * φ4) ≤ φ3 ^ 2 → φ2 ≤ δ * φ3 →
      let e := pullErr (μ ⊗ₘ κ) τ2 (m * φ2 / ∑ t, w t) Prod.fst (fun q => volMean w (ratios ξ m q) - m) (fun q => ownVarMean w (ratios ξ m q))
      e W < e 0 := by
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hS : 0 < ∑ t, w t := sum_pos (fun t _ => hw0 t) univ_nonempty
  set S := ∑ t, w t with hSd
  set p := m * φ2 / S with hp
  have hp0 : 0 < p := by positivity
  set K := τ2 + (1 - W) * p with hKd
  have hq : 0 ≤ (1 - W) * p := mul_nonneg (by linarith) hp0.le
  have hK : 0 < K := by positivity
  have hA : 0 ≤ coefA w := mul_nonneg zero_le_two (sum_nonneg fun s _ => sum_nonneg fun r _ => div_nonneg (sq_nonneg _) (mul_nonneg (hw0 s).le (hw0 r).le))
  have hC : 0 ≤ coefC w := sum_nonneg fun t _ => div_nonneg (sq_nonneg _) (pow_nonneg (hw0 t).le 3)
  -- the ceiling as a function of `δ`
  set F : ℝ → ℝ := fun δ => τ2 / K * √(p * (coefC w * S - 1) + 2 * δ * p + δ ^ 2 * ((coefA w + 1) * φ2 ^ 2 * (m ^ 2 + τ2))) + S * δ * τ2 * √(p / (4 * K * W)) + (1 - τ2 / K) * √τ2
    + τ2 / K * √((W / (2 * K) * (δ * φ2 / S) + 2 * S * δ ^ 2 * φ2 + √(W / (2 * K) * (δ * φ2) ^ 2)) * (m * τ2 + γ)) with hF
  have cF : Continuous F := by simp only [hF]; fun_prop
  have F0 : F 0 < √(τ2 * p / (τ2 + p)) := by simpa [hF] using hvol
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (cF.continuousAt.eventually_lt_const F0)
  refine ⟨δ / 2, by positivity, fun {β _ μ _ κ _ ξ φ3 φ4} h h3 h23 hx hb => ?_⟩
  have hδF : F (δ / 2) < √(τ2 * p / (τ2 + p)) := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
  set d := δ / 2 with hd
  have hd0 : 0 < d := by positivity
  have h4 : 0 < φ4 := by by_contra k; nlinarith [mul_nonneg hφ.le (sub_nonneg.2 (not_lt.1 k)), sq_pos_of_pos h3]
  set r := φ3 / φ4 with hr
  have hr0 : 0 < r := by positivity
  have hrd : r ≤ d := by
    rw [hr, div_le_iff₀ h4]
    have : φ3 * φ3 ≤ d * φ4 * φ3 := by nlinarith [mul_le_mul_of_nonneg_right hb h4.le]
    exact le_of_mul_le_mul_right this h3
  have x1 : φ3 * r ≤ φ2 := by rw [hr, mul_div_assoc', div_le_iff₀ h4]; linarith
  have x2 : (1 - d) * φ2 ≤ φ3 * r := by rw [hr, mul_div_assoc', le_div_iff₀ h4]; linarith
  have x3 : φ4 * r = φ3 := by rw [hr]; field_simp
  obtain ⟨H0, E0, H⟩ := sqrt_pullErr_proportional_le h hw0 hn hτ hp0.le hφ h23 hW0 hW1 (t := S * r) (by positivity) (S * r)
  intro e
  have pz : price τ2 p p = 0 := by simp [price]
  have E0' : e 0 = τ2 * p / (τ2 + p) := E0.trans (by change _ + price τ2 p p = _; rw [pz, add_zero])
  rw [E0']
  refine (Real.sqrt_lt_sqrt_iff (integral_nonneg fun _ => sq_nonneg _)).1 (lt_of_le_of_lt (H.trans ?_) hδF)
  have hz : 0 ≤ τ2 / K := by positivity
  refine add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hz) ?_) le_rfl) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right ?_ H0)) hz)
  · have e1 : restVar (coefA w) (coefC w) m S τ2 φ2 φ3 φ4 (S * r) = p * (coefC w * S - 1) + (coefC w * m + (-2) * (m / S)) * (φ3 * r - φ2) + r ^ 2 * ((coefA w + 1) * φ2 ^ 2 * (m ^ 2 + τ2)) := by
      have : φ4 * r ^ 2 = φ3 * r := by rw [sq, ← mul_assoc, x3]
      have e2 : restVar (coefA w) (coefC w) m S τ2 φ2 φ3 φ4 (S * r) = m * φ2 / S - 2 * (m / S) * (φ3 * r) + r ^ 2 * ((coefA w + 1) * φ2 ^ 2 * (m ^ 2 + τ2)) + coefC w * m * (φ4 * r ^ 2) := by
        unfold restVar; field_simp; ring
      rw [e2, this, hp]; field_simp; ring
    rw [e1]
    have s1 : r ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ hr0.le hrd 2
    have s2 := mul_le_mul_of_nonneg_right s1 (by positivity : 0 ≤ (coefA w + 1) * φ2 ^ 2 * (m ^ 2 + τ2))
    have s3 : coefC w * m * (φ3 * r - φ2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    have s4 : m / S * (φ2 - φ3 * r) ≤ m / S * (d * φ2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have s5 : m / S * (d * φ2) = d * p := by rw [hp]; ring
    linarith
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrd hS.le) hτ.le) (Real.sqrt_nonneg _)
  · have e1 : levelLoss K W S φ2 φ3 φ4 (S * r) = W / (2 * K) * ((φ2 - φ3 * r) / S) + 2 * S * r ^ 2 * φ2 + √(W / (2 * K) * (r * φ2) ^ 2) := by
      have : φ4 * r ^ 2 = φ3 * r := by rw [sq, ← mul_assoc, x3]
      have a : φ2 / S - 2 * (S * r) * (φ3 / S ^ 2) + (S * r) ^ 2 * (φ4 / S ^ 3) = (φ2 - φ3 * r) / S := by
        have : (S * r) ^ 2 * (φ4 / S ^ 3) = φ3 * r / S := by rw [← this]; field_simp
        rw [this]; field_simp; ring
      have b : S * r * (φ2 / S) = r * φ2 := by field_simp
      rw [levelLoss, a, b]; field_simp
    rw [e1]
    refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hS.le) (by positivity)) ?_) (Real.sqrt_le_sqrt ?_)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0.le hrd 2) (by positivity)) hφ.le
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hrd hφ.le) 2) (by positivity)

/-- **Equal yearly volumes**: `pull_beats_pool_of_large` without a condition on the volumes, for every `W ∈ (0, 1]`, any number of years from two on. -/
theorem pull_beats_pool_of_large_const {c : ℝ} (hc : 0 < c) (hn : 2 ≤ Fintype.card ι) (hτ : 0 < τ2) (hm : 0 < m) (hφ : 0 < φ2) (hW0 : 0 < W) (hW1 : W ≤ 1) (γ : ℝ) :
    ∃ δ > 0, ∀ {β : Type*} [MeasurableSpace β] {μ : Measure ℝ} [IsProbabilityMeasure μ] {κ : Kernel ℝ β} [IsMarkovKernel κ] {ξ : ι → ℝ → β → ℝ} {φ3 φ4 : ℝ},
      ProportionalNoise μ κ ξ (fun _ => c) m τ2 γ φ2 φ3 φ4 → 0 < φ3 → φ3 ^ 2 ≤ φ2 * φ4 → (1 - δ) * (φ2 * φ4) ≤ φ3 ^ 2 → φ2 ≤ δ * φ3 →
      let e := pullErr (μ ⊗ₘ κ) τ2 (m * φ2 / ∑ _t : ι, c) Prod.fst (fun q => volMean (fun _ => c) (ratios ξ m q) - m) (fun q => ownVarMean (fun _ => c) (ratios ξ m q))
      e W < e 0 := by
  refine pull_beats_pool_of_large (fun _ => hc) hn hτ hm hφ hW0 hW1 γ ?_
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hS : 0 < ∑ _t : ι, c := sum_pos (fun _ _ => hc) univ_nonempty
  have hC : coefC (fun _ : ι => c) * ∑ _t : ι, c = 1 := by
    rw [coefC_const c hc.ne' hn, sum_const, card_univ, nsmul_eq_mul, one_div, inv_mul_cancel₀]
    rw [← nsmul_eq_mul, ← card_univ, ← sum_const]; exact hS.ne'
  rw [hC, sub_self, mul_zero, Real.sqrt_zero, mul_zero, zero_add]
  set p := m * φ2 / ∑ _t : ι, c with hp
  have hp0 : 0 < p := by positivity
  have hq : 0 ≤ (1 - W) * p := mul_nonneg (by linarith) hp0.le
  have hqp : (1 - W) * p ≤ p := by nlinarith
  set q := (1 - W) * p
  have a : 1 - τ2 / (τ2 + q) = q / (τ2 + q) := by field_simp; ring
  rw [a]
  refine Real.lt_sqrt_of_sq_lt ?_
  rw [mul_pow, Real.sq_sqrt hτ.le, div_pow, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
  have b : q ^ 2 * (τ2 + p) ≤ p * (τ2 + q) ^ 2 - p * τ2 ^ 2 := by nlinarith [mul_nonneg hτ.le (mul_nonneg hq (sub_nonneg.2 hqp)), mul_nonneg hτ.le (mul_nonneg hq hp0.le)]
  have := mul_le_mul_of_nonneg_right b hτ.le
  have : 0 < p * τ2 ^ 2 * τ2 := by positivity
  nlinarith

end Moments

end Credibility.NoiseMisstated
