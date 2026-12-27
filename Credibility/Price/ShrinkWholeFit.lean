import Credibility.Price.ShrinkHeavyTails
import Mathlib.Probability.StrongLaw
/-!
# Pulling noise variances in the whole fit (Finding 202) [E]

Findings 191 to 193 take the collective mean and `τ²` as known. Here the pool, `τ̂²` and the average come from the same claims, for cohorts drawn independently from any law
(unequal volumes, own mean and level with second moments; own mean and own variance may depend on each other in any way). Uncorrelated cohorts, equal numbers of years; plugged in is
`σ̃ⱼ = Wσ̂ⱼ² + (1 − W)σ̂²` with a fixed `W < 1`.

* `Typical.tendsto_sqErr`: in almost every sequence of cohorts the fit's volume-weighted error settles at the error of the rule with the limits of `τ̂²` and the average put in.
* `Typical.tendsto_lossBS`, `tendsto_lossMQ`, `tendsto_lossMQ_zero`: this for eq. (13)/(39) and for one MINQUE step, the package's default for `τ̂²`.
* `Typical.tendsto_tRaw`: eq. (13)/(39) settles at the same place for every `W`; `Typical.tendsto_mqRaw`: the MINQUE step at a place that depends on `W` (`mqLim`), because its weights use
  the own variances, which move with the own means.
* `pooled_fit_best`: **full pooling costs nothing in the limit when noise per unit of volume is the same on average at every volume**: the error is that of the best linear rule on the own mean and
  the volume. The noise may differ between cohorts and rise with the level, as with claim counts.
* `pooled_fit_ceiling`: Finding 191's ceiling in the whole fit, when the noise differs in a way one could know: at most `1 + (H − 1)²/(4H)` times `τ²vⱼ/(τ² + vⱼ)`, `vⱼ` the cohort's own noise variance.
  That is the error of the best linear rule knowing `vⱼ` if the level's mean and variance do not depend on `vⱼ` (if they do, a rule that knows `vⱼ` can do better).

What a pull below full pooling does then: `ShrinkWholeFitTails`.
-/

open MeasureTheory ProbabilityTheory Finset Filter Topology

namespace Credibility.WholeFit

variable {β : Type*}

/-- The average of `f` over the first `J` cohorts. -/
noncomputable def avg (y : ℕ → β) (J : ℕ) (f : β → ℝ) : ℝ := (∑ i ∈ range J, f (y i)) / J

lemma avg_add (y : ℕ → β) (J : ℕ) (f g : β → ℝ) : avg y J (fun b => f b + g b) = avg y J f + avg y J g := by
  simp only [avg, sum_add_distrib, add_div]
lemma avg_sub (y : ℕ → β) (J : ℕ) (f g : β → ℝ) : avg y J (fun b => f b - g b) = avg y J f - avg y J g := by
  simp only [avg, sum_sub_distrib, sub_div]
lemma avg_const_mul (y : ℕ → β) (J : ℕ) (c : ℝ) (f : β → ℝ) : avg y J (fun b => c * f b) = c * avg y J f := by
  simp only [avg, ← mul_sum, mul_div_assoc]
lemma avg_mono (y : ℕ → β) (J : ℕ) {f g : β → ℝ} (h : ∀ b, f b ≤ g b) : avg y J f ≤ avg y J g :=
  div_le_div_of_nonneg_right (sum_le_sum fun _ _ => h _) (Nat.cast_nonneg _)

/-- Averages of functions that move with the portfolio but settle uniformly, up to a factor with a bounded average. -/
lemma tendsto_avg_of_close {y : ℕ → β} {F : ℕ → β → ℝ} {f G : β → ℝ} {δ : ℕ → ℝ} {g L : ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hF : ∀ᶠ J in atTop, ∀ b, |F J b - f b| ≤ δ J * G b) (hG : Tendsto (fun J => avg y J G) atTop (𝓝 g))
    (hf : Tendsto (fun J => avg y J f) atTop (𝓝 L)) : Tendsto (fun J => avg y J (F J)) atTop (𝓝 L) := by
  have h0 : Tendsto (fun J => avg y J (F J) - avg y J f) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun J => δ J * avg y J G) ?_ (by simpa using hδ.mul hG)
    filter_upwards [hF] with J h
    rw [Real.norm_eq_abs, ← avg_sub, ← avg_const_mul, abs_le]
    refine ⟨?_, avg_mono y J fun b => (abs_le.1 (h b)).2⟩
    have := avg_mono y J (f := fun b => (-1) * (δ J * G b)) (g := fun b => F J b - f b) fun b => by linarith [(abs_le.1 (h b)).1]
    rw [avg_const_mul] at this; linarith
  simpa using h0.add hf

/-- `1/(t + v)`, the weight of a cohort of volume `w` whose noise variance per unit of volume is taken to be `σ`; its credibility factor is `t` times this. -/
noncomputable def om (t w σ : ℝ) : ℝ := w / (t * w + σ)

lemma om_mem {t w σ : ℝ} (ht : 0 < t) (hw : 0 < w) (hσ : 0 ≤ σ) : 0 ≤ om t w σ ∧ om t w σ ≤ 1 / t := by
  have := mul_pos ht hw
  refine ⟨div_nonneg hw.le (by linarith), ?_⟩
  unfold om; rw [div_le_div_iff₀ (by linarith) ht]; linarith

/-- The pulled variance. -/
def pull (W p s : ℝ) : ℝ := W * s + (1 - W) * p

lemma pull_ge {W p s : ℝ} (h0 : 0 ≤ W) (hs : 0 ≤ s) : (1 - W) * p ≤ pull W p s := by
  unfold pull; linarith [mul_nonneg h0 hs]

lemma abs_om_sub_le {W t t' p p' w s : ℝ} (h0 : 0 ≤ W) (h1 : W ≤ 1) (ht : 0 < t) (ht' : 0 < t') (hp : 0 < p) (hp' : 0 ≤ p') (hw : 0 < w) (hs : 0 ≤ s) :
    |om t' w (pull W p' s) - om t w (pull W p s)| ≤ |t' - t| / (t * t') + |p' - p| / (t' * p) := by
  have hW : 0 ≤ 1 - W := by linarith
  have e1 : 0 ≤ W * s := mul_nonneg h0 hs
  have e2 : 0 ≤ (1 - W) * p := mul_nonneg hW hp.le
  have e3 : 0 ≤ (1 - W) * p' := mul_nonneg hW hp'
  have a1 : 0 < t * w := mul_pos ht hw
  have a2 : 0 < t' * w := mul_pos ht' hw
  have d1 : 0 < t * w + pull W p s := by unfold pull; linarith
  have d2 : 0 < t' * w + pull W p' s := by unfold pull; linarith
  have e : om t' w (pull W p' s) - om t w (pull W p s)
      = (t - t') * (w * w / ((t' * w + pull W p' s) * (t * w + pull W p s)))
        + (p - p') * ((1 - W) * w / ((t' * w + pull W p' s) * (t * w + pull W p s))) := by
    unfold om
    rw [div_sub_div _ _ d2.ne' d1.ne']
    field_simp; unfold pull; ring
  have b1 : w * w / ((t' * w + pull W p' s) * (t * w + pull W p s)) ≤ 1 / (t * t') := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (t' * w) * (t * w) ≤ (t' * w + pull W p' s) * (t * w + pull W p s) :=
      mul_le_mul (by unfold pull; linarith) (by unfold pull; linarith) a1.le d2.le
    linarith
  have b2 : (1 - W) * w / ((t' * w + pull W p' s) * (t * w + pull W p s)) ≤ 1 / (t' * p) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (t' * w) * ((1 - W) * p) ≤ (t' * w + pull W p' s) * (t * w + pull W p s) :=
      mul_le_mul (by unfold pull; linarith) (by unfold pull; linarith) e2 d2.le
    linarith
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (a := w * w / _) (by positivity), abs_sub_comm t]
    calc _ ≤ |t' - t| * (1 / (t * t')) := mul_le_mul_of_nonneg_left b1 (abs_nonneg _)
      _ = _ := by ring
  · rw [abs_mul, abs_of_nonneg (a := (1 - W) * w / _) (by positivity), abs_sub_comm p]
    calc _ ≤ |p' - p| * (1 / (t' * p)) := mul_le_mul_of_nonneg_left b2 (abs_nonneg _)
      _ = _ := by ring

lemma abs_pow_sub_le {a b M : ℝ} (ha : 0 ≤ a) (ha' : a ≤ M) (hb : 0 ≤ b) (hb' : b ≤ M) (k : ℕ) :
    |a ^ k - b ^ k| ≤ k * M ^ (k - 1) * |a - b| := by
  have h := abs_pow_sub_pow_le a b k
  have hm : max |a| |b| ≤ M := by rw [abs_of_nonneg ha, abs_of_nonneg hb]; exact max_le ha' hb'
  calc _ ≤ |a - b| * k * max |a| |b| ^ (k - 1) := h
    _ ≤ |a - b| * k * M ^ (k - 1) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) hm _) (by positivity)
    _ = _ := by ring

section Sequence

/-! ### One portfolio that grows -/

variable {y : ℕ → β} {w s : β → ℝ} {W t p : ℝ} {th ph : ℕ → ℝ}

/-- **The one step everything rests on**: averages with fitted weights settle at the averages with the limits of the fitted numbers. -/
lemma tendsto_avg_om (h0 : 0 ≤ W) (h1 : W ≤ 1) (ht : 0 < t) (hp : 0 < p) (hw : ∀ b, 0 < w b) (hs : ∀ b, 0 ≤ s b)
    (hth : Tendsto th atTop (𝓝 t)) (hph : Tendsto ph atTop (𝓝 p)) (k : ℕ) {g : β → ℝ} {G L : ℝ}
    (hG : Tendsto (fun J => avg y J fun b => |g b|) atTop (𝓝 G))
    (hL : Tendsto (fun J => avg y J fun b => om t (w b) (pull W p (s b)) ^ k * g b) atTop (𝓝 L)) :
    Tendsto (fun J => avg y J fun b => om (th J) (w b) (pull W (ph J) (s b)) ^ k * g b) atTop (𝓝 L) := by
  set δ : ℕ → ℝ := fun J => k * (2 / t) ^ (k - 1) * (|th J - t| / (t * th J) + |ph J - p| / (th J * p)) with hδ
  have hδ0 : Tendsto δ atTop (𝓝 0) := by
    have a1 : Tendsto (fun J => |th J - t|) atTop (𝓝 0) := by simpa using (hth.sub_const t).abs
    have a2 : Tendsto (fun J => |ph J - p|) atTop (𝓝 0) := by simpa using (hph.sub_const p).abs
    have b1 := a1.div (hth.const_mul t) (by positivity)
    have b2 := a2.div (hth.mul_const p) (by positivity)
    simpa using (b1.add b2).const_mul (k * (2 / t) ^ (k - 1))
  refine tendsto_avg_of_close hδ0 ?_ hG hL
  filter_upwards [hth.eventually (lt_mem_nhds (half_lt_self ht)), hph.eventually (lt_mem_nhds hp)] with J h2 h3 b
  have t0 : 0 < th J := by linarith
  have hW : 0 ≤ 1 - W := by linarith
  have s1 : 0 ≤ pull W p (s b) := (mul_nonneg hW hp.le).trans (pull_ge h0 (hs b))
  have s2 : 0 ≤ pull W (ph J) (s b) := (mul_nonneg hW h3.le).trans (pull_ge h0 (hs b))
  obtain ⟨m1, m2⟩ := om_mem ht (hw b) s1
  obtain ⟨m3, m4⟩ := om_mem t0 (hw b) s2
  have l1 : 1 / t ≤ 2 / t := div_le_div_of_nonneg_right (by norm_num) ht.le
  have l2 : 1 / th J ≤ 2 / t := by rw [div_le_div_iff₀ t0 ht]; linarith
  rw [← sub_mul, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  refine (abs_pow_sub_le m3 (m4.trans l2) m1 (m2.trans l1) k).trans ?_
  exact mul_le_mul_of_nonneg_left (abs_om_sub_le h0 h1 ht t0 hp h3.le (hw b) (hs b)) (by positivity)

/-- The same with `τ̂² = 0`: volume over variance. -/
lemma tendsto_avg_om_zero {B : ℝ} (h0 : 0 ≤ W) (h1 : W < 1) (hp : 0 < p) (hw : ∀ b, 0 < w b ∧ w b ≤ B) (hs : ∀ b, 0 ≤ s b)
    (hph : Tendsto ph atTop (𝓝 p)) {g : β → ℝ} {G L : ℝ}
    (hG : Tendsto (fun J => avg y J fun b => |g b|) atTop (𝓝 G))
    (hL : Tendsto (fun J => avg y J fun b => om 0 (w b) (pull W p (s b)) * g b) atTop (𝓝 L)) :
    Tendsto (fun J => avg y J fun b => om 0 (w b) (pull W (ph J) (s b)) * g b) atTop (𝓝 L) := by
  have hW : 0 < 1 - W := by linarith
  have hδ0 : Tendsto (fun J => |ph J - p| * B / ((1 - W) * p * ph J)) atTop (𝓝 0) := by
    have a2 : Tendsto (fun J => |ph J - p| * B) atTop (𝓝 0) := by simpa using (hph.sub_const p).abs.mul_const B
    have a3 := a2.div (hph.const_mul ((1 - W) * p)) (by positivity)
    rw [zero_div] at a3; exact a3
  refine tendsto_avg_of_close hδ0 ?_ hG hL
  filter_upwards [hph.eventually (lt_mem_nhds hp)] with J h3 b
  have s1 := pull_ge (p := p) h0 (hs b)
  have s2 := pull_ge (p := ph J) h0 (hs b)
  have q1 : 0 < (1 - W) * p := by positivity
  have q2 : 0 < (1 - W) * ph J := by positivity
  have d1 : 0 < pull W p (s b) := by linarith
  have d2 : 0 < pull W (ph J) (s b) := by linarith
  have hB : 0 ≤ B := (hw b).1.le.trans (hw b).2
  rw [← sub_mul, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have e : om 0 (w b) (pull W (ph J) (s b)) - om 0 (w b) (pull W p (s b))
      = (p - ph J) * (w b * (1 - W) / (pull W (ph J) (s b) * pull W p (s b))) := by
    unfold om; rw [zero_mul, zero_add, zero_add]; field_simp; unfold pull; ring
  rw [e, abs_mul, abs_sub_comm, abs_of_nonneg (a := w b * (1 - W) / _) (by have := (hw b).1; positivity), mul_div_assoc (|ph J - p|)]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have k1 : ((1 - W) * ph J) * ((1 - W) * p) ≤ pull W (ph J) (s b) * pull W p (s b) := mul_le_mul s2 s1 q1.le d2.le
  calc w b * (1 - W) * ((1 - W) * p * ph J) = w b * (((1 - W) * ph J) * ((1 - W) * p)) := by ring
    _ ≤ B * (pull W (ph J) (s b) * pull W p (s b)) := mul_le_mul (hw b).2 k1 (by positivity) hB

end Sequence

/-! ### The fit -/

section Fit

variable (w x s μ : β → ℝ) (W : ℝ) (y : ℕ → β) (J : ℕ)

/-- The pooled variance per unit of volume: the plain mean of the own estimates (equal numbers of years). -/
noncomputable def pHat : ℝ := avg y J s

/-- The volume-weighted average of the own means. -/
noncomputable def volMean : ℝ := avg y J (fun b => w b * x b) / avg y J w

/-- Eq. (13)/(39) before the cut at zero, uncorrelated cohorts, pulled variances: `(Σ wⱼ(xⱼ − x̄)² − Σ(1 − wⱼ/Σw)σ̃ⱼ)/(Σw − Σw²/Σw)`, both parts divided by `J`. -/
noncomputable def tRaw : ℝ :=
  (avg y J (fun b => w b * (x b - volMean w x y J) ^ 2) - (avg y J (fun b => pull W (pHat s y J) (s b))
      - avg y J (fun b => w b * pull W (pHat s y J) (s b)) / (J * avg y J w)))
    / (avg y J w - avg y J (fun b => w b ^ 2) / (J * avg y J w))

/-- The average in the weights of the credibility factors (generalized least squares). -/
noncomputable def mHat (t p : ℝ) : ℝ :=
  avg y J (fun b => om t (w b) (pull W p (s b)) * x b) / avg y J (fun b => om t (w b) (pull W p (s b)))

/-- One step of MINQUE from `t`, uncorrelated cohorts: `(xᵀR²x − tr(R²Σ̃))/tr R²`, `R = Ω − Ω11ᵀΩ/1ᵀΩ1`, `Ω` diagonal with `ωⱼ = 1/(t + ṽⱼ)`, `Σ̃` with `ṽⱼ = σ̃ⱼ/wⱼ`; both
parts divided by `J`. -/
noncomputable def mqRaw (t p : ℝ) : ℝ :=
  let o : β → ℝ := fun b => om t (w b) (pull W p (s b))
  let v : β → ℝ := fun b => pull W p (s b) / w b
  let D := avg y J o
  (avg y J (fun b => o b ^ 2 * (x b - mHat w x s W y J t p) ^ 2)
      - (avg y J (fun b => o b ^ 2 * v b) - 2 * avg y J (fun b => o b ^ 3 * v b) / (J * D)
        + avg y J (fun b => o b ^ 2 * v b) * avg y J (fun b => o b ^ 2) / (J * D ^ 2)))
    / (avg y J (fun b => o b ^ 2) - 2 * avg y J (fun b => o b ^ 3) / (J * D) + avg y J (fun b => o b ^ 2) ^ 2 / (J * D ^ 2))

/-- The squared error of a cohort's rate `z x + (1 − z) c`, `z = w t/(w t + σ̃)`, times its volume. -/
noncomputable def sqErr (t p c : ℝ) (b : β) : ℝ :=
  w b * (t * om t (w b) (pull W p (s b)) * x b + (1 - t * om t (w b) (pull W p (s b))) * c - μ b) ^ 2

/-- **The whole fit's error in a portfolio of `J` cohorts**, volume-weighted, per cohort, for the level variance `t` and everything else fitted. -/
noncomputable def fitLoss (t : ℝ) : ℝ := avg y J (sqErr w x s μ W t (pHat s y J) (mHat w x s W y J t (pHat s y J)))

/-- Pulled variances, eq. (13)/(39) for `τ̂²`, cut at zero. -/
noncomputable def lossBS : ℝ := fitLoss w x s μ W y J (max (tRaw w x s W y J) 0)

/-- Pulled variances, one step of MINQUE from eq. (39), cut at zero: the package's default step for `τ̂²`. -/
noncomputable def lossMQ : ℝ := fitLoss w x s μ W y J (max (mqRaw w x s W y J (max (tRaw w x s W y J) 0) (pHat s y J)) 0)

end Fit

section Limits

variable [MeasurableSpace β] {ν : Measure β} [IsProbabilityMeasure ν] {w x s μ : β → ℝ} {W B : ℝ} {y : ℕ → β}

/-- The portfolio's average of `f` settles at its mean. -/
def Settles (y : ℕ → β) (ν : Measure β) (f : β → ℝ) : Prop := Tendsto (fun J => avg y J f) atTop (𝓝 (∫ b, f b ∂ν))

omit [IsProbabilityMeasure ν] in
/-- Strong law of large numbers for cohorts drawn independently from one law. -/
lemma ae_settles {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℕ → Ω → β} (hY : ∀ j, Measurable (Y j))
    (hind : Pairwise fun i j => IndepFun (Y i) (Y j) P) (hlaw : ∀ j, P.map (Y j) = ν) {f : β → ℝ} (hf : Measurable f) (hi : Integrable f ν) :
    ∀ᵐ ω ∂P, Settles (fun j => Y j ω) ν f := by
  have h0 : Integrable (fun ω => f (Y 0 ω)) P := by
    have := hi; rw [← hlaw 0] at this; exact this.comp_measurable (hY 0)
  have h := strong_law_ae_real (μ := P) (fun j ω => f (Y j ω)) h0 (fun i j hij => (hind hij).comp hf hf) fun j =>
    IdentDistrib.comp (u := f) ⟨(hY j).aemeasurable, (hY 0).aemeasurable, by rw [hlaw, hlaw]⟩ hf
  have e : ∫ ω, f (Y 0 ω) ∂P = ∫ b, f b ∂ν := by rw [← hlaw 0, integral_map (hY 0).aemeasurable hf.aestronglyMeasurable]
  filter_upwards [h] with ω hω
  rw [e] at hω; exact hω

/-- `f` is integrable with mean `a`. -/
def Mean (ν : Measure β) (f : β → ℝ) (a : ℝ) : Prop := Integrable f ν ∧ ∫ b, f b ∂ν = a

omit [IsProbabilityMeasure ν] in
lemma Mean.add {f g : β → ℝ} {a c : ℝ} (h : Mean ν f a) (k : Mean ν g c) : Mean ν (fun b => f b + g b) (a + c) :=
  ⟨h.1.add k.1, by rw [integral_add h.1 k.1, h.2, k.2]⟩
omit [IsProbabilityMeasure ν] in
lemma Mean.mul {f : β → ℝ} {a : ℝ} (h : Mean ν f a) (c : ℝ) : Mean ν (fun b => c * f b) (c * a) :=
  ⟨h.1.const_mul c, by rw [integral_const_mul, h.2]⟩
omit [IsProbabilityMeasure ν] in
lemma Mean.of {f g : β → ℝ} {a c : ℝ} (h : Mean ν f a) (e : ∀ b, g b = f b) (e' : c = a) : Mean ν g c := by
  rw [e', funext e]; exact h

/-- What a cohort is: a volume in `(0, B]`, an own mean and a level with second moments, an own variance estimate `s ≥ 0` with a mean `> 0`. Nothing on their law or dependence. -/
structure Cohort (ν : Measure β) (w x s μ : β → ℝ) (B : ℝ) : Prop where
  mw : Measurable w
  mx : Measurable x
  ms : Measurable s
  mμ : Measurable μ
  w0 : ∀ b, 0 < w b ∧ w b ≤ B
  x2 : MemLp x 2 ν
  μ2 : MemLp μ 2 ν
  s0 : ∀ b, 0 ≤ s b
  is : Integrable s ν
  p0 : 0 < ∫ b, s b ∂ν

/-- `g` and its products with the limiting weights settle. -/
def Good (y : ℕ → β) (ν : Measure β) (w s : β → ℝ) (W t : ℝ) (g : β → ℝ) : Prop :=
  Settles y ν (fun b => |g b|) ∧ ∀ k : ℕ, Settles y ν fun b => om t (w b) (pull W (∫ b, s b ∂ν) (s b)) ^ k * g b

/-- The products that a rate's error is made of. -/
def Parts (w x μ : β → ℝ) : Fin 9 → β → ℝ :=
  ![fun _ => 1, x, fun b => x b ^ 2, w, fun b => w b * x b, fun b => w b * x b ^ 2, fun b => w b * μ b, fun b => w b * (x b * μ b), fun b => w b * μ b ^ 2]

/-- Everything a portfolio must do for the limits below. -/
structure Typical (y : ℕ → β) (ν : Measure β) (w x s μ : β → ℝ) (W t : ℝ) : Prop where
  parts : ∀ i, Good y ν w s W t (Parts w x μ i)
  ps : Settles y ν s
  pws : Settles y ν fun b => w b * s b
  pw2 : Settles y ν fun b => w b ^ 2

variable {t : ℝ}

omit [IsProbabilityMeasure ν] in
lemma Cohort.meas_om (C : Cohort ν w x s μ B) (t p : ℝ) : Measurable fun b => om t (w b) (pull W p (s b)) := by
  have := C.mw; have := C.ms
  unfold om pull; fun_prop

omit [IsProbabilityMeasure ν] in
lemma Cohort.integrable_mul (C : Cohort ν w x s μ B) {g : β → ℝ} (hg : Integrable g ν) : Integrable (fun b => w b * g b) ν :=
  hg.bdd_mul (c := B) C.mw.aestronglyMeasurable (.of_forall fun b => by rw [Real.norm_eq_abs, abs_of_pos (C.w0 b).1]; exact (C.w0 b).2)

lemma Cohort.parts (C : Cohort ν w x s μ B) (i : Fin 9) : Measurable (Parts w x μ i) ∧ Integrable (Parts w x μ i) ν := by
  have mw := C.mw; have mx := C.mx; have mm := C.mμ
  have ix := C.x2.integrable one_le_two
  have iw : Integrable w ν := by simpa using C.integrable_mul (integrable_const (1 : ℝ))
  fin_cases i
  · exact ⟨measurable_const, integrable_const _⟩
  · exact ⟨mx, ix⟩
  · exact ⟨mx.pow_const 2, C.x2.integrable_sq⟩
  · exact ⟨mw, iw⟩
  · exact ⟨mw.mul mx, C.integrable_mul ix⟩
  · exact ⟨mw.mul (mx.pow_const 2), C.integrable_mul C.x2.integrable_sq⟩
  · exact ⟨mw.mul mm, C.integrable_mul (C.μ2.integrable one_le_two)⟩
  · exact ⟨mw.mul (mx.mul mm), C.integrable_mul (C.x2.integrable_mul C.μ2)⟩
  · exact ⟨mw.mul (mm.pow_const 2), C.integrable_mul C.μ2.integrable_sq⟩

omit [IsProbabilityMeasure ν] in
/-- The limiting weight is bounded: by `1/t`, or for `t = 0` through the pool. -/
lemma Cohort.om_bdd (C : Cohort ν w x s μ B) (h0 : 0 ≤ W) (h1 : W < 1) (ht : 0 ≤ t) :
    ∃ M, ∀ b, 0 ≤ om t (w b) (pull W (∫ b, s b ∂ν) (s b)) ∧ om t (w b) (pull W (∫ b, s b ∂ν) (s b)) ≤ M := by
  have hp : 0 < (1 - W) * ∫ b, s b ∂ν := mul_pos (by linarith) C.p0
  refine ⟨B / ((1 - W) * ∫ b, s b ∂ν), fun b => ?_⟩
  have a := pull_ge (p := ∫ b, s b ∂ν) h0 (C.s0 b)
  have c := mul_nonneg ht (C.w0 b).1.le
  exact ⟨div_nonneg (C.w0 b).1.le (by linarith), div_le_div₀ ((C.w0 b).1.le.trans (C.w0 b).2) (C.w0 b).2 hp (by linarith)⟩

/-- **Almost every portfolio of independent cohorts is typical.** -/
lemma ae_typical {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℕ → Ω → β} (hY : ∀ j, Measurable (Y j))
    (hind : Pairwise fun i j => IndepFun (Y i) (Y j) P) (hlaw : ∀ j, P.map (Y j) = ν) (C : Cohort ν w x s μ B) (h0 : 0 ≤ W) (h1 : W < 1) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂P, Typical (fun j => Y j ω) ν w x s μ W t := by
  obtain ⟨M, hM⟩ := C.om_bdd h0 h1 ht
  have S := fun {f : β → ℝ} (hf : Measurable f) (hi : Integrable f ν) => ae_settles hY hind hlaw hf hi
  have mo := C.meas_om (W := W) t (∫ b, s b ∂ν)
  have a1 : ∀ᵐ ω ∂P, ∀ i, Good (fun j => Y j ω) ν w s W t (Parts w x μ i) := by
    rw [ae_all_iff]; intro i
    obtain ⟨m, hi⟩ := C.parts i
    refine (S (_root_.measurable_abs.comp m) hi.abs).and (ae_all_iff.2 fun k => S ((mo.pow_const k).mul m) ?_)
    refine hi.bdd_mul (c := M ^ k) (mo.pow_const k).aestronglyMeasurable (.of_forall fun b => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hM b).1 k)]
    exact pow_le_pow_left₀ (hM b).1 (hM b).2 k
  have iw := (C.parts 3).2
  filter_upwards [a1, S C.ms C.is, S (C.mw.mul C.ms) (C.integrable_mul C.is), S (C.mw.pow_const 2) (by
    have := C.integrable_mul iw
    refine this.congr (.of_forall fun b => ?_)
    simp [Parts, sq])] with ω b1 b2 b3 b4
  exact ⟨b1, b2, b3, b4⟩

section Fixed

variable {th ph : ℕ → ℝ}

omit [IsProbabilityMeasure ν] in
lemma Typical.weighted (h : Typical y ν w x s μ W t) (C : Cohort ν w x s μ B) (h0 : 0 ≤ W) (h1 : W < 1) (ht : 0 < t)
    (hth : Tendsto th atTop (𝓝 t)) (hph : Tendsto ph atTop (𝓝 (∫ b, s b ∂ν))) (k : ℕ) (i : Fin 9) :
    Tendsto (fun J => avg y J fun b => om (th J) (w b) (pull W (ph J) (s b)) ^ k * Parts w x μ i b) atTop
      (𝓝 (∫ b, om t (w b) (pull W (∫ b, s b ∂ν) (s b)) ^ k * Parts w x μ i b ∂ν)) :=
  tendsto_avg_om h0 h1.le ht C.p0 (fun b => (C.w0 b).1) C.s0 hth hph k (h.parts i).1 ((h.parts i).2 k)

/-- The limit of the average that a fit uses: the mean of the own means, weighted by credibility. With own variances in the weights it need not be the mean level. -/
noncomputable def mLim (ν : Measure β) (w x s : β → ℝ) (W t : ℝ) : ℝ :=
  (∫ b, om t (w b) (pull W (∫ b, s b ∂ν) (s b)) * x b ∂ν) / ∫ b, om t (w b) (pull W (∫ b, s b ∂ν) (s b)) ∂ν

/-- The limit of eq. (13)/(39). -/
noncomputable def tLim (ν : Measure β) (w x s : β → ℝ) : ℝ :=
  (∫ b, w b * x b ^ 2 ∂ν - (∫ b, w b * x b ∂ν) ^ 2 / (∫ b, w b ∂ν) - ∫ b, s b ∂ν) / ∫ b, w b ∂ν

/-- The limit of one MINQUE step from `t`. -/
noncomputable def mqLim (ν : Measure β) (w x s : β → ℝ) (W t : ℝ) : ℝ :=
  let o : β → ℝ := fun b => om t (w b) (pull W (∫ b, s b ∂ν) (s b))
  (∫ b, o b ^ 2 * x b ^ 2 ∂ν - 2 * mLim ν w x s W t * ∫ b, o b ^ 2 * x b ∂ν + mLim ν w x s W t ^ 2 * ∫ b, o b ^ 2 ∂ν
    - (∫ b, o b ∂ν - t * ∫ b, o b ^ 2 ∂ν)) / ∫ b, o b ^ 2 ∂ν

omit [IsProbabilityMeasure ν] in
lemma Cohort.om_pos (C : Cohort ν w x s μ B) (h0 : 0 ≤ W) (h1 : W < 1) (ht : 0 ≤ t) {p : ℝ} (hp : 0 < p) (b : β) : 0 < om t (w b) (pull W p (s b)) := by
  have a := pull_ge (p := p) h0 (C.s0 b)
  have := mul_pos (by linarith : 0 < 1 - W) hp
  exact div_pos (C.w0 b).1 (by linarith [mul_nonneg ht (C.w0 b).1.le])

lemma Cohort.integral_om_pow_pos (C : Cohort ν w x s μ B) (h0 : 0 ≤ W) (h1 : W < 1) (ht : 0 ≤ t) (k : ℕ) :
    0 < ∫ b, om t (w b) (pull W (∫ b, s b ∂ν) (s b)) ^ k ∂ν := by
  obtain ⟨M, hM⟩ := C.om_bdd h0 h1 ht
  have hi : Integrable (fun b => om t (w b) (pull W (∫ b, s b ∂ν) (s b)) ^ k) ν :=
    Integrable.of_bound (C := M ^ k) ((C.meas_om t _).pow_const k).aestronglyMeasurable (.of_forall fun b => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hM b).1 k)]; exact pow_le_pow_left₀ (hM b).1 (hM b).2 k)
  have hpos := fun b => pow_pos (C.om_pos h0 h1 ht C.p0 b) k
  rw [integral_pos_iff_support_of_nonneg (fun b => (hpos b).le) hi]
  have : Function.support (fun b => om t (w b) (pull W (∫ b, s b ∂ν) (s b)) ^ k) = Set.univ := by
    ext b; simpa using (hpos b).ne'
  rw [this]; simp

lemma Typical.tendsto_mHat (h : Typical y ν w x s μ W t) (C : Cohort ν w x s μ B) (h0 : 0 ≤ W) (h1 : W < 1) (ht : 0 < t)
    (hth : Tendsto th atTop (𝓝 t)) (hph : Tendsto ph atTop (𝓝 (∫ b, s b ∂ν))) :
    Tendsto (fun J => mHat w x s W y J (th J) (ph J)) atTop (𝓝 (mLim ν w x s W t)) := by
  have a := h.weighted C h0 h1 ht hth hph 1 1
  have b := h.weighted C h0 h1 ht hth hph 1 0
  have p := C.integral_om_pow_pos (t := t) h0 h1 ht.le 1
  simp only [Parts, Matrix.cons_val_zero, Matrix.cons_val_one, pow_one, mul_one] at a b p
  exact a.div b p.ne'

omit [MeasurableSpace β] in
lemma avg_sqErr (t p c : ℝ) (J : ℕ) : avg y J (sqErr w x s μ W t p c) =
    let A := fun (k : ℕ) (i : Fin 9) => avg y J fun b => om t (w b) (pull W p (s b)) ^ k * Parts w x μ i b
    t ^ 2 * A 2 5 + (-2 * t ^ 2 * c) * A 2 4 + t ^ 2 * c ^ 2 * A 2 3 + 2 * t * c * A 1 4 + (-2 * t) * A 1 7 + (-2 * t * c ^ 2) * A 1 3
      + 2 * t * c * A 1 6 + c ^ 2 * A 0 3 + (-2 * c) * A 0 6 + A 0 8 := by
  simp only [← avg_const_mul, ← avg_add]
  congr 1; funext b
  simp only [sqErr, Parts, Matrix.cons_val]
  ring

/-- **The error of a fit whose average, pool and `τ̂²` settle** is, for many cohorts, that of the rule with the limits put in. -/
theorem Typical.tendsto_sqErr (h : Typical y ν w x s μ W t) (C : Cohort ν w x s μ B) (h0 : 0 ≤ W) (h1 : W < 1) (ht : 0 < t)
    (hth : Tendsto th atTop (𝓝 t)) (hph : Tendsto ph atTop (𝓝 (∫ b, s b ∂ν))) {ch : ℕ → ℝ} {c : ℝ} (hch : Tendsto ch atTop (𝓝 c)) :
    Tendsto (fun J => avg y J (sqErr w x s μ W (th J) (ph J) (ch J))) atTop (𝓝 (∫ b, sqErr w x s μ W t (∫ b, s b ∂ν) c b ∂ν)) := by
  have key : ∀ {th ph ch : ℕ → ℝ}, Tendsto th atTop (𝓝 t) → Tendsto ph atTop (𝓝 (∫ b, s b ∂ν)) → Tendsto ch atTop (𝓝 c) →
      Tendsto (fun J => avg y J (sqErr w x s μ W (th J) (ph J) (ch J))) atTop
        (𝓝 (let A := fun (k : ℕ) (i : Fin 9) => ∫ b, om t (w b) (pull W (∫ b, s b ∂ν) (s b)) ^ k * Parts w x μ i b ∂ν
          t ^ 2 * A 2 5 + (-2 * t ^ 2 * c) * A 2 4 + t ^ 2 * c ^ 2 * A 2 3 + 2 * t * c * A 1 4 + (-2 * t) * A 1 7 + (-2 * t * c ^ 2) * A 1 3
            + 2 * t * c * A 1 6 + c ^ 2 * A 0 3 + (-2 * c) * A 0 6 + A 0 8)) := by
    intro th ph ch hth hph hch
    simp only [avg_sqErr]
    have A := h.weighted C h0 h1 ht hth hph
    exact ((((((((((hth.pow 2).mul (A 2 5)).add ((((hth.pow 2).const_mul (-2)).mul hch).mul (A 2 4))).add (((hth.pow 2).mul (hch.pow 2)).mul (A 2 3))).add
      (((hth.const_mul 2).mul hch).mul (A 1 4))).add ((hth.const_mul (-2)).mul (A 1 7))).add (((hth.const_mul (-2)).mul (hch.pow 2)).mul (A 1 3))).add
      (((hth.const_mul 2).mul hch).mul (A 1 6))).add ((hch.pow 2).mul (A 0 3))).add ((hch.const_mul (-2)).mul (A 0 6))).add (A 0 8)
  have k1 := key hth hph hch
  -- the limit is the mean of the limiting error, by the same expansion
  convert k1 using 2
  obtain ⟨M, hM⟩ := C.om_bdd h0 h1 ht.le
  have I : ∀ (k : ℕ) (i : Fin 9), Integrable (fun b => om t (w b) (pull W (∫ b, s b ∂ν) (s b)) ^ k * Parts w x μ i b) ν := fun k i =>
    (C.parts i).2.bdd_mul (c := M ^ k) ((C.meas_om t _).pow_const k).aestronglyMeasurable (.of_forall fun b => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hM b).1 k)]; exact pow_le_pow_left₀ (hM b).1 (hM b).2 k)
  have A : ∀ k i, Mean ν (fun b => om t (w b) (pull W (∫ b, s b ∂ν) (s b)) ^ k * Parts w x μ i b) _ := fun k i => ⟨I k i, rfl⟩
  exact ((((((((((((A 2 5).mul (t ^ 2)).add ((A 2 4).mul (-2 * t ^ 2 * c))).add ((A 2 3).mul (t ^ 2 * c ^ 2))).add ((A 1 4).mul (2 * t * c))).add
    ((A 1 7).mul (-2 * t))).add ((A 1 3).mul (-2 * t * c ^ 2))).add ((A 1 6).mul (2 * t * c))).add ((A 0 3).mul (c ^ 2))).add ((A 0 6).mul (-2 * c))).add
    (A 0 8)).of (fun b => by simp only [sqErr, Parts, Matrix.cons_val]; ring) rfl).2

/-- Eq. (13)/(39) settles, whatever the pull. -/
theorem Typical.tendsto_tRaw (h : Typical y ν w x s μ W t) (C : Cohort ν w x s μ B) :
    Tendsto (fun J => tRaw w x s W y J) atTop (𝓝 (tLim ν w x s)) := by
  have g := fun i => by simpa only [pow_zero, one_mul] using (h.parts i).2 0
  have a1 : Tendsto (fun J => avg y J w) atTop (𝓝 (∫ b, w b ∂ν)) := g 3
  have a2 : Tendsto (fun J => avg y J fun b => w b * x b) atTop (𝓝 (∫ b, w b * x b ∂ν)) := g 4
  have a3 : Tendsto (fun J => avg y J fun b => w b * x b ^ 2) atTop (𝓝 (∫ b, w b * x b ^ 2 ∂ν)) := g 5
  have a0 : Tendsto (fun J => avg y J fun _ => (1 : ℝ)) atTop (𝓝 1) := by simpa [Settles, Parts] using g 0
  have hs : Tendsto (fun J => pHat s y J) atTop (𝓝 (∫ b, s b ∂ν)) := h.ps
  have w0 : 0 < ∫ b, w b ∂ν := by
    have iw : Integrable w ν := (C.parts 3).2
    rw [integral_pos_iff_support_of_nonneg (fun b => (C.w0 b).1.le) iw]
    have : Function.support w = Set.univ := by ext b; simpa using (C.w0 b).1.ne'
    rw [this]; simp
  have hm : Tendsto (fun J => volMean w x y J) atTop (𝓝 ((∫ b, w b * x b ∂ν) / ∫ b, w b ∂ν)) := a2.div a1 w0.ne'
  have small : ∀ {f : ℕ → ℝ} {l : ℝ}, Tendsto f atTop (𝓝 l) → Tendsto (fun J : ℕ => f J / (J * avg y J w)) atTop (𝓝 0) := fun {f l} hf => by
    have := (hf.div a1 w0.ne').mul tendsto_one_div_atTop_nhds_zero_nat
    rw [mul_zero] at this
    refine this.congr fun J => ?_
    simp only [Pi.div_apply]; rw [div_mul_div_comm, mul_one, mul_comm (avg y J w)]
  have b1 : Tendsto (fun J => avg y J fun b => pull W (pHat s y J) (s b)) atTop (𝓝 (∫ b, s b ∂ν)) := by
    have : ∀ J, avg y J (fun b => pull W (pHat s y J) (s b)) = W * avg y J s + (1 - W) * pHat s y J * avg y J (fun _ => 1) := fun J => by
      simp only [← avg_const_mul, ← avg_add, pull, mul_one]
    simp only [this]
    have := (h.ps.const_mul W).add ((hs.const_mul (1 - W)).mul a0)
    convert this using 2; ring
  have b2 : Tendsto (fun J => avg y J fun b => w b * pull W (pHat s y J) (s b)) atTop
      (𝓝 (W * ∫ b, w b * s b ∂ν + (1 - W) * (∫ b, s b ∂ν) * ∫ b, w b ∂ν)) := by
    have : ∀ J, avg y J (fun b => w b * pull W (pHat s y J) (s b)) = W * avg y J (fun b => w b * s b) + (1 - W) * pHat s y J * avg y J w := fun J => by
      simp only [← avg_const_mul, ← avg_add, pull]; congr 1; funext b; ring
    simp only [this]
    exact (h.pws.const_mul W).add ((hs.const_mul (1 - W)).mul a1)
  have b3 : Tendsto (fun J => avg y J fun b => w b * (x b - volMean w x y J) ^ 2) atTop
      (𝓝 (∫ b, w b * x b ^ 2 ∂ν - (∫ b, w b * x b ∂ν) ^ 2 / ∫ b, w b ∂ν)) := by
    have : ∀ J, avg y J (fun b => w b * (x b - volMean w x y J) ^ 2)
        = avg y J (fun b => w b * x b ^ 2) + (-2 * volMean w x y J) * avg y J (fun b => w b * x b) + volMean w x y J ^ 2 * avg y J w := fun J => by
      simp only [← avg_const_mul, ← avg_add]; congr 1; funext b; ring
    simp only [this]
    have := (a3.add ((hm.const_mul (-2)).mul a2)).add ((hm.pow 2).mul a1)
    convert this using 2; field_simp; ring
  have num := b3.sub (b1.sub (small b2))
  have den := a1.sub (small h.pw2)
  simp only [sub_zero] at num den
  exact num.div den w0.ne'

/-- One MINQUE step with pulled variances settles too, but not at the same place. -/
theorem Typical.tendsto_mqRaw (h : Typical y ν w x s μ W t) (C : Cohort ν w x s μ B) (h0 : 0 ≤ W) (h1 : W < 1) (ht : 0 < t)
    (hth : Tendsto th atTop (𝓝 t)) (hph : Tendsto ph atTop (𝓝 (∫ b, s b ∂ν))) (hph0 : ∀ J, 0 ≤ ph J) :
    Tendsto (fun J => mqRaw w x s W y J (th J) (ph J)) atTop (𝓝 (mqLim ν w x s W t)) := by
  have A := h.weighted C h0 h1 ht hth hph
  have hm := h.tendsto_mHat C h0 h1 ht hth hph
  have a1 := A 1 0; have a2 := A 2 0; have a3 := A 3 0; have a4 := A 2 1; have a5 := A 2 2
  simp only [Parts, Matrix.cons_val, pow_one, mul_one] at a1 a2 a3 a4 a5
  have p1 := C.integral_om_pow_pos (t := t) h0 h1 ht.le 1
  have p2 := C.integral_om_pow_pos (t := t) h0 h1 ht.le 2
  simp only [pow_one] at p1
  have inv : Tendsto (fun J : ℕ => (1 : ℝ) / J) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  -- `ω²ṽ = ω − tω²`, since `ω(t + ṽ) = 1`
  have ov : ∀ᶠ J in atTop, ∀ (k : ℕ) (b : β), om (th J) (w b) (pull W (ph J) (s b)) ^ (k + 1) * (pull W (ph J) (s b) / w b)
      = om (th J) (w b) (pull W (ph J) (s b)) ^ k - th J * om (th J) (w b) (pull W (ph J) (s b)) ^ (k + 1) := by
    filter_upwards [hth.eventually (lt_mem_nhds ht)] with J hJ k b
    have := (C.w0 b).1
    have q : 0 ≤ pull W (ph J) (s b) := (mul_nonneg (by linarith) (hph0 J)).trans (pull_ge h0 (C.s0 b))
    have d : 0 < th J * w b + pull W (ph J) (s b) := by nlinarith [mul_pos hJ this]
    have e : om (th J) (w b) (pull W (ph J) (s b)) * (pull W (ph J) (s b) / w b) = 1 - th J * om (th J) (w b) (pull W (ph J) (s b)) := by
      unfold om; field_simp; ring
    rw [pow_succ, mul_assoc, e]; ring
  have v2 : Tendsto (fun J => avg y J fun b => om (th J) (w b) (pull W (ph J) (s b)) ^ 2 * (pull W (ph J) (s b) / w b)) atTop
      (𝓝 (∫ b, om t (w b) (pull W (∫ b, s b ∂ν) (s b)) ∂ν - t * ∫ b, om t (w b) (pull W (∫ b, s b ∂ν) (s b)) ^ 2 ∂ν)) := by
    refine (a1.sub (hth.mul a2)).congr' ?_
    filter_upwards [ov] with J hJ
    rw [← avg_const_mul, ← avg_sub]; congr 1; funext b; simpa using (hJ 1 b).symm
  have v3 : Tendsto (fun J => avg y J fun b => om (th J) (w b) (pull W (ph J) (s b)) ^ 3 * (pull W (ph J) (s b) / w b)) atTop
      (𝓝 (∫ b, om t (w b) (pull W (∫ b, s b ∂ν) (s b)) ^ 2 ∂ν - t * ∫ b, om t (w b) (pull W (∫ b, s b ∂ν) (s b)) ^ 3 ∂ν)) := by
    refine (a2.sub (hth.mul a3)).congr' ?_
    filter_upwards [ov] with J hJ
    rw [← avg_const_mul, ← avg_sub]; congr 1; funext b; exact (hJ 2 b).symm
  have sq0 : Tendsto (fun J => avg y J fun b => om (th J) (w b) (pull W (ph J) (s b)) ^ 2 * (x b - mHat w x s W y J (th J) (ph J)) ^ 2) atTop
      (𝓝 (∫ b, om t (w b) (pull W (∫ b, s b ∂ν) (s b)) ^ 2 * x b ^ 2 ∂ν
        - 2 * mLim ν w x s W t * ∫ b, om t (w b) (pull W (∫ b, s b ∂ν) (s b)) ^ 2 * x b ∂ν
        + mLim ν w x s W t ^ 2 * ∫ b, om t (w b) (pull W (∫ b, s b ∂ν) (s b)) ^ 2 ∂ν)) := by
    refine ((a5.sub ((hm.const_mul 2).mul a4)).add ((hm.pow 2).mul a2)).congr fun J => ?_
    simp only [← avg_const_mul, ← avg_sub, ← avg_add]; congr 1; funext b; ring
  have t1 := ((v3.const_mul 2).div a1 p1.ne').mul inv
  have t2 := ((v2.mul a2).div (a1.pow 2) (pow_pos p1 2).ne').mul inv
  have t3 := ((a3.const_mul 2).div a1 p1.ne').mul inv
  have t4 := ((a2.pow 2).div (a1.pow 2) (pow_pos p1 2).ne').mul inv
  rw [mul_zero] at t1 t2 t3 t4
  have num := sq0.sub ((v2.sub t1).add t2)
  have den := (a2.sub t3).add t4
  rw [sub_zero, add_zero] at num den
  refine (num.div den p2.ne').congr fun J => ?_
  simp only [mqRaw, Pi.div_apply, div_mul_div_comm, mul_one, mul_comm (J : ℝ)]

lemma tendsto_cut {f : ℕ → ℝ} {t : ℝ} (h : Tendsto f atTop (𝓝 t)) (ht : 0 < t) : Tendsto (fun J => max (f J) 0) atTop (𝓝 t) := by
  refine h.congr' ?_
  filter_upwards [h.eventually (lt_mem_nhds ht)] with J hJ using (max_eq_left hJ.le).symm

/-- **The whole fit with pulled variances and eq. (13)/(39)**, many cohorts. -/
theorem Typical.tendsto_lossBS (h : Typical y ν w x s μ W (tLim ν w x s)) (C : Cohort ν w x s μ B) (h0 : 0 ≤ W) (h1 : W < 1) (ht : 0 < tLim ν w x s) :
    Tendsto (fun J => lossBS w x s μ W y J) atTop
      (𝓝 (∫ b, sqErr w x s μ W (tLim ν w x s) (∫ b, s b ∂ν) (mLim ν w x s W (tLim ν w x s)) b ∂ν)) := by
  have hth : Tendsto (fun J => max (tRaw w x s W y J) 0) atTop (𝓝 (tLim ν w x s)) := tendsto_cut (h.tendsto_tRaw C) ht
  exact h.tendsto_sqErr C h0 h1 ht hth h.ps (h.tendsto_mHat C h0 h1 ht hth h.ps)

omit [IsProbabilityMeasure ν] in
lemma Cohort.pHat_nonneg (C : Cohort ν w x s μ B) (y : ℕ → β) (J : ℕ) : 0 ≤ pHat s y J :=
  div_nonneg (sum_nonneg fun _ _ => C.s0 _) (Nat.cast_nonneg _)

lemma Typical.tendsto_mq (h : Typical y ν w x s μ W (tLim ν w x s)) (C : Cohort ν w x s μ B) (h0 : 0 ≤ W) (h1 : W < 1) (ht : 0 < tLim ν w x s) :
    Tendsto (fun J => mqRaw w x s W y J (max (tRaw w x s W y J) 0) (pHat s y J)) atTop (𝓝 (mqLim ν w x s W (tLim ν w x s))) := by
  have hth : Tendsto (fun J => max (tRaw w x s W y J) 0) atTop (𝓝 (tLim ν w x s)) := tendsto_cut (h.tendsto_tRaw C) ht
  exact h.tendsto_mqRaw C h0 h1 ht hth h.ps (C.pHat_nonneg y)

/-- **The whole fit with pulled variances and one MINQUE step**, many cohorts, when the step does not end below zero. -/
theorem Typical.tendsto_lossMQ (h : Typical y ν w x s μ W (tLim ν w x s)) (h' : Typical y ν w x s μ W (mqLim ν w x s W (tLim ν w x s)))
    (C : Cohort ν w x s μ B) (h0 : 0 ≤ W) (h1 : W < 1) (ht : 0 < tLim ν w x s) (hq : 0 < mqLim ν w x s W (tLim ν w x s)) :
    Tendsto (fun J => lossMQ w x s μ W y J) atTop
      (𝓝 (∫ b, sqErr w x s μ W (mqLim ν w x s W (tLim ν w x s)) (∫ b, s b ∂ν) (mLim ν w x s W (mqLim ν w x s W (tLim ν w x s))) b ∂ν)) := by
  have hth : Tendsto (fun J => max (mqRaw w x s W y J (max (tRaw w x s W y J) 0) (pHat s y J)) 0) atTop (𝓝 (mqLim ν w x s W (tLim ν w x s))) := tendsto_cut (h.tendsto_mq C h0 h1 ht) hq
  exact h'.tendsto_sqErr C h0 h1 hq hth h.ps (h'.tendsto_mHat C h0 h1 hq hth h.ps)

/-- **When the MINQUE step ends below zero**, every cohort is charged the average: all credibility is lost. -/
theorem Typical.tendsto_lossMQ_zero (h : Typical y ν w x s μ W (tLim ν w x s)) (h' : Typical y ν w x s μ W 0)
    (C : Cohort ν w x s μ B) (h0 : 0 ≤ W) (h1 : W < 1) (ht : 0 < tLim ν w x s) (hq : mqLim ν w x s W (tLim ν w x s) < 0) :
    Tendsto (fun J => lossMQ w x s μ W y J) atTop (𝓝 (∫ b, w b * (mLim ν w x s W 0 - μ b) ^ 2 ∂ν)) := by
  have hz : ∀ᶠ J in atTop, max (mqRaw w x s W y J (max (tRaw w x s W y J) 0) (pHat s y J)) 0 = 0 := by
    filter_upwards [(h.tendsto_mq C h0 h1 ht).eventually (gt_mem_nhds hq)] with J hJ using max_eq_right hJ.le
  have a := tendsto_avg_om_zero h0 h1 C.p0 C.w0 C.s0 h.ps (h'.parts 1).1 (by have := (h'.parts 1).2 1; simp only [pow_one] at this; exact this)
  have b := tendsto_avg_om_zero h0 h1 C.p0 C.w0 C.s0 h.ps (h'.parts 0).1 (by have := (h'.parts 0).2 1; simp only [pow_one] at this; exact this)
  have p := C.integral_om_pow_pos (t := 0) h0 h1 le_rfl 1
  simp only [Parts, Matrix.cons_val_zero, Matrix.cons_val_one, pow_one, mul_one] at a b p
  have hm : Tendsto (fun J => mHat w x s W y J 0 (pHat s y J)) atTop (𝓝 (mLim ν w x s W 0)) := a.div b p.ne'
  have g := fun i => by simpa only [pow_zero, one_mul] using (h.parts i).2 0
  have g3 : Tendsto (fun J => avg y J w) atTop (𝓝 (∫ b, w b ∂ν)) := g 3
  have g6 : Tendsto (fun J => avg y J fun b => w b * μ b) atTop (𝓝 (∫ b, w b * μ b ∂ν)) := g 6
  have g8 : Tendsto (fun J => avg y J fun b => w b * μ b ^ 2) atTop (𝓝 (∫ b, w b * μ b ^ 2 ∂ν)) := g 8
  have i3 : Integrable w ν := (C.parts 3).2
  have i6 : Integrable (fun b => w b * μ b) ν := (C.parts 6).2
  have i8 : Integrable (fun b => w b * μ b ^ 2) ν := (C.parts 8).2
  have e : ∀ c, ∫ b, w b * (c - μ b) ^ 2 ∂ν = c ^ 2 * ∫ b, w b ∂ν + (-2 * c) * ∫ b, w b * μ b ∂ν + ∫ b, w b * μ b ^ 2 ∂ν := fun c =>
    ((((Mean.mul ⟨i3, rfl⟩ (c ^ 2)).add (Mean.mul ⟨i6, rfl⟩ (-2 * c))).add ⟨i8, rfl⟩).of (fun b => by ring) rfl).2
  rw [e]
  refine ((((hm.pow 2).mul g3).add ((hm.const_mul (-2)).mul g6)).add g8).congr' ?_
  filter_upwards [hz] with J hJ
  simp only [lossMQ, fitLoss, hJ, ← avg_const_mul, ← avg_add]
  congr 1; funext b; simp only [sqErr]; ring

end Fixed

/-! ### Full pooling: the ceiling holds for the whole fit -/

/-- The credibility model with unequal volumes, first and second moments only: level `μ = m + θ`, own mean `x = μ + ε`; given the volume, `θ` and `ε` have mean zero and are uncorrelated,
`θ` has variance `τ²`, and `w ε²` has the mean of `n`, the cohort's true noise variance per unit of volume, which may differ between cohorts and depend on the volume. The own estimates are
right on average over the portfolio. -/
structure Moments (ν : Measure β) (w x s μ n : β → ℝ) (m τ2 : ℝ) : Prop where
  θ1 : ∀ f : ℝ → ℝ, Measurable f → (∃ M, ∀ b, |f (w b)| ≤ M) → ∫ b, f (w b) * (μ b - m) ∂ν = 0
  ε1 : ∀ f : ℝ → ℝ, Measurable f → (∃ M, ∀ b, |f (w b)| ≤ M) → ∫ b, f (w b) * (x b - μ b) ∂ν = 0
  θε : ∀ f : ℝ → ℝ, Measurable f → (∃ M, ∀ b, |f (w b)| ≤ M) → ∫ b, f (w b) * ((μ b - m) * (x b - μ b)) ∂ν = 0
  θ2 : ∀ f : ℝ → ℝ, Measurable f → (∃ M, ∀ b, |f (w b)| ≤ M) → ∫ b, f (w b) * (μ b - m) ^ 2 ∂ν = τ2 * ∫ b, f (w b) ∂ν
  ε2 : ∀ f : ℝ → ℝ, Measurable f → (∃ M, ∀ b, |f (w b)| ≤ M) → ∫ b, f (w b) * (w b * (x b - μ b) ^ 2) ∂ν = ∫ b, f (w b) * n b ∂ν
  n0 : ∀ b, 0 < n b
  «in» : Integrable n ν
  sn : ∫ b, s b ∂ν = ∫ b, n b ∂ν

variable {n : β → ℝ} {m τ2 : ℝ}

section Pooled

variable (C : Cohort ν w x s μ B) (M : Moments ν w x s μ n m τ2)
include C M

omit M in
lemma w_pos : 0 < ∫ b, w b ∂ν := by
  have iw : Integrable w ν := (C.parts 3).2
  rw [integral_pos_iff_support_of_nonneg (fun b => (C.w0 b).1.le) iw]
  have : Function.support w = Set.univ := by ext b; simpa using (C.w0 b).1.ne'
  rw [this]; simp

omit [IsProbabilityMeasure ν] M in
/-- A bounded function of the volume times a second-moment variable. -/
lemma integrable_fw {f : ℝ → ℝ} (hf : Measurable f) (hb : ∃ M, ∀ b, |f (w b)| ≤ M) {g : β → ℝ} (hg : Integrable g ν) : Integrable (fun b => f (w b) * g b) ν := by
  obtain ⟨K, hK⟩ := hb
  exact hg.bdd_mul (c := K) (hf.comp C.mw).aestronglyMeasurable (.of_forall fun b => by rw [Real.norm_eq_abs]; exact hK b)

/-- Eq. (13)/(39) settles at `τ²`, however the true noise variances differ. -/
theorem tLim_eq : tLim ν w x s = τ2 := by
  have bw : ∃ M, ∀ b, |(id : ℝ → ℝ) (w b)| ≤ M := ⟨B, fun b => by rw [id, abs_of_pos (C.w0 b).1]; exact (C.w0 b).2⟩
  have b1 : ∃ M, ∀ b, |(fun _ : ℝ => (1 : ℝ)) (w b)| ≤ M := ⟨1, fun b => by simp⟩
  have hθ : MemLp (fun b => μ b - m) 2 ν := C.μ2.sub (memLp_const m)
  have hε : MemLp (fun b => x b - μ b) 2 ν := C.x2.sub C.μ2
  have F := fun {g : β → ℝ} (hg : Integrable g ν) => integrable_fw C measurable_id bw hg
  have iw : Integrable w ν := (C.parts 3).2
  have p := w_pos C
  have q1 := M.θ1 _ measurable_id bw; have q2 := M.ε1 _ measurable_id bw; have q3 := M.θε _ measurable_id bw; have q4 := M.θ2 _ measurable_id bw
  have q5 := M.ε2 _ measurable_const b1
  have j1 := F (hθ.integrable one_le_two); have j2 := F (hε.integrable one_le_two)
  have j3 := F (hθ.integrable_mul hε); have j4 := F hθ.integrable_sq; have j5 := F hε.integrable_sq
  simp only [id, one_mul] at q1 q2 q3 q4 q5 j1 j2 j3 j4 j5
  have m0 : Mean ν w (∫ b, w b ∂ν) := ⟨iw, rfl⟩
  have m1 : Mean ν (fun b => w b * (μ b - m)) 0 := ⟨j1, q1⟩
  have m2 : Mean ν (fun b => w b * (x b - μ b)) 0 := ⟨j2, q2⟩
  have m3 : Mean ν (fun b => w b * ((μ b - m) * (x b - μ b))) 0 := ⟨j3, q3⟩
  have m4 : Mean ν (fun b => w b * (μ b - m) ^ 2) _ := ⟨j4, q4⟩
  have m5 : Mean ν (fun b => w b * (x b - μ b) ^ 2) _ := ⟨j5, q5⟩
  have e1 : ∫ b, w b * x b ∂ν = m * ∫ b, w b ∂ν :=
    ((((m0.mul m).add m1).add m2).of (fun b => by ring) (by ring)).2
  have e2 : ∫ b, w b * x b ^ 2 ∂ν = m ^ 2 * ∫ b, w b ∂ν + τ2 * ∫ b, w b ∂ν + ∫ b, n b ∂ν :=
    (((((((m0.mul (m ^ 2)).add (m1.mul (2 * m))).add (m2.mul (2 * m))).add (m3.mul 2)).add m4).add m5).of (fun b => by ring) (by ring)).2
  unfold tLim
  rw [e1, e2, M.sn]; field_simp; ring

/-- With one variance for all, the average settles at the mean level. -/
theorem mLim_eq {t : ℝ} (ht : 0 ≤ t) : mLim ν w x s 0 t = m := by
  have hp := C.p0
  set p := ∫ b, s b ∂ν with hpd
  obtain ⟨K, hK⟩ := C.om_bdd (t := t) le_rfl zero_lt_one ht
  have e : ∀ b, om t (w b) (pull 0 (∫ b, s b ∂ν) (s b)) = (fun u => om t u p) (w b) := fun b => by simp [pull, hpd]
  have hf : Measurable fun u => om t u p := by unfold om; fun_prop
  have hb : ∃ M, ∀ b, |(fun u => om t u p) (w b)| ≤ M := ⟨K, fun b => by rw [← e, abs_of_nonneg (hK b).1]; exact (hK b).2⟩
  have q1 := M.θ1 _ hf hb; have q2 := M.ε1 _ hf hb
  have F := fun {g : β → ℝ} (hg : Integrable g ν) => integrable_fw C hf hb hg
  have j1 := F ((C.μ2.sub (memLp_const m)).integrable one_le_two); have j2 := F ((C.x2.sub C.μ2).integrable one_le_two)
  have j0 := F (integrable_const (1 : ℝ))
  have pos := C.integral_om_pow_pos (t := t) le_rfl zero_lt_one ht 1
  simp only [pow_one] at pos
  unfold mLim
  rw [div_eq_iff pos.ne']
  simp only [e, mul_one, Pi.sub_apply] at *
  have m0 : Mean ν (fun b => om t (w b) p) _ := ⟨j0, rfl⟩
  have m1 : Mean ν (fun b => om t (w b) p * (μ b - m)) 0 := ⟨j1, q1⟩
  have m2 : Mean ν (fun b => om t (w b) p * (x b - μ b)) 0 := ⟨j2, q2⟩
  exact ((((m0.mul m).add m1).add m2).of (fun b => by ring) (by ring)).2

/-- The limiting error of full pooling, cohort by cohort: the best linear rule's error at the cohort's true variance plus the price of the pool. -/
theorem integral_sqErr_pooled (hτ : 0 < τ2) : ∫ b, sqErr w x s μ 0 τ2 (∫ b, s b ∂ν) m b ∂ν
    = ∫ b, w b * (τ2 * (n b / w b) / (τ2 + n b / w b) + NoiseMisstated.price τ2 (n b / w b) ((∫ b, n b ∂ν) / w b)) ∂ν := by
  have hp := C.p0
  rw [← M.sn]
  set p := ∫ b, s b ∂ν with hpd
  have hz : ∀ b, 0 ≤ τ2 * om τ2 (w b) p ∧ τ2 * om τ2 (w b) p ≤ 1 := fun b => by
    obtain ⟨a1, a2⟩ := om_mem hτ (C.w0 b).1 hp.le
    exact ⟨mul_nonneg hτ.le a1, by calc _ ≤ τ2 * (1 / τ2) := mul_le_mul_of_nonneg_left a2 hτ.le
                                     _ = 1 := by field_simp⟩
  have mo : Measurable fun u => om τ2 u p := by unfold om; fun_prop
  have hB : ∀ b, 0 ≤ w b ∧ w b ≤ B := fun b => ⟨(C.w0 b).1.le, (C.w0 b).2⟩
  have f1 : Measurable fun u => u * (1 - τ2 * om τ2 u p) ^ 2 := by fun_prop
  have f2 : Measurable fun u => (τ2 * om τ2 u p) ^ 2 := by fun_prop
  have f3 : Measurable fun u => u * (τ2 * om τ2 u p * (1 - τ2 * om τ2 u p)) := by fun_prop
  have b1 : ∃ M, ∀ b, |(fun u => u * (1 - τ2 * om τ2 u p) ^ 2) (w b)| ≤ M := ⟨B * 1, fun b => by
    obtain ⟨a1, a2⟩ := hz b
    simp only; rw [abs_of_nonneg (mul_nonneg (hB b).1 (sq_nonneg _))]
    exact mul_le_mul (hB b).2 (by nlinarith) (sq_nonneg _) ((hB b).1.trans (hB b).2)⟩
  have b2 : ∃ M, ∀ b, |(fun u => (τ2 * om τ2 u p) ^ 2) (w b)| ≤ M := ⟨1, fun b => by
    obtain ⟨a1, a2⟩ := hz b
    simp only; rw [abs_of_nonneg (sq_nonneg _)]; nlinarith⟩
  have b3 : ∃ M, ∀ b, |(fun u => u * (τ2 * om τ2 u p * (1 - τ2 * om τ2 u p))) (w b)| ≤ M := ⟨B * 1, fun b => by
    obtain ⟨a1, a2⟩ := hz b
    have : 0 ≤ τ2 * om τ2 (w b) p * (1 - τ2 * om τ2 (w b) p) := mul_nonneg a1 (by linarith)
    simp only; rw [abs_of_nonneg (mul_nonneg (hB b).1 this)]
    exact mul_le_mul (hB b).2 (by nlinarith) this ((hB b).1.trans (hB b).2)⟩
  have hθ : MemLp (fun b => μ b - m) 2 ν := C.μ2.sub (memLp_const m)
  have hε : MemLp (fun b => x b - μ b) 2 ν := C.x2.sub C.μ2
  have q1 := M.θ2 _ f1 b1; have q2 := M.ε2 _ f2 b2; have q3 := M.θε _ f3 b3
  have j1 := integrable_fw C f1 b1 hθ.integrable_sq
  have j2 := integrable_fw C f2 b2 (C.integrable_mul hε.integrable_sq)
  have j3 := integrable_fw C f3 b3 (hθ.integrable_mul hε)
  have j4 := integrable_fw C f1 b1 (integrable_const τ2)
  have j5 := integrable_fw C f2 b2 M.in
  have r := ((Mean.add ⟨j1, q1⟩ ⟨j2, q2⟩).add (Mean.mul ⟨j3, q3⟩ (-2))).of (g := sqErr w x s μ 0 τ2 p m) (fun b => by
    simp only [sqErr, pull, Pi.mul_apply]
    rw [show (0 : ℝ) * s b + (1 - 0) * p = p by ring]; ring) rfl
  have r' := (Mean.add (ν := ν) ⟨j4, rfl⟩ ⟨j5, rfl⟩).of (g := fun b => w b * (τ2 * (n b / w b) / (τ2 + n b / w b)
      + NoiseMisstated.price τ2 (n b / w b) (p / w b))) (fun b => by
    have a := (C.w0 b).1; have c := M.n0 b
    unfold NoiseMisstated.price NoiseMisstated.zOf om
    field_simp; ring) rfl
  rw [r.2, r'.2, integral_mul_const]; ring

end Pooled

/-- **Full pooling in the whole fit, for any claims law and unequal volumes.** Cohorts drawn independently; average, pool and `τ̂²` (eq. (13)/(39), cut at zero) from the same claims.
In almost every portfolio the volume-weighted error per cohort settles, as the number of cohorts grows, at a value at most `1 + (H − 1)²/(4H)` times the average of
`τ²vⱼ/(τ² + vⱼ)`, `vⱼ = nⱼ/wⱼ`, if each cohort's true noise per unit of volume `nⱼ` is within a factor `H` of the average: 12.5 % at `H = 2`. This is the error of the best linear rule that knows
the mean, `τ²` and every `vⱼ`, if the level's mean and variance do not depend on `vⱼ`; `Moments` asks that only for the volume. -/
theorem pooled_fit_ceiling {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℕ → Ω → β} (hY : ∀ j, Measurable (Y j))
    (hind : Pairwise fun i j => IndepFun (Y i) (Y j) P) (hlaw : ∀ j, P.map (Y j) = ν) (C : Cohort ν w x s μ B) (M : Moments ν w x s μ n m τ2)
    (hτ : 0 < τ2) {H : ℝ} (hH : 1 ≤ H) (hlo : ∀ b, ∫ b, n b ∂ν ≤ H * n b) (hup : ∀ b, n b ≤ H * ∫ b, n b ∂ν) :
    ∃ L, (∀ᵐ ω ∂P, Tendsto (fun J => lossBS w x s μ 0 (fun j => Y j ω) J) atTop (𝓝 L)) ∧
      L ≤ (1 + (H - 1) ^ 2 / (4 * H)) * ∫ b, w b * (τ2 * (n b / w b) / (τ2 + n b / w b)) ∂ν := by
  refine ⟨∫ b, sqErr w x s μ 0 τ2 (∫ b, s b ∂ν) m b ∂ν, ?_, ?_⟩
  · filter_upwards [ae_typical hY hind hlaw C le_rfl zero_lt_one (tLim_eq C M ▸ hτ.le)] with ω h
    have := h.tendsto_lossBS C le_rfl zero_lt_one (by rw [tLim_eq C M]; exact hτ)
    rwa [tLim_eq C M, mLim_eq C M hτ.le] at this
  · rw [integral_sqErr_pooled C M hτ, ← integral_const_mul]
    have hp : 0 < ∫ b, n b ∂ν := M.sn ▸ C.p0
    have K0 : 0 ≤ (H - 1) ^ 2 / (4 * H) := by positivity
    have pt : ∀ b, 0 ≤ w b * (τ2 * (n b / w b) / (τ2 + n b / w b)) ∧ w b * (τ2 * (n b / w b) / (τ2 + n b / w b)) ≤ n b := fun b => by
      have a := (C.w0 b).1; have c := M.n0 b
      refine ⟨by positivity, ?_⟩
      have : w b * (τ2 * (n b / w b) / (τ2 + n b / w b)) = n b * (τ2 / (τ2 + n b / w b)) := by field_simp
      rw [this]
      exact mul_le_of_le_one_right c.le (div_le_one_of_le₀ (by linarith [div_pos c a]) (by positivity))
    refine integral_mono_of_nonneg (.of_forall fun b => ?_) ?_ (.of_forall fun b => ?_)
    · have a := (C.w0 b).1; have c := M.n0 b
      have : 0 ≤ NoiseMisstated.price τ2 (n b / w b) ((∫ b, n b ∂ν) / w b) := by unfold NoiseMisstated.price; positivity
      have := (pt b).1
      simp only [Pi.zero_apply]; positivity
    · refine Integrable.const_mul ?_ _
      refine M.in.mono' ?_ (.of_forall fun b => by rw [Real.norm_eq_abs, abs_of_nonneg (pt b).1]; exact (pt b).2)
      have := C.mw.aestronglyMeasurable (μ := ν); have hn := M.in.1
      exact (this.aemeasurable.mul (((hn.aemeasurable.div this.aemeasurable).const_mul τ2).div ((hn.aemeasurable.div this.aemeasurable).const_add τ2))).aestronglyMeasurable
    · have a := (C.w0 b).1; have c := M.n0 b
      have key := NoiseMisstated.price_le_of_within (H := H) hτ (div_pos c a) (div_pos hp a) hH
        (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (hlo b) a.le) (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (hup b) a.le)
      simp only
      nlinarith [mul_le_mul_of_nonneg_left key a.le]

/-- **Full pooling reaches the best linear rule, for any claims law and unequal volumes.** Setting of `pooled_fit_ceiling`; the noise variance per unit of volume is `n₀` on average at every volume.
It may differ between cohorts of the same volume, and depend on the level. In almost every portfolio the whole fit's error settles at `Σ w·τ²v/(τ² + v)`, `v = n₀/w`, per cohort: that of
the best linear rule on the own mean when the volume, the mean, `τ²` and `n₀` are known. -/
theorem pooled_fit_best {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℕ → Ω → β} (hY : ∀ j, Measurable (Y j))
    (hind : Pairwise fun i j => IndepFun (Y i) (Y j) P) (hlaw : ∀ j, P.map (Y j) = ν) (C : Cohort ν w x s μ B) {n₀ : ℝ} (M : Moments ν w x s μ (fun _ => n₀) m τ2) (hτ : 0 < τ2) :
    ∀ᵐ ω ∂P, Tendsto (fun J => lossBS w x s μ 0 (fun j => Y j ω) J) atTop (𝓝 (∫ b, w b * (τ2 * (n₀ / w b) / (τ2 + n₀ / w b)) ∂ν)) := by
  have key : ∫ b, sqErr w x s μ 0 τ2 (∫ b, s b ∂ν) m b ∂ν = ∫ b, w b * (τ2 * (n₀ / w b) / (τ2 + n₀ / w b)) ∂ν := by
    rw [integral_sqErr_pooled C M hτ]
    simp [NoiseMisstated.price]
  filter_upwards [ae_typical hY hind hlaw C le_rfl zero_lt_one (tLim_eq C M ▸ hτ.le)] with ω h
  have := h.tendsto_lossBS C le_rfl zero_lt_one (by rw [tLim_eq C M]; exact hτ)
  rwa [tLim_eq C M, mLim_eq C M hτ.le, key] at this

end Limits
end Credibility.WholeFit
