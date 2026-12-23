import Credibility.Core.Blup
/-!
# What a choice by an estimated score can cost (Finding 153) [F]

Rules `i` with errors `m i`; a score `s i` estimates the error, up to a term common to all rules, and
the rule with the smallest score is used. Nothing is assumed about the rules or the score.

* `loss_le_of_score_le`: in every data set the chosen rule loses at most the *difference of the two
  scoring errors* against any other rule. `integral_loss_le_of_score_le` is the same on average, also
  when the rules are refitted for each held-out year: only the errors of the score at the chosen and at
  the compared rule enter.
* `integral_loss_le_of_unbiased`: if the score is unbiased for the compared rule, the excess of the choice
  is at most the average optimism of the score at the chosen rule.
* `integral_two_le_sd`: **two rules whose mean squared errors differ by `δ`, and an unbiased estimate `D`
  of `δ` with variance `V`: choosing by the sign of `D` costs on average at most `√V/2`** over the
  better rule (`|δ|V/(V + δ²)` for the given `δ`, `integral_two_le`), whatever `δ` is. This is the
  *sign* rule; "use rule 1 only if `D < −c`" gives the bound up (its cost can be of order `c`). The bound
  is absolute, not relative to the better error, and `V` is the true variance.
* `integral_two_le_sd_bias`: if `D` has bias `b`, at most `√V/2 + |b|`.
* `integral_predMse_choice_le_sd`: the same for two linear rules `d₀`, `d₁` with errors `predMse`.

"Balance, never or by rule" and "groups or none" are covered by the bounds with `√V` only if `D` comes from
data that the two rates do not use (then the two errors are numbers given those rates). Decided on the
same data, only the first two points apply. A held-out score estimates the error plus the noise of the
held-out year: apply the second point to `m + c`.
-/

open MeasureTheory ProbabilityTheory

namespace Credibility

variable {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **The regret of the smallest score, data set by data set**: with `s i = m i + c + error i`, the common
term `c` drops out. -/
theorem loss_le_of_score_le {m s : ι → ℝ} {i k : ι} (c : ℝ) (h : s i ≤ s k) :
    m i ≤ m k + ((s k - c - m k) - (s i - c - m i)) := by linarith

/-- **On average**, for a data-driven choice `i ω`: the excess over any rule `k` is at most the mean
difference of the scoring errors at `k` and at the chosen rule. -/
theorem integral_loss_le_of_score_le {m s : ι → Ω → ℝ} {i : Ω → ι} {k : ι}
    (h : ∀ ω, s (i ω) ω ≤ s k ω) (hm : Integrable (fun ω => m (i ω) ω) P)
    (hmk : Integrable (m k) P) (hs : Integrable (fun ω => s (i ω) ω) P) (hsk : Integrable (s k) P) :
    P[fun ω => m (i ω) ω]
      ≤ P[m k] + (P[fun ω => s k ω - m k ω] - P[fun ω => s (i ω) ω - m (i ω) ω]) := by
  have h1 := integral_mono hs hsk h
  rw [integral_sub hsk hmk, integral_sub hs hm]
  linarith

/-- **The winner's curse is all there is**: with a score unbiased for rule `k`, the choice loses at most
the average amount by which the score understates the error of the chosen rule. -/
theorem integral_loss_le_of_unbiased {m s : ι → Ω → ℝ} {i : Ω → ι} {k : ι}
    (h : ∀ ω, s (i ω) ω ≤ s k ω) (hm : Integrable (fun ω => m (i ω) ω) P)
    (hs : Integrable (fun ω => s (i ω) ω) P) (hsk : Integrable (s k) P)
    (hu : P[s k] = P[m k]) :
    P[fun ω => m (i ω) ω] - P[m k] ≤ P[fun ω => m (i ω) ω - s (i ω) ω] := by
  have h1 := integral_mono hs hsk h
  rw [integral_sub hm hs]
  linarith

variable [IsProbabilityMeasure P] {D : Ω → ℝ} {δ : ℝ}

/-- A one-sided Chebyshev step: with `δ ≥ 0`, `D` unbiased for `δ` and `D ≤ 0` where the choice is
wrong, `δ·P(wrong)·(V + δ²) ≤ δ·V`. -/
lemma wrong_aux (hD : MemLp D 2 P) (hu : P[D] = δ) (hδ : 0 < δ) {W : Set Ω}
    (hW : MeasurableSet W) (h : ∀ ω ∈ W, D ω ≤ 0) :
    P.real W * (Var[D; P] + δ ^ 2) ≤ Var[D; P] := by
  set V := Var[D; P] with hV
  have hV0 : 0 ≤ V := variance_nonneg _ _
  -- on `W`, `(V + δ²)² ≤ (V + δ² − δD)²`; the mean of the right side is `V² + δ²V`.
  have hsq : MemLp (fun ω => (V + δ ^ 2) - δ * D ω) 2 P := (memLp_const _).sub (hD.const_mul δ)
  have e1 : P[fun ω => ((V + δ ^ 2) - δ * D ω) ^ 2] = V * (V + δ ^ 2) := by
    have h2 : P[fun ω => D ω ^ 2] = V + δ ^ 2 := by
      have := variance_eq_sub hD
      rw [hu, ← hV] at this
      have e : P[D ^ 2] = P[fun ω => D ω ^ 2] := rfl
      rw [e] at this
      linarith
    have hi := hD.integrable (by norm_num)
    have e2 : (fun ω => ((V + δ ^ 2) - δ * D ω) ^ 2)
        = fun ω => ((V + δ ^ 2) ^ 2 - 2 * (V + δ ^ 2) * δ * D ω) + δ ^ 2 * D ω ^ 2 := by
      funext ω; ring
    have j1 : Integrable (fun ω => 2 * (V + δ ^ 2) * δ * D ω) P := hi.const_mul _
    have j2 : Integrable (fun ω => δ ^ 2 * D ω ^ 2) P := hD.integrable_sq.const_mul _
    have j3 : Integrable (fun ω => (V + δ ^ 2) ^ 2 - 2 * (V + δ ^ 2) * δ * D ω) P :=
      (integrable_const _).sub j1
    rw [e2, integral_add j3 j2, integral_sub (integrable_const _) j1, integral_const_mul,
      integral_const_mul, h2, hu, integral_const, probReal_univ, one_smul]
    ring
  have h3 : (V + δ ^ 2) ^ 2 * P.real W ≤ V * (V + δ ^ 2) := by
    rw [← e1]
    calc (V + δ ^ 2) ^ 2 * P.real W = P[W.indicator fun _ => (V + δ ^ 2) ^ 2] := by
          rw [integral_indicator_const _ hW, smul_eq_mul, mul_comm]
      _ ≤ _ := by
          refine integral_mono ((integrable_const _).indicator hW) hsq.integrable_sq fun ω => ?_
          by_cases hω : ω ∈ W
          · simp only [Set.indicator_of_mem hω]
            have := mul_nonneg hδ.le (sub_nonneg.2 (h ω hω))
            have h0 : 0 ≤ V + δ ^ 2 := by positivity
            nlinarith
          · simp only [Set.indicator_of_notMem hω]
            positivity
  have hpos : 0 < V + δ ^ 2 := by positivity
  nlinarith

/-- **Choosing between two rules by an unbiased estimate of the difference of their errors**:
`m₁ − m₀ = δ`, `E D = δ`, rule 1 is used on `W`, where `D ≤ 0`, rule 0 elsewhere, where `D ≥ 0` (ties either way). The mean excess
over the better rule is at most `|δ|·V/(V + δ²)`. -/
theorem integral_two_le (hD : MemLp D 2 P) {m₀ m₁ : ℝ} (hu : P[D] = m₁ - m₀) {W : Set Ω}
    (hW : MeasurableSet W) (h1 : ∀ ω ∈ W, D ω ≤ 0) (h0 : ∀ ω ∉ W, 0 ≤ D ω) :
    P[fun ω => (W.indicator (fun _ => m₁) ω + Wᶜ.indicator (fun _ => m₀) ω)] - min m₀ m₁
      ≤ |m₁ - m₀| * Var[D; P] / (Var[D; P] + (m₁ - m₀) ^ 2) := by
  have hint : P[fun ω => (W.indicator (fun _ => m₁) ω + Wᶜ.indicator (fun _ => m₀) ω)]
      = P.real W * m₁ + P.real Wᶜ * m₀ := by
    rw [integral_add ((integrable_const _).indicator hW) ((integrable_const _).indicator hW.compl),
      integral_indicator_const _ hW, integral_indicator_const _ hW.compl, smul_eq_mul, smul_eq_mul]
  have hc : P.real Wᶜ = 1 - P.real W := probReal_compl_eq_one_sub hW
  have hV0 : 0 ≤ Var[D; P] := variance_nonneg _ _
  rw [hint]
  rcases lt_trichotomy m₀ m₁ with h | h | h
  · have hδ : 0 < m₁ - m₀ := by linarith
    have := wrong_aux hD hu hδ hW h1
    rw [min_eq_left h.le, abs_of_pos hδ, le_div_iff₀ (by positivity), hc]
    nlinarith
  · subst h
    simp [hc]
    ring_nf
    simp
  · have hδ : 0 < m₀ - m₁ := by linarith
    have hD' : MemLp (fun ω => -D ω) 2 P := hD.neg
    have hu' : P[fun ω => -D ω] = m₀ - m₁ := by rw [integral_neg, hu]; ring
    have := wrong_aux hD' hu' hδ hW.compl fun ω hω => by linarith [h0 ω hω]
    have hv : Var[fun ω => -D ω; P] = Var[D; P] := variance_fun_neg
    rw [hv] at this
    rw [min_eq_right h.le, abs_of_neg (by linarith), hc] at *
    rw [le_div_iff₀ (by nlinarith)]
    nlinarith

/-- **At most half a standard deviation**: whatever the two errors are, deciding by the sign of an
unbiased estimate of their difference costs on average at most `√V/2` over the better rule. -/
theorem integral_two_le_sd (hD : MemLp D 2 P) {m₀ m₁ : ℝ} (hu : P[D] = m₁ - m₀) {W : Set Ω}
    (hW : MeasurableSet W) (h1 : ∀ ω ∈ W, D ω ≤ 0) (h0 : ∀ ω ∉ W, 0 ≤ D ω) :
    P[fun ω => (W.indicator (fun _ => m₁) ω + Wᶜ.indicator (fun _ => m₀) ω)] - min m₀ m₁
      ≤ √(Var[D; P]) / 2 := by
  refine (integral_two_le hD hu hW h1 h0).trans ?_
  have hV0 : 0 ≤ Var[D; P] := variance_nonneg _ _
  obtain ⟨r, hr, hr2⟩ : ∃ r, 0 ≤ r ∧ r ^ 2 = Var[D; P] := ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt hV0⟩
  rw [← hr2, Real.sqrt_sq hr, ← sq_abs (m₁ - m₀)]
  rcases (add_nonneg (sq_nonneg r) (sq_nonneg |m₁ - m₀|)).eq_or_lt' with h | h
  · rw [h, div_zero]; positivity
  · rw [div_le_iff₀ h]
    nlinarith [mul_nonneg hr (sq_nonneg (r - |m₁ - m₀|))]

/-- **With a biased estimate**: `E D = m₁ − m₀ + b` costs at most `√V/2 + |b|`. -/
theorem integral_two_le_sd_bias (hD : MemLp D 2 P) {m₀ m₁ b : ℝ} (hu : P[D] = m₁ - m₀ + b)
    {W : Set Ω} (hW : MeasurableSet W) (h1 : ∀ ω ∈ W, D ω ≤ 0) (h0 : ∀ ω ∉ W, 0 ≤ D ω) :
    P[fun ω => (W.indicator (fun _ => m₁) ω + Wᶜ.indicator (fun _ => m₀) ω)] - min m₀ m₁
      ≤ √(Var[D; P]) / 2 + |b| := by
  have key : ∀ m : ℝ, P[fun ω => (W.indicator (fun _ => m) ω + Wᶜ.indicator (fun _ => m₀) ω)]
      = P.real W * m + P.real Wᶜ * m₀ := fun m => by
    rw [integral_add ((integrable_const _).indicator hW) ((integrable_const _).indicator hW.compl),
      integral_indicator_const _ hW, integral_indicator_const _ hW.compl, smul_eq_mul, smul_eq_mul]
  have h := integral_two_le_sd (m₀ := m₀) (m₁ := m₁ + b) hD (by rw [hu]; ring) hW h1 h0
  rw [key] at h ⊢
  have p0 : 0 ≤ P.real W := measureReal_nonneg
  have p1 : P.real W ≤ 1 := measureReal_le_one
  have hm : min m₀ (m₁ + b) - min m₀ m₁ ≤ max b 0 := by
    rcases le_total m₀ m₁ with h2 | h2
    · rw [min_eq_left h2]; linarith [min_le_left m₀ (m₁ + b), le_max_right b 0]
    · rw [min_eq_right h2]; linarith [min_le_right m₀ (m₁ + b), le_max_left b 0]
  rcases le_total 0 b with hb | hb
  · rw [max_eq_left hb] at hm
    rw [abs_of_nonneg hb]
    nlinarith [mul_nonneg p0 hb]
  · rw [max_eq_right hb] at hm
    rw [abs_of_nonpos hb]
    nlinarith [mul_nonneg (sub_nonneg.2 p1) (neg_nonneg.2 hb)]

/-- **Two linear rules** (balanced or not, BLUP or blend): choosing by the sign of an unbiased estimate `D`
of the difference of their mean squared errors costs on average at most `√(Var D)/2`. -/
theorem integral_predMse_choice_le_sd {n : Type*} [Fintype n] (K : Matrix n n ℝ) (ℓ : n → ℝ) (v : ℝ)
    (d₀ d₁ : n → ℝ) (hD : MemLp D 2 P)
    (hu : P[D] = Core.predMse K ℓ v d₁ - Core.predMse K ℓ v d₀) {W : Set Ω} (hW : MeasurableSet W)
    (h1 : ∀ ω ∈ W, D ω ≤ 0) (h0 : ∀ ω ∉ W, 0 ≤ D ω) :
    P[fun ω => (W.indicator (fun _ => Core.predMse K ℓ v d₁) ω
        + Wᶜ.indicator (fun _ => Core.predMse K ℓ v d₀) ω)]
      - min (Core.predMse K ℓ v d₀) (Core.predMse K ℓ v d₁) ≤ √(Var[D; P]) / 2 :=
  integral_two_le_sd hD hu hW h1 h0

end Credibility
