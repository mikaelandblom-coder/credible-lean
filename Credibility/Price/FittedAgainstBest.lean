import Credibility.Selection.SmallCohort
import Credibility.ForMathlib.Probability.CondExp
/-!
# Bühlmann–Straub with its own random `τ̂²` against the best rule, correlated cohorts: tools (Finding 195) [E]

Findings 49, 50 and 194 put `τ̂²` at its expected value, a constant. Here it is the estimate itself, cut at zero, from the same claims
(`fitted`: `rateAt` with `startTau` on the noise table `s/wⱼ`; for one pooled `s` this is eq. (13), `startTau_diagonal`).

* `fitted_two`, `fitted_equal`: the fitted rate in closed form, for two cohorts and for equal volumes.
* `integral_shrink_loss_le`: what a random shrinkage factor can add to own experience's error.
* `World`: levels and noise by their first and second moments, any noise covariance table.

The bounds are in `FittedTwo` (two cohorts, any volumes) and `FittedEqual` (equal volumes, any number of cohorts); normal claims in
`Distribution/FittedBestNormal`; where no bound exists in `Distribution/FittedNoBound`.
-/

open Finset Matrix MeasureTheory
open Credibility.SpreadPrice

namespace Credibility.FittedBest

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Bühlmann–Straub's rate with its own `τ̂²` (eq. (13), cut at zero), noise estimate `s`, volumes `w`, own means `y`. -/
noncomputable def fitted (w : J → ℝ) (s : ℝ) (y : J → ℝ) (j : J) : ℝ :=
  rateAt w y s (startTau w (diagonal fun i => s / w i) y) j

/-- The estimate is eq. (13)'s: `((Σwⱼ(yⱼ − ȳ)² − (J − 1)s)/(W − Σwⱼ²/W))₊`. -/
lemma startTau_diagonal [Nonempty J] {w : J → ℝ} (hw : ∀ j, 0 < w j) (s : ℝ) (y : J → ℝ) :
    startTau w (diagonal fun i => s / w i) y
      = max 0 ((∑ j, w j * (y j - wAvg w y) ^ 2 - (Fintype.card J - 1) * s) / (∑ j, w j - (∑ j, w j ^ 2) / ∑ j, w j)) := by
  have hW : 0 < ∑ j, w j := sum_pos (fun j _ => hw j) univ_nonempty
  have h1 : ∀ j, w j * (s / w j) = s := fun j => by have := (hw j).ne'; field_simp
  have h2 : w ⬝ᵥ ((diagonal fun i => s / w i) *ᵥ w) = s * ∑ j, w j := by
    simp only [dotProduct, mulVec_diagonal, mul_sum]
    exact sum_congr rfl fun j _ => by have := (hw j).ne'; field_simp
  rw [startTau]
  simp only [diagonal_apply_eq, h1, h2, sum_const, card_univ, nsmul_eq_mul]
  rw [mul_div_assoc, div_self hW.ne']
  congr 3; ring

/-! ### The fitted rate in closed form -/

/-- **Two cohorts**: the rate moves cohort `i` by `(v̂ᵢ/max(D², v̂ᵢ + v̂ₖ))·D`, `D = yᵢ − yₖ`, `v̂ = s/w`. -/
theorem fitted_two {i k : J} (hik : i ≠ k) (hU : (univ : Finset J) = {i, k}) {w : J → ℝ} (hw : ∀ j, 0 < w j) {s : ℝ} (hs : 0 ≤ s)
    (y : J → ℝ) :
    fitted w s y i = y i - s / w i / max ((y i - y k) ^ 2) (s / w i + s / w k) * (y i - y k) := by
  have : Nonempty J := ⟨i⟩
  have hc : (Fintype.card J : ℝ) = 2 := by rw [← card_univ, hU, card_pair hik]; norm_num
  have a0 := hw i
  have b0 := hw k
  set a := w i with ha
  set b := w k with hb
  set D := y i - y k with hD
  have hyk : y k = y i - D := by rw [hD]; ring
  have hτ : startTau w (diagonal fun i => s / w i) y = max 0 ((D ^ 2 - (s / a + s / b)) / 2) := by
    rw [startTau_diagonal hw, hc]
    simp only [wAvg, hU, sum_pair hik, ← ha, ← hb, hyk]
    have hab : a + b ≠ 0 := by positivity
    have h1 : a + b - (a ^ 2 + b ^ 2) / (a + b) = 2 * (a * b) / (a + b) := by field_simp; ring
    rw [h1]
    congr 1
    field_simp
    ring
  rw [fitted, hτ]
  rcases le_total (D ^ 2) (s / a + s / b) with h | h
  · rw [max_eq_left (by linarith), max_eq_right h]
    simp only [rateAt, ite_true, mul_zero, zero_div, zero_mul, zero_add, sub_zero, one_mul, wAvg, hU, sum_pair hik, ← ha, ← hb, hyk]
    rcases hs.eq_or_lt with h0 | h0
    · subst h0
      have : D = 0 := by simpa using le_antisymm (by simpa using h) (sq_nonneg D)
      simp [this]; field_simp
    · field_simp; ring
  · rw [max_eq_right (by linarith), max_eq_left h]
    rcases (sq_nonneg D).eq_or_lt with h0 | h0
    · have hD0 : D = 0 := by simpa using h0.symm
      have hs0 : s = 0 := by
        have h1 : 0 ≤ s / a := by positivity
        have h2 : 0 ≤ s / b := by positivity
        have h3 : s / a = 0 := by rw [← h0] at h; linarith
        simpa [a0.ne'] using h3
      simp [rateAt, wAvg, hU, sum_pair hik, hyk, hD0, hs0, ← ha, ← hb]
      field_simp
    · set t := (D ^ 2 - (s / a + s / b)) / 2 with ht
      have hD2 : D ^ 2 = 2 * t + s / a + s / b := by rw [ht]; ring
      have t0 : 0 ≤ t := by rw [ht]; linarith
      rw [hD2]
      have hpos : 0 < 2 * t + s / a + s / b := by rw [← hD2]; exact h0
      by_cases h1 : t = 0
      · have hsp : 0 < s := by
          rcases hs.eq_or_lt with e | e
          · rw [h1, ← e] at hpos; simp at hpos
          · exact e
        simp only [rateAt, h1, ite_true, mul_zero, zero_div, zero_mul, zero_add, sub_zero, one_mul, wAvg, hU, sum_pair hik, ← ha, ← hb, hyk]
        field_simp; ring
      · have tp : 0 < t := lt_of_le_of_ne t0 (Ne.symm h1)
        have q1 : 0 < a * t + s := by positivity
        have q2 : 0 < b * t + s := by positivity
        have q3 : 0 < a * (b * t + s) + b * (a * t + s) := by positivity
        have e : a * t / (a * t + s) + b * t / (b * t + s) = t * (a * (b * t + s) + b * (a * t + s)) / ((a * t + s) * (b * t + s)) := by
          field_simp
        simp only [rateAt, h1, ite_false, wAvg, hU, sum_pair hik, ← ha, ← hb, hyk, e]
        have e2 : 2 * t + s / a + s / b = (a * (b * t + s) + b * (a * t + s)) / (a * b) := by field_simp; ring
        rw [e2]
        field_simp
        ring

/-- Plain mean. -/
noncomputable def avg (y : J → ℝ) : ℝ := (∑ j, y j) / Fintype.card J

/-- Own mean less the plain mean. -/
noncomputable def dev (y : J → ℝ) (j : J) : ℝ := y j - avg y

/-- **Equal volumes**: `1 − ẑ = (J − 1)v̂/max(q, (J − 1)v̂)`, `q = Σ(yⱼ − ȳ)²`, `v̂ = s/w`: a positive-part James–Stein factor. -/
theorem fitted_equal (hJ : 2 ≤ Fintype.card J) {W : ℝ} (hW : 0 < W) {s : ℝ} (hs : 0 ≤ s) (y : J → ℝ) (j : J) :
    fitted (fun _ => W) s y j
      = y j - ((Fintype.card J - 1) * (s / W)) / max (∑ i, dev y i ^ 2) ((Fintype.card J - 1) * (s / W)) * dev y j := by
  have : Nonempty J := ⟨j⟩
  have hn : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hJ
  set n : ℝ := Fintype.card J - 1 with hnd
  have hn0 : 0 < n := by rw [hnd]; linarith
  have hJn : (Fintype.card J : ℝ) = n + 1 := by rw [hnd]; ring
  have havg : ∀ c : ℝ, c ≠ 0 → wAvg (fun _ : J => c) y = avg y := fun c hc => by
    rw [wAvg, avg, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, mul_comm _ c, mul_div_mul_left _ _ hc]
  set q := ∑ i, dev y i ^ 2 with hq
  have q0 : 0 ≤ q := sum_nonneg fun i _ => sq_nonneg _
  have hτ : startTau (fun _ : J => W) (diagonal fun _ => s / W) y = max 0 (q / n - s / W) := by
    rw [startTau_diagonal (fun _ => hW), havg W hW.ne', ← mul_sum]
    change max 0 ((W * q - n * s) / _) = _
    simp only [sum_const, card_univ, nsmul_eq_mul, hJn]
    have h0 : n + 1 ≠ 0 := by positivity
    have h1 : (n + 1) * W - (n + 1) * W ^ 2 / ((n + 1) * W) = n * W := by field_simp; ring
    rw [h1]
    congr 1
    field_simp
  rw [fitted, hτ]
  have key : ∀ x : ℝ, x * y j + (1 - x) * avg y = y j - (1 - x) * dev y j := fun x => by rw [dev]; ring
  rcases le_total q (n * (s / W)) with h | h
  · rw [max_eq_right h, max_eq_left (by rw [sub_nonpos, div_le_iff₀ hn0]; linarith)]
    simp only [rateAt, ite_true, mul_zero, zero_div, zero_mul, zero_add, sub_zero, one_mul, havg W hW.ne']
    rcases hs.eq_or_lt with h0 | h0
    · have hz : q = 0 := le_antisymm (by simpa [← h0] using h) q0
      have : dev y j = 0 := by
        have := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (dev y i)).1 hz j (mem_univ j)
        simpa using this
      rw [this]; rw [dev] at this; linarith
    · rw [div_self (by positivity), dev]; ring
  · have ht0 : 0 ≤ q / n - s / W := by rw [sub_nonneg, le_div_iff₀ hn0]; linarith
    rw [max_eq_left h, max_eq_right ht0]
    rcases ht0.eq_or_lt with h1 | h1
    · simp only [rateAt, ← h1, ite_true, mul_zero, zero_div, zero_mul, zero_add, sub_zero, one_mul, havg W hW.ne']
      have hqn : n * (s / W) = q := by
        have : q / n = s / W := by linarith
        rw [← this]; field_simp
      rw [hqn]
      rcases q0.eq_or_lt with h2 | h2
      · have : dev y j = 0 := by
          have := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (dev y i)).1 h2.symm j (mem_univ j)
          simpa using this
        rw [this]; rw [dev] at this; linarith
      · rw [div_self h2.ne', dev]; ring
    · set t := q / n - s / W with htd
      have hq' : q = n * (t + s / W) := by rw [htd]; field_simp; ring
      have hd : 0 < W * t + s := by positivity
      have hz : W * t / (W * t + s) ≠ 0 := by positivity
      simp only [rateAt, h1.ne', ite_false, havg _ hz]
      rw [key, hq']
      congr 2
      have : 0 < t + s / W := by positivity
      field_simp; ring

/-! ### The core inequality -/

section Core

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Pointwise: with `φ = θA/max(S, θV)`, `φ²S − 2βφS ≤ θ(A²/V − 2Aβ)₊`. -/
lemma pull_le {A V β θ S : ℝ} (hA : 0 ≤ A) (hV : 0 < V) (hθ : 0 ≤ θ) (hS : 0 ≤ S) :
    (θ * A / max S (θ * V)) ^ 2 * S - 2 * β * (θ * A / max S (θ * V) * S) ≤ θ * max 0 (A ^ 2 / V - 2 * A * β) := by
  set m := max S (θ * V) with hm
  have hm0 : 0 ≤ m := hS.trans (le_max_left _ _)
  have hr0 : 0 ≤ S / m := div_nonneg hS hm0
  have hr1 : S / m ≤ 1 := div_le_one_of_le₀ (le_max_left _ _) hm0
  have hφ : θ * A / m ≤ A / V := by
    rcases hm0.eq_or_lt with h | h
    · rw [← h, div_zero]; positivity
    · rw [div_le_div_iff₀ h hV]; nlinarith [le_max_right S (θ * V)]
  have e : (θ * A / m) ^ 2 * S - 2 * β * (θ * A / m * S) = θ * (S / m) * (A * (θ * A / m) - 2 * A * β) := by ring
  rw [e, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hθ
  have h1 : A * (θ * A / m) - 2 * A * β ≤ max 0 (A ^ 2 / V - 2 * A * β) := by
    refine le_trans ?_ (le_max_right _ _)
    have := mul_le_mul_of_nonneg_left hφ hA
    have e2 : A * (A / V) = A ^ 2 / V := by ring
    linarith
  calc _ ≤ S / m * max 0 (A ^ 2 / V - 2 * A * β) := mul_le_mul_of_nonneg_left h1 hr0
    _ ≤ _ := mul_le_of_le_one_left (le_max_left _ _) hr1

lemma phi_mem {A V θ S : ℝ} (hA : 0 ≤ A) (hV : 0 < V) (hθ : 0 ≤ θ) (hS : 0 ≤ S) :
    0 ≤ θ * A / max S (θ * V) ∧ θ * A / max S (θ * V) ≤ A / V := by
  have hm0 : 0 ≤ max S (θ * V) := hS.trans (le_max_left _ _)
  refine ⟨by positivity, ?_⟩
  rcases hm0.eq_or_lt with h | h
  · rw [← h, div_zero]; positivity
  · rw [div_le_div_iff₀ h hV]; nlinarith [le_max_right S (θ * V)]

/-- **The price of a random factor.** Loss `O − 2φC + φ²S` with `φ = θA/max(S, θV)`; if the fitted factor meets the noise only through the
regression `β` (`E φC = β E φS`) and `E θ ≤ 1`, the mean loss is at most `E O + (A²/V − 2Aβ)₊`. -/
theorem integral_shrink_loss_le {O C S θ : Ω → ℝ} {A V β : ℝ} (hA : 0 ≤ A) (hV : 0 < V) (hθ : ∀ x, 0 ≤ θ x) (hS : ∀ x, 0 ≤ S x)
    (mθ : Measurable θ) (mS : Measurable S) (iO : Integrable O P) (iC : Integrable C P) (iS : Integrable S P) (iθ : Integrable θ P)
    (h1 : ∫ x, θ x ∂P ≤ 1)
    (hC : ∫ x, θ x * A / max (S x) (θ x * V) * C x ∂P = β * ∫ x, θ x * A / max (S x) (θ x * V) * S x ∂P) :
    ∫ x, (O x - 2 * (θ x * A / max (S x) (θ x * V)) * C x + (θ x * A / max (S x) (θ x * V)) ^ 2 * S x) ∂P
      ≤ ∫ x, O x ∂P + max 0 (A ^ 2 / V - 2 * A * β) := by
  set φ : Ω → ℝ := fun x => θ x * A / max (S x) (θ x * V) with hφ
  have mφ : Measurable φ := (mθ.mul_const A).div (mS.max (mθ.mul_const V))
  have bφ : ∀ x, ‖φ x‖ ≤ A / V := fun x => by
    have := phi_mem hA hV (hθ x) (hS x)
    rw [Real.norm_of_nonneg this.1]; exact this.2
  have bφ2 : ∀ x, ‖φ x ^ 2‖ ≤ (A / V) ^ 2 := fun x => by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (bφ x) 2
  have i1 : Integrable (fun x => φ x * C x) P := iC.bdd_mul mφ.aestronglyMeasurable (.of_forall bφ)
  have i2 : Integrable (fun x => φ x * S x) P := iS.bdd_mul mφ.aestronglyMeasurable (.of_forall bφ)
  have i3 : Integrable (fun x => φ x ^ 2 * S x) P := iS.bdd_mul (mφ.pow_const 2).aestronglyMeasurable (.of_forall bφ2)
  have e : ∫ x, (O x - 2 * φ x * C x + φ x ^ 2 * S x) ∂P = ∫ x, O x ∂P + ∫ x, (φ x ^ 2 * S x - 2 * β * (φ x * S x)) ∂P := by
    rw [integral_sub i3 (i2.const_mul _), integral_const_mul]
    have : ∀ x, O x - 2 * φ x * C x + φ x ^ 2 * S x = O x - 2 * (φ x * C x) + φ x ^ 2 * S x := fun x => by ring
    simp only [this]
    have i4 : Integrable (fun x => O x - 2 * (φ x * C x)) P := iO.sub (i1.const_mul 2)
    rw [integral_add i4 i3, integral_sub iO (i1.const_mul 2), integral_const_mul]
    change _ - 2 * (∫ x, φ x * C x ∂P) + _ = _
    rw [show ∫ x, φ x * C x ∂P = β * ∫ x, φ x * S x ∂P from hC]; ring
  change ∫ x, (O x - 2 * φ x * C x + φ x ^ 2 * S x) ∂P ≤ _
  rw [e]
  have h2 : ∫ x, (φ x ^ 2 * S x - 2 * β * (φ x * S x)) ∂P ≤ ∫ x, θ x * max 0 (A ^ 2 / V - 2 * A * β) ∂P :=
    integral_mono (i3.sub (i2.const_mul _)) (iθ.mul_const _) fun x => pull_le hA hV (hθ x) (hS x)
  rw [integral_mul_const] at h2
  have := mul_le_of_le_one_left (le_max_left 0 (A ^ 2 / V - 2 * A * β)) h1
  linarith

/-- A residual with conditional mean zero given `Z` integrates to zero against any function of `Z`. -/
lemma integral_comp_mul_eq_zero [IsProbabilityMeasure P] {F : Type*} [MeasurableSpace F] {Z : Ω → F} (hZ : Measurable Z)
    {r : Ω → ℝ} (hr : P[r | MeasurableSpace.comap Z inferInstance] =ᵐ[P] 0) (ir : Integrable r P)
    {h : F → ℝ} (hh : Measurable h) (i : Integrable (fun x => h (Z x) * r x) P) : ∫ x, h (Z x) * r x ∂P = 0 :=
  MeasureTheory.integral_mul_eq_zero_of_condExp hZ.comap_le (hh.comp (comap_measurable Z)).stronglyMeasurable i ir hr

end Core

/-! ### The world: second moments only -/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Cohort levels `L` with mean `m` and variance `τ²`, uncorrelated; estimation noise `e` with any covariance table `N`, uncorrelated with the
levels. First and second moments only. The own means are `L + e`. -/
structure World (P : Measure Ω) (m τ2 : ℝ) (N : J → J → ℝ) (L e : J → Ω → ℝ) : Prop where
  measL : ∀ j, Measurable (L j)
  mease : ∀ j, Measurable (e j)
  memL : ∀ j, MemLp (L j) 2 P
  meme : ∀ j, MemLp (e j) 2 P
  meanL : ∀ j, ∫ x, L j x ∂P = m
  meane : ∀ j, ∫ x, e j x ∂P = 0
  covL : ∀ i j, ∫ x, (L i x - m) * (L j x - m) ∂P = if i = j then τ2 else 0
  cove : ∀ i j, ∫ x, e i x * e j x ∂P = N i j
  cross : ∀ i j, ∫ x, (L i x - m) * e j x ∂P = 0

namespace World

variable {P : Measure Ω} [IsProbabilityMeasure P] {m τ2 : ℝ} {N : J → J → ℝ} {L e : J → Ω → ℝ} (H : World P m τ2 N L e)

/-- A linear form in the centred levels and the noise. -/
def lin (m : ℝ) (L e : J → Ω → ℝ) (a b : J → ℝ) (x : Ω) : ℝ := ∑ i, a i * (L i x - m) + ∑ i, b i * e i x

include H

lemma memLp_lin (a b : J → ℝ) : MemLp (lin m L e a b) 2 P :=
  (memLp_finsetSum _ fun i _ => ((H.memL i).sub (memLp_const m)).const_mul (a i)).add
    (memLp_finsetSum _ fun i _ => (H.meme i).const_mul (b i))

omit [IsProbabilityMeasure P] in
lemma measurable_lin (a b : J → ℝ) : Measurable (lin m L e a b) :=
  (Finset.measurable_sum _ fun i _ => ((H.measL i).sub_const m).const_mul (a i)).add
    (Finset.measurable_sum _ fun i _ => (H.mease i).const_mul (b i))

/-- Second moments of linear forms. -/
lemma integral_lin_lin (a b c d : J → ℝ) :
    ∫ x, lin m L e a b x * lin m L e c d x ∂P = τ2 * ∑ i, a i * c i + ∑ i, ∑ j, b i * d j * N i j := by
  have mU : ∀ i, MemLp (fun x => L i x - m) 2 P := fun i => (H.memL i).sub (memLp_const m)
  have i1 : ∀ i j, Integrable (fun x => a i * c j * ((L i x - m) * (L j x - m))) P := fun i j => ((mU i).integrable_mul (mU j)).const_mul _
  have i2 : ∀ i j, Integrable (fun x => a i * d j * ((L i x - m) * e j x)) P := fun i j => ((mU i).integrable_mul (H.meme j)).const_mul _
  have i3 : ∀ i j, Integrable (fun x => c i * b j * ((L i x - m) * e j x)) P := fun i j => ((mU i).integrable_mul (H.meme j)).const_mul _
  have i4 : ∀ i j, Integrable (fun x => b i * d j * (e i x * e j x)) P := fun i j => ((H.meme i).integrable_mul (H.meme j)).const_mul _
  have s : ∀ {f : J → J → Ω → ℝ}, (∀ i j, Integrable (f i j) P) → Integrable (fun x => ∑ i, ∑ j, f i j x) P := fun hf =>
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hf i j
  have t : ∀ {f : J → J → Ω → ℝ}, (∀ i j, Integrable (f i j) P) → ∫ x, ∑ i, ∑ j, f i j x ∂P = ∑ i, ∑ j, ∫ x, f i j x ∂P := fun hf => by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hf i j]
    exact sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hf i j
  have e0 : ∀ x, lin m L e a b x * lin m L e c d x = (∑ i, ∑ j, a i * c j * ((L i x - m) * (L j x - m)))
      + ((∑ i, ∑ j, a i * d j * ((L i x - m) * e j x)) + ((∑ i, ∑ j, c i * b j * ((L i x - m) * e j x))
      + ∑ i, ∑ j, b i * d j * (e i x * e j x))) := fun x => by
    have h : ∀ A B C D : ℝ, (A + B) * (C + D) = A * C + (A * D + (C * B + B * D)) := fun _ _ _ _ => by ring
    simp only [lin]
    rw [h, sum_mul_sum, sum_mul_sum, sum_mul_sum, sum_mul_sum]
    congr 1
    · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    · congr 1
      · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      · congr 1 <;> exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have j3 : Integrable (fun x => (∑ i, ∑ j, c i * b j * ((L i x - m) * e j x)) + ∑ i, ∑ j, b i * d j * (e i x * e j x)) P := (s i3).add (s i4)
  have j2 : Integrable (fun x => (∑ i, ∑ j, a i * d j * ((L i x - m) * e j x)) + ((∑ i, ∑ j, c i * b j * ((L i x - m) * e j x))
      + ∑ i, ∑ j, b i * d j * (e i x * e j x))) P := (s i2).add j3
  simp only [e0]
  rw [integral_add (s i1) j2, integral_add (s i2) j3, integral_add (s i3) (s i4), t i1, t i2, t i3, t i4]
  simp only [integral_const_mul, H.covL, H.cross, H.cove, mul_zero, sum_const_zero, zero_add, mul_ite, sum_ite_eq, mem_univ, ite_true, mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by ring

omit [IsProbabilityMeasure P] H in
/-- The error of a linear rule with weights summing to one, as a linear form. -/
lemma rule_eq {d : J → ℝ} (hd : ∑ i, d i = 1) (j : J) (x : Ω) :
    ∑ i, d i * (L i x + e i x) - L j x = lin m L e (fun i => d i - if i = j then 1 else 0) d x := by
  have h1 : ∑ i, d i * (L i x - m) = ∑ i, d i * L i x - m := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hd, one_mul]
  simp only [lin, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, h1, mul_add, sum_add_distrib]
  ring

/-- Mean squared error of a linear rule with weights summing to one. -/
lemma integral_rule {d : J → ℝ} (hd : ∑ i, d i = 1) (j : J) :
    ∫ x, (∑ i, d i * (L i x + e i x) - L j x) ^ 2 ∂P
      = τ2 * ∑ i, (d i - if i = j then 1 else 0) ^ 2 + ∑ i, ∑ k, d i * d k * N i k := by
  simp only [rule_eq (m := m) hd, sq]
  exact H.integral_lin_lin (fun i => d i - if i = j then 1 else 0) d (fun i => d i - if i = j then 1 else 0) d

end World

end Credibility.FittedBest
