import Credibility.Selection.SafetyMultiplier
import Credibility.HigherMoments.Cumulants

/-!
# What the portfolio factor can cost, without the levels' size (Finding 162) [F]

The factor `ω̂ = (1 − N̂/S)⁺` of `SafetyMultiplier` (Finding 157), for the rate `reference + ω̂·(own − reference)`. The mean bound
there held for a reference given in advance and the true total noise, and contained the squared levels `wδ²`. Here:

* `sq_le_max_mul`: the inequality in numbers. In every data set the price is at most `6A²/Δ + 2(E − N̂)²/max(E, N̂)`; `Δ` the
  levels' total square, `A` the product of levels and noise, `E` the noise's total square. `A²/Δ` does not grow with the levels.
* `IsResidual`: what the reference may be: given in advance (`isResidual_one`), or any average or tariff fitted by least
  squares to the same data in the weights `q` (`isResidual_fit`).
* `loss_factor_le`: the bound in every data set, against every common factor `ω ∈ [0, 1]`: own experience (`1`), the reference (`0`).
* `integral_loss_factor_le`: on average at most `6c + 4(E(E − N)² + E(N̂ − N)²)/N`; the noise may be correlated and of any law, `N̂` any
  estimate from the same data.
* `integral_loss_factor_le_of_indep`: independent cohorts, noise variances estimated from the same data: at most
  `(6 + 4K + 4K')·maxⱼ qⱼvⱼ`, `K` and `K'` bounds for the relative variances of `ε²` (`K ≥ 2`) and of the variance estimates. With `q` the volumes and noise
  `σ²/wⱼ` that is a number of cohorts' noise `σ²` set by `K` and `K'`, for every number of cohorts, all volumes and all levels.
-/

open Finset Matrix MeasureTheory ProbabilityTheory

namespace Credibility.SafetyMultiplier

/-! ### The inequality in numbers -/

/-- `(x − y)²/max(x, y) ≤ 2((x − N)² + (y − N)²)/N`. -/
lemma sq_sub_mul_le {x y N : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x - y) ^ 2 * N ≤ max x y * (2 * ((x - N) ^ 2 + (y - N) ^ 2)) := by
  wlog h : y ≤ x generalizing x y
  · have := this hy hx (le_of_not_ge h)
    rw [max_comm]; nlinarith
  rw [max_eq_left h]
  rcases le_total N x with h1 | h1
  · nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (x - y)),
      mul_nonneg hx (sq_nonneg (x + y - 2 * N))]
  · -- `p = N − x ≤ q = N − y`
    have h2 : (x - y) ^ 2 ≤ (N - y) ^ 2 := by nlinarith
    have h3 : (x - y) * N ≤ x * (N - y) := by nlinarith
    have h4 : 0 ≤ x - y := by linarith
    calc (x - y) ^ 2 * N = (x - y) * ((x - y) * N) := by ring
      _ ≤ (x - y) * (x * (N - y)) := mul_le_mul_of_nonneg_left h3 h4
      _ ≤ (N - y) * (x * (N - y)) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hx (by linarith))
      _ ≤ _ := by nlinarith [mul_nonneg hx (sq_nonneg (N - y)), mul_nonneg hx (sq_nonneg (x - N))]

/-- The part of the noise along the levels, `g`, taken off: `b = E − g`. -/
lemma sq_sub_le_of_le {b E y f : ℝ} (hb : 0 ≤ b) (hbE : b ≤ E) (hy : 0 ≤ y)
    (hf : (E - y) ^ 2 ≤ max E y * f) (hf0 : 0 ≤ f) :
    (b - y) ^ 2 ≤ max b y * (f + 2 * (E - b)) := by
  have hg : 0 ≤ E - b := by linarith
  rcases le_total y b with h | h
  · rw [max_eq_left h]
    rw [max_eq_left (h.trans hbE)] at hf
    rcases hb.eq_or_lt with h0 | h0
    · have : y = 0 := le_antisymm (h0 ▸ h) hy
      subst h0; subst this; simp
    · have hE : 0 < E := h0.trans_le hbE
      have h1 : (b - y) ^ 2 * E ≤ (E - y) ^ 2 * b := by
        have : (E - y) ^ 2 * b - (b - y) ^ 2 * E = (E - b) * (E * b - y ^ 2) := by ring
        nlinarith [mul_nonneg hg (show 0 ≤ E * b - y ^ 2 by nlinarith)]
      have h2 : (b - y) ^ 2 ≤ b * f :=
        le_of_mul_le_mul_right (h1.trans (by nlinarith [mul_le_mul_of_nonneg_right hf hb])) hE
      nlinarith [mul_nonneg hb hg]
  · rw [max_eq_right h]
    rcases le_total E y with h1 | h1
    · rw [max_eq_right h1] at hf
      nlinarith [mul_nonneg hg (show 0 ≤ y - (y - E) - (E - b) by linarith),
        mul_nonneg hg (show 0 ≤ E by linarith), mul_nonneg hg (show 0 ≤ b by linarith)]
    · nlinarith [mul_nonneg hy hf0, mul_nonneg hg hy, mul_nonneg hb (sub_nonneg.2 h),
        mul_nonneg (sub_nonneg.2 h) (show 0 ≤ E - y by linarith), mul_nonneg hy (show 0 ≤ E - y by linarith)]

/-- **The inequality behind the bound.** `Δ` the levels' size, `E` the noise's, `A` their product (`A² ≤ ΔE`), `S = Δ + 2A + E`
the data's, `y` the noise estimate. The error `A + E − y` of the noise estimate, squared and divided by
`max(S, y)`, is at most `6A²/Δ + 2(E − y)²/max(E, y)`: no term grows with the levels. -/
theorem sq_le_max_mul {Δ A E y f : ℝ} (hΔ : 0 ≤ Δ) (hE : 0 ≤ E) (hA : A ^ 2 ≤ Δ * E) (hy : 0 ≤ y)
    (hf : (E - y) ^ 2 ≤ max E y * f) (hf0 : 0 ≤ f) :
    (A + E - y) ^ 2 ≤ max (Δ + 2 * A + E) y * (6 * (A ^ 2 / Δ) + 2 * f) := by
  obtain ⟨g, hg⟩ : ∃ g, g = A ^ 2 / Δ := ⟨_, rfl⟩
  have hg0 : 0 ≤ g := hg ▸ div_nonneg (sq_nonneg _) hΔ
  have hgE : g ≤ E := by
    rw [hg]
    rcases hΔ.eq_or_lt with h | h
    · rw [← h]; simpa using hE
    · rw [div_le_iff₀ h]; linarith
  -- `T = (Δ + A)²/Δ`
  have hT : 0 ≤ Δ + 2 * A + g ∧ (A + g) ^ 2 = g * (Δ + 2 * A + g) := by
    rcases hΔ.eq_or_lt with h | h
    · have hA0 : A = 0 := by
        have : A ^ 2 ≤ 0 := by rw [← h] at hA; simpa using hA
        exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg A))
      have : g = 0 := by rw [hg, ← h]; simp
      rw [hA0, this, ← h]; norm_num
    · have h2 : Δ + 2 * A + g = (Δ + A) ^ 2 / Δ := by rw [hg]; field_simp; ring
      refine ⟨h2 ▸ div_nonneg (sq_nonneg _) h.le, ?_⟩
      rw [hg]; field_simp; ring
  rw [← hg]
  have h1 := sq_sub_le_of_le (b := E - g) (by linarith) (by linarith) hy hf hf0
  have h2 : max (E - g) y ≤ max (Δ + 2 * A + E) y := max_le_max_right _ (by linarith [hT.1])
  have h3 : Δ + 2 * A + g ≤ max (Δ + 2 * A + E) y := le_trans (by linarith) (le_max_left _ _)
  have h4 : (E - g - y) ^ 2 ≤ max (Δ + 2 * A + E) y * (f + 2 * g) := by
    have : E - (E - g) = g := by ring
    rw [this] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by linarith))
  have h5 : (A + g) ^ 2 ≤ max (Δ + 2 * A + E) y * g := by
    rw [hT.2, mul_comm]; exact mul_le_mul_of_nonneg_right h3 hg0
  nlinarith [sq_nonneg (A + g - (E - g - y))]

/-! ### In every data set -/

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- `R` takes a reference fitted by least squares in the weights `q` off the data: a projection, self-adjoint in `q`.
`R = 1`: the reference is given in advance (and subtracted from the data and the levels). The matrix is `diag(1/q)·residK` of
`TariffTau2`, where its diagonal is one minus the leverage. -/
structure IsResidual (q : J → ℝ) (R : Matrix J J ℝ) : Prop where
  idem : R * R = R
  symm : ∀ i j, q i * R i j = q j * R j i

section Pointwise

variable {q : J → ℝ} {R : Matrix J J ℝ}

lemma isResidual_one (q : J → ℝ) : IsResidual q 1 :=
  ⟨by simp, fun i j => by
    rcases eq_or_ne i j with rfl | h
    · rfl
    · simp [h, h.symm]⟩

/-- **Any average or tariff fitted by least squares in the weights `q`** (the volume-weighted average when `q` are the volumes). -/
lemma isResidual_fit {p : Type*} [Fintype p] [DecidableEq p] (X : Matrix J p ℝ)
    (hX : IsUnit (Xᵀ * diagonal q * X).det) :
    IsResidual q (1 - X * (Xᵀ * diagonal q * X)⁻¹ * Xᵀ * diagonal q) := by
  set G := Xᵀ * diagonal q * X with hG
  have hGs : Gᵀ = G := by simp [hG, Matrix.mul_assoc]
  constructor
  · have : X * G⁻¹ * Xᵀ * diagonal q * (X * G⁻¹ * Xᵀ * diagonal q) = X * G⁻¹ * Xᵀ * diagonal q := by
      calc _ = X * (G⁻¹ * (Xᵀ * diagonal q * X)) * G⁻¹ * Xᵀ * diagonal q := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [← hG, nonsing_inv_mul _ hX, Matrix.mul_one]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, this]; simp
  · have h : (diagonal q * (1 - X * G⁻¹ * Xᵀ * diagonal q))ᵀ
        = diagonal q * (1 - X * G⁻¹ * Xᵀ * diagonal q) := by
      have hi : (G⁻¹)ᵀ = G⁻¹ := by rw [transpose_nonsing_inv, hGs]
      simp [Matrix.mul_sub, Matrix.mul_assoc, hi]
    intro i j
    have := congrFun (congrFun h j) i
    simpa [diagonal_mul, transpose_apply] using this

omit [DecidableEq J] in
/-- `Σq(Ra)(Rb) = Σq(Ra)b`. -/
lemma IsResidual.sum_mul (h : IsResidual q R) (a b : J → ℝ) :
    ∑ j, q j * (R.mulVec a j * R.mulVec b j) = ∑ j, q j * (R.mulVec a j * b j) := by
  have h1 : ∀ a b : J → ℝ, ∑ j, q j * (R.mulVec b j * a j) = ∑ j, q j * (R.mulVec a j * b j) := by
    intro a b
    simp only [mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    linear_combination (a j * b i) * h.symm j i
  have h2 := h1 (R.mulVec a) b
  rw [mulVec_mulVec, h.idem] at h2
  rw [← h2]
  exact sum_congr rfl fun j _ => by ring

omit [DecidableEq J] in
/-- **The regret in every data set, without the levels' size.** `μ` the levels and `ε` the noise (`y = μ + ε`), `u = Ry` the data
minus the fitted reference, `N̂ ≥ 0` any estimate of the total noise, `E = Σq(Rε)²`. Against every common factor
`ω ∈ [0, 1]`, own experience and the reference included, the factor `(1 − N̂/S)⁺` loses at most `6A²/Δ + 2f`,
`(E − N̂)² ≤ max(E, N̂)·f`; `Δ = Σq(Rμ)²` and `A = Σq(Rμ)ε`. -/
theorem loss_factor_le (hq : ∀ j, 0 < q j) (hR : IsResidual q R) (μ ε : J → ℝ) {Nh f : ℝ} (hNh : 0 ≤ Nh)
    (hf : (∑ j, q j * R.mulVec ε j ^ 2 - Nh) ^ 2 ≤ max (∑ j, q j * R.mulVec ε j ^ 2) Nh * f) (hf0 : 0 ≤ f)
    {ω : ℝ} (h0 : 0 ≤ ω) (h1 : ω ≤ 1) :
    ∑ j, q j * ((μ j + ε j - R.mulVec (μ + ε) j) + factor q (R.mulVec (μ + ε)) Nh * R.mulVec (μ + ε) j - μ j) ^ 2
      ≤ ∑ j, q j * ((μ j + ε j - R.mulVec (μ + ε) j) + ω * R.mulVec (μ + ε) j - μ j) ^ 2
        + (6 * ((∑ j, q j * (R.mulVec μ j * ε j)) ^ 2 / ∑ j, q j * R.mulVec μ j ^ 2) + 2 * f) := by
  set u := R.mulVec (μ + ε) with hu
  set Δ := ∑ j, q j * R.mulVec μ j ^ 2 with hΔ
  set E := ∑ j, q j * R.mulVec ε j ^ 2 with hE
  set A := ∑ j, q j * (R.mulVec μ j * ε j) with hA
  have hue : ∀ j, u j = R.mulVec μ j + R.mulVec ε j := fun j => by rw [hu, mulVec_add]; rfl
  have hΔ0 : 0 ≤ Δ := sum_nonneg fun j _ => mul_nonneg (hq j).le (sq_nonneg _)
  have hE0 : 0 ≤ E := sum_nonneg fun j _ => mul_nonneg (hq j).le (sq_nonneg _)
  have hA' : A = ∑ j, q j * (R.mulVec μ j * R.mulVec ε j) := (hR.sum_mul μ ε).symm
  have hE' : E = ∑ j, q j * (R.mulVec ε j * ε j) := by
    rw [← hR.sum_mul]; exact sum_congr rfl fun j _ => by ring
  have hCS : A ^ 2 ≤ Δ * E := by
    rw [hA']
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ => mul_nonneg (hq j).le (sq_nonneg _))
      (fun j _ => mul_nonneg (hq j).le (sq_nonneg _)) fun j _ => le_of_eq (by ring)
  have hS : ∑ j, q j * u j ^ 2 = Δ + 2 * A + E := by
    rw [hA', hΔ, hE, Finset.mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by rw [hue]; ring
  have hξ : ∑ j, q j * (u j * (u j - (u j - ε j))) = A + E := by
    rw [hA, hE', ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by rw [hue]; ring
  have key := sq_le_max_mul hΔ0 hE0 hCS hNh hf hf0
  have hB : 0 ≤ 6 * (A ^ 2 / Δ) + 2 * f := by positivity
  have hS0 : 0 ≤ ∑ j, q j * u j ^ 2 := sum_nonneg fun j _ => mul_nonneg (hq j).le (sq_nonneg _)
  rcases hS0.eq_or_lt with h | h
  · have hz : ∀ j, u j = 0 := fun j => by
      have := (sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hq j).le (sq_nonneg (u j))).1 h.symm j (mem_univ j)
      exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_left (hq j).ne')
    simp only [hz, mul_zero]
    linarith
  · have h3 := truncated_regret_le q u (fun j => u j - ε j) hNh h h0 h1
    rw [hξ] at h3
    rw [hS] at h h3
    have hM : 0 < max (Δ + 2 * A + E) Nh := h.trans_le (le_max_left _ _)
    have h4 := le_of_mul_le_mul_left (h3.trans key) hM
    have e : ∀ x : ℝ, ∑ j, q j * ((μ j + ε j - u j) + x * u j - μ j) ^ 2
        = ∑ j, q j * (x * u j - (u j - ε j)) ^ 2 := fun x => sum_congr rfl fun j _ => by ring
    rw [e, e]
    linarith

end Pointwise

/-! ### On average -/

section Mean

variable {q : J → ℝ} {R : Matrix J J ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ε : J → Ω → ℝ} {μ : J → ℝ}

omit [DecidableEq J] [IsProbabilityMeasure P] in
lemma memLp_mulVec {p : ENNReal} (h : ∀ j, MemLp (ε j) p P) (R : Matrix J J ℝ) (j : J) :
    MemLp (fun x => R.mulVec (fun i => ε i x) j) p P := by
  simp only [mulVec, dotProduct]
  exact memLp_finsetSum _ fun i _ => (h i).const_mul _

omit [DecidableEq J] [IsProbabilityMeasure P] in
lemma memLp_noise (h : ∀ j, MemLp (ε j) 4 P) :
    MemLp (fun x => ∑ j, q j * R.mulVec (fun i => ε i x) j ^ 2) 2 P := by
  have := ENNReal.holderTriple_four_four_two
  refine memLp_finsetSum _ fun j _ => MemLp.const_mul ?_ _
  have := (memLp_mulVec h R j).mul (memLp_mulVec h R j) (p := 4) (q := 4) (r := 2)
  refine (memLp_congr_ae (.of_forall fun x => ?_)).1 this
  simp [pow_two]

omit [DecidableEq J] in
/-- **The portfolio factor on average.** The reference is given or fitted to the same data in the weights `q`; the noise `ε` may
be correlated and of any law with fourth moments, `c` a bound for the noise per unit weight (`E(Σxⱼεⱼ)² ≤ cΣxⱼ²/qⱼ`; for uncorrelated
noise `c = maxⱼ qⱼvⱼ`); `N̂ ≥ 0` any estimate, from the same data or not, of the total noise `N` left after the fit.
Against every common factor `ω ∈ [0, 1]` the loss is at most `6c + 4(E(E − N)² + E(N̂ − N)²)/N`. The levels' size does not enter. -/
theorem integral_loss_factor_le (hq : ∀ j, 0 < q j) (hR : IsResidual q R) (h4 : ∀ j, MemLp (ε j) 4 P)
    {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ a : J → ℝ, ∫ x, (∑ j, a j * ε j x) ^ 2 ∂P ≤ c * ∑ j, a j ^ 2 / q j)
    {Nh : Ω → ℝ} (hNh : ∀ x, 0 ≤ Nh x) (hNh2 : MemLp Nh 2 P) {N : ℝ} (hN : 0 < N)
    {ω : ℝ} (h0 : 0 ≤ ω) (h1 : ω ≤ 1) :
    ∫ x, ∑ j, q j * ((μ j + ε j x - R.mulVec (μ + fun i => ε i x) j)
        + factor q (R.mulVec (μ + fun i => ε i x)) (Nh x) * R.mulVec (μ + fun i => ε i x) j - μ j) ^ 2 ∂P
      ≤ ∫ x, ∑ j, q j * ((μ j + ε j x - R.mulVec (μ + fun i => ε i x) j)
          + ω * R.mulVec (μ + fun i => ε i x) j - μ j) ^ 2 ∂P
        + (6 * c + 4 * (∫ x, (∑ j, q j * R.mulVec (fun i => ε i x) j ^ 2 - N) ^ 2 ∂P
          + ∫ x, (Nh x - N) ^ 2 ∂P) / N) := by
  have h2 : ∀ j, MemLp (ε j) 2 P := fun j => (h4 j).mono_exponent (by norm_num)
  set Δ := ∑ j, q j * R.mulVec μ j ^ 2 with hΔ
  have hΔ0 : 0 ≤ Δ := sum_nonneg fun j _ => mul_nonneg (hq j).le (sq_nonneg _)
  -- the part along the levels
  have hAint : MemLp (fun x => ∑ j, q j * (R.mulVec μ j * ε j x)) 2 P :=
    memLp_finsetSum _ fun j _ => ((h2 j).const_mul _).const_mul _
  have hA : ∫ x, (∑ j, q j * (R.mulVec μ j * ε j x)) ^ 2 / Δ ∂P ≤ c := by
    rw [integral_div]
    rcases hΔ0.eq_or_lt with h | h
    · rw [← h]; simpa using hc0
    · rw [div_le_iff₀ h]
      have := hc fun j => q j * R.mulVec μ j
      have e : ∑ j, (q j * R.mulVec μ j) ^ 2 / q j = Δ :=
        sum_congr rfl fun j _ => by have := (hq j).ne'; field_simp
      rw [e] at this
      simpa [mul_assoc] using this
  have hE := memLp_noise (q := q) (R := R) h4
  have i1 : Integrable (fun x => (∑ j, q j * (R.mulVec μ j * ε j x)) ^ 2 / Δ) P := hAint.integrable_sq.div_const _
  have i2 : Integrable (fun x => (∑ j, q j * R.mulVec (fun i => ε i x) j ^ 2 - N) ^ 2) P :=
    (hE.sub (memLp_const N)).integrable_sq
  have i3 : Integrable (fun x => (Nh x - N) ^ 2) P := (hNh2.sub (memLp_const N)).integrable_sq
  have i0 : Integrable (fun x => ∑ j, q j * ((μ j + ε j x - R.mulVec (μ + fun i => ε i x) j)
      + ω * R.mulVec (μ + fun i => ε i x) j - μ j) ^ 2) P := by
    refine integrable_finsetSum _ fun j _ => Integrable.const_mul ?_ _
    have m1 := memLp_mulVec (P := P) (p := 2) (ε := fun i x => μ i + ε i x) (fun i => (memLp_const _).add (h2 i)) R j
    exact (((((memLp_const (μ j)).add (h2 j)).sub m1).add (m1.const_mul ω)).sub (memLp_const (μ j))).integrable_sq
  set F := fun x => 6 * ((∑ j, q j * (R.mulVec μ j * ε j x)) ^ 2 / Δ)
    + 4 / N * ((∑ j, q j * R.mulVec (fun i => ε i x) j ^ 2 - N) ^ 2 + (Nh x - N) ^ 2) with hF
  have iF : Integrable F P := (i1.const_mul 6).add ((i2.add i3).const_mul _)
  have hFle : ∫ x, F x ∂P ≤ 6 * c + 4 * (∫ x, (∑ j, q j * R.mulVec (fun i => ε i x) j ^ 2 - N) ^ 2 ∂P
      + ∫ x, (Nh x - N) ^ 2 ∂P) / N := by
    have e1 := integral_add (i1.const_mul 6) ((i2.add i3).const_mul (4 / N))
    have e2 := integral_add i2 i3
    simp only [Pi.add_apply] at e1 e2
    simp only [hF]
    rw [e1, integral_const_mul, integral_const_mul, e2]
    have : ∀ t : ℝ, 4 / N * t = 4 * t / N := fun t => by ring
    rw [this]
    linarith
  refine le_trans ?_ (add_le_add_right hFle _)
  rw [← integral_add i0 iF]
  refine integral_mono_of_nonneg (.of_forall fun x => sum_nonneg fun j _ => mul_nonneg (hq j).le (sq_nonneg _))
    (i0.add iF) (.of_forall fun x => ?_)
  have hE0 : 0 ≤ ∑ j, q j * R.mulVec (fun i => ε i x) j ^ 2 :=
    sum_nonneg fun j _ => mul_nonneg (hq j).le (sq_nonneg _)
  have key := loss_factor_le hq hR μ (fun i => ε i x) (hNh x)
    (f := 2 * ((∑ j, q j * R.mulVec (fun i => ε i x) j ^ 2 - N) ^ 2 + (Nh x - N) ^ 2) / N)
    (by rw [mul_div_assoc', le_div_iff₀ hN]; exact sq_sub_mul_le hE0 (hNh x)) (by positivity) h0 h1
  refine key.trans (le_of_eq ?_)
  simp only [hF]
  ring

/-! ### Independent cohorts -/

omit [DecidableEq J] in
lemma IsResidual.sum_sq_div (hq : ∀ j, 0 < q j) (hR : IsResidual q R) (i : J) :
    ∑ j, (q i * R i j) ^ 2 / q j = q i * R i i := by
  have h : R i i = ∑ j, R i j * R j i := by
    conv_lhs => rw [← hR.idem]
    exact Matrix.mul_apply
  rw [h, Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have h1 := (hq j).ne'
  rw [div_eq_iff h1]
  linear_combination (q i * R i j) * hR.symm i j

omit [DecidableEq J] in
lemma IsResidual.diag_nonneg (hq : ∀ j, 0 < q j) (hR : IsResidual q R) (i : J) : 0 ≤ q i * R i i := by
  rw [← hR.sum_sq_div hq i]; exact sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hq j).le

omit [DecidableEq J] in
lemma IsResidual.diag_le (hq : ∀ j, 0 < q j) (hR : IsResidual q R) (i : J) : q i * R i i ≤ q i := by
  have h0 := hR.diag_nonneg hq i
  have h1 : (q i * R i i) ^ 2 / q i ≤ q i * R i i := by
    conv_rhs => rw [← hR.sum_sq_div hq i]
    exact single_le_sum (f := fun j => (q i * R i j) ^ 2 / q j) (fun j _ => div_nonneg (sq_nonneg _) (hq j).le) (mem_univ i)
  rw [div_le_iff₀ (hq i)] at h1
  by_contra h
  push Not at h
  nlinarith [hq i]

/-- The noise left after the fit has a relative variance of the order of one cohort in the portfolio:
`E(E − N)² ≤ KcN`, `N = Σⱼ qⱼRⱼⱼvⱼ`, for independent noise with `Eε⁴ ≤ (K + 1)v²`. -/
theorem integral_noise_sub_sq_le (hq : ∀ j, 0 < q j) (hR : IsResidual q R) (hind : iIndepFun ε P)
    (hm : ∀ j, Measurable (ε j)) (h4 : ∀ j, MemLp (ε j) 4 P) (hε : ∀ j, ∫ x, ε j x ∂P = 0) {v : J → ℝ}
    (hv : ∀ j, ∫ x, ε j x * ε j x ∂P = v j) {K c : ℝ} (hK : 2 ≤ K)
    (hκ : ∀ j, ∫ x, ε j x * ε j x * ε j x * ε j x ∂P ≤ (K + 1) * v j ^ 2) (hc : ∀ j, q j * v j ≤ c) :
    ∫ x, (∑ j, q j * R.mulVec (fun i => ε i x) j ^ 2 - ∑ j, q j * R j j * v j) ^ 2 ∂P
      ≤ K * (c * ∑ j, q j * R j j * v j) := by
  have hv0 : ∀ j, 0 ≤ v j := fun j => by rw [← hv]; exact integral_nonneg fun x => mul_self_nonneg _
  set A : Matrix J J ℝ := fun i j => q i * R i j with hA
  have hAs : ∀ i j, A j i = A i j := fun i j => (hR.symm i j).symm
  have hquad : ∀ x, ∑ j, q j * R.mulVec (fun i => ε i x) j ^ 2 = ∑ i, ∑ j, A i j * ε i x * ε j x := by
    intro x
    have := hR.sum_mul (fun i => ε i x) (fun i => ε i x)
    simp only [← pow_two] at this
    rw [this]
    refine sum_congr rfl fun i _ => ?_
    simp only [mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, hA]
    exact sum_congr rfl fun j _ => by ring
  have hE := memLp_noise (q := q) (R := R) h4
  have hmean : ∫ x, ∑ j, q j * R.mulVec (fun i => ε i x) j ^ 2 ∂P = ∑ j, q j * R j j * v j := by
    simp only [hquad]
    have := ENNReal.holderTriple_four_four_two
    have hi : ∀ i j, Integrable (fun x => A i j * ε i x * ε j x) P := fun i j => by
      have h : MemLp (fun ω => ε i ω * ε j ω) 2 P := (h4 i).mul (h4 j) (p := 4) (q := 4) (r := 2)
      simpa [mul_assoc] using (h.const_mul (A i j)).integrable one_le_two
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hi i j]
    simp only [mul_assoc, integral_const_mul, Cumulants.integral_mul2_indep ε hind hm hε v hv]
    simp [hA, mul_assoc]
  have hvar := variance_eq_integral hE.aestronglyMeasurable.aemeasurable
  rw [hmean] at hvar
  rw [← hvar]
  simp only [hquad]
  have key := Cumulants.variance_quad_of_sources ε hind hm h4 hε v (fun s => ∫ x, ε s x * ε s x * ε s x ∂P)
    (fun s => ∫ x, ε s x * ε s x * ε s x * ε s x ∂P - 3 * v s ^ 2) hv (fun _ => rfl) (fun _ => by ring)
    (1 : Matrix J J ℝ) 0 A hAs
  have h1 : ∀ x i, ∑ s, (1 : Matrix J J ℝ) i s * ε s x = ε i x := fun x i => by simp [Matrix.one_apply]
  simp only [h1, Pi.zero_apply, zero_add, Matrix.one_mul, transpose_one, Matrix.mul_one, mulVec_zero, zero_dotProduct, mul_zero,
    sum_const_zero, add_zero] at key
  rw [key]
  have ht : trace (A * diagonal v * A * diagonal v) = ∑ i, ∑ j, A i j ^ 2 * v i * v j := by
    have e : ∀ i j, (A * diagonal v) i j = A i j * v j := fun i j => Matrix.mul_diagonal v A i j
    rw [show A * diagonal v * A * diagonal v = (A * diagonal v) * (A * diagonal v) by simp only [Matrix.mul_assoc]]
    refine sum_congr rfl fun i _ => (Matrix.mul_apply.trans (sum_congr rfl fun j _ => ?_))
    rw [e, e]
    linear_combination (A i j * v i * v j) * hAs i j
  have hT : ∑ i, ∑ j, A i j ^ 2 * v i * v j ≤ c * ∑ j, q j * R j j * v j := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← hR.sum_sq_div hq i, Finset.sum_mul, Finset.mul_sum]
    refine sum_le_sum fun j _ => ?_
    have h1 : v j ≤ c / q j := by rw [le_div_iff₀ (hq j)]; linarith [hc j]
    calc A i j ^ 2 * v i * v j ≤ A i j ^ 2 * v i * (c / q j) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg _) (hv0 i))
      _ = _ := by simp only [hA]; ring
  have hD : ∑ s, A s s ^ 2 * v s * v s ≤ ∑ i, ∑ j, A i j ^ 2 * v i * v j :=
    sum_le_sum fun i _ => single_le_sum (f := fun j => A i j ^ 2 * v i * v j)
      (fun j _ => mul_nonneg (mul_nonneg (sq_nonneg _) (hv0 i)) (hv0 j)) (mem_univ i)
  have hF : ∑ s, (∫ x, ε s x * ε s x * ε s x * ε s x ∂P - 3 * v s ^ 2) * A s s ^ 2
      ≤ (K - 2) * ∑ s, A s s ^ 2 * v s * v s := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun s _ => ?_
    nlinarith [mul_le_mul_of_nonneg_right (hκ s) (sq_nonneg (A s s))]
  rw [ht]
  nlinarith [mul_le_mul_of_nonneg_left hD (show 0 ≤ K - 2 by linarith),
    mul_le_mul_of_nonneg_left hT (show 0 ≤ K by linarith)]

/-- **Independent cohorts, everything estimated from the same data.** Noise `εⱼ` with variance `vⱼ` and `Eε⁴ ≤ (K + 1)v²`
(`K = 2` under normal noise), noise variances estimated without bias by `sⱼ ≥ 0`, uncorrelated between cohorts, with
`Var sⱼ ≤ K'vⱼ²` (`sⱼ` and `εⱼ` of the same cohort may depend on each other, as skewed claims make them), `N̂ = Σⱼ qⱼRⱼⱼsⱼ`.
With `qⱼvⱼ ≤ c` for every cohort the fitted factor loses on average at most `(6 + 4K + 4K')c`: with `q` the volumes and
noise `σ²/wⱼ` a number of cohorts' noise `σ²` set by `K` and `K'`, whatever the number of cohorts, the volumes and the levels. -/
theorem integral_loss_factor_le_of_indep (hq : ∀ j, 0 < q j) (hR : IsResidual q R) (hind : iIndepFun ε P)
    (hm : ∀ j, Measurable (ε j)) (h4 : ∀ j, MemLp (ε j) 4 P) (hε : ∀ j, ∫ x, ε j x ∂P = 0) {v : J → ℝ}
    (hv : ∀ j, ∫ x, ε j x * ε j x ∂P = v j) {K K' c : ℝ} (hK : 2 ≤ K)
    (hκ : ∀ j, ∫ x, ε j x * ε j x * ε j x * ε j x ∂P ≤ (K + 1) * v j ^ 2) (hc : ∀ j, q j * v j ≤ c)
    {s : J → Ω → ℝ} (hs0 : ∀ j x, 0 ≤ s j x) (hs : ∀ j, MemLp (s j) 2 P) (hsv : ∀ j, ∫ x, s j x ∂P = v j)
    (hK' : 0 ≤ K') (hsc : ∀ i j, i ≠ j → covariance (s i) (s j) P = 0) (hs2 : ∀ j, variance (s j) P ≤ K' * v j ^ 2)
    (hN : 0 < ∑ j, q j * R j j * v j) {ω : ℝ} (h0 : 0 ≤ ω) (h1 : ω ≤ 1) :
    ∫ x, ∑ j, q j * ((μ j + ε j x - R.mulVec (μ + fun i => ε i x) j)
        + factor q (R.mulVec (μ + fun i => ε i x)) (∑ j, q j * R j j * s j x) * R.mulVec (μ + fun i => ε i x) j - μ j) ^ 2 ∂P
      ≤ ∫ x, ∑ j, q j * ((μ j + ε j x - R.mulVec (μ + fun i => ε i x) j)
          + ω * R.mulVec (μ + fun i => ε i x) j - μ j) ^ 2 ∂P + (6 + 4 * K + 4 * K') * c := by
  have hv0 : ∀ j, 0 ≤ v j := fun j => by rw [← hv]; exact integral_nonneg fun x => mul_self_nonneg _
  have h2 : ∀ j, MemLp (ε j) 2 P := fun j => (h4 j).mono_exponent (by norm_num)
  obtain ⟨j₀⟩ : Nonempty J := by
    by_contra h; rw [not_nonempty_iff] at h; simp at hN
  have hc0 : 0 ≤ c := (mul_nonneg (hq j₀).le (hv0 j₀)).trans (hc j₀)
  set N := ∑ j, q j * R j j * v j with hNd
  -- the noise per unit weight
  have hcov : ∀ a : J → ℝ, ∫ x, (∑ j, a j * ε j x) ^ 2 ∂P ≤ c * ∑ j, a j ^ 2 / q j := by
    intro a
    have e : ∀ x, (∑ j, a j * ε j x) ^ 2 = ∑ i, ∑ j, a i * a j * (ε i x * ε j x) := fun x => by
      rw [pow_two, Finset.sum_mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    have hi : ∀ i j, Integrable (fun x => a i * a j * (ε i x * ε j x)) P := fun i j =>
      ((h2 i).integrable_mul (h2 j)).const_mul _
    simp only [e]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j, Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hi i j]
    simp only [integral_const_mul, Cumulants.integral_mul2_indep ε hind hm hε v hv, mul_ite, mul_zero, sum_ite_eq,
      mem_univ, ite_true]
    have h1 : v i ≤ c / q i := by rw [le_div_iff₀ (hq i)]; linarith [hc i]
    calc a i * a i * v i ≤ a i * a i * (c / q i) := mul_le_mul_of_nonneg_left h1 (mul_self_nonneg _)
      _ = _ := by ring
  have hNh2 : MemLp (fun x => ∑ j, q j * R j j * s j x) 2 P := memLp_finsetSum _ fun j _ => (hs j).const_mul _
  have b1 := integral_noise_sub_sq_le hq hR hind hm h4 hε hv hK hκ hc
  have b2 : ∫ x, (∑ j, q j * R j j * s j x - N) ^ 2 ∂P ≤ K' * (c * N) := by
    have hmean : ∫ x, ∑ j, q j * R j j * s j x ∂P = N := by
      rw [integral_finsetSum _ fun j _ => ((hs j).integrable one_le_two).const_mul _]
      exact sum_congr rfl fun j _ => by rw [integral_const_mul, hsv]
    have hvar := variance_eq_integral hNh2.aestronglyMeasurable.aemeasurable
    rw [hmean] at hvar
    rw [← hvar]
    have e : (fun x => ∑ j, q j * R j j * s j x) = ∑ j, fun x => q j * R j j * s j x := by funext x; simp
    rw [e, variance_sum' fun j _ => (hs j).const_mul _, hNd, Finset.mul_sum, Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [sum_eq_single i]
    · rw [covariance_self ((hs i).const_mul _).aestronglyMeasurable.aemeasurable, variance_const_mul]
      have d0 := hR.diag_nonneg hq i
      have d1 := hR.diag_le hq i
      calc (q i * R i i) ^ 2 * variance (s i) P ≤ (q i * R i i) ^ 2 * (K' * v i ^ 2) :=
            mul_le_mul_of_nonneg_left (hs2 i) (sq_nonneg _)
        _ = K' * ((q i * R i i * v i) * (q i * R i i * v i)) := by ring
        _ ≤ K' * (c * (q i * R i i * v i)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (mul_nonneg d0 (hv0 i))) hK'
            exact (mul_le_mul_of_nonneg_right d1 (hv0 i)).trans (hc i)
    · intro j _ hj
      rw [covariance_const_mul_left, covariance_const_mul_right, hsc i j hj.symm]; simp
    · simp
  refine (integral_loss_factor_le (μ := μ) hq hR h4 hc0 hcov
    (fun x => sum_nonneg fun j _ => mul_nonneg (hR.diag_nonneg hq j) (hs0 j x)) hNh2 hN h0 h1).trans
    (add_le_add_right ?_ _)
  have : (∫ x, (∑ j, q j * R.mulVec (fun i => ε i x) j ^ 2 - N) ^ 2 ∂P + ∫ x, (∑ j, q j * R j j * s j x - N) ^ 2 ∂P) / N
      ≤ (K + K') * c := by
    rw [div_le_iff₀ hN]; linarith
  rw [mul_div_assoc]
  linarith

end Mean

end Credibility.SafetyMultiplier
