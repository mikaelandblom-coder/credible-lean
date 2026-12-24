import Credibility.Selection.SmallCohort
/-!
# What one cohort can lose, and limits that protect it (Findings 170 and 171)

Every fitted noise table, correlations included, moves cohort `j` by at most `√Q` of its working standard errors, `Q` the weighted spread (`sq_adjustment_le`); with
the Fay–Herriot `τ̂²`, `√(J − 1)`. That is far: `rateAt_le_of_isRoot` gives portfolios in which one cohort `√(J − 1) − 1` standard errors out is moved all the way to the
average, for every noise within one standard error. Read with own variances instead of volumes, the same data break the factor 4 of Finding 164 for the whole portfolio. (Statements about means ask the noise and `s` to be integrable; the rate itself
is any function, and for one that is not measurable the mean loss is 0 by convention, so there they say nothing.)

Two limits restore a guarantee for **any** rate, any claims law, any correlation between cohorts, and any noise estimates that are right on average:
* `clamp`: move no cohort more than `c` of its own standard errors. Each cohort is then within `(1 + c)²` of its own experience's error
  (`integral_clamp_le`), and the limit costs a cohort at most what its own noise exceeds `c` standard errors by (`clamp_sq_le`).
* `pullBack`: scale all adjustments by one number until their weighted total is within a budget. The total is then within the factor 4 of own experience
  (`integral_pullBack_le`), and nothing is lost in any data set where own experience's error is within the budget (`pullBack_loss_le`).
-/

open Finset Matrix MeasureTheory
open Credibility.Core
namespace Credibility.SpreadPrice

section Blup

variable {n q : Type*} [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q] {X : Matrix n q ℝ} {T V : Matrix n n ℝ}

/-- **Per cohort, any working covariance table.** The credibility rate moves cohort `j` by at most `√Q` of its working standard errors, `Q = yᵀRy` the weighted spread: any
noise table `V ≻ 0` with correlations and own variances, any level covariance `T ⪰ 0`, any tariff. With the Fay–Herriot `τ̂²`, `Q ≤ J − q`. -/
theorem sq_adjustment_le (hV : V.PosDef) (hT : T.PosSemidef) (hX : Function.Injective X.mulVec) (y : n → ℝ) (j : n) :
    (y j - blup (T + V) X (T j) (X j) ⬝ᵥ y) ^ 2 ≤ V j j * (y ⬝ᵥ (residK (T + V) X *ᵥ y)) := by
  have hK : (T + V).PosDef := PosDef.posSemidef_add hT hV
  set u := residK (T + V) X *ᵥ y with hu
  rw [blup_dotProduct_eq hK, ← hu, sub_sub_cancel]
  have h1 := sq_form_le hV (Pi.single j 1) u
  have e1 : Pi.single j 1 ⬝ᵥ (V *ᵥ u) = (V *ᵥ u) j := by simp
  have e2 : Pi.single j (1 : ℝ) ⬝ᵥ (V *ᵥ Pi.single j 1) = V j j := by simp
  rw [e1, e2] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hV.diag_pos.le)
  have h2 := adjustment_le_spread (X := X) hV hT hX y
  have h3 : V⁻¹ *ᵥ (V *ᵥ u) = u := by rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hV.det_pos.ne'), one_mulVec]
  change (V *ᵥ u) ⬝ᵥ (V⁻¹ *ᵥ (V *ᵥ u)) ≤ _ at h2
  rwa [h3, dotProduct_comm] at h2

/-- The spread around the fitted tariff is at most the spread around zero. -/
lemma residK_quad_le_inv {K : Matrix n n ℝ} (hK : K.PosDef) (hX : Function.Injective X.mulVec) (y : n → ℝ) :
    y ⬝ᵥ (residK K X *ᵥ y) ≤ y ⬝ᵥ (K⁻¹ *ᵥ y) := by
  set u := residK K X *ᵥ y with hu
  have h1 : u ⬝ᵥ (K *ᵥ u) = y ⬝ᵥ u := by rw [hu, residK_quad hK hX, dotProduct_comm]
  have h2 := form_nonneg hK.inv (y - K *ᵥ u)
  have h3 : K⁻¹ *ᵥ (K *ᵥ u) = u := by rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hK.det_pos.ne'), one_mulVec]
  have h4 : (K *ᵥ u) ⬝ᵥ (K⁻¹ *ᵥ y) = y ⬝ᵥ u := by rw [symm_form (posDef_symm hK.inv), h3]
  rw [mulVec_sub, h3, dotProduct_sub, sub_dotProduct, sub_dotProduct, h4, dotProduct_comm (K *ᵥ u) u, h1] at h2
  linarith

end Blup

/-! ### One cohort far out, and the Fay–Herriot `τ̂²` -/

section Far

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- **One cohort can be moved all the way to the average.** `J ≥ 3` cohorts, one of volume 1 and level `√(J−1) − 1`, the others of volume `M` and level 0, every cohort's noise
within one of its standard errors, noise variance known. With the Fay–Herriot root the small cohort's rate is at most `δ` for `M` large, though its level is `√(J−1) − 1`. -/
theorem rateAt_le_of_isRoot (hJ : 3 ≤ Fintype.card J) (i₀ : J) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M₀ : ℝ, 1 ≤ M₀ ∧ ∀ M, M₀ ≤ M → ∀ e : J → ℝ, (∀ j, |e j| ≤ 1) → ∀ t : ℝ,
      IsRoot (fun t => residK ((diagonal fun i => (oneSmall i₀ M i)⁻¹) + t • (1 : Matrix J J ℝ)) (Matrix.of fun (_ : J) (_ : Unit) => (1 : ℝ)))
        (Fintype.card J - 1) t (smallData i₀ (√(Fintype.card J - 1) - 1) M e) →
      rateAt (oneSmall i₀ M) (smallData i₀ (√(Fintype.card J - 1) - 1) M e) 1 t i₀ ≤ δ := by
  have : Nonempty J := ⟨i₀⟩
  set ν : ℝ := Fintype.card J - 1 with hν
  have ν2 : 2 ≤ ν := by rw [hν]; have : (3 : ℝ) ≤ Fintype.card J := by exact_mod_cast hJ
                        linarith
  have sν : √ν ^ 2 = ν := Real.sq_sqrt (by linarith)
  have s1 : 1 ≤ √ν := Real.one_le_sqrt.2 (by linarith)
  set C := 5 * √ν + 1 with hC
  have C0 : 0 < C := by positivity
  refine ⟨4 + (C / δ) ^ 2, by nlinarith [sq_nonneg (C / δ)], fun M hM e he t ht => ?_⟩
  have M4 : 4 ≤ M := by nlinarith [sq_nonneg (C / δ)]
  have M0 : 0 < M := by linarith
  set g := (√M)⁻¹ with hg
  have sM : √M ^ 2 = M := Real.sq_sqrt M0.le
  have sM2 : 2 ≤ √M := Real.le_sqrt_of_sq_le (by linarith)
  have g0 : 0 < g := by positivity
  have g2 : g ^ 2 = M⁻¹ := by rw [hg, inv_pow, sM]
  have gh : g ≤ 1 / 2 := by rw [hg, inv_le_comm₀ (by positivity) (by norm_num)]; simpa using sM2
  have gM : M * g ^ 2 = 1 := by rw [g2, mul_inv_cancel₀ M0.ne']
  have gC : C * g ≤ δ := by
    have : C / δ ≤ √M := Real.le_sqrt_of_sq_le (by linarith)
    rw [div_le_iff₀ hδ] at this
    rw [hg, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith
  set w := oneSmall i₀ M with hw
  set y := smallData i₀ (√ν - 1) M e with hy
  have w0 : w i₀ = 1 := by simp [hw, oneSmall]
  have wM : ∀ j ≠ i₀, w j = M := fun j hj => by simp [hw, oneSmall, hj]
  have wp : ∀ j, 0 < w j := fun j => by by_cases h : j = i₀ <;> simp [hw, oneSmall, h, M0]
  have y0 : |y i₀| ≤ √ν := by
    have : y i₀ = √ν - 1 + e i₀ := by simp [hy, smallData, oneSmall]
    have h := abs_le.1 (he i₀)
    rw [this, abs_le]; constructor <;> linarith
  have yM : ∀ j ≠ i₀, |y j| ≤ g := fun j hj => by
    have : y j = e j * g := by simp [hy, smallData, oneSmall, hj, hg, div_eq_mul_inv]
    rw [this, abs_mul, abs_of_pos g0]; exact mul_le_of_le_one_left g0.le (he j)
  have card : ((univ.erase i₀).card : ℝ) = ν := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub (by omega), Nat.cast_one]
  -- the root is small
  have fam := isFamily_residK (V := diagonal fun i => (w i)⁻¹) (L := (1 : Matrix J J ℝ)) (TariffTau2.posDef_diagonal_inv wp) PosDef.one
    (injective_ones (J := J))
  obtain ⟨t0, -, t2⟩ := ht
  have tg : t ≤ 2 * g := by
    rcases t2 with h | h
    · rw [h]; positivity
    by_contra! hc
    have T0 : 0 < 2 * g := by positivity
    have h1 := fam.form_anti T0.le hc.le y
    simp only at h h1
    rw [h] at h1
    have hK : ((diagonal fun i => (w i)⁻¹) + (2 * g) • (1 : Matrix J J ℝ)).PosDef :=
      (TariffTau2.posDef_diagonal_inv wp).add_posSemidef (PosDef.one.posSemidef.smul T0.le)
    have h2 := h1.trans (residK_quad_le_inv hK (injective_ones (J := J)) y)
    have e1 : ((diagonal fun i => (w i)⁻¹) + (2 * g) • (1 : Matrix J J ℝ)) = diagonal fun i => (w i)⁻¹ + 2 * g := by
      rw [smul_one_eq_diagonal, diagonal_add]
    have e2 : y ⬝ᵥ ((diagonal fun i => (w i)⁻¹ + 2 * g)⁻¹ *ᵥ y) = ∑ j, y j ^ 2 / ((w j)⁻¹ + 2 * g) := by
      have p : ∀ j, (w j)⁻¹ + 2 * g ≠ 0 := fun j => by have := wp j; positivity
      have inv : (diagonal fun i => (w i)⁻¹ + 2 * g)⁻¹ = diagonal fun i => ((w i)⁻¹ + 2 * g)⁻¹ :=
        inv_eq_right_inv (by rw [diagonal_mul_diagonal]; simp only [mul_inv_cancel₀ (p _), diagonal_one])
      rw [inv, dotProduct]
      refine sum_congr rfl fun j _ => ?_
      rw [mulVec_diagonal]; ring
    rw [e1, e2, sum_oneSmall i₀, w0] at h2
    have b1 : y i₀ ^ 2 / (1⁻¹ + 2 * g) ≤ ν / (1 + 2 * g) := by
      rw [inv_one]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [← sν, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) y0 2
    have b2 : ∑ j ∈ univ.erase i₀, y j ^ 2 / ((w j)⁻¹ + 2 * g) ≤ ν * (g / 2) := by
      rw [← card, ← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun j hj => ?_
      have hj' := ne_of_mem_erase hj
      rw [wM j hj', ← g2, div_le_iff₀ (by positivity), ← sq_abs]
      have := pow_le_pow_left₀ (abs_nonneg _) (yM j hj') 2
      nlinarith [pow_pos g0 3]
    have b3 : ν / (1 + 2 * g) + ν * (g / 2) < ν := by
      have : ν / (1 + 2 * g) = ν - ν * (2 * g / (1 + 2 * g)) := by field_simp; ring
      rw [this]
      have : g / 2 < 2 * g / (1 + 2 * g) := by rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; nlinarith
      nlinarith
    linarith
  -- so the small cohort has little weight of its own, and little in the average
  have avg : ∀ z : J → ℝ, (∀ j, 0 < z j) → (∀ j ≠ i₀, z i₀ ≤ 3 * g * z j) → |wAvg z y| ≤ 3 * g * √ν + g := fun z zp hz => by
    have Z : 0 < ∑ j, z j := sum_pos (fun j _ => zp j) univ_nonempty
    rw [wAvg, abs_div, abs_of_pos Z, div_le_iff₀ Z]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [sum_oneSmall i₀, sum_oneSmall i₀ z]
    obtain ⟨j, hj⟩ : ∃ j, j ≠ i₀ := Fintype.exists_ne_of_one_lt_card (by omega) i₀
    have hz1 : z i₀ ≤ 3 * g * ∑ j ∈ univ.erase i₀, z j :=
      (hz j hj).trans (mul_le_mul_of_nonneg_left (single_le_sum (fun i _ => (zp i).le) (mem_erase.2 ⟨hj, mem_univ _⟩)) (by positivity))
    have a1 : |z i₀ * y i₀| ≤ 3 * g * √ν * ∑ j ∈ univ.erase i₀, z j := by
      rw [abs_mul, abs_of_pos (zp i₀)]
      calc z i₀ * |y i₀| ≤ (3 * g * ∑ j ∈ univ.erase i₀, z j) * √ν := mul_le_mul hz1 y0 (abs_nonneg _) (by have := (zp i₀).trans_le hz1; exact this.le)
        _ = _ := by ring
    have a2 : ∑ j ∈ univ.erase i₀, |z j * y j| ≤ g * ∑ j ∈ univ.erase i₀, z j := by
      rw [mul_sum]
      refine sum_le_sum fun j hj => ?_
      rw [abs_mul, abs_of_pos (zp j), mul_comm]
      exact mul_le_mul_of_nonneg_right (yM j (ne_of_mem_erase hj)) (zp j).le
    have a3 : 0 ≤ (3 * g * √ν + g) * z i₀ := mul_nonneg (by positivity) (zp i₀).le
    linarith
  have M1 : M⁻¹ ≤ g := by rw [← g2]; nlinarith
  have fin : 2 * g * √ν + (3 * g * √ν + g) ≤ δ := by rw [hC] at gC; linarith
  rcases t0.eq_or_lt with h | tpos
  · rw [← h]
    simp only [rateAt, mul_zero, zero_div, zero_mul, sub_zero, one_mul, zero_add, ite_true]
    have := avg w wp fun j hj => by
      rw [w0, wM j hj]; nlinarith [mul_le_mul_of_nonneg_left sM2 M0.le, mul_inv_cancel₀ (show √M ≠ 0 by positivity)]
    have p : 0 ≤ 2 * g * √ν := by positivity
    linarith [(abs_le.1 this).2]
  · simp only [rateAt, tpos.ne', ite_false]
    rw [w0, one_mul]
    have z0 : t / (t + 1) ≤ 2 * g := (div_le_self tpos.le (by linarith)).trans tg
    have z0' : 0 ≤ t / (t + 1) := by positivity
    have z1 : t / (t + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have hm := avg (fun i => w i * t / (w i * t + 1)) (fun j => by have := wp j; positivity) fun j hj => by
      simp only [w0, one_mul, wM j hj]
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : M * t + 1 ≤ 3 * g * M := by nlinarith [mul_le_mul_of_nonneg_left tg M0.le, mul_le_mul_of_nonneg_left M1 M0.le, mul_inv_cancel₀ M0.ne']
      nlinarith [mul_le_mul_of_nonneg_left h1 tpos.le, mul_pos (mul_pos g0 M0) (mul_pos tpos tpos)]
    have a1 : t / (t + 1) * y i₀ ≤ 2 * g * √ν :=
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans y0) z0').trans (mul_le_mul_of_nonneg_right z0 (by positivity))
    have a2 : (1 - t / (t + 1)) * wAvg (fun i => w i * t / (w i * t + 1)) y ≤ 3 * g * √ν + g := by
      refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hm) (by linarith)).trans ?_
      exact mul_le_of_le_one_left (by positivity) (by linarith)
    linarith

end Far

/-! ### Two limits -/

/-- Move `r` no further than `a` from own experience `y`. -/
noncomputable def clamp (a y r : ℝ) : ℝ := max (y - a) (min (y + a) r)

lemma abs_clamp_sub_le {a : ℝ} (ha : 0 ≤ a) (y r : ℝ) : |clamp a y r - y| ≤ a := by
  rw [clamp, abs_le]
  constructor
  · linarith [le_max_left (y - a) (min (y + a) r)]
  · have : max (y - a) (min (y + a) r) ≤ y + a := max_le (by linarith) (min_le_left _ _)
    linarith

/-- **What the limit costs, data set by data set**: nothing while own experience is within the limit of the truth, and then at most the square of the excess. -/
theorem clamp_sq_le {a : ℝ} (ha : 0 ≤ a) (y r μ : ℝ) : (clamp a y r - μ) ^ 2 ≤ (r - μ) ^ 2 + max 0 (|y - μ| - a) ^ 2 := by
  have p := sq_nonneg (max 0 (|y - μ| - a))
  have hx : |y - μ| - a ≤ max 0 (|y - μ| - a) := le_max_right _ _
  have hx0 : 0 ≤ max 0 (|y - μ| - a) := le_max_left _ _
  have h1 := le_abs_self (y - μ)
  have h2 := neg_abs_le (y - μ)
  rcases le_total r (y - a) with h | h
  · have e : clamp a y r = y - a := by rw [clamp, min_eq_right (by linarith), max_eq_left h]
    rw [e]
    rcases le_total (y - a) μ with h3 | h3
    · nlinarith
    · have : (y - a - μ) ^ 2 ≤ max 0 (|y - μ| - a) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      linarith [sq_nonneg (r - μ)]
  · rcases le_total r (y + a) with h' | h'
    · have e : clamp a y r = r := by rw [clamp, min_eq_right h', max_eq_right h]
      rw [e]; linarith
    · have e : clamp a y r = y + a := by rw [clamp, min_eq_left h', max_eq_right (by linarith)]
      rw [e]
      rcases le_total μ (y + a) with h3 | h3
      · nlinarith
      · have : (μ - (y + a)) ^ 2 ≤ max 0 (|y - μ| - a) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
        nlinarith [sq_nonneg (r - μ)]

section Mean

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Two parts with mean squares at most `A` and `B`: together at most `(√A + √B)²`, whatever their dependence. -/
lemma integral_sq_le_add {f x β : Ω → ℝ} {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (ix : Integrable (fun ω => x ω ^ 2) P) (hx : ∫ ω, x ω ^ 2 ∂P ≤ A)
    (iβ : Integrable β P) (hβ : ∫ ω, β ω ∂P ≤ B) (hf : ∀ ω, (f ω - x ω) ^ 2 ≤ β ω) : ∫ ω, f ω ^ 2 ∂P ≤ (√A + √B) ^ 2 := by
  have h := integral_quad_sub_le (n := Unit) (Pr := P) (Q := 1) PosSemidef.one (ε := fun ω _ => x ω) (b := fun ω _ => x ω - f ω) hA hB
    (by simpa [dotProduct, ← sq] using ix) (by simpa [dotProduct, ← sq] using hx) (β := β)
    (fun ω => by simpa [dotProduct, ← sq] using (by linarith [hf ω, sq_abs (x ω - f ω)] : (x ω - f ω) ^ 2 ≤ β ω)) iβ hβ
  simpa [dotProduct, ← sq] using h

/-- **Every cohort protected.** Cohort `j` has volume `w`, level `μ` and own experience `y = μ + ε` with `E wε² ≤ σ²`; `s ≥ 0` estimates its noise and is right on average or below
`A`; `r` is any rate at all. Moved at most `c√(s/w)` from own experience, the rate has mean squared error `w·E(·)² ≤ (σ + c√A)²`: for `A = σ²`, `(1 + c)²` times own
experience's. No assumption on the claims law, on other cohorts or on how `r` was made. -/
theorem integral_clamp_le {w μ c σ2 A : ℝ} (hw : 0 < w) (hc : 0 < c) (hσ : 0 < σ2) (hA : 0 < A) {ε s r : Ω → ℝ}
    (iε : Integrable (fun ω => ε ω ^ 2) P) (hε : w * ∫ ω, ε ω ^ 2 ∂P ≤ σ2) (s0 : ∀ ω, 0 ≤ s ω) (is : Integrable s P) (hs : ∫ ω, s ω ∂P ≤ A) :
    w * ∫ ω, (clamp (c * √(s ω / w)) (μ + ε ω) (r ω) - μ) ^ 2 ∂P ≤ (√σ2 + c * √A) ^ 2 := by
  have sw := Real.sq_sqrt hw.le
  have h := integral_sq_le_add (P := P) (f := fun ω => √w * (clamp (c * √(s ω / w)) (μ + ε ω) (r ω) - μ)) (x := fun ω => √w * ε ω)
    (β := fun ω => c ^ 2 * s ω) (A := σ2) (B := c ^ 2 * A) hσ (by positivity) (by simpa only [mul_pow, sw] using iε.const_mul w)
    (by simp only [mul_pow, sw]; rwa [integral_const_mul]) (is.const_mul _)
    (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hs (sq_nonneg c)) fun ω => by
      have k := abs_clamp_sub_le (a := c * √(s ω / w)) (by positivity) (μ + ε ω) (r ω)
      have k2 := pow_le_pow_left₀ (abs_nonneg _) k 2
      rw [sq_abs, mul_pow, Real.sq_sqrt (div_nonneg (s0 ω) hw.le)] at k2
      calc (√w * (clamp (c * √(s ω / w)) (μ + ε ω) (r ω) - μ) - √w * ε ω) ^ 2 = w * (clamp (c * √(s ω / w)) (μ + ε ω) (r ω) - (μ + ε ω)) ^ 2 := by
            rw [← mul_sub, mul_pow, sw]; ring
        _ ≤ w * (c ^ 2 * (s ω / w)) := mul_le_mul_of_nonneg_left k2 hw.le
        _ = c ^ 2 * s ω := by field_simp
  simp only [mul_pow, sw] at h
  rwa [integral_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le] at h

variable {J : Type*} [Fintype J]

/-- All adjustments scaled by one number, so that their weighted total stays within the budget `B`. -/
noncomputable def pullBack (w y r : J → ℝ) (B : ℝ) (j : J) : ℝ := y j + min 1 (√B / √(∑ i, w i * (r i - y i) ^ 2)) * (r j - y j)

/-- The budget is kept. -/
lemma pullBack_le {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) (y r : J → ℝ) {B : ℝ} (hB : 0 ≤ B) : ∑ j, w j * (pullBack w y r B j - y j) ^ 2 ≤ B := by
  set G := ∑ i, w i * (r i - y i) ^ 2 with hG
  have G0 : 0 ≤ G := sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have e : ∑ j, w j * (pullBack w y r B j - y j) ^ 2 = min 1 (√B / √G) ^ 2 * G := by
    rw [hG, mul_sum]; exact sum_congr rfl fun j _ => by rw [pullBack, add_sub_cancel_left]; ring
  rw [e]
  have g0 : 0 ≤ min 1 (√B / √G) := le_min zero_le_one (by positivity)
  rcases G0.eq_or_lt with h | h
  · rw [← h]; simpa using hB
  · have := pow_le_pow_left₀ g0 (min_le_right 1 (√B / √G)) 2
    rw [div_pow, Real.sq_sqrt hB, Real.sq_sqrt G0, le_div_iff₀ h] at this
    exact this

/-- **Nothing is lost where own experience is within the budget.** In every data set in which own experience's total error is at most `B`, the limited rates have at most the
error of the rates they came from. -/
theorem pullBack_loss_le {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) (y r μ : J → ℝ) {B : ℝ} (hB : 0 ≤ B) (hy : ∑ j, w j * (y j - μ j) ^ 2 ≤ B) :
    ∑ j, w j * (pullBack w y r B j - μ j) ^ 2 ≤ ∑ j, w j * (r j - μ j) ^ 2 := by
  set G := ∑ i, w i * (r i - y i) ^ 2 with hG
  set I := ∑ i, w i * ((y i - μ i) * (r i - y i)) with hI
  set Y := ∑ j, w j * (y j - μ j) ^ 2 with hY
  have G0 : 0 ≤ G := sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have ex : ∀ g : ℝ, ∑ j, w j * (y j + g * (r j - y j) - μ j) ^ 2 = Y + 2 * g * I + g ^ 2 * G := fun g => by
    rw [hY, hI, hG, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
  have e1 : ∑ j, w j * (r j - μ j) ^ 2 = Y + 2 * 1 * I + 1 ^ 2 * G := by rw [← ex 1]; exact sum_congr rfl fun j _ => by ring
  simp only [pullBack]
  rw [ex, e1]
  rcases le_total 1 (√B / √G) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    rcases G0.eq_or_lt with h0 | h0
    · rw [← h0, Real.sqrt_zero, div_zero] at h
      rw [← h0, Real.sqrt_zero, div_zero]
      -- no adjustment at all
      have : I = 0 := by
        refine sum_eq_zero fun i hi => ?_
        have := (sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg (r i - y i))).1 h0.symm i hi
        rcases mul_eq_zero.1 this with h | h
        · rw [h, zero_mul]
        · rw [pow_eq_zero_iff two_ne_zero |>.1 h]; ring
      rw [this]; simp
    · set g := √B / √G with hg
      have g0 : 0 ≤ g := by positivity
      have cs : I ^ 2 ≤ Y * G := by
        have := sum_mul_sq_le_sq_mul_sq univ (fun i => √(w i) * (y i - μ i)) fun i => √(w i) * (r i - y i)
        simp only [mul_pow, Real.sq_sqrt (hw _)] at this
        refine le_trans (le_of_eq ?_) this
        congr 1; refine sum_congr rfl fun i _ => ?_
        rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (hw i)]
      have hI' : -(g * G) ≤ I := by
        have : g * G = √(B * G) := by
          rw [Real.sqrt_mul hB, hg, div_mul_eq_mul_div, div_eq_iff (Real.sqrt_pos.2 h0).ne', mul_assoc, ← sq, Real.sq_sqrt G0]
        rw [this]
        have := Real.abs_le_sqrt (cs.trans (mul_le_mul_of_nonneg_right hy G0))
        linarith [neg_abs_le I]
      nlinarith [mul_nonneg (sub_nonneg.2 h) (show 0 ≤ I + g * G by linarith), mul_nonneg (mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h)) G0]

/-- **The factor 4 restored**, for any rates: any `τ̂²`, any fitted noise table and correlations, any claims law. If the budget is on average at most own experience's
error, the limited rates have at most four times that error. -/
theorem integral_pullBack_le {w μ : J → ℝ} (hw : ∀ j, 0 ≤ w j) {A : ℝ} (hA : 0 < A) {ε r : Ω → J → ℝ} {B : Ω → ℝ} (B0 : ∀ ω, 0 ≤ B ω)
    (iε : Integrable (fun ω => ∑ j, w j * ε ω j ^ 2) P) (hε : ∫ ω, ∑ j, w j * ε ω j ^ 2 ∂P ≤ A) (iB : Integrable B P) (hB : ∫ ω, B ω ∂P ≤ A) :
    ∫ ω, ∑ j, w j * (pullBack w (μ + ε ω) (r ω) (B ω) j - μ j) ^ 2 ∂P ≤ 4 * A := by
  classical
  have q : ∀ v : J → ℝ, v ⬝ᵥ (diagonal w *ᵥ v) = ∑ j, w j * v j ^ 2 := fun v => by
    simp only [dotProduct, mulVec_diagonal]; exact sum_congr rfl fun j _ => by ring
  have h := integral_quad_sub_le (Pr := P) (Q := diagonal w) (PosSemidef.diagonal fun j => hw j) (ε := ε)
    (b := fun ω j => (μ + ε ω) j - pullBack w (μ + ε ω) (r ω) (B ω) j) hA hA (by simpa only [q] using iε) (by simpa only [q] using hε) (β := B)
    (fun ω => by
      rw [q]; refine le_trans (le_of_eq (sum_congr rfl fun j _ => ?_)) (pullBack_le hw (μ + ε ω) (r ω) (B0 ω)); ring) iB hB
  simp only [q] at h
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · refine integral_congr_ae (.of_forall fun ω => sum_congr rfl fun j _ => ?_)
    simp only [Pi.sub_apply, Pi.add_apply]; ring
  · rw [← two_mul, mul_pow, Real.sq_sqrt hA.le]; norm_num

end Mean

end Credibility.SpreadPrice
