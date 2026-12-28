import Credibility.Core.TariffLoop
import Mathlib.MeasureTheory.Integral.Bochner.Basic
/-!
# The loop "GLM with the entity levels as offset, then credibility" for every power `p` (Finding 151)

`Core/TariffLoop.lean` treats the Poisson score (`p = 1`), where the loop balances. Here the GLM has
the variance power `p`: with offset `log U` its score is
`Σᵢ wᵢ(yᵢ − mᵢUᵢ)(mᵢUᵢ)^(1−p) Xᵢₐ = 0` (`PowerFit`; Tweedie for `1 < p < 2`, gamma for `p = 2`).
Study S214 saw the loop underprice for `p = 1.5`. At a fixed point, with one parameter per class and each
entity in one class, the premium of every class is at most its claims, strictly less as soon as an
entity with volume has `0 < z < 1` and a ratio other than one.

**The credibility step assumed.** Rows `i` (say years) belong to entities `g i`. The entity's ratio is
`Rⱼ = Σᵢ ṽᵢ(yᵢ/mᵢ)/Vⱼ`, with working volumes `ṽᵢ = wᵢmᵢ^(2−p)` and `Vⱼ = Σᵢ ṽᵢ` over its rows
(`ratio`, `vol`), and its level is `Uⱼ = zⱼRⱼ + 1 − zⱼ` (`blend`). The factor `zⱼ` is *any* number in
`[0, 1]`: it may differ between entities and depend on the data and the fixed point, so variances
re-estimated in each round are covered. `credPow` is Bühlmann–Straub's `Vⱼ/(Vⱼ + κ)`. The collective
is one, as in Ohlsson & Johansson (2006, after their Corollary 3.1), who state this loop for
`1 ≤ p ≤ 2`, and in Ohlsson (2008, §2.1), who re-estimates the variances in each round; their 2004
paper has the Poisson case only. A loop whose credibility step also re-estimates the overall level
(Campo & Antonio 2022) is not covered. Nothing is assumed about the law of `y`.

Fixed point, for given data:

* `gap_eq`: in any direction of the tariff that is constant within entities, the balance gap
  (claims minus premium) is `Σⱼ cⱼVⱼ(1 − zⱼ)(Rⱼ − 1)(1 − Uⱼ^(1−p))`, exactly.
* `gap_nonneg`, `gap_nonpos`: every term is `≥ 0` for `p ≥ 1` and `≤ 0` for `p ≤ 1`.
* `oneWay_premium_le`, `oneWay_le_premium`, `oneWay_premium_eq_iff`: with one parameter per class and
  each entity in one class, the premium of **every class** is at most its claims for `p ≥ 1`, at least
  its claims for `p ≤ 1`; for `p ≠ 1` equal iff every entity with volume has `z = 0`, `z = 1` or `R = 1`.
  `oneWay_premium_lt`: with Bühlmann–Straub's `z` and a finite `κ > 0`, strictly too low as soon as one
  ratio is not one (a `τ̂²` truncated to zero gives `z = 0`, and the class balances).
* `gap_ge`: for `1 ≤ p ≤ 2` the gap is at least `(p − 1) Σⱼ cⱼVⱼzⱼ(1 − zⱼ)(Rⱼ − 1)²/max(Uⱼ, 1)`.
* `exists_oneWay_fixed`: with one parameter per class, one row per entity and `y > 0` a fixed point
  exists, for factors continuous in the class's own tariff value, e.g. a fixed `κ`. Rows without
  claims (for `p = 2` there can then be no fixed point) and uniqueness: `Core/TariffLoopUnique.lean`. Not
  shown: re-estimated variances. Convergence and other designs: `Core/TariffLoopConverges.lean`.
* `refit_balanced`: the GLM without offset in the weights `w(1 − z)` balances for every `p`. For
  `p ≠ 1` it is not the loop.

In the population (any joint law of volume, rate and factor, one class):

* `population_gap_nonneg`, `population_gap_pos`: the same signs, so the population equation has
  the same gap (that the fixed points of finite portfolios converge to its solution is not proved).
* `population_tariff_le`: the tariff itself is then at most the true class level, if volume is
  uncorrelated with the deviation from that level.

What fails:

* `crossed_overprices`: in a two-way multiplicative tariff the plain total can be *over*priced for
  `p = 2` (and, numerically, for `1 < p < 2`); only the total in the GLM's own weights `m^(1−p)` has a sign.
* `movingEntity_overprices`: so can a single class of a one-way tariff when entities change class.
-/

open Finset Matrix

namespace Credibility.TariffLoop

/-! ### One entity -/

/-- The credibility estimate of a level around one: `z·r + (1 − z)`, `r` the entity's ratio. -/
def blend (z r : ℝ) : ℝ := z * r + (1 - z)

/-- `level` is `blend` at the factor `cred`. -/
lemma level_eq_blend (κ w m y : ℝ) : level κ w m y = blend (cred κ w m) (y / m) := rfl

/-- One entity's part of the balance gap, per unit of volume. -/
noncomputable def gapTerm (p z r : ℝ) : ℝ := (1 - z) * (r - 1) * (1 - blend z r ^ (1 - p))

lemma blend_nonneg {z r : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) (hr : 0 ≤ r) : 0 ≤ blend z r :=
  add_nonneg (mul_nonneg hz hr) (sub_nonneg.2 hz1)

lemma blend_pos {z r : ℝ} (hz : 0 ≤ z) (hz1 : z < 1) (hr : 0 ≤ r) : 0 < blend z r :=
  add_pos_of_nonneg_of_pos (mul_nonneg hz hr) (sub_pos.2 hz1)

lemma blend_sub_one (z r : ℝ) : blend z r - 1 = z * (r - 1) := by rw [blend]; ring

/-- For `p ≥ 1` high levels get the smaller weight `U^(1−p)`, so every entity's term is `≥ 0`. -/
lemma gapTerm_nonneg {p z r : ℝ} (hp : 1 ≤ p) (hz : 0 ≤ z) (hz1 : z ≤ 1) (hr : 0 ≤ r) :
    0 ≤ gapTerm p z r := by
  have h := blend_sub_one z r
  rcases le_total 1 r with h1 | h1
  · have hU : 1 ≤ blend z r := by nlinarith
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith))
      (sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos hU (by linarith)))
  · rcases hz1.eq_or_lt with rfl | hz1
    · simp [gapTerm]
    · have hU : blend z r ≤ 1 := by nlinarith
      exact mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
        (sub_nonpos.2 (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (blend_pos hz hz1 hr) hU
          (by linarith)))

/-- For `p ≤ 1` every entity's term is `≤ 0`. -/
lemma gapTerm_nonpos {p z r : ℝ} (hp : p ≤ 1) (hz : 0 ≤ z) (hz1 : z ≤ 1) (hr : 0 ≤ r) :
    gapTerm p z r ≤ 0 := by
  have h := blend_sub_one z r
  rcases le_total 1 r with h1 | h1
  · have hU : 1 ≤ blend z r := by nlinarith
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) (by linarith))
      (sub_nonpos.2 (Real.one_le_rpow hU (by linarith)))
  · have hU : blend z r ≤ 1 := by nlinarith
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
      (sub_nonneg.2 (Real.rpow_le_one (blend_nonneg hz hz1 hr) hU (by linarith)))

/-- For `p ≠ 1` the term is zero only without credibility, with full credibility, or at ratio one. -/
lemma gapTerm_eq_zero_iff {p z r : ℝ} (hp : p ≠ 1) (hz : 0 ≤ z) (hz1 : z ≤ 1) (hr : 0 ≤ r) :
    gapTerm p z r = 0 ↔ z = 0 ∨ z = 1 ∨ r = 1 := by
  have hone : blend z r ^ (1 - p) = 1 ↔ blend z r = 1 := by
    simpa using Real.rpow_left_inj (blend_nonneg hz hz1 hr) zero_le_one (sub_ne_zero.2 hp.symm)
  rw [gapTerm, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero, eq_comm (a := 1)
    (b := blend z r ^ (1 - p)), hone,
    ← sub_eq_zero (a := blend z r), blend_sub_one, mul_eq_zero, sub_eq_zero]
  constructor
  · rintro ((h | h) | (h | h))
    exacts [.inr (.inl h.symm), .inr (.inr h), .inl h, .inr (.inr h)]
  · rintro (h | h | h)
    exacts [.inr (.inl h), .inl (.inl h.symm), .inl (.inr h)]

/-- **The size of one entity's term**, `1 ≤ p ≤ 2`: at least `(p − 1)z(1 − z)(r − 1)²/max(U, 1)`. -/
lemma gapTerm_ge {p z r : ℝ} (hp : 1 ≤ p) (hp2 : p ≤ 2) (hz : 0 ≤ z) (hz1 : z ≤ 1) (hr : 0 ≤ r) :
    (p - 1) * z * (1 - z) * (r - 1) ^ 2 / max (blend z r) 1 ≤ gapTerm p z r := by
  rcases hz1.eq_or_lt with rfl | hz1
  · simp [gapTerm]
  have h := blend_sub_one z r
  have hU := blend_pos hz hz1 hr
  rw [gapTerm]
  set U := blend z r
  rcases le_total 1 r with h1 | h1
  · have hU1 : 1 ≤ U := by nlinarith
    -- Bernoulli for `1/U` with the exponent `p − 1 ≤ 1`
    have hb : U ^ (1 - p) ≤ 1 + (p - 1) * (U⁻¹ - 1) := by
      have := rpow_one_add_le_one_add_mul_self (s := U⁻¹ - 1)
        (by have := inv_pos.2 hU; linarith) (show 0 ≤ p - 1 by linarith) (by linarith)
      rwa [add_sub_cancel, Real.inv_rpow hU.le, ← Real.rpow_neg hU.le, neg_sub] at this
    have e : (p - 1) * z * (1 - z) * (r - 1) ^ 2 / U
        = (1 - z) * (r - 1) * ((p - 1) * (1 - U⁻¹)) := by
      rw [show (p - 1) * z * (1 - z) * (r - 1) ^ 2 = (p - 1) * (1 - z) * (r - 1) * (U - 1) by
        rw [h]; ring]
      field_simp
    rw [max_eq_left hU1, e]
    exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by linarith) (by linarith))
  · have hU1 : U ≤ 1 := by nlinarith
    -- Bernoulli for `U` with the exponent `1 − p ≤ 0`
    have hb : 1 + (1 - p) * (U - 1) ≤ U ^ (1 - p) := by
      have hB := rpow_one_add_le_one_add_mul_self (s := U - 1) (by linarith)
        (show 0 ≤ p - 1 by linarith) (by linarith)
      rw [add_sub_cancel] at hB
      have hpos := Real.rpow_pos_of_pos hU (p - 1)
      have e : U ^ (1 - p) = (U ^ (p - 1))⁻¹ := by rw [← Real.rpow_neg hU.le, neg_sub]
      have h3 : 2 - U ^ (p - 1) ≤ (U ^ (p - 1))⁻¹ := by
        rw [← one_div, le_div_iff₀ hpos]; nlinarith [sq_nonneg (U ^ (p - 1) - 1)]
      rw [e]; linarith
    rw [max_eq_right hU1, div_one]
    have h2 : (1 - z) * (r - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have := mul_le_mul_of_nonpos_left (show 1 - U ^ (1 - p) ≤ (p - 1) * (z * (r - 1)) by
      rw [← h]; linarith) h2
    linarith

/-! ### The loop for given data -/

section Data

variable {n q J : Type*} [Fintype n] [Fintype q] [Fintype J] [DecidableEq J]

/-- Score equations of the log-link GLM with variance power `p`, prior weights `v` and offset
`log U`: `Σᵢ vᵢ(yᵢ − mᵢUᵢ)(mᵢUᵢ)^(1−p) Xᵢₐ = 0` for every parameter `a`. -/
def PowerFit (p : ℝ) (v U y : n → ℝ) (X : Matrix n q ℝ) (β : q → ℝ) : Prop :=
  ∀ a, ∑ i, v i * (y i - rate X β i * U i) * (rate X β i * U i) ^ (1 - p) * X i a = 0

/-- For `p = 1` this is the Poisson score. -/
lemma powerFit_one (v U y : n → ℝ) (X : Matrix n q ℝ) (β : q → ℝ) :
    PowerFit 1 v U y X β ↔ PoissonFit v U y X β := by simp [PowerFit, PoissonFit]

/-- An entity's working volume `Vⱼ = Σ wᵢmᵢ^(2−p)` over its rows. -/
noncomputable def vol (p : ℝ) (w m : n → ℝ) (g : n → J) (j : J) : ℝ :=
  ∑ i with g i = j, w i * m i ^ (2 - p)

/-- An entity's ratio to the tariff: the average of `yᵢ/mᵢ` in the working volumes. -/
noncomputable def ratio (p : ℝ) (w m y : n → ℝ) (g : n → J) (j : J) : ℝ :=
  (∑ i with g i = j, w i * m i ^ (2 - p) * (y i / m i)) / vol p w m g j

/-- Bühlmann–Straub's factor in the working volumes, `Vⱼ/(Vⱼ + κ)`. -/
noncomputable def credPow (κ p : ℝ) (w m : n → ℝ) (g : n → J) (j : J) : ℝ :=
  vol p w m g j / (vol p w m g j + κ)

/-- `β` is a fixed point of the loop with variance power `p`: it solves the GLM whose offset is the
credibility estimate of the levels computed at `β`, with the factors `z`. -/
def LoopFixedPow (p : ℝ) (w y : n → ℝ) (g : n → J) (z : J → ℝ) (X : Matrix n q ℝ) (β : q → ℝ) :
    Prop :=
  PowerFit p w (fun i => blend (z (g i)) (ratio p w (rate X β) y g (g i))) y X β

omit [Fintype J] in
/-- One row per entity: the ratio is `y/m`. -/
lemma ratio_id [DecidableEq n] (p : ℝ) {w m : n → ℝ} (y : n → ℝ) {i : n} (hw : w i ≠ 0)
    (hm : 0 < m i) : ratio p w m y id i = y i / m i := by
  have : m i ^ (2 - p) ≠ 0 := (Real.rpow_pos_of_pos hm _).ne'
  simp only [ratio, vol, id, filter_eq', mem_univ, ite_true, sum_singleton]
  field_simp

omit [Fintype q] [Fintype J] in
/-- For `p = 1` and one row per entity the loop is the one of `Core/TariffLoop.lean`. -/
lemma loopFixedPow_one_iff [Fintype q] [DecidableEq n] {κ : ℝ} {w : n → ℝ} (hw : ∀ i, 0 < w i)
    (y : n → ℝ) (X : Matrix n q ℝ) (β : q → ℝ) :
    LoopFixedPow 1 w y id (credPow κ 1 w (rate X β) id) X β ↔ LoopFixed κ w y X β := by
  have h : ∀ i, vol 1 w (rate X β) id i = w i * rate X β i := fun i => by
    simp only [vol, id, filter_eq', mem_univ, ite_true, sum_singleton]
    norm_num
  simp only [LoopFixedPow, powerFit_one, LoopFixed, level_eq_blend, id, credPow, h, cred,
    ratio_id 1 y (hw _).ne' (rate_pos X β _)]

section Entity

variable {p : ℝ} {w m y : n → ℝ} (hw : ∀ i, 0 ≤ w i) (hm : ∀ i, 0 < m i) (g : n → J)
include hw hm

omit [Fintype J] in
lemma vol_nonneg (j : J) : 0 ≤ vol p w m g j :=
  sum_nonneg fun i _ => mul_nonneg (hw i) (Real.rpow_nonneg (hm i).le _)

omit [Fintype J] in
lemma ratio_nonneg (hy : ∀ i, 0 ≤ y i) (j : J) : 0 ≤ ratio p w m y g j :=
  div_nonneg (sum_nonneg fun i _ => mul_nonneg
    (mul_nonneg (hw i) (Real.rpow_nonneg (hm i).le _)) (div_nonneg (hy i) (hm i).le))
    (vol_nonneg hw hm g j)

omit [Fintype J] in
/-- An entity's residual at any level `u`, in the GLM's weights `m^(1−p)`: `Vⱼ(Rⱼ − u)`. -/
lemma sum_entity (y : n → ℝ) (j : J) (u : ℝ) :
    ∑ i with g i = j, w i * m i ^ (1 - p) * (y i - m i * u)
      = vol p w m g j * (ratio p w m y g j - u) := by
  have e : ∀ i, m i ^ (2 - p) = m i ^ (1 - p) * m i := fun i => by
    rw [← Real.rpow_add_one (hm i).ne']; ring_nf
  have hR : vol p w m g j * ratio p w m y g j
      = ∑ i with g i = j, w i * m i ^ (2 - p) * (y i / m i) := by
    by_cases hV : vol p w m g j = 0
    · have h0 := (sum_eq_zero_iff_of_nonneg fun i _ =>
        mul_nonneg (hw i) (Real.rpow_nonneg (hm i).le _)).1 hV
      rw [hV, zero_mul, sum_eq_zero fun i hi => by rw [h0 i hi, zero_mul]]
    · rw [ratio, mul_div_cancel₀ _ hV]
  rw [mul_sub, hR, vol, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have := (hm i).ne'
  rw [e]; field_simp

omit [Fintype J] in
/-- `R − U = (1 − z)(R − 1)`. -/
lemma sum_entity_blend (y : n → ℝ) (j : J) (z : ℝ) :
    ∑ i with g i = j, w i * m i ^ (1 - p) * (y i - m i * blend z (ratio p w m y g j))
      = vol p w m g j * ((1 - z) * (ratio p w m y g j - 1)) := by
  rw [sum_entity hw hm, blend]; ring

/-- The gap (claims minus premium, in the GLM's weights) over entities, with any weights `c`. -/
lemma sum_rows_eq (y : n → ℝ) (z c : J → ℝ) :
    ∑ i, w i * m i ^ (1 - p) * (y i - m i * blend (z (g i)) (ratio p w m y g (g i))) * c (g i)
      = ∑ j, c j * vol p w m g j * ((1 - z j) * (ratio p w m y g j - 1)) := by
  rw [← sum_fiberwise univ g]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_assoc, ← sum_entity_blend hw hm, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [(mem_filter.1 hi).2]; ring

end Entity

section Design

variable {p : ℝ} {w y : n → ℝ} (hw : ∀ i, 0 ≤ w i) (hy : ∀ i, 0 ≤ y i) {g : n → J} {z : J → ℝ}
  (hz : ∀ j, 0 ≤ z j) (hz1 : ∀ j, z j ≤ 1) {X : Matrix n q ℝ} {β : q → ℝ}
include hw hy hz hz1

/-- **The balance gap at a fixed point** (claims minus premium in the GLM's own weights
`w·m^(1−p)`), for every direction `d` of the tariff whose value `c` is constant within entities:
`Σⱼ cⱼVⱼ(1 − zⱼ)(Rⱼ − 1)(1 − Uⱼ^(1−p))`. Any `p`, design, volumes `≥ 0`, data `y ≥ 0` and
`zⱼ ∈ [0, 1]`. -/
theorem gap_eq (h : LoopFixedPow p w y g z X β) (d : q → ℝ) (c : J → ℝ)
    (hd : ∀ i, (X *ᵥ d) i = c (g i)) :
    ∑ i, w i * rate X β i ^ (1 - p)
        * (y i - rate X β i * blend (z (g i)) (ratio p w (rate X β) y g (g i))) * c (g i)
      = ∑ j, c j * vol p w (rate X β) g j * gapTerm p (z j) (ratio p w (rate X β) y g j) := by
  have hm := rate_pos X β
  set m := rate X β with hmdef
  set R := ratio p w m y g with hRdef
  have hR : ∀ j, 0 ≤ R j := ratio_nonneg hw hm g hy
  have h0 : ∑ i, w i * m i ^ (1 - p) * (y i - m i * blend (z (g i)) (R (g i)))
      * (blend (z (g i)) (R (g i)) ^ (1 - p) * c (g i)) = 0 := by
    have e : ∑ i, w i * (y i - m i * blend (z (g i)) (R (g i)))
          * (m i * blend (z (g i)) (R (g i))) ^ (1 - p) * (X *ᵥ d) i
        = ∑ a, d a * ∑ i, w i * (y i - m i * blend (z (g i)) (R (g i)))
          * (m i * blend (z (g i)) (R (g i))) ^ (1 - p) * X i a := by
      simp only [mulVec, dotProduct, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_congr rfl fun i _ => by ring
    have h' : ∀ a, ∑ i, w i * (y i - m i * blend (z (g i)) (R (g i)))
          * (m i * blend (z (g i)) (R (g i))) ^ (1 - p) * X i a = 0 := h
    simp only [h', mul_zero, sum_const_zero] at e
    rw [← e]
    refine sum_congr rfl fun i _ => ?_
    rw [Real.mul_rpow (hm i).le (blend_nonneg (hz _) (hz1 _) (hR _)), hd]; ring
  rw [sum_rows_eq hw hm g y z fun j => blend (z j) (R j) ^ (1 - p) * c j] at h0
  rw [sum_rows_eq hw hm g y z c, ← sub_zero (∑ j, _), ← h0, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by rw [gapTerm]; ring

/-- **`p ≥ 1`: premium at most claims**, in the GLM's own weights, for every direction `≥ 0` of the
tariff that is constant within entities (for the whole portfolio: a tariff with an intercept). -/
theorem gap_nonneg (hp : 1 ≤ p) (h : LoopFixedPow p w y g z X β) (d : q → ℝ) (c : J → ℝ)
    (hd : ∀ i, (X *ᵥ d) i = c (g i)) (hc : ∀ j, 0 ≤ c j) :
    0 ≤ ∑ i, w i * rate X β i ^ (1 - p)
        * (y i - rate X β i * blend (z (g i)) (ratio p w (rate X β) y g (g i))) * c (g i) := by
  rw [gap_eq hw hy hz hz1 h d c hd]
  exact sum_nonneg fun j _ => mul_nonneg
    (mul_nonneg (hc j) (vol_nonneg hw (rate_pos X β) g j))
    (gapTerm_nonneg hp (hz j) (hz1 j) (ratio_nonneg hw (rate_pos X β) g hy j))

/-- **`p ≤ 1`: premium at least claims**, in the same sense. -/
theorem gap_nonpos (hp : p ≤ 1) (h : LoopFixedPow p w y g z X β) (d : q → ℝ) (c : J → ℝ)
    (hd : ∀ i, (X *ᵥ d) i = c (g i)) (hc : ∀ j, 0 ≤ c j) :
    ∑ i, w i * rate X β i ^ (1 - p)
        * (y i - rate X β i * blend (z (g i)) (ratio p w (rate X β) y g (g i))) * c (g i) ≤ 0 := by
  rw [gap_eq hw hy hz hz1 h d c hd]
  exact sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (hc j) (vol_nonneg hw (rate_pos X β) g j))
    (gapTerm_nonpos hp (hz j) (hz1 j) (ratio_nonneg hw (rate_pos X β) g hy j))

/-- **The size of the gap**, `1 ≤ p ≤ 2`: at least
`(p − 1) Σⱼ cⱼVⱼzⱼ(1 − zⱼ)(Rⱼ − 1)²/max(Uⱼ, 1)`. -/
theorem gap_ge (hp : 1 ≤ p) (hp2 : p ≤ 2) (h : LoopFixedPow p w y g z X β) (d : q → ℝ)
    (c : J → ℝ) (hd : ∀ i, (X *ᵥ d) i = c (g i)) (hc : ∀ j, 0 ≤ c j) :
    ∑ j, c j * vol p w (rate X β) g j * ((p - 1) * z j * (1 - z j)
        * (ratio p w (rate X β) y g j - 1) ^ 2
        / max (blend (z j) (ratio p w (rate X β) y g j)) 1)
      ≤ ∑ i, w i * rate X β i ^ (1 - p)
        * (y i - rate X β i * blend (z (g i)) (ratio p w (rate X β) y g (g i))) * c (g i) := by
  rw [gap_eq hw hy hz hz1 h d c hd]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (gapTerm_ge hp hp2 (hz j) (hz1 j) (ratio_nonneg hw (rate_pos X β) g hy j))
    (mul_nonneg (hc j) (vol_nonneg hw (rate_pos X β) g j))

end Design

omit [Fintype q] in
/-- **The refit in the weights `w(1 − z)` balances for every `p`**: if `β` solves the GLM without
offset in these weights, the credibility prices at `β` balance the claims in every direction that is
constant within entities (weights `w·m^(1−p)`; in money for one parameter per class). -/
theorem refit_balanced [Fintype q] {p : ℝ} {w y : n → ℝ} (hw : ∀ i, 0 ≤ w i) {g : n → J}
    {z : J → ℝ} {X : Matrix n q ℝ} {β : q → ℝ}
    (h : PowerFit p (fun i => w i * (1 - z (g i))) 1 y X β) (d : q → ℝ) (c : J → ℝ)
    (hd : ∀ i, (X *ᵥ d) i = c (g i)) :
    ∑ i, w i * rate X β i ^ (1 - p)
        * (y i - rate X β i * blend (z (g i)) (ratio p w (rate X β) y g (g i))) * c (g i) = 0 := by
  have hm := rate_pos X β
  have e : ∑ i, w i * rate X β i ^ (1 - p) * (y i - rate X β i * 1)
        * ((1 - z (g i)) * c (g i))
      = ∑ a, d a * ∑ i, w i * (1 - z (g i)) * (y i - rate X β i * (1 : n → ℝ) i)
        * (rate X β i * (1 : n → ℝ) i) ^ (1 - p) * X i a := by
    simp only [← hd, mulVec, dotProduct, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun i _ => by simp only [Pi.one_apply]; ring_nf
  have h' : ∀ a, ∑ i, w i * (1 - z (g i)) * (y i - rate X β i * (1 : n → ℝ) i)
        * (rate X β i * (1 : n → ℝ) i) ^ (1 - p) * X i a = 0 := h
  simp only [h', mul_zero, sum_const_zero] at e
  have b0 : ∀ r : ℝ, blend 0 r = 1 := fun r => by simp [blend]
  have e2 := sum_rows_eq (p := p) hw hm g y (fun _ => 0) (fun j => (1 - z j) * c j)
  simp only [b0, e, sub_zero, one_mul] at e2
  rw [sum_rows_eq hw hm g y z c, e2]
  exact sum_congr rfl fun j _ => by ring

/-! ### One parameter per class: plain premium against plain claims -/

section OneWay

variable [DecidableEq q] {cl : J → q} {g : n → J}

/-- The design with one parameter per class, entity `j` in class `cl j`. -/
def classDesign (cl : J → q) (g : n → J) : Matrix n q ℝ :=
  Matrix.of fun i a => if cl (g i) = a then 1 else 0

omit [Fintype n] [Fintype J] [DecidableEq J] in
lemma classDesign_mulVec (d : q → ℝ) (i : n) : (classDesign cl g *ᵥ d) i = d (cl (g i)) := by
  simp [classDesign, mulVec, dotProduct]

omit [Fintype n] [Fintype J] [DecidableEq J] in
lemma rate_classDesign (β : q → ℝ) (i : n) :
    rate (classDesign cl g) β i = Real.exp (β (cl (g i))) := by rw [rate, classDesign_mulVec]

/-- Class `a`'s premium `Σ wᵢmᵢUᵢ` at the tariff `β` with the factors `z`. -/
noncomputable def classPremium (p : ℝ) (w y : n → ℝ) (cl : J → q) (g : n → J) (z : J → ℝ)
    (β : q → ℝ) (a : q) : ℝ :=
  ∑ i with cl (g i) = a, w i * (rate (classDesign cl g) β i
    * blend (z (g i)) (ratio p w (rate (classDesign cl g) β) y g (g i)))

/-- Class `a`'s claims `Σ wᵢyᵢ`. -/
def classClaims (w y : n → ℝ) (cl : J → q) (g : n → J) (a : q) : ℝ :=
  ∑ i with cl (g i) = a, w i * y i

omit [Fintype J] in
/-- Within a class `m^(1−p)` is a constant factor. -/
lemma class_gap (p : ℝ) (w y : n → ℝ) (z : J → ℝ) (β : q → ℝ) (a : q) :
    ∑ i, w i * rate (classDesign cl g) β i ^ (1 - p)
        * (y i - rate (classDesign cl g) β i
          * blend (z (g i)) (ratio p w (rate (classDesign cl g) β) y g (g i)))
        * (if cl (g i) = a then 1 else 0)
      = Real.exp (β a) ^ (1 - p) * (classClaims w y cl g a - classPremium p w y cl g z β a) := by
  rw [classClaims, classPremium, ← sum_sub_distrib, mul_sum, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : cl (g i) = a
  · rw [ite_eq_left h, ite_eq_left h, rate_classDesign, h]; ring
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

variable {p : ℝ} {w y : n → ℝ} (hw : ∀ i, 0 ≤ w i) (hy : ∀ i, 0 ≤ y i) {z : J → ℝ}
  (hz : ∀ j, 0 ≤ z j) (hz1 : ∀ j, z j ≤ 1) {β : q → ℝ}
include hw hy hz hz1

/-- **Every class is underpriced for `p ≥ 1`** (Tweedie, gamma): at a fixed point of the loop, one
parameter per class and each entity in one class, premium `≤` claims. -/
theorem oneWay_premium_le (hp : 1 ≤ p) (h : LoopFixedPow p w y g z (classDesign cl g) β) (a : q) :
    classPremium p w y cl g z β a ≤ classClaims w y cl g a := by
  have := gap_nonneg hw hy hz hz1 hp h (Pi.single a 1) (fun j => if cl j = a then 1 else 0)
    (fun i => by rw [classDesign_mulVec, Pi.single_apply]) (fun j => by split_ifs <;> norm_num)
  rw [class_gap] at this
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_right this (Real.rpow_pos_of_pos (Real.exp_pos _) _))

/-- **Every class is overpriced for `p ≤ 1`**: premium `≥` claims. With `oneWay_premium_le`, the
class totals balance for `p = 1`. -/
theorem oneWay_le_premium (hp : p ≤ 1) (h : LoopFixedPow p w y g z (classDesign cl g) β) (a : q) :
    classClaims w y cl g a ≤ classPremium p w y cl g z β a := by
  have := gap_nonpos hw hy hz hz1 hp h (Pi.single a 1) (fun j => if cl j = a then 1 else 0)
    (fun i => by rw [classDesign_mulVec, Pi.single_apply]) (fun j => by split_ifs <;> norm_num)
  rw [class_gap] at this
  by_contra hcon
  exact absurd this (not_le.2 (mul_pos (Real.rpow_pos_of_pos (Real.exp_pos _) _)
    (sub_pos.2 (not_le.1 hcon))))

/-- **When a class balances for `p ≠ 1`**: iff every entity of the class with volume has `z = 0`,
`z = 1` or the ratio one. -/
theorem oneWay_premium_eq_iff (hp : p ≠ 1) (h : LoopFixedPow p w y g z (classDesign cl g) β)
    (a : q) :
    classPremium p w y cl g z β a = classClaims w y cl g a
      ↔ ∀ j, cl j = a → vol p w (rate (classDesign cl g) β) g j ≠ 0 →
        z j = 0 ∨ z j = 1 ∨ ratio p w (rate (classDesign cl g) β) y g j = 1 := by
  have hm := rate_pos (classDesign cl g) β
  have hV := vol_nonneg (p := p) hw hm g
  have hR := ratio_nonneg (p := p) hw hm g hy
  have e := gap_eq hw hy hz hz1 h (Pi.single a 1) (fun j => if cl j = a then 1 else 0)
    (fun i => by rw [classDesign_mulVec, Pi.single_apply])
  rw [class_gap] at e
  have h1 : classPremium p w y cl g z β a = classClaims w y cl g a
      ↔ ∑ j, (if cl j = a then (1 : ℝ) else 0) * vol p w (rate (classDesign cl g) β) g j
        * gapTerm p (z j) (ratio p w (rate (classDesign cl g) β) y g j) = 0 := by
    rw [← e, mul_eq_zero, or_iff_right (Real.rpow_pos_of_pos (Real.exp_pos _) _).ne', sub_eq_zero,
      eq_comm]
  have h2 : (∑ j, (if cl j = a then (1 : ℝ) else 0) * vol p w (rate (classDesign cl g) β) g j
        * gapTerm p (z j) (ratio p w (rate (classDesign cl g) β) y g j) = 0)
      ↔ ∀ j, (if cl j = a then (1 : ℝ) else 0) * vol p w (rate (classDesign cl g) β) g j
        * gapTerm p (z j) (ratio p w (rate (classDesign cl g) β) y g j) = 0 := by
    have hc : ∀ j, 0 ≤ (if cl j = a then (1 : ℝ) else 0)
        * vol p w (rate (classDesign cl g) β) g j := fun j =>
      mul_nonneg (by split_ifs <;> norm_num) (hV j)
    rcases le_total 1 p with hp1 | hp1
    · rw [sum_eq_zero_iff_of_nonneg fun j _ =>
        mul_nonneg (hc j) (gapTerm_nonneg hp1 (hz j) (hz1 j) (hR j))]
      simp
    · rw [sum_eq_zero_iff_of_nonpos fun j _ =>
        mul_nonpos_of_nonneg_of_nonpos (hc j) (gapTerm_nonpos hp1 (hz j) (hz1 j) (hR j))]
      simp
  rw [h1, h2]
  refine forall_congr' fun j => ?_
  rw [mul_eq_zero, mul_eq_zero, gapTerm_eq_zero_iff hp (hz j) (hz1 j) (hR j)]
  by_cases hj : cl j = a <;> simp [hj, or_iff_not_imp_left]

omit hz hz1 in
/-- **The loop with Bühlmann–Straub's factor, `p > 1`**: a class is strictly underpriced as
soon as one of its entities with volume has a ratio other than one. The variance ratio `κ > 0` may be
the one estimated at the fixed point. -/
theorem oneWay_premium_lt (hp : 1 < p) {κ : ℝ} (hκ : 0 < κ)
    (h : LoopFixedPow p w y g (credPow κ p w (rate (classDesign cl g) β) g) (classDesign cl g) β)
    {j : J} (hj : vol p w (rate (classDesign cl g) β) g j ≠ 0)
    (hR : ratio p w (rate (classDesign cl g) β) y g j ≠ 1) :
    classPremium p w y cl g (credPow κ p w (rate (classDesign cl g) β) g) β (cl j)
      < classClaims w y cl g (cl j) := by
  have hV := vol_nonneg (p := p) hw (rate_pos (classDesign cl g) β) g
  have hz : ∀ j, 0 ≤ credPow κ p w (rate (classDesign cl g) β) g j := fun j =>
    div_nonneg (hV j) (by linarith [hV j])
  have hz1 : ∀ j, credPow κ p w (rate (classDesign cl g) β) g j < 1 := fun j =>
    (div_lt_one (by linarith [hV j])).2 (by linarith)
  refine lt_of_le_of_ne (oneWay_premium_le hw hy hz (fun j => (hz1 j).le) hp.le h _) fun he => ?_
  rcases (oneWay_premium_eq_iff hw hy hz (fun j => (hz1 j).le) hp.ne' h _).1 he j rfl hj
    with h0 | h0 | h0
  · exact (div_pos (lt_of_le_of_ne (hV j) hj.symm) (by linarith [hV j])).ne' h0
  · exact (hz1 j).ne h0
  · exact hR h0

end OneWay

/-! ### A fixed point exists -/

/-- **A fixed point exists** for every `p`, one parameter per class and one row per entity, when all
rates are positive: for any factors in `[0, 1]` that are continuous in the class's tariff value (for
fixed `κ` Bühlmann–Straub's are, `continuousOn_credPow`). Uniqueness is not claimed. -/
theorem exists_oneWay_fixed [DecidableEq n] [DecidableEq q] {p : ℝ} {w y : n → ℝ}
    (hw : ∀ i, 0 < w i) (hy : ∀ i, 0 < y i) (cl : n → q) (ζ : n → ℝ → ℝ)
    (hζ : ∀ i, ContinuousOn (ζ i) (Set.Ioi 0)) (h0 : ∀ i m, 0 < m → 0 ≤ ζ i m)
    (h1 : ∀ i m, 0 < m → ζ i m ≤ 1) :
    ∃ β : q → ℝ, LoopFixedPow p w y id (fun i => ζ i (Real.exp (β (cl i))))
      (classDesign cl id) β := by
  set S : q → ℝ → ℝ := fun a m => ∑ i with cl i = a,
    w i * (y i - m * blend (ζ i m) (y i / m)) * (m * blend (ζ i m) (y i / m)) ^ (1 - p) with hS
  have hpos : ∀ i m, 0 < m → 0 < m * blend (ζ i m) (y i / m) := fun i m hm => by
    refine mul_pos hm ?_
    rcases (h1 i m hm).eq_or_lt with h | h
    · rw [h, blend]; have := div_pos (hy i) hm; linarith
    · exact blend_pos (h0 i m hm) h (div_pos (hy i) hm).le
  have hres : ∀ i m, 0 < m → y i - m * blend (ζ i m) (y i / m) = (1 - ζ i m) * (y i - m) :=
    fun i m hm => by rw [blend]; field_simp; ring
  have key : ∀ a, ∃ m, 0 < m ∧ S a m = 0 := fun a => by
    rcases (univ.filter fun i => cl i = a).eq_empty_or_nonempty with he | he
    · exact ⟨1, one_pos, by simp [hS, he]⟩
    obtain ⟨i₀, -, hlo⟩ := exists_min_image _ y he
    obtain ⟨i₁, hi₁, hhi⟩ := exists_max_image _ y he
    have hle : y i₀ ≤ y i₁ := hlo i₁ hi₁
    have hcont : ContinuousOn (S a) (Set.Icc (y i₀) (y i₁)) := by
      refine continuousOn_finsetSum _ fun i _ => ?_
      have hsub : Set.Icc (y i₀) (y i₁) ⊆ Set.Ioi 0 := fun m hm => (hy i₀).trans_le hm.1
      have hζ' := (hζ i).mono hsub
      have hU : ContinuousOn (fun m => m * blend (ζ i m) (y i / m)) (Set.Icc (y i₀) (y i₁)) := by
        unfold blend
        exact continuousOn_id.mul ((hζ'.mul (continuousOn_const.div continuousOn_id
          fun m hm => (hsub hm).ne')).add (continuousOn_const.sub hζ'))
      exact (continuousOn_const.mul (continuousOn_const.sub hU)).mul
        (hU.rpow_const fun m hm => .inl (hpos i m (hsub hm)).ne')
    have hs1 : S a (y i₁) ≤ 0 := sum_nonpos fun i hi =>
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (hw i).le (by
        rw [hres i _ (hy i₁)]
        exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (h1 i _ (hy i₁)))
          (sub_nonpos.2 (hhi i hi)))) (Real.rpow_nonneg (hpos i _ (hy i₁)).le _)
    have hs0 : 0 ≤ S a (y i₀) := sum_nonneg fun i hi =>
      mul_nonneg (mul_nonneg (hw i).le (by
        rw [hres i _ (hy i₀)]
        exact mul_nonneg (sub_nonneg.2 (h1 i _ (hy i₀))) (sub_nonneg.2 (hlo i hi))))
        (Real.rpow_nonneg (hpos i _ (hy i₀)).le _)
    obtain ⟨m, hm, hm0⟩ := intermediate_value_Icc' hle hcont ⟨hs1, hs0⟩
    exact ⟨m, (hy i₀).trans_le hm.1, hm0⟩
  choose m hm hm0 using key
  refine ⟨fun a => Real.log (m a), fun a => ?_⟩
  rw [← hm0 a]
  simp only [hS]
  rw [sum_filter]
  refine sum_congr rfl fun i _ => ?_
  have hr : rate (classDesign cl id) (fun a => Real.log (m a)) i = m (cl i) := by
    rw [rate_classDesign, id, Real.exp_log (hm _)]
  rw [id, ratio_id p y (hw i).ne' (rate_pos _ _ i), hr, Real.exp_log (hm _)]
  by_cases h : cl i = a
  · simp [classDesign, h]
  · simp [classDesign, h]

/-- Bühlmann–Straub's factor `wm^(2−p)/(wm^(2−p) + κ)` is continuous in the tariff value. -/
lemma continuousOn_credPow {κ : ℝ} (hκ : 0 < κ) (p : ℝ) {w : ℝ} (hw : 0 < w) :
    ContinuousOn (fun m : ℝ => w * m ^ (2 - p) / (w * m ^ (2 - p) + κ)) (Set.Ioi 0) := by
  have h : ContinuousOn (fun m : ℝ => w * m ^ (2 - p)) (Set.Ioi 0) :=
    continuousOn_const.mul (continuousOn_id.rpow_const fun m hm => .inl (ne_of_gt hm))
  exact h.div (h.add continuousOn_const) fun m hm => by
    have := mul_pos hw (Real.rpow_pos_of_pos hm (2 - p))
    positivity

end Data

/-! ### The population: more entities do not close the gap

One class with tariff value `m`; an entity is a draw of (volume `W`, rate `Y`, factor `Z`) from any
joint law. The fixed point solves the expected score. -/

section Population

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {W Y Z : Ω → ℝ} {m p : ℝ}

/-- `y − mU = (1 − z)(y − m)`. -/
lemma sub_mul_blend (z y : ℝ) {m : ℝ} (hm : m ≠ 0) :
    y - m * blend z (y / m) = (1 - z) * (y - m) := by rw [blend]; field_simp; ring

/-- The expected gap as an expectation of the entities' terms. -/
lemma population_gap_eq (hm : 0 < m)
    (hint : Integrable (fun ω => W ω * (Y ω - m * blend (Z ω) (Y ω / m))) μ)
    (hint' : Integrable (fun ω => W ω * (Y ω - m * blend (Z ω) (Y ω / m))
      * blend (Z ω) (Y ω / m) ^ (1 - p)) μ)
    (h : ∫ ω, W ω * (Y ω - m * blend (Z ω) (Y ω / m)) * blend (Z ω) (Y ω / m) ^ (1 - p) ∂μ = 0) :
    ∫ ω, W ω * (Y ω - m * blend (Z ω) (Y ω / m)) ∂μ
        = ∫ ω, m * W ω * gapTerm p (Z ω) (Y ω / m) ∂μ
      ∧ Integrable (fun ω => m * W ω * gapTerm p (Z ω) (Y ω / m)) μ := by
  have e : (fun ω => m * W ω * gapTerm p (Z ω) (Y ω / m))
      = fun ω => W ω * (Y ω - m * blend (Z ω) (Y ω / m))
        - W ω * (Y ω - m * blend (Z ω) (Y ω / m)) * blend (Z ω) (Y ω / m) ^ (1 - p) := by
    funext ω
    rw [gapTerm, sub_mul_blend _ _ hm.ne']; field_simp
  exact ⟨by rw [e, integral_sub hint hint', h, sub_zero], e ▸ hint.sub hint'⟩

variable (hm : 0 < m) (hW : ∀ᵐ ω ∂μ, 0 ≤ W ω) (hY : ∀ᵐ ω ∂μ, 0 ≤ Y ω)
  (hZ : ∀ᵐ ω ∂μ, 0 ≤ Z ω ∧ Z ω ≤ 1)
  (hint : Integrable (fun ω => W ω * (Y ω - m * blend (Z ω) (Y ω / m))) μ)
  (hint' : Integrable (fun ω => W ω * (Y ω - m * blend (Z ω) (Y ω / m))
    * blend (Z ω) (Y ω / m) ^ (1 - p)) μ)
  (h : ∫ ω, W ω * (Y ω - m * blend (Z ω) (Y ω / m)) * blend (Z ω) (Y ω / m) ^ (1 - p) ∂μ = 0)
include hm hW hY hZ hint hint' h

/-- **In the population, `p ≥ 1`:** at the fixed point expected premium `≤` expected claims, for any
joint law of volume, rate and factor. -/
theorem population_gap_nonneg (hp : 1 ≤ p) :
    0 ≤ ∫ ω, W ω * (Y ω - m * blend (Z ω) (Y ω / m)) ∂μ := by
  rw [(population_gap_eq hm hint hint' h).1]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hW, hY, hZ] with ω h1 h2 h3
  exact mul_nonneg (mul_nonneg hm.le h1) (gapTerm_nonneg hp h3.1 h3.2 (div_nonneg h2 hm.le))

/-- **In the population, `p ≤ 1`:** expected premium `≥` expected claims. -/
theorem population_gap_nonpos (hp : p ≤ 1) :
    ∫ ω, W ω * (Y ω - m * blend (Z ω) (Y ω / m)) ∂μ ≤ 0 := by
  rw [(population_gap_eq hm hint hint' h).1]
  refine integral_nonpos_of_ae ?_
  filter_upwards [hW, hY, hZ] with ω h1 h2 h3
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hm.le h1)
    (gapTerm_nonpos hp h3.1 h3.2 (div_nonneg h2 hm.le))

/-- **The population equation has the gap too, `p > 1`:** it is strictly positive in the population
unless almost every entity has no volume, `z = 0`, `z = 1` or exactly the tariff's rate. -/
theorem population_gap_pos (hp : 1 < p)
    (hne : ¬ ∀ᵐ ω ∂μ, W ω = 0 ∨ Z ω = 0 ∨ Z ω = 1 ∨ Y ω = m) :
    0 < ∫ ω, W ω * (Y ω - m * blend (Z ω) (Y ω / m)) ∂μ := by
  refine lt_of_le_of_ne (population_gap_nonneg hm hW hY hZ hint hint' h hp.le) fun h0 => hne ?_
  obtain ⟨e, hi⟩ := population_gap_eq hm hint hint' h
  rw [e, eq_comm, integral_eq_zero_iff_of_nonneg_ae ?_ hi] at h0
  · filter_upwards [h0, hY, hZ] with ω h1 h2 h3
    rw [Pi.zero_apply, mul_eq_zero, mul_eq_zero, or_iff_right hm.ne',
      gapTerm_eq_zero_iff hp.ne' h3.1 h3.2 (div_nonneg h2 hm.le), div_eq_one_iff_eq hm.ne'] at h1
    exact h1
  · filter_upwards [hW, hY, hZ] with ω h1 h2 h3
    exact mul_nonneg (mul_nonneg hm.le h1) (gapTerm_nonneg hp.le h3.1 h3.2 (div_nonneg h2 hm.le))

/-- **The tariff itself is too low, `p ≥ 1`:** let `M` be the class's true level, in the sense that
`E[W(1 − Z)(Y − M)] = 0` (so when `E[Y | W, Z] = M`). Then the fixed point has `m ≤ M`. -/
theorem population_tariff_le (hp : 1 ≤ p) {M : ℝ} (hWZ : Integrable (fun ω => W ω * (1 - Z ω)) μ)
    (hWZ0 : 0 < ∫ ω, W ω * (1 - Z ω) ∂μ)
    (hM : ∫ ω, W ω * (1 - Z ω) * (Y ω - M) ∂μ = 0) : m ≤ M := by
  have h0 := population_gap_nonneg hm hW hY hZ hint hint' h hp
  have e : (fun ω => W ω * (Y ω - m * blend (Z ω) (Y ω / m)))
      = fun ω => W ω * (1 - Z ω) * (Y ω - m) := by
    funext ω; rw [sub_mul_blend _ _ hm.ne', mul_assoc]
  rw [e] at h0 hint
  have e2 : (fun ω => W ω * (1 - Z ω) * (Y ω - M))
      = fun ω => W ω * (1 - Z ω) * (Y ω - m) - (M - m) * (W ω * (1 - Z ω)) := by
    funext ω; ring
  rw [e2, integral_sub hint (hWZ.const_mul _), integral_const_mul, sub_eq_zero] at hM
  rw [hM] at h0
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_left h0 hWZ0)

end Population

/-! ### Examples: the statement is not empty, and its conditions are needed -/

/-- A fixed point with a gap (`p = 2`, one class, tariff `1`, unit volumes, `κ = 1`, so `z = 1/2`):
rates `2` and `1/2` get the prices `3/2` and `3/4`; premium `9/4`, claims `5/2`. -/
theorem oneWay_example :
    LoopFixedPow 2 1 ![2, 1 / 2] id (credPow 1 2 1 (rate (classDesign (fun _ => ()) id) 0) id)
        (classDesign (fun _ : Fin 2 => ()) id) 0
      ∧ classPremium 2 1 ![2, 1 / 2] (fun _ => ()) id
          (credPow 1 2 1 (rate (classDesign (fun _ : Fin 2 => ()) id) 0) id) 0 () = 9 / 4
      ∧ classClaims 1 ![2, 1 / 2] (fun _ : Fin 2 => ()) id () = 5 / 2 := by
  have hr : rate (classDesign (fun _ : Fin 2 => ()) id) 0 = 1 := by
    funext i; rw [rate_classDesign]; simp
  have hz : ∀ i, credPow 1 2 1 (1 : Fin 2 → ℝ) id i = 1 / 2 := fun i => by
    simp [credPow, vol, filter_eq']; norm_num
  have hR : ∀ i, ratio 2 1 1 ![2, 1 / 2] id i = (![2, 1 / 2] : Fin 2 → ℝ) i := fun i => by
    rw [ratio_id 2 _ (by simp) (by simp)]; simp
  refine ⟨fun a => ?_, ?_, ?_⟩
  · simp only [hr, id, hz, hR]
    simp [Fin.sum_univ_two, classDesign, blend, show (1 : ℝ) - 2 = -1 by norm_num,
      Real.rpow_neg_one]
    norm_num
  · simp only [classPremium, hr, id, hz, hR]
    simp [Fin.sum_univ_two, blend]
    norm_num
  · simp [classClaims, Fin.sum_univ_two]
    norm_num

/-- A two-way multiplicative tariff: base, factor A, factor B. -/
def crossedX : Matrix (Fin 4) (Fin 3) ℝ := !![1, 0, 0; 1, 1, 0; 1, 0, 1; 1, 1, 1]

/-- **Counterexample: a multiplicative tariff can be overpriced in total for `p = 2`.** Cells
`m = (1, 10, 10, 100)`, one entity per cell, unit volumes, `κ = 1` (`z = 1/2`), rates
`(1/2, 20, 20, 50)`: total premium `105.75`, total claims `90.5`. By `gap_nonneg` the total in the
weights `m^(1−p)` is still too low. -/
theorem crossed_overprices :
    LoopFixedPow 2 1 ![1 / 2, 20, 20, 50] id
        (credPow 1 2 1 (rate crossedX ![0, Real.log 10, Real.log 10]) id) crossedX
        ![0, Real.log 10, Real.log 10]
      ∧ ∑ i, rate crossedX ![0, Real.log 10, Real.log 10] i
          * blend (credPow 1 2 1 (rate crossedX ![0, Real.log 10, Real.log 10]) id i)
            (ratio 2 1 (rate crossedX ![0, Real.log 10, Real.log 10]) ![1 / 2, 20, 20, 50] id i)
        = 423 / 4
      ∧ ∑ i, (![1 / 2, 20, 20, 50] : Fin 4 → ℝ) i = 181 / 2 := by
  have hr : rate crossedX ![0, Real.log 10, Real.log 10] = ![1, 10, 10, 100] := by
    funext i
    fin_cases i <;>
      simp [rate, crossedX, mulVec, dotProduct, Fin.sum_univ_three, Real.exp_add, Real.exp_log]
    norm_num
  have hm : ∀ i, 0 < (![1, 10, 10, 100] : Fin 4 → ℝ) i := fun i => hr ▸ rate_pos _ _ i
  have hz : ∀ i, credPow 1 2 1 (![1, 10, 10, 100] : Fin 4 → ℝ) id i = 1 / 2 := fun i => by
    simp [credPow, vol, filter_eq']; norm_num
  have hR : ∀ i, ratio 2 1 ![1, 10, 10, 100] ![1 / 2, 20, 20, 50] id i
      = (![1 / 2, 20, 20, 50] : Fin 4 → ℝ) i / (![1, 10, 10, 100] : Fin 4 → ℝ) i := fun i =>
    ratio_id 2 _ (by simp) (hm i)
  refine ⟨fun a => ?_, ?_, ?_⟩
  · simp only [hr, id, hz, hR]
    fin_cases a <;>
      simp [Fin.sum_univ_four, crossedX, blend, show (1 : ℝ) - 2 = -1 by norm_num,
        Real.rpow_neg_one] <;> norm_num
  · simp only [hr, hz, hR]
    simp [Fin.sum_univ_four, blend]
    norm_num
  · simp [Fin.sum_univ_four]
    norm_num

/-- Class of each row in `movingEntity_overprices`: every entity has a row in both classes. -/
def movingX : Matrix (Fin 4) (Fin 2) ℝ := !![1, 0; 0, 1; 1, 0; 0, 1]

/-- Entity of each row in `movingEntity_overprices`. -/
def movingG : Fin 4 → Fin 2 := ![0, 0, 1, 1]

/-- Rate of each row in `movingEntity_overprices`. -/
def movingY : Fin 4 → ℝ := ![1, 3, 1, 0]

/-- **Counterexample: entities that change class.** `p = 2`, both class rates `1`, unit volumes,
`κ = 2`. Entity 0 has the rates `1` in class 0 and `3` in class 1, entity 1 has `1` and `0`; so
`z = 1/2` and the levels are `3/2` and `3/4`. Class 0 has premium `9/4` and claims `2`: overpriced,
although `p > 1`. -/
theorem movingEntity_overprices :
    LoopFixedPow 2 1 movingY movingG (credPow 2 2 1 (rate movingX 0) movingG) movingX 0
      ∧ ∑ i, rate movingX 0 i * blend (credPow 2 2 1 (rate movingX 0) movingG (movingG i))
          (ratio 2 1 (rate movingX 0) movingY movingG (movingG i)) * movingX i 0 = 9 / 4
      ∧ ∑ i, movingY i * movingX i 0 = 2 := by
  have hr : rate movingX 0 = 1 := by funext i; simp [rate]
  have hf : ∀ (f : Fin 4 → ℝ) (j : Fin 2),
      ∑ i with movingG i = j, f i = if j = 0 then f 0 + f 1 else f 2 + f 3 := fun f j => by
    rw [sum_filter, Fin.sum_univ_four]
    fin_cases j <;> simp [movingG]
  have hz : ∀ j, credPow 2 2 1 (1 : Fin 4 → ℝ) movingG j = 1 / 2 := fun j => by
    rw [credPow, vol, hf]
    fin_cases j <;> norm_num
  have hR : ∀ j, ratio 2 1 1 movingY movingG j = if j = 0 then 2 else 1 / 2 := fun j => by
    rw [ratio, vol, hf, hf]
    fin_cases j <;> norm_num [movingY]
  refine ⟨fun a => ?_, ?_, ?_⟩
  · simp only [hr, hz, hR]
    fin_cases a <;>
      simp [Fin.sum_univ_four, movingX, movingG, movingY, blend,
        show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one] <;> norm_num
  · simp only [hr, hz, hR]
    simp [Fin.sum_univ_four, movingX, movingG, blend]
    norm_num
  · simp [Fin.sum_univ_four, movingX, movingY]
    norm_num

end Credibility.TariffLoop
