import Credibility.Core.TariffLoopPower
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The one-way tariff loop has exactly one fixed point for `1 ≤ p < 2` [B]

The loop "GLM with offset, then credibility" of `Core/TariffLoopPower.lean` with Bühlmann–Straub's factor
at a fixed variance ratio `κ > 0`, one parameter per class, each entity (with any number of rows) in one
class. If every class has claims there is **exactly one** fixed point, for every variance power
`1 ≤ p < 2` (Poisson, Tweedie), entities without claims included (`existsUnique_oneWay_fixed`).

Why. With `s = 2 − p`, `W` an entity's weight and `C` its claims, the score of a class is a positive
factor times `Σ (C − Wm)(C + κm^(1−s))^(s−1)(Wm^s + κ)^(−s)`. Each term with `W > 0` falls strictly in the
tariff value `m` because `s² + (1 − s)² ≤ 1` (an entity without weight contributes zero), so the sum has at most one zero; it is positive near zero as soon as
one entity has claims, and negative for large `m`.

By hand, not in Lean: for `p = 2` there is at most one fixed point per class, and there is one iff `κ` times
the number of entities with claims exceeds the total weight of those without; that every class has claims
is also necessary. The range is needed: for `p = 1/2` and `p = 5/2` two entities can give three fixed points
(numerical). For `p = 1` with positive weights the result follows from `Core/TariffLoop.lean`.

Not covered: crossed tariffs, a variance ratio re-estimated in each round,
and whether the loop converges to the fixed point.
-/

open Finset Matrix Filter Topology

namespace Credibility.TariffLoop

/-- One entity's part of a class's score, up to a factor common to the class: weight `W`, claims `C`,
tariff value `m`, `s = 2 − p`. -/
noncomputable def scoreTerm (κ s W C m : ℝ) : ℝ :=
  (C - W * m) * (C + κ * m ^ (1 - s)) ^ (s - 1) * (W * m ^ s + κ) ^ (-s)

/-- **Each entity's term falls strictly in the tariff value.** -/
lemma strictAntiOn_scoreTerm {κ s W C : ℝ} (hκ : 0 < κ) (hs0 : 0 < s) (hs1 : s ≤ 1) (hW : 0 < W)
    (hC : 0 ≤ C) : StrictAntiOn (scoreTerm κ s W C) (Set.Ioi 0) := by
  have hR : ∀ m : ℝ, 0 < m → 0 < C + κ * m ^ (1 - s) := fun m hm => by
    have := mul_pos hκ (Real.rpow_pos_of_pos hm (1 - s)); linarith
  have hQ : ∀ m : ℝ, 0 < m → 0 < W * m ^ s + κ := fun m hm => by
    have := mul_pos hW (Real.rpow_pos_of_pos hm s); linarith
  have hd : ∀ m : ℝ, 0 < m → HasDerivAt (scoreTerm κ s W C)
      (((0 - W * 1) * (C + κ * m ^ (1 - s)) ^ (s - 1)
        + (C - W * m) * ((κ * ((1 - s) * m ^ (1 - s - 1))) * (s - 1)
          * (C + κ * m ^ (1 - s)) ^ (s - 1 - 1))) * (W * m ^ s + κ) ^ (-s)
        + (C - W * m) * (C + κ * m ^ (1 - s)) ^ (s - 1)
          * ((W * (s * m ^ (s - 1))) * (-s) * (W * m ^ s + κ) ^ (-s - 1))) m := fun m hm => by
    have h1 : HasDerivAt (fun m : ℝ => C - W * m) (0 - W * 1) m :=
      (hasDerivAt_const m C).sub ((hasDerivAt_id m).const_mul W)
    have h2 : HasDerivAt (fun m : ℝ => C + κ * m ^ (1 - s)) (κ * ((1 - s) * m ^ (1 - s - 1))) m :=
      ((Real.hasDerivAt_rpow_const (.inl hm.ne')).const_mul κ).const_add C
    have h3 : HasDerivAt (fun m : ℝ => W * m ^ s + κ) (W * (s * m ^ (s - 1))) m :=
      ((Real.hasDerivAt_rpow_const (.inl hm.ne')).const_mul W).add_const κ
    exact (h1.mul (h2.rpow_const (.inl (hR m hm).ne'))).mul (h3.rpow_const (.inl (hQ m hm).ne'))
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun m hm => (hd m hm).continuousAt.continuousWithinAt) fun m hm => ?_
  rw [interior_Ioi] at hm
  have hm : 0 < m := hm
  rw [(hd m hm).deriv]
  have r := hR m hm
  have q := hQ m hm
  have a := Real.rpow_pos_of_pos hm (1 - s)
  have b := Real.rpow_pos_of_pos hm s
  rw [Real.rpow_sub_one r.ne' (s - 1), Real.rpow_sub_one q.ne' (-s), Real.rpow_sub_one hm.ne' (1 - s),
    Real.rpow_sub_one hm.ne' s]
  have hr := Real.rpow_pos_of_pos r (s - 1)
  have hq := Real.rpow_pos_of_pos q (-s)
  set R := C + κ * m ^ (1 - s) with hRd
  set Q := W * m ^ s + κ with hQd
  set T := (1 - s) ^ 2 * (κ * m ^ (1 - s) / R) + s ^ 2 * (W * m ^ s / Q) with hT
  have hA : κ * m ^ (1 - s) / R ≤ 1 := (div_le_one r).2 (by linarith)
  have hB : W * m ^ s / Q < 1 := (div_lt_one q).2 (by linarith)
  have hA0 : 0 ≤ κ * m ^ (1 - s) / R := (div_pos (mul_pos hκ a) r).le
  have hB0 : 0 ≤ W * m ^ s / Q := (div_pos (mul_pos hW b) q).le
  have hT0 : 0 ≤ T := add_nonneg (mul_nonneg (sq_nonneg _) hA0) (mul_nonneg (sq_nonneg _) hB0)
  have hT1 : T < 1 := by
    have h1 := mul_le_mul_of_nonneg_left hA (sq_nonneg (1 - s))
    have h2 := mul_lt_mul_of_pos_left hB (pow_pos hs0 2)
    nlinarith
  have e : ((0 - W * 1) * R ^ (s - 1) + (C - W * m) * ((κ * ((1 - s) * (m ^ (1 - s) / m))) * (s - 1)
        * (R ^ (s - 1) / R))) * Q ^ (-s)
      + (C - W * m) * R ^ (s - 1) * ((W * (s * (m ^ s / m))) * (-s) * (Q ^ (-s) / Q))
      = -(R ^ (s - 1) * Q ^ (-s) / m) * (W * m * (1 - T) + C * T) := by
    rw [hT]; field_simp; ring
  rw [e]
  have h5 : 0 < W * m * (1 - T) + C * T :=
    add_pos_of_pos_of_nonneg (mul_pos (mul_pos hW hm) (sub_pos.2 hT1)) (mul_nonneg hC hT0)
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos (mul_pos hr hq) hm)) h5

/-- Near the tariff value zero an entity with claims has a positive limit. -/
lemma tendsto_scoreTerm_pos {κ s W C : ℝ} (hκ : 0 < κ) (hs0 : 0 < s) (hs1 : s ≤ 1) (hC : 0 < C) :
    ∃ l, 0 < l ∧ Tendsto (scoreTerm κ s W C) (𝓝[>] 0) (𝓝 l) := by
  have h0 : 0 ≤ (0 : ℝ) ^ (1 - s) := Real.rpow_nonneg le_rfl _
  have hr : 0 < C + κ * (0 : ℝ) ^ (1 - s) := by positivity
  have hq : 0 < W * (0 : ℝ) ^ s + κ := by rw [Real.zero_rpow hs0.ne']; linarith
  refine ⟨scoreTerm κ s W C 0, ?_, ?_⟩
  · unfold scoreTerm
    rw [mul_zero, sub_zero]
    exact mul_pos (mul_pos hC (Real.rpow_pos_of_pos hr _)) (Real.rpow_pos_of_pos hq _)
  · have c1 : ContinuousAt (fun m : ℝ => m ^ (1 - s)) 0 :=
      Real.continuousAt_rpow_const _ _ (.inr (by linarith))
    have c2 : ContinuousAt (fun m : ℝ => m ^ s) 0 := Real.continuousAt_rpow_const _ _ (.inr hs0.le)
    have : ContinuousAt (scoreTerm κ s W C) 0 :=
      ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).mul
        ((continuousAt_const.add (continuousAt_const.mul c1)).rpow_const (.inl hr.ne'))).mul
        (((continuousAt_const.mul c2).add continuousAt_const).rpow_const (.inl hq.ne'))
    exact this.tendsto.mono_left nhdsWithin_le_nhds

/-- An entity without claims vanishes there. -/
lemma tendsto_scoreTerm_zero {κ s W : ℝ} (hκ : 0 < κ) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    Tendsto (scoreTerm κ s W 0) (𝓝[>] 0) (𝓝 0) := by
  have he : 0 < 1 + (1 - s) * (s - 1) := by nlinarith
  have hq : 0 < W * (0 : ℝ) ^ s + κ := by rw [Real.zero_rpow hs0.ne']; linarith
  have c1 : ContinuousAt (fun m : ℝ => m ^ (1 + (1 - s) * (s - 1))) 0 :=
    Real.continuousAt_rpow_const _ _ (.inr he.le)
  have c2 : ContinuousAt (fun m : ℝ => m ^ s) 0 := Real.continuousAt_rpow_const _ _ (.inr hs0.le)
  have c : ContinuousAt (fun m : ℝ => -(W * κ ^ (s - 1)) * m ^ (1 + (1 - s) * (s - 1))
      * (W * m ^ s + κ) ^ (-s)) 0 :=
    (continuousAt_const.mul c1).mul
      (((continuousAt_const.mul c2).add continuousAt_const).rpow_const (.inl hq.ne'))
  have h := c.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rw [Real.zero_rpow he.ne', mul_zero, zero_mul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with m hm
  have hm : 0 < m := hm
  rw [scoreTerm, zero_add, Real.mul_rpow hκ.le (Real.rpow_nonneg hm.le _), ← Real.rpow_mul hm.le,
    Real.rpow_add hm, Real.rpow_one]
  ring

/-- **A sum of such terms has exactly one zero** as soon as one entity has claims. -/
lemma existsUnique_sum_scoreTerm {ι : Type*} (S : Finset ι) {κ s : ℝ} (hκ : 0 < κ) (hs0 : 0 < s)
    (hs1 : s ≤ 1) {W C : ι → ℝ} (hW : ∀ j ∈ S, 0 ≤ W j) (hC : ∀ j ∈ S, 0 ≤ C j)
    (hWC : ∀ j ∈ S, W j = 0 → C j = 0) (hpos : ∃ j ∈ S, 0 < C j) :
    ∃! m : ℝ, 0 < m ∧ ∑ j ∈ S, scoreTerm κ s (W j) (C j) m = 0 := by
  obtain ⟨j₀, hj₀, hC₀⟩ := hpos
  have hW₀ : 0 < W j₀ := lt_of_le_of_ne (hW j₀ hj₀) fun h => hC₀.ne' (hWC j₀ hj₀ h.symm)
  have hz : ∀ j ∈ S, W j = 0 → ∀ m, scoreTerm κ s (W j) (C j) m = 0 := fun j hj h m => by
    rw [scoreTerm, h, hWC j hj h]; simp
  have anti : StrictAntiOn (fun m => ∑ j ∈ S, scoreTerm κ s (W j) (C j) m) (Set.Ioi 0) :=
    fun a ha b hb hab => by
      refine sum_lt_sum (fun j hj => ?_)
        ⟨j₀, hj₀, strictAntiOn_scoreTerm hκ hs0 hs1 hW₀ hC₀.le ha hb hab⟩
      rcases (hW j hj).eq_or_lt with h | h
      · rw [hz j hj h.symm, hz j hj h.symm]
      · exact (strictAntiOn_scoreTerm hκ hs0 hs1 h (hC j hj) ha hb hab).le
  -- positive near zero
  have hlim : ∀ j ∈ S, ∃ l, 0 ≤ l ∧ (0 < C j → 0 < l)
      ∧ Tendsto (scoreTerm κ s (W j) (C j)) (𝓝[>] 0) (𝓝 l) := fun j hj => by
    rcases (hC j hj).eq_or_lt with h | h
    · exact ⟨0, le_rfl, fun h' => absurd h h'.ne, h ▸ tendsto_scoreTerm_zero hκ hs0 hs1⟩
    · obtain ⟨l, hl, ht⟩ := tendsto_scoreTerm_pos (W := W j) hκ hs0 hs1 h
      exact ⟨l, hl.le, fun _ => hl, ht⟩
  choose! l hl0 hl1 hlt using hlim
  have hL : 0 < ∑ j ∈ S, l j := sum_pos' hl0 ⟨j₀, hj₀, hl1 j₀ hj₀ hC₀⟩
  obtain ⟨a, haS, ha⟩ :=
    (((tendsto_finsetSum S hlt).eventually (lt_mem_nhds hL)).and self_mem_nhdsWithin).exists
  have ha : 0 < a := ha
  -- negative for large values
  set b := a + ∑ j ∈ S, C j / W j with hb
  have hCW : ∀ j ∈ S, 0 ≤ C j / W j := fun j hj => div_nonneg (hC j hj) (hW j hj)
  have hab : a ≤ b := le_add_of_nonneg_right (sum_nonneg hCW)
  have hb0 : 0 < b := ha.trans_le hab
  have hbS : ∑ j ∈ S, scoreTerm κ s (W j) (C j) b ≤ 0 := sum_nonpos fun j hj => by
    rcases (hW j hj).eq_or_lt with h | h
    · rw [hz j hj h.symm]
    · have h1 : C j / W j ≤ b := (single_le_sum hCW hj).trans (le_add_of_nonneg_left ha.le)
      have h2 : C j - W j * b ≤ 0 := by rw [div_le_iff₀ h] at h1; linarith
      have h3 : 0 ≤ C j + κ * b ^ (1 - s) :=
        add_nonneg (hC j hj) (mul_nonneg hκ.le (Real.rpow_nonneg hb0.le _))
      have h4 : 0 ≤ W j * b ^ s + κ :=
        add_nonneg (mul_nonneg h.le (Real.rpow_nonneg hb0.le _)) hκ.le
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg h2 (Real.rpow_nonneg h3 _)) (Real.rpow_nonneg h4 _)
  have hcont : ContinuousOn (fun m => ∑ j ∈ S, scoreTerm κ s (W j) (C j) m) (Set.Icc a b) :=
    continuousOn_finsetSum _ fun j hj m hm => by
      have hm0 : 0 < m := ha.trans_le hm.1
      have c1 : ContinuousAt (fun m : ℝ => m ^ (1 - s)) m :=
        Real.continuousAt_rpow_const _ _ (.inl hm0.ne')
      have c2 : ContinuousAt (fun m : ℝ => m ^ s) m := Real.continuousAt_rpow_const _ _ (.inl hm0.ne')
      have hr : 0 < C j + κ * m ^ (1 - s) :=
        add_pos_of_nonneg_of_pos (hC j hj) (mul_pos hκ (Real.rpow_pos_of_pos hm0 _))
      have hq : 0 < W j * m ^ s + κ :=
        add_pos_of_nonneg_of_pos (mul_nonneg (hW j hj) (Real.rpow_nonneg hm0.le _)) hκ
      exact (((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).mul
        ((continuousAt_const.add (continuousAt_const.mul c1)).rpow_const (.inl hr.ne'))).mul
        (((continuousAt_const.mul c2).add continuousAt_const).rpow_const
          (.inl hq.ne'))).continuousWithinAt
  obtain ⟨m, hm, hm0⟩ := intermediate_value_Icc' hab hcont ⟨hbS, haS.le⟩
  refine ⟨m, ⟨ha.trans_le hm.1, hm0⟩, fun m' hm' => ?_⟩
  exact anti.injOn hm'.1 (ha.trans_le hm.1) (hm'.2.trans hm0.symm)

section OneWay

variable {n q J : Type*} [Fintype n] [Fintype q] [Fintype J] [DecidableEq J] [DecidableEq q]

omit [Fintype J] in
/-- One entity's part of the score of its class, all its rows at the tariff value `t`. -/
lemma sum_entity_score {κ p : ℝ} (hκ : 0 < κ) {w y m : n → ℝ} (hw : ∀ i, 0 ≤ w i) (hy : ∀ i, 0 ≤ y i)
    (g : n → J) (j : J) {t : ℝ} (ht : 0 < t) (hm : ∀ i, g i = j → m i = t) :
    ∑ i with g i = j, w i * (y i - m i * blend (credPow κ p w m g (g i)) (ratio p w m y g (g i)))
        * (m i * blend (credPow κ p w m g (g i)) (ratio p w m y g (g i))) ^ (1 - p)
      = κ * t ^ ((2 - p) * (1 - p)) * scoreTerm κ (2 - p) (∑ i with g i = j, w i)
          (∑ i with g i = j, w i * y i) t := by
  set W := ∑ i with g i = j, w i with hWd
  set C := ∑ i with g i = j, w i * y i with hCd
  have hW : 0 ≤ W := sum_nonneg fun i _ => hw i
  have hC : 0 ≤ C := sum_nonneg fun i _ => mul_nonneg (hw i) (hy i)
  have a := Real.rpow_pos_of_pos ht (2 - p)
  have a' := Real.rpow_pos_of_pos ht (p - 1)
  have hV : vol p w m g j = W * t ^ (2 - p) := by
    rw [vol, hWd, sum_mul]
    exact sum_congr rfl fun i hi => by rw [hm i (mem_filter.1 hi).2]
  have hVR : vol p w m g j * ratio p w m y g j = C * (t ^ (2 - p) / t) := by
    have e : ∑ i with g i = j, w i * m i ^ (2 - p) * (y i / m i) = C * (t ^ (2 - p) / t) := by
      rw [hCd, sum_mul]
      exact sum_congr rfl fun i hi => by rw [hm i (mem_filter.1 hi).2]; ring
    by_cases h0 : W = 0
    · have hz := (sum_eq_zero_iff_of_nonneg fun i _ => hw i).1 h0
      have : C = 0 := sum_eq_zero fun i hi => by rw [hz i hi, zero_mul]
      rw [hV, h0, this, zero_mul, zero_mul, zero_mul]
    · rw [ratio, mul_div_cancel₀ _ (by rw [hV]; exact mul_ne_zero h0 a.ne'), e]
  have hQ : 0 < W * t ^ (2 - p) + κ := add_pos_of_nonneg_of_pos (mul_nonneg hW a.le) hκ
  have hR : 0 < C + κ * t ^ (p - 1) := add_pos_of_nonneg_of_pos hC (mul_pos hκ a')
  have hone : t ^ (2 - p) * t ^ (p - 1) = t := by
    rw [← Real.rpow_add ht, show 2 - p + (p - 1) = 1 by ring, Real.rpow_one]
  set U := blend (credPow κ p w m g j) (ratio p w m y g j) with hU
  -- the price of the entity
  have hUt : t * U = t ^ (2 - p) * (C + κ * t ^ (p - 1)) / (W * t ^ (2 - p) + κ) := by
    have h1 : U = (C * (t ^ (2 - p) / t) + κ) / (W * t ^ (2 - p) + κ) := by
      rw [hU, blend, credPow, ← hVR, hV]; field_simp; ring
    rw [h1, mul_add (t ^ (2 - p)), ← mul_assoc _ κ, mul_comm _ κ, mul_assoc κ, hone]
    field_simp
  have hres : C - W * (t * U) = κ * (C - W * t) / (W * t ^ (2 - p) + κ) := by
    rw [hUt, eq_div_iff hQ.ne', sub_mul, mul_assoc W, div_mul_cancel₀ _ hQ.ne', mul_add (t ^ (2 - p)),
      ← mul_assoc _ κ, mul_comm _ κ, mul_assoc κ, hone]
    ring
  have hsum : ∑ i with g i = j, w i * (y i - m i * blend (credPow κ p w m g (g i))
        (ratio p w m y g (g i))) * (m i * blend (credPow κ p w m g (g i))
        (ratio p w m y g (g i))) ^ (1 - p) = (C - W * (t * U)) * (t * U) ^ (1 - p) := by
    rw [hCd, hWd, sum_mul, ← sum_sub_distrib, sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [hm i (mem_filter.1 hi).2, (mem_filter.1 hi).2]; ring
  rw [hsum, hres, hUt, Real.div_rpow (mul_pos a hR).le hQ.le, Real.mul_rpow a.le hR.le,
    ← Real.rpow_mul ht.le, scoreTerm, show 1 - (2 - p) = p - 1 by ring,
    show 2 - p - 1 = 1 - p by ring, show -(2 - p) = -(1 - p) - 1 by ring,
    Real.rpow_sub_one hQ.ne', Real.rpow_neg hQ.le]
  have := (Real.rpow_pos_of_pos hQ (1 - p)).ne'
  field_simp

/-- **Exactly one fixed point, `1 ≤ p < 2`.** The loop with Bühlmann–Straub's factor at a fixed variance
ratio `κ > 0`, one parameter per class, each entity in one class: if every class has claims, one and only
one tariff is a fixed point. Rows and entities without claims are allowed. -/
theorem existsUnique_oneWay_fixed {κ p : ℝ} (hκ : 0 < κ) (hp1 : 1 ≤ p) (hp2 : p < 2) {w y : n → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hy : ∀ i, 0 ≤ y i) (cl : J → q) (g : n → J)
    (hpos : ∀ a, 0 < classClaims w y cl g a) :
    ∃! β : q → ℝ, LoopFixedPow p w y g (credPow κ p w (rate (classDesign cl g) β) g)
      (classDesign cl g) β := by
  set W : J → ℝ := fun j => ∑ i with g i = j, w i with hWd
  set C : J → ℝ := fun j => ∑ i with g i = j, w i * y i with hCd
  have hWC : ∀ j, W j = 0 → C j = 0 := fun j h => by
    have hz := (sum_eq_zero_iff_of_nonneg fun i _ => hw i).1 h
    exact sum_eq_zero fun i hi => by rw [hz i hi, zero_mul]
  have hC : ∀ j, 0 ≤ C j := fun j => sum_nonneg fun i _ => mul_nonneg (hw i) (hy i)
  -- the score of class `a`
  have key : ∀ β : q → ℝ, LoopFixedPow p w y g (credPow κ p w (rate (classDesign cl g) β) g)
        (classDesign cl g) β
      ↔ ∀ a, ∑ j with cl j = a, scoreTerm κ (2 - p) (W j) (C j) (Real.exp (β a)) = 0 := fun β => by
    refine forall_congr' fun a => ?_
    have e : ∑ i, w i * (y i - rate (classDesign cl g) β i * blend (credPow κ p w
          (rate (classDesign cl g) β) g (g i)) (ratio p w (rate (classDesign cl g) β) y g (g i)))
        * (rate (classDesign cl g) β i * blend (credPow κ p w (rate (classDesign cl g) β) g (g i))
          (ratio p w (rate (classDesign cl g) β) y g (g i))) ^ (1 - p) * classDesign cl g i a
        = κ * Real.exp (β a) ^ ((2 - p) * (1 - p))
          * ∑ j with cl j = a, scoreTerm κ (2 - p) (W j) (C j) (Real.exp (β a)) := by
      rw [← sum_fiberwise univ g, mul_sum, sum_filter]
      refine sum_congr rfl fun j _ => ?_
      by_cases h : cl j = a
      · rw [ite_eq_left h, ← sum_entity_score (m := rate (classDesign cl g) β) hκ hw hy g j
          (Real.exp_pos _) fun i hi => by rw [rate_classDesign, hi, h]]
        exact sum_congr rfl fun i hi => by
          rw [classDesign, Matrix.of_apply, (mem_filter.1 hi).2, ite_eq_left h, mul_one]
      · rw [ite_eq_right h]
        exact sum_eq_zero fun i hi => by
          rw [classDesign, Matrix.of_apply, (mem_filter.1 hi).2, ite_eq_right h, mul_zero]
    rw [e, mul_eq_zero,
      or_iff_right (mul_pos hκ (Real.rpow_pos_of_pos (Real.exp_pos _) _)).ne']
  have uniq : ∀ a, ∃! m : ℝ, 0 < m ∧ ∑ j with cl j = a, scoreTerm κ (2 - p) (W j) (C j) m = 0 :=
    fun a => by
      refine existsUnique_sum_scoreTerm _ hκ (by linarith) (by linarith)
        (fun j _ => sum_nonneg fun i _ => hw i) (fun j _ => hC j) (fun j _ => hWC j) ?_
      by_contra hcon
      push Not at hcon
      refine (hpos a).ne' ?_
      rw [classClaims, sum_filter, ← sum_fiberwise univ g]
      refine sum_eq_zero fun j _ => ?_
      by_cases h : cl j = a
      · refine Eq.trans (sum_congr rfl fun i hi => ?_)
          (le_antisymm (hcon j (mem_filter.2 ⟨mem_univ _, h⟩)) (hC j))
        rw [(mem_filter.1 hi).2, ite_eq_left h]
      · exact sum_eq_zero fun i hi => by rw [(mem_filter.1 hi).2, ite_eq_right h]
  choose m hm hu using uniq
  refine ⟨fun a => Real.log (m a), (key _).2 fun a => ?_, fun β hβ => funext fun a => ?_⟩
  · simp only [Real.exp_log (hm a).1]; exact (hm a).2
  · rw [← hu a _ ⟨Real.exp_pos (β a), (key β).1 hβ a⟩, Real.log_exp]

end OneWay

end Credibility.TariffLoop
