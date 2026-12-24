import Credibility.Selection.MonotoneMax
/-!
# The score-chosen `k`, data set by data set (Finding 167)

The deterministic half of `ScorePrice.lean`: a larger credibility multiplies what is taken away by weights in `[0, 1]` that fall with the volume
(`exists_ratio`), so all choices of `k` are controlled at once by one partial-sum bound (`MonotoneMax.lean`). `loss_le_pathwise` bounds the loss of the
`k` with the smallest score by that of any other `k` plus noise terms that do not depend on the choice.
-/

open Finset MeasureTheory ProbabilityTheory

namespace Credibility.KPrice

variable {J q : Type*} [Fintype J]

/-- What the credibility rate takes away from own experience, `1 − zⱼ = k/(wⱼ + k)`, written with `p = 1/(1 + k)`, the credibility of a cohort of
volume 1: `p = 0` is the average, `p = 1` own experience. -/
noncomputable def shrink (w : J → ℝ) (p : ℝ) (j : J) : ℝ := (1 - p) / (1 - p + p * w j)

/-- Total squared error in own-noise form: noise `e`, distance of own experience to the reference `x`. -/
noncomputable def loss (w e x : J → ℝ) (p : ℝ) : ℝ := ∑ j, (e j - shrink w p j * x j) ^ 2

/-- The unbiased score (Mallows, Stein), up to a constant: squared adjustments minus twice the noise estimate times what is taken away. `h j` is cohort `j`'s
own weight in the reference. -/
noncomputable def score (w h x : J → ℝ) (s p : ℝ) : ℝ := ∑ j, (shrink w p j * x j) ^ 2 - 2 * s * ∑ j, shrink w p j * (1 - h j)

section Shrink
variable {w : J → ℝ}

omit [Fintype J] in
lemma shrink_denom_pos (hw : ∀ j, 0 < w j) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (j : J) : 0 < 1 - p + p * w j := by
  rcases h1.eq_or_lt with rfl | h
  · simpa using hw j
  · have := mul_nonneg h0 (hw j).le; linarith

omit [Fintype J] in
lemma shrink_nonneg (hw : ∀ j, 0 < w j) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (j : J) : 0 ≤ shrink w p j :=
  div_nonneg (by linarith) (shrink_denom_pos hw h0 h1 j).le

omit [Fintype J] in
lemma shrink_le_one (hw : ∀ j, 0 < w j) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (j : J) : shrink w p j ≤ 1 := by
  rw [shrink, div_le_one (shrink_denom_pos hw h0 h1 j)]; linarith [mul_nonneg h0 (hw j).le]

omit [Fintype J] in
@[simp] lemma shrink_one (w : J → ℝ) (j : J) : shrink w 1 j = 0 := by simp [shrink]

omit [Fintype J] in
lemma continuousOn_shrink (hw : ∀ j, 0 < w j) (j : J) : ContinuousOn (fun p => shrink w p j) (Set.Icc 0 1) := by
  have c1 : Continuous fun p : ℝ => 1 - p := continuous_const.sub continuous_id
  have c2 : Continuous fun p : ℝ => 1 - p + p * w j := c1.add (continuous_id.mul continuous_const)
  exact c1.continuousOn.div c2.continuousOn fun p hp => (shrink_denom_pos hw hp.1 hp.2 j).ne'

omit [Fintype J] in
/-- **More credibility means the same shrinkage times weights in `[0, 1]` that fall with the volume.** -/
lemma exists_ratio (hw : ∀ j, 0 < w j) {p p' : ℝ} (h0 : 0 ≤ p) (hp : p ≤ p') (h1 : p' ≤ 1) :
    ∃ r : J → ℝ, (∀ j, shrink w p' j = r j * shrink w p j) ∧ (∀ i j, w i ≤ w j → r j ≤ r i) ∧ (∀ j, 0 ≤ r j) ∧ ∀ j, r j ≤ 1 := by
  rcases (hp.trans h1).eq_or_lt with rfl | hlt
  · obtain rfl : p' = 1 := le_antisymm h1 hp
    exact ⟨fun _ => 0, by simp, by simp, by simp, by simp⟩
  have d := shrink_denom_pos hw h0 (hp.trans h1)
  have d' := shrink_denom_pos hw (h0.trans hp) h1
  have q0 : 0 < 1 - p := by linarith
  refine ⟨fun j => (1 - p') * (1 - p + p * w j) / ((1 - p) * (1 - p' + p' * w j)), fun j => ?_, fun i j hij => ?_, fun j => ?_, fun j => ?_⟩
  · have := (d j).ne'; have := (d' j).ne'; have := q0.ne'
    simp only [shrink]
    rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]; ring
  · rw [div_le_div_iff₀ (mul_pos q0 (d' j)) (mul_pos q0 (d' i))]
    have : 0 ≤ (1 - p') * (1 - p) * ((p' - p) * (w j - w i)) :=
      mul_nonneg (mul_nonneg (by linarith) q0.le) (mul_nonneg (by linarith) (by linarith))
    nlinarith
  · exact div_nonneg (mul_nonneg (by linarith) (d j).le) (mul_pos q0 (d' j)).le
  · rw [div_le_one (mul_pos q0 (d' j))]
    nlinarith [mul_nonneg (sub_nonneg.2 hp) (hw j).le]

/-- The least credibility at which the levels' own squared bias is within `K`. -/
lemma exists_least (hw : ∀ j, 0 < w j) (a : J → ℝ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ p₀, 0 ≤ p₀ ∧ p₀ ≤ 1 ∧ ∑ j, (shrink w p₀ j * a j) ^ 2 ≤ K ∧ ∀ p, 0 ≤ p → p ≤ 1 → ∑ j, (shrink w p j * a j) ^ 2 ≤ K → p₀ ≤ p := by
  have hc : ContinuousOn (fun p => ∑ j, (shrink w p j * a j) ^ 2) (Set.Icc 0 1) :=
    continuousOn_finsetSum _ fun j _ => ((continuousOn_shrink hw j).mul continuousOn_const).pow 2
  have hk : IsCompact (Set.Icc (0 : ℝ) 1 ∩ (fun p => ∑ j, (shrink w p j * a j) ^ 2) ⁻¹' Set.Iic K) :=
    isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) Set.inter_subset_left
  obtain ⟨p₀, h, hl⟩ := hk.exists_isLeast ⟨1, ⟨by simp, by simpa using hK⟩⟩
  exact ⟨p₀, h.1.1, h.1.2, h.2, fun p h0 h1 hp => hl ⟨⟨h0, h1⟩, hp⟩⟩

/-- A best score exists in every data set. -/
lemma exists_min_score (hw : ∀ j, 0 < w j) (h x : J → ℝ) (s : ℝ) :
    ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ ∀ p', 0 ≤ p' → p' ≤ 1 → score w h x s p ≤ score w h x s p' := by
  have hc : ContinuousOn (score w h x s) (Set.Icc 0 1) := by
    unfold score
    exact (continuousOn_finsetSum _ fun j _ => ((continuousOn_shrink hw j).mul continuousOn_const).pow 2).sub
      (continuousOn_const.mul (continuousOn_finsetSum _ fun j _ => (continuousOn_shrink hw j).mul continuousOn_const))
  obtain ⟨p, hp, hm⟩ := isCompact_Icc.exists_isMinOn ⟨0, by simp⟩ hc
  exact ⟨p, hp.1, hp.2, fun p' h0 h1 => hm ⟨h0, h1⟩⟩

end Shrink

/-! ### Reference fitted on the same data -/

section Reference
variable [Fintype q] [DecidableEq q] {u : q → J → ℝ}

/-- What is left of `b` after its projection on the orthonormal columns `u`. -/
def rest (u : q → J → ℝ) (b : J → ℝ) (j : J) : ℝ := b j - ∑ k, u k j * ∑ i, u k i * b i

lemma sum_sq_rest (hu : ∀ k l, ∑ j, u k j * u l j = if k = l then 1 else 0) (b : J → ℝ) :
    ∑ j, rest u b j ^ 2 = ∑ j, b j ^ 2 - ∑ k, (∑ i, u k i * b i) ^ 2 := by
  set E : q → ℝ := fun k => ∑ i, u k i * b i with hE
  have e1 : ∑ j, b j * ∑ k, u k j * E k = ∑ k, E k ^ 2 := by
    simp only [mul_sum]; rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sq, hE, sum_mul]; exact sum_congr rfl fun j _ => by ring
  have e2 : ∑ j, (∑ k, u k j * E k) ^ 2 = ∑ k, E k ^ 2 := by
    simp only [sq, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    have : ∀ l, ∑ j, u k j * E k * (u l j * E l) = E k * E l * if k = l then 1 else 0 := fun l => by
      rw [← hu k l, mul_sum]; exact sum_congr rfl fun j _ => by ring
    simp [this]
  have : ∀ j, rest u b j ^ 2 = b j ^ 2 - 2 * (b j * ∑ k, u k j * E k) + (∑ k, u k j * E k) ^ 2 := fun j => by simp only [rest]; ring
  simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, e1, e2]; ring

/-- A cohort's own weight in the reference is at most one. -/
lemma lev_le_one (hu : ∀ k l, ∑ j, u k j * u l j = if k = l then 1 else 0) (j : J) : ∑ k, u k j ^ 2 ≤ 1 := by
  classical
  have h := sum_sq_rest hu fun i => if i = j then 1 else 0
  have h0 : 0 ≤ ∑ i, rest u (fun i => if i = j then 1 else 0) i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [h] at h0
  simp at h0
  exact h0

/-- The score misses the loss, apart from `Σe²`, by twice the shrunken cross terms. -/
lemma loss_eq_score (w h x e : J → ℝ) (s p : ℝ) :
    loss w e x p = ∑ j, e j ^ 2 + score w h x s p - 2 * ∑ j, shrink w p j * (e j * x j - s * (1 - h j)) := by
  simp only [loss, score, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

/-- The part of the comparison with a fixed `p` that has mean zero. -/
noncomputable def fluct (w : J → ℝ) (u : q → J → ℝ) (a e : J → ℝ) (v p : ℝ) : ℝ :=
  2 * ∑ j, shrink w p j * ((a j * e j + e j ^ 2 - v) - ((∑ k, u k j * ∑ i, u k i * e i) * e j - v * ∑ k, u k j ^ 2))

/-- **In every data set**: what choosing by the score can lose to any `p`, in terms of numbers that do not depend on the choice. -/
lemma loss_le_pathwise (hu : ∀ k l, ∑ j, u k j * u l j = if k = l then 1 else 0) {w : J → ℝ} (hw : ∀ j, 0 < w j) (a e : J → ℝ) {v s : ℝ} (hv : 0 < v)
    (hs : 0 ≤ s) (hJ : 0 < Fintype.card J) {p₀ : ℝ} (h0 : 0 ≤ p₀)
    (hp₀ : ∀ p, 0 ≤ p → p ≤ 1 → ∑ j, (shrink w p j * a j) ^ 2 ≤ 9 * v * Fintype.card J → p₀ ≤ p)
    {M : ℝ} (hM : 0 ≤ M) (hMb : ∀ r : J → ℝ, (∀ i j, w i ≤ w j → r j ≤ r i) → (∀ j, 0 ≤ r j) → (∀ j, r j ≤ 1) →
      ∑ j, r j * (-(shrink w p₀ j * (a j * e j + e j ^ 2 - v))) ≤ M)
    {Mp Mn : q → ℝ} (hMp : ∀ k, ∀ r : J → ℝ, (∀ i j, w i ≤ w j → r j ≤ r i) → (∀ j, 0 ≤ r j) → (∀ j, r j ≤ 1) → ∑ j, r j * (u k j * e j) ≤ Mp k)
    (hMn : ∀ k, ∀ r : J → ℝ, (∀ i j, w i ≤ w j → r j ≤ r i) → (∀ j, 0 ≤ r j) → (∀ j, r j ≤ 1) → ∑ j, r j * (-(u k j * e j)) ≤ Mn k)
    {ph p : ℝ} (g0 : 0 ≤ ph) (g1 : ph ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hbest : ∀ p', 0 ≤ p' → p' ≤ 1 →
      score w (fun j => ∑ k, u k j ^ 2) (fun j => a j + rest u e j) s ph ≤ score w (fun j => ∑ k, u k j ^ 2) (fun j => a j + rest u e j) s p') :
    loss w e (fun j => a j + rest u e j) ph ≤ loss w e (fun j => a j + rest u e j) p + fluct w u a e v p + 2 * M
      + ∑ k, (4 * (∑ i, u k i * e i) ^ 2 + (Mp k ^ 2 + Mn k ^ 2) / 4) + 2 * |s - v| * Fintype.card J
      + 23 * ((s - v) ^ 2 * Fintype.card J / v + (∑ j, e j ^ 2 - v * Fintype.card J) ^ 2 / (v * Fintype.card J)) := by
  set N : ℝ := (Fintype.card J : ℝ) with hN
  have N0 : 0 < N := by rw [hN]; exact_mod_cast hJ
  set h : J → ℝ := fun j => ∑ k, u k j ^ 2 with hh
  set x : J → ℝ := fun j => a j + rest u e j with hx
  have h01 : ∀ j, 0 ≤ h j ∧ h j ≤ 1 := fun j => ⟨sum_nonneg fun _ _ => sq_nonneg _, lev_le_one hu j⟩
  have c0 := shrink_nonneg hw g0 g1
  have c1 := shrink_le_one hw g0 g1
  have d0 := shrink_nonneg hw hp0 hp1
  have d1 := shrink_le_one hw hp0 hp1
  have card : ∑ _j : J, (1 : ℝ) = N := by simp [hN]
  have T1 : ∀ c : J → ℝ, (∀ j, 0 ≤ c j) → (∀ j, c j ≤ 1) → 0 ≤ ∑ j, c j * (1 - h j) ∧ ∑ j, c j * (1 - h j) ≤ N := fun c c0 c1 => by
    refine ⟨sum_nonneg fun j _ => mul_nonneg (c0 j) (by linarith [(h01 j).2]), ?_⟩
    rw [← card]
    exact sum_le_sum fun j _ => by nlinarith [c0 j, c1 j, (h01 j).1, (h01 j).2]
  have Pos : 0 ≤ ∑ k, (4 * (∑ i, u k i * e i) ^ 2 + (Mp k ^ 2 + Mn k ^ 2) / 4) := sum_nonneg fun k _ => by positivity
  have Pos2 : 0 ≤ 2 * |s - v| * N := by positivity
  set X := ∑ j, e j ^ 2 with hX
  have X0 : 0 ≤ X := sum_nonneg fun _ _ => sq_nonneg _
  have flu : fluct w u a e v p = 2 * ∑ j, shrink w p j * (e j * x j - v * (1 - h j)) := by
    simp only [fluct, hx, rest]
    congr 1
    exact sum_congr rfl fun j _ => by ring
  rcases le_or_gt p₀ ph with hgood | hbad
  · -- the usual case
    obtain ⟨r, r1, r2, r3, r4⟩ := exists_ratio hw h0 hgood g1
    have A1 : -∑ j, shrink w ph j * (a j * e j + e j ^ 2 - v) ≤ M := by
      refine le_trans (le_of_eq ?_) (hMb r r2 r3 r4)
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun j _ => by rw [r1]; ring
    obtain ⟨r', r1', r2', r3', r4'⟩ := exists_ratio hw le_rfl g0 g1
    have z : ∀ j, r' j = shrink w ph j := fun j => by rw [r1']; simp [shrink]
    have A2 : ∑ j, shrink w ph j * ((∑ k, u k j * ∑ i, u k i * e i) * e j) = ∑ k, (∑ i, u k i * e i) * ∑ j, shrink w ph j * (u k j * e j) := by
      simp only [sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    have A3 : ∀ k, 2 * ((∑ i, u k i * e i) * ∑ j, shrink w ph j * (u k j * e j)) ≤ 4 * (∑ i, u k i * e i) ^ 2 + (Mp k ^ 2 + Mn k ^ 2) / 4 := fun k => by
      have b1 := hMp k r' r2' r3' r4'
      have b2 := hMn k r' r2' r3' r4'
      simp only [z, mul_neg, sum_neg_distrib] at b1 b2
      set S := ∑ j, shrink w ph j * (u k j * e j)
      have b3 : S ^ 2 ≤ Mp k ^ 2 + Mn k ^ 2 := by
        rcases le_total 0 S with hS | hS
        · nlinarith [sq_nonneg (Mn k)]
        · nlinarith [sq_nonneg (Mp k)]
      nlinarith [sq_nonneg (4 * (∑ i, u k i * e i) - S)]
    have A4 : 0 ≤ ∑ j, shrink w ph j * h j := sum_nonneg fun j _ => mul_nonneg (c0 j) (h01 j).1
    have A5 := loss_eq_score w h x e s ph
    have A6 := loss_eq_score w h x e s p
    have A7 := hbest p hp0 hp1
    have B1 := T1 _ c0 c1
    have B2 := T1 _ d0 d1
    have sp : ∀ (c : J → ℝ) (t : ℝ), ∑ j, c j * (e j * x j - t * (1 - h j)) = ∑ j, c j * (e j * x j) - t * ∑ j, c j * (1 - h j) := fun c t => by
      rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
    have A8 : ∑ j, shrink w ph j * (e j * x j) = ∑ j, shrink w ph j * (a j * e j + e j ^ 2 - v)
        - ∑ j, shrink w ph j * ((∑ k, u k j * ∑ i, u k i * e i) * e j) + v * (∑ j, shrink w ph j * (1 - h j) + ∑ j, shrink w ph j * h j) := by
      rw [← sum_sub_distrib, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by simp only [hx, rest]; ring
    have A9 := sum_le_sum fun k (_ : k ∈ univ) => A3 k
    rw [← mul_sum, ← A2] at A9
    rw [sp] at A5 A6
    rw [flu, sp]
    have C1 : (v - s) * (∑ j, shrink w p j * (1 - h j) - ∑ j, shrink w ph j * (1 - h j)) ≤ |s - v| * N := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [B1.2, B2.1], by linarith [B1.1, B2.2]⟩) (abs_nonneg _)
    have C2 : 0 ≤ 23 * ((s - v) ^ 2 * N / v + (X - v * N) ^ 2 / (v * N)) := by positivity
    linarith [mul_nonneg hv.le A4]
  · -- the noise itself or its estimate is far too large
    have E1 : ∑ j, (shrink w ph j * x j) ^ 2 ≤ 2 * s * N := by
      have k1 := hbest 1 zero_le_one le_rfl
      simp only [score, shrink_one, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero, mul_zero, sub_zero] at k1
      nlinarith [(T1 _ c0 c1).2]
    have E2 : ∑ j, rest u e j ^ 2 ≤ X := by
      rw [sum_sq_rest hu]; linarith [sum_nonneg fun k (_ : k ∈ univ) => sq_nonneg (∑ i, u k i * e i)]
    have E3 : ∑ j, (shrink w ph j * a j) ^ 2 ≤ 3 / 2 * ∑ j, (shrink w ph j * x j) ^ 2 + 3 * ∑ j, rest u e j ^ 2 := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      have k1 : a j = x j - rest u e j := by simp [hx]
      have k2 : (shrink w ph j * rest u e j) ^ 2 ≤ rest u e j ^ 2 := by
        rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (c0 j) (c1 j))
      rw [k1]
      nlinarith [sq_nonneg (shrink w ph j * x j + 2 * (shrink w ph j * rest u e j))]
    have E4 : 9 * v * N < 3 * s * N + 3 * X := by
      by_contra hc
      push Not at hc
      exact absurd (hp₀ ph g0 g1 (by linarith)) (not_le.2 hbad)
    have E5 : loss w e x ph ≤ 2 * X + 4 * s * N := by
      have : loss w e x ph ≤ 2 * X + 2 * ∑ j, (shrink w ph j * x j) ^ 2 := by
        rw [loss, hX, mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_le_sum fun j _ => by nlinarith [sq_nonneg (e j + shrink w ph j * x j)]
      linarith
    have E6 : 0 ≤ loss w e x p + fluct w u a e v p + 2 * v * N := by
      have k1 : loss w e x p + fluct w u a e v p = X + ∑ j, (shrink w p j * x j) ^ 2 - 2 * v * ∑ j, shrink w p j * (1 - h j) := by
        rw [flu, loss_eq_score w h x e v p, score]; ring
      rw [k1]
      nlinarith [(T1 _ d0 d1).2, sum_nonneg fun j (_ : j ∈ univ) => sq_nonneg (shrink w p j * x j)]
    set α := X / (v * N) - 1 with hα
    set β := s / v - 1 with hβ
    have eX : X = v * N * (1 + α) := by rw [hα]; field_simp; ring
    have es : s = v * (1 + β) := by rw [hβ]; field_simp; ring
    have E7 : 1 < α + β := by
      rw [eX, es] at E4
      have : v * N * 9 < v * N * (6 + 3 * α + 3 * β) := by nlinarith
      linarith [lt_of_mul_lt_mul_left this (by positivity)]
    have E8 : 8 + 2 * α + 4 * β ≤ 23 * (α ^ 2 + β ^ 2) := by nlinarith [sq_nonneg (α - β), sq_nonneg (23 * (β - α) - 1)]
    have E9 : 23 * ((s - v) ^ 2 * N / v + (X - v * N) ^ 2 / (v * N)) = v * N * (23 * (α ^ 2 + β ^ 2)) := by
      rw [eX, es]; field_simp; ring
    rw [E9]
    have := mul_le_mul_of_nonneg_left E8 (mul_nonneg hv.le N0.le)
    rw [eX, es] at E5
    linarith

end Reference
end Credibility.KPrice
