import Credibility.Selection.ScorePrice
/-!
# With four moments only, the price of `k` cannot fall with the best rule's own error (Finding 167)

Finding 167 bounds the price of a score-chosen `k` by a constant times `√J` cohorts' noise. For light tails Kneip (1994) has the square root of the best rule's own total error, plus
a constant. `exists_log_price`: with a bound on the kurtosis alone that is false. Every cohort lies at the tariff, so the best `k` loses nothing; the noise variance is known and
`Var e² ≤ 2`, as for normal noise; yet the score-chosen `k` loses at least `K/32` cohorts' noise on average, where `4^K = 3J + 1`: it grows like `log J`.
Blocks of 1, 4, 16, … cohorts, each block of much smaller volume than the one before; in block `b` a cohort has `e² = 8·4^b` with probability `2/(8·4^b)²`. One such claim is large
enough for the score to believe its whole block and all heavier ones, and every block adds the same amount to the mean.
-/

open Finset MeasureTheory ProbabilityTheory

namespace Credibility.KPrice

/-- The part of a squared noise that is above one: the rare claims. -/
noncomputable def big (x : ℝ) : ℝ := if 1 < x then x else 0

lemma big_nonneg (x : ℝ) : 0 ≤ big x := by unfold big; split_ifs <;> linarith

lemma big_le {x : ℝ} (h : 0 ≤ x) : big x ≤ x := by unfold big; split_ifs <;> linarith

/-- **Data set by data set**: cohorts at the tariff, `E j` their squared noise. If some `p₁` has a score lower than the tariff's (`p = 0`) by 5/8 of the rare claims, then the
rule with the smallest score loses at least 1/8 of them. -/
lemma big_le_loss {J : Type*} [Fintype J] {w E : J → ℝ} (hw : ∀ j, 0 < w j) (hE : ∀ j, 0 ≤ E j) {p p₁ : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (hb : ∑ j, shrink w p j ^ 2 * E j - 2 * ∑ j, shrink w p j ≤ ∑ j, shrink w p₁ j ^ 2 * E j - 2 * ∑ j, shrink w p₁ j)
    (h : ∑ j, shrink w p₁ j ^ 2 * E j - 2 * ∑ j, shrink w p₁ j ≤ ∑ j, E j - 2 * Fintype.card J - 5 / 8 * ∑ j, big (E j)) :
    1 / 8 * ∑ j, big (E j) ≤ ∑ j, (1 - shrink w p j) ^ 2 * E j := by
  have k : ∀ j, E j - 2 - (1 - shrink w p j) ^ 2 * E j - 1 / 2 * big (E j) ≤ shrink w p j ^ 2 * E j - 2 * shrink w p j := fun j => by
    have c1 := shrink_le_one hw h0 h1 j
    set c := shrink w p j
    unfold big
    split_ifs with g
    · nlinarith [mul_nonneg (hE j) (sq_nonneg (2 * (1 - c) - 1))]
    · have : c * E j ≤ 1 := (mul_le_of_le_one_left (hE j) c1).trans (not_lt.1 g)
      nlinarith [mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 this)]
  have := sum_le_sum fun j (_ : j ∈ univ) => k j
  simp only [sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at this
  linarith

/-! ### The portfolio -/

/-- `K` blocks, block `b` with `4^b` cohorts. -/
abbrev Blocks (K : ℕ) : Type := Σ b : Fin K, Fin (4 ^ (b : ℕ))

lemma geom4 (n : ℕ) : 3 * ∑ i ∈ range n, (4 : ℝ) ^ i + 1 = 4 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, pow_succ]; linarith

lemma sum_blocks {K : ℕ} (f : ℕ → ℝ) : ∑ j : Blocks K, f j.1 = ∑ b ∈ range K, 4 ^ b * f b := by
  rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range (fun b => 4 ^ b * f b)]
  simp

lemma card_blocks (K : ℕ) : 3 * (Fintype.card (Blocks K) : ℝ) + 1 = 4 ^ K := by
  have := sum_blocks (K := K) fun _ => 1
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at this
  rw [this, geom4]

/-- Volumes: each block `R²` times smaller than the one before, `R = 4^(K+2)`. -/
noncomputable def blockVol (K : ℕ) (j : Blocks K) : ℝ := 1 / ((4 : ℝ) ^ (K + 2)) ^ (2 * (j.1 : ℕ))

lemma blockVol_pos (K : ℕ) (j : Blocks K) : 0 < blockVol K j := by unfold blockVol; positivity

/-- The square of the rare claim in block `b`. -/
noncomputable def rareSq {K : ℕ} (j : Blocks K) : ℝ := 8 * 4 ^ (j.1 : ℕ)

lemma le_rareSq {K : ℕ} (j : Blocks K) : 8 ≤ rareSq j := by
  have : (1 : ℝ) ≤ 4 ^ (j.1 : ℕ) := one_le_pow₀ (by norm_num)
  unfold rareSq; linarith

/-- A `k` between two blocks: heavier cohorts are almost believed, lighter ones hardly at all. -/
lemma exists_cut {K : ℕ} (b : Fin K) : ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ ∀ j : Blocks K,
    0 ≤ shrink (blockVol K) p j ∧ (j.1 ≤ b → shrink (blockVol K) p j ≤ 1 / 4 ^ (K + 2)) ∧ (b < j.1 → 1 - 1 / 4 ^ (K + 2) ≤ shrink (blockVol K) p j) := by
  set R : ℝ := 4 ^ (K + 2) with hR
  have R1 : 1 ≤ R := one_le_pow₀ (by norm_num)
  have R0 : 0 < R := by linarith
  set θ : ℝ := R ^ (2 * (b : ℕ) + 1) with hθ
  have θ0 : 0 < θ := by positivity
  have p0 : 0 ≤ θ / (1 + θ) := by positivity
  have p1 : θ / (1 + θ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  refine ⟨θ / (1 + θ), p0, p1, fun j => ?_⟩
  have w0 := blockVol_pos K j
  have e : shrink (blockVol K) (θ / (1 + θ)) j = 1 / (1 + θ * blockVol K j) := by
    unfold shrink
    have : 1 - θ / (1 + θ) = 1 / (1 + θ) := by field_simp; ring
    rw [this]; field_simp
  refine ⟨shrink_nonneg (blockVol_pos K) p0 p1 j, fun h => ?_, fun h => ?_⟩
  · rw [e]
    refine one_div_le_one_div_of_le R0 ?_
    have : R ≤ θ * blockVol K j := by
      rw [blockVol, ← hR, mul_one_div, le_div_iff₀ (by positivity), ← pow_succ']
      exact pow_le_pow_right₀ R1 (by have : (j.1 : ℕ) ≤ b := h; omega)
    linarith
  · have : θ * blockVol K j ≤ 1 / R := by
      rw [blockVol, ← hR, mul_one_div, div_le_div_iff₀ (by positivity) R0, one_mul, ← pow_succ]
      exact pow_le_pow_right₀ R1 (by have : (b : ℕ) < j.1 := h; omega)
    rw [e, le_div_iff₀ (by positivity)]
    have : 0 ≤ 1 / R := by positivity
    nlinarith [mul_pos θ0 w0]

/-- After a rare claim some `k` has a score lower than the tariff's by 5/8 of the rare claims. -/
lemma exists_score_drop {K : ℕ} {E : Blocks K → ℝ} (hE : ∀ j, 0 ≤ E j) (hr : ∀ j, 1 < E j → E j = rareSq j) : ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧
    ∑ j, shrink (blockVol K) p j ^ 2 * E j - 2 * ∑ j, shrink (blockVol K) p j ≤ ∑ j, E j - 2 * Fintype.card (Blocks K) - 5 / 8 * ∑ j, big (E j) := by
  classical
  by_cases hn : ∃ j, 1 < E j
  swap
  · push Not at hn
    refine ⟨0, le_rfl, zero_le_one, ?_⟩
    simp [shrink, big, fun j => not_lt.2 (hn j)]
  obtain ⟨j₁, hj₁⟩ := hn
  obtain ⟨m, hm, hmax⟩ := exists_max_image (univ.filter fun j => 1 < E j) (fun j => j.1) ⟨j₁, by simpa using hj₁⟩
  simp only [mem_filter, mem_univ, true_and] at hm hmax
  obtain ⟨p, p0, p1, hp⟩ := exists_cut m.1
  refine ⟨p, p0, p1, ?_⟩
  set ε : ℝ := 1 / 4 ^ (K + 2) with hε
  have ε0 : 0 < ε := by positivity
  have εK : ε * 4 ^ K = 1 / 16 := by rw [hε, pow_add]; field_simp; norm_num
  have ε1 : ε ≤ 1 / 16 := by
    have : (1 : ℝ) ≤ 4 ^ K := one_le_pow₀ (by norm_num)
    nlinarith
  have k : ∀ j : Blocks K, shrink (blockVol K) p j ^ 2 * E j - 2 * shrink (blockVol K) p j
      ≤ E j - 2 - (1 - 1 / 256) * big (E j) + 2 * (if (j.1 : ℕ) ≤ m.1 then 1 else 0) + 2 * ε := fun j => by
    obtain ⟨c0, ch, cl⟩ := hp j
    set c := shrink (blockVol K) p j
    have c1 : c ≤ 1 := shrink_le_one (blockVol_pos K) p0 p1 j
    by_cases h : j.1 ≤ m.1
    · have h' : (j.1 : ℕ) ≤ m.1 := h
      rw [ite_eq_left h']
      have q1 : c ^ 2 ≤ 1 / 256 := by have := (ch h).trans ε1; nlinarith
      nlinarith [mul_le_mul_of_nonneg_right q1 (hE j), big_le (hE j)]
    · have h' : ¬ (j.1 : ℕ) ≤ m.1 := h
      rw [ite_eq_right h']
      have g : big (E j) = 0 := ite_eq_right fun g => h (hmax j g)
      rw [g]
      have := cl (not_le.1 h)
      nlinarith [mul_le_mul_of_nonneg_right (pow_le_one₀ (n := 2) c0 c1) (hE j)]
  have hs := sum_le_sum fun j (_ : j ∈ univ) => k j
  have cnt : 3 * ∑ j : Blocks K, (if (j.1 : ℕ) ≤ m.1 then (1 : ℝ) else 0) ≤ 4 * 4 ^ (m.1 : ℕ) := by
    rw [sum_blocks fun b => if b ≤ (m.1 : ℕ) then (1 : ℝ) else 0]
    have : ∑ b ∈ range K, (4 : ℝ) ^ b * (if b ≤ (m.1 : ℕ) then 1 else 0) ≤ ∑ b ∈ range (m.1 + 1), 4 ^ b := by
      simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun b hb => by simp at hb ⊢; omega) fun _ _ _ => by positivity
    have g := geom4 (m.1 + 1)
    rw [pow_succ] at g; linarith
  have Q : 8 * 4 ^ (m.1 : ℕ) ≤ ∑ j, big (E j) := by
    refine le_trans (le_of_eq ?_) (single_le_sum (f := fun j => big (E j)) (fun j _ => big_nonneg _) (mem_univ m))
    simp only [big, ite_eq_left hm]; exact (hr m hm).symm
  have one : (1 : ℝ) ≤ 4 ^ (m.1 : ℕ) := one_le_pow₀ (by norm_num)
  have cd : ε * Fintype.card (Blocks K) ≤ 1 / 48 := by nlinarith [card_blocks K]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at hs
  nlinarith

/-! ### The noise -/

/-- Chances of `√t`, `−√t`, `1`, `−1`, `0`. -/
noncomputable def rareProb (t : ℝ) : Fin 5 → ℝ := ![1 / t ^ 2, 1 / t ^ 2, (1 - 2 / t) / 2, (1 - 2 / t) / 2, 2 / t - 2 / t ^ 2]

/-- The noise in own units. -/
noncomputable def rareVal (t : ℝ) : Fin 5 → ℝ := ![√t, -√t, 1, -1, 0]

/-- A rare claim of square `t` with probability `2/t²`, else a square of at most one. -/
noncomputable def rare (t : ℝ) : Measure (Fin 5) := ∑ i, ENNReal.ofReal (rareProb t i) • Measure.dirac i

variable {t : ℝ}

lemma rareProb_nonneg (ht : 8 ≤ t) (i : Fin 5) : 0 ≤ rareProb t i := by
  have t0 : 0 < t := by linarith
  have h1 : 2 / t ≤ 1 := by rw [div_le_one t0]; linarith
  have h2 : 2 / t ^ 2 ≤ 2 / t := div_le_div_of_nonneg_left (by norm_num) t0 (by nlinarith)
  fin_cases i <;> simp [rareProb] <;> first | positivity | linarith

lemma isProbabilityMeasure_rare (ht : 8 ≤ t) : IsProbabilityMeasure (rare t) := by
  constructor
  simp only [rare, FunLike.coe_sum, Finset.sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => rareProb_nonneg ht i, ← ENNReal.ofReal_one]
  congr 1
  simp [Fin.sum_univ_five, rareProb]; ring

lemma integral_rare (ht : 8 ≤ t) (f : Fin 5 → ℝ) : ∫ i, f i ∂rare t = ∑ i, rareProb t i * f i := by
  rw [rare, integral_finsetSum_measure fun i _ => (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal (rareProb_nonneg ht _)]

lemma rare_moments (ht : 8 ≤ t) : ∫ i, rareVal t i ∂rare t = 0 ∧ ∫ i, rareVal t i ^ 2 ∂rare t = 1 ∧ ∫ i, (rareVal t i ^ 2 - 1) ^ 2 ∂rare t ≤ 2 ∧
    ∫ i, big (rareVal t i ^ 2) ∂rare t = 2 / t := by
  have t0 : 0 < t := by linarith
  have s : √t ^ 2 = t := Real.sq_sqrt t0.le
  have t1 : 1 < t := by linarith
  simp only [integral_rare ht]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_five, rareProb, rareVal]
  · simp [Fin.sum_univ_five, rareProb, rareVal, s]; field_simp; ring
  · have : ∑ i, rareProb t i * (rareVal t i ^ 2 - 1) ^ 2 = 2 - 2 / t := by
      simp [Fin.sum_univ_five, rareProb, rareVal, s]; field_simp; ring
    rw [this]; have : 0 < 2 / t := by positivity
    linarith
  · have b1 : big (√t ^ 2) = t := by rw [s]; exact ite_eq_left t1
    have b2 : big ((-√t) ^ 2) = t := by rw [neg_sq, b1]
    simp only [Fin.sum_univ_five, rareProb, rareVal, Matrix.cons_val, b1, b2]
    simp [big]; field_simp; ring

lemma rareVal_sq (ht : 8 ≤ t) (i : Fin 5) (h : 1 < rareVal t i ^ 2) : rareVal t i ^ 2 = t := by
  have s : √t ^ 2 = t := Real.sq_sqrt (by linarith)
  fin_cases i <;> simp [rareVal, s] at h ⊢
  norm_num at h

/-- **With four moments only, the price of a score-chosen `k` is at least of order `log J` even when the best `k` loses nothing.** For every number of blocks `K` there are
`J = (4^K − 1)/3` cohorts, volumes `w` and independent noise with mean zero, variance `1/w j` and `Var(w ε²) ≤ 2` (its value for normal noise), such that for every tariff `m`, all
levels being at it: relying on the tariff alone (`p = 0`) has no error at all, a rule with the smallest unbiased score exists, and **every** such rule has mean total error at
least `K/32` cohorts' noise. The variance is known. So no bound `C₁·√(best rule's error) + C₂` with constants set by the kurtosis can hold. -/
theorem exists_log_price (K : ℕ) : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (w : Blocks K → ℝ) (ε : Blocks K → Ω → ℝ),
    3 * Fintype.card (Blocks K) + 1 = 4 ^ K ∧ (∀ j, 0 < w j) ∧ iIndepFun ε P ∧ (∀ j, MemLp (ε j) 4 P) ∧ (∀ j, ∫ ω, ε j ω ∂P = 0) ∧
    (∀ j, ∫ ω, ε j ω ^ 2 ∂P = 1 / w j) ∧ (∀ j, ∫ ω, (w j * ε j ω ^ 2 - 1) ^ 2 ∂P ≤ 2) ∧
    ∀ m : Blocks K → ℝ,
      let tot : ℝ → Ω → ℝ := fun p ω => ∑ j, w j * (m j + ε j ω - shrink w p j * (m j + ε j ω - m j) - m j) ^ 2
      let sc : ℝ → Ω → ℝ := fun p ω => ∑ j, w j * (shrink w p j * (m j + ε j ω - m j)) ^ 2 - 2 * ∑ j, shrink w p j
      let IsBest : (Ω → ℝ) → Prop := fun ph => (∀ ω, 0 ≤ ph ω ∧ ph ω ≤ 1) ∧ ∀ ω p, 0 ≤ p → p ≤ 1 → sc (ph ω) ω ≤ sc p ω
      (∀ ω, tot 0 ω = 0) ∧ (∃ ph, Measurable ph ∧ IsBest ph) ∧
        ∀ ph, IsBest ph → Integrable (fun ω => tot (ph ω) ω) P ∧ (K : ℝ) / 32 ≤ ∫ ω, tot (ph ω) ω ∂P := by
  have hp := fun j : Blocks K => isProbabilityMeasure_rare (le_rareSq j)
  let P : Measure (Blocks K → Fin 5) := Measure.pi fun j => rare (rareSq j)
  have w0 := blockVol_pos K
  let e : Blocks K → (Blocks K → Fin 5) → ℝ := fun j ω => rareVal (rareSq j) (ω j)
  have cv : ∀ j (f : Fin 5 → ℝ), ∫ ω, f (ω j) ∂P = ∫ i, f i ∂rare (rareSq j) := fun j f =>
    integral_comp_eval (μ := fun j => rare (rareSq j)) (i := j) (f := f) .of_discrete
  have sq' : ∀ j ω, blockVol K j * (e j ω / √(blockVol K j)) ^ 2 = e j ω ^ 2 := fun j ω => by
    rw [div_pow, Real.sq_sqrt (w0 j).le, mul_div_cancel₀ _ (w0 j).ne']
  refine ⟨Blocks K → Fin 5, inferInstance, P, inferInstance, blockVol K, fun j ω => e j ω / √(blockVol K j), ?_, w0, ?_, fun j => .of_discrete, fun j => ?_,
    fun j => ?_, fun j => ?_, fun m => ?_⟩
  · exact_mod_cast card_blocks K
  · exact iIndepFun_pi (X := fun j i => rareVal (rareSq j) i / √(blockVol K j)) fun j => Measurable.of_discrete.aemeasurable
  · rw [integral_div, cv j (rareVal (rareSq j)), (rare_moments (le_rareSq j)).1, zero_div]
  · simp only [div_pow, Real.sq_sqrt (w0 j).le]
    rw [integral_div, cv j (fun i => rareVal (rareSq j) i ^ 2), (rare_moments (le_rareSq j)).2.1]
  · simp only [sq']
    rw [cv j (fun i => (rareVal (rareSq j) i ^ 2 - 1) ^ 2)]
    exact (rare_moments (le_rareSq j)).2.2.1
  intro tot sc IsBest
  have ht : ∀ p ω, tot p ω = ∑ j, (1 - shrink (blockVol K) p j) ^ 2 * e j ω ^ 2 := fun p ω => sum_congr rfl fun j _ => by
    rw [← sq']; ring
  have hs : ∀ p ω, sc p ω = ∑ j, shrink (blockVol K) p j ^ 2 * e j ω ^ 2 - 2 * ∑ j, shrink (blockVol K) p j := fun p ω => by
    simp only [sc]; congr 1; exact sum_congr rfl fun j _ => by rw [← sq']; ring
  refine ⟨fun ω => by rw [ht]; simp [shrink], ?_, fun ph hph => ⟨.of_finite, ?_⟩⟩
  · have ex : ∀ ω, ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ ∀ p', 0 ≤ p' → p' ≤ 1 → sc p ω ≤ sc p' ω := fun ω => by
      have c : ContinuousOn (fun p => sc p ω) (Set.Icc 0 1) := by
        simp only [hs]
        exact (continuousOn_finsetSum _ fun j _ => ((continuousOn_shrink w0 j).pow 2).mul continuousOn_const).sub
          (continuousOn_const.mul (continuousOn_finsetSum _ fun j _ => continuousOn_shrink w0 j))
      obtain ⟨p, hp, h⟩ := isCompact_Icc.exists_isMinOn ⟨0, by simp⟩ c
      exact ⟨p, hp.1, hp.2, fun p' h0 h1 => h ⟨h0, h1⟩⟩
    choose ph h0 h1 h2 using ex
    exact ⟨ph, .of_discrete, fun ω => ⟨h0 ω, h1 ω⟩, h2⟩
  · have path : ∀ ω, 1 / 8 * ∑ j, big (e j ω ^ 2) ≤ tot (ph ω) ω := fun ω => by
      obtain ⟨p₁, a0, a1, a2⟩ := exists_score_drop (E := fun j => e j ω ^ 2) (fun j => sq_nonneg _) fun j h => rareVal_sq (le_rareSq j) _ h
      rw [ht]
      refine big_le_loss w0 (fun j => sq_nonneg _) (hph.1 ω).1 (hph.1 ω).2 ?_ a2
      have := hph.2 ω p₁ a0 a1
      rwa [hs, hs] at this
    refine le_trans (le_of_eq ?_) (integral_mono (μ := P) .of_finite .of_finite path)
    rw [integral_const_mul, integral_finsetSum _ fun j _ => .of_finite]
    have : ∀ j : Blocks K, ∫ ω, big (e j ω ^ 2) ∂P = 1 / (4 * 4 ^ (j.1 : ℕ)) := fun j => by
      rw [cv j (fun i => big (rareVal (rareSq j) i ^ 2)), (rare_moments (le_rareSq j)).2.2.2, rareSq]; field_simp; norm_num
    simp only [this]
    rw [sum_blocks fun b => 1 / (4 * 4 ^ b)]
    have : ∀ b ∈ range K, (4 : ℝ) ^ b * (1 / (4 * 4 ^ b)) = 1 / 4 := fun b _ => by field_simp
    rw [sum_congr rfl this]; simp; ring

end Credibility.KPrice
