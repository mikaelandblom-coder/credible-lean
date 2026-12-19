import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Mean-square against sample variance of a series with zeros

Field-neutral, stated as it would be in Mathlib: nothing here mentions credibility.

* `Finset.card_mul_sum_sq_sub_sq_sum`: Lagrange's identity,
  `|s| Σ f² − (Σ f)² = ½ Σᵢ Σₗ (fᵢ − fₗ)²`.
* `Fin.sq_mean_div_sampleVar_le`: if exactly `k` of `x₁, …, xₙ` are nonzero, `1 ≤ k < n`, then
  `n x̄² / s² ≤ k (n − 1) / (n − k)` (mean `x̄`, sample variance `s²` with divisor `n − 1`).
  Nonnegativity of the `xᵢ` is not needed.
* `Fin.sq_mean_div_sampleVar_eq_iff`: equality holds iff all nonzero values are equal.
-/

namespace Finset

/-- **Lagrange's identity** (Cauchy–Schwarz with its remainder). -/
theorem card_mul_sum_sq_sub_sq_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 - (∑ i ∈ s, f i) ^ 2
      = (1 / 2) * ∑ i ∈ s, ∑ l ∈ s, (f i - f l) ^ 2 := by
  have e : ∑ i ∈ s, ∑ l ∈ s, (f i - f l) ^ 2
      = 2 * ((s.card : ℝ) * ∑ i ∈ s, f i ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    have h : ∀ i l, (f i - f l) ^ 2 = f i ^ 2 + f l ^ 2 - 2 * (f i * f l) := fun i l => by ring
    simp only [h, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
      ← sum_mul]
    rw [sq, sum_mul_sum]
    ring
  linarith

end Finset

namespace Fin

variable {n : ℕ} (x : Fin n → ℝ)

private lemma sums_on_support :
    ∑ i, x i = ∑ i ∈ Finset.univ.filter (fun i => x i ≠ 0), x i
    ∧ ∑ i, x i ^ 2 = ∑ i ∈ Finset.univ.filter (fun i => x i ≠ 0), x i ^ 2 := by
  constructor
  · rw [Finset.sum_filter_ne_zero]
  · rw [Finset.sum_filter_of_ne]
    intro i _ h h0
    exact h (by simp [h0])

/-- With `A = Σ x`, `B = Σ x²` and `k` nonzero values, `k B − A²` is half the sum of squared
differences over the support. -/
private lemma lagrange_support :
    ((Finset.univ.filter (fun i => x i ≠ 0)).card : ℝ) * ∑ i, x i ^ 2 - (∑ i, x i) ^ 2
      = (1 / 2) * ∑ i ∈ Finset.univ.filter (fun i => x i ≠ 0),
          ∑ l ∈ Finset.univ.filter (fun i => x i ≠ 0), (x i - x l) ^ 2 := by
  rw [(sums_on_support x).1, (sums_on_support x).2]
  exact Finset.card_mul_sum_sq_sub_sq_sum _ x

/-- The sample variance `s²` (divisor `n − 1`) times `n − 1`, times `n`, is `n B − A²`. -/
private lemma n_sub_one_mul_var (hn : 1 < n) :
    (n : ℝ) * (∑ i, (x i - (∑ j, x j) / n) ^ 2) = n * ∑ i, x i ^ 2 - (∑ i, x i) ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have : ∀ i, (x i - (∑ j, x j) / n) ^ 2
      = x i ^ 2 - 2 * ((∑ j, x j) / n) * x i + ((∑ j, x j) / n) ^ 2 := fun i => by ring
  simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  field_simp
  ring

/-- Cross-multiplied form of the ratio: with `A = Σ x`, `B = Σ x²`, `D = Σ (x − x̄)²`,
`n x̄² / (D/(n−1)) = (n−1) A² / (n D)`, and `n D = n B − A² > 0`. -/
private lemma ratio_eq {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    (hk : (Finset.univ.filter (fun i => x i ≠ 0)).card = k) :
    0 < (n : ℝ) * (∑ i, (x i - (∑ j, x j) / n) ^ 2) ∧
    (n : ℝ) * ((∑ i, x i) / n) ^ 2 / ((∑ i, (x i - (∑ j, x j) / n) ^ 2) / ((n : ℝ) - 1))
      = ((n : ℝ) - 1) * (∑ i, x i) ^ 2 / ((n : ℝ) * (∑ i, (x i - (∑ j, x j) / n) ^ 2)) := by
  have hn : 1 < n := lt_of_le_of_lt hk1 hkn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hL := lagrange_support x
  rw [hk] at hL
  have hS : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i => x i ≠ 0),
      ∑ l ∈ Finset.univ.filter (fun i => x i ≠ 0), (x i - x l) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => sq_nonneg _
  have hB : 0 < ∑ i, x i ^ 2 := by
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra h
      push Not at h
      have : (Finset.univ.filter (fun i => x i ≠ 0)) = ∅ := by simp [h]
      rw [this] at hk
      simp at hk
      omega
    exact lt_of_lt_of_le (by positivity)
      (Finset.single_le_sum (f := fun i => x i ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  have hkn' : (k : ℝ) < n := by exact_mod_cast hkn
  have hnD := n_sub_one_mul_var x hn
  have hpos : 0 < (n : ℝ) * (∑ i, (x i - (∑ j, x j) / n) ^ 2) := by
    rw [hnD]; nlinarith
  refine ⟨hpos, ?_⟩
  have hD : (∑ i, (x i - (∑ j, x j) / n) ^ 2) ≠ 0 := by
    intro h; rw [h] at hpos; simp at hpos
  have hn1' : (n : ℝ) - 1 ≠ 0 := by linarith
  field_simp

theorem sq_mean_div_sampleVar_le {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    (hk : (Finset.univ.filter (fun i => x i ≠ 0)).card = k) :
    (n : ℝ) * ((∑ i, x i) / n) ^ 2 / ((∑ i, (x i - (∑ j, x j) / n) ^ 2) / ((n : ℝ) - 1))
      ≤ k * ((n : ℝ) - 1) / ((n : ℝ) - k) := by
  obtain ⟨hpos, h⟩ := ratio_eq x hk1 hkn hk
  rw [h]
  have hn : 1 < n := lt_of_le_of_lt hk1 hkn
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hkn' : (k : ℝ) < n := by exact_mod_cast hkn
  have hL := lagrange_support x
  rw [hk] at hL
  have hS : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i => x i ≠ 0),
      ∑ l ∈ Finset.univ.filter (fun i => x i ≠ 0), (x i - x l) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => sq_nonneg _
  have hnD := n_sub_one_mul_var x hn
  rw [div_le_div_iff₀ hpos (by linarith)]
  rw [hnD]
  have : 0 ≤ ((n : ℝ) - 1) * (k * ∑ i, x i ^ 2 - (∑ i, x i) ^ 2) := by
    apply mul_nonneg (by linarith); linarith
  nlinarith

theorem sq_mean_div_sampleVar_eq_iff {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    (hk : (Finset.univ.filter (fun i => x i ≠ 0)).card = k) :
    (n : ℝ) * ((∑ i, x i) / n) ^ 2 / ((∑ i, (x i - (∑ j, x j) / n) ^ 2) / ((n : ℝ) - 1))
      = k * ((n : ℝ) - 1) / ((n : ℝ) - k) ↔ ∀ i j, x i ≠ 0 → x j ≠ 0 → x i = x j := by
  obtain ⟨hpos, h⟩ := ratio_eq x hk1 hkn hk
  rw [h]
  have hn : 1 < n := lt_of_le_of_lt hk1 hkn
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hkn' : (k : ℝ) < n := by exact_mod_cast hkn
  have hL := lagrange_support x
  rw [hk] at hL
  have hnD := n_sub_one_mul_var x hn
  rw [div_eq_div_iff hpos.ne' (by linarith), hnD]
  have key : (∑ i, x i) ^ 2 = k * ∑ i, x i ^ 2 ↔ ∀ i j, x i ≠ 0 → x j ≠ 0 → x i = x j := by
    have hz : ∑ i ∈ Finset.univ.filter (fun i => x i ≠ 0),
        ∑ l ∈ Finset.univ.filter (fun i => x i ≠ 0), (x i - x l) ^ 2 = 0
        ↔ ∀ i j, x i ≠ 0 → x j ≠ 0 → x i = x j := by
      rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun l _ => sq_nonneg _]
      constructor
      · intro H i j hi hj
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => sq_nonneg (x i - x l))).1
          (H i (by simpa using hi)) j (by simpa using hj)
        nlinarith [sq_nonneg (x i - x j)]
      · intro H i hi
        refine Finset.sum_eq_zero fun l hl => ?_
        have := H i l (by simpa using hi) (by simpa using hl)
        simp [this]
    rw [← hz]
    constructor <;> intro H <;> linarith
  rw [← key]
  constructor
  · intro H
    have : ((n : ℝ) - k) * (n * ((n : ℝ) - 1) * 0 + 0) = 0 := by ring
    have h3 : ((n : ℝ) - 1) * ((∑ i, x i) ^ 2 * ((n : ℝ) - k) - k * (n * ∑ i, x i ^ 2 - (∑ i, x i) ^ 2)) = 0 := by
      linarith
    rcases mul_eq_zero.1 h3 with h4 | h4
    · linarith
    · have : (n : ℝ) * ((∑ i, x i) ^ 2 - k * ∑ i, x i ^ 2) = 0 := by linarith
      rcases mul_eq_zero.1 this with h5 | h5
      · linarith
      · linarith
  · intro H
    rw [H]
    ring

end Fin
