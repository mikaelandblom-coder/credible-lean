import Credibility.Core.MeansSuffice
/-!
# Effective volume [B]

Book, `book/chapters/ch05.tex`, Corollary `cor:effective` (b), (c). The noise of a year has the
variance `σ²/w + σ₀²`: volume does not remove the second part. With `w₀ = σ²/σ₀²` the *effective
volume* `effVol w₀ w = ww₀/(w + w₀)` gives the same variance as `σ²` divided by it
(`div_effVol`), and it is smaller than `w` and than `w₀` (`effVol_lt_self`, `effVol_lt_w0`). So a
cohort with `T` years has a factor below `Tw₀/(Tw₀ + κ) = τ²/(τ² + σ₀²/T)`
(`factor_effVol_lt_ceiling`, `ceiling_eq`). With total volume `W = Σ_t w_t` the effective volume is
at most `Ww₀/(W/T + w₀)`, with equality iff all years are equal (`sum_effVol_le`); the bound
increases with `T` and tends to `W` (`strictMonoOn_effVolBound`, `tendsto_effVolBound`).
-/

open Finset Filter Matrix Topology

namespace Credibility
namespace Core

/-- The effective volume `ww₀/(w + w₀)`. -/
noncomputable def effVol (w0 w : ℝ) : ℝ := w * w0 / (w + w0)

lemma effVol_pos {w0 w : ℝ} (h0 : 0 < w0) (hw : 0 < w) : 0 < effVol w0 w :=
  div_pos (mul_pos hw h0) (add_pos hw h0)

/-- **Effective volume** (book, `cor:effective` (b)): with `w₀ = σ²/σ₀²`,
`σ²/w^e = σ²/w + σ₀²`. -/
theorem div_effVol {σ2 s0 w : ℝ} (hσ : 0 < σ2) (hs : 0 < s0) (hw : 0 < w) :
    σ2 / effVol (σ2 / s0) w = σ2 / w + s0 := by
  have h : 0 < w + σ2 / s0 := add_pos hw (div_pos hσ hs)
  have h' : 0 < w * s0 + σ2 := by positivity
  unfold effVol
  field_simp
  ring

theorem effVol_lt_self {w0 w : ℝ} (h0 : 0 < w0) (hw : 0 < w) : effVol w0 w < w := by
  rw [effVol, div_lt_iff₀ (add_pos hw h0)]
  nlinarith [mul_pos hw hw]

theorem effVol_lt_w0 {w0 w : ℝ} (h0 : 0 < w0) (hw : 0 < w) : effVol w0 w < w0 := by
  rw [effVol, div_lt_iff₀ (add_pos hw h0)]
  nlinarith [mul_pos h0 h0]

/-- The ceiling in the two forms of `eq:ceiling`: with `w₀ = σ²/σ₀²` and `κ = σ²/τ²`,
`Tw₀/(Tw₀ + κ) = τ²/(τ² + σ₀²/T)`. -/
theorem ceiling_eq {σ2 s0 τ2 t : ℝ} (hσ : 0 < σ2) (hs : 0 < s0) (hτ : 0 < τ2) (ht : 0 < t) :
    t * (σ2 / s0) / (t * (σ2 / s0) + σ2 / τ2) = τ2 / (τ2 + s0 / t) := by
  have h1 : 0 < t * τ2 + s0 := by positivity
  have h2 : 0 < τ2 * t + s0 := by positivity
  field_simp

/-- **Noise that volume does not remove is a change of volumes**: the cells with noise variances
`σ²/w_jt + σ₀²` have the covariance matrix `cellsCov` of the effective volumes. So the volume-weighted
means of `Core/MeansSuffice.lean`, weighted by effective volumes, are enough here too. -/
theorem cellsCov_effVol {J : Type*} [DecidableEq J] {T : J → Type*} [∀ j, DecidableEq (T j)]
    (L : Matrix J J ℝ)
    {σ2 s0 : ℝ} (hσ : 0 < σ2) (hs : 0 < s0) {w : (Σ j, T j) → ℝ} (hw : ∀ p, 0 < w p) :
    cellsCov L σ2 (fun p => effVol (σ2 / s0) (w p))
      = L.submatrix Sigma.fst Sigma.fst + diagonal fun p => σ2 / w p + s0 := by
  unfold cellsCov
  exact congrArg (fun f => L.submatrix Sigma.fst Sigma.fst + diagonal f)
    (funext fun p => div_effVol hσ hs (hw p))

/-- **A ceiling on the factor** (book, `cor:effective` (b)): however large the years, the factor of
a cohort with `T` years is below `Tw₀/(Tw₀ + κ)`. -/
theorem factor_effVol_lt_ceiling {ι : Type*} [Fintype ι] [Nonempty ι] {w0 κ : ℝ} (h0 : 0 < w0)
    (hκ : 0 < κ) {w : ι → ℝ} (hw : ∀ t, 0 < w t) :
    (∑ t, effVol w0 (w t)) / (∑ t, effVol w0 (w t) + κ)
      < Fintype.card ι * w0 / (Fintype.card ι * w0 + κ) := by
  have hE : 0 < ∑ t, effVol w0 (w t) := sum_pos (fun t _ => effVol_pos h0 (hw t)) univ_nonempty
  have hlt : ∑ t, effVol w0 (w t) < Fintype.card ι * w0 := by
    have h := sum_lt_sum_of_nonempty (s := (univ : Finset ι)) univ_nonempty
      (fun t _ => effVol_lt_w0 h0 (hw t))
    simpa using h
  have hT : 0 < (Fintype.card ι : ℝ) * w0 := hE.trans hlt
  rw [div_lt_div_iff₀ (add_pos hE hκ) (add_pos hT hκ)]
  nlinarith [mul_lt_mul_of_pos_right hlt hκ]

/-- **Even years are best** (book, `cor:effective` (c)): a cohort with `T` years and total volume
`W` has effective volume at most `Ww₀/(W/T + w₀)`, with equality iff all its years have the same
volume. -/
theorem sum_effVol_le {ι : Type*} [Fintype ι] [Nonempty ι] {w0 : ℝ} (h0 : 0 < w0) {w : ι → ℝ}
    (hw : ∀ t, 0 < w t) :
    ∑ t, effVol w0 (w t)
        ≤ (∑ t, w t) * w0 / ((∑ t, w t) / Fintype.card ι + w0)
      ∧ (∑ t, effVol w0 (w t) = (∑ t, w t) * w0 / ((∑ t, w t) / Fintype.card ι + w0)
        ↔ ∀ t s, w t = w s) := by
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  set W := ∑ t, w t with hW
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  have hW0 : 0 < W := sum_pos (fun t _ => hw t) univ_nonempty
  set m := W / n + w0 with hm
  have hm0 : 0 < m := add_pos (div_pos hW0 hn0) h0
  have hy : ∀ t, 0 < w t + w0 := fun t => add_pos (hw t) h0
  -- the gap is `w₀² Σ_t (y_t - m)²/(y_t m²)` with `y_t = w_t + w₀` and `m` their mean
  have hsum : ∑ t, (w t + w0) = n * m := by
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← hW, ← hn, hm]
    field_simp
  have hgap : W * w0 / m - ∑ t, effVol w0 (w t)
      = w0 ^ 2 * ∑ t, (w t + w0 - m) ^ 2 / ((w t + w0) * m ^ 2) := by
    have h1 : ∀ t, (w t + w0 - m) ^ 2 / ((w t + w0) * m ^ 2)
        = (w t + w0) / m ^ 2 - 2 / m + 1 / (w t + w0) := fun t => by
      have := (hy t).ne'
      field_simp
      ring
    have h2 : ∀ t, effVol w0 (w t) = w0 - w0 ^ 2 * (1 / (w t + w0)) := fun t => by
      have := (hy t).ne'
      unfold effVol
      field_simp
      ring
    have hWm : W = n * (m - w0) := by rw [hm]; field_simp; ring
    simp only [h1, h2, sum_add_distrib, sum_sub_distrib, ← sum_div, ← mul_sum, hsum, sum_const,
      card_univ, nsmul_eq_mul, ← hn]
    rw [hWm]
    field_simp
    ring
  have hterm : ∀ t ∈ (univ : Finset ι), 0 ≤ (w t + w0 - m) ^ 2 / ((w t + w0) * m ^ 2) :=
    fun t _ => div_nonneg (sq_nonneg _) (mul_nonneg (hy t).le (sq_nonneg _))
  refine ⟨sub_nonneg.1 (hgap ▸ mul_nonneg (sq_nonneg _) (sum_nonneg hterm)), ?_⟩
  rw [eq_comm, ← sub_eq_zero, hgap, mul_eq_zero, or_iff_right (pow_ne_zero 2 h0.ne'),
    sum_eq_zero_iff_of_nonneg hterm]
  constructor
  · intro h t s
    have key : ∀ t, w t + w0 = m := fun t => by
      have := h t (mem_univ t)
      rw [div_eq_zero_iff, or_iff_left (mul_ne_zero (hy t).ne' (pow_ne_zero 2 hm0.ne')),
        sq_eq_zero_iff, sub_eq_zero] at this
      exact this
    linarith [key t, key s]
  · intro h t _
    have hWt : W = n * w t := by
      rw [hW, hn, sum_congr rfl fun s _ => h s t, sum_const, card_univ, nsmul_eq_mul]
    have : w t + w0 - m = 0 := by
      rw [hm, hWt]
      field_simp
      ring
    simp [this]

/-- The bound `Ww₀/(W/T + w₀)` increases with the number of years `T` … -/
theorem strictMonoOn_effVolBound {w0 W : ℝ} (h0 : 0 < w0) (hW : 0 < W) :
    StrictMonoOn (fun t : ℝ => W * w0 / (W / t + w0)) (Set.Ioi 0) := by
  intro a ha b hb hab
  refine div_lt_div_of_pos_left (mul_pos hW h0) (add_pos (div_pos hW hb) h0) ?_
  exact add_lt_add_left (div_lt_div_of_pos_left hW ha hab) w0

/-- … and tends to `W`. -/
theorem tendsto_effVolBound {w0 : ℝ} (h0 : 0 < w0) (W : ℝ) :
    Tendsto (fun t : ℝ => W * w0 / (W / t + w0)) atTop (𝓝 W) := by
  have h : Tendsto (fun t : ℝ => W / t + w0) atTop (𝓝 (0 + w0)) :=
    (tendsto_const_nhds.div_atTop tendsto_id).add_const w0
  rw [zero_add] at h
  have := (tendsto_const_nhds (x := W * w0)).div h h0.ne'
  rwa [mul_div_cancel_right₀ W h0.ne'] at this

end Core
end Credibility
