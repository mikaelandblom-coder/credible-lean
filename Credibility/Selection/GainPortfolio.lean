import Credibility.Selection.GainKurtosis
/-!
# The gain the data show, in the units of the tariff (Finding 173)

`gain_smaller`: a gain at one `k` fixed in advance carries over to every smaller one under a condition on the volumes that the actuary can check. The other theorems restate
`GainCertificate.lean` and `GainKurtosis.lean` for cohorts with volumes `w`, levels `μ`, noise of variance `v/w` and the volume-weighted average of the same data.
-/

open Finset MeasureTheory ProbabilityTheory

open Credibility.SpreadPrice (wAvg)
open Credibility.KPrice

namespace Credibility.GainShown

/-! ### Smaller `k` -/

section Smaller

lemma antitone_ratio {w w₁ : ℝ} (h1 : 0 < w₁) (hw : w₁ ≤ w) {k k₀ : ℝ} (hk : 0 < k) (hkk : k ≤ k₀) (h : k₀ ≤ w₁ ∨ w ≤ 5 * w₁) :
    (2 * w + k₀) * (w₁ + k₀) ^ 2 / (k₀ * (w + k₀) ^ 2) ≤ (2 * w + k) * (w₁ + k) ^ 2 / (k * (w + k) ^ 2) := by
  have w0 : 0 < w := h1.trans_le hw
  have D : ∀ x, 0 < x → HasDerivAt (fun x => (2 * w + x) * (w₁ + x) ^ 2 / (x * (w + x) ^ 2))
      (((1 * (w₁ + x) ^ 2 + (2 * w + x) * (2 * (w₁ + x) ^ 1 * 1)) * (x * (w + x) ^ 2) - (2 * w + x) * (w₁ + x) ^ 2 * (1 * (w + x) ^ 2 + x * (2 * (w + x) ^ 1 * 1)))
        / (x * (w + x) ^ 2) ^ 2) x := fun x hx => by
    have a1 : HasDerivAt (fun x => 2 * w + x) 1 x := (hasDerivAt_id x).const_add _
    have a2 : HasDerivAt (fun x => w₁ + x) 1 x := (hasDerivAt_id x).const_add _
    have a3 : HasDerivAt (fun x => w + x) 1 x := (hasDerivAt_id x).const_add _
    exact (a1.mul (a2.pow 2)).div ((hasDerivAt_id x).mul (a3.pow 2)) (by positivity)
  have A : AntitoneOn (fun x => (2 * w + x) * (w₁ + x) ^ 2 / (x * (w + x) ^ 2)) (Set.Icc k k₀) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun x hx => (D x (hk.trans_le hx.1)).continuousAt.continuousWithinAt) (fun x hx => ?_) fun x hx => ?_
    · rw [interior_Icc] at hx; exact (D x (hk.trans hx.1)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hx
      have x0 := hk.trans hx.1
      rw [(D x x0).deriv]
      refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
      have key : 0 ≤ x ^ 2 * w₁ - (w ^ 2 - 3 * w * w₁) * x + w ^ 2 * w₁ := by
        rcases h with h | h
        · have : x * w ^ 2 ≤ w₁ * w ^ 2 := mul_le_mul_of_nonneg_right (hx.2.le.trans h) (sq_nonneg w)
          have := mul_pos (mul_pos w0 h1) x0
          nlinarith [mul_pos (mul_pos x0 x0) h1]
        · nlinarith [mul_nonneg h1.le (sq_nonneg (x - w)), mul_nonneg (mul_pos w0 x0).le (sub_nonneg.2 h)]
      have : (1 * (w₁ + x) ^ 2 + (2 * w + x) * (2 * (w₁ + x) ^ 1 * 1)) * (x * (w + x) ^ 2) - (2 * w + x) * (w₁ + x) ^ 2 * (1 * (w + x) ^ 2 + x * (2 * (w + x) ^ 1 * 1))
          = -(2 * ((w₁ + x) * (w + x)) * (x ^ 2 * w₁ - (w ^ 2 - 3 * w * w₁) * x + w ^ 2 * w₁)) := by ring
      rw [this, neg_nonpos]; positivity
  exact A ⟨le_rfl, hkk⟩ ⟨hkk, le_rfl⟩ hkk

variable {J : Type*} [Fintype J]

/-- **A gain at one `k` carries over to every smaller `k`**, at least in proportion `(k(w₁ + k₀)/(k₀(w₁ + k)))²`, if `k₀` is at most the smallest volume `w₁`, or if no volume exceeds five times the smallest.
For all levels `a`; the gain is the mean gain over own experience of a `k` fixed in advance. -/
theorem gain_smaller {w a h : J → ℝ} {w₁ v : ℝ} (hv : 0 ≤ v) (h1 : 0 < w₁) (hw : ∀ j, w₁ ≤ w j) (hh : ∀ j, h j ≤ 1) {k k₀ : ℝ} (hk : 0 < k) (hkk : k ≤ k₀)
    (hb : k₀ ≤ w₁ ∨ ∀ j, w j ≤ 5 * w₁) :
    (k * (w₁ + k₀) / (k₀ * (w₁ + k))) ^ 2 * gain (fun j => k₀ / (w j + k₀)) 0 a h v ≤ gain (fun j => k / (w j + k)) 0 a h v := by
  have k0 : 0 < k₀ := hk.trans_le hkk
  simp only [gain, Pi.zero_apply]
  rw [mul_sub, mul_sum, mul_sum, mul_sum, mul_sum]
  refine sub_le_sub (sum_le_sum fun j _ => ?_) (sum_le_sum fun j _ => ?_)
  · have w0 := h1.trans_le (hw j)
    have r := antitone_ratio h1 (hw j) hk hkk (hb.imp_right fun h => h j)
    have e1 : (k * (w₁ + k₀) / (k₀ * (w₁ + k))) ^ 2 * (v * ((2 * (k₀ / (w j + k₀)) - (k₀ / (w j + k₀)) ^ 2 - (2 * 0 - 0 ^ 2)) * (1 - h j)))
        = v * (1 - h j) * (k / (w₁ + k)) ^ 2 * ((2 * w j + k₀) * (w₁ + k₀) ^ 2 / (k₀ * (w j + k₀) ^ 2)) := by field_simp; ring
    have e2 : v * ((2 * (k / (w j + k)) - (k / (w j + k)) ^ 2 - (2 * 0 - 0 ^ 2)) * (1 - h j))
        = v * (1 - h j) * (k / (w₁ + k)) ^ 2 * ((2 * w j + k) * (w₁ + k) ^ 2 / (k * (w j + k) ^ 2)) := by field_simp; ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left r (mul_nonneg (mul_nonneg hv (by linarith [hh j])) (sq_nonneg _))
  · have w0 := h1.trans_le (hw j)
    have r : k / (w j + k) ≤ k * (w₁ + k₀) / (k₀ * (w₁ + k)) * (k₀ / (w j + k₀)) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ k * k₀ * ((w j - w₁) * (k₀ - k)) := mul_nonneg (by positivity) (mul_nonneg (by linarith [hw j]) (by linarith))
      nlinarith
    have := pow_le_pow_left₀ (by positivity) r 2
    rw [mul_pow] at this
    nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg (a j))]

end Smaller

/-! ### Volumes, levels and the volume-weighted average -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {J : Type*} [Fintype J]

section Column
variable {w : J → ℝ} (hw : ∀ j, 0 < w j)
include hw

lemma volCol_err [Nonempty J] (c μ ε : J → ℝ) :
    err c (fun j => √(w j) * ε j) (fun j => √(w j) * (μ j - wAvg w μ) + rest (volCol w) (fun i => √(w i) * ε i) j)
      = ∑ j, w j * (μ j + ε j - c j * (μ j + ε j - wAvg w fun i => μ i + ε i) - μ j) ^ 2 := by
  simp only [err, volCol_rest hw]
  refine sum_congr rfl fun j _ => ?_
  nth_rewrite 3 [← Real.sq_sqrt (hw j).le]; ring

lemma volCol_adj [Nonempty J] (g μ ε : J → ℝ) :
    ∑ j, g j * (√(w j) * (μ j - wAvg w μ) + rest (volCol w) (fun i => √(w i) * ε i) j) ^ 2 = ∑ j, g j * (w j * (μ j + ε j - wAvg w fun i => μ i + ε i) ^ 2) := by
  simp only [volCol_rest hw, mul_pow, Real.sq_sqrt (hw _).le]

end Column

/-- Total squared error, volume-weighted, of the rates `y − c(y − ȳ)` with `ȳ` the volume-weighted average of the same data `y = μ + ε`. -/
noncomputable def total (w c μ ε : J → ℝ) : ℝ := ∑ j, w j * (μ j + ε j - c j * (μ j + ε j - wAvg w fun i => μ i + ε i) - μ j) ^ 2

/-- What the actuary sees of the adjustments: `Σ g w (y − ȳ)²`. -/
noncomputable def seen (w g y : J → ℝ) : ℝ := ∑ j, g j * (w j * (y j - wAvg w y) ^ 2)

variable [DecidableEq J] [Nonempty J] {w μ : J → ℝ} {ε : J → Ω → ℝ} {v K r t : ℝ} {s : Ω → ℝ} {c d : J → ℝ} {γ m C S : ℝ}

/-- **A gain the data show, any claims law** (`gain_shown`): own means `y = μ + ε` with uncorrelated noise of variance `v/w`, any levels `μ`, the volume-weighted average `ȳ` fitted on the same data. -/
theorem vol_gain_shown (hw : ∀ j, 0 < w j) (hv : 0 < v) (h2 : ∀ j, MemLp (ε j) 2 P) (m0 : ∀ j, ∫ ω, ε j ω ∂P = 0)
    (cov : ∀ i j, ∫ ω, ε i ω * ε j ω ∂P = if i = j then v / w j else 0) (d0 : ∀ j, 0 ≤ d j) (dc : ∀ j, d j ≤ c j)
    (hγ : 0 ≤ γ) (cγ : ∀ j, c j ^ 2 - d j ^ 2 ≤ γ ^ 2) (ht : 0 < t) {vL : Ω → ℝ} (vL0 : ∀ ω, 0 ≤ vL ω) {β : ℝ} (hβ : P.real {ω | v < vL ω} ≤ β)
    {L : Ω → ℝ} (hL : ∀ ω, L ω = vL ω * ∑ j, ((2 * c j - c j ^ 2) - (2 * d j - d j ^ 2)) * (1 - w j / ∑ i, w i)
      - (√(seen w (fun j => c j ^ 2 - d j ^ 2) fun j => μ j + ε j ω) + t * γ * √(vL ω)) ^ 2) :
    P.real {ω | 0 < L ω ∧ ∫ ω, total w d μ (fun j => ε j ω) ∂P - ∫ ω, total w c μ (fun j => ε j ω) ∂P < L ω} ≤ 1 / (1 + t ^ 2) + β := by
  have e2 : ∀ j, MemLp (fun ω => √(w j) * ε j ω) 2 P := fun j => (h2 j).const_mul _
  have e0 : ∀ j, ∫ ω, √(w j) * ε j ω ∂P = 0 := fun j => by rw [integral_const_mul, m0, mul_zero]
  have ec : ∀ i j, ∫ ω, √(w i) * ε i ω * (√(w j) * ε j ω) ∂P = if i = j then v else 0 := fun i j => by
    have : ∀ ω, √(w i) * ε i ω * (√(w j) * ε j ω) = √(w i) * √(w j) * (ε i ω * ε j ω) := fun ω => by ring
    simp only [this, integral_const_mul, cov]
    split_ifs with h
    · subst h; rw [Real.mul_self_sqrt (hw i).le, mul_div_cancel₀ _ (hw i).ne']
    · simp
  have g := integral_gain (u := volCol w) (volCol_orth hw) e2 e0 ec c d fun j => √(w j) * (μ j - wAvg w μ)
  have k := gain_shown (u := volCol w) (volCol_orth hw) hv e2 e0 ec d0 dc hγ cγ (fun j => √(w j) * (μ j - wAvg w μ)) ht vL0 hβ (L := L)
    fun ω => by simp only [volCol_adj hw, volCol_sq hw, hL, seen]
  rw [← g] at k
  simpa only [volCol_err hw, total] using k

/-- **Every number from the data** (`vol_gain_shown` with `lower_limit`): independent own noise estimates `S j ≥ 0` with mean `v`, and `vL` a value their product rules out at `β`. -/
theorem vol_gain_shown_own (hw : ∀ j, 0 < w j) (hv : 0 < v) (h2 : ∀ j, MemLp (ε j) 2 P) (m0 : ∀ j, ∫ ω, ε j ω ∂P = 0)
    (cov : ∀ i j, ∫ ω, ε i ω * ε j ω ∂P = if i = j then v / w j else 0) (d0 : ∀ j, 0 ≤ d j) (dc : ∀ j, d j ≤ c j)
    (hγ : 0 ≤ γ) (cγ : ∀ j, c j ^ 2 - d j ^ 2 ≤ γ ^ 2) (ht : 0 < t) {S : J → Ω → ℝ} (S0 : ∀ j ω, 0 ≤ S j ω) (iS : ∀ j, Integrable (S j) P)
    (hi : iIndepFun S P) (m : ∀ j, ∫ ω, S j ω ∂P = v) {η β : ℝ} (e0 : 0 ≤ η) (e1 : η ≤ 1) (hβ : 0 < β) {vL : Ω → ℝ} (vL0 : ∀ ω, 0 ≤ vL ω)
    (hvL : ∀ ω, 0 < vL ω → 1 / β ≤ ∏ j, (1 + η * (S j ω / vL ω - 1)))
    {L : Ω → ℝ} (hL : ∀ ω, L ω = vL ω * ∑ j, ((2 * c j - c j ^ 2) - (2 * d j - d j ^ 2)) * (1 - w j / ∑ i, w i)
      - (√(seen w (fun j => c j ^ 2 - d j ^ 2) fun j => μ j + ε j ω) + t * γ * √(vL ω)) ^ 2) :
    P.real {ω | 0 < L ω ∧ ∫ ω, total w d μ (fun j => ε j ω) ∂P - ∫ ω, total w c μ (fun j => ε j ω) ∂P < L ω} ≤ 1 / (1 + t ^ 2) + β :=
  vol_gain_shown hw hv h2 m0 cov d0 dc hγ cγ ht vL0 (lower_limit S0 iS hi hv m e0 e1 hβ hvL) hL

omit [Fintype J] [Nonempty J] in
/-- Own-noise form of `Noise` from the units of the tariff. -/
lemma noise_vol (H : Noise P (fun j ω => √(w j) * ε j ω) s v K r) (i j : J) : ∫ ω, √(w i) * ε i ω * (√(w j) * ε j ω) ∂P = if i = j then v else 0 := by
  have h2 : ∀ j, MemLp (fun ω => √(w j) * ε j ω) 2 P := fun j => (H.mem j).mono_exponent (by norm_num)
  split_ifs with h
  · subst h; rw [← H.var i]; simp only [sq]
  · have := (H.indep.indepFun h).integral_mul_eq_mul_integral (h2 i).aestronglyMeasurable (h2 j).aestronglyMeasurable
    simp only [Pi.mul_apply, H.mean, mul_zero] at this
    exact this

/-- **The mean gain with a kurtosis bound** (`gain_shown_kurt`), volumes and levels. -/
theorem vol_gain_shown_kurt (hw : ∀ j, 0 < w j) (H : Noise P (fun j ω => √(w j) * ε j ω) s v K r) (d0 : ∀ j, 0 ≤ d j) (dc : ∀ j, d j ≤ c j)
    (hγ : 0 ≤ γ) (cγ : ∀ j, c j ^ 2 - d j ^ 2 ≤ γ ^ 2) (ht : 0 < t) (hC : C = ∑ j, (c j - d j) * (1 - w j / ∑ i, w i))
    (hS : S = ∑ j, ((2 * c j - c j ^ 2) - (2 * d j - d j ^ 2)) * (1 - w j / ∑ i, w i)) (S0 : 0 ≤ S) (hCS : t * γ ≤ √S ∨ C ≤ S)
    (hm : t * (√(K * ∑ j, (c j ^ 2 - d j ^ 2) ^ 2) + 2 * γ * √S + 2 * C * r) ≤ m) {L : Ω → ℝ}
    (hL : ∀ ω, L ω = (2 * C - m) * s ω - seen w (fun j => c j ^ 2 - d j ^ 2) fun j => μ j + ε j ω) :
    P.real {ω | 0 < L ω ∧ ∫ ω, total w d μ (fun j => ε j ω) ∂P - ∫ ω, total w c μ (fun j => ε j ω) ∂P < L ω} ≤ 1 / (1 + t ^ 2) := by
  have g := integral_gain (u := volCol w) (volCol_orth hw) (fun j => (H.mem j).mono_exponent (by norm_num)) H.mean (noise_vol H) c d
    fun j => √(w j) * (μ j - wAvg w μ)
  have k := gain_shown_kurt (volCol_orth hw) H d0 dc hγ cγ (fun j => √(w j) * (μ j - wAvg w μ)) ht (by simpa only [volCol_sq hw] using hC)
    (by simpa only [volCol_sq hw] using hS) S0 hCS hm (L := L) fun ω => by simp only [volCol_adj hw, hL, seen]
  rw [← g] at k
  simpa only [volCol_err hw, total] using k

/-- **The gain in this one portfolio with a kurtosis bound** (`realised_shown`), volumes and levels. -/
theorem vol_realised_shown (hw : ∀ j, 0 < w j) (H : Noise P (fun j ω => √(w j) * ε j ω) s v K r) (d0 : ∀ j, 0 ≤ d j) (dc : ∀ j, d j ≤ c j) (c1 : ∀ j, c j ≤ 1)
    (ht : 0 < t) (hC : C = ∑ j, (c j - d j) * (1 - w j / ∑ i, w i))
    (hS : S = ∑ j, ((2 * c j - c j ^ 2) - (2 * d j - d j ^ 2)) * (1 - w j / ∑ i, w i)) (S0 : 0 ≤ S) (hCS : t ≤ √S ∨ C ≤ S)
    (hm : t * (√(K * (4 * ∑ j, (c j - d j) ^ 2)) + 2 * √S + 2 * C * r) ≤ m) {L : Ω → ℝ}
    (hL : ∀ ω, L ω = (2 * C - m) * s ω - seen w (fun j => c j ^ 2 - d j ^ 2) fun j => μ j + ε j ω) :
    P.real {ω | 0 < L ω ∧ total w d μ (fun j => ε j ω) - total w c μ (fun j => ε j ω) < L ω} ≤ 1 / (1 + t ^ 2) := by
  have k := realised_shown (volCol_orth hw) H d0 dc c1 (fun j => √(w j) * (μ j - wAvg w μ)) ht (by simpa only [volCol_sq hw] using hC)
    (by simpa only [volCol_sq hw] using hS) S0 hCS hm (L := L) fun ω => by simp only [volCol_adj hw, hL, seen]
  simpa only [volCol_err hw, total] using k

/-- **Credibility against the average with a kurtosis bound** (`average_shown`), volumes and levels: `d = 1`. -/
theorem vol_average_shown (hw : ∀ j, 0 < w j) (H : Noise P (fun j ω => √(w j) * ε j ω) s v K r) (c0 : ∀ j, 0 ≤ c j) (cd : ∀ j, c j ≤ d j)
    (hγ : 0 ≤ γ) (cγ : ∀ j, d j ^ 2 - c j ^ 2 ≤ γ ^ 2) (ht : 0 < t) (hC : C = ∑ j, (d j - c j) * (1 - w j / ∑ i, w i))
    (hS : S = ∑ j, ((2 * d j - d j ^ 2) - (2 * c j - c j ^ 2)) * (1 - w j / ∑ i, w i)) (S0 : 0 ≤ S) (m0 : 0 ≤ m)
    (hm : t * (√(K * ∑ j, (d j ^ 2 - c j ^ 2) ^ 2) + 2 * γ * √S + (2 * C + m) * r) ≤ m) :
    P.real {ω | (2 * C + m) * s ω < seen w (fun j => d j ^ 2 - c j ^ 2) (fun j => μ j + ε j ω) ∧
      ∫ ω, total w d μ (fun j => ε j ω) ∂P ≤ ∫ ω, total w c μ (fun j => ε j ω) ∂P} ≤ 1 / (1 + t ^ 2) := by
  have g := integral_gain (u := volCol w) (volCol_orth hw) (fun j => (H.mem j).mono_exponent (by norm_num)) H.mean (noise_vol H) c d
    fun j => √(w j) * (μ j - wAvg w μ)
  have k := average_shown (volCol_orth hw) H c0 cd hγ cγ (fun j => √(w j) * (μ j - wAvg w μ)) ht (by simpa only [volCol_sq hw] using hC)
    (by simpa only [volCol_sq hw] using hS) S0 m0 hm
  rw [← g] at k
  simpa only [volCol_err hw, volCol_adj hw, sub_nonpos, total, seen] using k

end Credibility.GainShown
