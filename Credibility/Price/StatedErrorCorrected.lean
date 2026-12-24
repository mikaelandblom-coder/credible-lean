import Credibility.Price.StatedError
/-!
# The stated error with a truncated `τ̂²` or, separately, a refitted average (Finding 158) [E]

Finding 144 (the stated error is too small on average) leaves out two things packages commonly do: cut `τ̂²` at
zero, and refit the average. Each is treated alone; both at once is not covered. Moments `K̂ = V̂ + τ̂²L` etc.; `levelErr d = dᵀLd − 2dᵀl + c` is what a rule `d` leaves of the
level pattern, `≥ 0` for a true covariance pattern.

* `predMse_level`: the working error of a rule is linear in the level variance with slope `levelErr d`.
* `integral_working_truncated`: with unbiased moments, cutting `τ̂²` at zero raises the mean working error of a
  fixed rule by exactly `E τ̂²₋·levelErr d` (`τ̂²₋` the part cut off), and `integral_negPart_le`:
  `E τ̂²₋ ≤ (√(Var τ̂² + τ⁴) − τ²)/2`. So (`integral_stated_truncated_le`) the stated error of the fitted rule exceeds the
  best rule's error by at most that much on average: this is how far Finding 144 can fail by truncation.
* `integral_stated_refitted_le`: a blend `zXⱼ + (1 − z)b̂ᵀX` with the average `b̂` refitted on the working
  table: the mean stated error exceeds the error of the best blend by at most `2(1 − z)(τ²bⱼ − E τ̂²b̂ⱼ)`: only if
  `E τ̂²b̂ⱼ < τ²bⱼ`, level variance times own share.
* `integral_crossfitted_ge`: **a correction that is never too small on average**: state the error of the weights with a second set
  of unbiased moments, independent of the weights, `τ̂²` cut at zero. For any rule at all the
  mean is the true mean error plus `E τ̂²₋·E levelErr(d̂) ≥ 0`. Independent means *another portfolio*. **Other years of the same cohorts
  do not do**: the levels are shared, so `τ̂²` from them depends on the weights, and the mean can fall below `predMse`.

The true error of weights `d̂` is `predMse K ℓ v d̂`, the error when `d̂` is independent of the data it multiplies.
-/

open Finset Matrix MeasureTheory ProbabilityTheory

namespace Credibility
namespace Core

variable {Ω n : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype n]

/-- **The working error is linear in the level variance.** -/
theorem predMse_level (V L : Matrix n n ℝ) (l₀ l : n → ℝ) (c₀ c t : ℝ) (d : n → ℝ) :
    predMse (V + t • L) (l₀ + t • l) (c₀ + t * c) d = predMse V l₀ c₀ d + t * predMse L l c d := by
  simp only [predMse, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

/-- `E t₋ ≤ (√(E t²) − E t)/2`: how much cutting at zero raises an estimate. -/
theorem integral_negPart_le [IsProbabilityMeasure P] {t : Ω → ℝ} (ht : MemLp t 2 P) :
    P[fun ω => max (-t ω) 0] ≤ (√(P[fun ω => t ω ^ 2]) - P[t]) / 2 := by
  have h1 := ht.integrable one_le_two
  have h2 : (∫ ω, |t ω| ∂P) ≤ √(P[fun ω => t ω ^ 2]) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h := variance_nonneg (fun ω => |t ω|) P
    rw [variance_eq_sub (X := fun ω => |t ω|) ht.abs] at h
    simp only [Pi.pow_apply, sq_abs] at h
    linarith
  have e : (fun ω => max (-t ω) 0) = fun ω => (|t ω| - t ω) / 2 := by
    funext ω
    rcases le_total 0 (t ω) with h | h
    · rw [abs_of_nonneg h, max_eq_right (by linarith)]; ring
    · rw [abs_of_nonpos h, max_eq_left (by linarith)]; ring
  rw [e, integral_div, integral_sub h1.abs h1]
  linarith

variable {Vh : Ω → Matrix n n ℝ} {th : Ω → ℝ} {V L : Matrix n n ℝ} {l : n → ℝ} {τ2 c : ℝ}

lemma max_zero_eq (x : ℝ) : max x 0 = x + max (-x) 0 := by
  rcases le_total 0 x with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), add_zero]
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

/-- **Cutting `τ̂²` at zero raises the mean working error of a fixed rule** by exactly `E τ̂²₋` times what the rule leaves
of the level pattern. -/
theorem integral_working_truncated [IsProbabilityMeasure P]
    (iV : ∀ i j, Integrable (fun ω => Vh ω i j) P) (it : Integrable th P)
    (mV : ∀ i j, P[fun ω => Vh ω i j] = V i j) (mt : P[th] = τ2) (d : n → ℝ) :
    P[fun ω => predMse (Vh ω + max (th ω) 0 • L) (max (th ω) 0 • l) (max (th ω) 0 * c) d]
      = predMse (V + τ2 • L) (τ2 • l) (τ2 * c) d
        + P[fun ω => max (-th ω) 0] * predMse L l c d := by
  have e : ∀ (W : Matrix n n ℝ) (t : ℝ), predMse (W + t • L) (t • l) (t * c) d
      = predMse W 0 0 d + t * predMse L l c d := fun W t => by
    have := predMse_level W L 0 l 0 c t d
    simpa using this
  have i0 := integrable_predMse_working iV (lh := fun _ => (0 : n → ℝ)) (vh := fun _ => (0 : ℝ))
    (fun i => integrable_const _) (integrable_const _) d
  have m0 := integral_predMse_working iV (lh := fun _ => (0 : n → ℝ)) (vh := fun _ => (0 : ℝ))
    (fun i => integrable_const _) (integrable_const _) mV (ℓ := 0) (v := 0) (by simp) (by simp) d
  have i1 : Integrable (fun ω => max (-th ω) 0) P := it.neg.pos_part
  simp only [e]
  have i2 : Integrable (fun ω => max (th ω) 0) P := it.pos_part
  rw [integral_add i0 (i2.mul_const _), m0, integral_mul_const]
  have e2 : P[fun ω => max (th ω) 0] = τ2 + P[fun ω => max (-th ω) 0] := by
    rw [← mt, ← integral_add it i1]
    exact integral_congr_ae (.of_forall fun ω => max_zero_eq (th ω))
  rw [e2]; ring

/-- **How far the stated error can be too large by truncation.** `d̂` does at least as well as the fixed rule `d` on
the working moments with `τ̂²` cut at zero; then its mean stated error is at most the true error of `d` plus
`E τ̂²₋·levelErr d`. -/
theorem integral_stated_truncated_le [IsProbabilityMeasure P]
    (iV : ∀ i j, Integrable (fun ω => Vh ω i j) P) (it : Integrable th P)
    (mV : ∀ i j, P[fun ω => Vh ω i j] = V i j) (mt : P[th] = τ2) {dh : Ω → n → ℝ} {d : n → ℝ}
    (hmin : ∀ᵐ ω ∂P, predMse (Vh ω + max (th ω) 0 • L) (max (th ω) 0 • l) (max (th ω) 0 * c) (dh ω)
      ≤ predMse (Vh ω + max (th ω) 0 • L) (max (th ω) 0 • l) (max (th ω) 0 * c) d)
    (iS : Integrable (fun ω =>
      predMse (Vh ω + max (th ω) 0 • L) (max (th ω) 0 • l) (max (th ω) 0 * c) (dh ω)) P) :
    P[fun ω => predMse (Vh ω + max (th ω) 0 • L) (max (th ω) 0 • l) (max (th ω) 0 * c) (dh ω)]
      ≤ predMse (V + τ2 • L) (τ2 • l) (τ2 * c) d
        + P[fun ω => max (-th ω) 0] * predMse L l c d := by
  have i2 : Integrable (fun ω => max (th ω) 0) P := it.pos_part
  refine integral_stated_le (fun i j => ?_) (fun i => ?_) (i2.mul_const c) hmin iS
    (integral_working_truncated iV it mV mt d).le
  · exact (iV i j).add (i2.mul_const (L i j))
  · simpa using i2.mul_const (l i)

/-- **A stated error that is never too small on average, for any rule.** Second moments `V̂, τ̂²` unbiased and independent
of the weights `d̂` (another portfolio, not other years of the same cohorts, whose levels are shared): stating the error of `d̂` with them and `τ̂²` cut at zero gives on average the true mean error plus
`E τ̂²₋·E levelErr(d̂)`, and `levelErr ≥ 0`. -/
theorem integral_crossfitted_ge [IsProbabilityMeasure P]
    (iV : ∀ i j, Integrable (fun ω => Vh ω i j) P) (it : Integrable th P)
    (mV : ∀ i j, P[fun ω => Vh ω i j] = V i j) (mt : P[th] = τ2) {dh : Ω → n → ℝ}
    (hd : ∀ i, MemLp (fun ω => dh ω i) 2 P)
    (hind : IndepFun dh (fun ω => (fun i j => Vh ω i j, th ω)) P)
    (hL : ∀ d, 0 ≤ predMse L l c d) :
    P[fun ω => predMse (V + τ2 • L) (τ2 • l) (τ2 * c) (dh ω)]
      ≤ P[fun ω => predMse (Vh ω + max (th ω) 0 • L) (max (th ω) 0 • l) (max (th ω) 0 * c) (dh ω)] := by
  have e : ∀ (W : Matrix n n ℝ) (t : ℝ) (d : n → ℝ), predMse (W + t • L) (t • l) (t * c) d
      = ∑ i, ∑ j, d i * d j * W i j + t * predMse L l c d := fun W t d => by
    have := predMse_level W L 0 l 0 c t d
    simp only [zero_add] at this
    rw [this]
    rw [predMse, dotProduct_zero, mul_zero, sub_zero, add_zero]
    simp only [dotProduct, mulVec, mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have idd : ∀ i j, Integrable (fun ω => dh ω i * dh ω j) P := fun i j => (hd i).integrable_mul (hd j)
  have mL : Measurable fun d : n → ℝ => predMse L l c d := by
    unfold predMse
    simp only [dotProduct, mulVec]
    fun_prop
  have iL : Integrable (fun ω => predMse L l c (dh ω)) P := by
    unfold predMse
    simp only [dotProduct, mulVec, mul_sum]
    refine ((integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_).sub
      (integrable_finsetSum _ fun i _ => ?_)).add (integrable_const _)
    · exact ((idd i j).const_mul (L i j)).congr (.of_forall fun ω => by ring)
    · exact (((hd i).integrable one_le_two).mul_const (l i)).const_mul 2
  have iVd : ∀ i j, IndepFun (fun ω => dh ω i * dh ω j) (fun ω => Vh ω i j) P := fun i j =>
    hind.comp (φ := fun d : n → ℝ => d i * d j) (ψ := fun x : (n → n → ℝ) × ℝ => x.1 i j)
      (by fun_prop) (by fun_prop)
  have iTd : IndepFun (fun ω => max (th ω) 0) (fun ω => predMse L l c (dh ω)) P :=
    (hind.comp (φ := fun d : n → ℝ => predMse L l c d)
      (ψ := fun x : (n → n → ℝ) × ℝ => max x.2 0) mL (by fun_prop)).symm
  have ip : Integrable (fun ω => max (th ω) 0) P := it.pos_part
  have i1 : ∀ i j, Integrable (fun ω => dh ω i * dh ω j * Vh ω i j) P := fun i j =>
    (iVd i j).integrable_mul (idd i j) (iV i j)
  have i2 : Integrable (fun ω => max (th ω) 0 * predMse L l c (dh ω)) P := iTd.integrable_mul ip iL
  have i3 : ∀ i j, Integrable (fun ω => dh ω i * dh ω j * V i j) P := fun i j => (idd i j).mul_const _
  simp only [e]
  rw [integral_add (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => i3 i j)
      (iL.const_mul _),
    integral_add (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => i1 i j) i2,
    integral_const_mul]
  have q1 : ∀ i j, P[fun ω => dh ω i * dh ω j * Vh ω i j] = P[fun ω => dh ω i * dh ω j * V i j] :=
    fun i j => by
      have := (iVd i j).integral_mul_eq_mul_integral (idd i j).aestronglyMeasurable
        (iV i j).aestronglyMeasurable
      rw [integral_mul_const, ← mV i j]
      exact this
  have q2 : P[fun ω => max (th ω) 0 * predMse L l c (dh ω)]
      = P[fun ω => max (th ω) 0] * P[fun ω => predMse L l c (dh ω)] :=
    iTd.integral_mul_eq_mul_integral ip.aestronglyMeasurable iL.aestronglyMeasurable
  rw [q2, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => i1 i j,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => i3 i j]
  simp only [integral_finsetSum _ fun j _ => i1 _ j, integral_finsetSum _ fun j _ => i3 _ j, q1]
  refine add_le_add_right (mul_le_mul_of_nonneg_right ?_
    (integral_nonneg fun ω => hL (dh ω))) _
  rw [← mt]
  exact integral_mono it ip fun ω => le_max_left _ _

/-! ### A blend whose average is refitted -/

variable [DecidableEq n]

/-- The weights `z eⱼ + (1 − z)b`. -/
def blendOn (z : ℝ) (b : n → ℝ) (j : n) : n → ℝ := z • Pi.single j 1 + (1 - z) • b

/-- The working error of a blend for the level of cohort `j`, when the average `b` satisfies `Kb = m·1`, `Σb = 1`
(the GLS average on that table; `m = bᵀKb`). -/
lemma predMse_blendOn {K : Matrix n n ℝ} (hK : K.IsHermitian) {b : n → ℝ} {m : ℝ}
    (hb : K *ᵥ b = fun _ => m) (h1 : ∑ i, b i = 1) (z t : ℝ) (j : n) :
    predMse K (Pi.single j t) t (blendOn z b j)
      = z ^ 2 * K j j + (1 - z ^ 2) * m - 2 * z * t - 2 * (1 - z) * (t * b j) + t := by
  have e1 : (Pi.single j (1 : ℝ) : n → ℝ) ⬝ᵥ (K *ᵥ b) = m := by rw [hb]; simp
  have e2 : b ⬝ᵥ (K *ᵥ Pi.single j 1) = m := by
    rw [dotProduct_mulVec_eq_transpose_mulVec, ← conjTranspose_eq_transpose_of_trivial, hK.eq,
      dotProduct_comm, e1]
  have e3 : b ⬝ᵥ (K *ᵥ b) = m := by rw [hb]; simp [dotProduct, ← sum_mul, h1]
  have e4 : (Pi.single j (1 : ℝ) : n → ℝ) ⬝ᵥ (K *ᵥ Pi.single j 1) = K j j := by simp
  simp only [predMse, blendOn, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, e1, e2, e3, e4]
  simp only [dotProduct_single, Pi.single_eq_same]
  ring

/-- **The mean stated error of a blend with refitted average**: at most the error of the best blend plus
`2(1 − z)(τ²bⱼ − E τ̂²b̂ⱼ)`. `S` the stated error, at most the working error at the best `z` with the refitted average
`b̂` (it is the smallest over `z`); `m̂ = b̂ᵀK̂b̂` the stated variance of the average, on average at most the true one
(`mm`; by Jensen if `K̂` is unbiased and positive semidefinite). `mt`, `mK`: no truncation. -/
theorem integral_stated_refitted_le [IsProbabilityMeasure P] {Kh : Ω → Matrix n n ℝ} {K : Matrix n n ℝ}
    {bh : Ω → n → ℝ} {b : n → ℝ} {mh S : Ω → ℝ} {m z : ℝ} (j : n) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hK : K.IsHermitian) (hKh : ∀ ω, (Kh ω).IsHermitian)
    (hb : K *ᵥ b = fun _ => m) (hb1 : ∑ i, b i = 1)
    (hbh : ∀ ω, Kh ω *ᵥ bh ω = fun _ => mh ω) (hbh1 : ∀ ω, ∑ i, bh ω i = 1)
    (iK : Integrable (fun ω => Kh ω j j) P) (im : Integrable mh P) (it : Integrable th P)
    (itb : Integrable (fun ω => th ω * bh ω j) P) (iS : Integrable S P)
    (mK : P[fun ω => Kh ω j j] = K j j) (mm : P[mh] ≤ m) (mt : P[th] = τ2)
    (hS : ∀ ω, S ω ≤ predMse (Kh ω) (Pi.single j (th ω)) (th ω) (blendOn z (bh ω) j)) :
    P[S] ≤ predMse K (Pi.single j τ2) τ2 (blendOn z b j)
      + 2 * (1 - z) * (τ2 * b j - P[fun ω => th ω * bh ω j]) := by
  have h1 : ∀ ω, S ω ≤ z ^ 2 * Kh ω j j + (1 - z ^ 2) * mh ω - 2 * z * th ω
      - 2 * (1 - z) * (th ω * bh ω j) + th ω := fun ω =>
    (hS ω).trans (predMse_blendOn (hKh ω) (hbh ω) (hbh1 ω) z (th ω) j).le
  have a1 := iK.const_mul (z ^ 2)
  have a2 := im.const_mul (1 - z ^ 2)
  have a3 := it.const_mul (2 * z)
  have a4 := itb.const_mul (2 * (1 - z))
  have h2 := integral_mono iS ((((a1.add a2).sub a3).sub a4).add it) h1
  have e : P[fun ω => z ^ 2 * Kh ω j j + (1 - z ^ 2) * mh ω - 2 * z * th ω
      - 2 * (1 - z) * (th ω * bh ω j) + th ω]
      = z ^ 2 * K j j + (1 - z ^ 2) * P[mh] - 2 * z * τ2
        - 2 * (1 - z) * P[fun ω => th ω * bh ω j] + τ2 := by
    have r1 := integral_add (((a1.add a2).sub a3).sub a4) it
    have r2 := integral_sub ((a1.add a2).sub a3) a4
    have r3 := integral_sub (a1.add a2) a3
    have r4 := integral_add a1 a2
    simp only [Pi.add_apply, Pi.sub_apply] at r1 r2 r3 r4
    rw [r1, r2, r3, r4, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, mK, mt]
  refine h2.trans (e.le.trans ?_)
  rw [predMse_blendOn hK hb hb1]
  have h3 : 0 ≤ 1 - z ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left mm h3]

end Core
end Credibility
