import Credibility.Selection.YearIndex
/-!
# When the target is next year's level (Finding 187)

The bounds on the price of choosing `k` measure the error against the level behind the table. A tariff is for next year, whose level is `m j + δ j`.
* `next_loss_eq`: for any rates, the comparison with own experience changes by `2Σw(y − r)δ` and by nothing else.
* `next_loss_indep`: a drift that is independent of the data's adjustments, with mean zero, changes no comparison at all.
* `next_loss_le`, `integral_next_loss_le`: a drift that moves the cohorts away from or towards the average by at most a share `λ` of their distance costs the chosen rule at most `λ(4R + 2√(2R))` times own experience's
  noise, however far apart the cohorts are; `R` the ratio of the largest to the smallest volume. A shift common to all does not matter if the total is kept.
-/

open Finset MeasureTheory ProbabilityTheory
open Credibility.SpreadPrice (wAvg)

namespace Credibility.KPrice

variable {J : Type*} [Fintype J] {w : J → ℝ}

/-- Two tables compared against next year's level: the comparison against this year's plus `2Σw(y − r)δ`. -/
theorem next_loss_eq (w y r m δ : J → ℝ) :
    ∑ j, w j * (r j - (m j + δ j)) ^ 2 - ∑ j, w j * (y j - (m j + δ j)) ^ 2
      = ∑ j, w j * (r j - m j) ^ 2 - ∑ j, w j * (y j - m j) ^ 2 + 2 * ∑ j, w j * (y j - r j) * δ j := by
  rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring

/-- **A drift with mean zero that is independent of the tables changes no comparison**: any two tables, any claims law, volumes, year effect. -/
theorem next_loss_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {y r δ : J → Ω → ℝ} (m : J → ℝ)
    (hy : ∀ j, MemLp (y j) 2 P) (hr : ∀ j, MemLp (r j) 2 P) (hδ : ∀ j, MemLp (δ j) 2 P) (hi : ∀ j, IndepFun (fun ω => y j ω - r j ω) (δ j) P) (m0 : ∀ j, ∫ ω, δ j ω ∂P = 0) :
    ∫ ω, (∑ j, w j * (r j ω - (m j + δ j ω)) ^ 2 - ∑ j, w j * (y j ω - (m j + δ j ω)) ^ 2) ∂P = ∫ ω, (∑ j, w j * (r j ω - m j) ^ 2 - ∑ j, w j * (y j ω - m j) ^ 2) ∂P := by
  have i1 : ∀ {f : J → Ω → ℝ}, (∀ j, MemLp (f j) 2 P) → Integrable (fun ω => ∑ j, w j * (f j ω - m j) ^ 2) P := fun hf =>
    integrable_finsetSum _ fun j _ => (((hf j).sub (memLp_const (m j))).integrable_sq).const_mul _
  have i2 : ∀ j, Integrable (fun ω => (y j ω - r j ω) * δ j ω) P := fun j => (hi j).integrable_mul (((hy j).sub (hr j)).integrable one_le_two) ((hδ j).integrable one_le_two)
  have z : ∀ j, ∫ ω, (y j ω - r j ω) * δ j ω ∂P = 0 := fun j => by
    rw [(hi j).integral_fun_mul_eq_mul_integral ((hy j).sub (hr j)).aestronglyMeasurable (hδ j).aestronglyMeasurable, m0, mul_zero]
  have i3 : Integrable (fun ω => 2 * ∑ j, w j * (y j ω - r j ω) * δ j ω) P := by
    simp only [mul_assoc]; exact (integrable_finsetSum _ fun j _ => (i2 j).const_mul _).const_mul _
  simp only [next_loss_eq]
  rw [integral_add (f := fun ω => ∑ j, w j * (r j ω - m j) ^ 2 - ∑ j, w j * (y j ω - m j) ^ 2) ((i1 hr).sub (i1 hy)) i3, integral_const_mul]
  simp only [mul_assoc]
  rw [integral_finsetSum _ fun j _ => (i2 j).const_mul _]
  simp [integral_const_mul, z]

omit [Fintype J] in
/-- The shares taken away differ between cohorts at most by the ratio of the volumes. -/
lemma shrink_le_mul (hw : ∀ j, 0 < w j) {R : ℝ} (hR : ∀ i j, w i ≤ R * w j) {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (i j : J) : shrink w p i ≤ R * shrink w p j := by
  have Di := shrink_denom_pos hw p0 p1 i
  have Dj := shrink_denom_pos hw p0 p1 j
  have R1 : 1 ≤ R := by have := hR i i; by_contra h; push Not at h; nlinarith [hw i]
  rw [shrink, shrink, mul_div_assoc', div_le_div_iff₀ Di Dj]
  have h1 : 1 - p + p * w j ≤ R * (1 - p + p * w i) := by
    have := mul_le_mul_of_nonneg_left (hR j i) p0
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 - p by linarith)]

/-- What a score no worse than own experience's leaves of the adjustments, one factor `c` instead of its square. -/
lemma sum_shrink_le [Nonempty J] (hw : ∀ j, 0 < w j) {R : ℝ} (hR : ∀ i j, w i ≤ R * w j) (y : J → ℝ) {s : J → ℝ} (hs : ∀ j, 0 ≤ s j) {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (hown : ownScore w y s p ≤ ownScore w y s 1) : ∑ j, shrink w p j * (w j * (y j - wAvg w y) ^ 2) ≤ 2 * R * ∑ j, s j := by
  have W0 : 0 < ∑ j, w j := sum_pos (fun j _ => hw j) univ_nonempty
  have c0 := shrink_nonneg hw p0 p1
  obtain ⟨i, hi⟩ := Finite.exists_max (shrink w p)
  have R0 : 0 ≤ R := by have := hR i i; by_contra h; push Not at h; nlinarith [hw i]
  have S0 : 0 ≤ ∑ j, s j := sum_nonneg fun j _ => hs j
  have o1 : ownScore w y s 1 = 0 := by simp [ownScore, rateP]
  rw [o1, ownScore] at hown
  set A := ∑ j, shrink w p j * (w j * (y j - wAvg w y) ^ 2) with hA
  have k1 : ∑ j, w j * (rateP w y (wAvg w y) p j - y j) ^ 2 ≤ 2 * (shrink w p i * ∑ j, s j) := by
    have : ∑ j, shrink w p j * (s j * (1 - w j / ∑ i, w i)) ≤ shrink w p i * ∑ j, s j := by
      rw [mul_sum]
      refine sum_le_sum fun j _ => mul_le_mul (hi j) (mul_le_of_le_one_right (hs j) ?_) (mul_nonneg (hs j) ?_) (c0 i)
      · have := div_nonneg (hw j).le W0.le; linarith
      · rw [sub_nonneg, div_le_one W0]; exact single_le_sum (fun i _ => (hw i).le) (mem_univ j)
    linarith
  have k2 : shrink w p i * A ≤ R * ∑ j, w j * (rateP w y (wAvg w y) p j - y j) ^ 2 := by
    rw [hA, mul_sum, mul_sum]
    refine sum_le_sum fun j _ => ?_
    have h1 := mul_le_mul_of_nonneg_right (shrink_le_mul hw hR p0 p1 i j) (mul_nonneg (c0 j) (mul_nonneg (hw j).le (sq_nonneg (y j - wAvg w y))))
    refine h1.trans (le_of_eq ?_)
    rw [rateP]; ring
  rcases (c0 i).eq_or_lt with h | h
  · have : A = 0 := sum_eq_zero fun j _ => by rw [le_antisymm ((hi j).trans h.symm.le) (c0 j), zero_mul]
    rw [this]; positivity
  · refine le_of_mul_le_mul_left ?_ h
    have := mul_le_mul_of_nonneg_left k1 R0
    linarith

/-- **The extra error against next year's level, in every data set**: total kept, `k` no worse in its score than own experience, drift at most a share `λ` of the distance to the average, on top of any shift common to all. -/
theorem next_loss_le [Nonempty J] (hw : ∀ j, 0 < w j) {R : ℝ} (hR : ∀ i j, w i ≤ R * w j) (m ε δ : J → ℝ) {s : J → ℝ} (hs : ∀ j, 0 ≤ s j) {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1)
    {y : J → ℝ} (hy : ∀ j, y j = m j + ε j) (hown : ownScore w y s p ≤ ownScore w y s 1) {l : ℝ} (hl : 0 ≤ l) (hδ : ∀ j, |δ j - wAvg w δ| ≤ l * |m j - wAvg w m|) :
    let r := balanced w y (rateP w y (wAvg w y) p)
    ∑ j, w j * (r j - (m j + δ j)) ^ 2 - ∑ j, w j * (y j - (m j + δ j)) ^ 2
      ≤ ∑ j, w j * (r j - m j) ^ 2 - ∑ j, w j * (y j - m j) ^ 2 + l * (4 * R * ∑ j, s j + 2 * (√(2 * R * ∑ j, s j) * √(∑ j, w j * ε j ^ 2))) := by
  intro r
  have W0 : 0 < ∑ j, w j := sum_pos (fun j _ => hw j) univ_nonempty
  have c0 := shrink_nonneg hw p0 p1
  have c1 := shrink_le_one hw p0 p1
  have hA := sum_shrink_le hw hR y hs p0 p1 hown
  set x : J → ℝ := fun j => y j - wAvg w y with hx
  set A := ∑ j, shrink w p j * (w j * x j ^ 2) with hAd
  have avg0 : ∀ f : J → ℝ, ∑ j, w j * (f j - wAvg w f) = 0 := fun f => by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, wAvg]; rw [mul_div_cancel₀ _ W0.ne', sub_self]
  -- only the drift between cohorts enters
  have e1 : ∑ j, w j * (y j - r j) * δ j = ∑ j, shrink w p j * (w j * (x j * (δ j - wAvg w δ))) := by
    set κ := (∑ i, w i * (y i - rateP w y (wAvg w y) p i)) / ∑ i, w i with hκ
    have a1 : ∑ j, w j * (y j - r j) = 0 := by
      have := sum_balanced W0.ne' y (rateP w y (wAvg w y) p)
      simp only [mul_sub, sum_sub_distrib]; exact sub_eq_zero.2 this.symm
    have a2 : ∀ j, w j * (y j - r j) * δ j = shrink w p j * (w j * (x j * (δ j - wAvg w δ))) - κ * (w j * (δ j - wAvg w δ)) + wAvg w δ * (w j * (y j - r j)) := fun j => by
      have : r j = y j - shrink w p j * x j + κ := by simp only [r, balanced, rateP, hκ, hx]
      rw [this]; ring
    simp only [a2, sum_add_distrib, sum_sub_distrib, ← mul_sum, avg0, a1]; ring
  -- the noise around its own average
  have hN : ∑ j, shrink w p j * (w j * (ε j - wAvg w ε) ^ 2) ≤ ∑ j, w j * ε j ^ 2 := by
    have h1 : ∑ j, w j * (ε j - wAvg w ε) ^ 2 = ∑ j, w j * ε j ^ 2 - (∑ j, w j) * wAvg w ε ^ 2 := by
      have h2 : ∑ j, w j * ε j = (∑ j, w j) * wAvg w ε := by rw [wAvg, mul_div_cancel₀ _ W0.ne']
      have h3 : ∀ j, w j * (ε j - wAvg w ε) ^ 2 = w j * ε j ^ 2 - 2 * wAvg w ε * (w j * ε j) + wAvg w ε ^ 2 * w j := fun j => by ring
      simp only [h3, sum_add_distrib, sum_sub_distrib, ← mul_sum, h2]; ring
    have h4 : ∑ j, shrink w p j * (w j * (ε j - wAvg w ε) ^ 2) ≤ ∑ j, w j * (ε j - wAvg w ε) ^ 2 :=
      sum_le_sum fun j _ => mul_le_of_le_one_left (mul_nonneg (hw j).le (sq_nonneg _)) (c1 j)
    linarith [mul_nonneg W0.le (sq_nonneg (wAvg w ε))]
  have hm : ∀ j, m j - wAvg w m = x j - (ε j - wAvg w ε) := fun j => by
    have : wAvg w y = wAvg w m + wAvg w ε := by simp only [wAvg, hy, mul_add, sum_add_distrib, add_div]
    simp only [hx, this, hy]; ring
  have q0 : ∀ j, 0 ≤ shrink w p j * w j := fun j => mul_nonneg (c0 j) (hw j).le
  have A0 : 0 ≤ A := sum_nonneg fun j _ => mul_nonneg (c0 j) (mul_nonneg (hw j).le (sq_nonneg _))
  have cs : ∑ j, shrink w p j * w j * (|x j| * |ε j - wAvg w ε|) ≤ √A * √(∑ j, w j * ε j ^ 2) := by
    have k := sum_mul_sq_le_sq_mul_sq univ (fun j => √(shrink w p j * w j) * |x j|) fun j => √(shrink w p j * w j) * |ε j - wAvg w ε|
    simp only [mul_pow, Real.sq_sqrt (q0 _), sq_abs] at k
    have k2 : ∑ j, √(shrink w p j * w j) * |x j| * (√(shrink w p j * w j) * |ε j - wAvg w ε|) = ∑ j, shrink w p j * w j * (|x j| * |ε j - wAvg w ε|) :=
      sum_congr rfl fun j _ => by have := Real.mul_self_sqrt (q0 j); linear_combination (|x j| * |ε j - wAvg w ε|) * this
    rw [k2] at k
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, Real.sq_sqrt A0, Real.sq_sqrt (sum_nonneg fun j _ => mul_nonneg (hw j).le (sq_nonneg _))]
    refine k.trans (mul_le_mul (le_of_eq (sum_congr rfl fun j _ => by ring)) (le_trans (le_of_eq (sum_congr rfl fun j _ => by ring)) hN) (sum_nonneg fun j _ => mul_nonneg (q0 j) (sq_nonneg _)) A0)
  have main : ∑ j, w j * (y j - r j) * δ j ≤ l * (A + √A * √(∑ j, w j * ε j ^ 2)) := by
    rw [e1]
    have h1 : ∀ j, shrink w p j * (w j * (x j * (δ j - wAvg w δ))) ≤ l * (shrink w p j * (w j * x j ^ 2) + shrink w p j * w j * (|x j| * |ε j - wAvg w ε|)) := fun j => by
      have k1 : x j * (δ j - wAvg w δ) ≤ |x j| * (l * (|x j| + |ε j - wAvg w ε|)) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ((hδ j).trans (mul_le_mul_of_nonneg_left ?_ hl)) (abs_nonneg _)
        rw [hm]; exact abs_sub _ _
      have k2 := mul_le_mul_of_nonneg_left k1 (q0 j)
      have k3 : |x j| * |x j| = x j ^ 2 := by rw [← sq, sq_abs]
      calc _ = shrink w p j * w j * (x j * (δ j - wAvg w δ)) := by ring
        _ ≤ _ := k2
        _ = l * (shrink w p j * (w j * (|x j| * |x j|)) + shrink w p j * w j * (|x j| * |ε j - wAvg w ε|)) := by ring
        _ = _ := by rw [k3]
    refine (sum_le_sum fun j _ => h1 j).trans ?_
    rw [← mul_sum, sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (add_le_add_right cs _) hl
  have last : l * (A + √A * √(∑ j, w j * ε j ^ 2)) ≤ l * (2 * R * ∑ j, s j + √(2 * R * ∑ j, s j) * √(∑ j, w j * ε j ^ 2)) := by gcongr
  rw [next_loss_eq w y r m δ]
  linarith

/-- The same on average over the claims: `S` and `V` bound the means of the noise numbers' sum and of own experience's noise. With `S = V` the extra term is `λ(4R + 2√(2R))V`. -/
theorem integral_next_loss_le [Nonempty J] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hw : ∀ j, 0 < w j) {R : ℝ} (hR : ∀ i j, w i ≤ R * w j) (m δ : J → ℝ)
    {ε s y : J → Ω → ℝ} {ph : Ω → ℝ} (hs : ∀ j ω, 0 ≤ s j ω) (hph : ∀ ω, 0 ≤ ph ω ∧ ph ω ≤ 1) (hy : ∀ j ω, y j ω = m j + ε j ω)
    (hown : ∀ ω, ownScore w (fun j => y j ω) (fun j => s j ω) (ph ω) ≤ ownScore w (fun j => y j ω) (fun j => s j ω) 1) {l : ℝ} (hl : 0 ≤ l) (hδ : ∀ j, |δ j - wAvg w δ| ≤ l * |m j - wAvg w m|)
    (ε2 : ∀ j, MemLp (ε j) 2 P) (is : ∀ j, Integrable (s j) P) {S V : ℝ} (hS : ∫ ω, ∑ j, s j ω ∂P ≤ S) (hV : ∫ ω, ∑ j, w j * ε j ω ^ 2 ∂P ≤ V) {r : J → Ω → ℝ}
    (hr : ∀ j ω, r j ω = balanced w (fun j => y j ω) (rateP w (fun j => y j ω) (wAvg w fun j => y j ω) (ph ω)) j) (r2 : ∀ j, MemLp (r j) 2 P) :
    ∫ ω, (∑ j, w j * (r j ω - (m j + δ j)) ^ 2 - ∑ j, w j * (y j ω - (m j + δ j)) ^ 2) ∂P
      ≤ ∫ ω, (∑ j, w j * (r j ω - m j) ^ 2 - ∑ j, w j * (y j ω - m j) ^ 2) ∂P + l * (4 * R * S + 2 * (√(2 * R * S) * √V)) := by
  obtain ⟨i⟩ := ‹Nonempty J›
  have : Nonempty J := ⟨i⟩
  have R0 : 0 ≤ R := by have := hR i i; by_contra h; push Not at h; nlinarith [hw i]
  have y2 : ∀ j, MemLp (y j) 2 P := fun j => by rw [show y j = fun ω => m j + ε j ω from funext (hy j)]; exact (memLp_const _).add (ε2 j)
  have i1 : ∀ {f : J → Ω → ℝ} (a : J → ℝ), (∀ j, MemLp (f j) 2 P) → Integrable (fun ω => ∑ j, w j * (f j ω - a j) ^ 2) P := fun a hf =>
    integrable_finsetSum _ fun j _ => (((hf j).sub (memLp_const (a j))).integrable_sq).const_mul _
  have iS : Integrable (fun ω => ∑ j, s j ω) P := integrable_finsetSum _ fun j _ => is j
  have iV : Integrable (fun ω => ∑ j, w j * ε j ω ^ 2) P := integrable_finsetSum _ fun j _ => (ε2 j).integrable_sq.const_mul _
  have s0 : ∀ ω, 0 ≤ 2 * R * ∑ j, s j ω := fun ω => mul_nonneg (by positivity) (sum_nonneg fun j _ => hs j ω)
  have v0 : ∀ ω, 0 ≤ ∑ j, w j * ε j ω ^ 2 := fun ω => sum_nonneg fun j _ => mul_nonneg (hw j).le (sq_nonneg _)
  have L2 : ∀ {g : Ω → ℝ}, Integrable g P → (∀ ω, 0 ≤ g ω) → MemLp (fun ω => √(g ω)) 2 P := fun {g} ig g0 =>
    (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable ig.aestronglyMeasurable)).2 (ig.congr (.of_forall fun ω => (Real.sq_sqrt (g0 ω)).symm))
  have m1 := L2 (iS.const_mul (2 * R)) s0
  have m2 := L2 iV v0
  have k := integral_mul_le_sqrt m1 m2 (A := 2 * R * S) (B := V) (by simp only [Real.sq_sqrt (s0 _)]; rw [integral_const_mul]; gcongr) (by simpa only [Real.sq_sqrt (v0 _)] using hV)
  have ip : Integrable (fun ω => √(2 * R * ∑ j, s j ω) * √(∑ j, w j * ε j ω ^ 2)) P := integrable_mul₂ m1 m2
  have iB : Integrable (fun ω => l * (4 * R * ∑ j, s j ω + 2 * (√(2 * R * ∑ j, s j ω) * √(∑ j, w j * ε j ω ^ 2)))) P := ((iS.const_mul _).add (ip.const_mul 2)).const_mul l
  have iD := (i1 m r2).sub (i1 m y2)
  refine (integral_mono ((i1 (fun j => m j + δ j) r2).sub (i1 (fun j => m j + δ j) y2)) (iD.add iB) fun ω => ?_).trans ?_
  · have := next_loss_le hw hR m (fun j => ε j ω) δ (fun j => hs j ω) (hph ω).1 (hph ω).2 (fun j => hy j ω) (hown ω) hl hδ
    simp only [← hr] at this
    simpa using this
  · have e := integral_add iD iB
    simp only [Pi.add_apply, Pi.sub_apply] at e ⊢
    rw [e, integral_const_mul, integral_add (iS.const_mul _) (ip.const_mul 2), integral_const_mul, integral_const_mul]
    gcongr

end Credibility.KPrice
