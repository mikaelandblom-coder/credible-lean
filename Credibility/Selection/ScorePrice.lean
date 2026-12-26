import Credibility.Selection.ScorePath
import Credibility.Selection.SmallCohort
import Credibility.ForMathlib.Probability.Integrable
/-!
# The price of not knowing `k`, from above (Finding 167)

The credibility constant is chosen by the smallest unbiased score (Mallows, Stein): squared adjustments minus twice the noise estimate times the credibility taken
away. `integral_volScore_le`: for any volumes, any levels and independent cohorts with **any** claims law with fourth moments, its mean total error is within
`C(κ)·√J` cohorts' noise of the best fixed `k` for that portfolio, `κ` the noise's kurtosis; the average and the noise variance are fitted on the same data.
It caps a loss and never shows a gain; with normal noise the constant makes it a number below own experience's error only from several hundred cohorts.
For light-tailed noise and a given reference the order is known (Kneip 1994), also with the variance estimated from the same data if the means are smooth; his bound falls
with the best rule's own error. With four moments only that sharper form is false (`ScoreLog.lean`).
What it needs: one common noise variance per unit of volume, and independent cohorts.
-/

open Finset MeasureTheory ProbabilityTheory

open Credibility.SpreadPrice (wAvg)

namespace Credibility.KPrice

variable {J q : Type*} [Fintype J] [Fintype q] [DecidableEq q] {u : q → J → ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {e : J → Ω → ℝ} {v κ κ' : ℝ}

omit [IsProbabilityMeasure P] in
/-- First and second moments of a bound: `E M ≤ √B` from `E M² ≤ B`. -/
lemma integral_le_sqrt [IsProbabilityMeasure P] {M : Ω → ℝ} (h : MemLp M 2 P) {B : ℝ} (hB : ∫ ω, M ω ^ 2 ∂P ≤ B) : ∫ ω, M ω ∂P ≤ √B := by
  refine Real.le_sqrt_of_sq_le (le_trans ?_ hB)
  have := variance_nonneg M P
  rw [variance_eq_sub h] at this
  simpa using this

omit [IsProbabilityMeasure P] in
lemma integrable_mul₂ {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) : Integrable (fun ω => f ω * g ω) P := hf.integrable_mul hg

omit [IsProbabilityMeasure P] in
lemma integrable_add₂ {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P) : Integrable (fun ω => f ω + g ω) P := hf.add hg

omit [IsProbabilityMeasure P] in
lemma integrable_sub₂ {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P) : Integrable (fun ω => f ω - g ω) P := hf.sub hg

omit [IsProbabilityMeasure P] in
/-- Independent terms with mean zero and variances `v j`: the mean of a product of two linear combinations. -/
lemma integral_lin_mul_own {v : J → ℝ} (hi : iIndepFun e P) (h2 : ∀ j, MemLp (e j) 2 P) (h0 : ∀ j, ∫ ω, e j ω ∂P = 0) (hv : ∀ j, ∫ ω, e j ω ^ 2 ∂P = v j) (j : J)
    (b : J → ℝ) : ∫ ω, (∑ i, b i * e i ω) * e j ω ∂P = b j * v j := by
  classical
  have : ∀ i, ∫ ω, e i ω * e j ω ∂P = if i = j then v j else 0 := fun i => by
    split_ifs with h
    · subst h; rw [← hv i]; simp only [sq]
    · have := (hi.indepFun h).integral_mul_eq_mul_integral (h2 i).aestronglyMeasurable (h2 j).aestronglyMeasurable
      simp only [Pi.mul_apply, h0, mul_zero] at this
      exact this
  simp only [sum_mul, mul_assoc]
  rw [integral_finsetSum _ fun i _ => (integrable_mul₂ (h2 i) (h2 j)).const_mul (b i)]
  simp [integral_const_mul, this]

omit [IsProbabilityMeasure P] in
/-- The same with one variance. -/
lemma integral_lin_mul (hi : iIndepFun e P) (h2 : ∀ j, MemLp (e j) 2 P) (h0 : ∀ j, ∫ ω, e j ω ∂P = 0) (hv : ∀ j, ∫ ω, e j ω ^ 2 ∂P = v) (j : J) (b : J → ℝ) :
    ∫ ω, (∑ i, b i * e i ω) * e j ω ∂P = b j * v := integral_lin_mul_own (v := fun _ => v) hi h2 h0 hv j b

/-- The noise of the total: `Σe²` has mean `vJ` and variance at most `κv²J`. -/
lemma sq_total (hi : iIndepFun e P) (h2 : ∀ j, MemLp (e j) 2 P) (hq : ∀ j, MemLp (fun ω => e j ω ^ 2 - v) 2 P) (m2 : ∀ j, ∫ ω, e j ω ^ 2 ∂P = v)
    (m4 : ∀ j, ∫ ω, (e j ω ^ 2 - v) ^ 2 ∂P ≤ κ * v ^ 2) :
    MemLp (fun ω => ∑ j, e j ω ^ 2 - v * Fintype.card J) 2 P ∧ ∫ ω, (∑ j, e j ω ^ 2 - v * Fintype.card J) ^ 2 ∂P ≤ κ * v ^ 2 * Fintype.card J := by
  refine ⟨?_, ?_⟩
  · refine (memLp_finsetSum univ fun j _ => hq j).congr_norm ?_ (.of_forall fun ω => ?_)
    · exact (Finset.aestronglyMeasurable_fun_sum _ fun j _ => (h2 j).aestronglyMeasurable.pow 2).sub aestronglyMeasurable_const
    · rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, mul_comm v]
  have ind : iIndepFun (fun j ω => e j ω ^ 2 - v) P := hi.comp (fun _ y => y ^ 2 - v) fun j => by fun_prop
  have m : ∀ j, ∫ ω, e j ω ^ 2 - v ∂P = 0 := fun j => by rw [integral_sub (h2 j).integrable_sq (integrable_const _), m2]; simp
  have k1 := IndepFun.variance_sum (μ := P) (X := fun j ω => e j ω ^ 2 - v) (s := univ) (fun i _ => hq i) fun i _ j _ hij => ind.indepFun hij
  have hs' : MemLp (∑ j, fun ω => e j ω ^ 2 - v) 2 P := memLp_finsetSum' univ fun j _ => hq j
  rw [variance_eq_sub hs'] at k1
  have z : P[∑ j, fun ω => e j ω ^ 2 - v] = 0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => (hq i).integrable one_le_two]; simp [m]
  rw [z] at k1
  have k2 : ∫ ω, (∑ j, e j ω ^ 2 - v * Fintype.card J) ^ 2 ∂P = ∑ j, Var[fun ω => e j ω ^ 2 - v; P] := by
    rw [← k1]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, Pi.pow_apply, Finset.sum_apply]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    simp only
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, mul_comm v]
  rw [k2]
  have k3 : ∀ j ∈ univ, Var[fun ω => e j ω ^ 2 - v; P] ≤ κ * v ^ 2 := fun j _ => by
    rw [variance_eq_sub (hq j), m]; simpa using m4 j
  refine (sum_le_sum k3).trans ?_
  rw [sum_const, nsmul_eq_mul, card_univ]; linarith

/-- **The price of choosing by the score, for one noise estimate or one per cohort.** Independent cohorts, noise variances `v j ≤ vm`; `t j` centres the noise terms: mean `v j`,
independent of the other cohorts' noise, and `E(e² − t)² ≤ κv²`. `D` and `ρ` as in `loss_le_pathwise`. -/
theorem integral_loss_le_gen {v : J → ℝ} {vm : ℝ} (hu : ∀ k l, ∑ j, u k j * u l j = if k = l then 1 else 0) {w : J → ℝ} (hw : ∀ j, 0 < w j) (a : J → ℝ)
    (hv : ∀ j, 0 ≤ v j) (hvm : ∀ j, v j ≤ vm) (hm : 0 ≤ vm) (hκ : 0 ≤ κ) {t : J → Ω → ℝ} (hi : iIndepFun (fun j ω => (e j ω, t j ω)) P) (h2 : ∀ j, MemLp (e j) 2 P)
    (m0 : ∀ j, ∫ ω, e j ω ∂P = 0) (m2 : ∀ j, ∫ ω, e j ω ^ 2 ∂P = v j) (hq : ∀ j, MemLp (fun ω => e j ω ^ 2 - t j ω) 2 P) (tm : ∀ j, ∫ ω, t j ω ∂P = v j)
    (m4 : ∀ j, ∫ ω, (e j ω ^ 2 - t j ω) ^ 2 ∂P ≤ κ * v j ^ 2) {s : J → Ω → ℝ} (s0 : ∀ j ω, 0 ≤ s j ω) {ph : Ω → ℝ} (hph : ∀ ω, 0 ≤ ph ω ∧ ph ω ≤ 1)
    (hbest : ∀ ω p, 0 ≤ p → p ≤ 1 →
      score w (fun j => ∑ k, u k j ^ 2) (fun j => a j + rest u (fun i => e i ω) j) (fun j => s j ω) (ph ω)
        ≤ score w (fun j => ∑ k, u k j ^ 2) (fun j => a j + rest u (fun i => e i ω) j) (fun j => s j ω) p)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {D ρ : Ω → ℝ} (iD : Integrable D P) (iρ : Integrable ρ P)
    (hD : ∀ ω, ∀ c : J → ℝ, (∀ j, 0 ≤ c j) → (∀ j, c j ≤ 1) →
      2 * ∑ j, (c j * (s j ω - t j ω) - shrink w p j * (1 - ∑ k, u k j ^ 2) * (s j ω - v j)) ≤ D ω)
    (hρ0 : ∀ ω, 0 ≤ ρ ω) (hρ : ∀ ω, 9 * ∑ j, v j < 3 * ∑ j, s j ω + 3 * ∑ j, e j ω ^ 2 → 2 * ∑ j, e j ω ^ 2 + 4 * ∑ j, s j ω + 2 * ∑ j, v j ≤ D ω + ρ ω) :
    ∫ ω, loss w (fun j => e j ω) (fun j => a j + rest u (fun i => e i ω) j) (ph ω) ∂P
      ≤ ∫ ω, loss w (fun j => e j ω) (fun j => a j + rest u (fun i => e i ω) j) p ∂P
        + 2 * √(72 + 8 * κ) * √(vm * ∑ j, v j) + 6 * vm * Fintype.card q + ∫ ω, D ω ∂P + ∫ ω, ρ ω ∂P := by
  set V := ∑ j, v j with hV
  have V0 : 0 ≤ V := sum_nonneg fun j _ => hv j
  have hie : iIndepFun e P := hi.comp (fun _ y => y.1) fun j => by fun_prop
  have it : ∀ j, Integrable (t j) P := fun j => by
    refine ((h2 j).integrable_sq.sub ((hq j).integrable one_le_two)).congr (.of_forall fun ω => ?_)
    simp only [Pi.sub_apply]; ring
  obtain ⟨p₀, b0, b1, bK, bl⟩ := exists_least hw a (K := 9 * V) (by positivity)
  -- the main noise term
  set X : J → Ω → ℝ := fun j ω => -(shrink w p₀ j * (a j * e j ω + e j ω ^ 2 - t j ω)) with hX
  have hgm : ∀ j, MemLp (fun ω => a j * e j ω + e j ω ^ 2 - t j ω) 2 P := fun j => by
    have := ((h2 j).const_mul (a j)).add (hq j)
    refine (memLp_congr_ae (.of_forall fun ω => ?_)).1 this
    simp only [Pi.add_apply]; ring
  have hg0' : ∀ j, ∫ ω, a j * e j ω + e j ω ^ 2 - t j ω ∂P = 0 := fun j => by
    have i1 := ((h2 j).integrable one_le_two).const_mul (a j)
    have i2 := (h2 j).integrable_sq
    rw [integral_sub (integrable_add₂ i1 i2) (it j), integral_add i1 i2, integral_const_mul, m0, m2, tm]; simp
  have X2 : ∀ j, MemLp (X j) 2 P := fun j => ((hgm j).const_mul _).neg
  have X0 : ∀ j, ∫ ω, X j ω ∂P = 0 := fun j => by simp only [hX, integral_neg, integral_const_mul, hg0']; simp
  have Xi : iIndepFun X P := hi.comp (fun j y => -(shrink w p₀ j * (a j * y.1 + y.1 ^ 2 - y.2))) fun j => by fun_prop
  have Xv : ∑ j, ∫ ω, X j ω ^ 2 ∂P ≤ (18 + 2 * κ) * (vm * V) := by
    have k1 : ∀ j, ∫ ω, X j ω ^ 2 ∂P ≤ 2 * vm * (shrink w p₀ j * a j) ^ 2 + 2 * κ * (vm * v j) := fun j => by
      have c0 := shrink_nonneg hw b0 b1 j
      have c1 : shrink w p₀ j ^ 2 ≤ 1 := pow_le_one₀ c0 (shrink_le_one hw b0 b1 j)
      have i1 := (h2 j).integrable_sq.const_mul (2 * (shrink w p₀ j * a j) ^ 2)
      have i2 := (hq j).integrable_sq.const_mul 2
      calc ∫ ω, X j ω ^ 2 ∂P ≤ ∫ ω, 2 * (shrink w p₀ j * a j) ^ 2 * e j ω ^ 2 + 2 * (e j ω ^ 2 - t j ω) ^ 2 ∂P := by
            refine integral_mono (X2 j).integrable_sq (i1.add i2) fun ω => ?_
            have k2 := mul_le_mul_of_nonneg_right c1 (sq_nonneg (e j ω ^ 2 - t j ω))
            simp only [hX]
            nlinarith [sq_nonneg (shrink w p₀ j * a j * e j ω - shrink w p₀ j * (e j ω ^ 2 - t j ω))]
        _ ≤ _ := by
            rw [integral_add i1 i2, integral_const_mul, integral_const_mul, m2]
            have q1 := mul_le_mul_of_nonneg_left (hvm j) (sq_nonneg (shrink w p₀ j * a j))
            have q2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hvm j) (hv j)) hκ
            nlinarith [m4 j]
    refine (sum_le_sum fun j _ => k1 j).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
    nlinarith [mul_le_mul_of_nonneg_left bK hm]
  obtain ⟨M, M2, M0, Mv, Mb⟩ := exists_uniform_bound w Xi X2 X0
  -- the terms from the fitted reference
  have U2 : ∀ k j, MemLp (fun ω => u k j * e j ω) 2 P := fun k j => (h2 j).const_mul _
  have U0 : ∀ k j, ∫ ω, u k j * e j ω ∂P = 0 := fun k j => by rw [integral_const_mul, m0, mul_zero]
  have uv : ∀ k, ∑ j, u k j ^ 2 * v j ≤ vm := fun k => by
    have := hu k k
    simp only [← sq, ite_true] at this
    calc _ ≤ ∑ j, u k j ^ 2 * vm := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hvm j) (sq_nonneg _)
      _ = vm := by rw [← sum_mul, this, one_mul]
  have Uv : ∀ k, ∑ j, ∫ ω, (u k j * e j ω) ^ 2 ∂P ≤ vm := fun k => by simpa only [mul_pow, integral_const_mul, m2] using uv k
  have hp' := fun k => exists_uniform_bound w (X := fun j ω => u k j * e j ω) (hie.comp (fun j y => u k j * y) fun j => by fun_prop) (U2 k) (U0 k)
  have hn' := fun k => exists_uniform_bound w (X := fun j ω => -(u k j * e j ω)) (hie.comp (fun j y => -(u k j * y)) fun j => by fun_prop)
    (fun j => (U2 k j).neg) fun j => by rw [integral_neg, U0, neg_zero]
  choose Mp Mp2 Mp0 Mpv Mpb using hp'
  choose Mn Mn2 Mn0 Mnv Mnb using hn'
  simp only [neg_sq] at Mnv
  have hE : ∀ k, MemLp (fun ω => ∑ i, u k i * e i ω) 2 P := fun k => memLp_finsetSum univ fun i _ => U2 k i
  have hEv : ∀ k, ∫ ω, (∑ i, u k i * e i ω) ^ 2 ∂P ≤ vm := fun k => by
    have k1 : ∀ ω, (∑ i, u k i * e i ω) ^ 2 = ∑ j, u k j * ((∑ i, u k i * e i ω) * e j ω) := fun ω => by
      rw [sq, mul_sum]; exact sum_congr rfl fun j _ => by ring
    simp only [k1]
    rw [integral_finsetSum _ fun j _ => (integrable_mul₂ (hE k) (h2 j)).const_mul _]
    simp only [integral_const_mul, integral_lin_mul_own hie h2 m0 m2]
    exact (le_of_eq (sum_congr rfl fun j _ => by ring)).trans (uv k)
  -- put together
  have fl : Integrable (fun ω => fluct w u a (fun j => e j ω) v p) P ∧ ∫ ω, fluct w u a (fun j => e j ω) v p ∂P = 0 := by
    have hgv : ∀ j, Integrable (fun ω => a j * e j ω + e j ω ^ 2 - v j) P ∧ ∫ ω, a j * e j ω + e j ω ^ 2 - v j ∂P = 0 := fun j => by
      have i1 := ((h2 j).integrable one_le_two).const_mul (a j)
      have i2 := (h2 j).integrable_sq
      refine ⟨(i1.add i2).sub (integrable_const _), ?_⟩
      rw [integral_sub (integrable_add₂ i1 i2) (integrable_const _), integral_add i1 i2, integral_const_mul, m0, m2]; simp
    have k0 : ∀ j ω, (∑ k, u k j * ∑ i, u k i * e i ω) * e j ω = ∑ k, u k j * ((∑ i, u k i * e i ω) * e j ω) := fun j ω => by
      rw [sum_mul]; exact sum_congr rfl fun k _ => by ring
    have i1 : ∀ j, Integrable (fun ω => (∑ k, u k j * ∑ i, u k i * e i ω) * e j ω) P := fun j => by
      simp only [k0]; exact integrable_finsetSum _ fun k _ => (integrable_mul₂ (hE k) (h2 j)).const_mul _
    have k1 : ∀ j, ∫ ω, (∑ k, u k j * ∑ i, u k i * e i ω) * e j ω ∂P = v j * ∑ k, u k j ^ 2 := fun j => by
      simp only [k0]
      rw [integral_finsetSum _ fun k _ => (integrable_mul₂ (hE k) (h2 j)).const_mul _]
      simp only [integral_const_mul, integral_lin_mul_own hie h2 m0 m2, mul_sum]
      exact sum_congr rfl fun k _ => by ring
    have i2 : ∀ j, Integrable (fun ω => (a j * e j ω + e j ω ^ 2 - v j) - ((∑ k, u k j * ∑ i, u k i * e i ω) * e j ω - v j * ∑ k, u k j ^ 2)) P :=
      fun j => (hgv j).1.sub ((i1 j).sub (integrable_const _))
    refine ⟨(integrable_finsetSum _ fun j _ => (i2 j).const_mul _).const_mul 2, ?_⟩
    simp only [fluct]
    rw [integral_const_mul, integral_finsetSum _ fun j _ => (i2 j).const_mul _]
    have k2 : ∀ j, ∫ ω, (a j * e j ω + e j ω ^ 2 - v j) - ((∑ k, u k j * ∑ i, u k i * e i ω) * e j ω - v j * ∑ k, u k j ^ 2) ∂P = 0 := fun j => by
      rw [integral_sub (hgv j).1 (integrable_sub₂ (i1 j) (integrable_const _)), (hgv j).2, integral_sub (i1 j) (integrable_const _), k1]; simp
    simp [integral_const_mul, k2]
  have lo : Integrable (fun ω => loss w (fun j => e j ω) (fun j => a j + rest u (fun i => e i ω) j) p) P := by
    refine integrable_finsetSum _ fun j _ => MemLp.integrable_sq ?_
    refine (h2 j).sub (MemLp.const_mul ?_ _)
    exact (memLp_const (a j)).add ((h2 j).sub (memLp_finsetSum univ fun k _ => (hE k).const_mul _))
  have ig1 := (M2.integrable one_le_two).const_mul 2
  have il1 := integrable_add₂ lo fl.1
  have il2 := integrable_add₂ il1 ig1
  have ig2k : ∀ k, Integrable (fun ω => 4 * (∑ i, u k i * e i ω) ^ 2 + (Mp k ω ^ 2 + Mn k ω ^ 2) / 4) P := fun k =>
    ((hE k).integrable_sq.const_mul 4).add (((Mp2 k).integrable_sq.add (Mn2 k).integrable_sq).div_const 4)
  have ig2 := integrable_finsetSum univ fun k _ => ig2k k
  have il3 := integrable_add₂ il2 ig2
  have il4 := integrable_add₂ il3 iD
  have main := integral_mono_of_nonneg (μ := P) (.of_forall fun ω => (sum_nonneg fun _ _ => sq_nonneg _ :
      (0 : ℝ) ≤ loss w (fun j => e j ω) (fun j => a j + rest u (fun i => e i ω) j) (ph ω)))
    (integrable_add₂ il4 iρ) (.of_forall fun ω =>
      loss_le_pathwise hu hw a (fun j => e j ω) hv (fun j => s0 j ω) b0 bl (M0 ω) (Mb ω) (Mp := fun k => Mp k ω) (Mn := fun k => Mn k ω)
        (fun k => Mpb k ω) (fun k => Mnb k ω) (hph ω).1 (hph ω).2 hp0 hp1 (fun p' h h' => hbest ω p' h h') (hD ω) (hρ0 ω) (hρ ω))
  refine main.trans ?_
  rw [integral_add il4 iρ, integral_add il3 iD, integral_add il2 ig2, integral_add il1 ig1, integral_add lo fl.1, fl.2, integral_const_mul,
    integral_finsetSum _ fun k _ => ig2k k]
  have f1 : ∫ ω, M ω ∂P ≤ √(72 + 8 * κ) * √(vm * V) := by
    refine (integral_le_sqrt M2 (Mv.trans (mul_le_mul_of_nonneg_left Xv (by norm_num)))).trans (le_of_eq ?_)
    rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
  have f2 : ∑ k, ∫ ω, 4 * (∑ i, u k i * e i ω) ^ 2 + (Mp k ω ^ 2 + Mn k ω ^ 2) / 4 ∂P ≤ 6 * vm * Fintype.card q := by
    have : ∀ k ∈ univ, ∫ ω, 4 * (∑ i, u k i * e i ω) ^ 2 + (Mp k ω ^ 2 + Mn k ω ^ 2) / 4 ∂P ≤ 6 * vm := fun k _ => by
      rw [integral_add ((hE k).integrable_sq.const_mul 4) ((integrable_add₂ (Mp2 k).integrable_sq (Mn2 k).integrable_sq).div_const 4), integral_const_mul,
        integral_div, integral_add (Mp2 k).integrable_sq (Mn2 k).integrable_sq]
      linarith [Mpv k, Mnv k, Uv k, hEv k]
    refine (sum_le_sum this).trans (le_of_eq ?_)
    rw [sum_const, nsmul_eq_mul, card_univ]; ring
  linarith

/-- **The price of not knowing `k`, from above.** Cohorts `j` with volumes `w`, independent noise `e j` (own-noise form, mean zero, variance `v`, any law with
fourth moments: `Var e² ≤ κv²`), levels' distance `a` to the reference, any fixed numbers; the reference is a given tariff (`q` empty) or fitted on the same
data by least squares in the columns `u` (one column: the volume-weighted average); `s` a noise estimate from the same data or not, `E(s − v)² ≤ κ'v²/J`.
If `p̂` has the smallest unbiased score, its total error is on average at most that of **every** fixed `p`, so of the best `k` for this portfolio, plus
a constant times `√J` cohorts' noise. The constant depends on the noise's kurtosis only: not on volumes, levels or `J`. -/
theorem integral_loss_le (hu : ∀ k l, ∑ j, u k j * u l j = if k = l then 1 else 0) {w : J → ℝ} (hw : ∀ j, 0 < w j) (a : J → ℝ) (hv : 0 < v) (hκ' : 0 ≤ κ')
    (hJ : 0 < Fintype.card J) (hi : iIndepFun e P) (h4 : ∀ j, MemLp (e j) 4 P) (m0 : ∀ j, ∫ ω, e j ω ∂P = 0) (m2 : ∀ j, ∫ ω, e j ω ^ 2 ∂P = v)
    (m4 : ∀ j, ∫ ω, (e j ω ^ 2 - v) ^ 2 ∂P ≤ κ * v ^ 2) {s : Ω → ℝ} (hs : MemLp s 2 P) (s0 : ∀ ω, 0 ≤ s ω)
    (hsv : ∫ ω, (s ω - v) ^ 2 ∂P ≤ κ' * v ^ 2 / Fintype.card J) {ph : Ω → ℝ} (hph : ∀ ω, 0 ≤ ph ω ∧ ph ω ≤ 1)
    (hbest : ∀ ω p, 0 ≤ p → p ≤ 1 →
      score w (fun j => ∑ k, u k j ^ 2) (fun j => a j + rest u (fun i => e i ω) j) (fun _ => s ω) (ph ω)
        ≤ score w (fun j => ∑ k, u k j ^ 2) (fun j => a j + rest u (fun i => e i ω) j) (fun _ => s ω) p)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫ ω, loss w (fun j => e j ω) (fun j => a j + rest u (fun i => e i ω) j) (ph ω) ∂P
      ≤ ∫ ω, loss w (fun j => e j ω) (fun j => a j + rest u (fun i => e i ω) j) p ∂P
        + v * ((2 * √(72 + 8 * κ) + 2 * √κ') * √(Fintype.card J) + 6 * Fintype.card q + 23 * (κ + κ')) := by
  set N : ℝ := (Fintype.card J : ℝ) with hN
  have N0 : 0 < N := by rw [hN]; exact_mod_cast hJ
  obtain ⟨j₀⟩ : Nonempty J := Fintype.card_pos_iff.1 hJ
  have hκ : 0 ≤ κ := by
    have := (integral_nonneg fun ω => sq_nonneg (e j₀ ω ^ 2 - v)).trans (m4 j₀)
    exact nonneg_of_mul_nonneg_left this (by positivity)
  have card : ∀ x : ℝ, ∑ _j : J, x = x * N := fun x => by simp [hN, mul_comm]
  have h2 : ∀ j, MemLp (e j) 2 P := fun j => (h4 j).mono_exponent (by norm_num)
  have hq : ∀ j, MemLp (fun ω => e j ω ^ 2 - v) 2 P := fun j => by
    have : MemLp (fun ω => e j ω ^ 2) 2 P := by
      have := ENNReal.holderTriple_four_four_two
      have := (h4 j).mul (h4 j) (p := 4) (q := 4) (r := 2)
      exact (memLp_congr_ae (.of_forall fun x => by simp [pow_two])).1 this
    exact this.sub (memLp_const v)
  -- the total noise
  obtain ⟨hS, hSv⟩ := sq_total hi h2 hq m2 m4
  rw [← hN] at hS hSv
  have hd : MemLp (fun ω => s ω - v) 2 P := hs.sub (memLp_const v)
  have ig3 : Integrable (fun ω => 2 * |s ω - v| * N) P := ((hd.integrable one_le_two).abs.const_mul 2).mul_const N
  have ig4a : Integrable (fun ω => (s ω - v) ^ 2 * N / v) P := (hd.integrable_sq.mul_const N).div_const v
  have ig4b : Integrable (fun ω => (∑ j, e j ω ^ 2 - v * N) ^ 2 / (v * N)) P := hS.integrable_sq.div_const _
  have h01 : ∀ j, 0 ≤ 1 - ∑ k, u k j ^ 2 ∧ 1 - ∑ k, u k j ^ 2 ≤ 1 := fun j =>
    ⟨by linarith [lev_le_one hu j], by linarith [sum_nonneg fun k (_ : k ∈ univ) => sq_nonneg (u k j)]⟩
  have key := integral_loss_le_gen (v := fun _ => v) (vm := v) (t := fun _ _ => v) hu hw a (fun _ => hv.le) (fun _ => le_rfl) hv.le hκ
    (hi.comp (fun _ y => (y, v)) fun j => by fun_prop) h2 m0 m2 hq (fun _ => by simp) m4 (s := fun _ => s) (fun _ => s0) hph hbest hp0 hp1
    (D := fun ω => 2 * |s ω - v| * N) (ρ := fun ω => 23 * ((s ω - v) ^ 2 * N / v + (∑ j, e j ω ^ 2 - v * N) ^ 2 / (v * N))) ig3
    ((integrable_add₂ ig4a ig4b).const_mul 23) (fun ω c c0 c1 => ?_) (fun ω => by positivity) fun ω hc => ?_
  · refine key.trans ?_
    rw [integral_const_mul, integral_mul_const, integral_const_mul, integral_add ig4a ig4b, integral_div, integral_div, integral_mul_const, card v]
    have f1 : √(v * (v * N)) = v * √N := by rw [← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_mul_self hv.le]
    have f3 : (∫ ω, |s ω - v| ∂P) * N ≤ v * √κ' * √N := by
      have k1 := integral_le_sqrt (P := P) (M := fun ω => |s ω - v|) hd.abs (B := κ' * v ^ 2 / N) (by simpa only [sq_abs] using hsv)
      refine (mul_le_mul_of_nonneg_right k1 N0.le).trans (le_of_eq ?_)
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul hκ', Real.sqrt_sq hv.le]
      have := (Real.sqrt_pos.2 N0).ne'
      field_simp
      rw [Real.sq_sqrt N0.le]
    have f4 : (∫ ω, (s ω - v) ^ 2 ∂P) * N / v ≤ κ' * v := by
      rw [le_div_iff₀ N0] at hsv
      rw [div_le_iff₀ hv]; linarith
    have f5 : (∫ ω, (∑ j, e j ω ^ 2 - v * N) ^ 2 ∂P) / (v * N) ≤ κ * v := by
      rw [div_le_iff₀ (by positivity)]; linarith
    rw [f1]
    linarith
  · have k1 : ∑ j, (c j * (s ω - v) - shrink w p j * (1 - ∑ k, u k j ^ 2) * (s ω - v)) ≤ ∑ _j : J, |s ω - v| := by
      refine sum_le_sum fun j _ => ?_
      have a0 := mul_nonneg (shrink_nonneg hw hp0 hp1 j) (h01 j).1
      have a1 := (mul_le_of_le_one_left (h01 j).1 (shrink_le_one hw hp0 hp1 j)).trans (h01 j).2
      rw [← sub_mul]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨by linarith [c0 j], by linarith [c1 j]⟩)
    rw [card] at k1; linarith
  · simp only [card] at hc ⊢
    set X := ∑ j, e j ω ^ 2
    set α := X / (v * N) - 1 with hα
    set β := s ω / v - 1 with hβ
    have eX : X = v * N * (1 + α) := by rw [hα]; field_simp; ring
    have es : s ω = v * (1 + β) := by rw [hβ]; field_simp; ring
    have E7 : 1 < α + β := by
      rw [eX, es] at hc
      have : v * N * 9 < v * N * (6 + 3 * α + 3 * β) := by nlinarith
      linarith [lt_of_mul_lt_mul_left this (by positivity)]
    have E8 : 8 + 2 * α + 4 * β ≤ 23 * (α ^ 2 + β ^ 2) := by nlinarith [sq_nonneg (α - β), sq_nonneg (23 * (β - α) - 1)]
    have E9 : 23 * ((s ω - v) ^ 2 * N / v + (X - v * N) ^ 2 / (v * N)) = v * N * (23 * (α ^ 2 + β ^ 2)) := by
      rw [eX, es]; field_simp; ring
    rw [E9]
    have := mul_le_mul_of_nonneg_left E8 (mul_nonneg hv.le N0.le)
    have : 0 ≤ 2 * |s ω - v| * N := by positivity
    rw [eX, es] at *
    linarith

/-! ### In the units of the tariff -/

/-- The one column of the volume-weighted average. -/
noncomputable def volCol (w : J → ℝ) : Unit → J → ℝ := fun _ j => √(w j) / √(∑ i, w i)

section Column
variable {w : J → ℝ} (hw : ∀ j, 0 < w j)
include hw

lemma volCol_sq (j : J) : ∑ l, volCol w l j ^ 2 = w j / ∑ i, w i := by
  simp [volCol, div_pow, Real.sq_sqrt (hw j).le, Real.sq_sqrt (sum_nonneg fun i (_ : i ∈ univ) => (hw i).le)]

lemma volCol_orth [Nonempty J] (k l : Unit) : ∑ j, volCol w k j * volCol w l j = if k = l then 1 else 0 := by
  have W0 : 0 < ∑ i, w i := sum_pos (fun j _ => hw j) univ_nonempty
  have := volCol_sq hw
  simp only [univ_unique, sum_singleton] at this
  simp only [volCol] at this ⊢
  simp only [← sq, this, ← sum_div, div_self W0.ne', ite_true]

/-- Own experience minus the average of the same data, in own-noise units. -/
lemma volCol_rest [Nonempty J] (μ ε : J → ℝ) (j : J) :
    √(w j) * (μ j - wAvg w μ) + rest (volCol w) (fun i => √(w i) * ε i) j = √(w j) * ((μ j + ε j) - wAvg w fun i => μ i + ε i) := by
  have W0 : 0 < ∑ i, w i := sum_pos (fun j _ => hw j) univ_nonempty
  have : ∑ i, √(w i) / √(∑ i, w i) * (√(w i) * ε i) = (∑ i, w i * ε i) / √(∑ i, w i) := by
    rw [sum_div]; refine sum_congr rfl fun i _ => ?_
    nth_rewrite 3 [← Real.sq_sqrt (hw i).le]; ring
  simp only [rest, volCol, univ_unique, sum_singleton, this, wAvg, mul_add, sum_add_distrib]
  rw [div_mul_div_comm, ← sq, Real.sq_sqrt W0.le]; ring

end Column

/-- The credibility rate at `k = (1 − p)/p` towards the reference `m`. -/
noncomputable def rateP (w y : J → ℝ) (m : ℝ) (p : ℝ) (j : J) : ℝ := y j - shrink w p j * (y j - m)

/-- The unbiased score of the rates with the volume-weighted average: what the actuary computes for each `k`. -/
noncomputable def volScore (w y : J → ℝ) (s p : ℝ) : ℝ :=
  ∑ j, w j * (rateP w y (wAvg w y) p j - y j) ^ 2 - 2 * s * ∑ j, shrink w p j * (1 - w j / ∑ i, w i)

/-- **Choosing `k` by the unbiased score, with the volume-weighted average of the same data.** Cohort `j` has volume `w j`, any level `μ j` and independent noise
`ε j` with mean zero and variance `v/w j`, any claims law with `Var(w ε²) ≤ κv²`; `s` estimates `v` from any data with `E(s − v)² ≤ κ'v²/J`. The mean total
error of the rates with the score-chosen `k` is at most that of **every** fixed `k`, plus `√J` cohorts' noise times a constant that depends on `κ, κ'` only. -/
theorem integral_volScore_le {w μ : J → ℝ} (hw : ∀ j, 0 < w j) (hv : 0 < v) (hκ' : 0 ≤ κ') (hJ : 0 < Fintype.card J) {ε : J → Ω → ℝ}
    (hi : iIndepFun ε P) (h4 : ∀ j, MemLp (ε j) 4 P) (m0 : ∀ j, ∫ ω, ε j ω ∂P = 0) (m2 : ∀ j, ∫ ω, ε j ω ^ 2 ∂P = v / w j)
    (m4 : ∀ j, ∫ ω, (w j * ε j ω ^ 2 - v) ^ 2 ∂P ≤ κ * v ^ 2) {s : Ω → ℝ} (hs : MemLp s 2 P) (s0 : ∀ ω, 0 ≤ s ω)
    (hsv : ∫ ω, (s ω - v) ^ 2 ∂P ≤ κ' * v ^ 2 / Fintype.card J) {ph : Ω → ℝ} (hph : ∀ ω, 0 ≤ ph ω ∧ ph ω ≤ 1)
    (hbest : ∀ ω p, 0 ≤ p → p ≤ 1 → volScore w (fun j => μ j + ε j ω) (s ω) (ph ω) ≤ volScore w (fun j => μ j + ε j ω) (s ω) p)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫ ω, ∑ j, w j * (rateP w (fun j => μ j + ε j ω) (wAvg w fun j => μ j + ε j ω) (ph ω) j - μ j) ^ 2 ∂P
      ≤ ∫ ω, ∑ j, w j * (rateP w (fun j => μ j + ε j ω) (wAvg w fun j => μ j + ε j ω) p j - μ j) ^ 2 ∂P
        + v * ((2 * √(72 + 8 * κ) + 2 * √κ') * √(Fintype.card J) + 6 + 23 * (κ + κ')) := by
  obtain ⟨j₀⟩ : Nonempty J := Fintype.card_pos_iff.1 hJ
  have W0 : 0 < ∑ i, w i := sum_pos (fun j _ => hw j) ⟨j₀, mem_univ _⟩
  set W := ∑ i, w i with hW
  have sq' : ∀ j, √(w j) ^ 2 = w j := fun j => Real.sq_sqrt (hw j).le
  have sW : √W ^ 2 = W := Real.sq_sqrt W0.le
  have W1 := (Real.sqrt_pos.2 W0).ne'
  let u : Unit → J → ℝ := fun _ j => √(w j) / √W
  have uu : ∀ j, ∑ k, u k j ^ 2 = w j / W := fun j => by simp [u, div_pow, sq', sW]
  have hx : ∀ j ω, √(w j) * (μ j - wAvg w μ) + rest u (fun i => √(w i) * ε i ω) j
      = √(w j) * ((μ j + ε j ω) - wAvg w fun j => μ j + ε j ω) := fun j ω => by
    have : ∑ i, √(w i) / √W * (√(w i) * ε i ω) = (∑ i, w i * ε i ω) / √W := by
      rw [sum_div]; refine sum_congr rfl fun i _ => ?_
      rw [← sq' i]; simp only [Real.sqrt_sq (Real.sqrt_nonneg _)]; ring
    simp only [rest, u, univ_unique, sum_singleton, this, wAvg, mul_add, sum_add_distrib, ← hW]
    rw [div_mul_div_comm, ← sq, sW]; ring
  have hsc : ∀ ω p, score w (fun j => ∑ k, u k j ^ 2) (fun j => √(w j) * (μ j - wAvg w μ) + rest u (fun i => √(w i) * ε i ω) j) (fun _ => s ω) p
      = volScore w (fun j => μ j + ε j ω) (s ω) p := fun ω p => by
    simp only [score, volScore, hx, uu, rateP]
    congr 1
    · refine sum_congr rfl fun j _ => ?_
      nth_rewrite 2 [← sq' j]; ring
    · rw [mul_assoc, mul_sum (a := s ω)]; congr 1; exact sum_congr rfl fun j _ => by ring
  have hlo : ∀ ω p, loss w (fun j => √(w j) * ε j ω) (fun j => √(w j) * (μ j - wAvg w μ) + rest u (fun i => √(w i) * ε i ω) j) p
      = ∑ j, w j * (rateP w (fun j => μ j + ε j ω) (wAvg w fun j => μ j + ε j ω) p j - μ j) ^ 2 := fun ω p => by
    simp only [loss, hx, rateP]
    refine sum_congr rfl fun j _ => ?_
    nth_rewrite 3 [← sq' j]; ring
  have key := integral_loss_le (u := u) (e := fun j ω => √(w j) * ε j ω) (κ := κ) (κ' := κ') (s := s) (ph := ph) (p := p) (v := v)
    (fun k l => by simp only [u, ← sq, div_pow, sq', sW, ← sum_div, ← hW, div_self W0.ne', ite_true]) hw
    (fun j => √(w j) * (μ j - wAvg w μ)) hv hκ' hJ (hi.comp (fun j y => √(w j) * y) fun j => by fun_prop)
    (fun j => (h4 j).const_mul _) (fun j => by rw [integral_const_mul, m0, mul_zero])
    (fun j => by simp only [mul_pow, sq']; rw [integral_const_mul, m2, mul_div_cancel₀ _ (hw j).ne'])
    (fun j => by simpa only [mul_pow, sq'] using m4 j) hs s0 hsv hph
    (fun ω p h h' => by rw [hsc, hsc]; exact hbest ω p h h') hp0 hp1
  simpa only [hlo, Fintype.card_unit, Nat.cast_one, mul_one] using key

/-- **The same with a given tariff** `t j` (or any reference not fitted on these data): no own weight in the reference, and no term for fitting it. -/
theorem integral_tariffScore_le {w μ t : J → ℝ} (hw : ∀ j, 0 < w j) (hv : 0 < v) (hκ' : 0 ≤ κ') (hJ : 0 < Fintype.card J) {ε : J → Ω → ℝ}
    (hi : iIndepFun ε P) (h4 : ∀ j, MemLp (ε j) 4 P) (m0 : ∀ j, ∫ ω, ε j ω ∂P = 0) (m2 : ∀ j, ∫ ω, ε j ω ^ 2 ∂P = v / w j)
    (m4 : ∀ j, ∫ ω, (w j * ε j ω ^ 2 - v) ^ 2 ∂P ≤ κ * v ^ 2) {s : Ω → ℝ} (hs : MemLp s 2 P) (s0 : ∀ ω, 0 ≤ s ω)
    (hsv : ∫ ω, (s ω - v) ^ 2 ∂P ≤ κ' * v ^ 2 / Fintype.card J) {ph : Ω → ℝ} (hph : ∀ ω, 0 ≤ ph ω ∧ ph ω ≤ 1)
    (hbest : ∀ ω p, 0 ≤ p → p ≤ 1 →
      ∑ j, w j * (shrink w (ph ω) j * (μ j + ε j ω - t j)) ^ 2 - 2 * s ω * ∑ j, shrink w (ph ω) j
        ≤ ∑ j, w j * (shrink w p j * (μ j + ε j ω - t j)) ^ 2 - 2 * s ω * ∑ j, shrink w p j)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫ ω, ∑ j, w j * (μ j + ε j ω - shrink w (ph ω) j * (μ j + ε j ω - t j) - μ j) ^ 2 ∂P
      ≤ ∫ ω, ∑ j, w j * (μ j + ε j ω - shrink w p j * (μ j + ε j ω - t j) - μ j) ^ 2 ∂P
        + v * ((2 * √(72 + 8 * κ) + 2 * √κ') * √(Fintype.card J) + 23 * (κ + κ')) := by
  have sq' : ∀ j, √(w j) ^ 2 = w j := fun j => Real.sq_sqrt (hw j).le
  let u : Empty → J → ℝ := fun k _ => k.elim
  have hsc : ∀ ω p, score w (fun j => ∑ k, u k j ^ 2) (fun j => √(w j) * (μ j - t j) + rest u (fun i => √(w i) * ε i ω) j) (fun _ => s ω) p
      = ∑ j, w j * (shrink w p j * (μ j + ε j ω - t j)) ^ 2 - 2 * s ω * ∑ j, shrink w p j := fun ω p => by
    simp only [score, rest, univ_eq_empty, sum_empty, sub_zero, mul_one]
    congr 1
    · refine sum_congr rfl fun j _ => ?_
      nth_rewrite 3 [← sq' j]; ring
    · rw [mul_assoc, mul_sum (a := s ω)]; congr 1; exact sum_congr rfl fun j _ => by ring
  have hlo : ∀ ω p, loss w (fun j => √(w j) * ε j ω) (fun j => √(w j) * (μ j - t j) + rest u (fun i => √(w i) * ε i ω) j) p
      = ∑ j, w j * (μ j + ε j ω - shrink w p j * (μ j + ε j ω - t j) - μ j) ^ 2 := fun ω p => by
    simp only [loss, rest, univ_eq_empty, sum_empty, sub_zero]
    refine sum_congr rfl fun j _ => ?_
    nth_rewrite 4 [← sq' j]; ring
  have key := integral_loss_le (u := u) (e := fun j ω => √(w j) * ε j ω) (κ := κ) (κ' := κ') (s := s) (ph := ph) (p := p) (v := v)
    (fun k => k.elim) hw (fun j => √(w j) * (μ j - t j)) hv hκ' hJ (hi.comp (fun j y => √(w j) * y) fun j => by fun_prop)
    (fun j => (h4 j).const_mul _) (fun j => by rw [integral_const_mul, m0, mul_zero])
    (fun j => by simp only [mul_pow, sq']; rw [integral_const_mul, m2, mul_div_cancel₀ _ (hw j).ne'])
    (fun j => by simpa only [mul_pow, sq'] using m4 j) hs s0 hsv hph
    (fun ω p h h' => by rw [hsc, hsc]; exact hbest ω p h h') hp0 hp1
  simpa only [hlo, Fintype.card_empty, Nat.cast_zero, mul_zero, add_zero] using key

end Credibility.KPrice
