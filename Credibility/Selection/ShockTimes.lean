import Credibility.Selection.GainChosen
import Credibility.Selection.ShockPrice
import Credibility.Selection.TablePrice
/-!
# A year shock that multiplies the claims, and rates that keep the total (Finding 181)

Own means `y = (1 + ξ)μ + ε`, one shock `ξ` for all cohorts. `balanced` adds one constant to all rates so that they pay for the same total as own experience.
* `balanced_price_le`, `mean_abs_shock_le`: `k` chosen by the score, then balanced, loses to own experience at most the price without a shock, one cohort's noise, and `2√2·φ·√(A·V)`: `φ²` the shock's mean square,
  `A = Σw(μ − μ̄)²` the levels' spread, `V` own experience's noise. No condition on volumes against levels.
* `balanced_gain_ge`, `balanced_gain_mean_ge`: with fixed credibilities the shock never lowers the balanced rates' mean gain. `balanced_gain_shown`: Finding 173's test, its middle term divided by `(1 − g)²`, given any shock `ξ ≥ −g`.
-/

open Finset MeasureTheory ProbabilityTheory

open Credibility.SpreadPrice (wAvg)

namespace Credibility.KPrice

open Credibility.GainShown

variable {J : Type*} [Fintype J] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **In every data set.** `z` the shock: against the levels `μ`, the balanced rates `r` differ from own experience by what `r` and own experience differ by against the shocked levels `(1 + z)μ`, a term in the one
number `Σwε`, and `z` times the adjustments' product with the levels' differences. The levels' average does not enter. -/
lemma balanced_loss_eq {w : J → ℝ} (hW : ∑ j, w j ≠ 0) (μ ε r : J → ℝ) (z : ℝ) :
    ∑ j, w j * (balanced w (fun j => (1 + z) * μ j + ε j) r j - μ j) ^ 2 = ∑ j, w j * ((1 + z) * μ j + ε j - μ j) ^ 2
      + (∑ j, w j * (r j - (1 + z) * μ j) ^ 2 - ∑ j, w j * ε j ^ 2) - 2 * z * ∑ j, w j * ((μ j - wAvg w μ) * ((1 + z) * μ j + ε j - r j))
      + (2 * ((∑ j, w j * ((1 + z) * μ j + ε j - r j)) / ∑ i, w i) * ∑ j, w j * ε j - (∑ i, w i) * ((∑ j, w j * ((1 + z) * μ j + ε j - r j)) / ∑ i, w i) ^ 2) := by
  set W := ∑ j, w j with hWd
  set d : J → ℝ := fun j => (1 + z) * μ j + ε j - r j with hd
  have er : ∀ j, r j = (1 + z) * μ j + ε j - d j := fun j => by simp only [hd]; ring
  set D := (∑ j, w j * d j) / W with hD
  have hDW : ∑ j, w j * d j = D * W := (div_mul_cancel₀ _ hW).symm
  have hm : ∑ j, w j * μ j = wAvg w μ * W := by simp only [wAvg]; rw [div_mul_cancel₀ _ hW]
  have e1 : ∀ j, w j * (balanced w (fun j => (1 + z) * μ j + ε j) r j - μ j) ^ 2 = w j * ((1 + z) * μ j + ε j - μ j) ^ 2 + (w j * (r j - (1 + z) * μ j) ^ 2 - w j * ε j ^ 2)
      - 2 * z * (w j * (μ j * d j)) + 2 * z * D * (w j * μ j) + 2 * D * (w j * ε j) + D ^ 2 * w j - 2 * D * (w j * d j) := fun j => by
    have : balanced w (fun j => (1 + z) * μ j + ε j) r j = r j + D := rfl
    rw [this, er]; ring
  have e2 : ∑ j, w j * ((μ j - wAvg w μ) * d j) = ∑ j, w j * (μ j * d j) - wAvg w μ * (D * W) := by
    rw [← hDW, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
  simp only [e1, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [e2, hm, hDW, ← hWd]; ring

/-- **Choose `k` by the score, then balance the total: safe under a shock that multiplies the claims.** Given the shock `z`; `t` own noise estimates as in `integral_ownScore_law_le`, `s` the ones used. The rule
only has to score no worse than own experience. Loss against `μ`, the levels without the shock. -/
theorem balanced_price_le [DecidableEq J] [Nonempty J] {κ : ℝ} {w μ v : J → ℝ} {vm δ w₁ : ℝ} (h1 : 0 < w₁) (hlo : ∀ j, w₁ ≤ w j) (hhi : ∀ j, (1 - δ) * w j ≤ w₁) (d0 : 0 ≤ δ) (d1 : δ < 1)
    (hv : ∀ j, 0 ≤ v j) (hvm : ∀ j, v j ≤ vm) (hm : 0 ≤ vm) (hκ : 0 ≤ κ) {ε t : J → Ω → ℝ} (hi : iIndepFun (fun j ω => (ε j ω, t j ω)) P) (h2 : ∀ j, MemLp (ε j) 2 P)
    (m0 : ∀ j, ∫ ω, ε j ω ∂P = 0) (m2 : ∀ j, ∫ ω, ε j ω ^ 2 ∂P = v j / w j) (hq : ∀ j, MemLp (fun ω => w j * ε j ω ^ 2 - t j ω) 2 P) (t0 : ∀ j ω, 0 ≤ t j ω)
    (tm : ∀ j, ∫ ω, t j ω ∂P = v j) (m4 : ∀ j, ∫ ω, (w j * ε j ω ^ 2 - t j ω) ^ 2 ∂P ≤ κ * v j ^ 2)
    {s : J → Ω → ℝ} (s0 : ∀ j ω, 0 ≤ s j ω) (st : ∀ ω, ∑ j, s j ω ≤ ∑ j, t j ω) (z : ℝ) {ph : Ω → ℝ} (mp : Measurable ph) (hph : ∀ ω, 0 ≤ ph ω ∧ ph ω ≤ 1)
    (hown : ∀ ω, ownScore w (fun j => (1 + z) * μ j + ε j ω) (fun j => s j ω) (ph ω) ≤ ownScore w (fun j => (1 + z) * μ j + ε j ω) (fun j => s j ω) 1)
    {F : Ω → ℝ} (iF : Integrable F P) (hF : ∀ ω, 2 * ∑ j, shrink w (ph ω) j * (1 - w j / ∑ i, w i) * (s j ω - t j ω) ≤ F ω) :
    ∫ ω, ∑ j, w j * (balanced w (fun j => (1 + z) * μ j + ε j ω) (rateP w (fun j => (1 + z) * μ j + ε j ω) (wAvg w fun j => (1 + z) * μ j + ε j ω) (ph ω)) j - μ j) ^ 2 ∂P
      ≤ ∫ ω, ∑ j, w j * ((1 + z) * μ j + ε j ω - μ j) ^ 2 ∂P + lawCost δ κ * √(vm * ∑ j, v j) + 7 * vm + ∫ ω, F ω ∂P
        + 2 * √2 * |z| * √((∑ j, w j * (μ j - wAvg w μ) ^ 2) * ∑ j, v j) := by
  have hw : ∀ j, 0 < w j := fun j => h1.trans_le (hlo j)
  have W0 : 0 < ∑ j, w j := sum_pos (fun j _ => hw j) univ_nonempty
  set A := ∑ j, w j * (μ j - wAvg w μ) ^ 2 with hA
  set V := ∑ j, v j with hV
  have it : ∀ j, Integrable (t j) P := fun j => by
    refine (((h2 j).integrable_sq.const_mul (w j)).sub ((hq j).integrable one_le_two)).congr (.of_forall fun ω => ?_)
    simp only [Pi.sub_apply]; ring
  have av : ∀ j, (1 + z) * μ j + 0 - μ j - wAvg w (fun j => (1 + z) * μ j + 0 - μ j) = z * (μ j - wAvg w μ) := fun j => by
    have : wAvg w (fun j => (1 + z) * μ j + 0 - μ j) = z * wAvg w μ := by
      simp only [wAvg, ← mul_div_assoc, mul_sum]; congr 1; exact sum_congr rfl fun j _ => by ring
    rw [this]; ring
  have key := balanced_table_price_le (m := fun j => (1 + z) * μ j) (η := fun _ _ => 0) (b := fun j _ => μ j) (s := s) (S := V) (H := 0) (G := z ^ 2 * A) (ph := ph) (N := F)
    h1 hlo hhi d0 d1 hv hvm hm hκ hi h2 m0 m2 hq t0 tm m4 s0 (integrable_finsetSum _ fun j _ => it j) st (fun _ => memLp_const _) (fun _ => memLp_const _)
    (by rw [integral_finsetSum _ fun j _ => it j]; simp only [tm, hV, le_refl]) (by simp)
    (by simp only [av, integral_const, probReal_univ, one_smul, hA, mul_sum]; exact le_of_eq (sum_congr rfl fun j _ => by ring)) mp hph (by simpa only [add_zero] using hown) iF hF
  simp only [add_zero, Real.sqrt_zero, mul_zero] at key
  refine key.trans (le_of_eq ?_)
  rw [lawCost, Real.sqrt_mul (sq_nonneg z), Real.sqrt_sq_eq_abs, Real.sqrt_mul zero_le_two, Real.sqrt_mul hm, Real.sqrt_mul hm, Real.sqrt_mul (sum_nonneg fun j _ => mul_nonneg (hw j).le (sq_nonneg _))]
  ring

/-- **Over the shock too**: `D z` the mean loss over own experience's given the shock `z`, at most `B + b|z|` as in `balanced_price_le`; `φ²` the shock's mean square. -/
lemma mean_abs_shock_le {ν : Measure ℝ} [IsProbabilityMeasure ν] (h2 : MemLp (fun z : ℝ => z) 2 ν) {D : ℝ → ℝ} {B b : ℝ} (B0 : 0 ≤ B) (b0 : 0 ≤ b) (hD : ∀ z, D z ≤ B + b * |z|) :
    ∫ z, D z ∂ν ≤ B + b * √(∫ z, z ^ 2 ∂ν) := by
  by_cases h : Integrable D ν
  · have i1 : Integrable (fun z : ℝ => |z|) ν := (h2.integrable one_le_two).abs
    refine (integral_mono h (integrable_add₂ (integrable_const B) (i1.const_mul b)) hD).trans ?_
    rw [integral_add (integrable_const B) (i1.const_mul b), integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
    have : ∫ z, |z| ∂ν ≤ √(∫ z, z ^ 2 ∂ν) := integral_le_sqrt h2.abs (le_of_eq (by simp only [Pi.abs_apply, sq_abs]))
    linarith [mul_le_mul_of_nonneg_left this b0]
  · rw [integral_undef h]; positivity

/-! ### Fixed credibilities: the gain under a shock -/

variable [DecidableEq J] [Nonempty J] {w μ c : J → ℝ} {ε : J → Ω → ℝ} {v : ℝ}

/-- The adjustments' weighted distance `Σc²w(μ − μ̄)²`, what credibility loses in bias. -/
noncomputable def spreadLoss (w c μ : J → ℝ) : ℝ := ∑ j, c j ^ 2 * (w j * (μ j - wAvg w μ) ^ 2)

omit [DecidableEq J] [Nonempty J] in
lemma spreadLoss_scale (a : ℝ) (w c μ : J → ℝ) : spreadLoss w c (fun j => a * μ j) = a ^ 2 * spreadLoss w c μ := by
  have : wAvg w (fun j => a * μ j) = a * wAvg w μ := by
    simp only [wAvg, ← mul_div_assoc, mul_sum]; congr 1; exact sum_congr rfl fun j _ => by ring
  simp only [spreadLoss, this, mul_sum]; exact sum_congr rfl fun j _ => by ring

/-- **Given the shock `z`, the balanced rates' mean gain**, fixed credibilities `c`: at least 173's formula at the shocked levels plus what balancing saves. Any claims law. -/
theorem balanced_gain_ge (hw : ∀ j, 0 < w j) (h2 : ∀ j, MemLp (ε j) 2 P) (m0 : ∀ j, ∫ ω, ε j ω ∂P = 0) (cov : ∀ i j, ∫ ω, ε i ω * ε j ω ∂P = if i = j then v / w j else 0) (z : ℝ) :
    v * ∑ j, (2 * c j - c j ^ 2) * (1 - w j / ∑ i, w i) - (1 + z) ^ 2 * spreadLoss w c μ + 2 * z * (1 + z) * ∑ j, c j * (w j * (μ j - wAvg w μ) ^ 2)
      ≤ ∫ ω, ∑ j, w j * ((1 + z) * μ j + ε j ω - μ j) ^ 2 ∂P
        - ∫ ω, ∑ j, w j * (balanced w (fun j => (1 + z) * μ j + ε j ω) (fun j => (1 + z) * μ j + ε j ω - c j * ((1 + z) * μ j + ε j ω - wAvg w fun i => (1 + z) * μ i + ε i ω)) j - μ j) ^ 2 ∂P := by
  have W0 : 0 < ∑ j, w j := sum_pos (fun j _ => hw j) univ_nonempty
  set W := ∑ j, w j with hW
  set S := ∑ j, (2 * c j - c j ^ 2) * (1 - w j / W) with hS
  have e2 : ∀ j, MemLp (fun ω => √(w j) * ε j ω) 2 P := fun j => (h2 j).const_mul _
  have e0 : ∀ j, ∫ ω, √(w j) * ε j ω ∂P = 0 := fun j => by rw [integral_const_mul, m0, mul_zero]
  have ec : ∀ i j, ∫ ω, √(w i) * ε i ω * (√(w j) * ε j ω) ∂P = if i = j then v else 0 := fun i j => by
    have : ∀ ω, √(w i) * ε i ω * (√(w j) * ε j ω) = √(w i) * √(w j) * (ε i ω * ε j ω) := fun ω => by ring
    simp only [this, integral_const_mul, cov]
    split_ifs with h
    · subst h; rw [Real.mul_self_sqrt (hw i).le, mul_div_cancel₀ _ (hw i).ne']
    · simp
  -- the gain at the shocked levels
  have g := integral_gain (u := volCol w) (volCol_orth hw) e2 e0 ec c 0 fun j => √(w j) * ((1 + z) * μ j - wAvg w fun j => (1 + z) * μ j)
  have e : gain c 0 (fun j => √(w j) * ((1 + z) * μ j - wAvg w fun j => (1 + z) * μ j)) (fun j => ∑ l, volCol w l j ^ 2) v = v * S - (1 + z) ^ 2 * spreadLoss w c μ := by
    rw [← spreadLoss_scale]
    simp only [gain, volCol_sq hw, Pi.zero_apply, mul_zero, zero_pow two_ne_zero, sub_zero, mul_pow, Real.sq_sqrt (hw _).le, spreadLoss, hS, hW]
  rw [e] at g
  simp only [volCol_err hw _ (fun j => (1 + z) * μ j)] at g
  -- the parts of one data set
  set m : Ω → ℝ := fun ω => wAvg w fun i => (1 + z) * μ i + ε i ω with hm
  set N : Ω → ℝ := fun ω => ∑ i, w i * ε i ω with hN
  set d : J → Ω → ℝ := fun j ω => c j * ((1 + z) * μ j + ε j ω - m ω) with hd
  set D : Ω → ℝ := fun ω => (∑ j, w j * d j ω) / W with hD
  have N2 : MemLp N 2 P := memLp_finsetSum univ fun i _ => (h2 i).const_mul _
  have me : ∀ ω, m ω = (1 + z) * wAvg w μ + N ω / W := fun ω => by
    simp only [hm, hN, wAvg, mul_add, sum_add_distrib, add_div, ← hW]; congr 1
    rw [← mul_div_assoc, mul_sum]; congr 1; exact sum_congr rfl fun j _ => by ring
  have NW : MemLp (fun ω => N ω / W) 2 P := by simpa only [div_eq_mul_inv] using N2.mul_const W⁻¹
  have m2 : MemLp m 2 P := by
    simp only [funext me]; exact (memLp_const _).add NW
  have y2 : ∀ j, MemLp (fun ω => (1 + z) * μ j + ε j ω) 2 P := fun j => (memLp_const _).add (h2 j)
  have d2 : ∀ j, MemLp (d j) 2 P := fun j => ((y2 j).sub m2).const_mul _
  have D2 : MemLp D 2 P := by simpa only [hD, div_eq_mul_inv] using (memLp_finsetSum univ fun j _ => (d2 j).const_mul (w j)).mul_const W⁻¹
  have N0 : ∫ ω, N ω ∂P = 0 := by simp only [hN]; rw [integral_finsetSum _ fun j _ => ((h2 j).integrable one_le_two).const_mul _]; simp [integral_const_mul, m0]
  have jN : ∀ j, ∫ ω, ε j ω * N ω ∂P = v := fun j => by
    have : ∀ ω, ε j ω * N ω = ∑ i, w i * (ε j ω * ε i ω) := fun ω => by rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    simp only [this]
    rw [integral_finsetSum _ fun i _ => (integrable_mul₂ (h2 j) (h2 i)).const_mul _]
    simp only [integral_const_mul, cov, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
    exact mul_div_cancel₀ _ (hw j).ne'
  have NN : ∫ ω, N ω * N ω ∂P = W * v := by
    have : ∀ ω, N ω * N ω = ∑ i, w i * (ε i ω * N ω) := fun ω => by nth_rewrite 1 [hN]; simp only [sum_mul]; exact sum_congr rfl fun i _ => by ring
    simp only [this]
    rw [integral_finsetSum _ fun i _ => (integrable_mul₂ (h2 i) N2).const_mul _]
    simp only [integral_const_mul, jN, ← sum_mul, hW]
  have dN : ∀ j, ∫ ω, d j ω * N ω ∂P = 0 := fun j => by
    have : ∀ ω, d j ω * N ω = c j * ((1 + z) * (μ j - wAvg w μ)) * N ω + c j * (ε j ω * N ω) - c j / W * (N ω * N ω) := fun ω => by simp only [hd, me]; field_simp; ring
    simp only [this]
    have i1 := (N2.integrable one_le_two).const_mul (c j * ((1 + z) * (μ j - wAvg w μ)))
    have i2 := (integrable_mul₂ (h2 j) N2).const_mul (c j)
    have i3 := (integrable_mul₂ N2 N2).const_mul (c j / W)
    rw [integral_sub (integrable_add₂ i1 i2) i3, integral_add i1 i2, integral_const_mul, integral_const_mul, integral_const_mul, N0, jN, NN]
    field_simp; ring
  have DN : ∫ ω, D ω * N ω ∂P = 0 := by
    have : ∀ ω, D ω * N ω = ∑ j, w j / W * (d j ω * N ω) := fun ω => by
      simp only [hD]; rw [div_mul_eq_mul_div, sum_mul, sum_div]; exact sum_congr rfl fun j _ => by ring
    simp only [this]
    rw [integral_finsetSum _ fun j _ => (integrable_mul₂ (d2 j) N2).const_mul _]; simp [integral_const_mul, dN]
  have Ed : ∀ j, ∫ ω, d j ω ∂P = c j * ((1 + z) * (μ j - wAvg w μ)) := fun j => by
    have : ∀ ω, d j ω = c j * ((1 + z) * (μ j - wAvg w μ)) + c j * ε j ω - c j / W * N ω := fun ω => by simp only [hd, me]; ring
    simp only [this]
    have i1 := ((h2 j).integrable one_le_two).const_mul (c j)
    rw [integral_sub (integrable_add₂ (integrable_const _) i1) ((N2.integrable one_le_two).const_mul _), integral_add (integrable_const _) i1, integral_const_mul (c j) (fun ω => ε j ω), integral_const_mul (c j / W), N0, m0]
    simp
  set T : Ω → ℝ := fun ω => ∑ j, w j * ((μ j - wAvg w μ) * d j ω) with hT
  have iT : Integrable T P := integrable_finsetSum _ fun j _ => (((d2 j).integrable one_le_two).const_mul _).const_mul _
  have ET : ∫ ω, T ω ∂P = (1 + z) * ∑ j, c j * (w j * (μ j - wAvg w μ) ^ 2) := by
    simp only [hT]; rw [integral_finsetSum _ fun j _ => (((d2 j).integrable one_le_two).const_mul _).const_mul _, mul_sum]
    simp only [integral_const_mul, Ed]; exact sum_congr rfl fun j _ => by ring
  set r : Ω → J → ℝ := fun ω j => (1 + z) * μ j + ε j ω - c j * ((1 + z) * μ j + ε j ω - m ω) with hr
  have r2 : ∀ j, MemLp (fun ω => r ω j) 2 P := fun j => (y2 j).sub (d2 j)
  have eq : ∀ ω, ∑ j, w j * (balanced w (fun j => (1 + z) * μ j + ε j ω) (r ω) j - μ j) ^ 2 = ∑ j, w j * ((1 + z) * μ j + ε j ω - μ j) ^ 2
      + (∑ j, w j * (r ω j - (1 + z) * μ j) ^ 2 - ∑ j, w j * ε j ω ^ 2) - 2 * z * T ω + 2 * (D ω * N ω) - W * D ω ^ 2 := fun ω => by
    have k := balanced_loss_eq W0.ne' μ (fun j => ε j ω) (r ω) z
    have k1 : ∀ j, (1 + z) * μ j + ε j ω - r ω j = d j ω := fun j => by simp only [hr, hd]; ring
    simp only [k1] at k
    rw [k]; simp only [hT, hD, hN, ← hW]; ring
  have i1 : Integrable (fun ω => ∑ j, w j * ((1 + z) * μ j + ε j ω - μ j) ^ 2) P := integrable_finsetSum _ fun j _ => ((y2 j).sub (memLp_const _)).integrable_sq.const_mul _
  have i2 : Integrable (fun ω => ∑ j, w j * (r ω j - (1 + z) * μ j) ^ 2) P := integrable_finsetSum _ fun j _ => ((r2 j).sub (memLp_const _)).integrable_sq.const_mul _
  have i3 : Integrable (fun ω => ∑ j, w j * ε j ω ^ 2) P := integrable_finsetSum _ fun j _ => (h2 j).integrable_sq.const_mul _
  have i4 := iT.const_mul (2 * z)
  have i5 := (integrable_mul₂ D2 N2).const_mul 2
  have i6 := D2.integrable_sq.const_mul W
  have a1 := integrable_add₂ i1 (integrable_sub₂ i2 i3)
  have a2 := integrable_sub₂ a1 i4
  have a3 := integrable_add₂ a2 i5
  change _ ≤ ∫ ω, _ ∂P - ∫ ω, ∑ j, w j * (balanced w (fun j => (1 + z) * μ j + ε j ω) (r ω) j - μ j) ^ 2 ∂P
  simp only [eq]
  rw [integral_sub a3 i6, integral_add a2 i5, integral_sub a1 i4, integral_add i1 (integrable_sub₂ i2 i3), integral_sub i2 i3, integral_const_mul (2 * z), integral_const_mul 2, integral_const_mul W, ET, DN]
  have sq0 : 0 ≤ W * ∫ ω, D ω ^ 2 ∂P := mul_nonneg W0.le (integral_nonneg fun ω => sq_nonneg _)
  have g' : ∫ ω, ∑ j, w j * ε j ω ^ 2 ∂P - ∫ ω, ∑ j, w j * (r ω j - (1 + z) * μ j) ^ 2 ∂P = v * S - (1 + z) ^ 2 * spreadLoss w c μ := by
    rw [← g]; simp only [Pi.zero_apply, zero_mul, sub_zero, add_sub_cancel_left, hr, hm]
  linarith

/-- **Averaged over the shock** (mean zero, mean square `φ²`): never less than 173's mean gain without a shock, `vS − Σc²w(μ − μ̄)²`, for credibilities in `[0, 1]`. -/
theorem balanced_gain_mean_ge {ν : Measure ℝ} [IsProbabilityMeasure ν] (hw : ∀ j, 0 < w j) (h2 : ∀ j, MemLp (ε j) 2 P) (m0 : ∀ j, ∫ ω, ε j ω ∂P = 0)
    (cov : ∀ i j, ∫ ω, ε i ω * ε j ω ∂P = if i = j then v / w j else 0) (c0 : ∀ j, 0 ≤ c j) (c1 : ∀ j, c j ≤ 1) (hz : MemLp (fun z : ℝ => z) 2 ν) (z0 : ∫ z, z ∂ν = 0)
    {G : ℝ → ℝ} (iG : Integrable G ν) (hG : ∀ z, G z = ∫ ω, ∑ j, w j * ((1 + z) * μ j + ε j ω - μ j) ^ 2 ∂P
        - ∫ ω, ∑ j, w j * (balanced w (fun j => (1 + z) * μ j + ε j ω) (fun j => (1 + z) * μ j + ε j ω - c j * ((1 + z) * μ j + ε j ω - wAvg w fun i => (1 + z) * μ i + ε i ω)) j - μ j) ^ 2 ∂P) :
    v * ∑ j, (2 * c j - c j ^ 2) * (1 - w j / ∑ i, w i) - spreadLoss w c μ + spreadLoss w c μ * ∫ z, z ^ 2 ∂ν ≤ ∫ z, G z ∂ν := by
  set S := ∑ j, (2 * c j - c j ^ 2) * (1 - w j / ∑ i, w i)
  set B := spreadLoss w c μ with hB
  set R := ∑ j, c j * (w j * (μ j - wAvg w μ) ^ 2) with hR
  have BR : B ≤ R := sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (by nlinarith [c0 j, c1 j]) (mul_nonneg (hw j).le (sq_nonneg _))
  have i1 : Integrable (fun z : ℝ => (2 * R - 2 * B) * z) ν := (hz.integrable one_le_two).const_mul _
  have i2 : Integrable (fun z : ℝ => (2 * R - B) * z ^ 2) ν := hz.integrable_sq.const_mul _
  have k := integral_mono (integrable_add₂ (integrable_add₂ (integrable_const (v * S - B)) i1) i2) iG fun z => by
    have := balanced_gain_ge (μ := μ) (c := c) hw h2 m0 cov z
    rw [hG]; refine le_trans (le_of_eq ?_) this; ring
  rw [integral_add (integrable_add₂ (integrable_const _) i1) i2, integral_add (integrable_const _) i1, integral_const_mul, integral_const_mul, z0] at k
  simp only [integral_const, probReal_univ, one_smul, mul_zero, add_zero] at k
  have q : 0 ≤ ∫ z, z ^ 2 ∂ν := integral_nonneg fun z => sq_nonneg z
  nlinarith [mul_nonneg (sub_nonneg.2 BR) q]

/-- **A gain the data show under a multiplying shock.** Finding 173's test with its middle term divided by `(1 − g)²`. Given any shock `z ≥ −g` it is positive and above `vS − Σc²w(μ − μ̄)²` with probability at most
`1/(1 + t²) + β`; that number is at most the balanced rates' mean gain over claims and shock (`balanced_gain_mean_ge`). So the whole error is at most `1/(1 + t²) + β` plus the chance of a shock below `−g`. -/
theorem balanced_gain_shown (hw : ∀ j, 0 < w j) (hv : 0 < v) (h2 : ∀ j, MemLp (ε j) 2 P) (m0 : ∀ j, ∫ ω, ε j ω ∂P = 0) (cov : ∀ i j, ∫ ω, ε i ω * ε j ω ∂P = if i = j then v / w j else 0)
    (c0 : ∀ j, 0 ≤ c j) {γ t : ℝ} (hγ : 0 ≤ γ) (cγ : ∀ j, c j ≤ γ) (ht : 0 < t) {vL : Ω → ℝ} (vL0 : ∀ ω, 0 ≤ vL ω) {β : ℝ} (hβ : P.real {ω | v < vL ω} ≤ β) {g z : ℝ} (g1 : g < 1) (hz : -g ≤ z)
    {L : Ω → ℝ} (hL : ∀ ω, L ω = vL ω * ∑ j, (2 * c j - c j ^ 2) * (1 - w j / ∑ i, w i)
      - (√(seen w (fun j => c j ^ 2) fun j => (1 + z) * μ j + ε j ω) + t * γ * √(vL ω)) ^ 2 / (1 - g) ^ 2) :
    P.real {ω | 0 < L ω ∧ v * ∑ j, (2 * c j - c j ^ 2) * (1 - w j / ∑ i, w i) - spreadLoss w c μ < L ω} ≤ 1 / (1 + t ^ 2) + β := by
  have e2 : ∀ j, MemLp (fun ω => √(w j) * ε j ω) 2 P := fun j => (h2 j).const_mul _
  have e0 : ∀ j, ∫ ω, √(w j) * ε j ω ∂P = 0 := fun j => by rw [integral_const_mul, m0, mul_zero]
  have ec : ∀ i j, ∫ ω, √(w i) * ε i ω * (√(w j) * ε j ω) ∂P = if i = j then v else 0 := fun i j => by
    have : ∀ ω, √(w i) * ε i ω * (√(w j) * ε j ω) = √(w i) * √(w j) * (ε i ω * ε j ω) := fun ω => by ring
    simp only [this, integral_const_mul, cov]
    split_ifs with h
    · subst h; rw [Real.mul_self_sqrt (hw i).le, mul_div_cancel₀ _ (hw i).ne']
    · simp
  set S := ∑ j, (2 * c j - c j ^ 2) * (1 - w j / ∑ i, w i) with hS
  have q0 : 0 < (1 - g) ^ 2 := by have : 0 < 1 - g := by linarith
                                  positivity
  have B0 : 0 ≤ spreadLoss w c μ := sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (mul_nonneg (hw j).le (sq_nonneg _))
  have k := gain_shown_less (u := volCol w) (volCol_orth hw) hv e2 e0 ec (c := c) (d := 0) (fun _ => le_rfl) c0 hγ (fun j => by simpa using pow_le_pow_left₀ (c0 j) (cγ j) 2)
    (fun j => √(w j) * ((1 + z) * μ j - wAvg w fun j => (1 + z) * μ j)) ht vL0 hβ (S - (1 - g) ^ 2 * S) (L := fun ω => (1 - g) ^ 2 * L ω) fun ω => by
      simp only [volCol_adj hw (μ := fun j => (1 + z) * μ j), volCol_sq hw, hL, seen, Pi.zero_apply]
      rw [mul_sub, mul_div_cancel₀ _ q0.ne']
      simp only [mul_zero, zero_pow two_ne_zero, sub_zero, ← hS]; ring
  refine le_trans (measureReal_mono ?_) k
  rintro ω ⟨l0, l1⟩
  refine ⟨mul_pos q0 l0, ?_⟩
  have e : gain c 0 (fun j => √(w j) * ((1 + z) * μ j - wAvg w fun j => (1 + z) * μ j)) (fun j => ∑ l, volCol w l j ^ 2) v = v * S - (1 + z) ^ 2 * spreadLoss w c μ := by
    rw [← spreadLoss_scale]
    simp only [gain, volCol_sq hw, Pi.zero_apply, mul_zero, zero_pow two_ne_zero, sub_zero, mul_pow, Real.sq_sqrt (hw _).le, spreadLoss, hS]
  rw [e]
  have h1 : (1 - g) ^ 2 ≤ (1 + z) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  nlinarith [mul_lt_mul_of_pos_left l1 q0, mul_le_mul_of_nonneg_right h1 B0]

end Credibility.KPrice
