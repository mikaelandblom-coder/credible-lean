import Credibility.Selection.ScoreOwn
/-!
# A year shock common to all cohorts, and the price of choosing `k` (Finding 177)

A shock `ξ` added to every cohort's own mean moves every rate alike when the average is fitted on the same data (`rateP_add`), and leaves the score as it was (`ownScore_add`). If `ξ` is independent of
everything else the rule uses, the mean loss rises by `W·Var ξ` for every such rule (`shock_loss`), so differences between rules, and with them the price of choosing `k`, are those without a shock
(`ownScore_shock_le`, `volScore_shock_le`). With a given tariff the shock is taken for a difference between the cohorts, and the price is at least `Jτ²/(1 + τ)`, of order `J` for a fixed shock variance `τ` (`tariff_shock_ge`).
-/

open Finset MeasureTheory ProbabilityTheory

open Credibility.SpreadPrice (wAvg)

namespace Credibility.KPrice

variable {J : Type*} [Fintype J] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **A common shock adds the same to every rule's mean loss**: `r j` the rates without the shock, independent of `ξ`; with it they are `r j + ξ`. -/
theorem shock_loss {ξ : Ω → ℝ} {r : J → Ω → ℝ} (hξ : MemLp ξ 2 P) (x0 : ∫ ω, ξ ω ∂P = 0) (hr : ∀ j, MemLp (r j) 2 P)
    (hi : IndepFun ξ (fun ω j => r j ω) P) (w μ : J → ℝ) :
    ∫ ω, ∑ j, w j * (r j ω + ξ ω - μ j) ^ 2 ∂P = ∫ ω, ∑ j, w j * (r j ω - μ j) ^ 2 ∂P + (∑ j, w j) * ∫ ω, ξ ω ^ 2 ∂P := by
  have hd : ∀ j, MemLp (fun ω => r j ω - μ j) 2 P := fun j => (hr j).sub (memLp_const _)
  have c0 : ∀ j, ∫ ω, ξ ω * (r j ω - μ j) ∂P = 0 := fun j => by
    have := (hi.comp (φ := fun y => y) (ψ := fun f : J → ℝ => f j - μ j) measurable_id (by fun_prop)).integral_mul_eq_mul_integral
      hξ.aestronglyMeasurable (hd j).aestronglyMeasurable
    simp only [Function.comp_def, Pi.mul_apply, x0, zero_mul] at this
    exact this
  have i1 : ∀ j, Integrable (fun ω => w j * (r j ω - μ j) ^ 2) P := fun j => (hd j).integrable_sq.const_mul _
  have i2 : ∀ j, Integrable (fun ω => 2 * w j * (ξ ω * (r j ω - μ j))) P := fun j => (integrable_mul₂ hξ (hd j)).const_mul _
  have i3 : ∀ j, Integrable (fun ω => w j * ξ ω ^ 2) P := fun j => hξ.integrable_sq.const_mul _
  have e : ∀ ω, ∑ j, w j * (r j ω + ξ ω - μ j) ^ 2 = ∑ j, (w j * (r j ω - μ j) ^ 2 + 2 * w j * (ξ ω * (r j ω - μ j)) + w j * ξ ω ^ 2) := fun ω =>
    sum_congr rfl fun j _ => by ring
  simp only [e]
  rw [integral_finsetSum _ fun j _ => integrable_add₂ (integrable_add₂ (i1 j) (i2 j)) (i3 j), integral_finsetSum _ fun j _ => i1 j, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_add (integrable_add₂ (i1 j) (i2 j)) (i3 j), integral_add (i1 j) (i2 j), integral_const_mul (2 * w j), c0, integral_const_mul (w j) fun ω => ξ ω ^ 2]; ring

lemma wAvg_add {w : J → ℝ} (hW : ∑ j, w j ≠ 0) (y : J → ℝ) (a : ℝ) : wAvg w (fun j => y j + a) = wAvg w y + a := by
  simp only [wAvg, mul_add, sum_add_distrib, ← sum_mul]; field_simp

/-- A shift of all own means moves every rate by the shift. -/
lemma rateP_add {w : J → ℝ} (hW : ∑ j, w j ≠ 0) (y : J → ℝ) (a p : ℝ) (j : J) :
    rateP w (fun j => y j + a) (wAvg w fun j => y j + a) p j = rateP w y (wAvg w y) p j + a := by
  rw [wAvg_add hW, rateP, rateP]; ring

/-- A shift of all own means leaves the score as it was, so the same `k` is chosen. -/
lemma ownScore_add {w : J → ℝ} (hW : ∑ j, w j ≠ 0) (y s : J → ℝ) (a p : ℝ) : ownScore w (fun j => y j + a) s p = ownScore w y s p := by
  simp only [ownScore, rateP_add hW]
  congr 1
  exact sum_congr rfl fun j _ => by ring

/-- The same for the score with one noise estimate. -/
lemma volScore_add {w : J → ℝ} (hW : ∑ j, w j ≠ 0) (y : J → ℝ) (s a p : ℝ) : volScore w (fun j => y j + a) s p = volScore w y s p := by
  simp only [volScore, rateP_add hW]
  congr 1
  exact sum_congr rfl fun j _ => by ring

/-- The rates with a `k` chosen without looking at the shock lose `W·Var ξ` more than without it. -/
theorem shock_rateP [Nonempty J] {w μ : J → ℝ} (hw : ∀ j, 0 < w j) {ε : J → Ω → ℝ} (h2 : ∀ j, MemLp (ε j) 2 P) {q ξ : Ω → ℝ} (hq : ∀ ω, 0 ≤ q ω ∧ q ω ≤ 1) (mq : Measurable q)
    (hξ : MemLp ξ 2 P) (x0 : ∫ ω, ξ ω ∂P = 0) (iq : IndepFun ξ (fun ω => ((fun j => ε j ω), q ω)) P) :
    ∫ ω, ∑ j, w j * (rateP w (fun j => μ j + ε j ω + ξ ω) (wAvg w fun j => μ j + ε j ω + ξ ω) (q ω) j - μ j) ^ 2 ∂P
      = ∫ ω, ∑ j, w j * (rateP w (fun j => μ j + ε j ω) (wAvg w fun j => μ j + ε j ω) (q ω) j - μ j) ^ 2 ∂P + (∑ j, w j) * ∫ ω, ξ ω ^ 2 ∂P := by
  have hW : ∑ j, w j ≠ 0 := (sum_pos (fun j _ => hw j) univ_nonempty).ne'
  have hy : ∀ j, MemLp (fun ω => μ j + ε j ω) 2 P := fun j => (memLp_const _).add (h2 j)
  have hm : MemLp (fun ω => wAvg w fun j => μ j + ε j ω) 2 P := by
    simpa only [wAvg, div_eq_mul_inv, mul_comm _ (_ : ℝ)⁻¹] using (memLp_finsetSum univ fun j _ => (hy j).const_mul (w j)).const_mul (∑ j, w j)⁻¹
  have hr : ∀ j, MemLp (fun ω => rateP w (fun j => μ j + ε j ω) (wAvg w fun j => μ j + ε j ω) (q ω) j) 2 P := fun j => by
    have mc : Measurable fun ω => shrink w (q ω) j := by unfold shrink; fun_prop
    refine (hy j).sub (((hy j).sub hm).mono (mc.aestronglyMeasurable.mul ((hy j).sub hm).aestronglyMeasurable) (.of_forall fun ω => ?_))
    simp only [norm_mul, Real.norm_eq_abs, Pi.sub_apply]
    refine mul_le_of_le_one_left (abs_nonneg _) ?_
    rw [abs_of_nonneg (shrink_nonneg hw (hq ω).1 (hq ω).2 j)]; exact shrink_le_one hw (hq ω).1 (hq ω).2 j
  have ir : IndepFun ξ (fun ω j => rateP w (fun j => μ j + ε j ω) (wAvg w fun j => μ j + ε j ω) (q ω) j) P :=
    iq.comp (φ := fun y => y) (ψ := fun z : (J → ℝ) × ℝ => fun j => rateP w (fun j => μ j + z.1 j) (wAvg w fun j => μ j + z.1 j) z.2 j) measurable_id
      (by unfold rateP wAvg shrink; fun_prop)
  simp only [rateP_add hW]
  exact shock_loss hξ x0 hr ir w μ

/-- **Finding 175's bound with a common shock**: own means `μ + ε + ξ`, `ξ` with mean zero and independent of the cohorts' own noise and of the chosen `k`. The noise estimates `s` must not contain the
shock: they are the estimates of the cohorts' own variances `v`. -/
theorem ownScore_shock_le [DecidableEq J] {w μ v : J → ℝ} {vm κ κ₁ κ₂ : ℝ} (hw : ∀ j, 0 < w j) (hv : ∀ j, 0 ≤ v j) (hvm : ∀ j, v j ≤ vm) (hV : 0 < ∑ j, v j)
    (hκ : 0 ≤ κ) (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂) {ε s : J → Ω → ℝ} (hi : iIndepFun (fun j ω => (ε j ω, s j ω)) P) (h4 : ∀ j, MemLp (ε j) 4 P)
    (m0 : ∀ j, ∫ ω, ε j ω ∂P = 0) (m2 : ∀ j, ∫ ω, ε j ω ^ 2 ∂P = v j / w j) (hs : ∀ j, MemLp (s j) 2 P) (s0 : ∀ j ω, 0 ≤ s j ω) (sm : ∀ j, ∫ ω, s j ω ∂P = v j)
    (m4 : ∀ j, ∫ ω, (w j * ε j ω ^ 2 - s j ω) ^ 2 ∂P ≤ κ * v j ^ 2) (m4e : ∀ j, ∫ ω, (w j * ε j ω ^ 2 - v j) ^ 2 ∂P ≤ κ₁ * v j ^ 2)
    (m4s : ∀ j, ∫ ω, (s j ω - v j) ^ 2 ∂P ≤ κ₂ * v j ^ 2) {ph ξ : Ω → ℝ} (hph : ∀ ω, 0 ≤ ph ω ∧ ph ω ≤ 1) (mp : Measurable ph) (hξ : MemLp ξ 2 P) (x0 : ∫ ω, ξ ω ∂P = 0)
    (hx : IndepFun ξ (fun ω => ((fun j => ε j ω), ph ω)) P)
    (hbest : ∀ ω p, 0 ≤ p → p ≤ 1 → ownScore w (fun j => μ j + ε j ω + ξ ω) (fun j => s j ω) (ph ω) ≤ ownScore w (fun j => μ j + ε j ω + ξ ω) (fun j => s j ω) p)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫ ω, ∑ j, w j * (rateP w (fun j => μ j + ε j ω + ξ ω) (wAvg w fun j => μ j + ε j ω + ξ ω) (ph ω) j - μ j) ^ 2 ∂P
      ≤ ∫ ω, ∑ j, w j * (rateP w (fun j => μ j + ε j ω + ξ ω) (wAvg w fun j => μ j + ε j ω + ξ ω) p j - μ j) ^ 2 ∂P
        + 2 * √(72 + 8 * κ) * √(vm * ∑ j, v j) + (6 + 29 * (κ₁ + κ₂)) * vm := by
  have ne : Nonempty J := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hV
  have hW : ∑ j, w j ≠ 0 := (sum_pos (fun j _ => hw j) univ_nonempty).ne'
  have h2 : ∀ j, MemLp (ε j) 2 P := fun j => (h4 j).mono_exponent (by norm_num)
  rw [shock_rateP hw h2 hph mp hξ x0 hx, shock_rateP hw h2 (q := fun _ => p) (fun _ => ⟨hp0, hp1⟩) measurable_const hξ x0
    (hx.comp (φ := fun y => y) (ψ := fun z : (J → ℝ) × ℝ => (z.1, p)) measurable_id (by fun_prop))]
  have := integral_ownScore_le hw hv hvm hV hκ hκ₁ hκ₂ hi h4 m0 m2 hs s0 sm m4 m4e m4s hph (fun ω p a b => by
    have := hbest ω p a b
    rwa [ownScore_add hW, ownScore_add hW] at this) hp0 hp1
  linarith

/-- **Finding 167's bound with a common shock**: one noise estimate `s`, free of the shock but in any dependence on the cohorts' noise. -/
theorem volScore_shock_le [DecidableEq J] {w μ : J → ℝ} {v κ κ' : ℝ} (hw : ∀ j, 0 < w j) (hv : 0 < v) (hκ' : 0 ≤ κ') (hJ : 0 < Fintype.card J) {ε : J → Ω → ℝ}
    (hi : iIndepFun ε P) (h4 : ∀ j, MemLp (ε j) 4 P) (m0 : ∀ j, ∫ ω, ε j ω ∂P = 0) (m2 : ∀ j, ∫ ω, ε j ω ^ 2 ∂P = v / w j)
    (m4 : ∀ j, ∫ ω, (w j * ε j ω ^ 2 - v) ^ 2 ∂P ≤ κ * v ^ 2) {s : Ω → ℝ} (hs : MemLp s 2 P) (s0 : ∀ ω, 0 ≤ s ω)
    (hsv : ∫ ω, (s ω - v) ^ 2 ∂P ≤ κ' * v ^ 2 / Fintype.card J) {ph ξ : Ω → ℝ} (hph : ∀ ω, 0 ≤ ph ω ∧ ph ω ≤ 1) (mp : Measurable ph) (hξ : MemLp ξ 2 P) (x0 : ∫ ω, ξ ω ∂P = 0)
    (hx : IndepFun ξ (fun ω => ((fun j => ε j ω), ph ω)) P)
    (hbest : ∀ ω p, 0 ≤ p → p ≤ 1 → volScore w (fun j => μ j + ε j ω + ξ ω) (s ω) (ph ω) ≤ volScore w (fun j => μ j + ε j ω + ξ ω) (s ω) p)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫ ω, ∑ j, w j * (rateP w (fun j => μ j + ε j ω + ξ ω) (wAvg w fun j => μ j + ε j ω + ξ ω) (ph ω) j - μ j) ^ 2 ∂P
      ≤ ∫ ω, ∑ j, w j * (rateP w (fun j => μ j + ε j ω + ξ ω) (wAvg w fun j => μ j + ε j ω + ξ ω) p j - μ j) ^ 2 ∂P
        + v * ((2 * √(72 + 8 * κ) + 2 * √κ') * √(Fintype.card J) + 6 + 23 * (κ + κ')) := by
  have ne : Nonempty J := Fintype.card_pos_iff.1 hJ
  have hW : ∑ j, w j ≠ 0 := (sum_pos (fun j _ => hw j) univ_nonempty).ne'
  have h2 : ∀ j, MemLp (ε j) 2 P := fun j => (h4 j).mono_exponent (by norm_num)
  rw [shock_rateP hw h2 hph mp hξ x0 hx, shock_rateP hw h2 (q := fun _ => p) (fun _ => ⟨hp0, hp1⟩) measurable_const hξ x0
    (hx.comp (φ := fun y => y) (ψ := fun z : (J → ℝ) × ℝ => (z.1, p)) measurable_id (by fun_prop))]
  have := integral_volScore_le hw hv hκ' hJ hi h4 m0 m2 m4 hs s0 hsv hph (fun ω p a b => by
    have := hbest ω p a b
    rwa [volScore_add hW, volScore_add hW] at this) hp0 hp1
  linarith

/-- **With a given tariff it fails.** Volumes one, every level on the tariff `0`, own noise variance `1` known and used, `y` the own means with `E Σy² = J(1 + τ)`: a common shock of variance `τ` on
independent noise. The credibility taken off, `c`, minimizes the score `c²Σy² − 2cJ`. The best fixed rule (`c = 1`) has no error, the chosen one at least `Jτ²/(1 + τ)`. -/
theorem tariff_shock_ge [Nonempty J] {y : J → Ω → ℝ} {τ : ℝ} (hτ : 0 ≤ τ) (h2 : ∀ j, MemLp (y j) 2 P) (hQ : ∫ ω, ∑ j, y j ω ^ 2 ∂P = Fintype.card J * (1 + τ)) {c : Ω → ℝ} (mc : Measurable c)
    (hc : ∀ ω, 0 ≤ c ω ∧ c ω ≤ 1) (hbest : ∀ ω q, 0 ≤ q → q ≤ 1 →
      c ω ^ 2 * ∑ j, y j ω ^ 2 - 2 * c ω * Fintype.card J ≤ q ^ 2 * ∑ j, y j ω ^ 2 - 2 * q * Fintype.card J) :
    Fintype.card J * τ ^ 2 / (1 + τ) ≤ ∫ ω, ∑ j, (y j ω - c ω * y j ω) ^ 2 ∂P := by
  have n0 : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  set n : ℝ := (Fintype.card J : ℝ)
  have t0 : 0 < 1 + τ := by linarith
  have iQ : Integrable (fun ω => ∑ j, y j ω ^ 2) P := integrable_finsetSum _ fun j _ => (h2 j).integrable_sq
  have e : ∀ ω, ∑ j, (y j ω - c ω * y j ω) ^ 2 = (1 - c ω) ^ 2 * ∑ j, y j ω ^ 2 := fun ω => by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  have iL : Integrable (fun ω => (1 - c ω) ^ 2 * ∑ j, y j ω ^ 2) P := by
    refine iQ.mono (((mc.const_sub 1).pow_const 2).aestronglyMeasurable.mul iQ.aestronglyMeasurable) (.of_forall fun ω => ?_)
    rw [norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [hc ω]
  simp only [e]
  have key : ∫ ω, (1 - (1 / (1 + τ)) ^ 2) * ∑ j, y j ω ^ 2 - 2 * n * (1 - 1 / (1 + τ)) ∂P ≤ ∫ ω, (1 - c ω) ^ 2 * ∑ j, y j ω ^ 2 ∂P := by
    refine integral_mono ((iQ.const_mul _).sub (integrable_const _)) iL fun ω => ?_
    have a := hbest ω (1 / (1 + τ)) (by positivity) (by rw [div_le_one t0]; linarith)
    have Q0 : 0 ≤ ∑ j, y j ω ^ 2 := sum_nonneg fun j _ => sq_nonneg _
    obtain ⟨c0, c1⟩ := hc ω
    have opt : c ω * ∑ j, y j ω ^ 2 ≤ n := by
      rcases le_total (∑ j, y j ω ^ 2) n with h | h
      · nlinarith
      · have Q1 : 0 < ∑ j, y j ω ^ 2 := n0.trans_le h
        have b := hbest ω (n / ∑ j, y j ω ^ 2) (by positivity) (by rwa [div_le_one Q1])
        have : (c ω * ∑ j, y j ω ^ 2 - n) ^ 2 ≤ 0 := by
          have k : (n / ∑ j, y j ω ^ 2) ^ 2 * ∑ j, y j ω ^ 2 - 2 * (n / ∑ j, y j ω ^ 2) * n = -n ^ 2 / ∑ j, y j ω ^ 2 := by field_simp; ring
          rw [k, le_div_iff₀ Q1] at b
          nlinarith
        nlinarith [sq_nonneg (c ω * ∑ j, y j ω ^ 2 - n)]
    simp only
    nlinarith [mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 opt)]
  refine le_trans (le_of_eq ?_) key
  rw [integral_sub (iQ.const_mul _) (integrable_const _), integral_const_mul, hQ]
  simp; field_simp; ring

end Credibility.KPrice
