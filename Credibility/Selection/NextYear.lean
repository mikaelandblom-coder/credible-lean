import Mathlib
/-!
# A gain shown by next year's claims (Finding 185)

Two tables `y` (own experience) and `r` (new) are fixed before the year; the year's claims `Z i` come in independent units `i` (policies, or whole cohorts). `yearGain` is the new table's advantage against the year's own levels `m`.
`exp(η·Σw(y² − r²))·Π(factors)` with one factor per unit is on average at most `exp(η·yearGain)`, so its logarithm is a lower limit for the gain (`gain_limit`); averaged over several `η` it tests whether there is one (`no_gain_test`). A factor for a raised rate needs nothing (`raised_factor`), one for a
lowered rate a largest amount (`capped_factor`) or a bound for `E Z²/E Z` (`ratio_factor`). `rolling_le_one`: over several years, tables made from the years before. `cap_needed`: with a lowered rate and neither, no honest test
says yes more often than its error rate, whatever the portfolio.
-/

open Finset MeasureTheory ProbabilityTheory

namespace Credibility.GainShown

variable {Ω I J : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype I] [Fintype J]

/-- What the table `r` gains over `y` when the year's levels are `m`: the difference of the volume-weighted squared errors. -/
def yearGain (w y r m : J → ℝ) : ℝ := ∑ j, w j * ((y j - m j) ^ 2 - (r j - m j) ^ 2)

lemma yearGain_eq (w y r m : J → ℝ) : yearGain w y r m = ∑ j, w j * (y j ^ 2 - r j ^ 2) - ∑ j, 2 * (y j - r j) * (w j * m j) := by
  rw [yearGain, ← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring

/-! ### Factors -/

/-- A raised rate (`0 ≤ b`): `1 + b·Z` is a valid factor for any nonnegative claims, also for a cohort's total. -/
lemma raised_factor {Z : Ω → ℝ} (h0 : ∀ ω, 0 ≤ Z ω) (hi : Integrable Z P) {b : ℝ} (hb : 0 ≤ b) :
    (∀ ω, 0 ≤ 1 + b * Z ω) ∧ Integrable (fun ω => 1 + b * Z ω) P ∧ ∫ ω, (1 + b * Z ω) ∂P ≤ Real.exp (b * ∫ ω, Z ω ∂P) := by
  refine ⟨fun ω => by have := mul_nonneg hb (h0 ω); linarith, (integrable_const _).add (hi.const_mul b), ?_⟩
  rw [integral_add (integrable_const _) (hi.const_mul b), integral_const_mul]
  simpa [add_comm] using Real.add_one_le_exp (b * ∫ ω, Z ω ∂P)

/-- A lowered rate (`0 ≤ a`): `1 − a·Z` is a valid factor if no amount is above `1/a`. -/
lemma capped_factor {Z : Ω → ℝ} (hi : Integrable Z P) {a : ℝ} (hc : ∀ ω, a * Z ω ≤ 1) :
    (∀ ω, 0 ≤ 1 - a * Z ω) ∧ Integrable (fun ω => 1 - a * Z ω) P ∧ ∫ ω, (1 - a * Z ω) ∂P ≤ Real.exp (-(a * ∫ ω, Z ω ∂P)) := by
  refine ⟨fun ω => by linarith [hc ω], (integrable_const _).sub (hi.const_mul a), ?_⟩
  rw [integral_sub (integrable_const _) (hi.const_mul a), integral_const_mul]
  simpa [add_comm, sub_eq_add_neg] using Real.add_one_le_exp (-(a * ∫ ω, Z ω ∂P))

/-- For `x ≥ 0`: `e^{−x} ≤ 1 − x + x²/2`. -/
lemma exp_neg_le {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have k := Real.quadratic_le_exp_of_nonneg hx
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos x) (by nlinarith [sq_nonneg (x - 1)])]
  refine le_trans ?_ k
  rw [inv_le_iff_one_le_mul₀ (by nlinarith [sq_nonneg (x - 1)])]
  nlinarith [sq_nonneg (x ^ 2)]

/-- A lowered rate without a largest amount: if `E Z² ≤ κ·E Z`, then `e^{−sZ}` is a valid factor for the rate `s − κs²/2`. -/
lemma ratio_factor {Z : Ω → ℝ} (h0 : ∀ ω, 0 ≤ Z ω) (h2 : MemLp Z 2 P) {κ s : ℝ} (hs : 0 ≤ s) (hκ : ∫ ω, Z ω ^ 2 ∂P ≤ κ * ∫ ω, Z ω ∂P) :
    (∀ ω, 0 ≤ Real.exp (-(s * Z ω))) ∧ Integrable (fun ω => Real.exp (-(s * Z ω))) P ∧ ∫ ω, Real.exp (-(s * Z ω)) ∂P ≤ Real.exp (-((s - κ * s ^ 2 / 2) * ∫ ω, Z ω ∂P)) := by
  have i1 := h2.integrable one_le_two
  have ii : Integrable (fun ω => Real.exp (-(s * Z ω))) P := by
    refine (integrable_const (1 : ℝ)).mono (Real.continuous_exp.comp_aestronglyMeasurable (i1.const_mul s).neg.aestronglyMeasurable) (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, norm_one, Real.exp_le_one_iff]; linarith [mul_nonneg hs (h0 ω)]
  refine ⟨fun ω => (Real.exp_pos _).le, ii, ?_⟩
  have i3 : Integrable (fun ω => 1 - s * Z ω) P := (integrable_const _).sub (i1.const_mul s)
  have i4 : Integrable (fun ω => s ^ 2 / 2 * Z ω ^ 2) P := h2.integrable_sq.const_mul _
  calc ∫ ω, Real.exp (-(s * Z ω)) ∂P ≤ ∫ ω, ((1 - s * Z ω) + s ^ 2 / 2 * Z ω ^ 2) ∂P :=
        integral_mono ii (i3.add i4) fun ω => (exp_neg_le (mul_nonneg hs (h0 ω))).trans (le_of_eq (by ring))
    _ = 1 - s * ∫ ω, Z ω ∂P + s ^ 2 / 2 * ∫ ω, Z ω ^ 2 ∂P := by
        rw [integral_add i3 i4, integral_sub (integrable_const _) (i1.const_mul s), integral_const_mul, integral_const_mul]; simp
    _ ≤ -((s - κ * s ^ 2 / 2) * ∫ ω, Z ω ∂P) + 1 := by nlinarith [mul_le_mul_of_nonneg_left hκ (by positivity : 0 ≤ s ^ 2 / 2)]
    _ ≤ _ := Real.add_one_le_exp _

/-! ### The limit for one year -/

/-- The evidence `exp(η·Σw(y² − r²))·ΠX` is on average at most `exp(η·yearGain)`. Unit `i` belongs to cohort `c i`, its claims have mean `μ i`, and the cohort's units add up to volume times level. `X i` are independent
nonnegative factors with mean at most `exp(−2η(y − r)μ)`, from the lemmas above. -/
lemma evidence_le [DecidableEq J] {w y r m : J → ℝ} {c : I → J} {μ : I → ℝ} (hm : ∀ j, ∑ i with c i = j, μ i = w j * m j) {η : ℝ}
    {X : I → Ω → ℝ} (hX : iIndepFun X P) (mX : ∀ i, Measurable (X i)) (X0 : ∀ i ω, 0 ≤ X i ω) (Xi : ∀ i, Integrable (X i) P) (EX : ∀ i, ∫ ω, X i ω ∂P ≤ Real.exp (-(2 * η * (y (c i) - r (c i)) * μ i))) :
    Integrable (fun ω => ∏ i, X i ω) P ∧ ∫ ω, ∏ i, X i ω ∂P ≤ Real.exp (η * (yearGain w y r m - ∑ j, w j * (y j ^ 2 - r j ^ 2))) := by
  set a := ∑ j, w j * (y j ^ 2 - r j ^ 2) with ha
  have link : ∑ i, 2 * η * (y (c i) - r (c i)) * μ i = η * (a - yearGain w y r m) := by
    rw [yearGain_eq, ← ha, sub_sub_cancel, mul_sum, ← sum_fiberwise univ c]
    refine sum_congr rfl fun j _ => ?_
    rw [← hm j, mul_sum, mul_sum]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]; ring
  have Pi : Integrable (fun ω => ∏ i, X i ω) P := by
    have m := (iIndepFun_iff_map_fun_eq_pi_map fun i => (mX i).aemeasurable).1 hX
    have pr : ∀ i, IsProbabilityMeasure (P.map (X i)) := fun i => (Measure.isProbabilityMeasure_map_iff (mX i).aemeasurable).2 inferInstance
    have one : ∀ i, Integrable (id : ℝ → ℝ) (P.map (X i)) := fun i => (integrable_map_measure aestronglyMeasurable_id (mX i).aemeasurable).2 (Xi i)
    have k : Integrable (fun x : I → ℝ => ∏ i, id (x i)) (Measure.pi fun i => P.map (X i)) := Integrable.fintype_prod (f := fun _ => id) one
    rw [← m] at k
    exact k.comp_measurable (Measurable.of_eval mX)
  have EP : ∫ ω, ∏ i, X i ω ∂P ≤ Real.exp (η * (yearGain w y r m - a)) := by
    rw [hX.integral_fun_prod_eq_prod_integral fun i => (mX i).aestronglyMeasurable]
    refine (prod_le_prod₀ (fun i _ => integral_nonneg (X0 i)) fun i _ => EX i).trans (le_of_eq ?_)
    rw [← Real.exp_sum, sum_neg_distrib, link, ← mul_neg, neg_sub]
  exact ⟨Pi, EP⟩

/-- **A lower limit for next year's gain.** With chance at least `1 − α` the gain is at least `Σw(y² − r²) + (Σ log X − log(1/α))/η`. Any claims law; `y`, `r`, `η` are fixed before the year. -/
theorem gain_limit [DecidableEq J] {w y r m : J → ℝ} {c : I → J} {μ : I → ℝ} (hm : ∀ j, ∑ i with c i = j, μ i = w j * m j) {η α : ℝ} (hη : 0 < η) (hα : 0 < α)
    {X : I → Ω → ℝ} (hX : iIndepFun X P) (mX : ∀ i, Measurable (X i)) (X0 : ∀ i ω, 0 ≤ X i ω) (Xi : ∀ i, Integrable (X i) P) (EX : ∀ i, ∫ ω, X i ω ∂P ≤ Real.exp (-(2 * η * (y (c i) - r (c i)) * μ i))) :
    P.real {ω | (∀ i, 0 < X i ω) ∧ yearGain w y r m < ∑ j, w j * (y j ^ 2 - r j ^ 2) + (∑ i, Real.log (X i ω) - Real.log (1 / α)) / η} ≤ α := by
  set a := ∑ j, w j * (y j ^ 2 - r j ^ 2) with ha
  obtain ⟨Pi, EP⟩ := evidence_le hm hX mX X0 Xi EX
  have mk := mul_meas_ge_le_integral_of_nonneg (μ := P) (.of_forall fun ω => prod_nonneg fun i _ => X0 i ω) Pi (Real.exp (η * (yearGain w y r m - a)) / α)
  have sub : {ω | (∀ i, 0 < X i ω) ∧ yearGain w y r m < a + (∑ i, Real.log (X i ω) - Real.log (1 / α)) / η} ⊆ {ω | Real.exp (η * (yearGain w y r m - a)) / α ≤ ∏ i, X i ω} := fun ω h => by
    obtain ⟨p, h⟩ := h
    rw [← sub_lt_iff_lt_add', lt_div_iff₀ hη, one_div, Real.log_inv] at h
    have pp : 0 < ∏ i, X i ω := prod_pos fun i _ => p i
    rw [Set.mem_ofPred_eq, ← Real.exp_log pp, Real.log_prod fun i _ => (p i).ne']
    rw [div_le_iff₀ hα]; conv_rhs => rw [← Real.exp_log hα, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have e0 := Real.exp_pos (η * (yearGain w y r m - a))
  have k0 := measureReal_mono sub (measure_ne_top P _)
  have k := (mul_le_mul_of_nonneg_left k0 (div_pos e0 hα).le).trans (mk.trans EP)
  rw [div_mul_eq_mul_div, div_le_iff₀ hα] at k
  exact le_of_mul_le_mul_left k e0

/-- **A test that need not know the right `η`.** If the new table does not gain, the average of the evidence over several `η`, with shares `p` fixed before the year, reaches `1/α` with chance at most `α`. -/
theorem no_gain_test [DecidableEq J] {w y r m : J → ℝ} {c : I → J} {μ : I → ℝ} (hm : ∀ j, ∑ i with c i = j, μ i = w j * m j) {K : Type*} [Fintype K] {η p : K → ℝ} (hη : ∀ k, 0 ≤ η k) (hp : ∀ k, 0 ≤ p k) (p1 : ∑ k, p k = 1)
    {α : ℝ} (hα : 0 < α) {X : K → I → Ω → ℝ} (hX : ∀ k, iIndepFun (X k) P) (mX : ∀ k i, Measurable (X k i)) (X0 : ∀ k i ω, 0 ≤ X k i ω) (Xi : ∀ k i, Integrable (X k i) P)
    (EX : ∀ k i, ∫ ω, X k i ω ∂P ≤ Real.exp (-(2 * η k * (y (c i) - r (c i)) * μ i))) (hG : yearGain w y r m ≤ 0) :
    P.real {ω | 1 / α ≤ ∑ k, p k * (Real.exp (η k * ∑ j, w j * (y j ^ 2 - r j ^ 2)) * ∏ i, X k i ω)} ≤ α := by
  have ev := fun k => evidence_le hm (hX k) (mX k) (X0 k) (Xi k) (EX k)
  have ii := fun k => ((ev k).1.const_mul (Real.exp (η k * ∑ j, w j * (y j ^ 2 - r j ^ 2)))).const_mul (p k)
  have mk := mul_meas_ge_le_integral_of_nonneg (μ := P) (.of_forall fun ω => sum_nonneg fun k _ => mul_nonneg (hp k) (mul_nonneg (Real.exp_pos _).le (prod_nonneg fun i _ => X0 k i ω))) (integrable_finsetSum univ fun k _ => ii k) (1 / α)
  have le1 : ∫ ω, ∑ k, p k * (Real.exp (η k * ∑ j, w j * (y j ^ 2 - r j ^ 2)) * ∏ i, X k i ω) ∂P ≤ 1 := by
    rw [integral_finsetSum _ fun k _ => ii k, ← p1]
    refine sum_le_sum fun k _ => ?_
    rw [integral_const_mul, integral_const_mul]
    refine mul_le_of_le_one_right (hp k) ((mul_le_mul_of_nonneg_left (ev k).2 (Real.exp_pos _).le).trans ?_)
    rw [← Real.exp_add, Real.exp_le_one_iff]; nlinarith [mul_nonneg (hη k) (neg_nonneg.2 hG)]
  have := mk.trans le1
  rwa [one_div_mul_eq_div, div_le_one hα] at this

/-- What the limit costs: for `|x| ≤ 1/2` the logarithm of a factor `1 − x` is at least `−x − x²`. So the limit is at least the gain seen in the year's claims, `Σw(y² − r²) − 2Σ(y − r)·claims`,
less `4ηΣ(y − r)²Z² + log(1/α)/η`. -/
lemma log_factor_ge {x : ℝ} (hx : |x| ≤ 1 / 2) : -x - x ^ 2 ≤ Real.log (1 - x) := by
  have h := abs_le.1 hx
  by_cases h0 : 0 ≤ x
  · rw [Real.le_log_iff_exp_le (by linarith), show -x - x ^ 2 = -(x + x ^ 2) by ring, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have k := Real.quadratic_le_exp_of_nonneg (x := x + x ^ 2) (by positivity)
    have := mul_le_mul_of_nonneg_left k (by linarith : 0 ≤ 1 - x)
    have q : 0 ≤ (1 - x) * (1 + x) ^ 2 / 2 - x := by nlinarith [mul_nonneg h0 (sub_nonneg.2 h.2), mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 h.2)]
    nlinarith [mul_nonneg (sq_nonneg x) q]
  · push Not at h0
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (x := 1 - x) (by linarith))
    rw [le_sub_comm, inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith [mul_nonneg (neg_nonneg.2 h0.le) (sq_nonneg x)]

/-! ### Several years -/

/-- **Rolling.** Years `X t` independent of each other, in year `t` a bet `f t` that may use all years before it and is on average at most one whatever they were: the product over the years is on average at most one.
Average over several `η` only after multiplying the years. With `f t = exp(−η·yearGain)·(year t's evidence)` the limit of `gain_limit` holds for the sum of the yearly gains of tables made from the years before. -/
theorem rolling_le_one {S : Type*} [MeasurableSpace S] {X : ℕ → Ω → S} (hX : iIndepFun X P) (mX : ∀ t, Measurable (X t)) {f : ∀ t : ℕ, (range t → S) → S → ENNReal}
    (mf : ∀ t, Measurable (Function.uncurry (f t))) (h : ∀ t p, ∫⁻ ω, f t p (X t ω) ∂P ≤ 1) (n : ℕ) :
    ∫⁻ ω, ∏ t ∈ range n, f t (fun i => X i ω) (X t ω) ∂P ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    let past : Ω → range n → S := fun ω i => X i ω
    have mp : Measurable past := Measurable.of_eval fun i => mX i
    let M : (range n → S) → ENNReal := fun p => ∏ t : range n, f t (fun i => p ⟨i, mem_range.2 ((mem_range.1 i.2).trans (mem_range.1 t.2))⟩) (p t)
    have mM : Measurable M := by
      refine Finset.measurable_fun_prod _ fun t _ => (mf t).comp (Measurable.prodMk (Measurable.of_eval fun i => measurable_pi_apply _) (measurable_pi_apply _))
    have eM : ∀ ω, ∏ t ∈ range n, f t (fun i => X i ω) (X t ω) = M (past ω) := fun ω => (prod_coe_sort (range n) fun t => f t (fun i => X i ω) (X t ω)).symm
    have ind : IndepFun past (X n) P := by
      have k := hX.indepFun_finset₀ (range n) {n} (by simp) fun i => (mX i).aemeasurable
      exact k.comp (φ := id) (ψ := fun y : ({n} : Finset ℕ) → S => y ⟨n, mem_singleton_self n⟩) measurable_id (measurable_pi_apply _)
    have mg : Measurable fun q : (range n → S) × S => M q.1 * f n q.1 q.2 := (mM.comp measurable_fst).mul (mf n)
    calc ∫⁻ ω, ∏ t ∈ range (n + 1), f t (fun i => X i ω) (X t ω) ∂P = ∫⁻ ω, M (past ω) * f n (past ω) (X n ω) ∂P :=
          lintegral_congr fun ω => by rw [prod_range_succ, eM]
      _ = ∫⁻ q, M q.1 * f n q.1 q.2 ∂((P.map past).prod (P.map (X n))) := by
          rw [← (indepFun_iff_map_prod_eq_prod_map_map mp.aemeasurable (mX n).aemeasurable).1 ind, lintegral_map mg (mp.prodMk (mX n))]
      _ = ∫⁻ p, M p * ∫⁻ ω, f n p (X n ω) ∂P ∂(P.map past) := by
          have : IsProbabilityMeasure (P.map (X n)) := (Measure.isProbabilityMeasure_map_iff (mX n).aemeasurable).2 inferInstance
          rw [lintegral_prod _ mg.aemeasurable]
          refine lintegral_congr fun p => ?_
          have mfp : Measurable (f n p) := (mf n).comp measurable_prodMk_left
          dsimp only; rw [lintegral_const_mul _ mfp, lintegral_map mfp (mX n)]
      _ ≤ ∫⁻ p, M p ∂(P.map past) := lintegral_mono fun p => mul_le_of_le_one_right zero_le (h n p)
      _ = ∫⁻ ω, ∏ t ∈ range n, f t (fun i => X i ω) (X t ω) ∂P := by rw [lintegral_map mM mp]; exact lintegral_congr fun ω => (eM ω).symm
      _ ≤ 1 := ih

/-! ### Without a cap -/

/-- **A lowered rate needs an assumption on large claims.** `A` is what makes a test say "gain". If it says so with chance at most `α` for every portfolio of independent nonnegative amounts with a mean and no gain, and some
cohort `c i₀` with volume has a lowered rate, then it says so with chance at most `α` for *every* such portfolio, however large the gain. -/
theorem cap_needed [DecidableEq I] [DecidableEq J] {w y r : J → ℝ} (hw : ∀ j, 0 < w j) {c : I → J} {i₀ : I} (low : r (c i₀) < y (c i₀)) {A : Set (I → ℝ)} {α : ENNReal}
    (valid : ∀ ν : I → Measure ℝ, (∀ i, IsProbabilityMeasure (ν i)) → (∀ i, ∀ᵐ z ∂ν i, 0 ≤ z) → (∀ i, Integrable id (ν i)) →
      yearGain w y r (fun j => (∑ i with c i = j, ∫ z, z ∂ν i) / w j) ≤ 0 → Measure.pi ν A ≤ α)
    {ν : I → Measure ℝ} (hν : ∀ i, IsProbabilityMeasure (ν i)) (h0 : ∀ i, ∀ᵐ z ∂ν i, 0 ≤ z) (hi : ∀ i, Integrable id (ν i)) : Measure.pi ν A ≤ α := by
  -- one amount of unit `i₀` is large with a small chance `ε`
  have key : ∀ ε : ℝ, 0 < ε → ε < 1 → ENNReal.ofReal (1 - ε) * Measure.pi ν A ≤ α := fun ε e0 e1 => by
    have lin : ∀ μ : I → ℝ, yearGain w y r (fun j => (∑ i with c i = j, μ i) / w j) = ∑ j, w j * (y j ^ 2 - r j ^ 2) - ∑ i, 2 * (y (c i) - r (c i)) * μ i := fun μ => by
      rw [yearGain_eq, ← sum_fiberwise univ c]; congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [mul_div_cancel₀ _ (hw j).ne', mul_sum]
      exact sum_congr rfl fun i h => by rw [(mem_filter.1 h).2]
    set R := ∑ j, w j * (y j ^ 2 - r j ^ 2) - ∑ i ∈ univ.erase i₀, 2 * (y (c i) - r (c i)) * ∫ z, z ∂ν i
    have d0 : 0 < 2 * (y (c i₀) - r (c i₀)) := by linarith
    set M := |R| / (2 * (y (c i₀) - r (c i₀)) * ε) with hM
    have M0 : 0 ≤ M := by positivity
    let ν₀ : Measure ℝ := ENNReal.ofReal (1 - ε) • ν i₀ + ENNReal.ofReal ε • Measure.dirac M
    have p₀ : IsProbabilityMeasure ν₀ := ⟨by
      change (ENNReal.ofReal (1 - ε) • ν i₀ + ENNReal.ofReal ε • Measure.dirac M) Set.univ = 1
      rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add (sub_nonneg.2 e1.le) e0.le]; simp⟩
    let ν' := Function.update ν i₀ ν₀
    have at' : ν' i₀ = ν₀ := Function.update_self ..
    have off : ∀ i, i ≠ i₀ → ν' i = ν i := fun i h => Function.update_of_ne h ..
    have hν' : ∀ i, IsProbabilityMeasure (ν' i) := fun i => by by_cases h : i = i₀; · subst h; rw [at']; exact p₀
                                                               · rw [off i h]; exact hν i
    have i1 : Integrable id ν₀ := ((hi i₀).smul_measure ENNReal.ofReal_ne_top).add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
    have E₀ : ε * M ≤ ∫ z, z ∂ν₀ := by
      have a := (hi i₀).smul_measure (c := ENNReal.ofReal (1 - ε)) ENNReal.ofReal_ne_top
      have b := (integrable_dirac (f := id) (a := M) (by simp)).smul_measure (c := ENNReal.ofReal ε) ENNReal.ofReal_ne_top
      have k := integral_add_measure a b
      simp only [id, integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal e0.le, ENNReal.toReal_ofReal (sub_nonneg.2 e1.le), smul_eq_mul] at k
      rw [show ∫ z, z ∂ν₀ = _ from k]
      have := integral_nonneg_of_ae (h0 i₀)
      have := mul_nonneg (sub_nonneg.2 e1.le) this
      linarith
    have dom : ENNReal.ofReal (1 - ε) • Measure.pi ν ≤ Measure.pi ν' := by
      have e : Measure.pi ν' = ENNReal.ofReal (1 - ε) • Measure.pi ν + ENNReal.ofReal ε • Measure.pi (Function.update ν i₀ (Measure.dirac M)) := by
        have pd : ∀ i, IsProbabilityMeasure (Function.update ν i₀ (Measure.dirac M) i) := fun i => by
          by_cases h : i = i₀
          · subst h; rw [Function.update_self]; infer_instance
          · rw [Function.update_of_ne h]; exact hν i
        refine (Measure.pi_eq fun s _ => ?_)
        rw [add_apply, smul_apply, smul_apply, Measure.pi_pi, Measure.pi_pi, ← mul_prod_erase univ (fun i => ν' i (s i)) (mem_univ i₀), ← mul_prod_erase univ (fun i => ν i (s i)) (mem_univ i₀),
          ← mul_prod_erase univ (fun i => Function.update ν i₀ (Measure.dirac M) i (s i)) (mem_univ i₀), at', Function.update_self]
        have r1 : ∏ i ∈ univ.erase i₀, ν' i (s i) = ∏ i ∈ univ.erase i₀, ν i (s i) := prod_congr rfl fun i h => by rw [off i (mem_erase.1 h).1]
        have r2 : ∏ i ∈ univ.erase i₀, Function.update ν i₀ (Measure.dirac M) i (s i) = ∏ i ∈ univ.erase i₀, ν i (s i) := prod_congr rfl fun i h => by rw [Function.update_of_ne (mem_erase.1 h).1]
        rw [r1, r2]
        simp only [ν₀, add_apply, smul_apply, smul_eq_mul]; ring
      rw [e]; exact Measure.le_add_right le_rfl
    refine le_trans ?_ (valid ν' hν' (fun i => ?_) (fun i => ?_) ?_)
    · exact dom A
    · by_cases h : i = i₀
      · subst h; rw [at']
        exact ae_add_measure_iff.2 ⟨Measure.ae_smul_measure (h0 i) _, Measure.ae_smul_measure ((ae_dirac_iff measurableSet_Ici).2 M0) _⟩
      · rw [off i h]; exact h0 i
    · by_cases h : i = i₀
      · subst h; rw [at']; exact i1
      · rw [off i h]; exact hi i
    · rw [lin, ← add_sum_erase univ _ (mem_univ i₀), at', sum_congr rfl fun i (h : i ∈ univ.erase i₀) => by rw [off i (mem_erase.1 h).1]]
      have k := mul_le_mul_of_nonneg_left E₀ d0.le
      have : 2 * (y (c i₀) - r (c i₀)) * (ε * M) = |R| := by rw [hM]; field_simp
      have := le_abs_self R
      simp only [R] at this ⊢
      linarith
  have lim : Filter.Tendsto (fun ε : ℝ => ENNReal.ofReal (1 - ε) * Measure.pi ν A) (nhdsWithin 0 (Set.Ioi 0)) (nhds (ENNReal.ofReal (1 - 0) * Measure.pi ν A)) := by
    refine ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal ?_) (.inl (by simp))
    exact ((continuous_const.sub continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
  rw [sub_zero, ENNReal.ofReal_one, one_mul] at lim
  refine le_of_tendsto lim ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε h using key ε h.1 h.2

end Credibility.GainShown
