import Credibility.Selection.GainLimits
/-!
# What no law-free test of a mean gain can do (Finding 180)

Tests that see the cohorts' own means and know the noise variance `v`, honest for every claims law with that variance.
* `shifted_lt_joint`: if the cohorts are only known to be uncorrelated, Finding 173 (b) with `t² = 1/α − 1` is, for one common credibility, the best possible.
* `shifted_lt`: if they are independent, `√ln(1/α)` in place of `t` cannot be beaten; what lies between the two is open.
* `procedure_never`: for a rule whose adjustments stay bounded however large a claim is, as credibility with `k` fitted on the same data, no such test exists at all. Estimates from separate years escape
  (`GainChosen.lean`), and so does a fixed `k`.
-/

open Finset MeasureTheory ProbabilityTheory

open Credibility.KPrice

namespace Credibility.GainShown

variable {J q : Type*} [Fintype J] [Fintype q] {u : q → J → ℝ} {v α : ℝ}

/-- **Independent cohorts: what an honest law-free test must rule out.** The test `T` sees the own means (own-noise units, variance `v` known) and says yes to "the mean gain is positive"; in every world of
independent claims without a gain it does so with probability at most `α`. If it says yes at `Y`, the mean gain is positive at every table of levels `Y − δ` with `α·Π(1 + δⱼ²/v) < 1`. -/
theorem gain_pos_of_yes (hv : 0 < v) {T : Set (J → ℝ)} {c d h : J → ℝ}
    (honest : ∀ ν : J → Measure ℝ, IsNoise ν (fun _ => 1) v → ∀ M : J → ℝ, gain c d (rest u M) h v ≤ 0 → (Measure.pi ν).real {x | (fun j => M j + x j) ∈ T} ≤ α)
    {Y : J → ℝ} (hY : Y ∈ T) {δ : J → ℝ} (hδ : α * ∏ j, (1 + δ j ^ 2 / v) < 1) : 0 < gain c d (rest u fun j => Y j - δ j) h v := by
  by_contra! hg
  have P0 : 0 < ∏ j, (1 + δ j ^ 2 / v) := prod_pos fun j _ => by positivity
  have lim : Filter.Tendsto (fun η : ℝ => ∏ j, (1 + δ j ^ 2 / v + η)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) (nhds (∏ j, (1 + δ j ^ 2 / v)⁻¹)) := by
    refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
    refine tendsto_finsetProd _ fun j _ => ?_
    have : Filter.Tendsto (fun η : ℝ => 1 + δ j ^ 2 / v + η) (nhds 0) (nhds (1 + δ j ^ 2 / v + 0)) := tendsto_const_nhds.add Filter.tendsto_id
    rw [add_zero] at this
    exact this.inv₀ (by positivity)
  have a1 : α < ∏ j, (1 + δ j ^ 2 / v)⁻¹ := by rw [prod_inv_distrib, ← one_div]; exact (lt_div_iff₀ P0).2 hδ
  obtain ⟨η, hη, η0⟩ := ((lim.eventually (lt_mem_nhds a1)).and self_mem_nhdsWithin).exists
  replace η0 : 0 < η := η0
  set r : J → ℝ := fun j => 1 + δ j ^ 2 / v + η with hr
  have r1 : ∀ j, 1 < r j := fun j => by have : 0 ≤ δ j ^ 2 / v := by positivity
                                        simp only [hr]; linarith
  have p0 : ∀ j, 0 < 1 - (r j)⁻¹ := fun j => sub_pos.2 (inv_lt_one_of_one_lt₀ (r1 j))
  have p1 : ∀ j, 1 - (r j)⁻¹ < 1 := fun j => by have := inv_pos.2 (one_pos.trans (r1 j)); linarith
  have pr := fun j => isProbabilityMeasure_cell (d := δ j) (V := v) (p0 j) (p1 j)
  have N : IsNoise (fun j => cell (δ j) (1 - (r j)⁻¹) v) (fun _ => 1) v := fun j => by
    refine ⟨pr j, integrable_cell _ _ _, ?_⟩
    rw [div_one]
    refine cell_moments (p0 j) (p1 j) ?_
    rw [div_le_iff₀ (p0 j), sub_sub_cancel]
    have rp := one_pos.trans (r1 j)
    have : δ j ^ 2 ≤ v * (r j - 1) := by simp only [hr]; field_simp; nlinarith
    have k := mul_le_mul_of_nonneg_left this (inv_pos.2 rp).le
    refine k.trans (le_of_eq ?_); field_simp
  have k := (honest _ N (fun j => Y j - δ j) hg)
  have k2 : ∏ j, (r j)⁻¹ ≤ α := by
    refine le_trans ?_ (le_trans (measureReal_mono (s₁ := {δ}) ?_) k)
    · rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
      refine prod_le_prod₀ (fun j _ => (inv_pos.2 (one_pos.trans (r1 j))).le) fun j _ => ?_
      have := cell_real_ge (d := δ j) (V := v) (p0 j) (p1 j)
      rwa [sub_sub_cancel] at this
    · rintro x rfl; simpa using hY
  exact absurd hη (not_lt.2 k2)

omit [Fintype J] in
/-- Shifting the data along what is seen scales what is seen. -/
lemma rest_shift [Fintype J] [DecidableEq q] (hu : ∀ k l, ∑ j, u k j * u l j = if k = l then 1 else 0) (Y : J → ℝ) (l : ℝ) (j : J) :
    rest u (fun j => Y j - -(l * rest u Y j)) j = (1 + l) * rest u Y j := by
  have z : ∀ k, ∑ i, u k i * rest u Y i = 0 := fun k => by
    simp only [rest, mul_sub, sum_sub_distrib, mul_sum]
    rw [sum_comm (γ := J)]
    have : ∀ m, ∑ i, u k i * (u m i * ∑ i, u m i * Y i) = (if k = m then 1 else 0) * ∑ i, u m i * Y i := fun m => by
      rw [← hu k m, sum_mul]; exact sum_congr rfl fun j _ => by ring
    simp only [← mul_sum, this]; simp
  have : ∀ k, ∑ i, u k i * (Y i - -(l * rest u Y i)) = ∑ i, u k i * Y i := fun k => by
    have : ∀ i, u k i * (Y i - -(l * rest u Y i)) = u k i * Y i + l * (u k i * rest u Y i) := fun i => by ring
    simp only [this, sum_add_distrib, ← mul_sum, z]; ring
  rw [rest]; simp only [this]; simp only [rest]; ring

omit [Fintype q] in
/-- What a positive gain at the shifted levels says about what is seen. -/
lemma seen_lt_of_gain {c h x : J → ℝ} {l : ℝ} (g : 0 < gain c 0 (fun j => (1 + l) * x j) h v) :
    (1 + l) ^ 2 * ∑ j, c j ^ 2 * x j ^ 2 < v * ∑ j, (2 * c j - c j ^ 2) * (1 - h j) := by
  simp only [gain, Pi.zero_apply] at g
  have e1 : ∑ j, (c j ^ 2 - 0 ^ 2) * ((1 + l) * x j) ^ 2 = (1 + l) ^ 2 * ∑ j, c j ^ 2 * x j ^ 2 := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  have e2 : ∑ j, (2 * c j - c j ^ 2 - (2 * 0 - 0 ^ 2)) * (1 - h j) = ∑ j, (2 * c j - c j ^ 2) * (1 - h j) := sum_congr rfl fun j _ => by ring
  rw [e1, e2] at g
  linarith

/-- **A floor for the cohorts needed**, any credibilities: shifting all seen distances up by the same share `l`. If an honest test says yes at `Y`, then `v·S` exceeds the seen adjustments times
`(1 + l)²` for every `l` with `l²·Σx² < v·ln(1/α)`; with one common `c` this is `√(vS) ≥ √X + c√(v·ln(1/α))`. -/
theorem shifted_lt [DecidableEq q] (hu : ∀ k l, ∑ j, u k j * u l j = if k = l then 1 else 0) (hv : 0 < v) (hα : 0 < α) {T : Set (J → ℝ)} {c h : J → ℝ}
    (honest : ∀ ν : J → Measure ℝ, IsNoise ν (fun _ => 1) v → ∀ M : J → ℝ, gain c 0 (rest u M) h v ≤ 0 → (Measure.pi ν).real {x | (fun j => M j + x j) ∈ T} ≤ α)
    {Y : J → ℝ} (hY : Y ∈ T) {l : ℝ} (hl : l ^ 2 * ∑ j, rest u Y j ^ 2 < v * Real.log (1 / α)) :
    (1 + l) ^ 2 * ∑ j, c j ^ 2 * rest u Y j ^ 2 < v * ∑ j, (2 * c j - c j ^ 2) * (1 - h j) := by
  have g := gain_pos_of_yes hv honest hY (δ := fun j => -(l * rest u Y j)) (by
    have k : ∏ j, (1 + (-(l * rest u Y j)) ^ 2 / v) ≤ Real.exp (l ^ 2 * (∑ j, rest u Y j ^ 2) / v) := by
      have : l ^ 2 * (∑ j, rest u Y j ^ 2) / v = ∑ j, (-(l * rest u Y j)) ^ 2 / v := by
        rw [mul_sum, sum_div]; exact sum_congr rfl fun j _ => by ring
      rw [this, Real.exp_sum]
      exact prod_le_prod₀ (fun j _ => by positivity) fun j _ => by rw [add_comm]; exact Real.add_one_le_exp _
    have k2 : Real.exp (l ^ 2 * (∑ j, rest u Y j ^ 2) / v) < 1 / α := by
      rw [← Real.lt_log_iff_exp_lt (by positivity), div_lt_iff₀ hv]; linarith
    have := k.trans_lt k2
    rw [lt_div_iff₀ hα] at this; linarith)
  rw [funext (rest_shift hu Y l)] at g
  exact seen_lt_of_gain g

/-! ### Cohorts that are only uncorrelated -/

/-- Claims noise of the own means, uncorrelated between the cohorts, one variance `v` (own-noise units), finitely many values. -/
def IsJointNoise [DecidableEq J] (ν : Measure (J → ℝ)) (v : ℝ) : Prop :=
  IsProbabilityMeasure ν ∧ (∀ f : (J → ℝ) → ℝ, Integrable f ν) ∧ (∀ j, ∫ x, x j ∂ν = 0) ∧ ∀ i j, ∫ x, x i * x j ∂ν = if i = j then v else 0

section Mix
variable {κ : Type*} [Fintype κ]

/-- Finitely many tables `a k` with probabilities `r k`. -/
noncomputable def mix (r : κ → ℝ) (a : κ → J → ℝ) : Measure (J → ℝ) := ∑ k, ENNReal.ofReal (r k) • Measure.dirac (a k)

lemma integrable_mix (r : κ → ℝ) (a : κ → J → ℝ) (f : (J → ℝ) → ℝ) : Integrable f (mix r a) :=
  integrable_finsetSum_measure.2 fun _ _ => (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top

lemma integral_mix {r : κ → ℝ} (r0 : ∀ k, 0 ≤ r k) (a : κ → J → ℝ) (f : (J → ℝ) → ℝ) : ∫ x, f x ∂mix r a = ∑ k, r k * f (a k) := by
  rw [mix, integral_finsetSum_measure fun _ _ => (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal (r0 _)]

omit [Fintype J] in
lemma isProbabilityMeasure_mix {r : κ → ℝ} (r0 : ∀ k, 0 ≤ r k) (r1 : ∑ k, r k = 1) (a : κ → J → ℝ) : IsProbabilityMeasure (mix r a) := by
  constructor
  simp only [mix, _root_.sum_apply, FunLike.coe_smul, Pi.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => r0 k, r1, ENNReal.ofReal_one]

lemma mix_real_ge {r : κ → ℝ} (r0 : ∀ k, 0 ≤ r k) (r1 : ∑ k, r k = 1) (a : κ → J → ℝ) (k : κ) : r k ≤ (mix r a).real {a k} := by
  have := isProbabilityMeasure_mix r0 r1 a
  rw [measureReal_def, ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _), mix, _root_.sum_apply]
  refine le_trans ?_ (single_le_sum (f := fun i => (ENNReal.ofReal (r i) • Measure.dirac (a i)) {a k}) (fun _ _ => bot_le) (mem_univ k))
  simp

end Mix

/-- **Cantelli's inequality is attained in every direction**: uncorrelated noise with variance `v` that equals `δ` with probability `1 − p`, whenever `(1 − p)·Σδ² ≤ p·v`. -/
theorem exists_joint [DecidableEq J] [Nonempty J] {p : ℝ} (hv : 0 < v) (p0 : 0 < p) (p1 : p < 1) {δ : J → ℝ} (h : (1 - p) * ∑ j, δ j ^ 2 ≤ p * v) :
    ∃ ν : Measure (J → ℝ), IsJointNoise ν v ∧ 1 - p ≤ ν.real {δ} := by
  have q0 : 0 < 1 - p := by linarith
  set n : ℝ := (Fintype.card J : ℝ) with hn
  have n0 : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  set E := ∑ j, δ j ^ 2 with hE
  set K := (1 - p) / p / v with hK
  have K0 : 0 < K := by positivity
  have KE : K * E ≤ 1 := by rw [hK, div_div, div_mul_eq_mul_div, div_le_one (by positivity)]; exact h
  -- the square root of `1 − Kδδᵀ`
  set z := √(1 - K * E)
  have z0 : 0 ≤ z := Real.sqrt_nonneg _
  have zz : z ^ 2 = 1 - K * E := Real.sq_sqrt (by linarith)
  set s := K / (1 + z) with hs
  have sK : 2 * s - s ^ 2 * E = K := by
    have a1 : s * (1 + z) = K := by rw [hs]; field_simp
    have a2 : (1 + z) * (s * E) = (1 + z) * (1 - z) := by linear_combination E * a1 + zz
    have a3 := mul_left_cancel₀ (by positivity) a2
    linear_combination a1 - s * a3
  set ρ := √(v * n / p) with hρ
  have ρρ : ρ ^ 2 = v * n / p := Real.sq_sqrt (by positivity)
  let r : Option (J × Bool) → ℝ := fun k => k.elim (1 - p) fun _ => p / (2 * n)
  let a : Option (J × Bool) → J → ℝ := fun k => k.elim δ fun i j => -((1 - p) / p * δ j) + (if i.2 then 1 else -1) * (ρ * ((if j = i.1 then 1 else 0) - s * δ i.1 * δ j))
  have r0 : ∀ k, 0 ≤ r k := fun k => by rcases k with _ | k <;> simp only [r, Option.elim] <;> positivity
  have sum_r : ∀ f : Option (J × Bool) → ℝ, ∑ k, r k * f k = (1 - p) * f none + p / (2 * n) * ∑ i, (f (some (i, true)) + f (some (i, false))) := fun f => by
    rw [Fintype.sum_option, Fintype.sum_prod_type]; simp [r, mul_sum, mul_add]
  have r1 : ∑ k, r k = 1 := by
    have := sum_r fun _ => 1
    simp only [mul_one] at this
    rw [this, sum_const, card_univ, nsmul_eq_mul, ← hn]; field_simp; ring
  refine ⟨mix r a, ⟨isProbabilityMeasure_mix r0 r1 a, integrable_mix r a, fun j => ?_, fun i j => ?_⟩, mix_real_ge r0 r1 a none⟩
  · rw [integral_mix r0, sum_r]
    simp only [a, Option.elim, ite_true, Bool.false_eq_true, ite_false]
    have : ∀ i : J, (-((1 - p) / p * δ j) + 1 * (ρ * ((if j = i then 1 else 0) - s * δ i * δ j)) + (-((1 - p) / p * δ j) + -1 * (ρ * ((if j = i then 1 else 0) - s * δ i * δ j))))
        = -(2 * ((1 - p) / p * δ j)) := fun i => by ring
    simp only [this, sum_const, card_univ, nsmul_eq_mul, ← hn]
    field_simp; ring
  · rw [integral_mix r0, sum_r]
    simp only [a, Option.elim, ite_true, Bool.false_eq_true, ite_false]
    have k1 : ∀ l : J, ((-((1 - p) / p * δ i) + 1 * (ρ * ((if i = l then 1 else 0) - s * δ l * δ i))) * (-((1 - p) / p * δ j) + 1 * (ρ * ((if j = l then 1 else 0) - s * δ l * δ j)))
        + (-((1 - p) / p * δ i) + -1 * (ρ * ((if i = l then 1 else 0) - s * δ l * δ i))) * (-((1 - p) / p * δ j) + -1 * (ρ * ((if j = l then 1 else 0) - s * δ l * δ j))))
        = 2 * ((1 - p) / p) ^ 2 * (δ i * δ j) + 2 * ρ ^ 2 * ((if i = l then (if j = l then 1 else 0) else 0) - s * δ j * (if i = l then δ l else 0) - s * δ i * (if j = l then δ l else 0)
          + s ^ 2 * (δ i * δ j) * δ l ^ 2) := fun l => by split_ifs <;> ring
    have k2 : ∑ l, ((if i = l then (if j = l then (1 : ℝ) else 0) else 0) - s * δ j * (if i = l then δ l else 0) - s * δ i * (if j = l then δ l else 0) + s ^ 2 * (δ i * δ j) * δ l ^ 2)
        = (if i = j then 1 else 0) - K * (δ i * δ j) := by
      rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← hE]
      simp only [sum_ite_eq, mem_univ, ite_true, eq_comm (a := j) (b := i)]
      linear_combination -(δ i * δ j) * sK
    simp only [k1, sum_add_distrib, ← mul_sum, k2, sum_const, card_univ, nsmul_eq_mul, ← hn, ρρ]
    rw [hK]
    split_ifs <;> field_simp <;> ring

/-- **173 (b) is the best law-free test when the cohorts are only known to be uncorrelated.** `v` known, own means seen. If a test that is honest at level `α` for all such laws says yes at `Y`, then `v·S` exceeds
the seen adjustments times `(1 + l)²` for every `l` with `l²·Σx² < v·(1/α − 1)`; with one common `c` this is `√(vS) ≥ √X + t·c√v`, `t² = 1/α − 1`: 173 (b)'s own condition. -/
theorem shifted_lt_joint [DecidableEq J] [Nonempty J] [DecidableEq q] (hu : ∀ k l, ∑ j, u k j * u l j = if k = l then 1 else 0) (hv : 0 < v) (hα : 0 < α) (hα1 : α < 1) {T : Set (J → ℝ)} {c h : J → ℝ}
    (honest : ∀ ν : Measure (J → ℝ), IsJointNoise ν v → ∀ M : J → ℝ, gain c 0 (rest u M) h v ≤ 0 → ν.real {x | (fun j => M j + x j) ∈ T} ≤ α)
    {Y : J → ℝ} (hY : Y ∈ T) {l : ℝ} (hl : l ^ 2 * ∑ j, rest u Y j ^ 2 < v * (1 / α - 1)) :
    (1 + l) ^ 2 * ∑ j, c j ^ 2 * rest u Y j ^ 2 < v * ∑ j, (2 * c j - c j ^ 2) * (1 - h j) := by
  set E := l ^ 2 * ∑ j, rest u Y j ^ 2 with hE
  have E0 : 0 ≤ E := mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  have e : ∑ j, (-(l * rest u Y j)) ^ 2 = E := by rw [hE, mul_sum]; exact sum_congr rfl fun j _ => by ring
  -- a probability `1 − p` strictly between `α` and `v/(v + E)`
  have a1 : α < v / (v + E) := by
    rw [lt_div_iff₀ (by positivity)]
    have := mul_lt_mul_of_pos_left hl hα
    have k : α * (v * (1 / α - 1)) = v - α * v := by field_simp
    rw [k] at this; linarith
  have a2 : v / (v + E) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  set r := (α + v / (v + E)) / 2 with hr
  have r1 : α < r := by rw [hr]; linarith
  have r2 : r < v / (v + E) := by rw [hr]; linarith
  rw [lt_div_iff₀ (by positivity)] at r2
  obtain ⟨ν, N, hp⟩ := exists_joint hv (p := 1 - r) (by linarith) (by linarith) (δ := fun j => -(l * rest u Y j)) (by rw [e]; linarith)
  by_contra hc
  have g : gain c 0 (rest u fun j => Y j - -(l * rest u Y j)) h v ≤ 0 := by
    by_contra! g
    rw [funext (rest_shift hu Y l)] at g
    exact hc (seen_lt_of_gain g)
  have := N.1
  have k := honest ν N _ g
  have k2 : ν.real {fun j => -(l * rest u Y j)} ≤ α := (measureReal_mono (by rintro x rfl; simpa using hY)).trans k
  linarith

/-! ### The gain of the whole procedure -/

/-- **No proof of a gain for a rule with bounded adjustments.** `R` turns the own means into rates, with `k` chosen on the same data or in any other way; noise variance one per unit of volume, known.
If its adjustments stay bounded however large a claim is, `Σw(R(y) − y)² ≤ A` for all data, then a test that says "`R` has a smaller mean total error than own experience" wrongly with probability at most `α < 1`
in every world of independent claims says so only for data that `R` does not change at all. A fixed `k` escapes: its adjustment grows with the claim. -/
theorem procedure_never {w : J → ℝ} (hw : ∀ j, 0 < w j) {R : (J → ℝ) → J → ℝ} (hR : Measurable R) {A : ℝ} (hA : ∀ y, ∑ j, w j * (R y j - y j) ^ 2 ≤ A) {T : Set (J → ℝ)} (hα : α < 1)
    (honest : ∀ K, 1 ≤ K → ∀ μ : J → ℝ, (Fintype.card J : ℝ) ≤ coinRisk K w μ R → (Measure.pi fun _ : J => coin K).real {ξ | (fun i => μ i + ξ i / √(w i)) ∈ T} ≤ α)
    {Y : J → ℝ} (hY : Y ∈ T) : R Y = Y := by
  by_contra hne
  set Q := ∑ j, w j * (R Y j - Y j) ^ 2 with hQ
  have Q0 : 0 < Q := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
    exact sum_pos' (fun j _ => mul_nonneg (hw j).le (sq_nonneg _)) ⟨j, mem_univ j, by have := sub_ne_zero.2 hj; have := hw j; positivity⟩
  have A0 : 0 < A := Q0.trans_le (hA Y)
  set n : ℝ := (Fintype.card J : ℝ) with hn
  have n0 : 0 ≤ n := Nat.cast_nonneg _
  set η := Q / (4 * (n + 1)) with hη
  have η0 : 0 < η := by positivity
  -- a claim so rare that the seen data are nearly certain
  have lim : Filter.Tendsto (fun K : ℝ => 1 / K ^ 2) Filter.atTop (nhds 0) := by simpa using (tendsto_pow_neg_atTop (𝕜 := ℝ) (n := 2) (by norm_num))
  have lim1 : Filter.Tendsto (fun K : ℝ => (1 - 1 / K ^ 2) ^ Fintype.card J) Filter.atTop (nhds 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub lim).pow (Fintype.card J)
  have lim2 : Filter.Tendsto (fun K : ℝ => (Q + A / η) * (1 / K ^ 2) * n) Filter.atTop (nhds 0) := by simpa using (lim.const_mul (Q + A / η)).mul_const n
  obtain ⟨K, ⟨hK, hK2⟩, hK1⟩ := (((lim1.eventually (lt_mem_nhds hα)).and (lim2.eventually (gt_mem_nhds (show 0 < Q / 4 by positivity)))).and (Filter.eventually_ge_atTop 1)).exists
  have := isProbabilityMeasure_coin hK1
  have K0 : 0 < K := by linarith
  have sq2 : ∫ ξ : J → ℝ, ∑ j, ξ j ^ 2 ∂Measure.pi (fun _ : J => coin K) = n := by
    rw [integral_finsetSum _ fun j _ => integrable_coin hK1 (by fun_prop)]
    have : ∀ j : J, ∫ ξ : J → ℝ, ξ j ^ 2 ∂Measure.pi (fun _ : J => coin K) = 1 := fun j => by
      rw [← integral_sq_coin hK1]
      have h := integral_map (μ := Measure.pi fun _ : J => coin K) (φ := Function.eval j) (measurable_pi_apply j).aemeasurable (f := fun x : ℝ => x ^ 2) (by fun_prop)
      rw [(measurePreserving_eval (fun _ : J => coin K) j).map_eq] at h
      exact h.symm
    simp [this, hn]
  have low : n ≤ coinRisk K w Y R := by
    have pw : ∀ᵐ ξ ∂Measure.pi (fun _ : J => coin K), Q - (Q + A / η) * (1 / K ^ 2) * ∑ j, ξ j ^ 2 + (1 - η) * ∑ j, ξ j ^ 2 ≤ ∑ j, w j * (R (fun i => Y i + ξ i / √(w i)) j - Y j) ^ 2 := by
      have : ∀ᵐ x ∂Measure.pi fun _ : J => coin K, ∀ j, x j = K ∨ x j = -K ∨ x j = 0 :=
        ae_all_iff.2 fun j => (measurePreserving_eval (fun _ : J => coin K) j).quasiMeasurePreserving.ae (ae_coin K)
      filter_upwards [this] with ξ hξ
      by_cases h0 : ξ = 0
      · subst h0; simp [hQ]
      · have big : K ^ 2 ≤ ∑ j, ξ j ^ 2 := by
          obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
          have : ξ j ^ 2 = K ^ 2 := by
            rcases hξ j with h | h | h
            · rw [h]
            · rw [h]; ring
            · exact absurd h hj
          rw [← this]; exact single_le_sum (f := fun j => ξ j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)
        set y : J → ℝ := fun i => Y i + ξ i / √(w i) with hy
        have b := hA y
        have k1 : (1 - η) * ∑ j, ξ j ^ 2 - A / η ≤ ∑ j, w j * (R y j - Y j) ^ 2 := by
          have : (1 - η) * ∑ j, ξ j ^ 2 - 1 / η * ∑ j, w j * (R y j - y j) ^ 2 ≤ ∑ j, w j * (R y j - Y j) ^ 2 := by
            rw [mul_sum, mul_sum, ← sum_sub_distrib]
            refine sum_le_sum fun j _ => ?_
            have s := Real.sq_sqrt (hw j).le
            have s0 := Real.sqrt_pos.2 (hw j)
            have e1 : R y j - Y j = (R y j - y j) + ξ j / √(w j) := by simp only [hy]; ring
            set D := R y j - y j
            have e2 : w j * (D + ξ j / √(w j)) ^ 2 = w j * D ^ 2 + 2 * (√(w j) * D) * ξ j + ξ j ^ 2 := by
              have : (√(w j) * D) ^ 2 = w j * D ^ 2 := by rw [mul_pow, s]
              rw [← this]; nth_rewrite 1 [← s]; field_simp
              ring
            rw [e1, e2, ← sub_nonneg]
            have : w j * D ^ 2 + 2 * (√(w j) * D) * ξ j + ξ j ^ 2 - ((1 - η) * ξ j ^ 2 - 1 / η * (w j * D ^ 2)) = w j * D ^ 2 + (√(w j) * D + η * ξ j) ^ 2 / η := by
              have : (√(w j) * D) ^ 2 = w j * D ^ 2 := by rw [mul_pow, s]
              field_simp; linear_combination -this
            rw [this]; have := (hw j).le; positivity
          have k := mul_le_mul_of_nonneg_left b (one_div_pos.2 η0).le
          have e : 1 / η * A = A / η := by ring
          linarith
        have k2 : 1 ≤ 1 / K ^ 2 * ∑ j, ξ j ^ 2 := by rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]; linarith
        have k3 := mul_le_mul_of_nonneg_left k2 (show 0 ≤ Q + A / η by positivity)
        linarith
    have iS : Integrable (fun ξ : J → ℝ => ∑ j, ξ j ^ 2) (Measure.pi fun _ : J => coin K) := integrable_coin hK1 (by fun_prop)
    have := integral_mono_ae (((integrable_const Q).sub (iS.const_mul _)).add (iS.const_mul _)) (integrable_coin hK1 (measurable_err hR w Y)) pw
    rw [coinRisk]
    refine le_trans ?_ this
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [integral_add (integrable_sub₂ (integrable_const Q) (iS.const_mul _)) (iS.const_mul _), integral_sub (integrable_const Q) (iS.const_mul _), integral_const_mul, integral_const_mul, sq2]
    simp only [integral_const, probReal_univ, one_smul]
    have : η * n ≤ Q / 4 := by rw [hη, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have k := (real_pi_zero_ge (J := J) hK1).trans (le_trans (measureReal_mono ?_) (honest K hK1 Y low))
  · linarith
  · rintro ξ rfl; simpa using hY

end Credibility.GainShown
