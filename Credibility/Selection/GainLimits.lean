import Credibility.Selection.GainCertificate
import Credibility.Selection.LawFree
/-!
# What no data can show about credibility's gain (Finding 174)

Any data set, however many years and cohorts, is with probability near one what a world with **any** levels one likes would show, if the claims law may have rare large claims
(`exists_world`). So no test that is honest for every claims law ever says yes to "in this portfolio the rates of the rule beat own experience" (`realised_never`: the levels may
be the own means themselves) or to "credibility beats the average" (`average_never`: the levels may all be equal). Every world here has independent claims with finitely many values
and one noise variance per unit of volume: what makes the tests impossible is the unknown tail alone.
With the own means only and a known variance, a law-free lower bound for the **mean** gain over own experience can never exceed the plug-in value that takes the seen
adjustments for real level differences (`ceiling`), and a test of the realised gain needs about `(kurtosis − 1)·ln(1/α)` cohorts (`realised_floor`).
-/

open Finset MeasureTheory ProbabilityTheory

open Credibility.KPrice

namespace Credibility.GainShown

/-! ### Any data set fits any levels -/

/-- Noise that is `d` with probability `1 − p`, and else one of two values that put the mean at zero and the variance at `V`. -/
noncomputable def cell (d p V : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - p) • Measure.dirac d + (ENNReal.ofReal (p / 2) • Measure.dirac (-(d * (1 - p) / p) + √(V / p - (1 - p) * d ^ 2 / p ^ 2))
    + ENNReal.ofReal (p / 2) • Measure.dirac (-(d * (1 - p) / p) - √(V / p - (1 - p) * d ^ 2 / p ^ 2)))

lemma integrable_cell (d p V : ℝ) (f : ℝ → ℝ) : Integrable f (cell d p V) := by
  have i : ∀ (a : ℝ) (c : ENNReal), c ≠ ⊤ → Integrable f (c • Measure.dirac a) := fun a c hc => (integrable_dirac eNorm_lt_top).smul_measure hc
  exact (i _ _ ENNReal.ofReal_ne_top).add_measure ((i _ _ ENNReal.ofReal_ne_top).add_measure (i _ _ ENNReal.ofReal_ne_top))

lemma integral_cell {d p V : ℝ} (p0 : 0 < p) (p1 : p < 1) (f : ℝ → ℝ) : ∫ x, f x ∂cell d p V
    = (1 - p) * f d + (p / 2 * f (-(d * (1 - p) / p) + √(V / p - (1 - p) * d ^ 2 / p ^ 2)) + p / 2 * f (-(d * (1 - p) / p) - √(V / p - (1 - p) * d ^ 2 / p ^ 2))) := by
  have i : ∀ (a : ℝ) (c : ENNReal), c ≠ ⊤ → Integrable f (c • Measure.dirac a) := fun a c hc => (integrable_dirac eNorm_lt_top).smul_measure hc
  rw [cell, integral_add_measure (i _ _ ENNReal.ofReal_ne_top) ((i _ _ ENNReal.ofReal_ne_top).add_measure (i _ _ ENNReal.ofReal_ne_top)),
    integral_add_measure (i _ _ ENNReal.ofReal_ne_top) (i _ _ ENNReal.ofReal_ne_top)]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]

lemma isProbabilityMeasure_cell {d p V : ℝ} (p0 : 0 < p) (p1 : p < 1) : IsProbabilityMeasure (cell d p V) := by
  constructor
  simp only [cell, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) (by linarith), ← ENNReal.ofReal_add (by linarith) (by linarith), ← ENNReal.ofReal_one]
  congr 1; ring

lemma cell_real_ge {d p V : ℝ} (p0 : 0 < p) (p1 : p < 1) : 1 - p ≤ (cell d p V).real {d} := by
  have := isProbabilityMeasure_cell (d := d) (V := V) p0 p1
  rw [measureReal_def, ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
  simp only [cell, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply,
    Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, mul_one]
  exact le_add_right le_rfl

/-- The two rare values can put the mean at zero and the variance at `V` as long as `(1 − p)d²/p ≤ V`. -/
lemma cell_moments {d p V : ℝ} (p0 : 0 < p) (p1 : p < 1) (h : (1 - p) * d ^ 2 / p ≤ V) : ∫ x, x ∂cell d p V = 0 ∧ ∫ x, x ^ 2 ∂cell d p V = V := by
  refine ⟨by rw [integral_cell p0 p1]; field_simp; ring, ?_⟩
  have r : 0 ≤ V / p - (1 - p) * d ^ 2 / p ^ 2 := by
    have : V / p - (1 - p) * d ^ 2 / p ^ 2 = (V - (1 - p) * d ^ 2 / p) / p := by field_simp
    rw [this]; exact div_nonneg (sub_nonneg.2 h) p0.le
  have s := Real.sq_sqrt r
  rw [integral_cell p0 p1]
  set z := √(V / p - (1 - p) * d ^ 2 / p ^ 2)
  have : (1 - p) * d ^ 2 + (p / 2 * (-(d * (1 - p) / p) + z) ^ 2 + p / 2 * (-(d * (1 - p) / p) - z) ^ 2)
      = (1 - p) * d ^ 2 + p * (d * (1 - p) / p) ^ 2 + p * z ^ 2 := by ring
  rw [this, s]; field_simp; ring

/-- Independent claims noise in cells `i` of volume `w i`: finitely many values (so all moments), mean zero, variance `v/w i`. -/
def IsNoise {I : Type*} (ν : I → Measure ℝ) (w : I → ℝ) (v : ℝ) : Prop :=
  ∀ i, IsProbabilityMeasure (ν i) ∧ (∀ f : ℝ → ℝ, Integrable f (ν i)) ∧ ∫ x, x ∂ν i = 0 ∧ ∫ x, x ^ 2 ∂ν i = v / w i

variable {I : Type*} [Fintype I]

/-- **Any data set, any levels.** For data `y` and levels `M`, whatever they are, some independent noise with one variance per unit of volume gives levels `M` the data `y`
with probability as near one as one likes. -/
theorem exists_world {w : I → ℝ} (hw : ∀ i, 0 < w i) (y M : I → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ v, 0 < v ∧ ∃ ν : I → Measure ℝ, IsNoise ν w v ∧ 1 - δ ≤ (Measure.pi ν).real {fun i => y i - M i} := by
  set n : ℝ := (Fintype.card I : ℝ)
  have n0 : 0 ≤ n := Nat.cast_nonneg _
  set p := min (1 / 2) (δ / (n + 1)) with hp
  have p0 : 0 < p := lt_min (by norm_num) (by positivity)
  have p1 : p < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have pd : n * p ≤ δ := by
    have := min_le_right (1 / 2) (δ / (n + 1))
    rw [← hp, le_div_iff₀ (by positivity)] at this; linarith
  set d : I → ℝ := fun i => y i - M i with hd
  set v := 1 + ∑ i, w i * ((1 - p) * d i ^ 2 / p) with hv
  have q0 : 0 < 1 - p := by linarith
  have t0 : ∀ i, 0 ≤ w i * ((1 - p) * d i ^ 2 / p) := fun i => mul_nonneg (hw i).le (by positivity)
  have v0 : 0 < v := by rw [hv]; linarith [sum_nonneg fun i (_ : i ∈ univ) => t0 i]
  have vi : ∀ i, (1 - p) * d i ^ 2 / p ≤ v / w i := fun i => by
    rw [le_div_iff₀ (hw i), hv]; linarith [single_le_sum (f := fun i => w i * ((1 - p) * d i ^ 2 / p)) (fun i _ => t0 i) (mem_univ i)]
  have pr : ∀ i, IsProbabilityMeasure (cell (d i) p (v / w i)) := fun i => isProbabilityMeasure_cell p0 p1
  refine ⟨v, v0, fun i => cell (d i) p (v / w i), fun i => ⟨pr i, integrable_cell _ _ _, cell_moments p0 p1 (vi i)⟩, ?_⟩
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  have b : 1 - δ ≤ (1 - p) ^ Fintype.card I := by
    have := one_add_mul_le_pow (a := -p) (by linarith) (Fintype.card I)
    have e : 1 + -p = 1 - p := by ring
    rw [e] at this
    refine le_trans ?_ this
    change _ ≤ 1 + n * -p
    linarith
  refine b.trans ?_
  rw [← card_univ, ← prod_const]
  exact prod_le_prod₀ (fun _ _ => q0.le) fun i _ => cell_real_ge p0 p1

variable {J τ : Type*} [Fintype J] [Fintype τ]

omit [Fintype J] in
/-- Own experience: a cohort's claims over its years, weighted by volume. -/
noncomputable def ownMean (w y : J × τ → ℝ) (j : J) : ℝ := (∑ t, w (j, t) * y (j, t)) / ∑ t, w (j, t)

/-- **No honest test shows a gain over own experience in the portfolio at hand, for any rule.** `T`: the data (every year of every cohort) on which the test says that the rule `R` has a smaller total
error than own experience. If in every world it says so wrongly with probability at most `α < 1`, it never says so. -/
theorem realised_never {w : J × τ → ℝ} (hw : ∀ i, 0 < w i) (R : (J × τ → ℝ) → J → ℝ) {T : Set (J × τ → ℝ)} {α : ℝ} (hα : α < 1)
    (h : ∀ v, 0 < v → ∀ ν, IsNoise ν w v → ∀ μ : J → ℝ, (Measure.pi ν).real {x | (fun i => μ i.1 + x i) ∈ T ∧
      ∑ j, (∑ t, w (j, t)) * (ownMean w (fun i => μ i.1 + x i) j - μ j) ^ 2 ≤ ∑ j, (∑ t, w (j, t)) * (R (fun i => μ i.1 + x i) j - μ j) ^ 2} ≤ α) : T = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun y hy => ?_
  obtain ⟨v, v0, ν, hν, hp⟩ := exists_world hw y (fun i => ownMean w y i.1) (δ := (1 - α) / 2) (by linarith)
  have := fun i => (hν i).1
  have k : (Measure.pi ν).real {fun i => y i - ownMean w y i.1} ≤ α := by
    refine le_trans (measureReal_mono ?_) (h v v0 ν hν (ownMean w y))
    rintro x rfl
    simp only [Set.mem_ofPred_eq, add_sub_cancel, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sum_const_zero]
    exact ⟨hy, sum_nonneg fun j _ => mul_nonneg (sum_nonneg fun t _ => (hw _).le) (sq_nonneg _)⟩
  linarith

/-- With equal levels every credibility loses to the average fitted on the same data. -/
lemma gain_equal (c h : J → ℝ) (v : ℝ) : gain c 1 0 h v = -(v * ∑ j, (1 - c j) ^ 2 * (1 - h j)) := by
  simp only [gain, Pi.one_apply, Pi.zero_apply, mul_sum, ← sum_neg_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

/-- **No honest test shows that the average can be beaten.** `T`: the data on which the test says that the levels differ (so that some credibility beats the average, `gain_equal`). If it says so with
probability at most `α < 1` in every world with equal levels, it never says so. -/
theorem average_never {w : I → ℝ} (hw : ∀ i, 0 < w i) {T : Set (I → ℝ)} {α : ℝ} (hα : α < 1)
    (h : ∀ v, 0 < v → ∀ ν, IsNoise ν w v → ∀ m : ℝ, (Measure.pi ν).real {x | (fun i => m + x i) ∈ T} ≤ α) : T = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun y hy => ?_
  obtain ⟨v, v0, ν, hν, hp⟩ := exists_world hw y (fun _ => 0) (δ := (1 - α) / 2) (by linarith)
  have := fun i => (hν i).1
  have k : (Measure.pi ν).real {fun i => y i - 0} ≤ α := by
    refine le_trans (measureReal_mono ?_) (h v v0 ν hν 0)
    rintro x rfl
    simpa using hy
  linarith

/-! ### Own means only, known variance -/

section Means
variable {q : Type*} [Fintype q] {u : q → J → ℝ} {v α : ℝ}

/-- **The most a law-free bound can say.** `L` sees the own means `Y` (own-noise units, variance `v` known). If in every world with the rare-claim law `coin K` a positive `L` exceeds the mean
gain with probability at most `α < 1`, then `L` is at most the gain that takes what is seen for the true levels. -/
theorem ceiling {L : (J → ℝ) → ℝ} {c d : J → ℝ} (hα : α < 1)
    (h : ∀ K, 1 ≤ K → ∀ M : J → ℝ, (Measure.pi fun _ : J => coin K).real {ξ | 0 < L (fun j => M j + √v * ξ j) ∧
      gain c d (rest u M) (fun j => ∑ l, u l j ^ 2) v < L (fun j => M j + √v * ξ j)} ≤ α) (Y : J → ℝ) :
    L Y ≤ max 0 (gain c d (rest u Y) (fun j => ∑ l, u l j ^ 2) v) := by
  by_contra! hc
  obtain ⟨c0, c1⟩ := max_lt_iff.1 hc
  have lim : Filter.Tendsto (fun K : ℝ => (1 - 1 / K ^ 2) ^ Fintype.card J) Filter.atTop (nhds 1) := by
    have : Filter.Tendsto (fun K : ℝ => 1 / K ^ 2) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_neg_atTop (𝕜 := ℝ) (n := 2) (by norm_num))
    have k := ((tendsto_const_nhds (x := (1 : ℝ))).sub this).pow (Fintype.card J)
    simpa using k
  classical
  obtain ⟨K, hK, hK1⟩ := ((lim.eventually (lt_mem_nhds hα)).and (Filter.eventually_ge_atTop 1)).exists
  have := isProbabilityMeasure_coin hK1
  have k := (real_pi_zero_ge (J := J) hK1).trans (le_trans (measureReal_mono ?_) (h K hK1 Y))
  · linarith
  · rintro ξ rfl
    simpa using ⟨c0, c1⟩

/-- **How many cohorts a test of the realised gain needs.** The test sees the own means and may know that the claims law is `coin K`, of kurtosis `K²`; `R` is any rule. If it is honest at level `α` and says yes
for some data, then `(1 − 1/K²)^J ≤ α`: at least `(K² − 1)·ln(1/α)` cohorts. -/
theorem realised_floor {K : ℝ} (hK : 1 ≤ K) (R : (J → ℝ) → J → ℝ) {T : Set (J → ℝ)}
    (h : ∀ M : J → ℝ, (Measure.pi fun _ : J => coin K).real {ξ | (fun j => M j + √v * ξ j) ∈ T ∧
      ∑ j, (√v * ξ j) ^ 2 ≤ ∑ j, (R (fun j => M j + √v * ξ j) j - M j) ^ 2} ≤ α) (hT : T.Nonempty) : (1 - 1 / K ^ 2) ^ Fintype.card J ≤ α := by
  obtain ⟨Y, hY⟩ := hT
  have := isProbabilityMeasure_coin hK
  refine (real_pi_zero_ge (J := J) hK).trans (le_trans (measureReal_mono ?_) (h Y))
  rintro ξ rfl
  simpa using ⟨hY, sum_nonneg fun j _ => sq_nonneg _⟩

/-- The same as a number of cohorts. -/
theorem realised_floor_card {K : ℝ} (hK : 1 < K) (h : (1 - 1 / K ^ 2) ^ Fintype.card J ≤ α) : (K ^ 2 - 1) * Real.log (1 / α) ≤ Fintype.card J := by
  have k2 : 1 < K ^ 2 := one_lt_pow₀ hK two_ne_zero
  have q0 : 0 < 1 - 1 / K ^ 2 := by rw [sub_pos, div_lt_one (by positivity)]; exact k2
  have l := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at l
  -- `−ln(1 − 1/K²) ≤ 1/(K² − 1)`
  have m := Real.one_sub_inv_le_log_of_pos q0
  have e : 1 - (1 - 1 / K ^ 2)⁻¹ = -(1 / (K ^ 2 - 1)) := by
    have : K ^ 2 - 1 ≠ 0 := by linarith
    have : K ^ 2 ≠ 0 := by positivity
    field_simp; ring
  rw [e] at m
  have p : 0 < K ^ 2 - 1 := by linarith
  have n0 : (0 : ℝ) ≤ Fintype.card J := Nat.cast_nonneg _
  have r : (Fintype.card J : ℝ) * -(1 / (K ^ 2 - 1)) ≤ Real.log α := (mul_le_mul_of_nonneg_left m n0).trans l
  rw [one_div, Real.log_inv]
  have r2 := mul_le_mul_of_nonneg_left r p.le
  have : (K ^ 2 - 1) * ((Fintype.card J : ℝ) * -(1 / (K ^ 2 - 1))) = -Fintype.card J := by field_simp
  rw [this] at r2; linarith

end Means

end Credibility.GainShown
