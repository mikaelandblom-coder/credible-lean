import Credibility.Selection.ScorePrice
/-!
# With any claims law allowed, own experience has the smallest price (Finding 168)

`coin K` pays `±K` with probability `1/(2K²)` each: mean zero, variance one, kurtosis `K²`. One outlying cohort can then be a rare large claim or a real level, and the
own means do not say which. Hence **no** rule for the rates that sees one mean per cohort (not the separate years), with known variances, any volumes and independent cohorts, guarantees less than `J` cohorts' noise more than the
right tariff (`exists_tariff_price_ge`), or `J − 1` more than the best fixed `k` with the volume-weighted average (`exists_average_price_ge`).
Own experience loses `J`: over all claims laws together no rule on the own means guards better. So a guarantee such as Finding 167's must depend on how skewed the claims are.
-/

open Finset MeasureTheory ProbabilityTheory Filter

open Credibility.SpreadPrice (wAvg)

namespace Credibility.KPrice

/-- A rare large claim: `±K` with probability `1/(2K²)` each, else nothing. -/
noncomputable def coin (K : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 / (2 * K ^ 2)) • Measure.dirac K + ENNReal.ofReal (1 / (2 * K ^ 2)) • Measure.dirac (-K) + ENNReal.ofReal (1 - 1 / K ^ 2) • Measure.dirac 0

variable {K : ℝ}

lemma one_div_sq_le (hK : 1 ≤ K) : 1 / K ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ hK

lemma integral_coin (hK : 1 ≤ K) (f : ℝ → ℝ) : ∫ x, f x ∂coin K = 1 / (2 * K ^ 2) * f K + 1 / (2 * K ^ 2) * f (-K) + (1 - 1 / K ^ 2) * f 0 := by
  have i : ∀ (a : ℝ) (c : ENNReal), c ≠ ⊤ → Integrable f (c • Measure.dirac a) := fun a c hc => (integrable_dirac eNorm_lt_top).smul_measure hc
  have h1 := one_div_sq_le hK
  rw [coin, integral_add_measure ((i _ _ ENNReal.ofReal_ne_top).add_measure (i _ _ ENNReal.ofReal_ne_top)) (i _ _ ENNReal.ofReal_ne_top),
    integral_add_measure (i _ _ ENNReal.ofReal_ne_top) (i _ _ ENNReal.ofReal_ne_top)]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by linarith)]

lemma isProbabilityMeasure_coin (hK : 1 ≤ K) : IsProbabilityMeasure (coin K) := by
  have h1 := one_div_sq_le hK
  constructor
  simp only [coin, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by linarith), ← ENNReal.ofReal_one]
  congr 1; field_simp; ring

/-- Mean zero. -/
lemma integral_id_coin (hK : 1 ≤ K) : ∫ x, x ∂coin K = 0 := by rw [integral_coin hK]; ring

/-- Variance one. -/
lemma integral_sq_coin (hK : 1 ≤ K) : ∫ x, x ^ 2 ∂coin K = 1 := by
  rw [integral_coin hK]; have : K ≠ 0 := by positivity
  field_simp; ring

/-- The fourth moment is `K²`: this is what the guarantee of Finding 167 pays for. -/
lemma integral_four_coin (hK : 1 ≤ K) : ∫ x, x ^ 4 ∂coin K = K ^ 2 := by
  rw [integral_coin hK]; have : K ≠ 0 := by positivity
  field_simp; ring

lemma coin_real_ge (a : ℝ) (hK : 1 ≤ K) (ha : a = K ∨ a = -K) : 1 / (2 * K ^ 2) ≤ (coin K).real {a} := by
  have := isProbabilityMeasure_coin hK
  rw [measureReal_def, ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
  rcases ha with rfl | rfl <;> simp only [coin, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply,
    Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, mul_one]
  · exact le_add_right (le_add_right le_rfl)
  · exact le_add_right (le_add_left le_rfl)

lemma coin_real_zero_ge (hK : 1 ≤ K) : 1 - 1 / K ^ 2 ≤ (coin K).real {0} := by
  have := isProbabilityMeasure_coin hK
  rw [measureReal_def, ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
  simp only [coin, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply,
    Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, mul_one]
  exact le_add_left le_rfl

lemma ae_coin (K : ℝ) : ∀ᵐ x ∂coin K, x = K ∨ x = -K ∨ x = 0 := by
  have mS : MeasurableSet {x : ℝ | x = K ∨ x = -K ∨ x = 0} :=
    (measurableSet_singleton K).union ((measurableSet_singleton (-K)).union (measurableSet_singleton 0))
  have h : ∀ a : ℝ, (a = K ∨ a = -K ∨ a = 0) → ∀ c : ENNReal, ∀ᵐ x ∂(c • Measure.dirac a), x = K ∨ x = -K ∨ x = 0 := fun a ha c =>
    Measure.ae_smul_measure ((ae_dirac_iff mS).2 ha) c
  rw [coin, ae_add_measure_iff, ae_add_measure_iff]
  exact ⟨⟨h K (.inl rfl) _, h (-K) (.inr (.inl rfl)) _⟩, h 0 (.inr (.inr rfl)) _⟩

variable {J : Type*} [Fintype J]

/-- Every rule has a mean error under these laws: finitely many data sets. -/
lemma integrable_coin (hK : 1 ≤ K) {f : (J → ℝ) → ℝ} (hf : Measurable f) : Integrable f (Measure.pi fun _ : J => coin K) := by
  classical
  have := isProbabilityMeasure_coin hK
  set S : Finset (J → ℝ) := Fintype.piFinset fun _ => {K, -K, 0} with hS
  refine .of_bound hf.aestronglyMeasurable (∑ x ∈ S, |f x|) ?_
  have : ∀ᵐ x ∂Measure.pi fun _ : J => coin K, ∀ j, x j = K ∨ x j = -K ∨ x j = 0 :=
    ae_all_iff.2 fun j => (measurePreserving_eval (fun _ : J => coin K) j).quasiMeasurePreserving.ae (ae_coin K)
  filter_upwards [this] with x hx
  exact single_le_sum (f := fun x => |f x|) (fun _ _ => abs_nonneg _) (Fintype.mem_piFinset.2 fun j => by simpa using hx j)

/-- A mean of something nonnegative is at least what a few data sets contribute. -/
lemma sum_le_integral (hK : 1 ≤ K) {f : (J → ℝ) → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) (S : Finset (J → ℝ)) :
    ∑ x ∈ S, (Measure.pi fun _ : J => coin K).real {x} * f x ≤ ∫ x, f x ∂Measure.pi fun _ : J => coin K := by
  have := isProbabilityMeasure_coin hK
  have i := integrable_coin hK hf
  have h := setIntegral_finset S i.integrableOn
  simp only [smul_eq_mul] at h
  rw [← h]
  exact setIntegral_le_integral i (.of_forall h0)

variable [DecidableEq J]

lemma real_pi_single_ge (hK : 1 ≤ K) (j : J) {a : ℝ} (ha : a = K ∨ a = -K) :
    1 / (2 * K ^ 2) * (1 - 1 / K ^ 2) ^ Fintype.card J ≤ (Measure.pi fun _ : J => coin K).real {Pi.single j a} := by
  have := isProbabilityMeasure_coin hK
  have q0 : 0 ≤ 1 - 1 / K ^ 2 := by linarith [one_div_sq_le hK]
  have q1 : 1 - 1 / K ^ 2 ≤ 1 := by linarith [show 0 ≤ 1 / K ^ 2 by positivity]
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod, ← mul_prod_erase univ _ (mem_univ j), Pi.single_eq_same]
  refine mul_le_mul (coin_real_ge a hK ha) ?_ (by positivity) ENNReal.toReal_nonneg
  calc (1 - 1 / K ^ 2) ^ Fintype.card J ≤ (1 - 1 / K ^ 2) ^ (univ.erase j).card :=
        pow_le_pow_of_le_one q0 q1 (by rw [card_erase_of_mem (mem_univ j), card_univ]; omega)
    _ = ∏ _i ∈ univ.erase j, (1 - 1 / K ^ 2) := by rw [prod_const]
    _ ≤ _ := prod_le_prod₀ (fun _ _ => q0) fun i hi => by rw [Pi.single_eq_of_ne (ne_of_mem_erase hi)]; exact coin_real_zero_ge hK

omit [DecidableEq J] in
lemma real_pi_zero_ge (hK : 1 ≤ K) : (1 - 1 / K ^ 2) ^ Fintype.card J ≤ (Measure.pi fun _ : J => coin K).real {0} := by
  have := isProbabilityMeasure_coin hK
  have q0 : 0 ≤ 1 - 1 / K ^ 2 := by linarith [one_div_sq_le hK]
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod, ← card_univ, ← prod_const]
  exact prod_le_prod₀ (fun _ _ => q0) fun i _ => coin_real_zero_ge hK

/-- Mean total error, in units of the noise variance, of any rule `R` that turns the cohorts' own averages into rates: volumes `w`, levels `μ`, noise `ξ/√w` with
independent `ξ` of law `coin K`. -/
noncomputable def coinRisk (K : ℝ) (w μ : J → ℝ) (R : (J → ℝ) → J → ℝ) : ℝ :=
  ∫ ξ, ∑ j, w j * (R (fun i => μ i + ξ i / √(w i)) j - μ j) ^ 2 ∂Measure.pi fun _ : J => coin K

omit [DecidableEq J] in
lemma measurable_err {R : (J → ℝ) → J → ℝ} (hR : Measurable R) (w μ : J → ℝ) :
    Measurable fun ξ : J → ℝ => ∑ j, w j * (R (fun i => μ i + ξ i / √(w i)) j - μ j) ^ 2 := by
  refine Finset.measurable_fun_sum _ fun j _ => ((Measurable.sub_const ?_ _).pow_const 2).const_mul _
  refine (measurable_pi_apply j).comp (hR.comp ?_)
  exact measurable_pi_iff.2 fun i => ((measurable_pi_apply i).div_const _).const_add _

/-- **What a bounded loss forces**: an outlier must be believed. -/
lemma sq_le_of_bounded {R : (J → ℝ) → J → ℝ} (hR : Measurable R) {w : J → ℝ} (hw : ∀ j, 0 < w j) {C : ℝ}
    (hC : ∀ K, 1 ≤ K → ∀ μ, coinRisk K w μ R ≤ C) (j : J) (k : ℝ) :
    (√(w j) * R (fun i => (Pi.single j k : J → ℝ) i / √(w i)) j - k) ^ 2 ≤ C := by
  set μ : J → ℝ := fun i => (Pi.single j k : J → ℝ) i / √(w i) with hμ
  set L := (√(w j) * R μ j - k) ^ 2 with hL
  have key : ∀ K, 1 ≤ K → (1 - 1 / K ^ 2) ^ Fintype.card J * L ≤ C := fun K hK => by
    have h1 := sum_le_integral hK (measurable_err hR w μ) (fun ξ => sum_nonneg fun j _ => mul_nonneg (hw j).le (sq_nonneg _)) {0}
    rw [sum_singleton] at h1
    have h2 : L ≤ ∑ j, w j * (R (fun i => μ i + (0 : J → ℝ) i / √(w i)) j - μ j) ^ 2 := by
      simp only [Pi.zero_apply, zero_div, add_zero]
      refine le_trans (le_of_eq ?_) (single_le_sum (f := fun j => w j * (R μ j - μ j) ^ 2) (fun i _ => mul_nonneg (hw i).le (sq_nonneg _)) (mem_univ j))
      have s := Real.sq_sqrt (hw j).le
      have s0 := (Real.sqrt_pos.2 (hw j)).ne'
      have : μ j = k / √(w j) := by simp [hμ]
      simp only [this, hL]
      nth_rewrite 2 [← s]
      rw [← mul_pow, mul_sub, mul_div_cancel₀ _ s0]
    refine le_trans ?_ (h1.trans (hC K hK μ))
    exact mul_le_mul (real_pi_zero_ge hK) h2 (sq_nonneg _) measureReal_nonneg
  have lim : Tendsto (fun K : ℝ => (1 - 1 / K ^ 2) ^ Fintype.card J * L) atTop (nhds ((1 - 0) ^ Fintype.card J * L)) :=
    ((tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero))).pow _).mul_const _
  rw [sub_zero, one_pow, one_mul] at lim
  exact le_of_tendsto lim ((eventually_ge_atTop 1).mono key)

/-- **At equal levels a rule with a bounded loss does no better than own experience**, for some of these laws. -/
lemma exists_risk_ge {R : (J → ℝ) → J → ℝ} (hR : Measurable R) {w : J → ℝ} (hw : ∀ j, 0 < w j) {C : ℝ}
    (hC : ∀ K, 1 ≤ K → ∀ μ, coinRisk K w μ R ≤ C) {δ : ℝ} (hδ : 0 < δ) : ∃ K, 1 ≤ K ∧ Fintype.card J - δ < coinRisk K w 0 R := by
  classical
  set n := Fintype.card J with hn
  have low : ∀ K, 1 ≤ K → √C ≤ K → (n : ℝ) * ((1 - 1 / K ^ 2) ^ n * (1 - √C / K) ^ 2) ≤ coinRisk K w 0 R := fun K hK hKC => by
    have K0 : 0 < K := by linarith
    have q0 : 0 ≤ (1 - 1 / K ^ 2) ^ n := pow_nonneg (by linarith [one_div_sq_le hK]) _
    set S : Finset (J → ℝ) := univ.image fun q : J × Bool => Pi.single q.1 (if q.2 then K else -K) with hS
    have h1 := sum_le_integral hK (measurable_err hR w 0) (fun ξ => sum_nonneg fun j _ => mul_nonneg (hw j).le (sq_nonneg _)) S
    refine le_trans ?_ h1
    rw [hS, sum_image]
    · have each : ∀ q : J × Bool, 1 / (2 * K ^ 2) * (1 - 1 / K ^ 2) ^ n * (K - √C) ^ 2 ≤ (Measure.pi fun _ : J => coin K).real {Pi.single q.1 (if q.2 then K else -K)}
          * ∑ j, w j * (R (fun i => (0 : J → ℝ) i + (Pi.single q.1 (if q.2 then K else -K) : J → ℝ) i / √(w i)) j - (0 : J → ℝ) j) ^ 2 := fun ⟨j, s⟩ => by
        have ha : (if s then K else -K) = K ∨ (if s then K else -K) = -K := by cases s <;> simp
        have hb := sq_le_of_bounded hR hw hC j (if s then K else -K)
        simp only [Pi.zero_apply, zero_add, sub_zero]
        refine mul_le_mul (real_pi_single_ge hK j ha) ?_ (sq_nonneg _) measureReal_nonneg
        refine le_trans ?_ (single_le_sum (f := fun i => w i * R (fun i => (Pi.single j (if s then K else -K) : J → ℝ) i / √(w i)) i ^ 2)
          (fun i _ => mul_nonneg (hw i).le (sq_nonneg _)) (mem_univ j))
        set r := R (fun i => (Pi.single j (if s then K else -K) : J → ℝ) i / √(w i)) j
        have hb' := Real.abs_le_sqrt hb
        have e : w j * r ^ 2 = (√(w j) * r) ^ 2 := by rw [mul_pow, Real.sq_sqrt (hw j).le]
        rw [e]
        refine sq_le_sq' ?_ ?_ |>.trans (sq_abs _).le
        · linarith [abs_nonneg (√(w j) * r)]
        · rw [abs_le] at hb'
          rcases ha with h | h <;> rw [h] at hb'
          · linarith [le_abs_self (√(w j) * r)]
          · linarith [neg_abs_le (√(w j) * r)]
      refine le_trans (le_of_eq ?_) (sum_le_sum fun q _ => each q)
      rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul, ← hn]
      push_cast; field_simp
    · rintro ⟨i, s⟩ - ⟨j, t⟩ - h
      have hs : ∀ s : Bool, (if s then K else -K) ≠ 0 := fun s => by cases s <;> simp [K0.ne']
      have hij : i = j := by
        by_contra hne
        have := congr_fun h i
        simp only [Pi.single_eq_same, Pi.single_eq_of_ne hne] at this
        exact hs s this
      subst hij
      have := congr_fun h i
      simp only [Pi.single_eq_same] at this
      refine Prod.ext rfl ?_
      cases s <;> cases t <;> simp at this ⊢ <;> linarith
  have lim : Tendsto (fun K : ℝ => (n : ℝ) * ((1 - 1 / K ^ 2) ^ n * (1 - √C / K) ^ 2)) atTop (nhds ((n : ℝ) * ((1 - 0) ^ n * (1 - 0) ^ 2))) :=
    (((tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero))).pow _).mul
      ((tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)).pow 2)).const_mul _
  simp only [sub_zero, one_pow, mul_one] at lim
  obtain ⟨K, h1, h2, h3⟩ := ((lim.eventually (lt_mem_nhds (show (n : ℝ) - δ < n by linarith))).and
    ((eventually_ge_atTop 1).and (eventually_ge_atTop √C))).exists
  exact ⟨K, h2, h1.trans_le (low K h2 h3)⟩

omit [DecidableEq J] in
/-- Each coordinate has the law's moments. -/
lemma integral_coord (hK : 1 ≤ K) {f : ℝ → ℝ} (hf : Measurable f) (j : J) : ∫ ξ : J → ℝ, f (ξ j) ∂(Measure.pi fun _ => coin K) = ∫ x, f x ∂coin K := by
  have := isProbabilityMeasure_coin hK
  have ev := measurePreserving_eval (fun _ : J => coin K) j
  conv_rhs => rw [← ev.map_eq]
  rw [integral_map ev.measurable.aemeasurable (by rw [ev.map_eq]; exact hf.aestronglyMeasurable)]

omit [DecidableEq J] in
/-- Own experience loses one unit for each cohort. -/
lemma coinRisk_own (hK : 1 ≤ K) {w : J → ℝ} (hw : ∀ j, 0 < w j) (μ : J → ℝ) : coinRisk K w μ (fun y => y) = Fintype.card J := by
  have := isProbabilityMeasure_coin hK
  have : ∀ ξ : J → ℝ, ∑ j, w j * (μ j + ξ j / √(w j) - μ j) ^ 2 = ∑ j, ξ j ^ 2 := fun ξ => sum_congr rfl fun j _ => by
    rw [add_sub_cancel_left, div_pow, Real.sq_sqrt (hw j).le, mul_div_cancel₀ _ (hw j).ne']
  simp only [coinRisk, this]
  rw [integral_finsetSum _ fun j _ => integrable_coin hK ((measurable_pi_apply j).pow_const 2)]
  simp [integral_coord hK (f := fun x => x ^ 2) (by fun_prop), integral_sq_coin hK]

omit [DecidableEq J] in
/-- At equal levels the volume-weighted average loses one unit in all. -/
lemma coinRisk_average [Nonempty J] (hK : 1 ≤ K) {w : J → ℝ} (hw : ∀ j, 0 < w j) : coinRisk K w 0 (fun y _ => wAvg w y) = 1 := by
  have := isProbabilityMeasure_coin hK
  have W0 : 0 < ∑ i, w i := sum_pos (fun j _ => hw j) univ_nonempty
  have m2 : MemLp id 2 (coin K) := by
    refine (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2 (.of_integral_ne_zero ?_)
    simp only [id, integral_sq_coin hK]; norm_num
  have ind : iIndepFun (fun (j : J) (ξ : J → ℝ) => ξ j) (Measure.pi fun _ : J => coin K) := iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have h2 : ∀ j : J, MemLp (fun ξ : J → ℝ => ξ j) 2 (Measure.pi fun _ : J => coin K) := fun j => m2.comp_measurePreserving (measurePreserving_eval _ j)
  have cross := integral_lin_mul ind h2 (fun j => by rw [integral_coord hK (f := fun x => x) measurable_id, integral_id_coin hK])
    (fun j => by rw [integral_coord hK (f := fun x => x ^ 2) (by fun_prop), integral_sq_coin hK])
  have e : ∀ ξ : J → ℝ, ∑ j, w j * (wAvg w (fun i => (0 : J → ℝ) i + ξ i / √(w i)) - (0 : J → ℝ) j) ^ 2
      = (∑ i, w i)⁻¹ * ∑ j, √(w j) * ((∑ i, √(w i) * ξ i) * ξ j) := fun ξ => by
    have : ∑ i, w i * (ξ i / √(w i)) = ∑ i, √(w i) * ξ i := sum_congr rfl fun i _ => by
      have s0 := (Real.sqrt_pos.2 (hw i)).ne'
      nth_rewrite 1 [← Real.sq_sqrt (hw i).le]; field_simp
    simp only [Pi.zero_apply, zero_add, sub_zero, wAvg, this, ← sum_mul]
    have e2 : ∑ j, √(w j) * ((∑ i, √(w i) * ξ i) * ξ j) = (∑ i, √(w i) * ξ i) ^ 2 := by
      rw [sq, mul_sum]; exact sum_congr rfl fun j _ => by ring
    rw [e2]; field_simp
  simp only [coinRisk, e]
  rw [integral_const_mul, integral_finsetSum _ fun j _ => integrable_coin hK (by fun_prop)]
  simp only [integral_const_mul, cross, mul_one, Real.mul_self_sqrt (hw _).le]
  exact inv_mul_cancel₀ W0.ne'

/-- **A given tariff: no rule guarantees a price below `J`, and own experience's price is never more.** For any volumes and any rule `R` for the rates, however it uses
the own averages and the known variances, there are a claims law and levels where `R` loses at least `J − δ` cohorts' noise more than a fixed `k` with the tariff (0 after
subtracting it). -/
theorem exists_tariff_price_ge {R : (J → ℝ) → J → ℝ} (hR : Measurable R) {w : J → ℝ} (hw : ∀ j, 0 < w j) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K μ p, 1 ≤ K ∧ 0 ≤ p ∧ p ≤ 1 ∧ coinRisk K w μ (fun y => rateP w y 0 p) + (Fintype.card J - δ) ≤ coinRisk K w μ R := by
  by_cases h : ∀ K, 1 ≤ K → ∀ μ, coinRisk K w μ R ≤ 2 * Fintype.card J
  · obtain ⟨K, hK, hl⟩ := exists_risk_ge hR hw h hδ
    refine ⟨K, 0, 0, hK, le_rfl, zero_le_one, ?_⟩
    have : coinRisk K w 0 (fun y => rateP w y 0 0) = 0 := by simp [coinRisk, rateP, shrink]
    rw [this]; linarith
  · push Not at h
    obtain ⟨K, hK, μ, hl⟩ := h
    refine ⟨K, μ, 1, hK, zero_le_one, le_rfl, ?_⟩
    have : coinRisk K w μ (fun y => rateP w y 0 1) = Fintype.card J := by
      rw [← coinRisk_own (K := K) hK hw μ]; congr 1; ext y j; simp [rateP]
    rw [this]; linarith

/-- **The same with the volume-weighted average of the same data**: `J − 1`, the average's own error being one cohort's noise. -/
theorem exists_average_price_ge [Nonempty J] {R : (J → ℝ) → J → ℝ} (hR : Measurable R) {w : J → ℝ} (hw : ∀ j, 0 < w j) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K μ p, 1 ≤ K ∧ 0 ≤ p ∧ p ≤ 1 ∧ coinRisk K w μ (fun y => rateP w y (wAvg w y) p) + (Fintype.card J - 1 - δ) ≤ coinRisk K w μ R := by
  by_cases h : ∀ K, 1 ≤ K → ∀ μ, coinRisk K w μ R ≤ 2 * Fintype.card J
  · obtain ⟨K, hK, hl⟩ := exists_risk_ge hR hw h hδ
    refine ⟨K, 0, 0, hK, le_rfl, zero_le_one, ?_⟩
    have : coinRisk K w 0 (fun y => rateP w y (wAvg w y) 0) = 1 := by
      rw [← coinRisk_average (K := K) hK hw]; congr 1; ext y j; simp [rateP, shrink]
    rw [this]; linarith
  · push Not at h
    obtain ⟨K, hK, μ, hl⟩ := h
    refine ⟨K, μ, 1, hK, zero_le_one, le_rfl, ?_⟩
    have : coinRisk K w μ (fun y => rateP w y (wAvg w y) 1) = Fintype.card J := by
      rw [← coinRisk_own (K := K) hK hw μ]; congr 1; ext y j; simp [rateP]
    rw [this]; linarith

end Credibility.KPrice
