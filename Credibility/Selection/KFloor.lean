import Credibility.Selection.ScorePath
/-!
# The price of not knowing `k`, from below (Finding 168)

One small cohort, `n` cohorts whose volume is so large that they stand at the average, and two portfolios that differ only in the small cohort's level.
In one the average is best, in the other own experience. No rule that chooses one `k` for all cohorts can tell them apart, because the small cohort's own noise hides its level, and in one
of them it loses of the order of `√n` cohorts' noise against the best `k` (`floor_sum`): any claims laws, as long as the small cohort's noise blurs the two levels.
-/

open Finset MeasureTheory ProbabilityTheory

namespace Credibility.KPrice

variable {B : Type*} [Fintype B]

/-- One small cohort (`none`) and the large ones. -/
def vec (a : ℝ) (E : B → ℝ) (o : Option B) : ℝ := o.elim a E

omit [Fintype B] in
@[fun_prop] lemma measurable_vec {Ω : Type*} [MeasurableSpace Ω] {a : Ω → ℝ} {E : Ω → B → ℝ} (ha : Measurable a) (hE : Measurable E) :
    Measurable fun ω => vec (a ω) (E ω) :=
  measurable_pi_iff.2 fun o => by
    cases o with
    | none => exact ha
    | some b => exact (measurable_pi_apply b).comp hE

/-- **The two ways to lose.** With little credibility the small cohort is moved to the average and pays its distance `D²`; with more, the large cohorts keep all
their noise `Σe²`. In between there is nothing, once the volumes are far enough apart. -/
lemma le_loss_two {N : ℝ} (hN : 1 ≤ N) {D : ℝ} (hD : 0 ≤ D) (e : ℝ) (E : B → ℝ) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (if p ≤ 1 / N then D ^ 2 else ∑ b, E b ^ 2) - 2 / N * (D ^ 2 + ∑ b, E b ^ 2 + D * |e|)
      ≤ loss (vec 1 fun _ : B => N ^ 2) (vec e E) (vec (D + e) E) p := by
  have N0 : 0 < N := by linarith
  have E0 : 0 ≤ ∑ b, E b ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have De : 0 ≤ D * |e| := mul_nonneg hD (abs_nonneg e)
  rw [loss, Fintype.sum_option]
  simp only [vec, Option.elim]
  have d1 : 2 / N = 2 * (1 / N) := by ring
  split_ifs with h
  · have c : shrink (vec 1 fun _ : B => N ^ 2) p none = 1 - p := by simp [shrink, vec]
    rw [c]
    have k1 : (0 : ℝ) ≤ ∑ b, (E b - shrink (vec 1 fun _ : B => N ^ 2) p (some b) * E b) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have k2 : (e - (1 - p) * (D + e)) ^ 2 ≥ (1 - 2 * p) * D ^ 2 - 2 * p * (D * |e|) := by
      have a1 : p * (1 - p) * (D * e) ≤ p * (D * |e|) := by
        have := mul_le_mul_of_nonneg_left (le_abs_self e) hD
        have b1 : p * (1 - p) * (D * e) ≤ p * (1 - p) * (D * |e|) := mul_le_mul_of_nonneg_left this (mul_nonneg h0 (by linarith))
        have b2 : p * (1 - p) * (D * |e|) ≤ p * (D * |e|) := mul_le_mul_of_nonneg_right (by nlinarith) De
        linarith
      nlinarith [sq_nonneg (p * e), sq_nonneg (p * D)]
    have k3 : p * (D ^ 2 + D * |e|) ≤ 1 / N * (D ^ 2 + D * |e|) := mul_le_mul_of_nonneg_right h (by positivity)
    have k4 : 0 ≤ 1 / N * ∑ b, E b ^ 2 := by positivity
    rw [d1]; linarith
  · push Not at h
    have hc : ∀ b : B, (1 - 2 * (1 / N)) * E b ^ 2 ≤ (E b - shrink (vec 1 fun _ : B => N ^ 2) p (some b) * E b) ^ 2 := fun b => by
      have w0 : ∀ o, 0 < vec 1 (fun _ : B => N ^ 2) o := fun o => by cases o <;> simp [vec]; positivity
      have c0 := shrink_nonneg w0 h0 h1 (some b)
      have c1 : shrink (vec 1 fun _ : B => N ^ 2) p (some b) ≤ 1 / N := by
        have dp := shrink_denom_pos w0 h0 h1 (some b)
        rw [shrink, div_le_div_iff₀ dp N0]
        simp only [vec, Option.elim]
        have : 1 < p * N := by rwa [div_lt_iff₀ N0] at h
        nlinarith
      nlinarith [sq_nonneg (E b), mul_le_mul_of_nonneg_right c1 (sq_nonneg (E b)), sq_nonneg (shrink (vec 1 fun _ : B => N ^ 2) p (some b) * E b)]
    have := sum_le_sum fun b (_ : b ∈ univ) => hc b
    rw [← mul_sum] at this
    have k4 : 0 ≤ 1 / N * (D ^ 2 + D * |e|) := by positivity
    rw [d1]; linarith [sq_nonneg (e - shrink (vec 1 fun _ : B => N ^ 2) p none * (D + e))]

/-- The two gains and the two mistakes, for given noise of the large cohorts: `t` is how far their noise is from its mean. -/
lemma le_two_mistakes {g t u a b τ : ℝ} (hg : 0 < g) (hu : |u| = t) (a0 : 0 ≤ a) (a1 : a ≤ 1) (b0 : 0 ≤ b) (b1 : b ≤ 1) (hτ : τ ≤ a + b)
    (τ1 : τ ≤ 1) :
    τ * g - τ * t - (1 - τ) * (u ^ 2 / (4 * g)) ≤ (u + g) * a + (g - u) * b := by
  have t2 : u ^ 2 = t ^ 2 := by rw [← hu, sq_abs]
  have t0 : 0 ≤ t := hu ▸ abs_nonneg u
  have q0 : 0 ≤ u ^ 2 / (4 * g) := by positivity
  have q1 : t - g ≤ u ^ 2 / (4 * g) := by
    rw [le_div_iff₀ (by positivity), t2]; nlinarith [sq_nonneg (t - 2 * g)]
  have q2 := mul_nonneg (sub_nonneg.2 τ1) q0
  have q3 := mul_le_mul_of_nonneg_left q1 (sub_nonneg.2 τ1)
  have l1 : -t ≤ u := by rw [← hu]; exact neg_abs_le u
  have l2 : u ≤ t := by rw [← hu]; exact le_abs_self u
  rcases le_total t g with h | h
  · have k1 : (g - t) * a ≤ (u + g) * a := mul_le_mul_of_nonneg_right (by linarith) a0
    have k2 : (g - t) * b ≤ (g - u) * b := mul_le_mul_of_nonneg_right (by linarith) b0
    have k3 := mul_le_mul_of_nonneg_left hτ (sub_nonneg.2 h)
    linarith
  · rcases abs_cases u with ⟨h', _⟩ | ⟨h', _⟩
    · have : 0 ≤ (u + g) * a := mul_nonneg (by linarith) a0
      have : (g - u) * 1 ≤ (g - u) * b := by nlinarith
      nlinarith
    · have : 0 ≤ (g - u) * b := mul_nonneg (by linarith) b0
      have : (u + g) * 1 ≤ (u + g) * a := by nlinarith
      nlinarith

/-- The loss of any choice in `[0, 1]` is at most twice own experience's plus twice the squared distances. -/
lemma loss_le_two {J : Type*} [Fintype J] {w : J → ℝ} (hw : ∀ j, 0 < w j) (e x : J → ℝ) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    loss w e x p ≤ 2 * ∑ j, e j ^ 2 + 2 * ∑ j, x j ^ 2 := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have c0 := shrink_nonneg hw h0 h1 j
  have c1 : shrink w p j ^ 2 ≤ 1 := pow_le_one₀ c0 (shrink_le_one hw h0 h1 j)
  nlinarith [sq_nonneg (e j + shrink w p j * x j), mul_le_mul_of_nonneg_right c1 (sq_nonneg (x j))]

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {Q : Measure (B → ℝ)} [IsProbabilityMeasure Q] {β τ : ℝ}

/-- Mean total error, in own-noise units, of the rule `ph` that chooses the credibility from the data, when the small cohort's level is `D`. -/
noncomputable def risk (ν : Measure ℝ) (Q : Measure (B → ℝ)) (N D : ℝ) (ph : (Option B → ℝ) → ℝ) : ℝ :=
  ∫ z, loss (vec 1 fun _ : B => N ^ 2) (vec z.1 z.2) (vec (D + z.1) z.2) (ph (vec (D + z.1) z.2)) ∂(ν.prod Q)

lemma measurable_sumsq : Measurable fun E : B → ℝ => ∑ b, E b ^ 2 := Finset.measurable_fun_sum _ fun b _ => (measurable_pi_apply b).pow_const 2

/-- One portfolio: what any rule loses at least. -/
lemma le_risk {ph : (Option B → ℝ) → ℝ} (hm : Measurable ph) (hph : ∀ x, 0 ≤ ph x ∧ ph x ≤ 1) (e2 : MemLp id 2 ν) (v1 : ∫ e, e ^ 2 ∂ν ≤ 1)
    (E1 : Integrable (fun E : B → ℝ => ∑ b, E b ^ 2) Q) {n : ℝ} (hn : ∫ E, ∑ b, E b ^ 2 ∂Q = n) {N : ℝ} (hN : 1 ≤ N) {D : ℝ} (hD : 0 ≤ D) :
    ∫ E, (∫ e, (if ph (vec (D + e) E) ≤ 1 / N then D ^ 2 else ∑ b, E b ^ 2) ∂ν) ∂Q - 2 / N * (D ^ 2 + n + D) ≤ risk ν Q N D ph := by
  have w0 : ∀ o, 0 < vec 1 (fun _ : B => N ^ 2) o := fun o => by cases o <;> simp [vec]; positivity
  have i1 : Integrable (fun z : ℝ × (B → ℝ) => ∑ b, z.2 b ^ 2) (ν.prod Q) := E1.comp_snd ν
  have ie : Integrable (fun z : ℝ × (B → ℝ) => |z.1|) (ν.prod Q) := (e2.integrable one_le_two).abs.comp_fst Q
  have ie2 : Integrable (fun z : ℝ × (B → ℝ) => z.1 ^ 2) (ν.prod Q) := (e2.integrable_sq).comp_fst Q
  have ix : Integrable (fun z : ℝ × (B → ℝ) => (D + z.1) ^ 2) (ν.prod Q) := by
    have : MemLp (fun e : ℝ => D + e) 2 ν := (memLp_const D).add e2
    exact this.integrable_sq.comp_fst Q
  have mx : Measurable fun z : ℝ × (B → ℝ) => vec (D + z.1) z.2 := measurable_vec (measurable_const.add measurable_fst) measurable_snd
  have mp : Measurable fun z : ℝ × (B → ℝ) => ph (vec (D + z.1) z.2) := hm.comp mx
  have ms : Measurable fun z : ℝ × (B → ℝ) => ∑ b, z.2 b ^ 2 := measurable_sumsq.comp measurable_snd
  have ig : Integrable (fun z : ℝ × (B → ℝ) => if ph (vec (D + z.1) z.2) ≤ 1 / N then D ^ 2 else ∑ b, z.2 b ^ 2) (ν.prod Q) := by
    refine ((integrable_const (D ^ 2)).add i1).mono' ?_ (.of_forall fun z => ?_)
    · exact (Measurable.ite (measurableSet_le mp measurable_const) measurable_const ms).aestronglyMeasurable
    · have : 0 ≤ ∑ b, z.2 b ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
      simp only [Pi.add_apply]
      split_ifs
      · rw [Real.norm_of_nonneg (sq_nonneg D)]; linarith
      · rw [Real.norm_of_nonneg this]; linarith [sq_nonneg D]
  have il : Integrable (fun z : ℝ × (B → ℝ) => loss (vec 1 fun _ : B => N ^ 2) (vec z.1 z.2) (vec (D + z.1) z.2) (ph (vec (D + z.1) z.2))) (ν.prod Q) := by
    refine (((ie2.add i1).const_mul 2).add ((ix.add i1).const_mul 2)).mono' ?_ (.of_forall fun z => ?_)
    · refine Measurable.aestronglyMeasurable ?_
      have me : Measurable fun z : ℝ × (B → ℝ) => vec z.1 z.2 := measurable_vec measurable_fst measurable_snd
      unfold loss shrink
      refine Finset.measurable_fun_sum _ fun o _ => (((measurable_pi_apply o).comp me).sub (Measurable.mul ?_ ((measurable_pi_apply o).comp mx))).pow_const 2
      exact (measurable_const.sub mp).div ((measurable_const.sub mp).add (mp.mul_const _))
    · rw [Real.norm_of_nonneg (show 0 ≤ loss _ _ _ _ from sum_nonneg fun _ _ => sq_nonneg _)]
      have := loss_le_two w0 (vec z.1 z.2) (vec (D + z.1) z.2) (hph (vec (D + z.1) z.2)).1 (hph (vec (D + z.1) z.2)).2
      simpa only [Fintype.sum_option, vec, Option.elim, Pi.add_apply] using this
  have key := integral_mono (ig.sub (((((integrable_const (D ^ 2)).add i1).add (ie.const_mul D))).const_mul (2 / N))) il fun z =>
    le_loss_two hN hD z.1 z.2 (hph (vec (D + z.1) z.2)).1 (hph (vec (D + z.1) z.2)).2
  refine le_trans ?_ key
  have abs1 : ∫ z : ℝ × (B → ℝ), |z.1| ∂(ν.prod Q) ≤ 1 := by
    have h1 : ∫ z : ℝ × (B → ℝ), |z.1| ∂(ν.prod Q) = ∫ e, |e| ∂ν := by
      rw [integral_fun_fst (fun e : ℝ => |e|)]; simp
    rw [h1]
    have h2 : MemLp (fun e : ℝ => |e|) 2 ν := e2.abs
    have := variance_nonneg (fun e : ℝ => |e|) ν
    rw [variance_eq_sub h2] at this
    simp only [Pi.pow_apply, sq_abs] at this
    have p0 : 0 ≤ ∫ e, |e| ∂ν := integral_nonneg fun _ => abs_nonneg _
    nlinarith
  have s1 : ∫ z : ℝ × (B → ℝ), ∑ b, z.2 b ^ 2 ∂(ν.prod Q) = n := by
    rw [integral_fun_snd (fun E : B → ℝ => ∑ b, E b ^ 2), hn]; simp
  have e1 : ∫ z : ℝ × (B → ℝ), 2 / N * (D ^ 2 + ∑ b, z.2 b ^ 2 + D * |z.1|) ∂(ν.prod Q) ≤ 2 / N * (D ^ 2 + n + D) := by
    have a1 : Integrable (fun z : ℝ × (B → ℝ) => D ^ 2 + ∑ b, z.2 b ^ 2) (ν.prod Q) := (integrable_const (D ^ 2)).add i1
    rw [integral_const_mul, integral_add a1 (ie.const_mul D), integral_add (integrable_const _) i1, integral_const_mul, s1]
    simp only [integral_const, probReal_univ, one_smul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [mul_le_mul_of_nonneg_left abs1 hD]
  have e2' : ∫ z : ℝ × (B → ℝ), (if ph (vec (D + z.1) z.2) ≤ 1 / N then D ^ 2 else ∑ b, z.2 b ^ 2) ∂(ν.prod Q)
      = ∫ E, (∫ e, (if ph (vec (D + e) E) ≤ 1 / N then D ^ 2 else ∑ b, E b ^ 2) ∂ν) ∂Q := integral_prod_symm _ ig
  have e3 := integral_sub (μ := ν.prod Q) ig ((((integrable_const (D ^ 2)).add i1).add (ie.const_mul D)).const_mul (2 / N))
  simp only [Pi.sub_apply, Pi.add_apply] at e3 ⊢
  rw [e3, e2']
  linarith

/-- **The floor, for any claims laws.** Two portfolios with the same volumes, the small cohort's squared level `g` below and `g` above `n`. If its noise `ν` blurs
the two levels (`hτ`: every way to tell them apart makes mistakes with total probability at least `τ`), the two losses of **any** rule for `k`, against the average in the
first and own experience in the second, add up to at least `τ(g − √(βn)) − (1 − τ)βn/(4g) − 1`, up to a term that vanishes as the large volumes grow. -/
theorem floor_sum {ph : (Option B → ℝ) → ℝ} (hm : Measurable ph) (hph : ∀ x, 0 ≤ ph x ∧ ph x ≤ 1) (e2 : MemLp id 2 ν) (v1 : ∫ e, e ^ 2 ∂ν ≤ 1)
    (E2 : MemLp (fun E : B → ℝ => ∑ b, E b ^ 2) 2 Q) {n : ℝ} (hn : ∫ E, ∑ b, E b ^ 2 ∂Q = n) (hβ : ∫ E, (∑ b, E b ^ 2 - n) ^ 2 ∂Q ≤ β * n)
    {g : ℝ} (hg : 0 < g) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (haD : a ^ 2 = n - g) (hbD : b ^ 2 = n + g) (τ1 : τ ≤ 1) (τ0 : 0 ≤ τ)
    (hτ : ∀ A : Set ℝ, MeasurableSet A → τ ≤ ν.real {e | a + e ∉ A} + ν.real {e | b + e ∈ A}) {N : ℝ} (hN : 1 ≤ N) :
    (a ^ 2 + (n + 1)) + (τ * (g - √(β * n)) - (1 - τ) * (β * n) / (4 * g) - 1) - 2 / N * (4 * n + a + b)
      ≤ risk ν Q N a ph + risk ν Q N b ph := by
  have E1 := E2.integrable one_le_two
  have k1 := le_risk hm hph e2 v1 E1 hn hN ha
  have k2 := le_risk hm hph e2 v1 E1 hn hN hb
  have mA : ∀ E : B → ℝ, MeasurableSet {x | ph (vec x E) ≤ 1 / N} := fun E =>
    measurableSet_le (hm.comp (measurable_vec measurable_id measurable_const)) measurable_const
  have msh : ∀ D : ℝ, Measurable fun e : ℝ => D + e := fun D => measurable_const.add measurable_id
  set fa : (B → ℝ) → ℝ := fun E => ν.real {e | a + e ∉ {x | ph (vec x E) ≤ 1 / N}} with hfa
  set fb : (B → ℝ) → ℝ := fun E => ν.real {e | b + e ∈ {x | ph (vec x E) ≤ 1 / N}} with hfb
  have inn : ∀ (E : B → ℝ) (D c d : ℝ), ∫ e, (if ph (vec (D + e) E) ≤ 1 / N then c else d) ∂ν
      = d + (c - d) * ν.real {e | D + e ∈ {x | ph (vec x E) ≤ 1 / N}} := fun E D c d => by
    have : ∀ e, (if ph (vec (D + e) E) ≤ 1 / N then c else d) = d + ({e | D + e ∈ {x | ph (vec x E) ≤ 1 / N}}).indicator (fun _ => c - d) e := fun e => by
      by_cases h : ph (vec (D + e) E) ≤ 1 / N
      · rw [ite_eq_left h, Set.indicator_of_mem (show e ∈ {e | D + e ∈ {x | ph (vec x E) ≤ 1 / N}} from h)]; ring
      · rw [ite_eq_right h, Set.indicator_of_notMem (show e ∉ {e | D + e ∈ {x | ph (vec x E) ≤ 1 / N}} from h)]; ring
    have ms' : MeasurableSet {e | D + e ∈ {x | ph (vec x E) ≤ 1 / N}} := msh D (mA E)
    simp only [this]
    rw [integral_add (integrable_const _) ((integrable_const _).indicator ms'), integral_indicator ms']
    simp [mul_comm]
  have ina : ∀ E : B → ℝ, ∫ e, (if ph (vec (a + e) E) ≤ 1 / N then a ^ 2 else ∑ b, E b ^ 2) ∂ν = a ^ 2 + (∑ b, E b ^ 2 - a ^ 2) * fa E := fun E => by
    have : fa E = 1 - ν.real {e | a + e ∈ {x | ph (vec x E) ≤ 1 / N}} := by
      have ms' : MeasurableSet {e | a + e ∈ {x | ph (vec x E) ≤ 1 / N}} := msh a (mA E)
      rw [← probReal_compl_eq_one_sub ms']; rfl
    rw [inn, this]; ring
  have inb : ∀ E : B → ℝ, ∫ e, (if ph (vec (b + e) E) ≤ 1 / N then b ^ 2 else ∑ b, E b ^ 2) ∂ν = ∑ b, E b ^ 2 + (b ^ 2 - ∑ b, E b ^ 2) * fb E := fun E => by
    rw [inn]
  -- measurability of the two mistakes
  have mpv : ∀ D : ℝ, Measurable fun z : (B → ℝ) × ℝ => ph (vec (D + z.2) z.1) := fun D =>
    hm.comp (measurable_vec (measurable_const.add measurable_snd) measurable_fst)
  have mfa : Measurable fa := by
    have : MeasurableSet {z : (B → ℝ) × ℝ | ¬ ph (vec (a + z.2) z.1) ≤ 1 / N} := (measurableSet_le (mpv a) measurable_const).compl
    exact (measurable_measure_prodMk_left (ν := ν) this).ennreal_toReal
  have mfb : Measurable fb := by
    have : MeasurableSet {z : (B → ℝ) × ℝ | ph (vec (b + z.2) z.1) ≤ 1 / N} := measurableSet_le (mpv b) measurable_const
    exact (measurable_measure_prodMk_left (ν := ν) this).ennreal_toReal
  have ba : ∀ E, 0 ≤ fa E ∧ fa E ≤ 1 := fun E => ⟨measureReal_nonneg, measureReal_le_one⟩
  have bb : ∀ E, 0 ≤ fb E ∧ fb E ≤ 1 := fun E => ⟨measureReal_nonneg, measureReal_le_one⟩
  have ibd : ∀ {f F : (B → ℝ) → ℝ}, Measurable f → (∀ E, 0 ≤ f E ∧ f E ≤ 1) → Integrable F Q → Integrable (fun E => F E * f E) Q := fun {f F} mf bf hF =>
    hF.mul_bdd (c := 1) mf.aestronglyMeasurable (.of_forall fun E => by rw [Real.norm_of_nonneg (bf E).1]; exact (bf E).2)
  have ia : Integrable (fun E => (∑ b, E b ^ 2 - a ^ 2) * fa E) Q := ibd mfa ba (E1.sub (integrable_const _))
  have ib : Integrable (fun E => (b ^ 2 - ∑ b, E b ^ 2) * fb E) Q := ibd mfb bb ((integrable_const _).sub E1)
  have hd : MemLp (fun E : B → ℝ => ∑ b, E b ^ 2 - n) 2 Q := E2.sub (memLp_const n)
  have iab : Integrable (fun E : B → ℝ => |∑ b, E b ^ 2 - n|) Q := (hd.integrable one_le_two).abs
  have abs1 : ∫ E, |∑ b, E b ^ 2 - n| ∂Q ≤ √(β * n) := by
    refine Real.le_sqrt_of_sq_le (le_trans ?_ hβ)
    have := variance_nonneg (fun E : B → ℝ => |∑ b, E b ^ 2 - n|) Q
    rw [variance_eq_sub (X := fun E : B → ℝ => |∑ b, E b ^ 2 - n|) hd.abs] at this
    simpa [sq_abs] using this
  have low : ∫ E, (τ * g - τ * |∑ b, E b ^ 2 - n| - (1 - τ) * ((∑ b, E b ^ 2 - n) ^ 2 / (4 * g))) ∂Q
      ≤ ∫ E, ((∑ b, E b ^ 2 - a ^ 2) * fa E + (b ^ 2 - ∑ b, E b ^ 2) * fb E) ∂Q := by
    refine integral_mono (((integrable_const _).sub (iab.const_mul τ)).sub ((hd.integrable_sq.div_const _).const_mul _)) (ia.add ib) fun E => ?_
    have := le_two_mistakes (u := ∑ b, E b ^ 2 - n) hg rfl (ba E).1 (ba E).2 (bb E).1 (bb E).2 (hτ _ (mA E)) τ1
    simp only
    rw [haD, hbD]
    refine this.trans (le_of_eq ?_); ring
  have i1 : Integrable (fun E : B → ℝ => τ * g - τ * |∑ b, E b ^ 2 - n|) Q := (integrable_const _).sub (iab.const_mul τ)
  rw [integral_sub i1 ((hd.integrable_sq.div_const _).const_mul _), integral_sub (integrable_const _) (iab.const_mul τ), integral_add ia ib] at low
  simp only [integral_const_mul, integral_div, integral_const, probReal_univ, one_smul] at low
  simp only [ina, inb] at k1 k2
  rw [integral_add (integrable_const _) ia] at k1
  rw [integral_add E1 ib, hn] at k2
  simp only [integral_const, probReal_univ, one_smul] at k1
  have r1 := mul_le_mul_of_nonneg_left abs1 τ0
  have r2 : (1 - τ) * ((∫ E, (∑ b, E b ^ 2 - n) ^ 2 ∂Q) / (4 * g)) ≤ (1 - τ) * (β * n) / (4 * g) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hβ (by positivity)) (by linarith)
  have r3 : 2 / N * (a ^ 2 + n + a) + 2 / N * (b ^ 2 + n + b) = 2 / N * (4 * n + a + b) := by rw [haD, hbD]; ring
  linarith

/-- With the best `k` for the first portfolio, the average, the loss is the small cohort's squared distance. -/
lemma risk_average (N D : ℝ) : risk ν Q N D (fun _ => 0) = D ^ 2 := by
  have : ∀ z : ℝ × (B → ℝ), loss (vec 1 fun _ : B => N ^ 2) (vec z.1 z.2) (vec (D + z.1) z.2) 0 = D ^ 2 := fun z => by
    simp [loss, shrink, Fintype.sum_option, vec]
  simp [risk, this]

/-- Own experience pays every cohort's noise. -/
lemma risk_own (e2 : MemLp id 2 ν) (E1 : Integrable (fun E : B → ℝ => ∑ b, E b ^ 2) Q) (N D : ℝ) :
    risk ν Q N D (fun _ => 1) = ∫ e, e ^ 2 ∂ν + ∫ E, ∑ b, E b ^ 2 ∂Q := by
  have : ∀ z : ℝ × (B → ℝ), loss (vec 1 fun _ : B => N ^ 2) (vec z.1 z.2) (vec (D + z.1) z.2) 1 = z.1 ^ 2 + ∑ b, z.2 b ^ 2 := fun z => by
    simp [loss, Fintype.sum_option, vec]
  simp only [risk, this]
  have i1 : Integrable (fun z : ℝ × (B → ℝ) => z.1 ^ 2) (ν.prod Q) := (e2.integrable_sq).comp_fst Q
  rw [integral_add i1 (E1.comp_snd ν), integral_fun_fst (fun e : ℝ => e ^ 2),
    integral_fun_snd (fun E : B → ℝ => ∑ b, E b ^ 2)]
  simp

/-- **So in one of the two portfolios the rule loses half of that against a fixed `k`.** -/
theorem exists_floor {ph : (Option B → ℝ) → ℝ} (hm : Measurable ph) (hph : ∀ x, 0 ≤ ph x ∧ ph x ≤ 1) (e2 : MemLp id 2 ν) (v1 : ∫ e, e ^ 2 ∂ν ≤ 1)
    (E2 : MemLp (fun E : B → ℝ => ∑ b, E b ^ 2) 2 Q) {n : ℝ} (hn : ∫ E, ∑ b, E b ^ 2 ∂Q = n) (hβ : ∫ E, (∑ b, E b ^ 2 - n) ^ 2 ∂Q ≤ β * n)
    {g : ℝ} (hg : 0 < g) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (haD : a ^ 2 = n - g) (hbD : b ^ 2 = n + g) (τ1 : τ ≤ 1) (τ0 : 0 ≤ τ)
    (hτ : ∀ A : Set ℝ, MeasurableSet A → τ ≤ ν.real {e | a + e ∉ A} + ν.real {e | b + e ∈ A}) {N : ℝ} (hN : 1 ≤ N) :
    ∃ D, (D = a ∨ D = b) ∧ ∃ p, 0 ≤ p ∧ p ≤ 1 ∧
      risk ν Q N D (fun _ => p) + ((τ * (g - √(β * n)) - (1 - τ) * (β * n) / (4 * g) - 1) - 2 / N * (4 * n + a + b)) / 2 ≤ risk ν Q N D ph := by
  have h := floor_sum hm hph e2 v1 E2 hn hβ hg ha hb haD hbD τ1 τ0 hτ hN
  have o := risk_own (ν := ν) (Q := Q) e2 (E2.integrable one_le_two) N b
  rw [hn] at o
  by_contra! hc
  have c1 := hc a (.inl rfl) 0 le_rfl zero_le_one
  have c2 := hc b (.inr rfl) 1 zero_le_one le_rfl
  rw [risk_average] at c1
  rw [o] at c2
  linarith

end Credibility.KPrice
