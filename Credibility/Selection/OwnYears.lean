import Credibility.Selection.ScorePrice
/-!
# A mean of independent years and its own variance estimate, for every claims law

The squared mean of `n` independent years minus the usual estimate of its variance is a sum over pairs of *different* years (`sq_sub_yearVar`), so its variance is at most `2n/(n − 1)` squared
variances whatever the claims law (`years_sq`). Used for the score with own noise estimates (Finding 175) and for the guard that reads separate years (Finding 176).
-/

open Finset MeasureTheory ProbabilityTheory

namespace Credibility.KPrice

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-! ### Own estimates from separate years -/

section Years
variable {T : Type*} [Fintype T] {x : T → Ω → ℝ} {τ : T → ℝ}

/-- The usual estimate of the variance of a mean of equally large years. -/
noncomputable def yearVar (x : T → ℝ) : ℝ := (∑ t, (x t - (∑ i, x i) / Fintype.card T) ^ 2) / (Fintype.card T * (Fintype.card T - 1))

lemma yearVar_nonneg (x : T → ℝ) (hT : 1 < Fintype.card T) : 0 ≤ yearVar x := by
  have : (1 : ℝ) < Fintype.card T := by exact_mod_cast hT
  exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (by linarith) (by linarith))

/-- The squared mean minus the variance estimate is the mean product of two **different** years. -/
lemma sq_sub_yearVar (x : T → ℝ) (hT : 1 < Fintype.card T) :
    ((∑ t, x t) / Fintype.card T) ^ 2 - yearVar x = ((∑ t, x t) ^ 2 - ∑ t, x t ^ 2) / (Fintype.card T * (Fintype.card T - 1)) := by
  rw [yearVar]
  have n1 : (1 : ℝ) < Fintype.card T := by exact_mod_cast hT
  set n : ℝ := (Fintype.card T : ℝ) with hn
  have s : ∑ t, (x t - (∑ i, x i) / n) ^ 2 = ∑ t, x t ^ 2 - (∑ t, x t) ^ 2 / n := by
    have : ∀ t, (x t - (∑ i, x i) / n) ^ 2 = x t ^ 2 - 2 * ((∑ i, x i) / n) * x t + ((∑ i, x i) / n) ^ 2 := fun t => by ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, ← hn]
    field_simp; ring
  rw [s]
  have : n - 1 ≠ 0 := by linarith
  field_simp; ring

omit [Fintype T] in
/-- Products of different independent terms, summed over a set of them, one term added at a time. -/
lemma pairs_sq (hi : iIndepFun x P) (h2 : ∀ t, MemLp (x t) 2 P) (m0 : ∀ t, ∫ ω, x t ω ∂P = 0) (m2 : ∀ t, ∫ ω, x t ω ^ 2 ∂P = τ t) (A : Finset T) :
    MemLp (fun ω => (∑ t ∈ A, x t ω) ^ 2 - ∑ t ∈ A, x t ω ^ 2) 2 P ∧ ∫ ω, (∑ t ∈ A, x t ω) ^ 2 - ∑ t ∈ A, x t ω ^ 2 ∂P = 0 ∧
      ∫ ω, (∑ t ∈ A, x t ω) ^ 2 ∂P = ∑ t ∈ A, τ t ∧ ∫ ω, ((∑ t ∈ A, x t ω) ^ 2 - ∑ t ∈ A, x t ω ^ 2) ^ 2 ∂P = 2 * ((∑ t ∈ A, τ t) ^ 2 - ∑ t ∈ A, τ t ^ 2) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A ha ih =>
    obtain ⟨q2, q0, s2, qq⟩ := ih
    set S : Ω → ℝ := fun ω => ∑ t ∈ A, x t ω with hS
    set Q : Ω → ℝ := fun ω => (∑ t ∈ A, x t ω) ^ 2 - ∑ t ∈ A, x t ω ^ 2 with hQ
    have hS2 : MemLp S 2 P := memLp_finsetSum A fun t _ => h2 t
    have ind := hi.indepFun_finset₀ {a} A (disjoint_singleton_left.2 ha) fun t => (h2 t).aestronglyMeasurable.aemeasurable
    -- a function of the new term against one of the old ones
    have I : ∀ (f : ℝ → ℝ) (g : (A → ℝ) → ℝ), Measurable f → Measurable g → IndepFun (fun ω => f (x a ω)) (fun ω => g fun t => x t ω) P := fun f g hf hg =>
      ind.comp (φ := fun y : ({a} : Finset T) → ℝ => f (y ⟨a, mem_singleton_self a⟩)) (ψ := g) (by fun_prop) hg
    have sA : ∀ f : ℝ → ℝ, ∀ ω, ∑ t : A, f (x t ω) = ∑ t ∈ A, f (x t ω) := fun f ω => sum_coe_sort A fun t => f (x t ω)
    have I1 : IndepFun (x a) S P := by
      have := I id (fun y => ∑ t, y t) measurable_id (by fun_prop)
      simpa only [id, sA fun y => y] using this
    have I2 : IndepFun (fun ω => x a ω ^ 2) (fun ω => S ω ^ 2) P := I1.comp (φ := fun y => y ^ 2) (ψ := fun y => y ^ 2) (by fun_prop) (by fun_prop)
    have I3 : IndepFun (x a) (fun ω => S ω * Q ω) P := by
      have := I id (fun y => (∑ t, y t) * ((∑ t, y t) ^ 2 - ∑ t, y t ^ 2)) measurable_id (by fun_prop)
      simpa only [id, sA fun y => y, sA fun y => y ^ 2] using this
    have c2 : MemLp (fun ω => x a ω * S ω) 2 P := by
      refine (memLp_two_iff_integrable_sq ((h2 a).aestronglyMeasurable.mul hS2.aestronglyMeasurable)).2 ?_
      have := I2.integrable_mul (h2 a).integrable_sq hS2.integrable_sq
      refine this.congr (.of_forall fun ω => ?_)
      simp only [Pi.mul_apply]; ring
    have c0 : ∫ ω, x a ω * S ω ∂P = 0 := by
      have := I1.integral_mul_eq_mul_integral (h2 a).aestronglyMeasurable hS2.aestronglyMeasurable
      simp only [Pi.mul_apply, m0, zero_mul] at this; exact this
    have cc : ∫ ω, (x a ω * S ω) ^ 2 ∂P = τ a * ∑ t ∈ A, τ t := by
      have := I2.integral_mul_eq_mul_integral (h2 a).integrable_sq.aestronglyMeasurable hS2.integrable_sq.aestronglyMeasurable
      simp only [Pi.mul_apply, m2] at this
      simp only [mul_pow, this]; rw [← s2]
    have cq : ∫ ω, x a ω * S ω * Q ω ∂P = 0 := by
      have := I3.integral_mul_eq_mul_integral (h2 a).aestronglyMeasurable (integrable_mul₂ hS2 q2).aestronglyMeasurable
      simp only [Pi.mul_apply, m0, zero_mul] at this
      simpa only [mul_assoc] using this
    have eS : ∀ ω, ∑ t ∈ insert a A, x t ω = x a ω + S ω := fun ω => sum_insert ha
    have eQ : ∀ ω, (∑ t ∈ insert a A, x t ω) ^ 2 - ∑ t ∈ insert a A, x t ω ^ 2 = Q ω + 2 * (x a ω * S ω) := fun ω => by
      rw [eS, sum_insert ha]; simp only [hQ, hS]; ring
    simp only [eQ, sum_insert ha (f := τ), sum_insert ha (f := fun t => τ t ^ 2)]
    refine ⟨q2.add (c2.const_mul 2), ?_, ?_, ?_⟩
    · rw [integral_add (q2.integrable one_le_two) ((c2.integrable one_le_two).const_mul 2), q0, integral_const_mul, c0]; simp
    · have : ∀ ω, (∑ t ∈ insert a A, x t ω) ^ 2 = x a ω ^ 2 + 2 * (x a ω * S ω) + S ω ^ 2 := fun ω => by rw [eS]; ring
      simp only [this]
      have i := (c2.integrable one_le_two).const_mul 2
      rw [integral_add (integrable_add₂ (h2 a).integrable_sq i) hS2.integrable_sq, integral_add (h2 a).integrable_sq i, integral_const_mul, c0, m2, s2]; ring
    · have : ∀ ω, (Q ω + 2 * (x a ω * S ω)) ^ 2 = Q ω ^ 2 + 4 * (x a ω * S ω * Q ω) + 4 * (x a ω * S ω) ^ 2 := fun ω => by ring
      simp only [this]
      have i1 := (integrable_mul₂ c2 q2).const_mul 4
      have i2 := c2.integrable_sq.const_mul 4
      rw [integral_add (integrable_add₂ q2.integrable_sq i1) i2, integral_add q2.integrable_sq i1, integral_const_mul, integral_const_mul, cq, cc, qq]; ring

/-- **No kurtosis.** Independent years with mean zero and variances `τ t`, any laws with a variance. `e` is their mean, `v = Στ/n²` its variance and `s` the usual estimate of `v`:
`e² − s` has mean zero and second moment at most `2n/(n − 1)·v²` (equal when the years' variances are). -/
theorem years_sq (hT : 1 < Fintype.card T) (hi : iIndepFun x P) (h2 : ∀ t, MemLp (x t) 2 P) (m0 : ∀ t, ∫ ω, x t ω ∂P = 0) (m2 : ∀ t, ∫ ω, x t ω ^ 2 ∂P = τ t) :
    MemLp (fun ω => ((∑ t, x t ω) / Fintype.card T) ^ 2 - yearVar fun t => x t ω) 2 P ∧
      ∫ ω, ((∑ t, x t ω) / Fintype.card T) ^ 2 ∂P = (∑ t, τ t) / Fintype.card T ^ 2 ∧
      ∫ ω, yearVar (fun t => x t ω) ∂P = (∑ t, τ t) / Fintype.card T ^ 2 ∧
      ∫ ω, (((∑ t, x t ω) / Fintype.card T) ^ 2 - yearVar fun t => x t ω) ^ 2 ∂P
        ≤ 2 * Fintype.card T / (Fintype.card T - 1) * ((∑ t, τ t) / Fintype.card T ^ 2) ^ 2 := by
  obtain ⟨q2, q0, s2, qq⟩ := pairs_sq hi h2 m0 m2 univ
  have n1 : (1 : ℝ) < Fintype.card T := by exact_mod_cast hT
  have n2 : 0 < (Fintype.card T : ℝ) - 1 := by linarith
  have e : ∀ ω, ((∑ t, x t ω) / Fintype.card T) ^ 2 - yearVar (fun t => x t ω)
      = ((∑ t, x t ω) ^ 2 - ∑ t, x t ω ^ 2) / (Fintype.card T * (Fintype.card T - 1)) := fun ω => sq_sub_yearVar (fun t => x t ω) hT
  have L : MemLp (fun ω => ((∑ t, x t ω) / Fintype.card T) ^ 2 - yearVar fun t => x t ω) 2 P := by
    simp only [e]
    simpa only [div_eq_mul_inv, mul_comm _ (_ : ℝ)⁻¹] using q2.const_mul (Fintype.card T * (Fintype.card T - 1) : ℝ)⁻¹
  have I : Integrable (fun ω => ((∑ t, x t ω) / Fintype.card T) ^ 2) P := by
    simp only [div_pow]; exact ((memLp_finsetSum univ fun t _ => h2 t).integrable_sq).div_const _
  have E1 : ∫ ω, ((∑ t, x t ω) / Fintype.card T) ^ 2 ∂P = (∑ t, τ t) / Fintype.card T ^ 2 := by simp only [div_pow]; rw [integral_div, s2]
  refine ⟨L, E1, ?_, ?_⟩
  · have E0 : ∫ ω, ((∑ t, x t ω) / Fintype.card T) ^ 2 - yearVar (fun t => x t ω) ∂P = 0 := by simp only [e]; rw [integral_div, q0, zero_div]
    have : ∀ ω, yearVar (fun t => x t ω) = ((∑ t, x t ω) / Fintype.card T) ^ 2 - (((∑ t, x t ω) / Fintype.card T) ^ 2 - yearVar fun t => x t ω) := fun ω => by ring
    rw [integral_congr_ae (.of_forall this), integral_sub I (L.integrable one_le_two), E0, E1, sub_zero]
  · simp only [e, div_pow ((∑ t, x t _) ^ 2 - _)]
    rw [integral_div, qq]
    have cs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset T)) (f := τ)
    rw [card_univ] at cs
    set n : ℝ := (Fintype.card T : ℝ)
    set A := ∑ t, τ t
    set B := ∑ t, τ t ^ 2
    have k : A ^ 2 - B ≤ (n - 1) / n * A ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; nlinarith
    calc 2 * (A ^ 2 - B) / (n * (n - 1)) ^ 2 ≤ 2 * ((n - 1) / n * A ^ 2) / (n * (n - 1)) ^ 2 := by gcongr
      _ = 2 * n / (n - 1) * (A / n ^ 2) ^ 2 := by field_simp

/-- The variance estimate does not change when all years move alike. -/
lemma yearVar_add (x : T → ℝ) (hT : 1 < Fintype.card T) (μ : ℝ) : yearVar (fun t => μ + x t) = yearVar x := by
  have : (Fintype.card T : ℝ) ≠ 0 := by positivity
  unfold yearVar
  congr 1
  refine sum_congr rfl fun t _ => ?_
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ this]; ring

end Years

end Credibility.KPrice
