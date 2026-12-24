import Credibility.Selection.OwnYears
/-!
# A cohort's own noise from years of unequal volume, for every claims law (Finding 184)

A cohort's mean is `Σ yₜ`, `yₜ` year `t`'s share of the noise. Give every year a vector `uₜ` of length at most one so that `Σ pₜuₜ = 0`, `pₜ` the year's volume share (a closed polygon with sides `pₜ`): then
`|Σ uₜyₜ|²` does not see the level, and it misses `(Σ yₜ)²` only by products of *different* years and by what short vectors leave out. `cellNoise_facts`: with the left-out part added back it is right on average and
its error has second moment at most `4v²`, for any claims law with a variance and any variances of the years.
-/

open Finset MeasureTheory ProbabilityTheory

namespace Credibility.KPrice

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {T : Type*} {y : T → Ω → ℝ} {τ : T → ℝ}

/-- Products of different independent terms with any symmetric coefficients: mean zero, and the variance needs no fourth moment. -/
lemma offDiag_sq (hi : iIndepFun y P) (h2 : ∀ t, MemLp (y t) 2 P) (m0 : ∀ t, ∫ ω, y t ω ∂P = 0) (m2 : ∀ t, ∫ ω, y t ω ^ 2 ∂P = τ t) {c : T → T → ℝ} (c0 : ∀ t, c t t = 0)
    (cs : ∀ s t, c s t = c t s) (A : Finset T) :
    MemLp (fun ω => ∑ s ∈ A, ∑ t ∈ A, c s t * (y s ω * y t ω)) 2 P ∧ ∫ ω, ∑ s ∈ A, ∑ t ∈ A, c s t * (y s ω * y t ω) ∂P = 0 ∧
      ∫ ω, (∑ s ∈ A, ∑ t ∈ A, c s t * (y s ω * y t ω)) ^ 2 ∂P = 2 * ∑ s ∈ A, ∑ t ∈ A, c s t ^ 2 * (τ s * τ t) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A ha ih =>
    obtain ⟨q2, q0, qq⟩ := ih
    set S : Ω → ℝ := fun ω => ∑ t ∈ A, c a t * y t ω with hS
    set Q : Ω → ℝ := fun ω => ∑ s ∈ A, ∑ t ∈ A, c s t * (y s ω * y t ω) with hQ
    have hS2 : MemLp S 2 P := memLp_finsetSum A fun t _ => (h2 t).const_mul _
    have ind := hi.indepFun_finset₀ {a} A (disjoint_singleton_left.2 ha) fun t => (h2 t).aestronglyMeasurable.aemeasurable
    have I : ∀ (f : ℝ → ℝ) (g : (A → ℝ) → ℝ), Measurable f → Measurable g → IndepFun (fun ω => f (y a ω)) (fun ω => g fun t => y t ω) P := fun f g hf hg =>
      ind.comp (φ := fun y : ({a} : Finset T) → ℝ => f (y ⟨a, mem_singleton_self a⟩)) (ψ := g) (by fun_prop) hg
    have sA : ∀ ω, ∑ t : A, c a t * y t ω = S ω := fun ω => sum_coe_sort A fun t => c a t * y t ω
    have sQ : ∀ ω, ∑ s : A, ∑ t : A, c s t * (y s ω * y t ω) = Q ω := fun ω => by
      have : ∀ s : A, ∑ t : A, c s t * (y s ω * y t ω) = ∑ t ∈ A, c s t * (y s ω * y t ω) := fun s => sum_coe_sort A fun t => c s t * (y s ω * y t ω)
      simp only [this]; exact sum_coe_sort A fun s => ∑ t ∈ A, c s t * (y s ω * y t ω)
    have I1 : IndepFun (y a) S P := by
      have := I id (fun z => ∑ t : A, c a t * z t) measurable_id (by fun_prop)
      simpa only [id, sA] using this
    have I2 : IndepFun (fun ω => y a ω ^ 2) (fun ω => S ω ^ 2) P := I1.comp (φ := fun y => y ^ 2) (ψ := fun y => y ^ 2) (by fun_prop) (by fun_prop)
    have I3 : IndepFun (y a) (fun ω => S ω * Q ω) P := by
      have := I id (fun z => (∑ t : A, c a t * z t) * ∑ s : A, ∑ t : A, c s t * (z s * z t)) measurable_id (by fun_prop)
      simpa only [id, sA, sQ] using this
    have S2 : ∫ ω, S ω ^ 2 ∂P = ∑ t ∈ A, c a t ^ 2 * τ t := by
      have i' : iIndepFun (fun t : A => fun ω => c a t * y t ω) P := (hi.precomp Subtype.val_injective).comp (fun (t : A) z => c a t * z) fun t => by fun_prop
      have k := integral_lin_mul_own (v := fun t : A => c a t ^ 2 * τ t) i' (fun t => (h2 t).const_mul _) (fun t => by rw [integral_const_mul, m0, mul_zero])
        (fun t => by simp only [mul_pow]; rw [integral_const_mul, m2])
      have e : ∀ ω, S ω ^ 2 = ∑ t : A, (∑ i : A, 1 * (c a i * y i ω)) * (c a t * y t ω) := fun ω => by simp only [one_mul]; rw [← mul_sum, sA, sq]
      simp only [e]
      have i1 : ∀ t : A, Integrable (fun ω => (∑ i : A, 1 * (c a i * y i ω)) * (c a t * y t ω)) P := fun t =>
        integrable_mul₂ (memLp_finsetSum (univ : Finset A) fun i _ => ((h2 i).const_mul (c a i)).const_mul 1) ((h2 t).const_mul (c a t))
      refine (integral_finsetSum _ fun t _ => i1 t).trans ?_
      exact (sum_congr rfl fun t _ => (k t fun _ => 1).trans (one_mul _)).trans (sum_coe_sort A fun t => c a t ^ 2 * τ t)
    have c2 : MemLp (fun ω => y a ω * S ω) 2 P := by
      refine (memLp_two_iff_integrable_sq ((h2 a).aestronglyMeasurable.mul hS2.aestronglyMeasurable)).2 ?_
      have := I2.integrable_mul (h2 a).integrable_sq hS2.integrable_sq
      refine this.congr (.of_forall fun ω => ?_)
      simp only [Pi.mul_apply]; ring
    have z0 : ∫ ω, y a ω * S ω ∂P = 0 := by
      have := I1.integral_mul_eq_mul_integral (h2 a).aestronglyMeasurable hS2.aestronglyMeasurable
      simp only [Pi.mul_apply, m0, zero_mul] at this; exact this
    have cc : ∫ ω, (y a ω * S ω) ^ 2 ∂P = τ a * ∑ t ∈ A, c a t ^ 2 * τ t := by
      have := I2.integral_mul_eq_mul_integral (h2 a).integrable_sq.aestronglyMeasurable hS2.integrable_sq.aestronglyMeasurable
      simp only [Pi.mul_apply, m2] at this
      simp only [mul_pow, this]; rw [← S2]
    have cq : ∫ ω, y a ω * S ω * Q ω ∂P = 0 := by
      have := I3.integral_mul_eq_mul_integral (h2 a).aestronglyMeasurable (integrable_mul₂ hS2 q2).aestronglyMeasurable
      simp only [Pi.mul_apply, m0, zero_mul] at this
      simpa only [mul_assoc] using this
    have two : ∀ (b : T → T → ℝ), b a a = 0 → (∀ s t, b s t = b t s) → ∑ s ∈ insert a A, ∑ t ∈ insert a A, b s t = ∑ s ∈ A, ∑ t ∈ A, b s t + 2 * ∑ t ∈ A, b a t := fun b b0 bs => by
      rw [sum_insert ha, sum_insert ha, b0]
      simp only [sum_insert ha, sum_add_distrib, bs _ a]; ring
    have eQ : ∀ ω, ∑ s ∈ insert a A, ∑ t ∈ insert a A, c s t * (y s ω * y t ω) = Q ω + 2 * (y a ω * S ω) := fun ω => by
      rw [two (fun s t => c s t * (y s ω * y t ω)) (by simp [c0]) fun s t => by rw [cs]; ring]
      simp only [hS, mul_sum]; congr 1; exact sum_congr rfl fun t _ => by ring
    simp only [eQ, two (fun s t => c s t ^ 2 * (τ s * τ t)) (by simp [c0]) fun s t => by rw [cs]; ring]
    refine ⟨q2.add (c2.const_mul 2), ?_, ?_⟩
    · rw [integral_add (q2.integrable one_le_two) ((c2.integrable one_le_two).const_mul 2), q0, integral_const_mul, z0]; simp
    · have : ∀ ω, (Q ω + 2 * (y a ω * S ω)) ^ 2 = Q ω ^ 2 + 4 * (y a ω * S ω * Q ω) + 4 * (y a ω * S ω) ^ 2 := fun ω => by ring
      simp only [this]
      have i1 := (integrable_mul₂ c2 q2).const_mul 4
      have i2 := c2.integrable_sq.const_mul 4
      rw [integral_add (integrable_add₂ q2.integrable_sq i1) i2, integral_add q2.integrable_sq i1, integral_const_mul, integral_const_mul, cq, cc, qq, mul_add, mul_sum A _ (τ a)]
      simp only [mul_zero, add_zero]
      have : ∀ t ∈ A, τ a * (c a t ^ 2 * τ t) = c a t ^ 2 * (τ a * τ t) := fun t _ => by ring
      rw [sum_congr rfl this]; ring

variable [Fintype T] {L : Type*} [Fintype L]

/-- The estimate in the noise, with what short vectors leave out added back. The added part is not observed; it only makes the comparison right on average. -/
noncomputable def cellNoise (u : L → T → ℝ) (y : T → ℝ) : ℝ := ∑ l, (∑ t, u l t * y t) ^ 2 + ∑ t, (1 - ∑ l, u l t ^ 2) * y t ^ 2

omit [MeasurableSpace Ω] in
lemma cellNoise_nonneg {u : L → T → ℝ} (hu : ∀ t, ∑ l, u l t ^ 2 ≤ 1) (y : T → ℝ) : 0 ≤ cellNoise u y :=
  add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun t _ => mul_nonneg (by linarith [hu t]) (sq_nonneg _))

/-- **No kurtosis with unequal years.** Independent years with mean zero and any variances `τ t`; vectors no longer than one. `(Σy)²` minus the estimate has mean zero and second moment at most `4(Στ)²`. -/
theorem cellNoise_facts [DecidableEq T] (hi : iIndepFun y P) (h2 : ∀ t, MemLp (y t) 2 P) (m0 : ∀ t, ∫ ω, y t ω ∂P = 0) (m2 : ∀ t, ∫ ω, y t ω ^ 2 ∂P = τ t) {u : L → T → ℝ}
    (hu : ∀ t, ∑ l, u l t ^ 2 ≤ 1) :
    MemLp (fun ω => (∑ t, y t ω) ^ 2 - cellNoise u fun t => y t ω) 2 P ∧ ∫ ω, (∑ t, y t ω) ^ 2 ∂P = ∑ t, τ t ∧ ∫ ω, cellNoise u (fun t => y t ω) ∂P = ∑ t, τ t ∧
      ∫ ω, ((∑ t, y t ω) ^ 2 - cellNoise u fun t => y t ω) ^ 2 ∂P ≤ 4 * (∑ t, τ t) ^ 2 := by
  set ρ : T → T → ℝ := fun s t => ∑ l, u l s * u l t with hρ
  set c : T → T → ℝ := fun s t => if s = t then 0 else 1 - ρ s t with hc
  have τ0 : ∀ t, 0 ≤ τ t := fun t => by rw [← m2]; exact integral_nonneg fun _ => sq_nonneg _
  have e : ∀ ω, (∑ t, y t ω) ^ 2 - cellNoise u (fun t => y t ω) = ∑ s, ∑ t, c s t * (y s ω * y t ω) := fun ω => by
    have k1 : ∑ l, (∑ t, u l t * y t ω) ^ 2 = ∑ s, ∑ t, ρ s t * (y s ω * y t ω) := by
      simp only [sq, sum_mul_sum]; simp only [hρ, sum_mul]
      rw [sum_comm]; refine sum_congr rfl fun s _ => ?_
      rw [sum_comm]; exact sum_congr rfl fun t _ => sum_congr rfl fun l _ => by ring
    have k2 : ∑ t, (1 - ∑ l, u l t ^ 2) * y t ω ^ 2 = ∑ s, ∑ t, (if s = t then 1 - ρ s t else 0) * (y s ω * y t ω) := by
      refine sum_congr rfl fun s _ => ?_
      simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, hρ, sq]
    rw [cellNoise, k1, k2, sq, sum_mul_sum, ← sub_sub, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun t _ => ?_
    simp only [hc]; split_ifs <;> ring
  obtain ⟨q2, q0, qq⟩ := offDiag_sq hi h2 m0 m2 (c := c) (fun t => by simp [hc]) (fun s t => by simp only [hc, hρ, eq_comm (a := s), mul_comm (u _ s)]) univ
  have E1 : ∫ ω, (∑ t, y t ω) ^ 2 ∂P = ∑ t, τ t := (pairs_sq hi h2 m0 m2 univ).2.2.1
  have L2 : MemLp (fun ω => (∑ t, y t ω) ^ 2 - cellNoise u fun t => y t ω) 2 P := by simpa only [e] using q2
  refine ⟨L2, E1, ?_, ?_⟩
  · have : ∀ ω, cellNoise u (fun t => y t ω) = (∑ t, y t ω) ^ 2 - ((∑ t, y t ω) ^ 2 - cellNoise u fun t => y t ω) := fun ω => by ring
    rw [integral_congr_ae (.of_forall this), integral_sub (memLp_finsetSum univ fun t _ => h2 t).integrable_sq (L2.integrable one_le_two), E1]
    simp only [e, q0, sub_zero]
  · simp only [e]; rw [qq]
    have r1 : ∀ s t, ρ s t ^ 2 ≤ 1 := fun s t =>
      (sum_mul_sq_le_sq_mul_sq univ (fun l => u l s) fun l => u l t).trans ((mul_le_mul (hu s) (hu t) (sum_nonneg fun _ _ => sq_nonneg _) zero_le_one).trans_eq (one_mul 1))
    have k : ∀ s t, c s t ^ 2 * (τ s * τ t) ≤ 2 * (τ s * τ t) - 2 * (ρ s t * (τ s * τ t)) := fun s t => by
      have h0 := mul_nonneg (τ0 s) (τ0 t)
      have a1 : |ρ s t| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 (r1 s t)
      have : c s t ^ 2 ≤ 2 - 2 * ρ s t := by
        simp only [hc]; split_ifs
        · linarith [(abs_le.1 a1).2]
        · nlinarith [r1 s t]
      nlinarith
    have p0 : 0 ≤ ∑ s, ∑ t, ρ s t * (τ s * τ t) := by
      have : ∑ s, ∑ t, ρ s t * (τ s * τ t) = ∑ l, (∑ t, u l t * τ t) ^ 2 := by
        simp only [sq, sum_mul_sum]; simp only [hρ, sum_mul]
        symm; rw [sum_comm]; refine sum_congr rfl fun s _ => ?_
        rw [sum_comm]; exact sum_congr rfl fun t _ => sum_congr rfl fun l _ => by ring
      rw [this]; exact sum_nonneg fun _ _ => sq_nonneg _
    have k2 := sum_le_sum fun s (_ : s ∈ univ) => sum_le_sum fun t (_ : t ∈ univ) => k s t
    simp only [sum_sub_distrib, ← mul_sum] at k2 p0
    have k3 : (∑ t, τ t) ^ 2 = ∑ s, τ s * ∑ t, τ t := by rw [sq, sum_mul]
    rw [k3]; linarith

end Credibility.KPrice
