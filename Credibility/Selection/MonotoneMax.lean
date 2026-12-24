import Mathlib
/-!
# The largest partial sum, uniformly over monotone weights (used by Finding 167)
-/

open Finset MeasureTheory ProbabilityTheory

namespace Credibility.KPrice

/-- The largest partial sum of `x₀, x₁, …`, the empty sum included. -/
noncomputable def pmax : (n : ℕ) → (Fin n → ℝ) → ℝ
  | 0, _ => 0
  | n + 1, x => max (pmax n fun i => x i.castSucc) (∑ i, x i)

/-- `Σ (largest partial sum so far) · (next term)`: mean zero for independent terms with mean zero. -/
noncomputable def pcross : (n : ℕ) → (Fin n → ℝ) → ℝ
  | 0, _ => 0
  | n + 1, x => pcross n (fun i => x i.castSucc) + pmax n (fun i => x i.castSucc) * x (Fin.last n)

lemma pmax_nonneg : ∀ (n : ℕ) (x : Fin n → ℝ), 0 ≤ pmax n x
  | 0, _ => le_rfl
  | n + 1, _ => (pmax_nonneg n _).trans (le_max_left _ _)

lemma sum_le_pmax : ∀ (n : ℕ) (x : Fin n → ℝ), ∑ i, x i ≤ pmax n x
  | 0, x => by simp [pmax]
  | _ + 1, _ => le_max_right _ _

/-- Weights in `[ρ, 1]` that fall along the index: the weighted sum is at most `ρ·(whole sum) + (1 − ρ)·(largest partial sum)`. -/
lemma sum_mul_le_aux : ∀ (n : ℕ) (x r : Fin n → ℝ) (ρ : ℝ), Antitone r → (∀ i, ρ ≤ r i) → (∀ i, r i ≤ 1) → 0 ≤ ρ → ρ ≤ 1 →
    ∑ i, r i * x i ≤ ρ * ∑ i, x i + (1 - ρ) * pmax n x
  | 0, x, r, ρ, _, _, _, _, _ => by simp [pmax]
  | n + 1, x, r, ρ, hr, h1, h2, h3, h4 => by
    have ih := sum_mul_le_aux n (fun i => x i.castSucc) (fun i => r i.castSucc) (r (Fin.last n))
      (fun i j hij => hr (by simpa using hij)) (fun i => hr (Fin.le_last _)) (fun i => h2 _) (h3.trans (h1 _)) (h2 _)
    have a1 := sum_le_pmax (n + 1) x
    have a2 : pmax n (fun i => x i.castSucc) ≤ pmax (n + 1) x := le_max_left _ _
    have a3 := h1 (Fin.last n)
    have a4 := h2 (Fin.last n)
    rw [Fin.sum_univ_castSucc] at a1 ⊢
    rw [Fin.sum_univ_castSucc (f := x)]
    nlinarith [mul_nonneg (sub_nonneg.2 a3) (sub_nonneg.2 a1), mul_nonneg (sub_nonneg.2 a4) (sub_nonneg.2 a2)]

/-- **Weights in `[0, 1]` that fall along the index never collect more than the largest partial sum.** -/
lemma sum_mul_le_pmax {n : ℕ} (x : Fin n → ℝ) {r : Fin n → ℝ} (hr : Antitone r) (h0 : ∀ i, 0 ≤ r i) (h1 : ∀ i, r i ≤ 1) :
    ∑ i, r i * x i ≤ pmax n x := by
  simpa using sum_mul_le_aux n x r 0 hr h0 h1 le_rfl zero_le_one

/-- Doob's inequality, data set by data set. -/
lemma sq_pmax_le_aux : ∀ (n : ℕ) (x : Fin n → ℝ), pmax n x ^ 2 ≤ 2 * pmax n x * ∑ i, x i - 2 * pcross n x
  | 0, x => by simp [pmax, pcross]
  | n + 1, x => by
    have ih := sq_pmax_le_aux n fun i => x i.castSucc
    simp only [pmax, pcross, Fin.sum_univ_castSucc]
    set M := pmax n fun i => x i.castSucc
    set S := ∑ i : Fin n, x i.castSucc
    rcases le_total (S + x (Fin.last n)) M with h | h
    · rw [max_eq_left h]; nlinarith
    · rw [max_eq_right h]; nlinarith [sq_nonneg (S + x (Fin.last n) - M)]

lemma sq_pmax_le (n : ℕ) (x : Fin n → ℝ) : pmax n x ^ 2 ≤ 4 * (∑ i, x i) ^ 2 - 4 * pcross n x := by
  nlinarith [sq_pmax_le_aux n x, sq_nonneg (pmax n x - 2 * ∑ i, x i)]

lemma pmax_le_sum_abs : ∀ (n : ℕ) (x : Fin n → ℝ), pmax n x ≤ ∑ i, |x i|
  | 0, x => by simp [pmax]
  | n + 1, x => by
    refine max_le ?_ (sum_le_sum fun i _ => le_abs_self _)
    rw [Fin.sum_univ_castSucc]
    exact (pmax_le_sum_abs n _).trans (le_add_of_nonneg_right (abs_nonneg _))

lemma measurable_pmax : ∀ n : ℕ, Measurable (pmax n)
  | 0 => measurable_const
  | n + 1 => ((measurable_pmax n).comp (by fun_prop)).max (by fun_prop)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
lemma memLp_pmax {n : ℕ} {X : Fin n → Ω → ℝ} (h2 : ∀ i, MemLp (X i) 2 P) : MemLp (fun ω => pmax n fun i => X i ω) 2 P := by
  refine (memLp_finsetSum univ fun i _ => (h2 i).abs).mono' ?_ (.of_forall fun ω => ?_)
  · exact ((measurable_pmax n).comp_aemeasurable (AEMeasurable.of_eval fun i => (h2 i).aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (pmax_nonneg _ _)]; simpa using pmax_le_sum_abs n fun i => X i ω

lemma pcross_mean : ∀ (n : ℕ) (X : Fin n → Ω → ℝ), iIndepFun X P → (∀ i, MemLp (X i) 2 P) → (∀ i, ∫ ω, X i ω ∂P = 0) →
    Integrable (fun ω => pcross n fun i => X i ω) P ∧ ∫ ω, pcross n (fun i => X i ω) ∂P = 0
  | 0, X, _, _, _ => by simp [pcross]
  | n + 1, X, hi, h2, h0 => by
    have hinj : Function.Injective (Fin.castSucc : Fin n → Fin (n + 1)) := Fin.castSucc_injective n
    obtain ⟨i1, e1⟩ := pcross_mean n (fun i => X i.castSucc) (hi.precomp hinj) (fun i => h2 _) fun i => h0 _
    have hd : Disjoint (univ.image (Fin.castSucc : Fin n → Fin (n + 1))) {Fin.last n} := by
      simp [Finset.disjoint_singleton_right]
    have ind := hi.indepFun_finset₀ _ _ hd fun i => (h2 i).aestronglyMeasurable.aemeasurable
    have mψ : Measurable fun z : ({Fin.last n} : Finset (Fin (n + 1))) → ℝ => z ⟨Fin.last n, mem_singleton_self _⟩ := measurable_pi_apply _
    have mφ : Measurable fun z : (univ.image (Fin.castSucc : Fin n → Fin (n + 1))) → ℝ =>
        pmax n fun i => z ⟨i.castSucc, mem_image_of_mem _ (mem_univ _)⟩ :=
      (measurable_pmax n).comp (Measurable.of_eval fun i => measurable_pi_apply _)
    have ind2 : IndepFun (fun ω => pmax n fun i => X i.castSucc ω) (X (Fin.last n)) P := ind.comp mφ mψ
    have m1 := memLp_pmax fun i : Fin n => h2 i.castSucc
    have i2 : Integrable (fun ω => pmax n (fun i => X i.castSucc ω) * X (Fin.last n) ω) P := m1.integrable_mul (h2 _)
    refine ⟨i1.add i2, ?_⟩
    simp only [pcross]
    rw [integral_add i1 i2, e1, zero_add]
    have := ind2.integral_mul_eq_mul_integral m1.aestronglyMeasurable (h2 (Fin.last n)).aestronglyMeasurable
    simp only [Pi.mul_apply, h0, mul_zero] at this
    exact this

/-- **Kolmogorov–Doob, with the constant 4**: the largest partial sum of independent terms with mean zero has mean square at most four times the
sum of their variances. -/
lemma integral_sq_pmax_le {n : ℕ} {X : Fin n → Ω → ℝ} (hi : iIndepFun X P) (h2 : ∀ i, MemLp (X i) 2 P) (h0 : ∀ i, ∫ ω, X i ω ∂P = 0) :
    ∫ ω, pmax n (fun i => X i ω) ^ 2 ∂P ≤ 4 * ∑ i, ∫ ω, X i ω ^ 2 ∂P := by
  obtain ⟨i1, e1⟩ := pcross_mean n X hi h2 h0
  have hs : MemLp (fun ω => ∑ i, X i ω) 2 P := memLp_finsetSum univ fun i _ => h2 i
  have e2 : ∫ ω, (∑ i, X i ω) ^ 2 ∂P = ∑ i, ∫ ω, X i ω ^ 2 ∂P := by
    have := IndepFun.variance_sum (μ := P) (X := X) (s := univ) (fun i _ => h2 i) fun i _ j _ hij => hi.indepFun hij
    have hs' : MemLp (∑ i, X i) 2 P := by convert hs using 1; ext; simp
    rw [variance_eq_sub hs'] at this
    have z : P[∑ i, X i] = 0 := by
      simp only [Finset.sum_apply]
      rw [integral_finsetSum _ fun i _ => (h2 i).integrable one_le_two]; simp [h0]
    rw [z] at this
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, Pi.pow_apply, Finset.sum_apply] at this
    rw [this]
    refine sum_congr rfl fun i _ => ?_
    rw [variance_eq_sub (h2 i), h0]; simp
  calc ∫ ω, pmax n (fun i => X i ω) ^ 2 ∂P ≤ ∫ ω, 4 * (∑ i, X i ω) ^ 2 - 4 * pcross n (fun i => X i ω) ∂P :=
        integral_mono (memLp_pmax h2).integrable_sq ((hs.integrable_sq.const_mul 4).sub (i1.const_mul 4)) fun ω => sq_pmax_le n _
    _ = _ := by rw [integral_sub (hs.integrable_sq.const_mul 4) (i1.const_mul 4), integral_const_mul, integral_const_mul, e1, e2]; ring

/-- **One random bound for all weights at once.** Independent terms `Xⱼ` with mean zero, cohorts ordered by a number `w` (their volumes): there is one random
number `M ≥ 0`, mean square at most `4ΣVar Xⱼ`, that bounds `Σ rⱼXⱼ` for *every* choice of weights in `[0, 1]` that do not rise with `w`, chosen from the data or not. -/
theorem exists_uniform_bound {J : Type*} [Fintype J] (w : J → ℝ) {X : J → Ω → ℝ} (hi : iIndepFun X P) (h2 : ∀ j, MemLp (X j) 2 P)
    (h0 : ∀ j, ∫ ω, X j ω ∂P = 0) :
    ∃ M : Ω → ℝ, MemLp M 2 P ∧ (∀ ω, 0 ≤ M ω) ∧ ∫ ω, M ω ^ 2 ∂P ≤ 4 * ∑ j, ∫ ω, X j ω ^ 2 ∂P ∧
      ∀ ω (r : J → ℝ), (∀ i j, w i ≤ w j → r j ≤ r i) → (∀ j, 0 ≤ r j) → (∀ j, r j ≤ 1) → ∑ j, r j * X j ω ≤ M ω := by
  let e := (Fintype.equivFin J).symm
  let σ := Tuple.sort (w ∘ e)
  let g : Fin (Fintype.card J) ≃ J := σ.trans e
  have hm : Monotone (w ∘ g) := Tuple.monotone_sort (w ∘ e)
  refine ⟨fun ω => pmax _ fun i => X (g i) ω, memLp_pmax fun i => h2 _, fun ω => pmax_nonneg _ _, ?_, fun ω r hr r0 r1 => ?_⟩
  · refine (integral_sq_pmax_le (hi.precomp g.injective) (fun i => h2 _) fun i => h0 _).trans (le_of_eq ?_)
    rw [← g.sum_comp fun j => ∫ ω, X j ω ^ 2 ∂P]
  · rw [← g.sum_comp]
    exact sum_mul_le_pmax (fun i => X (g i) ω) (r := fun i => r (g i)) (fun i j hij => hr _ _ (hm hij)) (fun i => r0 _) fun i => r1 _

end Credibility.KPrice
