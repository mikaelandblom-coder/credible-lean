import Credibility.Price.ShrinkLarge
import Mathlib.Probability.Distributions.Poisson.Basic
/-!
# A level that multiplies Poisson claim counts (Finding 192) [F]

**Distribution layer:** Poisson claim counts; nothing in the core depends on this file. Given the level `m + θ`, the claims of size `xⱼ` in year `t` are independent Poisson counts with mean
`(m + θ)wₜνⱼ`, for finitely many sizes: a compound Poisson year, split by claim size. The law of the level is free (three moments, `m + θ ≥ 0`).

* `poisson_central`: the central moments `0, r, r, r + 3r²` of a Poisson count.
* `proportionalNoise_countKernel`: this model meets the assumptions of `Price/ShrinkProportional`, with `φₖ = Σ νⱼxⱼᵏ` when `Σ νⱼxⱼ = 1`; so they can be met.
* `full_pooling_not_best`: hence with a level no more skewed than a gamma law and positive claim sizes not all equal, some trust in the cohort's own variance beats full pooling, even if the pool is exactly right.
* `exists_claims_pull_beats`: for any fixed pull `W`, any such level and any `φ₂` some claims of two sizes meet the condition of `Price/ShrinkLarge`: `W` beats an exactly right pool (Finding 193).
-/

open MeasureTheory ProbabilityTheory Finset Real
open scoped NNReal Nat

namespace Credibility.ShrinkPoisson

/-! ### Central moments of a Poisson count -/

section Moments

/-- Factorial moments. -/
lemma hasSum_descFactorial (r : ℝ≥0) (k : ℕ) : HasSum (fun n : ℕ => exp (-r) * r ^ n / n ! * (n.descFactorial k : ℝ)) ((r : ℝ) ^ k) := by
  rw [← (add_left_injective k).hasSum_iff]
  · have h := (hasSum_one_poissonMeasure r).mul_left ((r : ℝ) ^ k)
    rw [mul_one] at h
    refine h.congr_fun fun n => ?_
    have h1 : ((n ! : ℕ) : ℝ) * ((n + k).descFactorial k : ℝ) = ((n + k)! : ℕ) := by
      have := Nat.factorial_mul_descFactorial (Nat.le_add_left k n)
      rw [Nat.add_sub_cancel] at this
      exact_mod_cast this
    have h2 : ((n ! : ℕ) : ℝ) ≠ 0 := by positivity
    have h3 : (((n + k)! : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [Function.comp]
    rw [div_mul_eq_mul_div, div_eq_iff h3, ← h1, pow_add]; field_simp
  · intro n hn
    have : n < k := by
      by_contra h
      exact hn ⟨n - k, Nat.sub_add_cancel (not_lt.1 h)⟩
    simp [Nat.descFactorial_of_lt this]

lemma integrable_descFactorial (r : ℝ≥0) (k : ℕ) : Integrable (fun n : ℕ => (n.descFactorial k : ℝ)) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  simpa using (hasSum_descFactorial r k).summable

lemma integral_descFactorial (r : ℝ≥0) (k : ℕ) : ∫ n : ℕ, (n.descFactorial k : ℝ) ∂poissonMeasure r = (r : ℝ) ^ k := by
  rw [integral_poissonMeasure]; simpa using (hasSum_descFactorial r k).tsum_eq

/-- A polynomial of degree four in factorial powers. -/
lemma integral_poisson_poly (r : ℝ≥0) (a b c d e : ℝ) {f : ℕ → ℝ}
    (hf : ∀ n : ℕ, f n = a + b * (n.descFactorial 1 : ℝ) + c * (n.descFactorial 2 : ℝ) + d * (n.descFactorial 3 : ℝ) + e * (n.descFactorial 4 : ℝ)) :
    Integrable f (poissonMeasure r) ∧ ∫ n, f n ∂poissonMeasure r = a + b * r + c * r ^ 2 + d * r ^ 3 + e * r ^ 4 := by
  have i := fun k => integrable_descFactorial r k
  have j1 := (integrable_const (μ := poissonMeasure r) a).add ((i 1).const_mul b)
  have j2 := j1.add ((i 2).const_mul c)
  have j3 := j2.add ((i 3).const_mul d)
  rw [funext hf]
  refine ⟨j3.add ((i 4).const_mul e), ?_⟩
  rw [integral_add (by exact j3) ((i 4).const_mul e), integral_add (by exact j2) ((i 3).const_mul d), integral_add (by exact j1) ((i 2).const_mul c),
    integral_add (integrable_const a) ((i 1).const_mul b)]
  simp only [integral_const, probReal_univ, one_smul, integral_const_mul, integral_descFactorial, pow_one]

lemma cast_descFactorial (n : ℕ) : (n.descFactorial 1 : ℝ) = n ∧ (n.descFactorial 2 : ℝ) = n * (n - 1) ∧ (n.descFactorial 3 : ℝ) = n * (n - 1) * (n - 2) ∧
    (n.descFactorial 4 : ℝ) = n * (n - 1) * (n - 2) * (n - 3) := by
  refine ⟨by simp, ?_, ?_, ?_⟩ <;> rcases n with _ | _ | _ | _ | n <;> simp [Nat.descFactorial] <;> ring

/-- **The first four central moments of a Poisson count**: `0, r, r, r + 3r²`. -/
theorem poisson_central (r : ℝ≥0) :
    MemLp (fun n : ℕ => (n : ℝ) - r) 4 (poissonMeasure r) ∧ ∫ n : ℕ, ((n : ℝ) - r) ∂poissonMeasure r = 0 ∧ ∫ n : ℕ, ((n : ℝ) - r) * (n - r) ∂poissonMeasure r = r ∧
      ∫ n : ℕ, ((n : ℝ) - r) * (n - r) * (n - r) ∂poissonMeasure r = r ∧ ∫ n : ℕ, ((n : ℝ) - r) * (n - r) * (n - r) * (n - r) ∂poissonMeasure r = r + 3 * (r : ℝ) ^ 2 := by
  have p1 := integral_poisson_poly r (-r) 1 0 0 0 (f := fun n => (n : ℝ) - r) fun n => by
    obtain ⟨a, b, c, d⟩ := cast_descFactorial n; rw [a, b, c, d]; ring
  have p2 := integral_poisson_poly r (r ^ 2) (1 - 2 * r) 1 0 0 (f := fun n => ((n : ℝ) - r) * (n - r)) fun n => by
    obtain ⟨a, b, c, d⟩ := cast_descFactorial n; rw [a, b, c, d]; ring
  have p3 := integral_poisson_poly r (-r ^ 3) (1 - 3 * r + 3 * r ^ 2) (3 - 3 * r) 1 0 (f := fun n => ((n : ℝ) - r) * (n - r) * (n - r)) fun n => by
    obtain ⟨a, b, c, d⟩ := cast_descFactorial n; rw [a, b, c, d]; ring
  have p4 := integral_poisson_poly r (r ^ 4) (1 - 4 * r + 6 * r ^ 2 - 4 * r ^ 3) (7 - 12 * r + 6 * r ^ 2) (6 - 4 * r) 1
      (f := fun n => ((n : ℝ) - r) * (n - r) * (n - r) * (n - r)) fun n => by
    obtain ⟨a, b, c, d⟩ := cast_descFactorial n; rw [a, b, c, d]; ring
  refine ⟨?_, by rw [p1.2]; ring, by rw [p2.2]; ring, by rw [p3.2]; ring, by rw [p4.2]; ring⟩
  rw [← integrable_norm_rpow_iff .of_discrete (by norm_num) (by norm_num)]
  refine p4.1.congr (.of_forall fun n => ?_)
  have : ‖(n : ℝ) - r‖ ^ (4 : ENNReal).toReal = |(n : ℝ) - r| ^ 4 := by
    rw [Real.norm_eq_abs, show (4 : ENNReal).toReal = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  simp only [this]
  rw [← abs_pow, abs_of_nonneg (by positivity)]; ring

end Moments

/-! ### A year's claims -/

section Year

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {J : Type*} [Fintype J] [DecidableEq J]

open Credibility.Cumulants in
/-- Cumulants add: moments two to four of `Σ aⱼηⱼ`, independent centred `ηⱼ` whose second and third moment and fourth cumulant are all `rⱼ`. -/
theorem moments_sum (η : J → Ω → ℝ) (hind : iIndepFun η P) (hmeas : ∀ j, Measurable (η j)) (hL : ∀ j, MemLp (η j) 4 P) (h0 : ∀ j, ∫ ω, η j ω ∂P = 0) (r : J → ℝ)
    (h2 : ∀ j, ∫ ω, η j ω * η j ω ∂P = r j) (h3 : ∀ j, ∫ ω, η j ω * η j ω * η j ω ∂P = r j)
    (h4 : ∀ j, ∫ ω, η j ω * η j ω * η j ω * η j ω ∂P = r j + 3 * r j ^ 2) (a : J → ℝ) :
    let Z := fun ω => ∑ j, a j * η j ω
    MemLp Z 4 P ∧ ∫ ω, Z ω ∂P = 0 ∧ ∫ ω, Z ω * Z ω ∂P = ∑ j, r j * a j ^ 2 ∧ ∫ ω, Z ω * Z ω * Z ω ∂P = ∑ j, r j * a j ^ 3 ∧
      ∫ ω, Z ω * Z ω * Z ω * Z ω ∂P = ∑ j, r j * a j ^ 4 + 3 * (∑ j, r j * a j ^ 2) ^ 2 := by
  intro Z
  have i2 : ∀ s t, Integrable (fun ω => η s ω * η t ω) P := fun s t => integrable_mul2 (hL s) (hL t)
  have i3 : ∀ s t u, Integrable (fun ω => η s ω * η t ω * η u ω) P := fun s t u => integrable_mul3 (hL s) (hL t) (hL u)
  have i4 : ∀ s t u v, Integrable (fun ω => η s ω * η t ω * η u ω * η v ω) P := fun s t u v => integrable_mul4 (hL s) (hL t) (hL u) (hL v)
  refine ⟨memLp_finsetSum _ fun j _ => (hL j).const_mul _, ?_, ?_, ?_, ?_⟩
  · simp only [Z]
    rw [integral_finsetSum _ fun j _ => ((hL j).integrable (by norm_num)).const_mul _]
    simp [integral_const_mul, h0]
  · have e : ∀ ω, Z ω * Z ω = ∑ s, ∑ t, a s * a t * (η s ω * η t ω) := fun ω => by
      simp only [Z, sum_mul_sum]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    simp only [e]
    rw [integral_finsetSum _ fun s _ => integrable_finsetSum _ fun t _ => (i2 s t).const_mul _]
    simp only [integral_finsetSum _ fun t _ => (i2 _ t).const_mul _, integral_const_mul, integral_mul2_indep η hind hmeas h0 r h2, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
    exact sum_congr rfl fun _ _ => by ring
  · have e : ∀ ω, Z ω * Z ω * Z ω = ∑ s, ∑ t, ∑ u, a s * a t * a u * (η s ω * η t ω * η u ω) := fun ω => by
      simp only [Z]
      rw [sum_mul_sum, sum_mul]
      refine sum_congr rfl fun _ _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun _ _ => ?_
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    simp only [e]
    rw [integral_finsetSum _ fun s _ => integrable_finsetSum _ fun t _ => integrable_finsetSum _ fun u _ => (i3 s t u).const_mul _]
    simp only [integral_finsetSum _ fun t _ => integrable_finsetSum _ fun u _ => (i3 _ t u).const_mul _, integral_finsetSum _ fun u _ => (i3 _ _ u).const_mul _, integral_const_mul,
      integral_mul3_indep η hind hmeas h0 r h3, ite_and, mul_ite, mul_zero, sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ite_true]
    exact sum_congr rfl fun _ _ => by ring
  · have e : ∀ ω, Z ω * Z ω * Z ω * Z ω = ∑ s, ∑ t, ∑ u, ∑ v, a s * a t * a u * a v * (η s ω * η t ω * η u ω * η v ω) := fun ω => by
      have : Z ω * Z ω * Z ω * Z ω = (Z ω * Z ω) * (Z ω * Z ω) := by ring
      rw [this]
      simp only [Z]
      rw [sum_mul_sum, sum_mul]
      refine sum_congr rfl fun _ _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun _ _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun _ _ => ?_
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    simp only [e]
    rw [integral_finsetSum _ fun s _ => integrable_finsetSum _ fun t _ => integrable_finsetSum _ fun u _ => integrable_finsetSum _ fun v _ => (i4 s t u v).const_mul _]
    simp only [integral_finsetSum _ fun t _ => integrable_finsetSum _ fun u _ => integrable_finsetSum _ fun v _ => (i4 _ t u v).const_mul _,
      integral_finsetSum _ fun u _ => integrable_finsetSum _ fun v _ => (i4 _ _ u v).const_mul _,
      integral_finsetSum _ fun v _ => (i4 _ _ _ v).const_mul _, integral_const_mul,
      integral_mul4_indep η hind hmeas h0 r r h2 h4, ite_and, mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ite_true]
    have q : (∑ j, r j * a j ^ 2) ^ 2 = ∑ s, ∑ t, a s * a s * a t * a t * (r s * r t) := by
      rw [sq, sum_mul_sum]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    have q1 : ∑ s, ∑ t, a s * a t * a s * a t * (r s * r t) = ∑ s, ∑ t, a s * a s * a t * a t * (r s * r t) :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    have q2 : ∑ s, ∑ t, a s * a t * a t * a s * (r s * r t) = ∑ s, ∑ t, a s * a s * a t * a t * (r s * r t) :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    have q3 : ∑ s, a s * a s * a s * a s * r s = ∑ j, r j * a j ^ 4 := sum_congr rfl fun _ _ => by ring
    rw [q, q1, q2, q3]; ring

end Year

/-! ### The model: a level that multiplies the claim counts -/

section Model

open Credibility.NoiseMisstated

variable {ι J : Type*} [Fintype ι] [Fintype J]

/-- Expected claims of size `xⱼ` in year `t`: level `m + θ`, volume `wₜ`, `νⱼ` per unit of volume and level. -/
noncomputable def rate (w : ι → ℝ) (ν : J → ℝ) (m θ : ℝ) (t : ι) (j : J) : ℝ≥0 := ((m + θ) * w t * ν j).toNNReal

/-- Independent Poisson claim counts, by year and size, given the level. -/
noncomputable def countLaw (w : ι → ℝ) (ν : J → ℝ) (m θ : ℝ) : Measure (ι → J → ℕ) := Measure.pi fun t => Measure.pi fun j => poissonMeasure (rate w ν m θ t j)

instance (w : ι → ℝ) (ν : J → ℝ) (m θ : ℝ) : IsProbabilityMeasure (countLaw w ν m θ) := by unfold countLaw; infer_instance

lemma measurable_countLaw (w : ι → ℝ) (ν : J → ℝ) (m : ℝ) : Measurable (countLaw w ν m) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have h : ∀ θ, countLaw w ν m θ s = ∑' b, s.indicator (fun b => ∏ t, ∏ j, ENNReal.ofReal (exp (-(rate w ν m θ t j)) * (rate w ν m θ t j) ^ b t j / (b t j)!)) b := fun θ => by
    rw [← Measure.tsum_indicator_apply_singleton _ s hs]
    refine tsum_congr fun b => ?_
    by_cases hb : b ∈ s
    · simp only [Set.indicator_of_mem hb, countLaw, Measure.pi_singleton, poissonMeasure_singleton]
    · simp only [Set.indicator_of_notMem hb]
  simp only [h]
  refine Measurable.tsum fun b => ?_
  by_cases hb : b ∈ s
  · simp only [Set.indicator_of_mem hb, rate]; fun_prop
  · simp only [Set.indicator_of_notMem hb]; fun_prop

/-- The claim counts given the level, as a kernel. -/
noncomputable def countKernel (w : ι → ℝ) (ν : J → ℝ) (m : ℝ) : Kernel ℝ (ι → J → ℕ) := ⟨countLaw w ν m, measurable_countLaw w ν m⟩

instance (w : ι → ℝ) (ν : J → ℝ) (m : ℝ) : IsMarkovKernel (countKernel w ν m) := ⟨fun θ => by change IsProbabilityMeasure (countLaw w ν m θ); infer_instance⟩

/-- A year's noise: claims cost per unit of volume, less the level. -/
noncomputable def claimNoise (w : ι → ℝ) (x : J → ℝ) (m : ℝ) (t : ι) (θ : ℝ) (b : ι → J → ℕ) : ℝ := (∑ j, x j * b t j) / w t - (m + θ)

omit [Fintype ι] in
/-- The ratios of the model are claims cost over volume: the data an actuary sees. -/
lemma ratios_claimNoise (w : ι → ℝ) (x : J → ℝ) (m : ℝ) (q : ℝ × (ι → J → ℕ)) (t : ι) : ratios (claimNoise w x m) m q t = (∑ j, x j * q.2 t j) / w t := by
  simp only [ratios, claimNoise]; ring

/-- **The model has noise proportional to the level**, `φₖ = Σ νⱼxⱼᵏ` (`E Xᵏ/E X` of the claim size): any level law with three moments and `m + θ ≥ 0`, claims of finitely many sizes, `Σ νⱼxⱼ = 1`. -/
theorem proportionalNoise_countKernel [DecidableEq ι] [DecidableEq J] {μ : Measure ℝ} [IsProbabilityMeasure μ] {w : ι → ℝ} {ν x : J → ℝ} {m τ2 γ : ℝ} (hw : ∀ t, 0 < w t)
    (hν : ∀ j, 0 ≤ ν j) (h1 : ∑ j, ν j * x j = 1) (hL : MemLp id 3 μ) (hpos : ∀ᵐ θ ∂μ, 0 ≤ m + θ)
    (l1 : ∫ θ, θ ∂μ = 0) (l2 : ∫ θ, θ ^ 2 ∂μ = τ2) (l3 : ∫ θ, θ ^ 3 ∂μ = γ) :
    ProportionalNoise μ (countKernel w ν m) (claimNoise w x m) w m τ2 γ (∑ j, ν j * x j ^ 2) (∑ j, ν j * x j ^ 3) (∑ j, ν j * x j ^ 4) := by
  -- one year, given the level
  have Y : ∀ θ, 0 ≤ m + θ → ∀ t, MemLp (claimNoise w x m t θ) 4 (countLaw w ν m θ) ∧ ∫ b, claimNoise w x m t θ b ∂countLaw w ν m θ = 0 ∧
      ∫ b, claimNoise w x m t θ b * claimNoise w x m t θ b ∂countLaw w ν m θ = (m + θ) * (∑ j, ν j * x j ^ 2) / w t ∧
      ∫ b, claimNoise w x m t θ b * claimNoise w x m t θ b * claimNoise w x m t θ b ∂countLaw w ν m θ = (m + θ) * (∑ j, ν j * x j ^ 3) / w t ^ 2 ∧
      ∫ b, claimNoise w x m t θ b * claimNoise w x m t θ b * claimNoise w x m t θ b * claimNoise w x m t θ b ∂countLaw w ν m θ
        = (m + θ) * (∑ j, ν j * x j ^ 4) / w t ^ 3 + 3 * ((m + θ) * (∑ j, ν j * x j ^ 2) / w t) ^ 2 := fun θ hθ t => by
    set Q : Measure (J → ℕ) := Measure.pi fun j => poissonMeasure (rate w ν m θ t j) with hQ
    have mp : MeasurePreserving (fun b : ι → J → ℕ => b t) (countLaw w ν m θ) Q :=
      measurePreserving_eval (fun t => Measure.pi fun j => poissonMeasure (rate w ν m θ t j)) t
    have mpj : ∀ j, MeasurePreserving (fun c : J → ℕ => c j) Q (poissonMeasure (rate w ν m θ t j)) := fun j =>
      measurePreserving_eval (fun j => poissonMeasure (rate w ν m θ t j)) j
    have hr : ∀ j, ((rate w ν m θ t j : ℝ≥0) : ℝ) = (m + θ) * w t * ν j := fun j => Real.coe_toNNReal _ (mul_nonneg (mul_nonneg hθ (hw t).le) (hν j))
    set η : J → (J → ℕ) → ℝ := fun j c => (c j : ℝ) - rate w ν m θ t j with hη
    have tr : ∀ {g : ℕ → ℝ} (j : J), ∫ c, g (c j) ∂Q = ∫ n, g n ∂poissonMeasure (rate w ν m θ t j) := fun {g} j => by
      rw [← (mpj j).map_eq, integral_map (mpj j).measurable.aemeasurable .of_discrete]
    have pc := fun j => poisson_central (rate w ν m θ t j)
    have hind : iIndepFun η Q := iIndepFun_pi (μ := fun j => poissonMeasure (rate w ν m θ t j)) (X := fun j (n : ℕ) => (n : ℝ) - rate w ν m θ t j) fun j => .of_discrete
    obtain ⟨z0, z1, z2, z3, z4⟩ := moments_sum η hind (fun j => by simp only [hη]; fun_prop) (fun j => (pc j).1.comp_measurePreserving (mpj j))
      (fun j => (tr (g := fun n => (n : ℝ) - rate w ν m θ t j) j).trans (pc j).2.1) (fun j => ((rate w ν m θ t j : ℝ≥0) : ℝ))
      (fun j => (tr (g := fun n => ((n : ℝ) - rate w ν m θ t j) * (n - rate w ν m θ t j)) j).trans (pc j).2.2.1)
      (fun j => (tr (g := fun n => ((n : ℝ) - rate w ν m θ t j) * (n - rate w ν m θ t j) * (n - rate w ν m θ t j)) j).trans (pc j).2.2.2.1)
      (fun j => (tr (g := fun n => ((n : ℝ) - rate w ν m θ t j) * (n - rate w ν m θ t j) * (n - rate w ν m θ t j) * (n - rate w ν m θ t j)) j).trans (pc j).2.2.2.2)
      (fun j => x j / w t)
    have w0 := (hw t).ne'
    have e : ∀ b : ι → J → ℕ, claimNoise w x m t θ b = ∑ j, x j / w t * η j (b t) := fun b => by
      have : ∀ j, x j / w t * η j (b t) = x j * b t j / w t - (m + θ) * (ν j * x j) := fun j => by simp only [hη, hr]; field_simp
      simp only [this, sum_sub_distrib, ← mul_sum, h1, ← sum_div, claimNoise, mul_one]
    have T : ∀ {g : (J → ℕ) → ℝ}, ∫ b, g (b t) ∂countLaw w ν m θ = ∫ c, g c ∂Q := fun {g} => by
      rw [← mp.map_eq, integral_map mp.measurable.aemeasurable .of_discrete]
    have s : ∀ k, ∑ j, ((rate w ν m θ t j : ℝ≥0) : ℝ) * (x j / w t) ^ k = (m + θ) * w t * (∑ j, ν j * x j ^ k) / w t ^ k := fun k => by
      rw [mul_sum, sum_div]; exact sum_congr rfl fun j _ => by rw [hr, div_pow]; ring
    simp only [s] at z2 z3 z4
    simp only [funext e]
    refine ⟨z0.comp_measurePreserving mp, (T (g := fun c => ∑ j, x j / w t * η j c)).trans z1,
      (T (g := fun c => (∑ j, x j / w t * η j c) * ∑ j, x j / w t * η j c)).trans (z2.trans (by field_simp)),
      (T (g := fun c => (∑ j, x j / w t * η j c) * (∑ j, x j / w t * η j c) * ∑ j, x j / w t * η j c)).trans (z3.trans (by field_simp)),
      (T (g := fun c => (∑ j, x j / w t * η j c) * (∑ j, x j / w t * η j c) * (∑ j, x j / w t * η j c) * ∑ j, x j / w t * η j c)).trans (z4.trans (by field_simp))⟩
  refine ⟨fun t => by unfold claimNoise; fun_prop, hL, l1, l2, l3, .of_forall fun θ => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact iIndepFun_pi (μ := fun t => Measure.pi fun j => poissonMeasure (rate w ν m θ t j)) (X := fun t (c : J → ℕ) => (∑ j, x j * (c j : ℝ)) / w t - (m + θ))
      fun t => .of_discrete
  all_goals filter_upwards [hpos] with θ hθ
  · exact fun t => (Y θ hθ t).1
  · exact fun t => (Y θ hθ t).2.1
  · exact fun t => (Y θ hθ t).2.2.1
  · exact fun t => (Y θ hθ t).2.2.2.1
  · exact fun t => (Y θ hθ t).2.2.2.2

/-- `claims_moments` for finitely many sizes. -/
lemma sizes_moments {ν x : J → ℝ} (hν : ∀ j, 0 ≤ ν j) (hx : ∀ j, 0 ≤ x j) (h1 : ∑ j, ν j * x j = 1) :
    (∑ j, ν j * x j ^ 2) ^ 2 ≤ ∑ j, ν j * x j ^ 3 ∧ (∑ j, ν j * x j ^ 2) * ∑ j, ν j * x j ^ 3 ≤ ∑ j, ν j * x j ^ 4 := by
  set M : Measure ℝ := ∑ j, ENNReal.ofReal (ν j) • Measure.dirac (x j) with hM
  have i : ∀ (f : ℝ → ℝ) j, Integrable f (ENNReal.ofReal (ν j) • Measure.dirac (x j)) := fun f j => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have I : ∀ f : ℝ → ℝ, Integrable f M := fun f => integrable_finsetSum_measure.2 fun j _ => i f j
  have E : ∀ f : ℝ → ℝ, ∫ y, f y ∂M = ∑ j, ν j * f (x j) := fun f => by
    rw [hM, integral_finsetSum_measure fun j _ => i f j]
    exact sum_congr rfl fun j _ => by rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hν j), smul_eq_mul]
  have h0 : ∀ᵐ y ∂M, 0 ≤ y := by
    rw [ae_iff, hM, _root_.sum_apply]
    refine sum_eq_zero fun j _ => ?_
    simp [hx j]
  have := claims_moments h0 (I _) (I _) (I _) (I _) ((E fun y => y).trans h1)
  simpa only [E fun y => y ^ 2, E fun y => y ^ 3, E fun y => y ^ 4] using this

/-- **Poisson claim counts proportional to the level: some small `W > 0` beats full pooling if the level is no more skewed than a gamma law**, even when the pool is exactly right. Claims of finitely many sizes,
the positive ones not all equal (`hne`); any volumes, two or more years, any `τ²`. The own ratio is claims cost over volume, `s` its own variance estimate, `G = m E θ³/τ⁴ ≤ 2` (gamma: 2). -/
theorem full_pooling_not_best [DecidableEq ι] {μ : Measure ℝ} [IsProbabilityMeasure μ] {w : ι → ℝ} {ν x : J → ℝ} {m τ2 G : ℝ} (hw : ∀ t, 0 < w t)
    (hn : 2 ≤ Fintype.card ι) (hν : ∀ j, 0 ≤ ν j) (hx : ∀ j, 0 ≤ x j) (h1 : ∑ j, ν j * x j = 1) (hne : (∑ j, ν j * x j ^ 2) ^ 2 ≠ ∑ j, ν j * x j ^ 3)
    (hL : MemLp id 3 μ) (hpos : ∀ᵐ θ ∂μ, 0 ≤ m + θ) (hm : 0 < m) (hτ : 0 < τ2)
    (l1 : ∫ θ, θ ∂μ = 0) (l2 : ∫ θ, θ ^ 2 ∂μ = τ2) (l3 : ∫ θ, θ ^ 3 ∂μ = G * τ2 ^ 2 / m) (hG : G ≤ 2) :
    let own := fun (q : ℝ × (ι → J → ℕ)) t => (∑ j, x j * q.2 t j) / w t
    let e := pullErr (μ ⊗ₘ countKernel w ν m) τ2 (m * (∑ j, ν j * x j ^ 2) / ∑ t, w t) Prod.fst (fun q => volMean w (own q) - m) (fun q => ownVarMean w (own q))
    ∀ᶠ W in nhdsWithin 0 (Set.Ioi 0), e W < e 0 := by
  classical
  intro own e
  obtain ⟨a, b⟩ := sizes_moments hν hx h1
  have hne' : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have := (pull_near_pool (proportionalNoise_countKernel hw hν h1 hL hpos l1 l2 l3) hw hn hτ hm (sum_nonneg fun j _ => mul_nonneg (hν j) (sq_nonneg _)) rfl).1
    (skewBalance_pos hm (sum_pos (fun t _ => hw t) univ_nonempty) hτ (lt_of_le_of_ne a hne) b hG)
  have r : ∀ q, ratios (claimNoise w x m) m q = own q := fun q => funext fun t => ratios_claimNoise w x m q t
  simpa only [r] using this

/-- Claims of two sizes, `η` and `1/η`, with `Σνx = 1` and `Σνx² = φ₂` given: as `η` falls, nearly all of `φ₂, φ₃, φ₄` comes from the large size. -/
lemma exists_two_sizes {φ2 δ : ℝ} (hφ : 0 < φ2) (hδ : 0 < δ) :
    ∃ ν x : Fin 2 → ℝ, (∀ j, 0 ≤ ν j) ∧ (∀ j, 0 < x j) ∧ ∑ j, ν j * x j = 1 ∧ ∑ j, ν j * x j ^ 2 = φ2 ∧ 0 < ∑ j, ν j * x j ^ 3 ∧ (∑ j, ν j * x j ^ 3) ^ 2 ≤ φ2 * ∑ j, ν j * x j ^ 4 ∧
      (1 - δ) * (φ2 * ∑ j, ν j * x j ^ 4) ≤ (∑ j, ν j * x j ^ 3) ^ 2 ∧ φ2 ≤ δ * ∑ j, ν j * x j ^ 3 := by
  -- `g = ab`, with `a` the share of the cost in large claims
  set g : ℝ → ℝ := fun η => (φ2 - η) / (1 - η ^ 2) with hg
  have cg : ContinuousAt g 0 := by
    exact ContinuousAt.div (f := fun η : ℝ => φ2 - η) (g := fun η : ℝ => 1 - η ^ 2) (by fun_prop) (by fun_prop) (by norm_num)
  have g0 : g 0 = φ2 := by simp [hg]
  have e1 : ∀ᶠ η in nhds (0 : ℝ), (1 - δ) * (φ2 * ((1 - g η * η) * η ^ 5 + g η)) < ((1 - g η * η) * η ^ 3 + g η) ^ 2 := by
    refine ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_
    simp only [g0]; nlinarith [mul_pos hδ (mul_pos hφ hφ)]
  have e2 : ∀ᶠ η in nhds (0 : ℝ), φ2 * η < δ * ((1 - g η * η) * η ^ 3 + g η) := by
    refine ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_
    simp only [g0]; nlinarith [mul_pos hδ hφ]
  have e3 : ∀ᶠ η in nhds (0 : ℝ), g η * η < 1 := ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp)
  have e4 : ∀ᶠ η in nhds (0 : ℝ), η < min φ2 1 := eventually_lt_nhds (by positivity)
  obtain ⟨η, ⟨h1, h2, h3, h4⟩, h0⟩ := (((e1.and (e2.and (e3.and e4))).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin : ∀ᶠ η in nhdsWithin (0 : ℝ) (Set.Ioi 0), _).exists
  have h0 : 0 < η := h0
  obtain ⟨h5, h6⟩ := lt_min_iff.1 h4
  have k : 0 < 1 - η ^ 2 := by nlinarith
  have gp : 0 < g η := div_pos (by linarith) k
  have gk : g η * (1 - η ^ 2) = φ2 - η := div_mul_cancel₀ _ k.ne'
  generalize g η = G at *
  have s1 : ∀ n : ℕ, ∑ j, (![(1 - G * η) / η, G * η ^ 2] : Fin 2 → ℝ) j * (![η, 1 / η] : Fin 2 → ℝ) j ^ (n + 1) = (1 - G * η) * η ^ n + G * η / η ^ n := fun n => by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, div_pow, one_pow, pow_succ]; field_simp
  have t2 := s1 1; have t3 := s1 2; have t4 := s1 3
  have t1 := s1 0
  norm_num only [pow_one, pow_zero, zero_add, mul_one, div_one] at t1 t2 t3 t4
  have u2 : (1 - G * η) * η + G * η / η = φ2 := by rw [mul_div_assoc, div_self h0.ne']; linarith
  have u3 : (1 - G * η) * η ^ 2 + G * η / η ^ 2 = ((1 - G * η) * η ^ 3 + G) / η := by field_simp
  have u4 : (1 - G * η) * η ^ 3 + G * η / η ^ 3 = ((1 - G * η) * η ^ 5 + G) / η ^ 2 := by field_simp
  have l : 0 < 1 - G * η := by linarith
  refine ⟨![(1 - G * η) / η, G * η ^ 2], ![η, 1 / η], fun j => ?_, fun j => ?_, ?_, t2.trans u2, ?_, ?_, ?_, ?_⟩
  · fin_cases j <;> simp <;> positivity
  · fin_cases j <;> simp <;> positivity
  · rw [t1]; ring
  · rw [t3]; positivity
  · rw [t3, t4, ← u2]
    have : ((1 - G * η) * η + G * η / η) * ((1 - G * η) * η ^ 3 + G * η / η ^ 3) - ((1 - G * η) * η ^ 2 + G * η / η ^ 2) ^ 2 = (1 - G * η) * (G * η) * (η - 1 / η) ^ 2 := by field_simp; ring
    have : 0 ≤ (1 - G * η) * (G * η) * (η - 1 / η) ^ 2 := by positivity
    linarith
  · rw [t3, t4, u3, u4, div_pow, mul_div_assoc', mul_div_assoc']
    exact div_le_div_of_nonneg_right h1.le (by positivity)
  · rw [t3, u3, mul_div_assoc', le_div_iff₀ h0]; exact h2.le

/-- **Any fixed pull can beat an exactly right pool, with Poisson claim counts**: for every `W ∈ (0, 1]` (`W = 1`: the own variance alone), every level law with three moments and every noise size `φ₂` there are
claims of two sizes for which `W` has the lower error. Equal yearly volumes, two or more years. So the condition of `pull_beats_pool_of_large` can be met. -/
theorem exists_claims_pull_beats [DecidableEq ι] {μ : Measure ℝ} [IsProbabilityMeasure μ] {c m τ2 φ2 W : ℝ} (hc : 0 < c) (hn : 2 ≤ Fintype.card ι) (hL : MemLp id 3 μ) (hpos : ∀ᵐ θ ∂μ, 0 ≤ m + θ)
    (hm : 0 < m) (hτ : 0 < τ2) (hφ : 0 < φ2) (l1 : ∫ θ, θ ∂μ = 0) (l2 : ∫ θ, θ ^ 2 ∂μ = τ2) (hW0 : 0 < W) (hW1 : W ≤ 1) :
    ∃ ν x : Fin 2 → ℝ, (∀ j, 0 ≤ ν j) ∧ (∀ j, 0 < x j) ∧ ∑ j, ν j * x j = 1 ∧ ∑ j, ν j * x j ^ 2 = φ2 ∧
      let own := fun (q : ℝ × (ι → Fin 2 → ℕ)) t => (∑ j, x j * q.2 t j) / c
      let e := pullErr (μ ⊗ₘ countKernel (fun _ => c) ν m) τ2 (m * φ2 / ∑ _t : ι, c) Prod.fst (fun q => volMean (fun _ => c) (own q) - m) (fun q => ownVarMean (fun _ => c) (own q))
      e W < e 0 := by
  obtain ⟨δ, hδ, H⟩ := pull_beats_pool_of_large_const (ι := ι) hc hn hτ hm hφ hW0 hW1 (∫ θ, θ ^ 3 ∂μ)
  obtain ⟨ν, x, a1, a2, a3, a4, a5, a6, a7, a8⟩ := exists_two_sizes hφ hδ
  refine ⟨ν, x, a1, a2, a3, a4, ?_⟩
  have h := proportionalNoise_countKernel (ι := ι) (w := fun _ => c) (fun _ => hc) a1 a3 hL hpos l1 l2 rfl
  rw [a4] at h
  have := H h a5 a6 a7 a8
  have r : ∀ q : ℝ × (ι → Fin 2 → ℕ), ratios (claimNoise (fun _ => c) x m) m q = fun t => (∑ j, x j * q.2 t j) / c := fun q => funext fun t => ratios_claimNoise _ x m q t
  simpa only [r] using this

end Model

end Credibility.ShrinkPoisson
