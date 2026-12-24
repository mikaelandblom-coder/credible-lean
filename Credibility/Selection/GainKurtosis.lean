import Credibility.Selection.GainCertificate
import Credibility.HigherMoments.Cumulants
/-!
# A gain the data can show, with a kurtosis bound (Finding 173)

With a bound on the kurtosis of the own means and on the standard error of the noise estimate, the drop in the unbiased score minus a margin `m` of a few standard errors is a lower
bound for the mean gain (`gain_shown_kurt`) and, with a larger margin, for the gain in the one portfolio at hand (`realised_shown`). `average_shown` tests the other direction: less
weight on the reference, for instance credibility against the average. `m` is of order `√J` while the score's drop is of order `J`. Both bounds on the law are inputs:
`GainLimits.lean` shows that no data can supply them.
-/

open Finset MeasureTheory ProbabilityTheory Matrix

open Credibility.KPrice Credibility.Cumulants

namespace Credibility.GainShown

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {J q : Type*} [Fintype J] [DecidableEq J] {e : J → Ω → ℝ} {v K : ℝ}

omit [IsProbabilityMeasure P] in
/-- Two parts with root mean squares at most `a` and `b`: together at most `a + b`, whatever their dependence. -/
lemma integral_add_sq_le {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : ∫ ω, f ω ^ 2 ∂P ≤ a ^ 2) (h2 : ∫ ω, g ω ^ 2 ∂P ≤ b ^ 2) : ∫ ω, (f ω + g ω) ^ 2 ∂P ≤ (a + b) ^ 2 := by
  have i1 := hf.integrable_sq
  have i2 := hg.integrable_sq
  have i3 : Integrable (fun ω => f ω * g ω) P := hf.integrable_mul hg
  have e : ∀ t : ℝ, ∫ ω, (t * f ω + g ω) ^ 2 ∂P = (∫ ω, f ω ^ 2 ∂P) * (t * t) + (2 * ∫ ω, f ω * g ω ∂P) * t + ∫ ω, g ω ^ 2 ∂P := fun t => by
    have : ∀ ω, (t * f ω + g ω) ^ 2 = t * t * f ω ^ 2 + 2 * t * (f ω * g ω) + g ω ^ 2 := fun ω => by ring
    simp only [this]
    rw [integral_add (integrable_add₂ (i1.const_mul _) (i3.const_mul _)) i2, integral_add (i1.const_mul _) (i3.const_mul _), integral_const_mul, integral_const_mul]
    ring
  have d := discrim_le_zero fun t => (e t) ▸ integral_nonneg fun ω => sq_nonneg _
  have n1 : 0 ≤ ∫ ω, f ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  have n2 : 0 ≤ ∫ ω, g ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  have c : ∫ ω, f ω * g ω ∂P ≤ a * b := by
    refine le_of_sq_le_sq ?_ (mul_nonneg ha hb)
    rw [discrim] at d
    calc _ ≤ (∫ ω, f ω ^ 2 ∂P) * ∫ ω, g ω ^ 2 ∂P := by nlinarith
      _ ≤ a ^ 2 * b ^ 2 := mul_le_mul h1 h2 n2 (sq_nonneg a)
      _ = _ := by ring
  have := e 1
  simp only [one_mul, mul_one] at this
  rw [this]; nlinarith

/-! ### Noise in a quadratic statistic -/

/-- The noise of a quadratic form in independent terms: mean `v·tr A`, variance at most `Kv²‖A‖²`, `K` at least 2 and at least the kurtosis minus one. -/
lemma quad_noise (hm : ∀ j, Measurable (e j)) (hi : iIndepFun e P) (h4 : ∀ j, MemLp (e j) 4 P) (m0 : ∀ j, ∫ ω, e j ω ∂P = 0)
    (m2 : ∀ j, ∫ ω, e j ω ^ 2 ∂P = v) (m4 : ∀ j, ∫ ω, (e j ω ^ 2 - v) ^ 2 ∂P ≤ K * v ^ 2) (hK : 2 ≤ K) (A : Matrix J J ℝ) (hA : ∀ i j, A j i = A i j) :
    MemLp (fun ω => ∑ i, ∑ j, A i j * e i ω * e j ω - v * ∑ i, A i i) 2 P ∧ ∫ ω, (∑ i, ∑ j, A i j * e i ω * e j ω - v * ∑ i, A i i) ∂P = 0 ∧
      ∫ ω, (∑ i, ∑ j, A i j * e i ω * e j ω - v * ∑ i, A i i) ^ 2 ∂P ≤ K * v ^ 2 * ∑ i, ∑ j, A i j ^ 2 := by
  have L := memLp_quadForm h4 A
  have hv : ∀ s, ∫ ω, e s ω * e s ω ∂P = v := fun s => by simp only [← sq, m2]
  have mean : ∫ ω, ∑ i, ∑ j, A i j * e i ω * e j ω ∂P = v * ∑ i, A i i := by
    have := integral_quad_of_sources e hi hm h4 m0 (fun _ => v) hv (1 : Matrix J J ℝ) 0 A
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, Pi.zero_apply, zero_add, Matrix.transpose_one,
      Matrix.mul_one] at this
    rw [this, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp [Matrix.diagonal_apply, mul_comm]
  have hq : ∀ j, MemLp (fun ω => e j ω ^ 2) 2 P := fun j => by
    have := ENNReal.holderTriple_four_four_two
    have := (h4 j).mul (h4 j) (p := 4) (q := 4) (r := 2)
    exact (memLp_congr_ae (.of_forall fun x => by simp [pow_two])).1 this
  have e4 : ∀ s, ∫ ω, e s ω * e s ω * e s ω * e s ω ∂P ≤ (K + 1) * v ^ 2 := fun s => by
    have k := m4 s
    have : ∀ ω, (e s ω ^ 2 - v) ^ 2 = e s ω * e s ω * e s ω * e s ω - 2 * v * e s ω ^ 2 + v ^ 2 := fun ω => by ring
    simp only [this] at k
    have i4 : Integrable (fun ω => e s ω * e s ω * e s ω * e s ω) P := integrable_mul4 (h4 s) (h4 s) (h4 s) (h4 s)
    have i2 := ((hq s).integrable one_le_two).const_mul (2 * v)
    rw [integral_add (integrable_sub₂ i4 i2) (integrable_const _), integral_sub i4 i2, integral_const_mul, m2] at k
    simp at k; nlinarith
  refine ⟨L.sub (memLp_const _), ?_, ?_⟩
  · rw [integral_sub (L.integrable one_le_two) (integrable_const _), mean]; simp
  · have V := variance_quad_of_sources e hi hm h4 m0 (fun _ => v) (fun s => ∫ ω, e s ω * e s ω * e s ω ∂P)
      (fun s => ∫ ω, e s ω * e s ω * e s ω * e s ω ∂P - 3 * v ^ 2) hv (fun _ => rfl) (fun s => by ring) (1 : Matrix J J ℝ) 0 A hA
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, Pi.zero_apply, zero_add, Matrix.transpose_one,
      Matrix.mul_one, Matrix.mulVec_zero, dotProduct_zero, mul_zero, sum_const_zero, add_zero] at V
    rw [variance_eq_integral L.aestronglyMeasurable.aemeasurable, mean] at V
    rw [V]
    have t : trace (A * diagonal (fun _ => v) * A * diagonal fun _ => v) = v ^ 2 * ∑ i, ∑ j, A i j ^ 2 := by
      have h1 : (diagonal fun _ => v : Matrix J J ℝ) = v • 1 := by ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
      rw [h1]
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, trace_smul, trace_smul, trace]
      simp only [diag_apply, Matrix.mul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hA i j]; ring
    rw [t]
    have d : ∑ s, (∫ ω, e s ω * e s ω * e s ω * e s ω ∂P - 3 * v ^ 2) * A s s ^ 2 ≤ (K - 2) * v ^ 2 * ∑ i, ∑ j, A i j ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun s _ => ?_
      refine (mul_le_mul_of_nonneg_right (show _ ≤ (K - 2) * v ^ 2 by linarith [e4 s]) (sq_nonneg _)).trans ?_
      exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun j => A s j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ s))
        (mul_nonneg (by linarith) (sq_nonneg v))
    linarith

/-- The three sources of error of a statistic together: a quadratic form in the noise, a linear one, and the noise estimate `s` with relative standard error `r`,
in any dependence on the rest. -/
lemma noise_le (hm : ∀ j, Measurable (e j)) (hi : iIndepFun e P) (h4 : ∀ j, MemLp (e j) 4 P) (m0 : ∀ j, ∫ ω, e j ω ∂P = 0) (hv : 0 < v)
    (m2 : ∀ j, ∫ ω, e j ω ^ 2 ∂P = v) (m4 : ∀ j, ∫ ω, (e j ω ^ 2 - v) ^ 2 ∂P ≤ K * v ^ 2) (hK : 2 ≤ K) {s : Ω → ℝ} (hs : MemLp s 2 P)
    (s1 : ∫ ω, s ω ∂P = v) {r : ℝ} (hr : 0 ≤ r) (s2 : ∫ ω, (s ω - v) ^ 2 ∂P ≤ (r * v) ^ 2) {A : Matrix J J ℝ} (hA : ∀ i j, A j i = A i j)
    {b : J → ℝ} {l F β Λ : ℝ} (hF : ∑ i, ∑ j, A i j ^ 2 ≤ F) (hβ : 0 ≤ β) (hb : ∑ j, b j ^ 2 ≤ v * β ^ 2) (hl : |l| ≤ Λ) :
    MemLp (fun ω => (∑ i, ∑ j, A i j * e i ω * e j ω - v * ∑ i, A i i) + ∑ j, b j * e j ω + l * (s ω - v)) 2 P ∧
      ∫ ω, ((∑ i, ∑ j, A i j * e i ω * e j ω - v * ∑ i, A i i) + ∑ j, b j * e j ω + l * (s ω - v)) ∂P = 0 ∧
      ∫ ω, ((∑ i, ∑ j, A i j * e i ω * e j ω - v * ∑ i, A i i) + ∑ j, b j * e j ω + l * (s ω - v)) ^ 2 ∂P ≤ (v * (√(K * F) + β + Λ * r)) ^ 2 := by
  obtain ⟨q1, q2, q3⟩ := quad_noise hm hi h4 m0 m2 m4 hK A hA
  have h2 : ∀ j, MemLp (e j) 2 P := fun j => (h4 j).mono_exponent (by norm_num)
  have l1 : MemLp (fun ω => ∑ j, b j * e j ω) 2 P := memLp_finsetSum univ fun j _ => (h2 j).const_mul _
  have l2 : ∫ ω, ∑ j, b j * e j ω ∂P = 0 := by
    rw [integral_finsetSum _ fun j _ => ((h2 j).integrable one_le_two).const_mul _]; simp [integral_const_mul, m0]
  have l3 : ∫ ω, (∑ j, b j * e j ω) ^ 2 ∂P ≤ (v * β) ^ 2 := by
    have k : ∀ ω, (∑ i, b i * e i ω) ^ 2 = ∑ j, b j * ((∑ i, b i * e i ω) * e j ω) := fun ω => by
      rw [sq, mul_sum]; exact sum_congr rfl fun j _ => by ring
    simp only [k]
    rw [integral_finsetSum _ fun j _ => (integrable_mul₂ l1 (h2 j)).const_mul _]
    simp only [integral_const_mul, integral_lin_mul hi h2 m0 m2]
    calc ∑ j, b j * (b j * v) = v * ∑ j, b j ^ 2 := by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
      _ ≤ v * (v * β ^ 2) := mul_le_mul_of_nonneg_left hb hv.le
      _ = _ := by ring
  have t1 : MemLp (fun ω => l * (s ω - v)) 2 P := (hs.sub (memLp_const v)).const_mul l
  have t2 : ∫ ω, l * (s ω - v) ∂P = 0 := by
    rw [integral_const_mul, integral_sub (hs.integrable one_le_two) (integrable_const _), s1]; simp
  have Λ0 : 0 ≤ Λ := (abs_nonneg l).trans hl
  have t3 : ∫ ω, (l * (s ω - v)) ^ 2 ∂P ≤ (v * (Λ * r)) ^ 2 := by
    simp only [mul_pow]
    rw [integral_const_mul]
    have : l ^ 2 ≤ Λ ^ 2 := sq_le_sq' (abs_le.1 hl).1 (abs_le.1 hl).2
    calc _ ≤ Λ ^ 2 * (r * v) ^ 2 := mul_le_mul this s2 (integral_nonneg fun ω => sq_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  have F0 : 0 ≤ F := (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _).trans hF
  have q3' : ∫ ω, (∑ i, ∑ j, A i j * e i ω * e j ω - v * ∑ i, A i i) ^ 2 ∂P ≤ (v * √(K * F)) ^ 2 := by
    refine q3.trans ?_
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (by linarith) F0)]
    calc _ ≤ K * v ^ 2 * F := mul_le_mul_of_nonneg_left hF (mul_nonneg (by linarith) (sq_nonneg v))
      _ = _ := by ring
  refine ⟨(q1.add l1).add t1, ?_, ?_⟩
  · rw [integral_add (integrable_add₂ (q1.integrable one_le_two) (l1.integrable one_le_two)) (t1.integrable one_le_two),
      integral_add (q1.integrable one_le_two) (l1.integrable one_le_two), q2, l2, t2]; simp
  · have k1 := integral_add_sq_le q1 l1 (by positivity) (by positivity) q3' l3
    have k2 := integral_add_sq_le (q1.add l1) t1 (by positivity) (by positivity) k1 t3
    refine k2.trans (le_of_eq ?_); ring

/-! ### The seen squared adjustments and their noise -/

variable [Fintype q] [DecidableEq q] {u : q → J → ℝ}

/-- Weights at most doubled by symmetry, never more: `Σ (gᵢ² + gⱼ²)/2 · Pᵢⱼ² ≤ Σ gᵢ²`. -/
lemma sum_proj_le (hu : ∀ k l, ∑ j, u k j * u l j = if k = l then 1 else 0) (g : J → ℝ) :
    ∑ i, ∑ j, (g i ^ 2 + g j ^ 2) / 2 * proj u i j ^ 2 ≤ ∑ i, g i ^ 2 := by
  have h1 : ∑ i, ∑ j, g i ^ 2 * proj u i j ^ 2 ≤ ∑ i, g i ^ 2 := by
    refine sum_le_sum fun i _ => ?_
    rw [← mul_sum, sum_proj_sq hu]
    exact mul_le_of_le_one_right (sq_nonneg _) (by linarith [sum_nonneg fun l (_ : l ∈ univ) => sq_nonneg (u l i)])
  have h2 : ∑ i, ∑ j, g j ^ 2 * proj u i j ^ 2 = ∑ i, ∑ j, g i ^ 2 * proj u i j ^ 2 := by
    rw [sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [proj_comm]
  have h3 : ∑ i, ∑ j, (g i ^ 2 + g j ^ 2) / 2 * proj u i j ^ 2 = (∑ i, ∑ j, g i ^ 2 * proj u i j ^ 2 + ∑ i, ∑ j, g j ^ 2 * proj u i j ^ 2) / 2 := by
    rw [← sum_add_distrib, sum_div]; refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib, sum_div]; exact sum_congr rfl fun j _ => by ring
  rw [h3, h2]; linarith

omit [DecidableEq q] in
/-- What the noise does to the seen squared adjustments: a quadratic form plus a linear one. -/
lemma sum_mul_sq (g a b : J → ℝ) :
    ∑ j, g j * (a j + rest u b j) ^ 2 = ∑ j, g j * a j ^ 2 + ∑ j, (2 * rest u (fun i => g i * a i) j) * b j
      + ∑ i, ∑ j, (∑ l, g l * proj u l i * proj u l j) * b i * b j := by
  have k1 : ∑ i, ∑ j, (∑ l, g l * proj u l i * proj u l j) * b i * b j = ∑ l, g l * rest u b l ^ 2 := by
    simp only [rest_eq, sq, mul_sum, sum_mul]
    rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
    exact sum_congr rfl fun l _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have k2 := sum_mul_rest (u := u) (fun j => g j * a j) b
  have k3 : ∑ j, (2 * rest u (fun i => g i * a i) j) * b j = 2 * ∑ j, g j * a j * rest u b j := by rw [k2, mul_sum]; exact sum_congr rfl fun j _ => by ring
  rw [k1, k3, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

/-- The quadratic form's size: at most `Σg²`. -/
lemma sum_sq_form_le (hu : ∀ k l, ∑ j, u k j * u l j = if k = l then 1 else 0) (g : J → ℝ) :
    ∑ i, ∑ j, (∑ l, g l * proj u l i * proj u l j) ^ 2 ≤ ∑ l, g l ^ 2 := by
  -- the squared entries sum to `Σ g l g m proj(l,m)²`
  have k1 : ∑ i, ∑ j, (∑ l, g l * proj u l i * proj u l j) ^ 2 = ∑ l, ∑ m, g l * g m * proj u l m ^ 2 := by
    have : ∀ i j, (∑ l, g l * proj u l i * proj u l j) ^ 2 = ∑ l, ∑ m, g l * g m * ((proj u l i * proj u i m) * (proj u l j * proj u j m)) := fun i j => by
      rw [sq, sum_mul_sum]
      exact sum_congr rfl fun l _ => sum_congr rfl fun m _ => by rw [proj_comm (u := u) i m, proj_comm (u := u) j m]; ring
    simp only [this]
    calc _ = ∑ l, ∑ m, ∑ i, ∑ j, g l * g m * ((proj u l i * proj u i m) * (proj u l j * proj u j m)) := by
          rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
          refine sum_congr rfl fun l _ => ?_
          rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
      _ = _ := sum_congr rfl fun l _ => sum_congr rfl fun m _ => by
          simp only [← mul_sum, ← sum_mul, proj_mul hu]; ring
  rw [k1]
  calc ∑ l, ∑ m, g l * g m * proj u l m ^ 2 ≤ ∑ l, ∑ m, (g l ^ 2 / 2 * proj u l m ^ 2 + g m ^ 2 / 2 * proj u l m ^ 2) :=
        sum_le_sum fun l _ => sum_le_sum fun m _ => by nlinarith [mul_nonneg (sq_nonneg (g l - g m)) (sq_nonneg (proj u l m))]
    _ = ∑ l, g l ^ 2 * ∑ m, proj u l m ^ 2 := by
        simp only [sum_add_distrib]
        rw [sum_comm (f := fun l m => g m ^ 2 / 2 * proj u l m ^ 2), ← sum_add_distrib]
        refine sum_congr rfl fun l _ => ?_
        rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun m _ => by rw [proj_comm (u := u) m l]; ring
    _ ≤ _ := sum_le_sum fun l _ => by
        rw [sum_proj_sq hu]
        exact mul_le_of_le_one_right (sq_nonneg _) (by linarith [sum_nonneg fun k (_ : k ∈ univ) => sq_nonneg (u k l)])

/-- What the kurtosis version assumes: independent cohorts with one noise variance `v` in own-noise units, `K ≥ 2` at least the kurtosis minus one, and an unbiased estimate
`s ≥ 0` of `v` with relative standard error at most `r`, in any dependence on the cohorts' noise. -/
structure Noise (P : Measure Ω) (e : J → Ω → ℝ) (s : Ω → ℝ) (v K r : ℝ) : Prop where
  meas : ∀ j, Measurable (e j)
  indep : iIndepFun e P
  mem : ∀ j, MemLp (e j) 4 P
  mean : ∀ j, ∫ ω, e j ω ∂P = 0
  pos : 0 < v
  var : ∀ j, ∫ ω, e j ω ^ 2 ∂P = v
  kurt : ∀ j, ∫ ω, (e j ω ^ 2 - v) ^ 2 ∂P ≤ K * v ^ 2
  two_le : 2 ≤ K
  s_mem : MemLp s 2 P
  s_nonneg : ∀ ω, 0 ≤ s ω
  s_mean : ∫ ω, s ω ∂P = v
  r_nonneg : 0 ≤ r
  s_var : ∫ ω, (s ω - v) ^ 2 ∂P ≤ (r * v) ^ 2

variable {s : Ω → ℝ} {r t : ℝ}

/-- The three sources of error together exceed `t` standard errors with probability at most `1/(1 + t²)`. -/
lemma Noise.tail (H : Noise P e s v K r) {A : Matrix J J ℝ} (hA : ∀ i j, A j i = A i j) {b : J → ℝ} {l F β Λ : ℝ} (hF : ∑ i, ∑ j, A i j ^ 2 ≤ F) (hβ : 0 ≤ β)
    (hb : ∑ j, b j ^ 2 ≤ v * β ^ 2) (hl : |l| ≤ Λ) (ht : 0 < t) {τ : ℝ} (hτ : t * (√(K * F) + β + Λ * r) * v ≤ τ) :
    P.real {ω | τ < (∑ i, ∑ j, A i j * e i ω * e j ω - v * ∑ i, A i i) + ∑ j, b j * e j ω + l * (s ω - v)} ≤ 1 / (1 + t ^ 2) := by
  obtain ⟨h1, h2, h3⟩ := noise_le H.meas H.indep H.mem H.mean H.pos H.var H.kurt H.two_le H.s_mem H.s_mean H.r_nonneg H.s_var hA hF hβ hb hl
  have := H.pos.le
  have := H.r_nonneg
  have := (abs_nonneg l).trans hl
  exact cantelli h1 h2 (by positivity) ht h3 (by linarith)

/-- The seen squared adjustments around their mean, as noise. -/
lemma adj_eq (hu : ∀ k l, ∑ j, u k j * u l j = if k = l then 1 else 0) (g a b : J → ℝ) (v : ℝ) :
    ∑ j, g j * (a j + rest u b j) ^ 2 = ∑ j, g j * a j ^ 2 + v * ∑ j, g j * (1 - ∑ l, u l j ^ 2) + ∑ j, (2 * rest u (fun i => g i * a i) j) * b j
      + (∑ i, ∑ j, (∑ l, g l * proj u l i * proj u l j) * b i * b j - v * ∑ i, ∑ l, g l * proj u l i * proj u l i) := by
  have : ∑ i, ∑ l, g l * proj u l i * proj u l i = ∑ l, g l * (1 - ∑ k, u k l ^ 2) := by
    rw [sum_comm]; refine sum_congr rfl fun l _ => ?_
    rw [← sum_proj_sq hu, mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [sum_mul_sq, this]; ring

omit [DecidableEq J] in
lemma lin_le (hu : ∀ k l, ∑ j, u k j * u l j = if k = l then 1 else 0) {g : J → ℝ} {γ : ℝ} (g0 : ∀ j, 0 ≤ g j) (gγ : ∀ j, g j ≤ γ ^ 2) (a : J → ℝ) (σ : ℝ) (hσ : σ ^ 2 = 1) :
    ∑ j, (σ * (2 * rest u (fun i => g i * a i) j)) ^ 2 ≤ 4 * γ ^ 2 * ∑ j, g j * a j ^ 2 := by
  simp only [mul_pow, hσ, one_mul, ← mul_sum]
  have : ∑ j, rest u (fun i => g i * a i) j ^ 2 ≤ γ ^ 2 * ∑ j, g j * a j ^ 2 := by
    refine (sum_rest_sq_le hu _).trans ?_
    rw [mul_sum]
    exact sum_le_sum fun j _ => by nlinarith [mul_le_mul_of_nonneg_right (gγ j) (mul_nonneg (g0 j) (sq_nonneg (a j)))]
  linarith

omit [IsProbabilityMeasure P] in
lemma never_le {p : Ω → Prop} (h : ∀ ω, ¬ p ω) : P.real {ω | p ω} ≤ 1 / (1 + t ^ 2) := by
  have : {ω | p ω} = ∅ := Set.eq_empty_of_forall_notMem h
  rw [this, measureReal_empty]; positivity

section Kurtosis
variable (hu : ∀ k l, ∑ j, u k j * u l j = if k = l then 1 else 0) (H : Noise P e s v K r) {c d : J → ℝ} {γ m C S : ℝ}
include hu H

/-- When the levels make the change a loss, the statistic says yes with probability at most `1/(1 + t²)`. -/
lemma yes_le (d0 : ∀ j, 0 ≤ d j) (dc : ∀ j, d j ≤ c j) (hγ : 0 ≤ γ) (cγ : ∀ j, c j ^ 2 - d j ^ 2 ≤ γ ^ 2) (a : J → ℝ) (ht : 0 < t)
    (hC : C = ∑ j, (c j - d j) * (1 - ∑ l, u l j ^ 2)) (hS : S = ∑ j, ((2 * c j - c j ^ 2) - (2 * d j - d j ^ 2)) * (1 - ∑ l, u l j ^ 2)) (S0 : 0 ≤ S)
    (hCS : t * γ ≤ √S ∨ C ≤ S) (hm : t * (√(K * ∑ j, (c j ^ 2 - d j ^ 2) ^ 2) + 2 * γ * √S + 2 * C * r) ≤ m) (hB : v * S < ∑ j, (c j ^ 2 - d j ^ 2) * a j ^ 2) :
    P.real {ω | 0 < (2 * C - m) * s ω - ∑ j, (c j ^ 2 - d j ^ 2) * (a j + rest u (fun i => e i ω) j) ^ 2} ≤ 1 / (1 + t ^ 2) := by
  have g0 : ∀ j, 0 ≤ c j ^ 2 - d j ^ 2 := fun j => sub_nonneg.2 (pow_le_pow_left₀ (d0 j) (dc j) 2)
  have C0 : 0 ≤ C := by rw [hC]; exact sum_nonneg fun j _ => mul_nonneg (sub_nonneg.2 (dc j)) (by linarith [lev_le_one hu j])
  have v0 := H.pos
  have r0 := H.r_nonneg
  have m0 : 0 ≤ m := le_trans (by positivity) hm
  rcases le_or_gt (2 * C) m with h | h
  · have : {ω | 0 < (2 * C - m) * s ω - ∑ j, (c j ^ 2 - d j ^ 2) * (a j + rest u (fun i => e i ω) j) ^ 2} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have := mul_nonneg (sub_nonneg.2 h) (H.s_nonneg ω)
      linarith [sum_nonneg fun j (_ : j ∈ univ) => mul_nonneg (g0 j) (sq_nonneg (a j + rest u (fun i => e i ω) j))]
    rw [this, measureReal_empty]; positivity
  have hS' : t * γ ≤ √S := by
    rcases hCS with h' | h'
    · exact h'
    have q := Real.mul_self_sqrt S0
    have n := Real.sqrt_nonneg S
    have k1 : 0 ≤ t * √(K * ∑ j, (c j ^ 2 - d j ^ 2) ^ 2) := by positivity
    have k2 : 0 ≤ t * (2 * C * r) := by positivity
    by_contra! hc
    nlinarith [mul_le_mul_of_nonneg_right hc.le n]
  set B := ∑ j, (c j ^ 2 - d j ^ 2) * a j ^ 2
  set T := √(B / v) with hT
  have B0 : 0 ≤ B := (by positivity : 0 ≤ v * S).trans hB.le
  have T2 : v * T ^ 2 = B := by rw [hT, Real.sq_sqrt (div_nonneg B0 v0.le)]; field_simp
  have ST : √S ≤ T := Real.sqrt_le_sqrt (by rw [le_div_iff₀ v0]; linarith)
  have S2 := Real.sq_sqrt S0
  have T0 : 0 ≤ T := Real.sqrt_nonneg _
  refine le_trans (measureReal_mono ?_) (H.tail (A := fun i j => -∑ l, (c l ^ 2 - d l ^ 2) * proj u l i * proj u l j) (F := ∑ j, (c j ^ 2 - d j ^ 2) ^ 2) (β := 2 * γ * T)
    (b := fun j => -1 * (2 * rest u (fun i => (c i ^ 2 - d i ^ 2) * a i) j)) (l := 2 * C - m) (Λ := 2 * C) (τ := m * v + B - v * S)
    (fun i j => by congr 1; exact sum_congr rfl fun l _ => by ring) ?_ (by positivity) ?_ (abs_le.2 ⟨by linarith, by linarith⟩) ht ?_)
  · intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [adj_eq hu _ a _ v] at hω
    simp only [neg_mul, one_mul, sum_neg_distrib, mul_neg]
    have : S = 2 * C - ∑ j, (c j ^ 2 - d j ^ 2) * (1 - ∑ l, u l j ^ 2) := by
      rw [hS, hC, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
    rw [this]
    linarith
  · simp only [neg_sq]; exact sum_sq_form_le hu _
  · refine (lin_le hu g0 cγ a (-1) (by norm_num)).trans (le_of_eq ?_)
    change 4 * γ ^ 2 * B = _; rw [← T2]; ring
  · have k : t * (√(K * ∑ j, (c j ^ 2 - d j ^ 2) ^ 2) + 2 * γ * T + 2 * C * r) ≤ m + (T ^ 2 - S) := by
      nlinarith [mul_nonneg (sub_nonneg.2 ST) (show 0 ≤ T + √S - 2 * (t * γ) by linarith)]
    calc _ ≤ (m + (T ^ 2 - S)) * v := mul_le_mul_of_nonneg_right k v0.le
      _ = _ := by rw [← T2]; ring

/-- **The mean gain with a kurtosis bound.** `L = (2C − m)s − Σ(c² − d²)x²` is the drop in the unbiased score minus `m` noise estimates. -/
theorem gain_shown_kurt (d0 : ∀ j, 0 ≤ d j) (dc : ∀ j, d j ≤ c j) (hγ : 0 ≤ γ) (cγ : ∀ j, c j ^ 2 - d j ^ 2 ≤ γ ^ 2) (a : J → ℝ) (ht : 0 < t)
    (hC : C = ∑ j, (c j - d j) * (1 - ∑ l, u l j ^ 2)) (hS : S = ∑ j, ((2 * c j - c j ^ 2) - (2 * d j - d j ^ 2)) * (1 - ∑ l, u l j ^ 2)) (S0 : 0 ≤ S)
    (hCS : t * γ ≤ √S ∨ C ≤ S) (hm : t * (√(K * ∑ j, (c j ^ 2 - d j ^ 2) ^ 2) + 2 * γ * √S + 2 * C * r) ≤ m) {L : Ω → ℝ}
    (hL : ∀ ω, L ω = (2 * C - m) * s ω - ∑ j, (c j ^ 2 - d j ^ 2) * (a j + rest u (fun i => e i ω) j) ^ 2) :
    P.real {ω | 0 < L ω ∧ gain c d a (fun j => ∑ l, u l j ^ 2) v < L ω} ≤ 1 / (1 + t ^ 2) := by
  simp only [hL]
  rcases lt_or_ge (v * S) (∑ j, (c j ^ 2 - d j ^ 2) * a j ^ 2) with hB | hB
  · refine le_trans (measureReal_mono fun ω hω => ?_) (yes_le hu H d0 dc hγ cγ a ht hC hS S0 hCS hm hB)
    exact (Set.mem_ofPred_eq ▸ hω).1
  have g0 : ∀ j, 0 ≤ c j ^ 2 - d j ^ 2 := fun j => sub_nonneg.2 (pow_le_pow_left₀ (d0 j) (dc j) 2)
  have C0 : 0 ≤ C := by rw [hC]; exact sum_nonneg fun j _ => mul_nonneg (sub_nonneg.2 (dc j)) (by linarith [lev_le_one hu j])
  have v0 := H.pos
  have r0 := H.r_nonneg
  have m0 : 0 ≤ m := le_trans (by positivity) hm
  rcases le_or_gt (2 * C) m with h | h
  · refine never_le fun ω ⟨h1, _⟩ => ?_
    have := mul_nonneg (sub_nonneg.2 h) (H.s_nonneg ω)
    linarith [sum_nonneg fun j (_ : j ∈ univ) => mul_nonneg (g0 j) (sq_nonneg (a j + rest u (fun i => e i ω) j))]
  refine le_trans (measureReal_mono ?_) (H.tail (A := fun i j => -∑ l, (c l ^ 2 - d l ^ 2) * proj u l i * proj u l j) (F := ∑ j, (c j ^ 2 - d j ^ 2) ^ 2) (β := 2 * γ * √S)
    (b := fun j => -1 * (2 * rest u (fun i => (c i ^ 2 - d i ^ 2) * a i) j)) (l := 2 * C - m) (Λ := 2 * C) (τ := m * v)
    (fun i j => by congr 1; exact sum_congr rfl fun l _ => by ring) ?_ (by positivity) ?_ (abs_le.2 ⟨by linarith, by linarith⟩) ht
    (mul_le_mul_of_nonneg_right hm v0.le))
  · intro ω hω
    simp only [Set.mem_ofPred_eq, gain, ← hS] at hω ⊢
    have h2 := hω.2
    rw [adj_eq hu _ a _ v] at h2
    simp only [neg_mul, one_mul, sum_neg_distrib, mul_neg]
    have : S = 2 * C - ∑ j, (c j ^ 2 - d j ^ 2) * (1 - ∑ l, u l j ^ 2) := by
      rw [hS, hC, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
    rw [this] at h2
    linarith
  · simp only [neg_sq]; exact sum_sq_form_le hu _
  · refine (lin_le hu g0 cγ a (-1) (by norm_num)).trans ?_
    rw [mul_pow, Real.sq_sqrt S0]
    nlinarith [mul_le_mul_of_nonneg_left hB (show 0 ≤ 4 * γ ^ 2 by positivity)]

/-- **The gain in the one portfolio at hand, with a kurtosis bound.** The same statistic with a larger margin `m` bounds the realised difference of the two total squared errors,
not only its mean. -/
theorem realised_shown (d0 : ∀ j, 0 ≤ d j) (dc : ∀ j, d j ≤ c j) (c1 : ∀ j, c j ≤ 1) (a : J → ℝ) (ht : 0 < t)
    (hC : C = ∑ j, (c j - d j) * (1 - ∑ l, u l j ^ 2)) (hS : S = ∑ j, ((2 * c j - c j ^ 2) - (2 * d j - d j ^ 2)) * (1 - ∑ l, u l j ^ 2)) (S0 : 0 ≤ S)
    (hCS : t ≤ √S ∨ C ≤ S) (hm : t * (√(K * (4 * ∑ j, (c j - d j) ^ 2)) + 2 * √S + 2 * C * r) ≤ m) {L : Ω → ℝ}
    (hL : ∀ ω, L ω = (2 * C - m) * s ω - ∑ j, (c j ^ 2 - d j ^ 2) * (a j + rest u (fun i => e i ω) j) ^ 2) :
    P.real {ω | 0 < L ω ∧ err d (fun j => e j ω) (fun j => a j + rest u (fun i => e i ω) j) - err c (fun j => e j ω) (fun j => a j + rest u (fun i => e i ω) j) < L ω}
      ≤ 1 / (1 + t ^ 2) := by
  simp only [hL]
  have c0 : ∀ j, 0 ≤ c j := fun j => (d0 j).trans (dc j)
  have g0 : ∀ j, 0 ≤ c j ^ 2 - d j ^ 2 := fun j => sub_nonneg.2 (pow_le_pow_left₀ (d0 j) (dc j) 2)
  have C0 : 0 ≤ C := by rw [hC]; exact sum_nonneg fun j _ => mul_nonneg (sub_nonneg.2 (dc j)) (by linarith [lev_le_one hu j])
  have v0 := H.pos
  have r0 := H.r_nonneg
  have K0 : 0 ≤ K := by linarith [H.two_le]
  have m0 : 0 ≤ m := le_trans (by positivity) hm
  rcases lt_or_ge (v * S) (∑ j, (c j ^ 2 - d j ^ 2) * a j ^ 2) with hB | hB
  · refine le_trans (measureReal_mono fun ω hω => ?_) (yes_le hu H d0 dc (γ := 1) zero_le_one (fun j => ?_) a ht hC hS S0 (by simpa using hCS) (le_trans ?_ hm) hB)
    · exact (Set.mem_ofPred_eq ▸ hω).1
    · nlinarith [c0 j, c1 j, sq_nonneg (d j)]
    · have : √(K * ∑ j, (c j ^ 2 - d j ^ 2) ^ 2) ≤ √(K * (4 * ∑ j, (c j - d j) ^ 2)) := by
        refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ K0)
        rw [mul_sum]
        refine sum_le_sum fun j _ => ?_
        have h1 : 0 ≤ c j + d j := add_nonneg (c0 j) (d0 j)
        have h2 : (c j + d j) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ h1 (by linarith [c1 j, dc j]) 2
        calc _ = (c j + d j) ^ 2 * (c j - d j) ^ 2 := by ring
          _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg (c j - d j))]
      refine mul_le_mul_of_nonneg_left ?_ ht.le
      linarith
  rcases le_or_gt (2 * C) m with h | h
  · refine never_le fun ω ⟨h1, _⟩ => ?_
    have := mul_nonneg (sub_nonneg.2 h) (H.s_nonneg ω)
    linarith [sum_nonneg fun j (_ : j ∈ univ) => mul_nonneg (g0 j) (sq_nonneg (a j + rest u (fun i => e i ω) j))]
  refine le_trans (measureReal_mono ?_) (H.tail (A := fun i j => -((c i - d i) + (c j - d j)) * proj u i j) (F := 4 * ∑ j, (c j - d j) ^ 2) (β := 2 * √S)
    (b := fun j => -(2 * ((c j - d j) * a j))) (l := 2 * C - m) (Λ := 2 * C) (τ := m * v)
    (fun i j => by rw [proj_comm (u := u) i j]; ring) ?_ (by positivity) ?_ (abs_le.2 ⟨by linarith, by linarith⟩) ht (mul_le_mul_of_nonneg_right hm v0.le))
  · intro ω hω
    simp only [Set.mem_ofPred_eq, err] at hω ⊢
    have h2 := hω.2
    set f : J → ℝ := fun j => c j - d j with hf
    set b : J → ℝ := fun j => e j ω with hb
    have k0 : ∑ j, (e j ω - d j * (a j + rest u b j)) ^ 2 - ∑ j, (e j ω - c j * (a j + rest u b j)) ^ 2
        = 2 * ∑ j, f j * a j * b j + 2 * ∑ j, f j * b j * rest u b j - ∑ j, (c j ^ 2 - d j ^ 2) * (a j + rest u b j) ^ 2 := by
      rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by simp only [hf, hb]; ring
    have k1 : ∑ i, ∑ j, -(f i + f j) * proj u i j * b i * b j = -(2 * ∑ j, f j * b j * rest u b j) := by
      have q1 : ∑ i, ∑ j, f i * proj u i j * b i * b j = ∑ j, f j * b j * rest u b j := by
        simp only [rest_eq, mul_sum]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      have q2 : ∑ i, ∑ j, f j * proj u i j * b i * b j = ∑ j, f j * b j * rest u b j := by
        rw [sum_comm, ← q1]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [proj_comm]; ring
      calc _ = -(∑ i, ∑ j, f i * proj u i j * b i * b j + ∑ i, ∑ j, f j * proj u i j * b i * b j) := by
            rw [← sum_add_distrib, ← sum_neg_distrib]; refine sum_congr rfl fun i _ => ?_
            rw [← sum_add_distrib, ← sum_neg_distrib]; exact sum_congr rfl fun j _ => by ring
        _ = _ := by rw [q1, q2]; ring
    have k2 : ∑ i, -(f i + f i) * proj u i i = -(2 * C) := by
      rw [hC, mul_sum, ← sum_neg_distrib]; exact sum_congr rfl fun i _ => by rw [proj_self]; ring
    have k3 : ∑ j, -(2 * (f j * a j)) * b j = -(2 * ∑ j, f j * a j * b j) := by rw [mul_sum, ← sum_neg_distrib]; exact sum_congr rfl fun i _ => by ring
    rw [k0] at h2
    rw [k1, k2, k3]
    linarith
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_proj_le hu fun j => c j - d j) (by norm_num : (0 : ℝ) ≤ 4))
    rw [mul_sum]; refine sum_le_sum fun i _ => ?_
    rw [mul_sum]; refine sum_le_sum fun j _ => ?_
    nlinarith [mul_nonneg (sq_nonneg ((c i - d i) - (c j - d j))) (sq_nonneg (proj u i j))]
  · rw [mul_pow, Real.sq_sqrt S0]
    refine le_trans (b := 4 * ∑ j, (c j ^ 2 - d j ^ 2) * a j ^ 2) ?_ (by linarith)
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    have : (c j - d j) ^ 2 ≤ c j ^ 2 - d j ^ 2 := by nlinarith [d0 j, dc j]
    nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg (a j))]

/-- **Less weight on the reference, for instance credibility against the average (`d = 1`).** The test says yes when the seen squared adjustments exceed `2C + m` noise estimates;
it does so with probability at most `1/(1 + t²)` when the change gives no gain in the mean. -/
theorem average_shown (c0 : ∀ j, 0 ≤ c j) (cd : ∀ j, c j ≤ d j) (hγ : 0 ≤ γ) (cγ : ∀ j, d j ^ 2 - c j ^ 2 ≤ γ ^ 2) (a : J → ℝ) (ht : 0 < t)
    (hC : C = ∑ j, (d j - c j) * (1 - ∑ l, u l j ^ 2)) (hS : S = ∑ j, ((2 * d j - d j ^ 2) - (2 * c j - c j ^ 2)) * (1 - ∑ l, u l j ^ 2)) (S0 : 0 ≤ S)
    (m0 : 0 ≤ m) (hm : t * (√(K * ∑ j, (d j ^ 2 - c j ^ 2) ^ 2) + 2 * γ * √S + (2 * C + m) * r) ≤ m) :
    P.real {ω | (2 * C + m) * s ω < ∑ j, (d j ^ 2 - c j ^ 2) * (a j + rest u (fun i => e i ω) j) ^ 2 ∧ gain c d a (fun j => ∑ l, u l j ^ 2) v ≤ 0}
      ≤ 1 / (1 + t ^ 2) := by
  have g0 : ∀ j, 0 ≤ d j ^ 2 - c j ^ 2 := fun j => sub_nonneg.2 (pow_le_pow_left₀ (c0 j) (cd j) 2)
  have C0 : 0 ≤ C := by rw [hC]; exact sum_nonneg fun j _ => mul_nonneg (sub_nonneg.2 (cd j)) (by linarith [lev_le_one hu j])
  have v0 := H.pos
  have eg : gain c d a (fun j => ∑ l, u l j ^ 2) v = ∑ j, (d j ^ 2 - c j ^ 2) * a j ^ 2 - v * S := by
    rw [gain, hS, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
  rcases lt_or_ge 0 (gain c d a (fun j => ∑ l, u l j ^ 2) v) with h | h
  · exact never_le fun ω hω => absurd hω.2 (not_le.2 h)
  refine le_trans (measureReal_mono ?_) (H.tail (A := fun i j => ∑ l, (d l ^ 2 - c l ^ 2) * proj u l i * proj u l j) (F := ∑ j, (d j ^ 2 - c j ^ 2) ^ 2) (β := 2 * γ * √S)
    (b := fun j => 1 * (2 * rest u (fun i => (d i ^ 2 - c i ^ 2) * a i) j)) (l := -(2 * C + m)) (Λ := 2 * C + m) (τ := m * v)
    (fun i j => sum_congr rfl fun l _ => by ring) (sum_sq_form_le hu _) (by positivity) ?_ (by rw [abs_neg, abs_of_nonneg (by positivity)]) ht
    (mul_le_mul_of_nonneg_right hm v0.le))
  · intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have h2 := hω.1
    rw [adj_eq hu _ a _ v] at h2
    rw [eg] at h
    simp only [one_mul]
    have : S = 2 * C - ∑ j, (d j ^ 2 - c j ^ 2) * (1 - ∑ l, u l j ^ 2) := by
      rw [hS, hC, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
    rw [this] at h
    linarith
  · refine (lin_le hu g0 cγ a 1 (by norm_num)).trans ?_
    rw [mul_pow, Real.sq_sqrt S0]
    rw [eg] at h
    nlinarith [mul_le_mul_of_nonneg_left (show _ ≤ v * S by linarith) (show 0 ≤ 4 * γ ^ 2 by positivity)]

end Kurtosis

end Credibility.GainShown
