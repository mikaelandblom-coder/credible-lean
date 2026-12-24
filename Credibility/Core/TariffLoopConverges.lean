import Credibility.Core.TariffLoopUnique
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The tariff loop is one GLM: at most one fixed point and convergence, any design, `1 ≤ p < 2` (Finding 160) [B]

The loop "GLM with offset, then credibility" of `Core/TariffLoopPower.lean` with Bühlmann–Straub's factor at a fixed
variance ratio `κ > 0`. Any tariff of full rank (crossed factors, continuous variables), entities with any
number of rows and free to change class.

Both steps of a round lower the same function, `joint`: the deviance of an ordinary Tweedie GLM with the entity
as a factor and **one extra row per entity: ratio 1, weight `κ`, no tariff part**. It is strictly convex in the
log parameters for `1 ≤ p < 2`. Hence:

* `loopFixedPow_unique`: at most one fixed point (Finding 151 (f) had one parameter per class, entities in one class);
* `tendsto_loop`: if there is a fixed point, the loop converges to it from any start;
* `tendsto_loop_oneWay`: with one parameter per class, each entity in one class and claims in every class, it always converges.

The start and the steps are assumed only to satisfy the equations of a round (`LoopStep`); that each GLM step has
a solution is not claimed. By hand, not in Lean: there is a fixed point iff no direction `d ≠ 0` of the tariff has `Xd ≤ 0`
with `y = 0` wherever `Xd < 0`. The speed is that of alternating minimization, slow where credibility is high.
Not covered: `κ` or an overall level re-estimated in each round, rows with weight zero.
-/

open Finset Matrix Filter Topology

namespace Credibility.TariffLoop

/-! ### One row -/

/-- A row's part of the score at log mean `η`: `(y − e^η)e^{(1−p)η}`. -/
noncomputable def rowScore (p y η : ℝ) : ℝ := (y - Real.exp η) * Real.exp ((1 - p) * η)

/-- Minus its antiderivative: half the Tweedie deviance up to a constant. -/
noncomputable def rowLoss (p y η : ℝ) : ℝ :=
  y * (if p = 1 then -η else Real.exp ((1 - p) * η) / (p - 1)) + Real.exp ((2 - p) * η) / (2 - p)

/-- What `rowLoss` lies above its tangent, at least. -/
noncomputable def rowGap (p s t : ℝ) : ℝ :=
  Real.exp ((2 - p) * s) / (2 - p) * (Real.exp ((2 - p) * (t - s)) - 1 - (2 - p) * (t - s))

lemma rowGap_nonneg {p : ℝ} (hp2 : p < 2) (s t : ℝ) : 0 ≤ rowGap p s t :=
  mul_nonneg (div_nonneg (Real.exp_pos _).le (by linarith))
    (by linarith [Real.add_one_le_exp ((2 - p) * (t - s))])

lemma rowGap_pos {p : ℝ} (hp2 : p < 2) {s t : ℝ} (h : s ≠ t) : 0 < rowGap p s t :=
  mul_pos (div_pos (Real.exp_pos _) (by linarith)) (by
    linarith [Real.add_one_lt_exp (mul_ne_zero (sub_ne_zero.2 hp2.ne') (sub_ne_zero.2 h.symm))])

/-- `rowGap` grows at least linearly. -/
lemma abs_le_rowGap {p : ℝ} (hp2 : p < 2) (s t : ℝ) :
    Real.exp ((2 - p) * s) / 2 * |t - s| ≤ rowGap p s t + Real.exp ((2 - p) * s) / (2 - p) := by
  have hc : 0 < 2 - p := by linarith
  have key : ∀ x : ℝ, |x| / 2 ≤ Real.exp x - 1 - x + 1 := fun x => by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
      nlinarith [Real.quadratic_le_exp_of_nonneg h, sq_nonneg (x - 1)]
    · rw [abs_of_nonpos h]; linarith [Real.exp_pos x]
  have h := mul_le_mul_of_nonneg_left (key ((2 - p) * (t - s)))
    (div_pos (Real.exp_pos ((2 - p) * s)) hc).le
  rw [abs_mul, abs_of_pos hc] at h
  have e : Real.exp ((2 - p) * s) / (2 - p) * ((2 - p) * |t - s| / 2)
      = Real.exp ((2 - p) * s) / 2 * |t - s| := by field_simp
  rw [e] at h
  rw [rowGap]; linarith

/-- **The tangent inequality of a row**, `1 ≤ p < 2`, `y ≥ 0`. -/
lemma rowLoss_ge {p y : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2) (hy : 0 ≤ y) (s t : ℝ) :
    rowLoss p y s - rowScore p y s * (t - s) + rowGap p s t ≤ rowLoss p y t := by
  have hc : 0 < 2 - p := by linarith
  have e2 : Real.exp ((2 - p) * t) = Real.exp ((2 - p) * s) * Real.exp ((2 - p) * (t - s)) := by
    rw [← Real.exp_add]; ring_nf
  have e3 : Real.exp s * Real.exp ((1 - p) * s) = Real.exp ((2 - p) * s) := by
    rw [← Real.exp_add]; ring_nf
  have hA : (if p = 1 then -s else Real.exp ((1 - p) * s) / (p - 1)) - Real.exp ((1 - p) * s) * (t - s)
      ≤ if p = 1 then -t else Real.exp ((1 - p) * t) / (p - 1) := by
    by_cases h : p = 1
    · subst h; simp
    · have h1 : 0 < p - 1 := lt_of_le_of_ne (by linarith) (sub_ne_zero.2 h).symm
      rw [ite_eq_right h, ite_eq_right h]
      have e1 : Real.exp ((1 - p) * t) = Real.exp ((1 - p) * s) * Real.exp ((1 - p) * (t - s)) := by
        rw [← Real.exp_add]; ring_nf
      rw [e1, le_div_iff₀ h1, sub_mul, div_mul_cancel₀ _ h1.ne']
      nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((1 - p) * (t - s)))
        (Real.exp_pos ((1 - p) * s)).le]
  have hB : rowScore p y s = y * Real.exp ((1 - p) * s) - Real.exp ((2 - p) * s) := by
    rw [rowScore, sub_mul, e3]
  have hG : Real.exp ((2 - p) * t) / (2 - p) = Real.exp ((2 - p) * s) / (2 - p)
      + Real.exp ((2 - p) * s) * (t - s) + rowGap p s t := by
    rw [rowGap, e2]; field_simp; ring
  rw [rowLoss, rowLoss, hG, hB]
  nlinarith [mul_le_mul_of_nonneg_left hA hy]

lemma continuous_rowLoss {p : ℝ} (y : ℝ) : Continuous (rowLoss p y) := by
  unfold rowLoss; split_ifs <;> fun_prop

/-! ### The one GLM behind both steps -/

section Any

variable {n q J : Type*} [Fintype n] [Fintype q] [Fintype J] [DecidableEq J]

/-- Loss of the Tweedie GLM with tariff `β`, entity effects `u` (logs) and one extra row per entity (ratio 1,
weight `κ`). -/
noncomputable def joint (κ p : ℝ) (w y : n → ℝ) (g : n → J) (X : Matrix n q ℝ) (β : q → ℝ) (u : J → ℝ) : ℝ :=
  ∑ i, w i * rowLoss p (y i) ((X *ᵥ β) i + u (g i)) + κ * ∑ j, rowLoss p 1 (u j)

/-- The log of the credibility estimate of an entity's level at the tariff `β`. -/
noncomputable def logLevel (κ p : ℝ) (w y : n → ℝ) (g : n → J) (X : Matrix n q ℝ) (β : q → ℝ) (j : J) : ℝ :=
  Real.log ((κ + ∑ i with g i = j, w i * y i * Real.exp ((1 - p) * (X *ᵥ β) i))
    / (κ + ∑ i with g i = j, w i * Real.exp ((2 - p) * (X *ᵥ β) i)))

/-- One round of the loop: `β'` solves the GLM whose offset is the credibility estimate of the levels at `β`. -/
def LoopStep (κ p : ℝ) (w y : n → ℝ) (g : n → J) (X : Matrix n q ℝ) (β β' : q → ℝ) : Prop :=
  PowerFit p w (fun i => blend (credPow κ p w (rate X β) g (g i)) (ratio p w (rate X β) y g (g i))) y X β'

omit [Fintype J] in
lemma loopFixedPow_iff_step (κ p : ℝ) (w y : n → ℝ) (g : n → J) (X : Matrix n q ℝ) (β : q → ℝ) :
    LoopFixedPow p w y g (credPow κ p w (rate X β) g) X β ↔ LoopStep κ p w y g X β β := Iff.rfl

variable {κ p : ℝ} {w y : n → ℝ} {g : n → J} {X : Matrix n q ℝ}

/-- Moving from `(β, u)` to `(β', u')`: at least the first-order change plus the gaps. -/
lemma joint_ge (hκ : 0 < κ) (hp1 : 1 ≤ p) (hp2 : p < 2) (hw : ∀ i, 0 < w i) (hy : ∀ i, 0 ≤ y i)
    (β β' : q → ℝ) (u u' : J → ℝ) :
    joint κ p w y g X β u
        - ∑ a, (β' a - β a) * ∑ i, w i * rowScore p (y i) ((X *ᵥ β) i + u (g i)) * X i a
        - ∑ j, (u' j - u j) * (κ * rowScore p 1 (u j)
            + ∑ i with g i = j, w i * rowScore p (y i) ((X *ᵥ β) i + u (g i)))
        + (∑ i, w i * rowGap p ((X *ᵥ β) i + u (g i)) ((X *ᵥ β') i + u' (g i))
          + κ * ∑ j, rowGap p (u j) (u' j))
      ≤ joint κ p w y g X β' u' := by
  set s : n → ℝ := fun i => rowScore p (y i) ((X *ᵥ β) i + u (g i)) with hs
  have e1 : ∑ a, (β' a - β a) * ∑ i, w i * s i * X i a
      = ∑ i, w i * s i * ((X *ᵥ β') i - (X *ᵥ β) i) := by
    simp only [mulVec, dotProduct, mul_sum, ← sum_sub_distrib]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun a _ => by ring
  have e2 : ∑ j, (u' j - u j) * ∑ i with g i = j, w i * s i = ∑ i, w i * s i * (u' (g i) - u (g i)) := by
    rw [← sum_fiberwise univ g (fun i => w i * s i * (u' (g i) - u (g i)))]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]; ring
  have a1 : ∑ i, (w i * rowLoss p (y i) ((X *ᵥ β) i + u (g i))
        - w i * s i * ((X *ᵥ β') i - (X *ᵥ β) i) - w i * s i * (u' (g i) - u (g i))
        + w i * rowGap p ((X *ᵥ β) i + u (g i)) ((X *ᵥ β') i + u' (g i)))
      ≤ ∑ i, w i * rowLoss p (y i) ((X *ᵥ β') i + u' (g i)) := sum_le_sum fun i _ => by
    have := mul_le_mul_of_nonneg_left (rowLoss_ge hp1 hp2 (hy i) ((X *ᵥ β) i + u (g i))
      ((X *ᵥ β') i + u' (g i))) (hw i).le
    simp only [hs]
    linarith
  have a2 : ∑ j, (rowLoss p 1 (u j) - rowScore p 1 (u j) * (u' j - u j) + rowGap p (u j) (u' j))
      ≤ ∑ j, rowLoss p 1 (u' j) := sum_le_sum fun j _ => rowLoss_ge hp1 hp2 zero_le_one _ _
  have a3 := mul_le_mul_of_nonneg_left a2 hκ.le
  have e3 : ∑ j, (u' j - u j) * (κ * rowScore p 1 (u j)) = κ * ∑ j, rowScore p 1 (u j) * (u' j - u j) := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  simp only [mul_add (_ - _ : ℝ) (κ * _) _]
  simp only [sum_add_distrib, sum_sub_distrib, mul_add, mul_sub] at a1 a3 e1 e2 e3 ⊢
  simp only [joint]
  linarith

section Level

variable (hκ : 0 < κ) (hw : ∀ i, 0 < w i) (hy : ∀ i, 0 ≤ y i)
include hκ hw hy

omit [Fintype J] in
lemma level_pos (β : q → ℝ) (j : J) :
    0 < κ + ∑ i with g i = j, w i * y i * Real.exp ((1 - p) * (X *ᵥ β) i) ∧
      0 < κ + ∑ i with g i = j, w i * Real.exp ((2 - p) * (X *ᵥ β) i) :=
  ⟨add_pos_of_pos_of_nonneg hκ (sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (hw i).le (hy i)) (Real.exp_pos _).le),
    add_pos_of_pos_of_nonneg hκ (sum_nonneg fun i _ => mul_nonneg (hw i).le (Real.exp_pos _).le)⟩

omit [Fintype J] in
/-- `logLevel` is the log of the loop's credibility estimate. -/
lemma exp_logLevel (β : q → ℝ) (j : J) : Real.exp (logLevel κ p w y g X β j)
    = blend (credPow κ p w (rate X β) g j) (ratio p w (rate X β) y g j) := by
  obtain ⟨h1, h2⟩ := level_pos (p := p) (g := g) (X := X) hκ hw hy β j
  rw [logLevel, Real.exp_log (div_pos h1 h2)]
  have r : ∀ i (c : ℝ), rate X β i ^ c = Real.exp (c * (X *ᵥ β) i) := fun i c => by
    rw [rate, ← Real.exp_mul, mul_comm]
  have hV : vol p w (rate X β) g j = ∑ i with g i = j, w i * Real.exp ((2 - p) * (X *ᵥ β) i) :=
    sum_congr rfl fun i _ => by rw [r]
  have hVR : vol p w (rate X β) g j * ratio p w (rate X β) y g j
      = ∑ i with g i = j, w i * y i * Real.exp ((1 - p) * (X *ᵥ β) i) := by
    have := sum_entity (p := p) (fun i => (hw i).le) (rate_pos X β) g y j 0
    simp only [mul_zero, sub_zero] at this
    rw [← this]
    exact sum_congr rfl fun i _ => by rw [r]; ring
  rw [blend, credPow, ← hVR, ← hV]
  rw [← hV] at h2
  rw [add_comm κ (vol _ _ _ _ _)] at h2 ⊢
  field_simp
  ring

omit [Fintype J] in
/-- The credibility step solves the entity's score equation of `joint`. -/
lemma score_logLevel (β : q → ℝ) (j : J) :
    κ * rowScore p 1 (logLevel κ p w y g X β j) + ∑ i with g i = j,
      w i * rowScore p (y i) ((X *ᵥ β) i + logLevel κ p w y g X β (g i)) = 0 := by
  obtain ⟨h1, h2⟩ := level_pos (p := p) (g := g) (X := X) hκ hw hy β j
  set u := logLevel κ p w y g X β j with hu
  have hU : Real.exp u * (κ + ∑ i with g i = j, w i * Real.exp ((2 - p) * (X *ᵥ β) i))
      = κ + ∑ i with g i = j, w i * y i * Real.exp ((1 - p) * (X *ᵥ β) i) := by
    rw [hu, logLevel, Real.exp_log (div_pos h1 h2), div_mul_cancel₀ _ h2.ne']
  have e : ∑ i with g i = j, w i * rowScore p (y i) ((X *ᵥ β) i + logLevel κ p w y g X β (g i))
      = Real.exp ((1 - p) * u) * (∑ i with g i = j, w i * y i * Real.exp ((1 - p) * (X *ᵥ β) i)
        - Real.exp u * ∑ i with g i = j, w i * Real.exp ((2 - p) * (X *ᵥ β) i)) := by
    rw [mul_sum, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have e2 : Real.exp ((2 - p) * (X *ᵥ β) i)
        = Real.exp ((X *ᵥ β) i) * Real.exp ((1 - p) * (X *ᵥ β) i) := by
      rw [← Real.exp_add]; ring_nf
    rw [(mem_filter.1 hi).2, ← hu, rowScore, mul_add (1 - p), Real.exp_add, Real.exp_add, e2]
    ring
  rw [e, rowScore]
  linear_combination (-Real.exp ((1 - p) * u)) * hU

omit [Fintype J] in
/-- The GLM step solves the tariff's score equation of `joint`. -/
lemma loopStep_iff_score (β β' : q → ℝ) : LoopStep κ p w y g X β β' ↔
    ∀ a, ∑ i, w i * rowScore p (y i) ((X *ᵥ β') i + logLevel κ p w y g X β (g i)) * X i a = 0 := by
  refine forall_congr' fun a => ?_
  have : ∀ i, w i * (y i - rate X β' i * blend (credPow κ p w (rate X β) g (g i))
        (ratio p w (rate X β) y g (g i))) * (rate X β' i * blend (credPow κ p w (rate X β) g (g i))
        (ratio p w (rate X β) y g (g i))) ^ (1 - p) * X i a
      = w i * rowScore p (y i) ((X *ᵥ β') i + logLevel κ p w y g X β (g i)) * X i a := fun i => by
    rw [← exp_logLevel hκ hw hy, rate, ← Real.exp_add, ← Real.exp_mul, rowScore, mul_comm _ (1 - p)]
    ring
  simp only [this]

end Level

section Unique

variable (hκ : 0 < κ) (hp1 : 1 ≤ p) (hp2 : p < 2) (hw : ∀ i, 0 < w i) (hy : ∀ i, 0 ≤ y i)
include hκ hp1 hp2 hw hy

/-- At a fixed point `joint` is smallest, by at least the gaps. -/
lemma joint_ge_of_fixed {β : q → ℝ} (h : LoopStep κ p w y g X β β) (β' : q → ℝ) (u' : J → ℝ) :
    joint κ p w y g X β (logLevel κ p w y g X β)
        + (∑ i, w i * rowGap p ((X *ᵥ β) i + logLevel κ p w y g X β (g i)) ((X *ᵥ β') i + u' (g i))
          + κ * ∑ j, rowGap p (logLevel κ p w y g X β j) (u' j))
      ≤ joint κ p w y g X β' u' := by
  have h1 := joint_ge (g := g) (X := X) hκ hp1 hp2 hw hy β β' (logLevel κ p w y g X β) u'
  simp only [(loopStep_iff_score hκ hw hy β β).1 h, score_logLevel hκ hw hy, mul_zero, sum_const_zero,
    sub_zero] at h1
  exact h1

/-- The credibility step lowers `joint`. -/
lemma joint_logLevel_le (β : q → ℝ) (u' : J → ℝ) :
    joint κ p w y g X β (logLevel κ p w y g X β) ≤ joint κ p w y g X β u' := by
  have h1 := joint_ge (g := g) (X := X) hκ hp1 hp2 hw hy β β (logLevel κ p w y g X β) u'
  simp only [score_logLevel hκ hw hy, sub_self, zero_mul, mul_zero, sum_const_zero, sub_zero] at h1
  have h2 : 0 ≤ ∑ i, w i * rowGap p ((X *ᵥ β) i + logLevel κ p w y g X β (g i))
      ((X *ᵥ β) i + u' (g i)) := sum_nonneg fun i _ => mul_nonneg (hw i).le (rowGap_nonneg hp2 _ _)
  have h3 := mul_nonneg hκ.le (sum_nonneg fun j (_ : j ∈ univ) =>
    rowGap_nonneg hp2 (logLevel κ p w y g X β j) (u' j))
  linarith

/-- The GLM step lowers `joint`, by at least the gaps. -/
lemma joint_step_le {β β' : q → ℝ} (h : LoopStep κ p w y g X β β') (b : q → ℝ) :
    joint κ p w y g X β' (logLevel κ p w y g X β)
        + ∑ i, w i * rowGap p ((X *ᵥ β') i + logLevel κ p w y g X β (g i))
            ((X *ᵥ b) i + logLevel κ p w y g X β (g i))
      ≤ joint κ p w y g X b (logLevel κ p w y g X β) := by
  have h1 := joint_ge (g := g) (X := X) hκ hp1 hp2 hw hy β' b (logLevel κ p w y g X β)
    (logLevel κ p w y g X β)
  simp only [(loopStep_iff_score hκ hw hy β β').1 h, sub_self, zero_mul, mul_zero, sum_const_zero,
    sub_zero] at h1
  have h3 := mul_nonneg hκ.le (sum_nonneg fun j (_ : j ∈ univ) =>
    rowGap_nonneg hp2 (logLevel κ p w y g X β j) (logLevel κ p w y g X β j))
  linarith

/-- **At most one fixed point, any design of full rank, `1 ≤ p < 2`**, entities with any rows. -/
theorem loopFixedPow_unique (hX : Function.Injective X.mulVec) {β β' : q → ℝ}
    (h : LoopFixedPow p w y g (credPow κ p w (rate X β) g) X β)
    (h' : LoopFixedPow p w y g (credPow κ p w (rate X β') g) X β') : β = β' := by
  have a := joint_ge_of_fixed hκ hp1 hp2 hw hy h β' (logLevel κ p w y g X β')
  have b := joint_ge_of_fixed hκ hp1 hp2 hw hy h' β (logLevel κ p w y g X β)
  have pos : ∀ (β β' : q → ℝ) (u u' : J → ℝ), 0 ≤ ∑ i, w i * rowGap p ((X *ᵥ β) i + u (g i))
      ((X *ᵥ β') i + u' (g i)) ∧ 0 ≤ κ * ∑ j, rowGap p (u j) (u' j) := fun β β' u u' =>
    ⟨sum_nonneg fun i _ => mul_nonneg (hw i).le (rowGap_nonneg hp2 _ _),
      mul_nonneg hκ.le (sum_nonneg fun j _ => rowGap_nonneg hp2 _ _)⟩
  have p1 := pos β β' (logLevel κ p w y g X β) (logLevel κ p w y g X β')
  have p2 := pos β' β (logLevel κ p w y g X β') (logLevel κ p w y g X β)
  have z1 : ∑ i, w i * rowGap p ((X *ᵥ β) i + logLevel κ p w y g X β (g i))
      ((X *ᵥ β') i + logLevel κ p w y g X β' (g i)) = 0 := by linarith
  have z2 : ∑ j, rowGap p (logLevel κ p w y g X β j) (logLevel κ p w y g X β' j) = 0 := by
    have : κ * ∑ j, rowGap p (logLevel κ p w y g X β j) (logLevel κ p w y g X β' j) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hκ.ne'
  have hu : ∀ j, logLevel κ p w y g X β j = logLevel κ p w y g X β' j := fun j => by
    by_contra hne
    exact (rowGap_pos hp2 hne).ne'
      ((sum_eq_zero_iff_of_nonneg fun j _ => rowGap_nonneg hp2 _ _).1 z2 j (mem_univ j))
  refine hX (funext fun i => ?_)
  by_contra hne
  have := (sum_eq_zero_iff_of_nonneg fun i _ =>
    mul_nonneg (hw i).le (rowGap_nonneg hp2 _ _)).1 z1 i (mem_univ i)
  refine (mul_pos (hw i) (rowGap_pos hp2 ?_)).ne' this
  rw [hu]; exact fun h => hne (add_right_cancel h)

/-! ### Convergence -/

omit [Fintype J] hp1 hp2 in
lemma continuous_logLevel (j : J) : Continuous fun β : q → ℝ => logLevel κ p w y g X β j := by
  have hc : ∀ i, Continuous fun β : q → ℝ => (X *ᵥ β) i := fun i => by
    simp only [mulVec, dotProduct]; fun_prop
  unfold logLevel
  refine Continuous.log (Continuous.div ?_ ?_ fun β => (level_pos hκ hw hy β j).2.ne')
    fun β => (div_pos (level_pos hκ hw hy β j).1 (level_pos hκ hw hy β j).2).ne'
  · exact continuous_const.add (continuous_finsetSum _ fun i _ =>
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (hc i))))
  · exact continuous_const.add (continuous_finsetSum _ fun i _ =>
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (hc i))))

/-- Tariffs whose `joint` stays below a bound give bounded log rates. -/
lemma exists_bound_of_joint_le {b : q → ℝ} (hb : LoopStep κ p w y g X b b) {ι : Type*} (β : ι → q → ℝ)
    {V : ℝ} (hV : ∀ k, joint κ p w y g X (β k) (logLevel κ p w y g X (β k)) ≤ V) :
    ∃ R, ∀ k i, |(X *ᵥ β k) i - (X *ᵥ b) i| ≤ R := by
  set lv := logLevel κ p w y g X with hlv
  set D := V - joint κ p w y g X b (lv b) with hD
  have hk : ∀ k, (∑ i, w i * rowGap p ((X *ᵥ b) i + lv b (g i)) ((X *ᵥ β k) i + lv (β k) (g i))
      ≤ D) ∧ κ * ∑ j, rowGap p (lv b j) (lv (β k) j) ≤ D := fun k => by
    have h1 := joint_ge_of_fixed hκ hp1 hp2 hw hy hb (β k) (lv (β k))
    have h2 : 0 ≤ ∑ i, w i * rowGap p ((X *ᵥ b) i + lv b (g i)) ((X *ᵥ β k) i + lv (β k) (g i)) :=
      sum_nonneg fun i _ => mul_nonneg (hw i).le (rowGap_nonneg hp2 _ _)
    have h3 : 0 ≤ κ * ∑ j, rowGap p (lv b j) (lv (β k) j) :=
      mul_nonneg hκ.le (sum_nonneg fun j _ => rowGap_nonneg hp2 _ _)
    have h4 := hV k
    constructor <;> linarith
  set F : ℝ → ℝ → ℝ := fun c s => (D / c + Real.exp ((2 - p) * s) / (2 - p))
    / (Real.exp ((2 - p) * s) / 2) with hF
  have hgap : ∀ {c s t : ℝ}, 0 < c → c * rowGap p s t ≤ D → |t - s| ≤ F c s := fun {c s t} hc0 h => by
    rw [hF, le_div_iff₀ (by positivity), mul_comm]
    have := abs_le_rowGap hp2 s t
    have h4 : rowGap p s t ≤ D / c := by rw [le_div_iff₀ hc0]; linarith
    linarith
  have r1 : ∀ k i, |(X *ᵥ β k) i + lv (β k) (g i) - ((X *ᵥ b) i + lv b (g i))|
      ≤ F (w i) ((X *ᵥ b) i + lv b (g i)) := fun k i => hgap (hw i)
    ((single_le_sum (f := fun i => w i * rowGap p ((X *ᵥ b) i + lv b (g i))
      ((X *ᵥ β k) i + lv (β k) (g i))) (fun i _ => mul_nonneg (hw i).le (rowGap_nonneg hp2 _ _))
      (mem_univ i)).trans (hk k).1)
  have r2 : ∀ k j, |lv (β k) j - lv b j| ≤ F κ (lv b j) := fun k j => hgap hκ
    ((mul_le_mul_of_nonneg_left (single_le_sum (f := fun j => rowGap p (lv b j) (lv (β k) j))
      (fun j _ => rowGap_nonneg hp2 _ _) (mem_univ j)) hκ.le).trans (hk k).2)
  have r3 : ∀ k i, |(X *ᵥ β k) i - (X *ᵥ b) i|
      ≤ F (w i) ((X *ᵥ b) i + lv b (g i)) + F κ (lv b (g i)) := fun k i => by
    have a1 := abs_le.1 (r1 k i); have a2 := abs_le.1 (r2 k (g i))
    exact abs_le.2 ⟨by linarith, by linarith⟩
  refine ⟨∑ i, (F (w i) ((X *ᵥ b) i + lv b (g i)) + F κ (lv b (g i))), fun k i => (r3 k i).trans
    (single_le_sum (f := fun i => F (w i) ((X *ᵥ b) i + lv b (g i)) + F κ (lv b (g i)))
      (fun i _ => (abs_nonneg _).trans (r3 k i)) (mem_univ i))⟩

omit [Fintype J] hp1 hp2 in
/-- A limit of rounds is a round. -/
lemma loopStep_of_tendsto {β β' : ℕ → q → ℝ} {x x' : q → ℝ} (h : Tendsto β atTop (𝓝 x))
    (h' : Tendsto β' atTop (𝓝 x')) (hs : ∀ k, LoopStep κ p w y g X (β k) (β' k)) :
    LoopStep κ p w y g X x x' := by
  refine (loopStep_iff_score hκ hw hy x x').2 fun a => ?_
  have c1 : ∀ i, Tendsto (fun k => (X *ᵥ β' k) i + logLevel κ p w y g X (β k) (g i)) atTop
      (𝓝 ((X *ᵥ x') i + logLevel κ p w y g X x (g i))) := fun i => by
    have hc : Continuous fun β : q → ℝ => (X *ᵥ β) i := by
      simp only [mulVec, dotProduct]; fun_prop
    exact ((hc.tendsto _).comp h').add (((continuous_logLevel hκ hw hy (g i)).tendsto _).comp h)
  have c2 : ∀ i, Continuous (rowScore p (y i)) := fun i => by unfold rowScore; fun_prop
  exact tendsto_nhds_unique (tendsto_finsetSum _ fun i _ =>
      ((((c2 i).tendsto _).comp (c1 i)).const_mul (w i)).mul_const (X i a))
    (tendsto_const_nhds.congr fun k => ((loopStep_iff_score hκ hw hy _ _).1 (hs k) a).symm)

/-- A round that does not lower `joint` does not move. -/
lemma eq_of_step_of_joint_le (hX : Function.Injective X.mulVec) {x x' : q → ℝ}
    (hs : LoopStep κ p w y g X x x') (hle : joint κ p w y g X x (logLevel κ p w y g X x)
      ≤ joint κ p w y g X x' (logLevel κ p w y g X x)) : x' = x := by
  refine hX (funext fun i => ?_)
  by_contra hne
  have h1 := joint_step_le hκ hp1 hp2 hw hy hs x
  have h2 := single_le_sum (f := fun i => w i * rowGap p ((X *ᵥ x') i + logLevel κ p w y g X x (g i))
    ((X *ᵥ x) i + logLevel κ p w y g X x (g i)))
    (fun i _ => mul_nonneg (hw i).le (rowGap_nonneg hp2 _ _)) (mem_univ i)
  have h3 : 0 < w i * rowGap p ((X *ᵥ x') i + logLevel κ p w y g X x (g i))
      ((X *ᵥ x) i + logLevel κ p w y g X x (g i)) :=
    mul_pos (hw i) (rowGap_pos hp2 fun h => hne (add_right_cancel h))
  linarith

omit hp1 hp2 in
lemma tendsto_joint {β β' : ℕ → q → ℝ} {x x' : q → ℝ} (h : Tendsto β atTop (𝓝 x))
    (h' : Tendsto β' atTop (𝓝 x')) :
    Tendsto (fun k => joint κ p w y g X (β' k) (logLevel κ p w y g X (β k))) atTop
      (𝓝 (joint κ p w y g X x' (logLevel κ p w y g X x))) := by
  have c1 : ∀ j, Tendsto (fun k => logLevel κ p w y g X (β k) j) atTop (𝓝 (logLevel κ p w y g X x j)) :=
    fun j => ((continuous_logLevel hκ hw hy j).tendsto _).comp h
  have c2 : ∀ i, Tendsto (fun k => (X *ᵥ β' k) i) atTop (𝓝 ((X *ᵥ x') i)) := fun i => by
    have hc : Continuous fun β : q → ℝ => (X *ᵥ β) i := by
      simp only [mulVec, dotProduct]; fun_prop
    exact (hc.tendsto _).comp h'
  unfold joint
  exact (tendsto_finsetSum _ fun i _ => (((continuous_rowLoss (y i)).tendsto _).comp
    ((c2 i).add (c1 (g i)))).const_mul (w i)).add ((tendsto_finsetSum _ fun j _ =>
      ((continuous_rowLoss 1).tendsto _).comp (c1 j)).const_mul κ)

/-- **The loop converges to the fixed point from any start**, whenever there is one: any design of full
rank, `1 ≤ p < 2`, `κ > 0` fixed. Any sequence of rounds converges; that every round can be solved is not proved. -/
theorem tendsto_loop (hX : Function.Injective X.mulVec) {b : q → ℝ}
    (hb : LoopFixedPow p w y g (credPow κ p w (rate X b) g) X b) {β : ℕ → q → ℝ}
    (hβ : ∀ k, LoopStep κ p w y g X (β k) (β (k + 1))) : Tendsto β atTop (𝓝 b) := by
  set lv := logLevel κ p w y g X with hlv
  set v : ℕ → ℝ := fun k => joint κ p w y g X (β k) (lv (β k)) with hv
  have hstep : ∀ k (b' : q → ℝ), joint κ p w y g X (β (k + 1)) (lv (β k))
      ≤ joint κ p w y g X b' (lv (β k)) := fun k b' => by
    have := joint_step_le hκ hp1 hp2 hw hy (hβ k) b'
    have h2 : 0 ≤ ∑ i, w i * rowGap p ((X *ᵥ β (k + 1)) i + lv (β k) (g i))
        ((X *ᵥ b') i + lv (β k) (g i)) :=
      sum_nonneg fun i _ => mul_nonneg (hw i).le (rowGap_nonneg hp2 _ _)
    linarith
  have hmid : ∀ k, v (k + 1) ≤ joint κ p w y g X (β (k + 1)) (lv (β k)) := fun k =>
    joint_logLevel_le hκ hp1 hp2 hw hy _ _
  have hanti : Antitone v := antitone_nat_of_succ_le fun k => (hmid k).trans (hstep k _)
  have hfix := joint_ge_of_fixed hκ hp1 hp2 hw hy hb
  have gap0 : ∀ (β' : q → ℝ) (u' : J → ℝ), 0 ≤ ∑ i, w i * rowGap p ((X *ᵥ b) i + lv b (g i))
      ((X *ᵥ β') i + u' (g i)) ∧ 0 ≤ κ * ∑ j, rowGap p (lv b j) (u' j) := fun β' u' =>
    ⟨sum_nonneg fun i _ => mul_nonneg (hw i).le (rowGap_nonneg hp2 _ _),
      mul_nonneg hκ.le (sum_nonneg fun j _ => rowGap_nonneg hp2 _ _)⟩
  have hbdd : BddBelow (Set.range v) := ⟨joint κ p w y g X b (lv b), by
    rintro _ ⟨k, rfl⟩
    have := hfix (β k) (lv (β k)); have := gap0 (β k) (lv (β k)); simp only [hv]; linarith⟩
  have hlim := tendsto_atTop_ciInf hanti hbdd
  set l := ⨅ k, v k
  obtain ⟨R, hR⟩ := exists_bound_of_joint_le hκ hp1 hp2 hw hy hb β fun k => hanti k.zero_le
  obtain ⟨C, -, hC⟩ := X.mulVecLin.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hX)
  have hball : ∀ k, β k ∈ Metric.closedBall b (C * max R 0) := fun k => by
    have h1 : dist (X *ᵥ β k) (X *ᵥ b) ≤ max R 0 :=
      (dist_pi_le_iff (le_max_right _ _)).2 fun i => by
        rw [Real.dist_eq]; exact (hR k i).trans (le_max_left _ _)
    have h2 : dist (β k) b ≤ C * dist (X *ᵥ β k) (X *ᵥ b) := hC.le_mul_dist (β k) b
    rw [Metric.mem_closedBall]
    exact h2.trans (mul_le_mul_of_nonneg_left h1 C.coe_nonneg)
  -- every limit along a subsequence is the fixed point
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨⟨x, x'⟩, -, φ, hφ, hx⟩ := ((isCompact_closedBall b (C * max R 0)).prod
    (isCompact_closedBall b (C * max R 0))).tendsto_subseq
    (x := fun k => (β (ns k), β (ns k + 1))) fun k => ⟨hball _, hball _⟩
  have t1 : Tendsto (fun k => β (ns (φ k))) atTop (𝓝 x) := (continuous_fst.tendsto _).comp hx
  have t2 : Tendsto (fun k => β (ns (φ k) + 1)) atTop (𝓝 x') := (continuous_snd.tendsto _).comp hx
  have tn : Tendsto (fun k => ns (φ k)) atTop atTop := hns.comp hφ.tendsto_atTop
  have v1 : joint κ p w y g X x (lv x) = l :=
    tendsto_nhds_unique (tendsto_joint hκ hw hy t1 t1) (hlim.comp tn)
  have tm : Tendsto (fun k => joint κ p w y g X (β (ns (φ k) + 1)) (lv (β (ns (φ k))))) atTop
      (𝓝 (joint κ p w y g X x' (lv x))) := tendsto_joint hκ hw hy t1 t2
  have v2 : joint κ p w y g X x' (lv x) = l :=
    have h1 : Tendsto (fun k => v (ns (φ k) + 1)) atTop (𝓝 l) :=
      hlim.comp ((tendsto_add_atTop_nat 1).comp tn)
    have h2 : Tendsto (fun k => v (ns (φ k))) atTop (𝓝 l) := hlim.comp tn
    le_antisymm (le_of_tendsto_of_tendsto' tm h2 fun k => hstep (ns (φ k)) _)
      (le_of_tendsto_of_tendsto' h1 tm fun k => hmid (ns (φ k)))
  have hs : LoopStep κ p w y g X x x' :=
    loopStep_of_tendsto hκ hw hy t1 t2 fun k => hβ (ns (φ k))
  have hxx := eq_of_step_of_joint_le hκ hp1 hp2 hw hy hX hs (v1.trans v2.symm).le
  rw [hxx] at hs
  have : x = b := loopFixedPow_unique hκ hp1 hp2 hw hy hX hs hb
  subst this
  exact ⟨φ, t1⟩

/-- **One parameter per class, each entity in one class, claims in every class**: the loop converges from
any start. -/
theorem tendsto_loop_oneWay [DecidableEq q] (cl : J → q) (hpos : ∀ a, 0 < classClaims w y cl g a)
    {β : ℕ → q → ℝ} (hβ : ∀ k, LoopStep κ p w y g (classDesign cl g) (β k) (β (k + 1))) :
    ∃ b, LoopFixedPow p w y g (credPow κ p w (rate (classDesign cl g) b) g) (classDesign cl g) b
      ∧ Tendsto β atTop (𝓝 b) := by
  obtain ⟨b, hb, -⟩ := existsUnique_oneWay_fixed hκ hp1 hp2 (fun i => (hw i).le) hy cl g hpos
  refine ⟨b, hb, tendsto_loop hκ hp1 hp2 hw hy (fun d d' h => funext fun a => ?_) hb hβ⟩
  obtain ⟨i, hi, -⟩ := exists_ne_zero_of_sum_ne_zero (hpos a).ne'
  have := congrFun h i
  simp only [classDesign_mulVec, (mem_filter.1 hi).2] at this
  exact this

end Unique

end Any

end Credibility.TariffLoop
