import Credibility.Core.BuhlmannStraub
/-!
# The loop "GLM with the entity levels as offset, then credibility" (Finding 139)

A log-link tariff `mᵢ = exp((Xβ)ᵢ)` and multiplicative entity levels `Uᵢ`; `yᵢ` is entity `i`'s
rate, `wᵢ` its volume. Ohlsson & Johansson's loop for claim frequency alternates two steps:

* the Poisson GLM with offset `log U`: `Σᵢ wᵢ(yᵢ − mᵢUᵢ)Xᵢₐ = 0` for every parameter `a`
  (`PoissonFit`);
* credibility on the ratios: `Uᵢ = zᵢ yᵢ/mᵢ + 1 − zᵢ`, `zᵢ = wᵢmᵢ/(wᵢmᵢ + κ)` (`level`, `cred`),
  the variance ratio `κ = σ²/τ²` held fixed.

Nothing is assumed about the law of `y`: the Poisson score is used as an estimating equation.

* `cred_eq_bsZ`: `z` is Bühlmann–Straub's factor for the ratios, volumes `wm`.
* `sub_mul_level`: `y − mU = (1 − z)(y − m)`, entity by entity.
* `loopFixed_iff_weights`: `β` is a fixed point iff it solves the GLM without offset in the prior
  weights `w(1 − z)`, `z` taken at `β` itself.
* `loopFixed_iff_cred`: equivalently, in every tariff class the ratios average to one in the
  credibility weights: `Σᵢ zᵢ(yᵢ/mᵢ − 1)Xᵢₐ = 0`.
* `loopFixed_iff_isMax`: the fixed points are exactly the maximizers of
  `Σᵢ wᵢyᵢ(Xβ)ᵢ − (wᵢyᵢ + κ) log(wᵢmᵢ + κ)` (`marginal`). That is, up to a constant, the
  log-likelihood of a negative binomial GLM with shape `κ` for the claim counts `wᵢyᵢ`
  (Poisson counts with gamma levels of variance `1/κ`).
* `loopFixed_unique`: at most one fixed point.
* `exists_loopFixed_iff`: there is one iff no direction `d ≠ 0` of the tariff has `Xd ≤ 0` with
  `y = 0` wherever `Xd < 0`. For a tariff with one parameter per class: every class has a claim.
-/

open Finset Matrix

namespace Credibility.TariffLoop

variable {n q : Type*} [Fintype n] [Fintype q]

/-- The log-link tariff `mᵢ = exp((Xβ)ᵢ)`. -/
noncomputable def rate (X : Matrix n q ℝ) (β : q → ℝ) (i : n) : ℝ := Real.exp ((X *ᵥ β) i)

/-- Score equations of the log-link Poisson GLM with prior weights `v` and offset `log U`. -/
def PoissonFit (v U y : n → ℝ) (X : Matrix n q ℝ) (β : q → ℝ) : Prop :=
  ∀ a, ∑ i, v i * (y i - rate X β i * U i) * X i a = 0

/-- The credibility factor of a ratio with volume `wm`: `z = wm/(wm + κ)`. -/
noncomputable def cred (κ w m : ℝ) : ℝ := w * m / (w * m + κ)

/-- The credibility estimate of the level around one: `z·y/m + (1 − z)`. -/
noncomputable def level (κ w m y : ℝ) : ℝ := cred κ w m * (y / m) + (1 - cred κ w m)

/-- `β` is a fixed point of the loop: it solves the GLM whose offset is the credibility estimate
of the levels computed at `β`. -/
def LoopFixed (κ : ℝ) (w y : n → ℝ) (X : Matrix n q ℝ) (β : q → ℝ) : Prop :=
  PoissonFit w (fun i => level κ (w i) (rate X β i) (y i)) y X β

omit [Fintype n] in
lemma rate_pos (X : Matrix n q ℝ) (β : q → ℝ) (i : n) : 0 < rate X β i := Real.exp_pos _

/-- **The factor is Bühlmann–Straub's for the ratios** `y/m` with volumes `wₜm` over the entity's
periods and `κ = σ²/τ²`. -/
theorem cred_eq_bsZ {J T : Type*} [Fintype T] (τ2 σ2 : ℝ) (w : J → T → ℝ) (m : J → ℝ) (j : J) :
    cred (σ2 / τ2) (∑ t, w j t) (m j) = bsZ τ2 σ2 (fun j t => w j t * m j) j := by
  rw [cred, bsZ, sum_mul]

/-- **The final price's residual is `1 − z` times the tariff's**: `y − mU = (1 − z)(y − m)`. -/
theorem sub_mul_level (κ w y : ℝ) {m : ℝ} (hm : m ≠ 0) :
    y - m * level κ w m y = (1 - cred κ w m) * (y - m) := by
  rw [level]; field_simp; ring

/-- **The fixed points of the loop are the GLM fitted in the weights `w(1 − z)`**
(Finding 139 (a)), `z` at the fitted tariff. No condition on the data, volumes or `κ`. -/
theorem loopFixed_iff_weights (κ : ℝ) (w y : n → ℝ) (X : Matrix n q ℝ) (β : q → ℝ) :
    LoopFixed κ w y X β
      ↔ PoissonFit (fun i => w i * (1 - cred κ (w i) (rate X β i))) 1 y X β := by
  simp only [LoopFixed, PoissonFit, sub_mul_level κ _ _ (rate_pos X β _).ne', Pi.one_apply,
    mul_one, mul_assoc]

/-- The score of one entity: `κw(y − m)/(wm + κ)`. -/
noncomputable def score (κ w y m : ℝ) : ℝ := κ * w * (y - m) / (w * m + κ)

section Positive

variable {κ : ℝ} (hκ : 0 < κ) {w y : n → ℝ} (hw : ∀ i, 0 < w i)
include hκ hw

lemma loopFixed_iff_score (X : Matrix n q ℝ) (β : q → ℝ) :
    LoopFixed κ w y X β ↔ ∀ a, ∑ i, score κ (w i) (y i) (rate X β i) * X i a = 0 := by
  rw [loopFixed_iff_weights]
  have h : ∀ i, w i * (1 - cred κ (w i) (rate X β i)) * (y i - rate X β i * (1 : n → ℝ) i)
      = score κ (w i) (y i) (rate X β i) := fun i => by
    have : 0 < w i * rate X β i + κ := by have := mul_pos (hw i) (rate_pos X β i); linarith
    rw [Pi.one_apply, mul_one, score, cred]
    field_simp
    ring
  simp only [PoissonFit, h]

/-- **The ratios average to one in the credibility weights, class by class** (Finding 139 (a)):
`β` is a fixed point iff `Σᵢ zᵢ(yᵢ/mᵢ − 1)Xᵢₐ = 0` for every tariff parameter `a`. -/
theorem loopFixed_iff_cred (X : Matrix n q ℝ) (β : q → ℝ) :
    LoopFixed κ w y X β
      ↔ ∀ a, ∑ i, cred κ (w i) (rate X β i) * (y i / rate X β i - 1) * X i a = 0 := by
  rw [loopFixed_iff_score hκ hw]
  refine forall_congr' fun a => ?_
  have h : ∑ i, score κ (w i) (y i) (rate X β i) * X i a
      = κ * ∑ i, cred κ (w i) (rate X β i) * (y i / rate X β i - 1) * X i a := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have h1 := rate_pos X β i
    have : 0 < w i * rate X β i + κ := by have := mul_pos (hw i) h1; linarith
    rw [score, cred]
    field_simp
  rw [h, mul_eq_zero, or_iff_right hκ.ne']

omit [Fintype n] in
/-- The score of an entity falls strictly in its log rate. -/
lemma score_sub_mul_neg (hy : ∀ i, 0 ≤ y i) (i : n) {s t : ℝ} (hst : s ≠ t) :
    (score κ (w i) (y i) (Real.exp s) - score κ (w i) (y i) (Real.exp t)) * (s - t) < 0 := by
  have hs := Real.exp_pos s
  have ht := Real.exp_pos t
  have h1 : 0 < w i * Real.exp s + κ := by have := mul_pos (hw i) hs; linarith
  have h2 : 0 < w i * Real.exp t + κ := by have := mul_pos (hw i) ht; linarith
  have e : score κ (w i) (y i) (Real.exp s) - score κ (w i) (y i) (Real.exp t)
      = -(κ * w i * (w i * y i + κ) / ((w i * Real.exp s + κ) * (w i * Real.exp t + κ)))
        * (Real.exp s - Real.exp t) := by
    rw [score, score]; field_simp; ring
  have hc : 0 < κ * w i * (w i * y i + κ) / ((w i * Real.exp s + κ) * (w i * Real.exp t + κ)) :=
    div_pos (mul_pos (mul_pos hκ (hw i)) (by have := mul_nonneg (hw i).le (hy i); linarith))
      (mul_pos h1 h2)
  have hp : 0 < (Real.exp s - Real.exp t) * (s - t) := by
    rcases lt_or_gt_of_ne hst with h | h
    · exact mul_pos_of_neg_of_neg (sub_neg.2 (Real.exp_lt_exp.2 h)) (sub_neg.2 h)
    · exact mul_pos (sub_pos.2 (Real.exp_lt_exp.2 h)) (sub_pos.2 h)
  rw [e, mul_assoc]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.2 hc) hp

/-- A score equation tested against a direction `d` of the tariff. -/
lemma LoopFixed.sum_mul_eq_zero {X : Matrix n q ℝ} {β : q → ℝ} (h : LoopFixed κ w y X β)
    (d : q → ℝ) : ∑ i, score κ (w i) (y i) (rate X β i) * (X *ᵥ d) i = 0 := by
  have h' := (loopFixed_iff_score hκ hw X β).1 h
  have : ∑ i, score κ (w i) (y i) (rate X β i) * (X *ᵥ d) i
      = ∑ a, d a * ∑ i, score κ (w i) (y i) (rate X β i) * X i a := by
    simp only [mulVec, dotProduct, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun i _ => by ring
  simp [this, h']

/-- **At most one fixed point** (Finding 139 (b)): for rates `y ≥ 0` and a tariff design of full
column rank. -/
theorem loopFixed_unique (hy : ∀ i, 0 ≤ y i) {X : Matrix n q ℝ}
    (hX : Function.Injective X.mulVec) {β β' : q → ℝ} (h : LoopFixed κ w y X β)
    (h' : LoopFixed κ w y X β') : β = β' := by
  refine hX (funext fun i => ?_)
  by_contra hne
  have h0 : ∑ i, (score κ (w i) (y i) (rate X β i) - score κ (w i) (y i) (rate X β' i))
      * ((X *ᵥ β) i - (X *ᵥ β') i) = 0 := by
    have e1 := h.sum_mul_eq_zero hκ hw (β - β')
    have e2 := h'.sum_mul_eq_zero hκ hw (β - β')
    rw [mulVec_sub] at e1 e2
    simp only [Pi.sub_apply] at e1 e2
    simp only [sub_mul (score _ _ _ _), sum_sub_distrib, e1, e2, sub_zero]
  refine absurd h0 (ne_of_lt (sum_neg' (fun k _ => ?_) ⟨i, mem_univ i, ?_⟩))
  · by_cases hk : (X *ᵥ β) k = (X *ᵥ β') k
    · simp [hk]
    · exact (score_sub_mul_neg hκ hw hy k hk).le
  · exact score_sub_mul_neg hκ hw hy i hne

end Positive

/-! ### The function the loop maximizes -/

/-- One entity's term `wyη − (wy + κ) log(we^η + κ)`, `η` its log rate. -/
noncomputable def marginalTerm (κ w y η : ℝ) : ℝ :=
  w * y * η - (w * y + κ) * Real.log (w * Real.exp η + κ)

/-- `Σᵢ wᵢyᵢ(Xβ)ᵢ − (wᵢyᵢ + κ) log(wᵢmᵢ + κ)`: up to a constant the negative binomial
log-likelihood (shape `κ`) of the counts `wᵢyᵢ` with means `wᵢmᵢ`. Here only a function of the
data; no law is assumed. -/
noncomputable def marginal (κ : ℝ) (w y : n → ℝ) (X : Matrix n q ℝ) (β : q → ℝ) : ℝ :=
  ∑ i, marginalTerm κ (w i) (y i) ((X *ᵥ β) i)

lemma hasDerivAt_marginalTerm {κ w : ℝ} (hκ : 0 < κ) (hw : 0 < w) (y η : ℝ) :
    HasDerivAt (marginalTerm κ w y) (score κ w y (Real.exp η)) η := by
  have hpos : 0 < w * Real.exp η + κ := by have := mul_pos hw (Real.exp_pos η); linarith
  have h1 : HasDerivAt (fun η => w * Real.exp η + κ) (w * Real.exp η) η :=
    ((Real.hasDerivAt_exp η).const_mul w).add_const κ
  have h2 := ((hasDerivAt_id η).const_mul (w * y)).sub ((h1.log hpos.ne').const_mul (w * y + κ))
  refine h2.congr_deriv ?_
  rw [score]; field_simp; ring

/-- The term along a line of log rates. -/
lemma hasDerivAt_marginalTerm_line {κ w : ℝ} (hκ : 0 < κ) (hw : 0 < w) (y η x : ℝ) :
    HasDerivAt (fun t => marginalTerm κ w y (η + t * x)) (score κ w y (Real.exp η) * x) 0 := by
  have h1 : HasDerivAt (fun t => η + t * x) x 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const x).const_add η
  exact (hasDerivAt_marginalTerm hκ hw y η).comp_of_eq 0 h1 (by simp)

/-- The term lies below its tangents (it is concave). -/
lemma marginalTerm_le {κ w y : ℝ} (hκ : 0 < κ) (hw : 0 < w) (hy : 0 ≤ y) (η η' : ℝ) :
    marginalTerm κ w y η' ≤ marginalTerm κ w y η + score κ w y (Real.exp η) * (η' - η) := by
  set M := w * Real.exp η with hM
  have hM0 : 0 < M := mul_pos hw (Real.exp_pos η)
  have hD : 0 < M + κ := by linarith
  have hz : M / (M + κ) + κ / (M + κ) = 1 := by field_simp
  -- convexity of `exp`: `exp(z d) ≤ z exp d + (1 - z)`
  have hconv := convexOn_exp.2 (Set.mem_univ (η' - η)) (Set.mem_univ 0)
    (div_nonneg hM0.le hD.le) (div_nonneg hκ.le hD.le) hz
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hconv
  have he : w * Real.exp η' + κ
      = (M + κ) * (M / (M + κ) * Real.exp (η' - η) + κ / (M + κ)) := by
    rw [Real.exp_sub, hM]; field_simp
  have hlog : Real.log (M + κ) + M / (M + κ) * (η' - η) ≤ Real.log (w * Real.exp η' + κ) := by
    rw [he, Real.log_mul hD.ne' ((Real.exp_pos _).trans_le hconv).ne']
    have := Real.log_le_log (Real.exp_pos _) hconv
    rw [Real.log_exp] at this
    linarith
  have hN : 0 ≤ w * y + κ := by have := mul_nonneg hw.le hy; linarith
  have h1 := mul_le_mul_of_nonneg_left hlog hN
  have hs : score κ w y (Real.exp η) = w * y - (w * y + κ) * (M / (M + κ)) := by
    rw [score, ← hM]; field_simp; rw [hM]; ring
  rw [marginalTerm, marginalTerm, ← hM, hs]
  linarith

section Max

variable {κ : ℝ} (hκ : 0 < κ) {w y : n → ℝ} (hw : ∀ i, 0 < w i) (hy : ∀ i, 0 ≤ y i)
  (X : Matrix n q ℝ)
include hκ hw hy

/-- **The loop solves a negative binomial GLM** (Finding 139 (c)): for `y ≥ 0`, `β` is a fixed
point of the loop iff it maximizes `marginal`, the negative binomial log-likelihood with shape `κ`.
So the loop can be replaced by one GLM fit. -/
theorem loopFixed_iff_isMax (β : q → ℝ) :
    LoopFixed κ w y X β ↔ ∀ β', marginal κ w y X β' ≤ marginal κ w y X β := by
  classical
  constructor
  · intro h β'
    have h0 := h.sum_mul_eq_zero hκ hw (β' - β)
    rw [mulVec_sub] at h0
    calc marginal κ w y X β'
        ≤ ∑ i, (marginalTerm κ (w i) (y i) ((X *ᵥ β) i)
            + score κ (w i) (y i) (rate X β i) * ((X *ᵥ β') i - (X *ᵥ β) i)) :=
          sum_le_sum fun i _ => marginalTerm_le hκ (hw i) (hy i) _ _
      _ = marginal κ w y X β := by
          simp only [Pi.sub_apply] at h0
          rw [sum_add_distrib, h0, add_zero, marginal]
  · intro h
    rw [loopFixed_iff_score hκ hw]
    intro a
    set g : ℝ → ℝ := fun t => marginal κ w y X (β + t • Pi.single a 1) with hg
    have hlin : ∀ i t, (X *ᵥ (β + t • Pi.single a 1)) i = (X *ᵥ β) i + t * X i a := fun i t => by
      rw [mulVec_add, mulVec_smul, mulVec_single_one]; rfl
    have hder : HasDerivAt g (∑ i, score κ (w i) (y i) (rate X β i) * X i a) 0 := by
      simp only [hg, marginal, hlin]
      exact HasDerivAt.fun_sum fun i _ =>
        hasDerivAt_marginalTerm_line hκ (hw i) (y i) ((X *ᵥ β) i) (X i a)
    have hmax : IsLocalMax g 0 := Filter.Eventually.of_forall fun t => by
      simpa [hg] using h (β + t • Pi.single a 1)
    exact hmax.hasDerivAt_eq_zero hder

omit [Fintype q] hy in
omit [Fintype n] in
/-- The term falls at least linearly in both directions: with slope `κ` upwards, and downwards
with the slope of the claims `wy`. -/
lemma marginalTerm_le_sub (hy : ∀ i, 0 ≤ y i) (i : n) (η : ℝ) :
    marginalTerm κ (w i) (y i) η
      ≤ (w i * y i + κ) * (|Real.log (w i)| + |Real.log κ|)
        - (κ * max η 0 + w i * y i * max (-η) 0) := by
  have hN : 0 ≤ w i * y i := mul_nonneg (hw i).le (hy i)
  have hE := mul_pos (hw i) (Real.exp_pos η)
  have h1 : Real.log (w i) + η ≤ Real.log (w i * Real.exp η + κ) := by
    rw [← Real.log_exp η, ← Real.log_mul (hw i).ne' (Real.exp_pos _).ne', Real.log_exp]
    exact Real.log_le_log hE (by linarith)
  have h2 : Real.log κ ≤ Real.log (w i * Real.exp η + κ) := Real.log_le_log hκ (by linarith)
  have a1 := neg_abs_le (Real.log (w i))
  have a2 := neg_abs_le (Real.log κ)
  have b1 := abs_nonneg (Real.log (w i))
  have b2 := abs_nonneg (Real.log κ)
  have hD : 0 ≤ w i * y i + κ := by linarith
  rw [marginalTerm]
  rcases le_total 0 η with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]
    have := mul_le_mul_of_nonneg_left
      (show η - (|Real.log (w i)| + |Real.log κ|) ≤ Real.log (w i * Real.exp η + κ) by
        linarith) hD
    linarith
  · rw [max_eq_right h, max_eq_left (by linarith)]
    have := mul_le_mul_of_nonneg_left
      (show -(|Real.log (w i)| + |Real.log κ|) ≤ Real.log (w i * Real.exp η + κ) by
        linarith) hD
    linarith

/-- **When the loop has a fixed point** (Finding 139 (d)): iff no direction `d ≠ 0` lowers some
rates, none of them of an entity with claims, and raises none. -/
theorem exists_loopFixed_iff (hX : Function.Injective X.mulVec) :
    (∃ β, LoopFixed κ w y X β)
      ↔ ∀ d, (∀ i, (X *ᵥ d) i ≤ 0) → (∀ i, (X *ᵥ d) i < 0 → y i = 0) → d = 0 := by
  constructor
  · rintro ⟨β, h⟩ d h1 h2
    refine hX (funext fun i => ?_)
    rw [mulVec_zero, Pi.zero_apply]
    have h0 := h.sum_mul_eq_zero hκ hw d
    have hnn : ∀ k, 0 ≤ score κ (w k) (y k) (rate X β k) * (X *ᵥ d) k ∧
        ((X *ᵥ d) k < 0 → 0 < score κ (w k) (y k) (rate X β k) * (X *ᵥ d) k) := fun k => by
      have hpos : (X *ᵥ d) k < 0 → 0 < score κ (w k) (y k) (rate X β k) * (X *ᵥ d) k :=
        fun hk => by
          have hm := mul_pos (hw k) (rate_pos X β k)
          refine mul_pos_of_neg_of_neg ?_ hk
          rw [score, h2 k hk]
          refine div_neg_of_neg_of_pos ?_ (by linarith)
          nlinarith [mul_pos hκ hm]
      rcases (h1 k).lt_or_eq with hk | hk
      · exact ⟨(hpos hk).le, hpos⟩
      · exact ⟨by rw [hk, mul_zero], hpos⟩
    rcases (h1 i).lt_or_eq with hi | hi
    · exact absurd h0 (sum_pos' (fun k _ => (hnn k).1) ⟨i, mem_univ i, (hnn i).2 hi⟩).ne'
    · exact hi
  · intro hd
    set φ : (q → ℝ) → ℝ := fun d =>
      ∑ i, (κ * max ((X *ᵥ d) i) 0 + w i * y i * max (-(X *ᵥ d) i) 0) with hφ
    have hN : ∀ i, 0 ≤ w i * y i := fun i => mul_nonneg (hw i).le (hy i)
    have hφ0 : ∀ d i, 0 ≤ κ * max ((X *ᵥ d) i) 0 + w i * y i * max (-(X *ᵥ d) i) 0 := fun d i =>
      add_nonneg (mul_nonneg hκ.le (le_max_right _ _)) (mul_nonneg (hN i) (le_max_right _ _))
    have hcoord : ∀ i, Continuous fun d : q → ℝ => (X *ᵥ d) i := fun i =>
      (continuous_apply i).comp (Continuous.matrix_mulVec continuous_const continuous_id)
    have hφc : Continuous φ := continuous_finsetSum _ fun i _ =>
      (continuous_const.mul ((hcoord i).max continuous_const)).add
        (continuous_const.mul ((hcoord i).neg.max continuous_const))
    have hφpos : ∀ d, d ≠ 0 → 0 < φ d := fun d hne => by
      refine lt_of_le_of_ne (sum_nonneg fun i _ => hφ0 d i) fun h0 => hne ?_
      have h1 := (sum_eq_zero_iff_of_nonneg fun i _ => hφ0 d i).1 h0.symm
      have h2 : ∀ i, (X *ᵥ d) i ≤ 0 := fun i => by
        by_contra hi
        push Not at hi
        have := h1 i (mem_univ i)
        rw [max_eq_left hi.le, max_eq_right (by linarith), mul_zero, add_zero] at this
        exact (mul_pos hκ hi).ne' this
      refine hd d h2 fun i hi => ?_
      have := h1 i (mem_univ i)
      rw [max_eq_right hi.le, max_eq_left (by linarith), mul_zero, zero_add, mul_eq_zero,
        mul_eq_zero] at this
      rcases this with (h | h) | h
      · exact absurd h (hw i).ne'
      · exact h
      · linarith
    -- `φ` is homogeneous, so it is at least a multiple of the norm
    obtain ⟨ε, hε, hle⟩ : ∃ ε > 0, ∀ d, ε * ‖d‖ ≤ φ d := by
      have hhom : ∀ d, d ≠ 0 → φ d = ‖d‖ * φ (‖d‖⁻¹ • d) := fun d hne => by
        have hn : 0 < ‖d‖ := norm_pos_iff.2 hne
        simp only [hφ, mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        have e1 : max (‖d‖⁻¹ * (X *ᵥ d) i) 0 = ‖d‖⁻¹ * max ((X *ᵥ d) i) 0 := by
          rw [mul_max_of_nonneg _ _ (inv_pos.2 hn).le, mul_zero]
        have e2 : max (-(‖d‖⁻¹ * (X *ᵥ d) i)) 0 = ‖d‖⁻¹ * max (-(X *ᵥ d) i) 0 := by
          rw [mul_max_of_nonneg _ _ (inv_pos.2 hn).le, mul_zero, mul_neg]
        rw [e1, e2]
        field_simp
      rcases (Metric.sphere (0 : q → ℝ) 1).eq_empty_or_nonempty with hS | hS
      · refine ⟨1, one_pos, fun d => ?_⟩
        by_cases hne : d = 0
        · subst hne; rw [norm_zero, mul_zero]; exact sum_nonneg fun i _ => hφ0 0 i
        · refine absurd (show ‖d‖⁻¹ • d ∈ Metric.sphere (0 : q → ℝ) 1 from ?_) (by simp [hS])
          simp [norm_smul, norm_ne_zero_iff.2 hne]
      · obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : q → ℝ) 1).exists_isMinOn hS
          hφc.continuousOn
        have hu0 : u ≠ 0 := by
          rintro rfl; simp at hu
        refine ⟨φ u, hφpos u hu0, fun d => ?_⟩
        by_cases hne : d = 0
        · subst hne; rw [norm_zero, mul_zero]; exact sum_nonneg fun i _ => hφ0 0 i
        · have hmem : ‖d‖⁻¹ • d ∈ Metric.sphere (0 : q → ℝ) 1 := by
            simp [norm_smul, norm_ne_zero_iff.2 hne]
          rw [hhom d hne, mul_comm]
          exact mul_le_mul_of_nonneg_left (hmin hmem) (norm_nonneg d)
    set C := ∑ i, (w i * y i + κ) * (|Real.log (w i)| + |Real.log κ|)
    have hbound : ∀ β, marginal κ w y X β ≤ C - ε * ‖β‖ := fun β => by
      have h1 : marginal κ w y X β ≤ C - φ β := by
        simp only [marginal, C, hφ, ← sum_sub_distrib]
        exact sum_le_sum fun i _ => marginalTerm_le_sub hκ hw hy i _
      linarith [hle β]
    have hcont : Continuous (marginal κ w y X) := continuous_finsetSum _ fun i _ => by
      have : Continuous (marginalTerm κ (w i) (y i)) :=
        continuous_iff_continuousAt.2 fun η =>
          (hasDerivAt_marginalTerm hκ (hw i) (y i) η).continuousAt
      exact this.comp (hcoord i)
    have hlim : Filter.Tendsto (marginal κ w y X) (Filter.cocompact (q → ℝ)) Filter.atBot := by
      refine Filter.tendsto_atBot_mono hbound ?_
      have := (tendsto_norm_cocompact_atTop (E := q → ℝ)).const_mul_atTop hε
      exact Filter.tendsto_atBot_add_const_left _ C (Filter.tendsto_neg_atTop_atBot.comp this)
    obtain ⟨β, hβ⟩ := hcont.exists_forall_ge hlim
    exact ⟨β, (loopFixed_iff_isMax hκ hw hy X β).2 hβ⟩

/-- **One parameter per class** (Finding 139 (d)): the loop has a fixed point iff every class has
a claim. -/
theorem exists_loopFixed_oneWay_iff [DecidableEq q] {c : n → q} (hc : Function.Surjective c) :
    (∃ β, LoopFixed κ w y (Matrix.of fun i a => if c i = a then 1 else 0) β)
      ↔ ∀ a, ∃ i, c i = a ∧ y i ≠ 0 := by
  have hv : ∀ (d : q → ℝ) i,
      ((Matrix.of fun i a => if c i = a then (1 : ℝ) else 0) *ᵥ d) i = d (c i) := fun d i => by
    simp [mulVec, dotProduct]
  have hX : Function.Injective
      (Matrix.of fun i a => if c i = a then (1 : ℝ) else 0).mulVec := fun d d' h => by
    funext a
    obtain ⟨i, rfl⟩ := hc a
    rw [← hv d, ← hv d', h]
  rw [exists_loopFixed_iff hκ hw hy _ hX]
  simp only [hv]
  constructor
  · intro h a
    by_contra hcon
    push Not at hcon
    have := congrFun (h (-Pi.single a 1) (fun i => ?_) fun i hi => ?_) a
    · simp at this
    · by_cases hi : c i = a <;> simp [hi]
    · by_cases hia : c i = a
      · exact hcon i hia
      · simp [hia] at hi
  · intro h d h1 h2
    funext a
    obtain ⟨i, rfl, hi⟩ := h a
    exact le_antisymm (h1 i) (not_lt.1 fun hlt => hi (h2 i hlt))

end Max

end Credibility.TariffLoop
