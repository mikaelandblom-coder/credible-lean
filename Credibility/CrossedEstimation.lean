import Credibility.Crossed
import Credibility.ForMathlib.BigOperators.Pairs

/-!
# Crossed levels: estimating `α²`, `β²`, `γ²` from pairs

Extension, part 2 of `Crossed.lean` (`notes/crossed-2x2.md` §6). The cohorts `j` of a thesis
model `M` (noise `σⱼₜ`, correlations `ρᵢⱼ` within a period, weights `wⱼₜ`) are cells of a
table with rows `row j` and columns `col j`, and their levels are crossed:

  `cov(μᵢₜ, μⱼₛ) = σᵢₜσⱼₛρᵢⱼ[t = s] + α²[same row] + β²[same column] + γ²[i = j]`.

As in Bridge 5 (`Hierarchical.lean`), the level part is a sum of rank-one patterns, so every
estimator unbiased in the thesis model has, with crossed levels, an expectation shifted by its
values on the noise-free row, column and cell patterns (`unbiasedX_of`). Hence:

* `σ²ᵢⱼρᵢⱼ^` stays unbiased (it uses deviations within a cohort only);
* the pair estimator `P̂ᵢⱼ = (μ̂ᵢ - μ̂ⱼ)² - (noise estimate)` is unbiased for
  `2γ² + 2α²[different rows] + 2β²[different columns]`: `2(β² + γ²)` in the same row,
  `2(α² + γ²)` in the same column, `2(α² + β² + γ²)` for neither;
* pooling the pairs of each class with any weights summing to one, three linear combinations
  are unbiased for `α²`, `β²` and `γ²`: the three variances are identified as soon as each
  class has a pair.

This is the pair form of the analysis-of-variance estimators of Dannenburg (1995) (Goulet 1998,
§8.3, eqs. (67)–(69)): a weighted sum of squares about a mean is a weighted average of squared
pair differences (`Finset.sum_mul_sq_sub_eq_pairs`). Here the noise may be correlated across cells in
the same period. Only first and second moments are assumed.

**As `Core.UnbiasedMean`** (`notes/unification.md` §3 U1, part C). With the volumes `w` known, the
table is linear in the parameters `(N, α², β², γ²)` for *any* real noise table `N` (the thesis:
`Nᵢⱼ = σᵢσⱼρᵢⱼ`) and levels (`crossedCov`, `crossedCov_eq_linCov`), and the mean is one number
(`oneMean`). Every estimator of this file is a quadratic form unbiased in the Core's sense for
every such parameter: `unbiasedMean_res`, `qHat_unbiasedMean`, `sigRhoHat_unbiasedMean`
(`E σ²ᵢⱼρᵢⱼ^ = (Sᵢⱼ/(wᵢ*wⱼ*))Nᵢⱼ`, the noise covariance of `μ̂ᵢ, μ̂ⱼ`), `muHat_sub_sq_unbiasedMean`
(`E(μ̂ᵢ - μ̂ⱼ)² = Kᵢᵢ + Kⱼⱼ - Kᵢⱼ - Kⱼᵢ`, `covMu`), `pairHat_unbiasedMean`, the pools
(`pairPool_`, `sameRowPool_`, `sameColPool_`, `crossPool_unbiasedMean`), `crossed_unbiasedMean` and
`anovaStat_unbiasedMean`. The `UnbiasedX` theorems are their case `Nᵢⱼ = σᵢσⱼρᵢⱼ`
(`unbiasedX_iff_mean`, `obsCovX_eq_crossedCov`). None is a non-form: the pair and pool weights
`a`, `r`, `c`, `n` are given numbers, and the noise estimates `v̂ₖ` of `anovaStat` are inputs
required to be unbiased forms themselves. The Goulet-equation corollaries (`anovaStat_row_`,
`anovaStat_grand_unbiasedX` and their `_of_uncorr` cases) only rewrite the value of
`anovaStat_unbiasedX`, so they stay at the `Model` level. `unbiasedX_of` (the thesis expectation
shifted by the patterns) is the older route and is kept: it needs no `w` and no special case
`σⱼₜ = σⱼ/√wⱼₜ`.
-/

open Finset

namespace Credibility

namespace Model

variable {J T A B : Type*} [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable (M : Model J T) (row : J → A) (col : J → B)

/-- `cov(μᵢₜ, μⱼₛ)` with crossed levels: eq. (16) with the crossed `L` in place of `τ²δᵢⱼ`. -/
noncomputable def obsCovX (α2 β2 γ2 : ℝ) (i j : J) (t s : T) : ℝ :=
  M.σ i t * M.σ j s * M.ρ i j * (if t = s then 1 else 0)
    + Crossed.levelCov row col α2 β2 γ2 i j

/-- `f` is unbiased for `θ` with crossed levels, whatever the mean `μ`. -/
def UnbiasedX (α2 β2 γ2 : ℝ) (f : (J × T → ℝ) → ℝ) (θ : ℝ) : Prop :=
  UnbiasedCov (fun p q => M.obsCovX row col α2 β2 γ2 p.1 q.1 p.2 q.2) f θ

omit [Fintype J] [Fintype T] [Fintype A] [Fintype B] in
/-- The table `obsCovX` is symmetric, so `UnbiasedX` fixes the value (`UnbiasedCov.unique`). -/
lemma obsCovX_symm (α2 β2 γ2 : ℝ) (p q : J × T) :
    M.obsCovX row col α2 β2 γ2 q.1 p.1 q.2 p.2 = M.obsCovX row col α2 β2 γ2 p.1 q.1 p.2 q.2 := by
  simp only [obsCovX, Crossed.levelCov_apply, M.ρ_symm q.1 p.1, eq_comm (a := q.2),
    eq_comm (a := q.1), eq_comm (a := row q.1), eq_comm (a := col q.1)]
  ring

/-- The crossed levels move an expectation by the estimator at the noise-free patterns:
`γ² - τ²` times the cell patterns, `α²` times the row patterns, `β²` times the column patterns. -/
lemma Ecov_obsCovX_eq (α2 β2 γ2 μ : ℝ) (Q : J × T → J × T → ℝ) :
    Ecov (fun p q => M.obsCovX row col α2 β2 γ2 p.1 q.1 p.2 q.2) μ Q
      = M.E μ Q + (γ2 - M.τ2) * ∑ j, quad Q (grpData id j)
        + α2 * ∑ a, quad Q (grpData row a) + β2 * ∑ b, quad Q (grpData col b) := by
  rw [sum_quad_grpData, sum_quad_grpData, sum_quad_grpData]
  simp only [E, Ecov, cov, obsCov, obsCovX, Crossed.levelCov_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib, id]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

/-- **From the thesis to crossed levels.** An estimator unbiased for `θ` in the thesis model
has, with crossed levels, expectation `θ + (γ² - τ²)Σⱼ f(1_{j}) + α²Σₐ f(1_{row a})
+ β²Σ_b f(1_{col b})`. -/
theorem unbiasedX_of {f : (J × T → ℝ) → ℝ} {θ : ℝ} (hf : M.Unbiased f θ) (α2 β2 γ2 : ℝ) :
    M.UnbiasedX row col α2 β2 γ2 f
      (θ + (γ2 - M.τ2) * ∑ j, f (grpData id j) + α2 * ∑ a, f (grpData row a)
        + β2 * ∑ b, f (grpData col b)) := by
  obtain ⟨Q, hQ, hE⟩ := hf
  refine ⟨Q, hQ, fun μ => ?_⟩
  rw [Ecov_obsCovX_eq, show M.E μ Q = θ from hE μ]
  simp only [hQ]

section CoreForm

noncomputable def crossedCov (row : J → A) (col : J → B) (w : J → T → ℝ) (N : Matrix J J ℝ)
    (α2 β2 γ2 : ℝ) (p q : J × T) : ℝ :=
  (if p.2 = q.2 then N p.1 q.1 / √(w p.1 p.2 * w q.1 q.2) else 0)
    + Crossed.levelCov row col α2 β2 γ2 p.1 q.1

noncomputable def crossedV (row : J → A) (col : J → B) (w : J → T → ℝ) :
    (J × J) ⊕ (Unit ⊕ (Unit ⊕ Unit)) → Matrix (J × T) (J × T) ℝ
  | .inl (i, j) => Matrix.of fun p q =>
      if p.2 = q.2 ∧ p.1 = i ∧ q.1 = j then 1 / √(w i p.2 * w j q.2) else 0
  | .inr (.inl _) => Matrix.of fun p q => if row p.1 = row q.1 then 1 else 0
  | .inr (.inr (.inl _)) => Matrix.of fun p q => if col p.1 = col q.1 then 1 else 0
  | .inr (.inr (.inr _)) => Matrix.of fun p q => if p.1 = q.1 then 1 else 0

def crossedParam (N : Matrix J J ℝ) (α2 β2 γ2 : ℝ) : (J × J) ⊕ (Unit ⊕ (Unit ⊕ Unit)) → ℝ
  | .inl (i, j) => N i j
  | .inr (.inl _) => α2
  | .inr (.inr (.inl _)) => β2
  | .inr (.inr (.inr _)) => γ2

omit [Fintype T] [Fintype A] [Fintype B] in
theorem crossedCov_eq_linCov (row : J → A) (col : J → B) (w : J → T → ℝ) (N : Matrix J J ℝ)
    (α2 β2 γ2 : ℝ) :
    crossedCov row col w N α2 β2 γ2 = Core.linCov (crossedV row col w) (crossedParam N α2 β2 γ2) := by
  funext p q
  obtain ⟨j, t⟩ := p
  obtain ⟨i, s⟩ := q
  simp only [Core.linCov, Fintype.sum_sum_type, Fintype.sum_prod_type, crossedV, crossedParam,
    Matrix.of_apply, crossedCov, Crossed.levelCov_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_unit, one_smul]
  by_cases hts : t = s
  · subst hts
    simp [ite_and, mul_ite, div_eq_mul_inv]
    ring
  · simp [hts]
    ring

/-! cohort forms -/

/-- The linear form `X ↦ Σₛ c(s) X(i, s)` on one cohort. -/
def cohortForm (i : J) (c : T → ℝ) : J × T → ℝ := fun p => if p.1 = i then c p.2 else 0

omit [DecidableEq T] in
lemma sum_cohortForm_mul (i : J) (c : T → ℝ) (X : J × T → ℝ) :
    ∑ p, cohortForm i c p * X p = ∑ s, c s * X (i, s) := by
  rw [Fintype.sum_prod_type, sum_eq_single i (fun k _ hk => by simp [cohortForm, hk]) (by simp)]
  simp [cohortForm]

omit [DecidableEq T] in
lemma sum_cohortForm (i : J) (c : T → ℝ) : ∑ p, cohortForm i c p = ∑ s, c s := by
  simpa using sum_cohortForm_mul i c (fun _ => 1)

omit [DecidableEq T] in
lemma sum_cohort_pair (i j : J) (c d : T → ℝ) (F : J × T → J × T → ℝ) :
    ∑ p, ∑ q, cohortForm i c p * cohortForm j d q * F p q
      = ∑ s, ∑ u, c s * d u * F (i, s) (j, u) := by
  rw [Fintype.sum_prod_type, sum_eq_single i (fun k _ hk => by simp [cohortForm, hk]) (by simp)]
  refine sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_prod_type, sum_eq_single j (fun l _ hl => by simp [cohortForm, hl]) (by simp)]
  simp [cohortForm]

/-- The coefficients of the residual `X(i,t) - μ̂ᵢ`: `δₛₜ - wᵢₛ/wᵢ*`. -/
noncomputable def cRes (w : J → T → ℝ) (i : J) (t s : T) : ℝ :=
  (if s = t then 1 else 0) - w i s / wtot w i

omit [Fintype J] [DecidableEq J] in
lemma sum_cRes (w : J → T → ℝ) {i : J} (hi : wtot w i ≠ 0) (t : T) : ∑ s, cRes w i t s = 0 := by
  simp only [cRes, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, ← sum_div]
  rw [show ∑ s, w i s = wtot w i from rfl, div_self hi, sub_self]

lemma sum_cohortForm_cRes (w : J → T → ℝ) (i : J) (t : T) (X : J × T → ℝ) :
    ∑ p, cohortForm i (cRes w i t) p * X p = X (i, t) - muHat w X i := by
  rw [sum_cohortForm_mul]
  simp only [cRes, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ,
    ite_true, muHat, div_mul_eq_mul_div]


variable (w : J → T → ℝ)

omit [Fintype A] [Fintype B] in
/-- **Same-period residual products** `E[(μᵢₜ - μ̂ᵢ)(μⱼₜ - μ̂ⱼ)]` for any noise table `N` and level variances. -/
theorem unbiasedMean_res {i j : J} (hi : wtot w i ≠ 0) (hj : wtot w j ≠ 0) (N : Matrix J J ℝ)
    (α2 β2 γ2 : ℝ) (t : T) :
    Core.UnbiasedMean (crossedCov row col w N α2 β2 γ2) (oneMean J T)
      (fun X => (X (i, t) - muHat w X i) * (X (j, t) - muHat w X j))
      (N i j * ∑ s, cRes w i t s * cRes w j t s / √(w i s * w j s)) := by
  refine (Core.unbiasedMean_mul (crossedCov row col w N α2 β2 γ2) (oneMean J T)
    (cohortForm i (cRes w i t)) (cohortForm j (cRes w j t))
    ((oneMean_mulVec_eq_zero _).2 (by rw [sum_cohortForm, sum_cRes w hi]))).congr
    (fun X => by rw [sum_cohortForm_cRes, sum_cohortForm_cRes]) ?_
  rw [sum_cohort_pair]
  simp only [crossedCov, mul_add, sum_add_distrib]
  have hL : ∑ s, ∑ u, cRes w i t s * cRes w j t u * Crossed.levelCov row col α2 β2 γ2 i j = 0 := by
    simp only [mul_assoc, ← mul_sum, ← sum_mul, sum_cRes w hj, zero_mul, mul_zero, sum_const_zero]
  rw [hL, add_zero, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
  ring


omit [Fintype J] [DecidableEq J] [Fintype A] [Fintype B] in
/-- The noise factor of `E[(μᵢₜ - μ̂ᵢ)(μⱼₜ - μ̂ⱼ)]` in closed form. -/
lemma sum_cRes_mul (hw : ∀ j t, 0 < w j t) [Nonempty T] (i j : J) (t : T) :
    ∑ s, cRes w i t s * cRes w j t s / √(w i s * w j s)
      = (1 - w i t / wtot w i - w j t / wtot w j) / √(w i t * w j t)
        + sqrtSum w i j / (wtot w i * wtot w j) := by
  have hi := (wtot_pos hw i).ne'
  have hj := (wtot_pos hw j).ne'
  have key : ∀ s, cRes w i t s * cRes w j t s / √(w i s * w j s)
      = (if s = t then (1 - w i t / wtot w i - w j t / wtot w j) / √(w i t * w j t) else 0)
        + √(w i s * w j s) / (wtot w i * wtot w j) := fun s => by
    have hr : 0 < √(w i s * w j s) := Real.sqrt_pos.mpr (mul_pos (hw i s) (hw j s))
    have hr2 : √(w i s * w j s) ^ 2 = w i s * w j s := Real.sq_sqrt (mul_pos (hw i s) (hw j s)).le
    by_cases hst : s = t
    · subst hst
      simp only [cRes, ite_true]
      field_simp
      rw [hr2]
      ring
    · simp only [cRes, hst, ite_false]
      field_simp
      nlinarith [hr2]
  simp only [key, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, ← sum_div, sqrtSum]


omit [Fintype A] [Fintype B] in
/-- **`Qᵢⱼ` on the crossed table**: `E Qᵢⱼ = Nᵢⱼ((T - 2) + Sᵢⱼ²/(wᵢ*wⱼ*))`, with `Nᵢⱼ = σᵢσⱼρᵢⱼ`
the noise table: the level variances and the mean cancel inside each cohort. -/
theorem qHat_unbiasedMean (hw : ∀ j t, 0 < w j t) [Nonempty T] (N : Matrix J J ℝ)
    (α2 β2 γ2 : ℝ) (i j : J) :
    Core.UnbiasedMean (crossedCov row col w N α2 β2 γ2) (oneMean J T)
      (fun X => qHat w X i j)
      (N i j * (((Fintype.card T : ℝ) - 2) + sqrtSum w i j ^ 2 / (wtot w i * wtot w j))) := by
  have hi := (wtot_pos hw i).ne'
  have hj := (wtot_pos hw j).ne'
  refine (Core.UnbiasedMean.sum univ fun t _ =>
    (unbiasedMean_res row col w hi hj N α2 β2 γ2 t).const_mul √(w i t * w j t)).congr
    (fun X => ?_) ?_
  · simp only [qHat]
    exact sum_congr rfl fun t _ => by ring
  have hS : ∑ t, √(w i t * w j t) * (N i j * ∑ s, cRes w i t s * cRes w j t s / √(w i s * w j s))
      = N i j * ∑ t, ((1 - w i t / wtot w i - w j t / wtot w j)
          + √(w i t * w j t) * (sqrtSum w i j / (wtot w i * wtot w j))) := by
    rw [mul_sum]
    refine sum_congr rfl fun t _ => ?_
    have hr : √(w i t * w j t) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos (hw i t) (hw j t))).ne'
    rw [sum_cRes_mul w hw i j t]
    field_simp
  rw [hS, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← sum_div, ← sum_div, ← sum_mul]
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]
  rw [show ∑ t, w i t = wtot w i from rfl, show ∑ t, w j t = wtot w j from rfl, div_self hi,
    div_self hj, show ∑ t, √(w i t * w j t) = sqrtSum w i j from rfl]
  congr 1
  ring


omit [Fintype J] [DecidableEq J] [DecidableEq T] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
lemma sqrtSum_pos (hw : ∀ j t, 0 < w j t) [Nonempty T] (i j : J) : 0 < sqrtSum w i j :=
  sum_pos (fun t _ => Real.sqrt_pos.mpr (mul_pos (hw i t) (hw j t))) univ_nonempty

omit [Fintype A] [Fintype B] in
/-- **`σ²ᵢⱼρᵢⱼ^` for any noise table and level variances** (`Core.UnbiasedMean`): with the noise
table `Nᵢⱼ` (the thesis: `σᵢσⱼρᵢⱼ`), `E σ²ᵢⱼρᵢⱼ^ = (Sᵢⱼ/(wᵢ*wⱼ*)) Nᵢⱼ`, the covariance of the
noise of `μ̂ᵢ, μ̂ⱼ`. -/
theorem sigRhoHat_unbiasedMean (hw : ∀ j t, 0 < w j t) (hT : 2 ≤ Fintype.card T)
    (N : Matrix J J ℝ) (α2 β2 γ2 : ℝ) (i j : J) :
    Core.UnbiasedMean (crossedCov row col w N α2 β2 γ2) (oneMean J T)
      (fun X => sigRhoHat w X i j) (sqrtSum w i j / (wtot w i * wtot w j) * N i j) := by
  have : Nonempty T := Fintype.card_pos_iff.mp (by omega)
  have hi := (wtot_pos hw i).ne'
  have hj := (wtot_pos hw j).ne'
  have hS := sqrtSum_pos w hw i j
  have hden : sqrtSum w i j + ((Fintype.card T : ℝ) - 2) * wtot w i * wtot w j / sqrtSum w i j
      ≠ 0 := by
    have h2 : (2 : ℝ) ≤ Fintype.card T := by exact_mod_cast hT
    have := (wtot_pos hw i); have := (wtot_pos hw j)
    positivity
  refine ((qHat_unbiasedMean row col w hw N α2 β2 γ2 i j).const_mul
    (sqrtSum w i j + ((Fintype.card T : ℝ) - 2) * wtot w i * wtot w j / sqrtSum w i j)⁻¹).congr
    (fun X => by simp only [sigRhoHat, qHat, div_eq_inv_mul]) ?_
  rw [inv_mul_eq_iff_eq_mul₀ hden]
  field_simp
  ring


/-- The cohort weights `aᵢₛ = wᵢₛ/wᵢ*` of `μ̂ᵢ`. -/
noncomputable def aw (w : J → T → ℝ) (i : J) (s : T) : ℝ := w i s / wtot w i

omit [Fintype J] [DecidableEq J] [DecidableEq T] in
lemma sum_aw (w : J → T → ℝ) {i : J} (hi : wtot w i ≠ 0) : ∑ s, aw w i s = 1 := by
  simp only [aw, ← sum_div]
  exact div_self hi

/-- **The covariance of two cohort means** `K = cov(μ̂ᵢ, μ̂ⱼ) = Sᵢⱼ/(wᵢ*wⱼ*) Nᵢⱼ + Lᵢⱼ` on the
crossed table: the noise of `μ̂ᵢ, μ̂ⱼ` plus the level covariance. -/
noncomputable def covMu (row : J → A) (col : J → B) (w : J → T → ℝ) (N : Matrix J J ℝ)
    (α2 β2 γ2 : ℝ) (i j : J) : ℝ :=
  sqrtSum w i j / (wtot w i * wtot w j) * N i j + Crossed.levelCov row col α2 β2 γ2 i j

omit [Fintype A] [Fintype B] in
lemma bil_cohort_aw (hw : ∀ j t, 0 < w j t) [Nonempty T] (N : Matrix J J ℝ) (α2 β2 γ2 : ℝ)
    (i j : J) :
    Core.bil (crossedCov row col w N α2 β2 γ2) (cohortForm i (aw w i)) (cohortForm j (aw w j))
      = covMu row col w N α2 β2 γ2 i j := by
  have hi := (wtot_pos hw i).ne'
  have hj := (wtot_pos hw j).ne'
  rw [Core.bil, sum_cohort_pair]
  simp only [crossedCov, mul_add, sum_add_distrib]
  have hL : ∑ s, ∑ u, aw w i s * aw w j u * Crossed.levelCov row col α2 β2 γ2 i j
      = Crossed.levelCov row col α2 β2 γ2 i j := by
    simp only [mul_assoc, ← mul_sum, ← sum_mul, sum_aw w hj, sum_aw w hi, one_mul]
  rw [hL, covMu]
  congr 1
  simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
  rw [sqrtSum, sum_div, sum_mul]
  refine sum_congr rfl fun s _ => ?_
  have hr : 0 < √(w i s * w j s) := Real.sqrt_pos.mpr (mul_pos (hw i s) (hw j s))
  have hr2 : √(w i s * w j s) ^ 2 = w i s * w j s := Real.sq_sqrt (mul_pos (hw i s) (hw j s)).le
  simp only [aw]
  field_simp
  rw [hr2]
  ring


omit [Fintype J] [DecidableEq J] [DecidableEq T] in
lemma sqrtSum_comm (w : J → T → ℝ) (i j : J) : sqrtSum w j i = sqrtSum w i j := by
  simp only [sqrtSum, mul_comm]

omit [Fintype A] [Fintype B] in
/-- **The squared difference of two cohort estimates** has expectation
`Kᵢᵢ + Kⱼⱼ - Kᵢⱼ - Kⱼᵢ` (`covMu`), for any noise table and level variances. -/
theorem muHat_sub_sq_unbiasedMean (hw : ∀ j t, 0 < w j t) [Nonempty T] (N : Matrix J J ℝ)
    (α2 β2 γ2 : ℝ) (i j : J) :
    Core.UnbiasedMean (crossedCov row col w N α2 β2 γ2) (oneMean J T)
      (fun X => (muHat w X i - muHat w X j) ^ 2)
      (covMu row col w N α2 β2 γ2 i i + covMu row col w N α2 β2 γ2 j j
        - covMu row col w N α2 β2 γ2 i j - covMu row col w N α2 β2 γ2 j i) := by
  have hi := (wtot_pos hw i).ne'
  have hj := (wtot_pos hw j).ne'
  have hlin : ∀ X : J × T → ℝ, ∑ p, (cohortForm i (aw w i) - cohortForm j (aw w j)) p * X p
      = muHat w X i - muHat w X j := fun X => by
    simp only [Pi.sub_apply, sub_mul, sum_sub_distrib, sum_cohortForm_mul]
    rfl
  refine (Core.unbiasedMean_mul (crossedCov row col w N α2 β2 γ2) (oneMean J T)
    (cohortForm i (aw w i) - cohortForm j (aw w j)) (cohortForm i (aw w i) - cohortForm j (aw w j))
    ((oneMean_mulVec_eq_zero _).2 (by
      simp only [Pi.sub_apply, sum_sub_distrib, sum_cohortForm, sum_aw w hi, sum_aw w hj,
        sub_self]))).congr (fun X => by rw [hlin, sq]) ?_
  show Core.bil _ _ _ = _
  rw [Core.bil_sub_sub, bil_cohort_aw row col w hw, bil_cohort_aw row col w hw,
    bil_cohort_aw row col w hw, bil_cohort_aw row col w hw]
  ring


omit [Fintype A] [Fintype B] in
/-- **The pair estimator, for any parameters** (`Core.UnbiasedMean`, `i ≠ j`, symmetric noise table
`N`): `P̂ᵢⱼ = (μ̂ᵢ - μ̂ⱼ)² - (σ²ᵢᵢρᵢᵢ^ + σ²ⱼⱼρⱼⱼ^ - 2σ²ᵢⱼρᵢⱼ^)` is unbiased for
`2γ² + 2α²[rows differ] + 2β²[columns differ]`: the noise cancels, only the levels remain. -/
theorem pairHat_unbiasedMean (hw : ∀ j t, 0 < w j t) (hT : 2 ≤ Fintype.card T)
    (N : Matrix J J ℝ) (hN : ∀ i j, N j i = N i j) (α2 β2 γ2 : ℝ) {i j : J} (hij : i ≠ j) :
    Core.UnbiasedMean (crossedCov row col w N α2 β2 γ2) (oneMean J T)
      (fun X => pairHat w X i j)
      (2 * γ2 + 2 * α2 * (if row i = row j then 0 else 1)
        + 2 * β2 * (if col i = col j then 0 else 1)) := by
  have : Nonempty T := Fintype.card_pos_iff.mp (by omega)
  have hs := sigRhoHat_unbiasedMean row col w hw hT N α2 β2 γ2
  refine ((muHat_sub_sq_unbiasedMean row col w hw N α2 β2 γ2 i j).add
    ((((hs i i).add (hs j j)).add ((hs i j).const_mul (-2))).const_mul (-1))).congr
    (fun X => by simp only [pairHat]; ring) ?_
  simp only [covMu, Crossed.levelCov_apply, sqrtSum_comm w j i, hN j i, mul_comm (wtot w j),
    eq_comm (a := j), eq_comm (a := row j), eq_comm (a := col j)]
  simp only [hij, ite_true, ite_false]
  split_ifs <;> ring


/-- Pairs in the same row, in different columns. -/
def sameRowPairs : Finset (J × J) :=
  (Finset.univ : Finset J).offDiag.filter fun p => row p.1 = row p.2 ∧ col p.1 ≠ col p.2

/-- Pairs in the same column, in different rows. -/
def sameColPairs : Finset (J × J) :=
  (Finset.univ : Finset J).offDiag.filter fun p => row p.1 ≠ row p.2 ∧ col p.1 = col p.2

/-- Pairs sharing neither row nor column. -/
def crossPairs : Finset (J × J) :=
  (Finset.univ : Finset J).offDiag.filter fun p => row p.1 ≠ row p.2 ∧ col p.1 ≠ col p.2

/-- A weighted pool `Σₚ aₚP̂ₚ` of the pair estimators over a set of ordered pairs. -/
noncomputable def pairPool (w : J → T → ℝ) (S : Finset (J × J)) (a : J × J → ℝ)
    (X : J × T → ℝ) : ℝ :=
  ∑ p ∈ S, a p * pairHat w X p.1 p.2

omit [Fintype A] [Fintype B] in
/-- A pool over pairs of one class, with weights summing to one, for any parameters
(`Core.UnbiasedMean`). -/
theorem pairPool_unbiasedMean (hw : ∀ j t, 0 < w j t) (hT : 2 ≤ Fintype.card T)
    (N : Matrix J J ℝ) (hN : ∀ i j, N j i = N i j) (α2 β2 γ2 : ℝ) {v : ℝ} (S : Finset (J × J))
    (hS : ∀ p ∈ S, p.1 ≠ p.2 ∧ 2 * γ2 + 2 * α2 * (if row p.1 = row p.2 then 0 else 1)
        + 2 * β2 * (if col p.1 = col p.2 then 0 else 1) = v) (a : J × J → ℝ)
    (ha : ∑ p ∈ S, a p = 1) :
    Core.UnbiasedMean (crossedCov row col w N α2 β2 γ2) (oneMean J T) (pairPool w S a) v := by
  refine (Core.UnbiasedMean.sum S fun p hp =>
    (pairHat_unbiasedMean row col w hw hT N hN α2 β2 γ2 (hS p hp).1).const_mul (a p)).congr
    (fun X => rfl) ?_
  rw [Finset.sum_congr rfl fun p hp => by rw [(hS p hp).2], ← Finset.sum_mul, ha, one_mul]

omit [Fintype A] [Fintype B] in
/-- Same row: the pool is unbiased for `2(β² + γ²)`, for any parameters (`Core.UnbiasedMean`). -/
theorem sameRowPool_unbiasedMean (hw : ∀ j t, 0 < w j t) (hT : 2 ≤ Fintype.card T)
    (N : Matrix J J ℝ) (hN : ∀ i j, N j i = N i j) (α2 β2 γ2 : ℝ) (a : J × J → ℝ)
    (ha : ∑ p ∈ sameRowPairs row col, a p = 1) :
    Core.UnbiasedMean (crossedCov row col w N α2 β2 γ2) (oneMean J T)
      (pairPool w (sameRowPairs row col) a) (2 * (β2 + γ2)) :=
  pairPool_unbiasedMean row col w hw hT N hN α2 β2 γ2 _ (fun p hp => by
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hp
    refine ⟨(Finset.mem_offDiag.mp h1).2.2, ?_⟩
    simp only [h2, h3, ite_true, ite_false]; ring) a ha

omit [Fintype A] [Fintype B] in
/-- Same column: the pool is unbiased for `2(α² + γ²)`, for any parameters. -/
theorem sameColPool_unbiasedMean (hw : ∀ j t, 0 < w j t) (hT : 2 ≤ Fintype.card T)
    (N : Matrix J J ℝ) (hN : ∀ i j, N j i = N i j) (α2 β2 γ2 : ℝ) (a : J × J → ℝ)
    (ha : ∑ p ∈ sameColPairs row col, a p = 1) :
    Core.UnbiasedMean (crossedCov row col w N α2 β2 γ2) (oneMean J T)
      (pairPool w (sameColPairs row col) a) (2 * (α2 + γ2)) :=
  pairPool_unbiasedMean row col w hw hT N hN α2 β2 γ2 _ (fun p hp => by
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hp
    refine ⟨(Finset.mem_offDiag.mp h1).2.2, ?_⟩
    simp only [h2, h3, ite_true, ite_false]; ring) a ha

omit [Fintype A] [Fintype B] in
/-- Neither: the pool is unbiased for `2(α² + β² + γ²)`, for any parameters. -/
theorem crossPool_unbiasedMean (hw : ∀ j t, 0 < w j t) (hT : 2 ≤ Fintype.card T)
    (N : Matrix J J ℝ) (hN : ∀ i j, N j i = N i j) (α2 β2 γ2 : ℝ) (a : J × J → ℝ)
    (ha : ∑ p ∈ crossPairs row col, a p = 1) :
    Core.UnbiasedMean (crossedCov row col w N α2 β2 γ2) (oneMean J T)
      (pairPool w (crossPairs row col) a) (2 * (α2 + β2 + γ2)) :=
  pairPool_unbiasedMean row col w hw hT N hN α2 β2 γ2 _ (fun p hp => by
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hp
    refine ⟨(Finset.mem_offDiag.mp h1).2.2, ?_⟩
    simp only [h2, h3, ite_false]; ring) a ha

omit [Fintype A] [Fintype B] in
/-- **The three variances are identified, for any parameters** (`Core.UnbiasedMean`): with weights
`r`, `c`, `n` summing to one on the same-row, same-column and neither pairs,
`α̂² = (P̂_n - P̂_r)/2`, `β̂² = (P̂_n - P̂_c)/2`, `γ̂² = (P̂_r + P̂_c - P̂_n)/2` are unbiased for
`α²`, `β²`, `γ²`, whatever the noise table. -/
theorem crossed_unbiasedMean (hw : ∀ j t, 0 < w j t) (hT : 2 ≤ Fintype.card T)
    (N : Matrix J J ℝ) (hN : ∀ i j, N j i = N i j) (α2 β2 γ2 : ℝ) (r c n : J × J → ℝ)
    (hr : ∑ p ∈ sameRowPairs row col, r p = 1) (hc : ∑ p ∈ sameColPairs row col, c p = 1)
    (hn : ∑ p ∈ crossPairs row col, n p = 1) :
    Core.UnbiasedMean (crossedCov row col w N α2 β2 γ2) (oneMean J T)
        (fun X => (pairPool w (crossPairs row col) n X - pairPool w (sameRowPairs row col) r X) / 2)
        α2
      ∧ Core.UnbiasedMean (crossedCov row col w N α2 β2 γ2) (oneMean J T)
        (fun X => (pairPool w (crossPairs row col) n X - pairPool w (sameColPairs row col) c X) / 2)
        β2
      ∧ Core.UnbiasedMean (crossedCov row col w N α2 β2 γ2) (oneMean J T)
        (fun X => (pairPool w (sameRowPairs row col) r X + pairPool w (sameColPairs row col) c X
          - pairPool w (crossPairs row col) n X) / 2) γ2 := by
  have hR := sameRowPool_unbiasedMean row col w hw hT N hN α2 β2 γ2 r hr
  have hC := sameColPool_unbiasedMean row col w hw hT N hN α2 β2 γ2 c hc
  have hN' := crossPool_unbiasedMean row col w hw hT N hN α2 β2 γ2 n hn
  refine ⟨((hN'.add (hR.const_mul (-1))).const_mul (1 / 2)).congr (fun X => by ring) (by ring),
    ((hN'.add (hC.const_mul (-1))).const_mul (1 / 2)).congr (fun X => by ring) (by ring),
    (((hR.add hC).add (hN'.const_mul (-1))).const_mul (1 / 2)).congr (fun X => by ring) (by ring)⟩

/-! ### The analysis-of-variance statistics of Dannenburg and Goulet

Goulet (1998, eqs. (67)–(69), from Dannenburg 1995) estimates the crossed variances from
volume-weighted sums of squares of the cell estimates about their weighted mean, minus a noise
correction. For a set `S` of cells with volumes `uₖ = Σₜ wₖₜ`, `U = Σ_S uₖ`, and noise estimates
`v̂ₖ` of `Var(noise of μ̂ₖ) = σ²ₖₖρₖₖ`, the statistic is

  `G = Σ_S (uₖ/U)(μ̂ₖ - μ̄)² - Σ_S (uₖ/U)(1 - uₖ/U)v̂ₖ`

(with `v̂ₖ = ŝ²/uₖ` the correction is Goulet's `(|S| - 1)ŝ²/U`). It is the pool of the pairs
`(μ̂ₖ - μ̂ₗ)² - v̂ₖ - v̂ₗ` with weights `uₖuₗ/(2U²)` (`Finset.sum_mul_sq_sub_noise_eq_pairs`), whose noise
correction omits the cross term `+2σ²ₖₗρₖₗ` of the pair estimator `P̂ₖₗ`. -/

/-- The analysis-of-variance statistic of crossed-classification credibility for a set `S` of
cells, with noise estimates `v`. -/
noncomputable def anovaStat (w : J → T → ℝ) (S : Finset J) (v : J → (J × T → ℝ) → ℝ)
    (X : J × T → ℝ) : ℝ :=
  ∑ k ∈ S, wtot w k / (∑ l ∈ S, wtot w l)
      * (muHat w X k - ∑ l ∈ S, wtot w l / (∑ l ∈ S, wtot w l) * muHat w X l) ^ 2
    - ∑ k ∈ S, wtot w k / (∑ l ∈ S, wtot w l) * (1 - wtot w k / ∑ l ∈ S, wtot w l) * v k X

omit [Fintype A] [Fintype B] in
/-- **The exact expectation of the ANOVA statistic, for any parameters** (`Core.UnbiasedMean`):
with `cₖₗ = uₖuₗ/(2U²)` and the covariance `Cₖₗ = (Sₖₗ/(uₖuₗ))Nₖₗ` of the noise of `μ̂ₖ, μ̂ₗ`,
`E G = Σ_{k ≠ l ∈ S} cₖₗ (2γ² + 2α²[rows differ] + 2β²[columns differ] - 2Cₖₗ)`, for any
unbiased noise estimates `v̂ₖ`. -/
theorem anovaStat_unbiasedMean (hw : ∀ j t, 0 < w j t) (hT : 2 ≤ Fintype.card T)
    (N : Matrix J J ℝ) (hN : ∀ i j, N j i = N i j) (α2 β2 γ2 : ℝ) (S : Finset J)
    (hS : S.Nonempty) (v : J → (J × T → ℝ) → ℝ)
    (hv : ∀ k, Core.UnbiasedMean (crossedCov row col w N α2 β2 γ2) (oneMean J T) (v k)
      (sqrtSum w k k / (wtot w k * wtot w k) * N k k)) :
    Core.UnbiasedMean (crossedCov row col w N α2 β2 γ2) (oneMean J T) (anovaStat w S v)
      (∑ p ∈ S.offDiag, wtot w p.1 * wtot w p.2 / (2 * (∑ l ∈ S, wtot w l) ^ 2)
        * (2 * γ2 + 2 * α2 * (if row p.1 = row p.2 then 0 else 1)
          + 2 * β2 * (if col p.1 = col p.2 then 0 else 1)
          - 2 * (sqrtSum w p.1 p.2 / (wtot w p.1 * wtot w p.2) * N p.1 p.2))) := by
  have : Nonempty T := Fintype.card_pos_iff.mp (by omega)
  have hU : ∑ l ∈ S, wtot w l ≠ 0 :=
    (Finset.sum_pos (fun l _ => wtot_pos hw l) hS).ne'
  have hs := sigRhoHat_unbiasedMean row col w hw hT N α2 β2 γ2
  refine (Core.UnbiasedMean.sum S.offDiag fun p hp =>
    ((((pairHat_unbiasedMean row col w hw hT N hN α2 β2 γ2
        (Finset.mem_offDiag.mp hp).2.2).add
      ((hs p.1 p.1).add ((hv p.1).const_mul (-1)))).add
      ((hs p.2 p.2).add ((hv p.2).const_mul (-1)))).add
      ((hs p.1 p.2).const_mul (-2))).const_mul
      (wtot w p.1 * wtot w p.2 / (2 * (∑ l ∈ S, wtot w l) ^ 2))).congr (fun X => ?_) ?_
  · rw [anovaStat, Finset.sum_mul_sq_sub_noise_eq_pairs S (wtot w) (fun k => muHat w X k)
      (fun k => v k X) hU]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [pairHat]
    ring
  · exact Finset.sum_congr rfl fun p _ => by ring

end CoreForm

/-! ### Back to the thesis: the Model theorems are the Core ones at the thesis noise table

With `σⱼₜ = σⱼ/√wⱼₜ` the table `obsCovX` is `crossedCov` at the noise table `Nᵢⱼ = σᵢσⱼρᵢⱼ`
(`obsCovX_eq_crossedCov`), so `UnbiasedX` is `Core.UnbiasedMean` there (`unbiasedX_iff_mean`) and
every theorem below is a one-line use of its Core version above, the value `σ²ᵢⱼρᵢⱼ =
(Sᵢⱼ/(wᵢ*wⱼ*))σᵢσⱼρᵢⱼ` being eq. (37) (`σ2ρ_special`). -/

variable {w : J → T → ℝ} (sig : J → ℝ) (hw : ∀ j t, 0 < w j t)
  (hσ : ∀ j t, M.σ j t = sig j / √(w j t))
include hw hσ

omit [Fintype J] [Fintype T] [Fintype A] [Fintype B] in
/-- **The crossed table is `crossedCov` at the thesis noise table** `Nᵢⱼ = σᵢσⱼρᵢⱼ`
(`σⱼₜ = σⱼ/√wⱼₜ`, §2.8). -/
lemma obsCovX_eq_crossedCov (α2 β2 γ2 : ℝ) (p q : J × T) :
    M.obsCovX row col α2 β2 γ2 p.1 q.1 p.2 q.2
      = crossedCov row col w (Matrix.of fun i j => sig i * sig j * M.ρ i j) α2 β2 γ2 p q := by
  simp only [obsCovX, crossedCov, Matrix.of_apply, hσ]
  by_cases h : p.2 = q.2
  · simp only [h, ite_true, mul_one]
    rw [Real.sqrt_mul (hw _ _).le]
    have := Real.sqrt_pos.mpr (hw p.1 q.2)
    have := Real.sqrt_pos.mpr (hw q.1 q.2)
    field_simp
  · simp [h]

omit hw hσ [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T] in
/-- The thesis noise table `σᵢσⱼρᵢⱼ` is symmetric. -/
lemma noiseTable_symm (i j : J) :
    (Matrix.of fun i j => sig i * sig j * M.ρ i j) j i
      = (Matrix.of fun i j => sig i * sig j * M.ρ i j) i j := by
  simp only [Matrix.of_apply, M.ρ_symm j i]
  ring

omit [Fintype A] [Fintype B] in
/-- **`UnbiasedX` is `Core.UnbiasedMean`** for the table `crossedCov` at the thesis noise table
and the design of one mean. -/
theorem unbiasedX_iff_mean (α2 β2 γ2 : ℝ) {f : (J × T → ℝ) → ℝ} {θ : ℝ} :
    M.UnbiasedX row col α2 β2 γ2 f θ ↔
      Core.UnbiasedMean (crossedCov row col w (Matrix.of fun i j => sig i * sig j * M.ρ i j)
        α2 β2 γ2) (oneMean J T) f θ := by
  have h : (fun p q : J × T => M.obsCovX row col α2 β2 γ2 p.1 q.1 p.2 q.2)
      = crossedCov row col w (Matrix.of fun i j => sig i * sig j * M.ρ i j) α2 β2 γ2 :=
    funext fun p => funext fun q => M.obsCovX_eq_crossedCov row col sig hw hσ α2 β2 γ2 p q
  unfold UnbiasedX
  rw [h]
  exact Model.unbiasedCov_iff_unbiasedMean

omit [Fintype A] [Fintype B] in
/-- With crossed levels `σ²ᵢⱼρᵢⱼ^` is still unbiased: the levels cancel within a cohort. -/
theorem sigRhoHat_unbiasedX (hT : 2 ≤ Fintype.card T) (α2 β2 γ2 : ℝ) (i j : J) :
    M.UnbiasedX row col α2 β2 γ2 (fun X => sigRhoHat w X i j) (M.σ2 i j * M.ρ i j) :=
  ((M.unbiasedX_iff_mean row col sig hw hσ α2 β2 γ2).2
    (sigRhoHat_unbiasedMean row col w hw hT _ α2 β2 γ2 i j)).congr (fun _ => rfl)
    (by rw [M.σ2ρ_special sig hw hσ]; rfl)

omit [Fintype A] [Fintype B] in
/-- **The pair estimator with crossed levels** (`i ≠ j`): `P̂ᵢⱼ` is unbiased for
`2γ² + 2α²[row i ≠ row j] + 2β²[col i ≠ col j]`. -/
theorem pairHat_unbiasedX (hT : 2 ≤ Fintype.card T) (α2 β2 γ2 : ℝ) {i j : J} (hij : i ≠ j) :
    M.UnbiasedX row col α2 β2 γ2 (fun X => pairHat w X i j)
      (2 * γ2 + 2 * α2 * (if row i = row j then 0 else 1)
        + 2 * β2 * (if col i = col j then 0 else 1)) :=
  (M.unbiasedX_iff_mean row col sig hw hσ α2 β2 γ2).2
    (pairHat_unbiasedMean row col w hw hT _ (M.noiseTable_symm sig) α2 β2 γ2 hij)

omit [Fintype A] [Fintype B] in
/-- A pool over pairs of one class, with weights summing to one, is unbiased for the class's
value `v`. -/
lemma pairPool_unbiasedX (hT : 2 ≤ Fintype.card T) (α2 β2 γ2 : ℝ) {v : ℝ} (S : Finset (J × J))
    (hS : ∀ p ∈ S, p.1 ≠ p.2 ∧ 2 * γ2 + 2 * α2 * (if row p.1 = row p.2 then 0 else 1)
        + 2 * β2 * (if col p.1 = col p.2 then 0 else 1) = v) (a : J × J → ℝ) (ha : ∑ p ∈ S, a p = 1) :
    M.UnbiasedX row col α2 β2 γ2 (pairPool w S a) v :=
  (M.unbiasedX_iff_mean row col sig hw hσ α2 β2 γ2).2
    (pairPool_unbiasedMean row col w hw hT _ (M.noiseTable_symm sig) α2 β2 γ2 S hS a ha)

omit [Fintype A] [Fintype B] in
/-- Same row: the pool is unbiased for `2(β² + γ²)`. -/
theorem sameRowPool_unbiasedX (hT : 2 ≤ Fintype.card T) (α2 β2 γ2 : ℝ) (a : J × J → ℝ)
    (ha : ∑ p ∈ sameRowPairs row col, a p = 1) :
    M.UnbiasedX row col α2 β2 γ2 (pairPool w (sameRowPairs row col) a) (2 * (β2 + γ2)) :=
  (M.unbiasedX_iff_mean row col sig hw hσ α2 β2 γ2).2
    (sameRowPool_unbiasedMean row col w hw hT _ (M.noiseTable_symm sig) α2 β2 γ2 a ha)

omit [Fintype A] [Fintype B] in
/-- Same column: the pool is unbiased for `2(α² + γ²)`. -/
theorem sameColPool_unbiasedX (hT : 2 ≤ Fintype.card T) (α2 β2 γ2 : ℝ) (a : J × J → ℝ)
    (ha : ∑ p ∈ sameColPairs row col, a p = 1) :
    M.UnbiasedX row col α2 β2 γ2 (pairPool w (sameColPairs row col) a) (2 * (α2 + γ2)) :=
  (M.unbiasedX_iff_mean row col sig hw hσ α2 β2 γ2).2
    (sameColPool_unbiasedMean row col w hw hT _ (M.noiseTable_symm sig) α2 β2 γ2 a ha)

omit [Fintype A] [Fintype B] in
/-- Neither: the pool is unbiased for `2(α² + β² + γ²)`. -/
theorem crossPool_unbiasedX (hT : 2 ≤ Fintype.card T) (α2 β2 γ2 : ℝ) (a : J × J → ℝ)
    (ha : ∑ p ∈ crossPairs row col, a p = 1) :
    M.UnbiasedX row col α2 β2 γ2 (pairPool w (crossPairs row col) a) (2 * (α2 + β2 + γ2)) :=
  (M.unbiasedX_iff_mean row col sig hw hσ α2 β2 γ2).2
    (crossPool_unbiasedMean row col w hw hT _ (M.noiseTable_symm sig) α2 β2 γ2 a ha)

omit [Fintype A] [Fintype B] in
/-- **The three variances are identified.** With weights `r`, `c`, `n` summing to one on the
same-row, same-column and neither pairs (any weights: equal, volume-based, …),

  `α̂² = (P̂_n - P̂_r)/2`, `β̂² = (P̂_n - P̂_c)/2`, `γ̂² = (P̂_r + P̂_c - P̂_n)/2`

are unbiased for `α²`, `β²`, `γ²`, whatever the mean and the noise correlations. -/
theorem crossed_unbiasedX (hT : 2 ≤ Fintype.card T) (α2 β2 γ2 : ℝ) (r c n : J × J → ℝ)
    (hr : ∑ p ∈ sameRowPairs row col, r p = 1) (hc : ∑ p ∈ sameColPairs row col, c p = 1)
    (hn : ∑ p ∈ crossPairs row col, n p = 1) :
    M.UnbiasedX row col α2 β2 γ2
        (fun X => (pairPool w (crossPairs row col) n X - pairPool w (sameRowPairs row col) r X) / 2) α2
      ∧ M.UnbiasedX row col α2 β2 γ2
        (fun X => (pairPool w (crossPairs row col) n X - pairPool w (sameColPairs row col) c X) / 2) β2
      ∧ M.UnbiasedX row col α2 β2 γ2
        (fun X => (pairPool w (sameRowPairs row col) r X + pairPool w (sameColPairs row col) c X
          - pairPool w (crossPairs row col) n X) / 2) γ2 := by
  obtain ⟨h1, h2, h3⟩ := crossed_unbiasedMean row col w hw hT _ (M.noiseTable_symm sig) α2 β2 γ2
    r c n hr hc hn
  exact ⟨(M.unbiasedX_iff_mean row col sig hw hσ α2 β2 γ2).2 h1,
    (M.unbiasedX_iff_mean row col sig hw hσ α2 β2 γ2).2 h2,
    (M.unbiasedX_iff_mean row col sig hw hσ α2 β2 γ2).2 h3⟩

omit [Fintype A] [Fintype B] in
/-- **The exact expectation of the ANOVA statistic** with crossed levels and any noise
correlations: with `cₖₗ = uₖuₗ/(2U²)`,

  `E G = Σ_{k ≠ l ∈ S} cₖₗ (2γ² + 2α²[rows differ] + 2β²[columns differ] - 2σ²ₖₗρₖₗ)`,

for any unbiased noise estimates `v̂ₖ`. -/
theorem anovaStat_unbiasedX (hT : 2 ≤ Fintype.card T) (α2 β2 γ2 : ℝ) (S : Finset J)
    (hS : S.Nonempty) (v : J → (J × T → ℝ) → ℝ)
    (hv : ∀ k, M.UnbiasedX row col α2 β2 γ2 (v k) (M.σ2 k k * M.ρ k k)) :
    M.UnbiasedX row col α2 β2 γ2 (anovaStat w S v)
      (∑ p ∈ S.offDiag, wtot w p.1 * wtot w p.2 / (2 * (∑ l ∈ S, wtot w l) ^ 2)
        * (2 * γ2 + 2 * α2 * (if row p.1 = row p.2 then 0 else 1)
          + 2 * β2 * (if col p.1 = col p.2 then 0 else 1) - 2 * (M.σ2 p.1 p.2 * M.ρ p.1 p.2))) := by
  have h := anovaStat_unbiasedMean row col w hw hT _ (M.noiseTable_symm sig) α2 β2 γ2 S hS v
    (fun k => ((M.unbiasedX_iff_mean row col sig hw hσ α2 β2 γ2).1 (hv k)).congr (fun _ => rfl)
      (by rw [M.σ2ρ_special sig hw hσ]; rfl))
  refine ((M.unbiasedX_iff_mean row col sig hw hσ α2 β2 γ2).2 h).congr (fun _ => rfl) ?_
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [M.σ2ρ_special sig hw hσ]
  rfl

omit [Fintype J] [DecidableEq T] hw hσ in
/-- `Σ_{k ≠ l ∈ S} uₖuₗ/U² = 1 - Σ_S (uₖ/U)²`. -/
lemma sum_offDiag_wtot (S : Finset J) (hU : ∑ l ∈ S, wtot w l ≠ 0) :
    ∑ p ∈ S.offDiag, wtot w p.1 * wtot w p.2 / (∑ l ∈ S, wtot w l) ^ 2
      = 1 - ∑ k ∈ S, (wtot w k / ∑ l ∈ S, wtot w l) ^ 2 := by
  rw [Finset.sum_offDiag_eq S fun a b => wtot w a * wtot w b / (∑ l ∈ S, wtot w l) ^ 2]
  simp only [← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul, div_pow]
  field_simp

omit [Fintype A] [Fintype B] in
/-- **Goulet's within-row equation, exactly, and its bias under correlated noise** (Finding 42).
If the cells of `S` lie in one row, in different columns, the ANOVA statistic has expectation

  `(β² + γ²)(1 - Σ_S (uₖ/U)²) - Σ_{k ≠ l ∈ S} (uₖuₗ/U²) σ²ₖₗρₖₗ`.

The first term is Goulet's eq. (67) (two-way); the second is missing from it: noise correlated
across cells in the same period biases the statistic, downward when the correlations are
positive. -/
theorem anovaStat_row_unbiasedX (hT : 2 ≤ Fintype.card T) (α2 β2 γ2 : ℝ) (S : Finset J)
    (hS : S.Nonempty) (hrow : ∀ k ∈ S, ∀ l ∈ S, k ≠ l → row k = row l ∧ col k ≠ col l)
    (v : J → (J × T → ℝ) → ℝ)
    (hv : ∀ k, M.UnbiasedX row col α2 β2 γ2 (v k) (M.σ2 k k * M.ρ k k)) :
    M.UnbiasedX row col α2 β2 γ2 (anovaStat w S v)
      ((β2 + γ2) * (1 - ∑ k ∈ S, (wtot w k / ∑ l ∈ S, wtot w l) ^ 2)
        - ∑ p ∈ S.offDiag, wtot w p.1 * wtot w p.2 / (∑ l ∈ S, wtot w l) ^ 2
          * (M.σ2 p.1 p.2 * M.ρ p.1 p.2)) := by
  have : Nonempty T := Fintype.card_pos_iff.mp (by omega)
  have hU : ∑ l ∈ S, wtot w l ≠ 0 :=
    (Finset.sum_pos (fun l _ => wtot_pos hw l) hS).ne'
  refine (M.anovaStat_unbiasedX row col sig hw hσ hT α2 β2 γ2 S hS v hv).congr (fun _ => rfl) ?_
  rw [← sum_offDiag_wtot S hU, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.mp hp
  obtain ⟨hr, hc⟩ := hrow p.1 h1 p.2 h2 h3
  simp only [hr, hc, ite_true, ite_false]
  field_simp
  ring

omit [Fintype A] [Fintype B] in
/-- …so with noise uncorrelated across the cells of `S` the ANOVA statistic is unbiased for
Goulet's `(β² + γ²)(1 - Σ_S (uₖ/U)²)`: the exact match with eq. (67). -/
theorem anovaStat_row_unbiasedX_of_uncorr (hT : 2 ≤ Fintype.card T) (α2 β2 γ2 : ℝ)
    (S : Finset J) (hS : S.Nonempty)
    (hrow : ∀ k ∈ S, ∀ l ∈ S, k ≠ l → row k = row l ∧ col k ≠ col l)
    (hρ : ∀ k ∈ S, ∀ l ∈ S, k ≠ l → M.ρ k l = 0) (v : J → (J × T → ℝ) → ℝ)
    (hv : ∀ k, M.UnbiasedX row col α2 β2 γ2 (v k) (M.σ2 k k * M.ρ k k)) :
    M.UnbiasedX row col α2 β2 γ2 (anovaStat w S v)
      ((β2 + γ2) * (1 - ∑ k ∈ S, (wtot w k / ∑ l ∈ S, wtot w l) ^ 2)) := by
  refine (M.anovaStat_row_unbiasedX row col sig hw hσ hT α2 β2 γ2 S hS hrow v hv).congr
    (fun _ => rfl) ?_
  rw [Finset.sum_eq_zero (s := S.offDiag) fun p hp => by
    obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.mp hp
    rw [hρ p.1 h1 p.2 h2 h3, mul_zero, mul_zero], sub_zero]


/-- The volume of the cells of `S` in group `g` (a row or a column): `U_g = Σ_{k ∈ S, g(k) = g} uₖ`. -/
noncomputable def grpVolume {G : Type*} (w : J → T → ℝ) (S : Finset J) (grp : J → G)
    [DecidableEq G] (g : G) : ℝ :=
  ∑ k ∈ S, if grp k = g then wtot w k else 0

omit [Fintype J] [DecidableEq T] hw hσ in
omit [DecidableEq J] in
/-- `Σ_g U_g² = Σ_{k, l ∈ S} uₖuₗ[g(k) = g(l)]`. -/
lemma sum_grpVolume_sq {G : Type*} [Fintype G] [DecidableEq G] (S : Finset J) (grp : J → G) :
    ∑ g, grpVolume w S grp g ^ 2
      = ∑ a ∈ S, ∑ b ∈ S, wtot w a * wtot w b * (if grp a = grp b then 1 else 0) := by
  simp only [grpVolume, sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : grp a = grp b
  · simp [h]
  · simp only [h, ite_false, mul_zero]
    refine Finset.sum_eq_zero fun g _ => ?_
    by_cases ha : grp a = g
    · have : ¬grp b = g := fun e => h (ha.trans e.symm)
      simp [ha, this]
    · simp [ha]

omit [Fintype J] [DecidableEq T] hw hσ in
/-- The weighted share of pairs in different groups: `Σ_{k ≠ l ∈ S} uₖuₗ[g(k) ≠ g(l)]/U²
= 1 - Σ_g (U_g/U)²`. -/
lemma sum_offDiag_wtot_ne {G : Type*} [Fintype G] [DecidableEq G] (S : Finset J)
    (grp : J → G) (hU : ∑ l ∈ S, wtot w l ≠ 0) :
    ∑ p ∈ S.offDiag, wtot w p.1 * wtot w p.2 / (∑ l ∈ S, wtot w l) ^ 2
        * (if grp p.1 = grp p.2 then 0 else 1)
      = 1 - ∑ g, (grpVolume w S grp g / ∑ l ∈ S, wtot w l) ^ 2 := by
  rw [Finset.sum_offDiag_eq S fun a b => wtot w a * wtot w b / (∑ l ∈ S, wtot w l) ^ 2
    * (if grp a = grp b then 0 else 1)]
  simp only [div_pow, ← Finset.sum_div, sum_grpVolume_sq, ite_true, mul_zero,
    Finset.sum_const_zero, sub_zero]
  have : ∀ a b, wtot w a * wtot w b / (∑ l ∈ S, wtot w l) ^ 2 * (if grp a = grp b then 0 else 1)
      = (wtot w a * wtot w b - wtot w a * wtot w b * (if grp a = grp b then 1 else 0))
        / (∑ l ∈ S, wtot w l) ^ 2 := fun a b => by split_ifs <;> ring
  simp only [this, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  field_simp

/-- **Goulet's grand equation (69), two-way, and its bias** (Finding 42). For any nonempty set `S`
of cells, the ANOVA statistic about the grand mean has expectation

  `α²(1 - Σₐ(U_a/U)²) + β²(1 - Σ_b(U_b/U)²) + γ²(1 - Σₖ(uₖ/U)²) - Σ_{k ≠ l}(uₖuₗ/U²)σ²ₖₗρₖₗ`,

`U_a`, `U_b` the row and column volumes. The first three terms are eq. (69) (two-way); the last is
the bias of correlated noise. -/
theorem anovaStat_grand_unbiasedX (hT : 2 ≤ Fintype.card T) (α2 β2 γ2 : ℝ) (S : Finset J)
    (hS : S.Nonempty) (v : J → (J × T → ℝ) → ℝ)
    (hv : ∀ k, M.UnbiasedX row col α2 β2 γ2 (v k) (M.σ2 k k * M.ρ k k)) :
    M.UnbiasedX row col α2 β2 γ2 (anovaStat w S v)
      (α2 * (1 - ∑ a, (grpVolume w S row a / ∑ l ∈ S, wtot w l) ^ 2)
        + β2 * (1 - ∑ b, (grpVolume w S col b / ∑ l ∈ S, wtot w l) ^ 2)
        + γ2 * (1 - ∑ k ∈ S, (wtot w k / ∑ l ∈ S, wtot w l) ^ 2)
        - ∑ p ∈ S.offDiag, wtot w p.1 * wtot w p.2 / (∑ l ∈ S, wtot w l) ^ 2
          * (M.σ2 p.1 p.2 * M.ρ p.1 p.2)) := by
  have : Nonempty T := Fintype.card_pos_iff.mp (by omega)
  have hU : ∑ l ∈ S, wtot w l ≠ 0 :=
    (Finset.sum_pos (fun l _ => wtot_pos hw l) hS).ne'
  refine (M.anovaStat_unbiasedX row col sig hw hσ hT α2 β2 γ2 S hS v hv).congr (fun _ => rfl) ?_
  rw [← sum_offDiag_wtot_ne S row hU, ← sum_offDiag_wtot_ne S col hU, ← sum_offDiag_wtot S hU,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  field_simp
  ring

/-- …so with noise uncorrelated across the cells of `S` the grand statistic is unbiased for
Goulet's eq. (69) (two-way) exactly. -/
theorem anovaStat_grand_unbiasedX_of_uncorr (hT : 2 ≤ Fintype.card T) (α2 β2 γ2 : ℝ)
    (S : Finset J) (hS : S.Nonempty) (hρ : ∀ k ∈ S, ∀ l ∈ S, k ≠ l → M.ρ k l = 0)
    (v : J → (J × T → ℝ) → ℝ)
    (hv : ∀ k, M.UnbiasedX row col α2 β2 γ2 (v k) (M.σ2 k k * M.ρ k k)) :
    M.UnbiasedX row col α2 β2 γ2 (anovaStat w S v)
      (α2 * (1 - ∑ a, (grpVolume w S row a / ∑ l ∈ S, wtot w l) ^ 2)
        + β2 * (1 - ∑ b, (grpVolume w S col b / ∑ l ∈ S, wtot w l) ^ 2)
        + γ2 * (1 - ∑ k ∈ S, (wtot w k / ∑ l ∈ S, wtot w l) ^ 2)) := by
  refine (M.anovaStat_grand_unbiasedX row col sig hw hσ hT α2 β2 γ2 S hS v hv).congr
    (fun _ => rfl) ?_
  rw [Finset.sum_eq_zero (s := S.offDiag) fun p hp => by
    obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.mp hp
    rw [hρ p.1 h1 p.2 h2 h3, mul_zero, mul_zero], sub_zero]

end Model

end Credibility
