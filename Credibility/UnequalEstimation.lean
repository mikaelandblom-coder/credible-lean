import Credibility.Unequal
import Credibility.Expectation
import Credibility.Balance

/-!
# Unequal lengths: parameter estimation and balance (§2.8, §2.9)

The estimators of `Unequal.lean`'s model with cohort `j` observed only in `Tⱼ`, and
the balance property. See `notes/unequal-lengths.md`.
-/

open Finset Matrix

namespace Credibility

namespace Unequal

variable {J T : Type*} [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T]
variable (M : Unequal J T)

/-! ### Parameter estimation (§2.8) with unequal lengths -/

/-- `f` reads only observed cells `(j, t)`, `t ∈ Tⱼ`. -/
def Observed (f : (J × T → ℝ) → ℝ) : Prop :=
  ∀ X Y : J × T → ℝ, (∀ j, ∀ t ∈ M.obs j, X (j, t) = Y (j, t)) → f X = f Y

/-- The display before (37), for a shared period `t ∈ Tᵢⱼ`:
`E[(μᵢₜ - μ̂ᵢ)(μⱼₜ - μ̂ⱼ)] = (1 - aᵢₜ - aⱼₜ)σᵢₜσⱼₜρᵢⱼ + σ²ᵢⱼρᵢⱼ`. The algebra holds
for any `t`; `t ∈ Tᵢⱼ` is what makes both factors observed. -/
theorem unbiased_dev (i j : J) {t : T} (_ht : t ∈ M.overlap i j) :
    M.toModel.Unbiased
      (fun X => (X (i, t) - ∑ s ∈ M.obs i, M.a i s * X (i, s))
        * (X (j, t) - ∑ s ∈ M.obs j, M.a j s * X (j, s)))
      ((1 - M.a i t - M.a j t) * M.σ i t * M.σ j t * M.ρ i j + M.σ2 i j * M.ρ i j) := by
  have ha : ∀ k, ∑ s, M.a k s = 1 := M.sum_a_univ
  refine (?_ : M.toModel.Unbiased (fun X => (X (i, t) - ∑ s, M.a i s * X (i, s))
    * (X (j, t) - ∑ s, M.a j s * X (j, s))) _).congr
    (fun X => by rw [M.sum_a_mul i (fun s => X (i, s)), M.sum_a_mul j (fun s => X (j, s))]) rfl
  -- Coefficients of `μₖₜ - μ̂ₖ`.
  let ℓ : J → J × T → ℝ := fun k p =>
    if p.1 = k then (if p.2 = t then 1 else 0) - M.a k p.2 else 0
  have hlin : ∀ (k : J) (F : J × T → ℝ),
      ∑ p, ℓ k p * F p = F (k, t) - ∑ s, M.a k s * F (k, s) := by
    intro k F
    rw [Fintype.sum_prod_type, Finset.sum_eq_single k (fun b _ hb => by simp [ℓ, hb]) (by simp)]
    simp [ℓ, sub_mul, sum_sub_distrib, ite_mul]
  have hsum : ∑ p, ℓ i p = 0 := by
    have := hlin i (fun _ => 1)
    simp only [mul_one, ha] at this
    rw [this]; ring
  refine (M.toModel.unbiased_mul (ℓ i) (ℓ j) hsum).congr (fun X => by rw [hlin, hlin]) ?_
  simp_rw [mul_assoc, ← mul_sum, hlin]
  simp only [Model.obsCov, mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq,
    mem_univ, ite_true]
  rw [M.σ2_eq_sum, sum_mul]
  split_ifs <;>
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, mul_ite, mul_zero, add_zero,
    sum_ite_eq', mem_univ, ite_true, ← sum_mul, ha, sum_const_zero] <;>
  ring_nf <;> rw [mul_sum] <;> ring_nf

variable (w : J → T → ℝ)

/-- `wⱼ* = Σ_{t∈Tⱼ} wⱼₜ`. -/
def wtot (j : J) : ℝ := ∑ t ∈ M.obs j, w j t

/-- `w** = Σⱼ wⱼ*`. -/
def wall : ℝ := ∑ j, M.wtot w j

/-- `Sᵢⱼ = Σ_{t∈Tᵢⱼ} √(wᵢₜwⱼₜ)`. -/
noncomputable def sqrtSum (i j : J) : ℝ := ∑ t ∈ M.overlap i j, √(w i t * w j t)

variable {w} in
omit [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T] in
lemma wtot_pos (hw : ∀ j t, 0 < w j t) (j : J) : 0 < M.wtot w j :=
  sum_pos (fun s _ => hw j s) (M.obs_nonempty j)

variable {w} in
omit [Fintype J] [DecidableEq J] [Fintype T] in
/-- `Sⱼⱼ = wⱼ*`. -/
lemma sqrtSum_self (hw : ∀ j t, 0 < w j t) (j : J) : M.sqrtSum w j j = M.wtot w j := by
  simp only [sqrtSum, overlap, inter_self]
  exact sum_congr rfl fun t _ => Real.sqrt_mul_self (hw j t).le

/-- The per-pair count `nᵢⱼ = |Tᵢⱼ| - Σ_{Tᵢⱼ} wᵢₜ/wᵢ* - Σ_{Tᵢⱼ} wⱼₜ/wⱼ*`,
replacing `T - 2` in eq. (39). -/
noncomputable def count (i j : J) : ℝ :=
  (#(M.overlap i j) : ℝ) - (∑ t ∈ M.overlap i j, w i t) / M.wtot w i
    - (∑ t ∈ M.overlap i j, w j t) / M.wtot w j

/-- The denominator `Sᵢⱼ + nᵢⱼ wᵢ*wⱼ*/Sᵢⱼ` of the `σ²ᵢⱼρᵢⱼ` estimator. -/
noncomputable def den (i j : J) : ℝ :=
  M.sqrtSum w i j + M.count w i j * M.wtot w i * M.wtot w j / M.sqrtSum w i j

/-- `μ̂ⱼ = Σ_{t∈Tⱼ} (wⱼₜ/wⱼ*) μⱼₜ`. -/
noncomputable def muHat (X : J × T → ℝ) (j : J) : ℝ :=
  ∑ t ∈ M.obs j, w j t / M.wtot w j * X (j, t)

/-- The estimator of `σ²ᵢⱼρᵢⱼ`, first line of eq. (39) with the per-pair count. -/
noncomputable def sigRhoHat (X : J × T → ℝ) (i j : J) : ℝ :=
  (∑ t ∈ M.overlap i j, √(w i t * w j t) * (X (i, t) - M.muHat w X i) * (X (j, t) - M.muHat w X j))
    / M.den w i j

/-- The weighted cross-product `Qᵢⱼ = Σ_{t∈Tᵢⱼ} √(wᵢₜwⱼₜ)(μᵢₜ - μ̂ᵢ)(μⱼₜ - μ̂ⱼ)`, the
numerator of eq. (39). -/
noncomputable def qHat (X : J × T → ℝ) (i j : J) : ℝ :=
  ∑ t ∈ M.overlap i j, √(w i t * w j t) * (X (i, t) - M.muHat w X i) * (X (j, t) - M.muHat w X j)

omit [Fintype J] [DecidableEq J] [Fintype T] in
lemma sigRhoHat_eq_qHat (X : J × T → ℝ) (i j : J) :
    M.sigRhoHat w X i j = M.qHat w X i j / M.den w i j := rfl

/-- PLAN G1, one common covariance: `ĉ`, the average of `σ²ᵢⱼρᵢⱼ^` over the pairs `i ≠ j`. -/
noncomputable def commonCovHat (X : J × T → ℝ) : ℝ :=
  (∑ p ∈ (univ : Finset J).offDiag, M.sigRhoHat w X p.1 p.2) / #(univ : Finset J).offDiag

/-- PLAN G1, one common correlation: the pooled `ρ̂ = Σ_{i≠j} Qᵢⱼ / Σ_{i≠j} σᵢσⱼ(nᵢⱼ + Sᵢⱼ²/(wᵢ*wⱼ*))`
with given base standard deviations `σⱼ` (the app plugs in `σ̃ⱼ`). Summing over `i < j`
instead gives the same ratio, both sums being symmetric. -/
noncomputable def rhoPooled (sig : J → ℝ) (X : J × T → ℝ) : ℝ :=
  (∑ p ∈ (univ : Finset J).offDiag, M.qHat w X p.1 p.2)
    / ∑ p ∈ (univ : Finset J).offDiag, sig p.1 * sig p.2
        * (M.count w p.1 p.2 + M.sqrtSum w p.1 p.2 ^ 2 / (M.wtot w p.1 * M.wtot w p.2))

/-- PLAN G1: the table with every off-diagonal entry replaced by the common `ĉ`. -/
noncomputable def sigCommon (X : J × T → ℝ) (i j : J) : ℝ :=
  if i = j then M.sigRhoHat w X j j else M.commonCovHat w X

/-- `ĉⱼ = Σᵢ (δᵢⱼ - wᵢ*/w**) σ²ᵢⱼρᵢⱼ^`, eq. (39). -/
noncomputable def cHat (X : J × T → ℝ) (j : J) : ℝ :=
  ∑ i, ((if i = j then 1 else 0) - M.wtot w i / M.wall w) * M.sigRhoHat w X i j

/-- The estimator of `τ²`, eq. (39). -/
noncomputable def tauHat (X : J × T → ℝ) : ℝ :=
  (∑ j, M.wtot w j * ((M.muHat w X j - ∑ i, M.wtot w i / M.wall w * M.muHat w X i) ^ 2
      - M.cHat w X j))
    / (M.wall w - ∑ i, M.wtot w i ^ 2 / M.wall w)

/-- PLAN G1: `ĉⱼ` of eq. (39) on the common-covariance table `sigCommon`. -/
noncomputable def cHatCommon (X : J × T → ℝ) (j : J) : ℝ :=
  ∑ i, ((if i = j then 1 else 0) - M.wtot w i / M.wall w) * M.sigCommon w X i j

/-- PLAN G1: `τ̂²` of eq. (39) on the common-covariance table `sigCommon`. -/
noncomputable def tauHatCommon (X : J × T → ℝ) : ℝ :=
  (∑ j, M.wtot w j * ((M.muHat w X j - ∑ i, M.wtot w i / M.wall w * M.muHat w X i) ^ 2
      - M.cHatCommon w X j))
    / (M.wall w - ∑ i, M.wtot w i ^ 2 / M.wall w)

/-- `K̂ᵢⱼ = σ²ᵢⱼρᵢⱼ^ + τ̂²δᵢⱼ`, last line of eq. (39). -/
noncomputable def KHat (X : J × T → ℝ) (i j : J) : ℝ :=
  M.sigRhoHat w X i j + M.tauHat w X * (if i = j then 1 else 0)

omit [Fintype J] [DecidableEq J] [Fintype T] in
/-- On the diagonal the count is `|Tⱼ| - 2`. -/
theorem count_self (hw : ∀ j t, 0 < w j t) (j : J) :
    M.count w j j = (#(M.obs j) : ℝ) - 2 := by
  have hW : M.wtot w j ≠ 0 := (M.wtot_pos hw j).ne'
  simp only [count, overlap, inter_self]
  rw [show ∑ t ∈ M.obs j, w j t = M.wtot w j from rfl, div_self hW]
  ring

omit [Fintype J] [DecidableEq J] in
/-- With full series the count is the thesis's `T - 2`. -/
theorem count_of_full (hw : ∀ j t, 0 < w j t) (h : ∀ j, M.obs j = univ) (i j : J) :
    M.count w i j = (Fintype.card T : ℝ) - 2 := by
  have hW : ∀ k, M.wtot w k ≠ 0 := fun k =>
    (M.wtot_pos hw k).ne'
  have hO : M.overlap i j = univ := by simp [overlap, h]
  have hw' : ∀ k, ∑ t ∈ M.overlap i j, w k t = M.wtot w k := fun k => by rw [hO, wtot, h]
  rw [count, hw', hw', div_self (hW i), div_self (hW j), hO, card_univ]
  ring

omit [Fintype J] [DecidableEq J] [Fintype T] in
/-- Two or more shared periods make the denominator positive. -/
theorem den_pos_of_two_le (hw : ∀ j t, 0 < w j t) {i j : J} (h : 2 ≤ #(M.overlap i j)) :
    0 < M.den w i j := by
  have hO : (M.overlap i j).Nonempty := card_pos.mp (by omega)
  have hS : 0 < M.sqrtSum w i j :=
    sum_pos (fun t _ => Real.sqrt_pos.mpr (mul_pos (hw i t) (hw j t))) hO
  have hW : ∀ k, 0 < M.wtot w k := M.wtot_pos hw
  -- Each cohort has at most all of its volume in the overlap, so `nᵢⱼ ≥ 2 - 1 - 1`.
  have hle : ∀ k, M.overlap i j ⊆ M.obs k →
      (∑ t ∈ M.overlap i j, w k t) / M.wtot w k ≤ 1 := fun k hk => by
    rw [div_le_one (hW k)]
    exact sum_le_sum_of_subset_of_nonneg hk fun t _ _ => (hw k t).le
  have hc : 0 ≤ M.count w i j := by
    have h2 : (2 : ℝ) ≤ #(M.overlap i j) := by exact_mod_cast h
    have := hle i inter_subset_left
    have := hle j inter_subset_right
    simp only [count]; linarith
  have := mul_nonneg (mul_nonneg hc (hW i).le) (hW j).le
  exact add_pos_of_pos_of_nonneg hS (div_nonneg this hS.le)

omit [Fintype J] [DecidableEq J] [Fintype T] in
/-- One shared period `t`: `den · Sᵢⱼ/(wᵢ*wⱼ*) = (1 - wᵢₜ/wᵢ*)(1 - wⱼₜ/wⱼ*)`, so the
denominator is positive iff both cohorts are also observed outside `t`. -/
theorem den_of_overlap_singleton (hw : ∀ j t, 0 < w j t) {i j : J} {t : T}
    (h : M.overlap i j = {t}) :
    M.den w i j * M.sqrtSum w i j / (M.wtot w i * M.wtot w j)
      = (1 - w i t / M.wtot w i) * (1 - w j t / M.wtot w j) := by
  have hWi : M.wtot w i ≠ 0 := (M.wtot_pos hw i).ne'
  have hWj : M.wtot w j ≠ 0 := (M.wtot_pos hw j).ne'
  have hS0 : 0 < √(w i t * w j t) := Real.sqrt_pos.mpr (mul_pos (hw i t) (hw j t))
  have hsq : √(w i t * w j t) ^ 2 = w i t * w j t :=
    Real.sq_sqrt (mul_pos (hw i t) (hw j t)).le
  simp only [den, count, sqrtSum, h, sum_singleton, card_singleton, Nat.cast_one]
  field_simp
  rw [hsq]
  ring

/-! ### Core form (`notes/unification.md` §3 U1)

Every estimator of this file is a quadratic form in the data `X : J × T → ℝ`, on the data's own
index (`n = J × T`), with one common mean (`oneMean`), and the covariance table
`unequalCov w N τ²` is **linear in `(N, τ²)`** once the volumes `w` are known
(`unequalCov_eq_linCov`; raw table, for *any* real noise table `N` and `τ²`, the thesis being
`Nᵢⱼ = σᵢσⱼρᵢⱼ`, `σⱼₜ = σⱼ/√wⱼₜ`). Cohort `j` is observed in `Tⱼ ⊆ T` only: the estimators
read the cells `(j, t)`, `t ∈ Tⱼ`, but the table is defined on all cells, since the cohort forms
(`Core.cohortForm`) have zero coefficients outside `Tⱼ`.

So `qHat`, `sigRhoHat`, `cHat`, `commonCovHat`, `rhoPooled`, `tauHat`, `KHat` and their
`Common` twins are `Core.UnbiasedMean (unequalCov w N τ²) (oneMean J T)` for **every** `(N, τ²)`.
No exception: `sigRhoHat` is a ratio, but its denominator `den` is a constant of `w`;
`rhoPooled` is a ratio with the **given** denominator `Σ σᵢσⱼ(nᵢⱼ + Sᵢⱼ²/(wᵢ*wⱼ*))`, also a
constant (only plugging *estimated* `σ̃ⱼ` into it, as the app does, leaves the quadratic forms).
The residual-product step is `Core.unbiasedMean_mul` on two cohort forms whose coefficients sum to
zero (levels and mean drop out); `tauHat` is the same on `μ̂ⱼ - Σᵢ xᵢμ̂ᵢ`, with expectation
`Σₖ Σₗ yₖyₗ(Nₖₗ Sₖₗ/(wₖ*wₗ*) + τ²δₖₗ)`. Each `Unequal.*_unbiased` of the section `Special` keeps
its statement and is the Core one at the thesis table (`unbiased_iff_mean`). -/

section CoreForm

open Credibility.Core (cohortForm sum_cohortForm_mul sum_cohortForm sum_cohort_pair)

/-- **The covariance table of the data** `X : J × T → ℝ`, for volumes `w`, a noise table `N` and a
level variance `τ²`: `cov(Xⱼₜ, Xᵢₛ) = δₜₛ Nⱼᵢ/√(wⱼₜwᵢₛ) + τ²δⱼᵢ`. Raw: any real `N`, `τ²`; linear in
`(N, τ²)` (`unequalCov_eq_linCov`). The thesis is `Nᵢⱼ = σᵢσⱼρᵢⱼ` (`cov_eq_unequalCov`). -/
noncomputable def unequalCov (w : J → T → ℝ) (N : Matrix J J ℝ) (τ2 : ℝ) (p q : J × T) : ℝ :=
  (if p.2 = q.2 then N p.1 q.1 / √(w p.1 p.2 * w q.1 q.2) else 0)
    + τ2 * (if p.1 = q.1 then 1 else 0)

/-- The tables `Vₗ` of which `unequalCov` is the combination: one per noise entry `Nᵢⱼ`, one for
`τ²`. -/
noncomputable def unequalV (w : J → T → ℝ) : (J × J) ⊕ Unit → Matrix (J × T) (J × T) ℝ
  | .inl (i, j) => Matrix.of fun p q =>
      if p.2 = q.2 ∧ p.1 = i ∧ q.1 = j then 1 / √(w i p.2 * w j q.2) else 0
  | .inr _ => Matrix.of fun p q => if p.1 = q.1 then 1 else 0

/-- The parameters `θₗ` of `unequalCov`: the noise entries and `τ²`. -/
def unequalParam (N : Matrix J J ℝ) (τ2 : ℝ) : (J × J) ⊕ Unit → ℝ
  | .inl (i, j) => N i j
  | .inr _ => τ2

omit [Fintype T] in
/-- **The table is linear in the parameters** `(N, τ²)`: `Core.linCov`. -/
theorem unequalCov_eq_linCov (w : J → T → ℝ) (N : Matrix J J ℝ) (τ2 : ℝ) :
    unequalCov w N τ2 = Core.linCov (unequalV w) (unequalParam N τ2) := by
  funext p q
  obtain ⟨j, t⟩ := p
  obtain ⟨i, s⟩ := q
  simp only [Core.linCov, Fintype.sum_sum_type, Fintype.sum_prod_type, unequalV, unequalParam,
    Matrix.of_apply, unequalCov]
  by_cases hts : t = s
  · subst hts
    simp [ite_and, mul_ite, div_eq_mul_inv]
  · simp [hts]

/-- The weight of period `s` in `μ̂ᵢ`: `wᵢₛ/wᵢ*` on `Tᵢ`, `0` outside. -/
noncomputable def aw (i : J) (s : T) : ℝ := if s ∈ M.obs i then w i s / M.wtot w i else 0

omit [Fintype J] [DecidableEq J] in
/-- `μ̂ᵢ` is the form with coefficients `aᵢₛ`. -/
lemma muHat_eq_aw (X : J × T → ℝ) (i : J) : M.muHat w X i = ∑ s, M.aw w i s * X (i, s) := by
  simp only [muHat, aw, ite_mul, zero_mul]
  rw [sum_ite_mem, univ_inter]

omit [Fintype J] [DecidableEq J] in
/-- The weights `aᵢₛ` sum to one. -/
lemma sum_aw {i : J} (hi : M.wtot w i ≠ 0) : ∑ s, M.aw w i s = 1 := by
  simp only [aw]
  rw [sum_ite_mem, univ_inter, ← sum_div]
  exact div_self hi

omit [Fintype J] [DecidableEq J] in
/-- `Σₛ aᵢₛaⱼₛ/√(wᵢₛwⱼₛ) = Sᵢⱼ/(wᵢ*wⱼ*)`: the noise factor of `cov(μ̂ᵢ, μ̂ⱼ)`. -/
lemma sum_aw_mul_aw (hw : ∀ j t, 0 < w j t) (i j : J) :
    ∑ s, M.aw w i s * M.aw w j s / √(w i s * w j s)
      = M.sqrtSum w i j / (M.wtot w i * M.wtot w j) := by
  have key : ∀ s, M.aw w i s * M.aw w j s / √(w i s * w j s)
      = if s ∈ M.overlap i j then √(w i s * w j s) / (M.wtot w i * M.wtot w j) else 0 := fun s => by
    by_cases hs : s ∈ M.overlap i j
    · simp only [hs, ↓reduceIte]
      have h1 := (mem_inter.mp hs).1
      have h2 := (mem_inter.mp hs).2
      have hr : 0 < √(w i s * w j s) := Real.sqrt_pos.mpr (mul_pos (hw i s) (hw j s))
      have hr2 : √(w i s * w j s) ^ 2 = w i s * w j s := Real.sq_sqrt (mul_pos (hw i s) (hw j s)).le
      simp only [aw, h1, h2, ↓reduceIte]
      field_simp
      rw [hr2]
    · simp only [hs, ↓reduceIte]
      rcases not_and_or.mp (fun h => hs (mem_inter.mpr h)) with h | h <;> simp [aw, h]
  simp only [key]
  rw [sum_ite_mem, univ_inter, ← sum_div]
  rfl

/-- The table entries of two cohort forms. -/
lemma sum_cohort_unequalCov (i j : J) (c d : T → ℝ) (N : Matrix J J ℝ) (τ2 : ℝ) :
    ∑ p, ∑ q, cohortForm i c p * cohortForm j d q * unequalCov w N τ2 p q
      = N i j * ∑ s, c s * d s / √(w i s * w j s)
        + τ2 * (if i = j then 1 else 0) * ((∑ s, c s) * ∑ s, d s) := by
  rw [sum_cohort_pair]
  simp only [unequalCov, mul_add, sum_add_distrib]
  congr 1
  · rw [mul_sum]
    refine sum_congr rfl fun s _ => ?_
    simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
    ring
  · rw [sum_mul_sum]
    simp only [mul_sum]
    refine sum_congr rfl fun s _ => sum_congr rfl fun u _ => by ring

/-- The coefficients of the residual `X(i,t) - μ̂ᵢ`: `δₛₜ - aᵢₛ`. -/
noncomputable def cRes (i : J) (t s : T) : ℝ := (if s = t then 1 else 0) - M.aw w i s

omit [Fintype J] [DecidableEq J] in
/-- The residual coefficients sum to zero, so the levels and the mean drop out. -/
lemma sum_cRes {i : J} (hi : M.wtot w i ≠ 0) (t : T) : ∑ s, M.cRes w i t s = 0 := by
  simp only [cRes, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, M.sum_aw w hi, sub_self]

lemma sum_cohortForm_cRes (i : J) (t : T) (X : J × T → ℝ) :
    ∑ p, cohortForm i (M.cRes w i t) p * X p = X (i, t) - M.muHat w X i := by
  rw [sum_cohortForm_mul, M.muHat_eq_aw]
  simp only [cRes, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ,
    ite_true]

/-- **Same-period residual products** `E[(μᵢₜ - μ̂ᵢ)(μⱼₜ - μ̂ⱼ)]` for any noise table `N`. -/
theorem unbiasedMean_res {i j : J} (hi : M.wtot w i ≠ 0) (hj : M.wtot w j ≠ 0)
    (N : Matrix J J ℝ) (τ2 : ℝ) (t : T) :
    Core.UnbiasedMean (unequalCov w N τ2) (oneMean J T)
      (fun X => (X (i, t) - M.muHat w X i) * (X (j, t) - M.muHat w X j))
      (N i j * ∑ s, M.cRes w i t s * M.cRes w j t s / √(w i s * w j s)) := by
  refine (Core.unbiasedMean_mul (unequalCov w N τ2) (oneMean J T)
    (cohortForm i (M.cRes w i t)) (cohortForm j (M.cRes w j t))
    ((oneMean_mulVec_eq_zero _).2 (by rw [sum_cohortForm, M.sum_cRes w hi]))).congr
    (fun X => by rw [M.sum_cohortForm_cRes, M.sum_cohortForm_cRes]) ?_
  rw [sum_cohort_unequalCov, M.sum_cRes w hi, M.sum_cRes w hj]
  ring

omit [Fintype J] [DecidableEq J] in
/-- The noise factor of `E[(μᵢₜ - μ̂ᵢ)(μⱼₜ - μ̂ⱼ)]` in closed form, for a shared period `t`. -/
lemma sum_cRes_mul (hw : ∀ j t, 0 < w j t) (i j : J) {t : T} (ht : t ∈ M.overlap i j) :
    ∑ s, M.cRes w i t s * M.cRes w j t s / √(w i s * w j s)
      = (1 - w i t / M.wtot w i - w j t / M.wtot w j) / √(w i t * w j t)
        + M.sqrtSum w i j / (M.wtot w i * M.wtot w j) := by
  have hit : M.aw w i t = w i t / M.wtot w i := by simp [aw, (mem_inter.mp ht).1]
  have hjt : M.aw w j t = w j t / M.wtot w j := by simp [aw, (mem_inter.mp ht).2]
  have key : ∀ s, M.cRes w i t s * M.cRes w j t s / √(w i s * w j s)
      = (if s = t then (1 - M.aw w i t - M.aw w j t) / √(w i t * w j t) else 0)
        + M.aw w i s * M.aw w j s / √(w i s * w j s) := fun s => by
    by_cases hst : s = t
    · subst hst
      simp only [cRes, ↓reduceIte]
      ring
    · simp only [cRes, hst, ↓reduceIte]
      ring
  simp only [key, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  rw [M.sum_aw_mul_aw w hw, hit, hjt]

/-- **`Qᵢⱼ`**: `E Qᵢⱼ = Nᵢⱼ(nᵢⱼ + Sᵢⱼ²/(wᵢ*wⱼ*))` for any noise table `N` and level variance `τ²`. -/
theorem qHat_unbiasedMean (hw : ∀ j t, 0 < w j t) (N : Matrix J J ℝ) (τ2 : ℝ) (i j : J) :
    Core.UnbiasedMean (unequalCov w N τ2) (oneMean J T) (fun X => M.qHat w X i j)
      (N i j * (M.count w i j + M.sqrtSum w i j ^ 2 / (M.wtot w i * M.wtot w j))) := by
  have hi := (M.wtot_pos hw i).ne'
  have hj := (M.wtot_pos hw j).ne'
  refine (Core.UnbiasedMean.sum (M.overlap i j) fun t _ =>
    (M.unbiasedMean_res w hi hj N τ2 t).const_mul √(w i t * w j t)).congr
    (fun X => ?_) ?_
  · simp only [qHat]
    exact sum_congr rfl fun t _ => by ring
  have hS : ∀ t ∈ M.overlap i j, √(w i t * w j t) * (N i j * ∑ s, M.cRes w i t s * M.cRes w j t s
        / √(w i s * w j s))
      = N i j * ((1 - w i t / M.wtot w i - w j t / M.wtot w j)
          + √(w i t * w j t) * (M.sqrtSum w i j / (M.wtot w i * M.wtot w j))) := fun t ht => by
    have hr : √(w i t * w j t) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos (hw i t) (hw j t))).ne'
    rw [M.sum_cRes_mul w hw i j ht]
    field_simp
  rw [sum_congr rfl hS, ← mul_sum, sum_add_distrib, ← sum_mul]
  congr 1
  simp only [count, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ← sum_div]
  rw [show ∑ t ∈ M.overlap i j, √(w i t * w j t) = M.sqrtSum w i j from rfl]
  ring

/-- **The covariance of the noise of `μ̂ᵢ, μ̂ⱼ`**, `(Sᵢⱼ/(wᵢ*wⱼ*)) Nᵢⱼ`: the expectation of
`σ²ᵢⱼρᵢⱼ^`. With the thesis noise table `Nᵢⱼ = σᵢσⱼρᵢⱼ` it is `σ²ᵢⱼρᵢⱼ` (`σ2ρ_special`). -/
noncomputable def muCov (N : Matrix J J ℝ) (i j : J) : ℝ :=
  M.sqrtSum w i j / (M.wtot w i * M.wtot w j) * N i j

/-- **`σ²ᵢⱼρᵢⱼ^`** for any noise table `N` and level variance `τ²`: the levels and the mean cancel
inside each cohort. Needs the denominator nonzero when `Tᵢⱼ ≠ ∅`. -/
theorem sigRhoHat_unbiasedMean (hw : ∀ j t, 0 < w j t) (N : Matrix J J ℝ) (τ2 : ℝ) (i j : J)
    (hden : (M.overlap i j).Nonempty → M.den w i j ≠ 0) :
    Core.UnbiasedMean (unequalCov w N τ2) (oneMean J T) (fun X => M.sigRhoHat w X i j)
      (M.muCov w N i j) := by
  have hW : ∀ k, 0 < M.wtot w k := M.wtot_pos hw
  refine ((M.qHat_unbiasedMean w hw N τ2 i j).const_mul (M.den w i j)⁻¹).congr
    (fun X => by rw [sigRhoHat_eq_qHat, div_eq_inv_mul]) ?_
  rcases (M.overlap i j).eq_empty_or_nonempty with hO | hO
  · simp [muCov, count, sqrtSum, hO]
  have hden' := hden hO
  have hS : 0 < M.sqrtSum w i j :=
    sum_pos (fun t _ => Real.sqrt_pos.mpr (mul_pos (hw i t) (hw j t))) hO
  rw [muCov, inv_mul_eq_iff_eq_mul₀ hden']
  simp only [den]
  have := (hW i).ne'; have := (hW j).ne'; have := hS.ne'
  field_simp
  ring

/-- `ĉⱼ = Σᵢ (δᵢⱼ - wᵢ*/w**) σ²ᵢⱼρᵢⱼ^`. -/
theorem cHat_unbiasedMean (hw : ∀ j t, 0 < w j t) (N : Matrix J J ℝ) (τ2 : ℝ)
    (hden : ∀ i j, (M.overlap i j).Nonempty → M.den w i j ≠ 0) (j : J) :
    Core.UnbiasedMean (unequalCov w N τ2) (oneMean J T) (fun X => M.cHat w X j)
      (∑ i, ((if i = j then 1 else 0) - M.wtot w i / M.wall w) * M.muCov w N i j) :=
  Core.UnbiasedMean.sum univ fun i _ =>
    (M.sigRhoHat_unbiasedMean w hw N τ2 i j (hden i j)).const_mul _

/-- The average `ĉ` of the pair estimators over `i ≠ j` (a common covariance). -/
theorem commonCovHat_unbiasedMean (hw : ∀ j t, 0 < w j t) (N : Matrix J J ℝ) (τ2 : ℝ)
    (hden : ∀ i j, (M.overlap i j).Nonempty → M.den w i j ≠ 0) :
    Core.UnbiasedMean (unequalCov w N τ2) (oneMean J T) (M.commonCovHat w)
      (1 / #(univ : Finset J).offDiag * ∑ p ∈ (univ : Finset J).offDiag, M.muCov w N p.1 p.2) := by
  refine (Core.UnbiasedMean.sum (univ : Finset J).offDiag fun (p : J × J) _ =>
    M.sigRhoHat_unbiasedMean w hw N τ2 p.1 p.2 (hden p.1 p.2)).const_mul
      (1 / #(univ : Finset J).offDiag : ℝ) |>.congr (fun X => by rw [commonCovHat]; ring) rfl

/-- The pooled `ρ̂`: a ratio, but its denominator is the **given** constant
`D = Σ σᵢσⱼ(nᵢⱼ + Sᵢⱼ²/(wᵢ*wⱼ*))` (not estimated), so it is `(1/D)ΣQᵢⱼ`, a quadratic form. -/
theorem rhoPooled_unbiasedMean (hw : ∀ j t, 0 < w j t) (sig : J → ℝ) (N : Matrix J J ℝ)
    (τ2 : ℝ) :
    Core.UnbiasedMean (unequalCov w N τ2) (oneMean J T) (M.rhoPooled w sig)
      ((∑ p ∈ (univ : Finset J).offDiag, N p.1 p.2
        * (M.count w p.1 p.2 + M.sqrtSum w p.1 p.2 ^ 2 / (M.wtot w p.1 * M.wtot w p.2)))
        / ∑ p ∈ (univ : Finset J).offDiag, sig p.1 * sig p.2
          * (M.count w p.1 p.2 + M.sqrtSum w p.1 p.2 ^ 2 / (M.wtot w p.1 * M.wtot w p.2))) := by
  refine ((Core.UnbiasedMean.sum (univ : Finset J).offDiag fun (p : J × J) _ =>
    M.qHat_unbiasedMean w hw N τ2 p.1 p.2).const_mul
      (1 / ∑ p ∈ (univ : Finset J).offDiag, sig p.1 * sig p.2
        * (M.count w p.1 p.2 + M.sqrtSum w p.1 p.2 ^ 2 / (M.wtot w p.1 * M.wtot w p.2)))).congr
    (fun X => by rw [rhoPooled]; ring) ?_
  ring

/-- The algebra of `τ̂²`: for shares `xₖ` summing to one, `Σⱼ xⱼ (E[dⱼ²] - cⱼ) = τ²(1 - Σ xₖ²)`
whatever the noise covariances `Aₖₗ` (no symmetry is used), where `dⱼ = μ̂ⱼ - Σ xᵢμ̂ᵢ`. -/
lemma tau_alg (x : J → ℝ) (hx : ∑ k, x k = 1) (A : J → J → ℝ) (τ2 : ℝ) :
    ∑ j, x j * ((∑ k, ∑ l, ((if k = j then 1 else 0) - x k) * ((if l = j then 1 else 0) - x l)
          * (A k l + τ2 * (if k = l then 1 else 0)))
        - ∑ i, ((if i = j then 1 else 0) - x i) * A i j) = τ2 * (1 - ∑ k, x k ^ 2) := by
  have hcoef : ∀ k l, ∑ j, x j * (((if k = j then 1 else 0) - x k) * ((if l = j then 1 else 0) - x l))
      = x k * (if k = l then 1 else 0) - x k * x l := fun k l => by
    have e : ∀ j, x j * (((if k = j then 1 else 0) - x k) * ((if l = j then 1 else 0) - x l))
        = (if k = j then (if l = j then x j else 0) else 0) - x l * (if k = j then x j else 0)
          - x k * (if l = j then x j else 0) + x k * x l * x j := fun j => by
      by_cases h1 : k = j <;> by_cases h2 : l = j
      · subst h1; subst h2; simp; ring
      · subst h1; simp [h2]; ring
      · subst h2; simp [h1]; ring
      · simp [h1, h2]; ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_ite_eq, mem_univ, ite_true, hx]
    by_cases hkl : k = l
    · subst hkl; simp
    · simp [hkl, eq_comm (a := l) (b := k)]; ring
  have h1 : ∑ j, x j * (∑ k, ∑ l, ((if k = j then 1 else 0) - x k) * ((if l = j then 1 else 0) - x l)
          * (A k l + τ2 * (if k = l then 1 else 0)))
      = ∑ k, ∑ l, (A k l + τ2 * (if k = l then 1 else 0)) * (x k * (if k = l then 1 else 0) - x k * x l) := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [← hcoef k l, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have h2 : ∑ j, x j * ∑ i, ((if i = j then 1 else 0) - x i) * A i j
      = ∑ k, x k * A k k - ∑ k, ∑ l, x k * x l * A k l := by
    simp only [mul_sum, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib, sum_ite_eq', mem_univ,
      ite_true, mul_sub]
    rw [sum_comm (f := fun j i => x j * (x i * A i j))]
    refine congrArg₂ _ rfl (sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring)
  have h3 : ∀ (f g : J → ℝ), ∑ j, x j * (f j - g j) = ∑ j, x j * f j - ∑ j, x j * g j :=
    fun f g => by rw [← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
  have h4 : ∀ k, ∑ l, (A k l + τ2 * (if k = l then 1 else 0)) * (x k * (if k = l then 1 else 0) - x k * x l)
      = (x k * A k k + τ2 * x k) - ∑ l, x k * x l * A k l - τ2 * (x k * x k) := fun k => by
    have e : ∀ l, (A k l + τ2 * (if k = l then 1 else 0)) * (x k * (if k = l then 1 else 0) - x k * x l)
        = (if k = l then x k * A k k + τ2 * x k - τ2 * (x k * x k) else 0) - x k * x l * A k l := fun l => by
      by_cases h : k = l
      · subst h; simp; ring
      · simp [h]; ring
    simp only [e, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true]
    ring
  rw [h3, h1, h2]
  simp only [h4, sum_sub_distrib, sum_add_distrib, ← mul_sum, hx]
  simp only [← sq]
  ring

omit [Fintype J] [DecidableEq J] [Fintype T] in
/-- `den ≠ 0` from `0 < den`. -/
lemma den_ne (hden : ∀ i j, (M.overlap i j).Nonempty → 0 < M.den w i j) :
    ∀ i j, (M.overlap i j).Nonempty → M.den w i j ≠ 0 := fun i j h => (hden i j h).ne'

omit [Fintype T] [DecidableEq T] in
/-- With `J ≥ 2` cohorts (each with positive volume) the denominator `w** - Σ wⱼ*²/w**` of `τ̂²`
is nonzero: the shares `xⱼ = wⱼ*/w**` are in `(0, 1)`, so `Σ xⱼ² < 1`. -/
lemma wall_sub_ne_zero (hw : ∀ j t, 0 < w j t) (hJ : 2 ≤ Fintype.card J) :
    M.wall w - ∑ i, M.wtot w i ^ 2 / M.wall w ≠ 0 := by
  have hW : ∀ k, 0 < M.wtot w k := M.wtot_pos hw
  have : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  have hWall : 0 < M.wall w := sum_pos (fun k _ => hW k) univ_nonempty
  set x : J → ℝ := fun k => M.wtot w k / M.wall w with hx_def
  have hx : ∑ k, x k = 1 := by rw [hx_def, ← sum_div]; exact div_self hWall.ne'
  have hxpos : ∀ k, 0 < x k := fun k => div_pos (hW k) hWall
  have hx1 : ∀ k, x k < 1 := fun k => by
    obtain ⟨l, hl⟩ := Fintype.exists_ne_of_one_lt_card (by omega) k
    rw [← hx, ← add_sum_erase _ _ (mem_univ k)]
    have : 0 < ∑ m ∈ univ.erase k, x m :=
      sum_pos (fun m _ => hxpos m) ⟨l, mem_erase.mpr ⟨hl, mem_univ _⟩⟩
    linarith
  have hQ : ∑ k, x k ^ 2 < 1 := by
    rw [← hx]
    exact sum_lt_sum_of_nonempty univ_nonempty fun k _ => by nlinarith [hxpos k, hx1 k]
  have hdenom : M.wall w - ∑ i, M.wtot w i ^ 2 / M.wall w = M.wall w * (1 - ∑ k, x k ^ 2) := by
    simp only [hx_def, div_pow, ← sum_div, mul_sub, mul_one]
    field_simp
  rw [hdenom]
  exact (mul_pos hWall (by linarith)).ne'

/-- **`τ̂²`** (eq. (39)) for any noise table `N` and any `τ²`, whenever `w** - Σ wⱼ*²/w** ≠ 0`
(`J ≥ 2`, see `wall_sub_ne_zero`). The between-cohort sum `Σⱼ wⱼ*(μ̂ⱼ - Σ xᵢμ̂ᵢ)²` is a product of two
forms with coefficients summing to zero (the mean drops out), with expectation
`ΣΣ yₖyₗ(Nₖₗ Sₖₗ/(wₖ*wₗ*) + τ²δₖₗ)`; the `ĉⱼ` remove exactly the noise part. -/
theorem tauHat_unbiasedMean (hw : ∀ j t, 0 < w j t) (N : Matrix J J ℝ) (τ2 : ℝ)
    (hden : ∀ i j, (M.overlap i j).Nonempty → M.den w i j ≠ 0)
    (hD : M.wall w - ∑ i, M.wtot w i ^ 2 / M.wall w ≠ 0) :
    Core.UnbiasedMean (unequalCov w N τ2) (oneMean J T) (M.tauHat w) τ2 := by
  have hW : ∀ k, 0 < M.wtot w k := M.wtot_pos hw
  have hwall : M.wall w ≠ 0 := fun h => hD (by simp [h])
  -- Cohort shares `xₖ = wₖ*/w**`, summing to one.
  set x : J → ℝ := fun k => M.wtot w k / M.wall w with hx_def
  have hx : ∑ k, x k = 1 := by rw [hx_def, ← sum_div]; exact div_self hwall
  have hdenom : M.wall w - ∑ i, M.wtot w i ^ 2 / M.wall w = M.wall w * (1 - ∑ k, x k ^ 2) := by
    simp only [hx_def, div_pow, ← sum_div, mul_sub, mul_one]
    field_simp
  -- Coefficients of `μ̂ⱼ - Σᵢ xᵢμ̂ᵢ`.
  let ℓ : J → J × T → ℝ := fun j p => ((if p.1 = j then 1 else 0) - x p.1) * M.aw w p.1 p.2
  have hlin : ∀ j (X : J × T → ℝ), ∑ p, ℓ j p * X p
      = M.muHat w X j - ∑ i, M.wtot w i / M.wall w * M.muHat w X i := fun j X => by
    have : ∀ k, ∑ s, ℓ j (k, s) * X (k, s) = ((if k = j then 1 else 0) - x k) * M.muHat w X k :=
      fun k => by
        rw [M.muHat_eq_aw, mul_sum]
        exact sum_congr rfl fun s _ => by simp only [ℓ]; ring
    rw [Fintype.sum_prod_type]
    simp only [this, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ,
      ite_true, hx_def]
  have hsum : ∀ j, ∑ p, ℓ j p = 0 := fun j => by
    have h1 : ∀ k, ∑ s, ((if k = j then 1 else 0) - x k) * M.aw w k s
        = (if k = j then 1 else 0) - x k := fun k => by
      rw [← mul_sum, M.sum_aw w (hW k).ne', mul_one]
    rw [Fintype.sum_prod_type]
    simp only [ℓ, h1]
    simp [sum_sub_distrib, hx]
  have hpair : ∀ k l, ∑ s, ∑ r, M.aw w k s * M.aw w l r * unequalCov w N τ2 (k, s) (l, r)
      = M.muCov w N k l + τ2 * (if k = l then 1 else 0) := fun k l => by
    rw [← sum_cohort_pair, sum_cohort_unequalCov, M.sum_aw w (hW k).ne', M.sum_aw w (hW l).ne',
      M.sum_aw_mul_aw w hw, muCov]
    ring
  have hcov : ∀ j, ∑ p, ∑ q, ℓ j p * ℓ j q * unequalCov w N τ2 p q
      = ∑ k, ∑ l, ((if k = j then 1 else 0) - x k) * ((if l = j then 1 else 0) - x l)
          * (M.muCov w N k l + τ2 * (if k = l then 1 else 0)) := fun j => by
    simp only [Fintype.sum_prod_type]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [← hpair k l, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun r _ => by simp only [ℓ]; ring
  have hsq : ∀ j, Core.UnbiasedMean (unequalCov w N τ2) (oneMean J T)
      (fun X => (M.muHat w X j - ∑ i, M.wtot w i / M.wall w * M.muHat w X i) ^ 2)
      (∑ k, ∑ l, ((if k = j then 1 else 0) - x k) * ((if l = j then 1 else 0) - x l)
          * (M.muCov w N k l + τ2 * (if k = l then 1 else 0))) := fun j =>
    (Core.unbiasedMean_mul (unequalCov w N τ2) (oneMean J T) (ℓ j) (ℓ j)
      ((oneMean_mulVec_eq_zero _).2 (hsum j))).congr (fun X => by rw [hlin, sq]) (hcov j)
  refine (Core.UnbiasedMean.const_mul (M.wall w - ∑ i, M.wtot w i ^ 2 / M.wall w)⁻¹
    (Core.UnbiasedMean.sum univ fun j _ => ((hsq j).const_mul (M.wtot w j)).add
      ((M.cHat_unbiasedMean w hw N τ2 hden j).const_mul (-M.wtot w j)))).congr
    (fun X => ?_) ?_
  · rw [tauHat, div_eq_inv_mul]
    congr 1
    exact sum_congr rfl fun j _ => by ring
  · rw [inv_mul_eq_iff_eq_mul₀ hD, hdenom]
    have hWj : ∀ j, M.wtot w j = M.wall w * x j := fun j => by
      simp only [hx_def]; field_simp
    have := tau_alg x hx (M.muCov w N) τ2
    calc _ = M.wall w * ∑ j, x j * ((∑ k, ∑ l, ((if k = j then 1 else 0) - x k)
            * ((if l = j then 1 else 0) - x l) * (M.muCov w N k l + τ2 * (if k = l then 1 else 0)))
          - ∑ i, ((if i = j then 1 else 0) - x i) * M.muCov w N i j) := by
          rw [mul_sum]
          refine sum_congr rfl fun j _ => ?_
          rw [hWj]; simp only [hx_def]; ring
      _ = _ := by rw [this]; ring

/-- **`K̂ᵢⱼ`** (eq. (39), last line): unbiased for `Nᵢⱼ Sᵢⱼ/(wᵢ*wⱼ*) + τ²δᵢⱼ` (the thesis `Kᵢⱼ`). -/
theorem KHat_unbiasedMean (hw : ∀ j t, 0 < w j t) (N : Matrix J J ℝ) (τ2 : ℝ)
    (hden : ∀ i j, (M.overlap i j).Nonempty → M.den w i j ≠ 0)
    (hD : M.wall w - ∑ i, M.wtot w i ^ 2 / M.wall w ≠ 0) (i j : J) :
    Core.UnbiasedMean (unequalCov w N τ2) (oneMean J T) (fun X => M.KHat w X i j)
      (M.muCov w N i j + τ2 * (if i = j then 1 else 0)) :=
  ((M.sigRhoHat_unbiasedMean w hw N τ2 i j (hden i j)).add
    ((M.tauHat_unbiasedMean w hw N τ2 hden hD).const_mul (if i = j then 1 else 0))).congr
    (fun X => by simp only [KHat]; ring) (by ring)

/-- Under a common noise covariance `Sᵢⱼ/(wᵢ*wⱼ*) Nᵢⱼ = c` (`i ≠ j`, `J ≥ 2`) the average of the
pair estimators is unbiased for `c`. -/
theorem commonCovHat_unbiasedMean_of (hw : ∀ j t, 0 < w j t) (N : Matrix J J ℝ) (τ2 : ℝ)
    (hden : ∀ i j, (M.overlap i j).Nonempty → M.den w i j ≠ 0) (hJ : 2 ≤ Fintype.card J)
    {c : ℝ} (hc : ∀ i j, i ≠ j → M.muCov w N i j = c) :
    Core.UnbiasedMean (unequalCov w N τ2) (oneMean J T) (M.commonCovHat w) c := by
  have hn : (#(univ : Finset J).offDiag : ℝ) ≠ 0 := by
    rw [offDiag_card, card_univ]
    have : Fintype.card J < Fintype.card J * Fintype.card J := by nlinarith
    exact_mod_cast (Nat.sub_pos_of_lt this).ne'
  refine (M.commonCovHat_unbiasedMean w hw N τ2 hden).congr (fun _ => rfl) ?_
  rw [sum_congr rfl fun p hp => hc p.1 p.2 (mem_offDiag.mp hp).2.2, sum_const, nsmul_eq_mul]
  field_simp

/-- Under a common noise covariance, every entry of the common table `sigCommon` is unbiased for
the entry of the true table. -/
theorem sigCommon_unbiasedMean (hw : ∀ j t, 0 < w j t) (N : Matrix J J ℝ) (τ2 : ℝ)
    (hden : ∀ i j, (M.overlap i j).Nonempty → M.den w i j ≠ 0) (hJ : 2 ≤ Fintype.card J)
    {c : ℝ} (hc : ∀ i j, i ≠ j → M.muCov w N i j = c) (i j : J) :
    Core.UnbiasedMean (unequalCov w N τ2) (oneMean J T) (fun X => M.sigCommon w X i j)
      (M.muCov w N i j) := by
  by_cases h : i = j
  · subst h
    exact (M.sigRhoHat_unbiasedMean w hw N τ2 i i (hden i i)).congr
      (fun X => by simp [sigCommon]) rfl
  · exact (M.commonCovHat_unbiasedMean_of w hw N τ2 hden hJ hc).congr
      (fun X => by simp [sigCommon, h]) (hc i j h).symm

/-- `ĉⱼ` on the common table has the same expectation as `ĉⱼ`. -/
theorem cHatCommon_unbiasedMean (hw : ∀ j t, 0 < w j t) (N : Matrix J J ℝ) (τ2 : ℝ)
    (hden : ∀ i j, (M.overlap i j).Nonempty → M.den w i j ≠ 0) (hJ : 2 ≤ Fintype.card J)
    {c : ℝ} (hc : ∀ i j, i ≠ j → M.muCov w N i j = c) (j : J) :
    Core.UnbiasedMean (unequalCov w N τ2) (oneMean J T) (fun X => M.cHatCommon w X j)
      (∑ i, ((if i = j then 1 else 0) - M.wtot w i / M.wall w) * M.muCov w N i j) :=
  Core.UnbiasedMean.sum univ fun i _ =>
    (M.sigCommon_unbiasedMean w hw N τ2 hden hJ hc i j).const_mul _

/-- `τ̂²` on the common table is unbiased: it differs from `τ̂²` by
`Σⱼ wⱼ*(ĉⱼ - ĉⱼ^common)/D`, which has expectation `0`. -/
theorem tauHatCommon_unbiasedMean (hw : ∀ j t, 0 < w j t) (N : Matrix J J ℝ) (τ2 : ℝ)
    (hden : ∀ i j, (M.overlap i j).Nonempty → M.den w i j ≠ 0) (hJ : 2 ≤ Fintype.card J)
    (hD : M.wall w - ∑ i, M.wtot w i ^ 2 / M.wall w ≠ 0)
    {c : ℝ} (hc : ∀ i j, i ≠ j → M.muCov w N i j = c) :
    Core.UnbiasedMean (unequalCov w N τ2) (oneMean J T) (M.tauHatCommon w) τ2 := by
  refine ((M.tauHat_unbiasedMean w hw N τ2 hden hD).add
    ((Core.UnbiasedMean.sum univ fun j _ =>
      ((M.cHat_unbiasedMean w hw N τ2 hden j).add
        ((M.cHatCommon_unbiasedMean w hw N τ2 hden hJ hc j).const_mul (-1))).const_mul
          (M.wtot w j)).const_mul (1 / (M.wall w - ∑ i, M.wtot w i ^ 2 / M.wall w)))).congr
    (fun X => ?_) ?_
  · have key : ∀ (f g h : J → ℝ) (D : ℝ), (∑ j, M.wtot w j * (f j - h j)) / D
          + 1 / D * ∑ j, M.wtot w j * (h j + -1 * g j)
        = (∑ j, M.wtot w j * (f j - g j)) / D := fun f g h D => by
      simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, mul_neg, neg_one_mul,
        sum_neg_distrib]
      ring
    exact key _ _ _ _
  · simp

end CoreForm

section Special

variable {w} (sig : J → ℝ) (hw : ∀ j t, 0 < w j t) (hσ : ∀ j t, M.σ j t = sig j / √(w j t))
include hw hσ

omit [Fintype J] [DecidableEq J] [Fintype T] in
/-- From eq. (29): on `Tⱼ` the special case still gives `aⱼₜ = wⱼₜ/wⱼ*`. -/
theorem a_special (j : J) {t : T} (ht : t ∈ M.obs j) : M.a j t = w j t / M.wtot w j := by
  have hs : sig j ≠ 0 := by
    intro h; have := M.σ_pos j t; rw [hσ, h, zero_div] at this; exact lt_irrefl _ this
  have hsq : ∀ s, M.σ j s ^ 2 = sig j ^ 2 / w j s := fun s => by
    rw [hσ, div_pow, Real.sq_sqrt (hw j s).le]
  simp only [a, ht, ↓reduceIte, hsq, inv_div]
  rw [← sum_div, div_div_div_cancel_right₀ (pow_ne_zero 2 hs), wtot]

omit [Fintype J] [DecidableEq J] [Fintype T] in
/-- Eq. (37) over the shared periods: `σ²ᵢⱼρᵢⱼ = (Sᵢⱼ/(wᵢ*wⱼ*)) σᵢσⱼρᵢⱼ`. -/
theorem σ2ρ_special (i j : J) :
    M.σ2 i j * M.ρ i j
      = M.sqrtSum w i j / (M.wtot w i * M.wtot w j) * (sig i * sig j * M.ρ i j) := by
  -- `aᵢₜσᵢₜ = σᵢ√wᵢₜ/wᵢ*` on `Tᵢ`.
  have key : ∀ k t, t ∈ M.obs k → M.a k t * M.σ k t = sig k * √(w k t) / M.wtot w k :=
    fun k t ht => by
      rw [M.a_special sig hw hσ k ht, hσ]
      have := Real.sqrt_pos.mpr (hw k t)
      rw [← Real.sq_sqrt (hw k t).le]
      field_simp
      rw [Real.sqrt_sq (Real.sqrt_nonneg _)]; ring
  simp only [σ2, sqrtSum, sum_mul, div_mul_eq_mul_div, sum_div]
  refine sum_congr rfl fun t ht => ?_
  rw [Real.sqrt_mul (hw i t).le,
    show M.a i t * M.a j t * M.σ i t * M.σ j t = (M.a i t * M.σ i t) * (M.a j t * M.σ j t) by ring,
    key i t (mem_inter.mp ht).1, key j t (mem_inter.mp ht).2]
  ring

omit [Fintype J] [Fintype T] in
/-- **The thesis table is `unequalCov` at the noise table `Nᵢⱼ = σᵢσⱼρᵢⱼ`**
(`σⱼₜ = σⱼ/√wⱼₜ`, §2.8): `cov(μᵢₜ, μⱼₛ) = δₜₛ Nᵢⱼ/√(wᵢₜwⱼₛ) + τ²δᵢⱼ`. -/
lemma cov_eq_unequalCov (p q : J × T) :
    M.toModel.cov p q
      = unequalCov w (Matrix.of fun i j => sig i * sig j * M.ρ i j) M.τ2 p q := by
  simp only [Model.cov, Model.obsCov, unequalCov, Matrix.of_apply, hσ]
  by_cases h : p.2 = q.2
  · simp only [h, ite_true, mul_one]
    rw [Real.sqrt_mul (hw _ _).le]
    have := Real.sqrt_pos.mpr (hw p.1 q.2)
    have := Real.sqrt_pos.mpr (hw q.1 q.2)
    field_simp
  · simp [h]

/-- **`Model.Unbiased` is `Core.UnbiasedMean`** for the table `unequalCov` at the thesis noise
table and the design of one mean. -/
theorem unbiased_iff_mean {f : (J × T → ℝ) → ℝ} {θ : ℝ} :
    M.toModel.Unbiased f θ ↔
      Core.UnbiasedMean (unequalCov w (Matrix.of fun i j => sig i * sig j * M.ρ i j) M.τ2)
        (oneMean J T) f θ := by
  have h : M.toModel.cov = unequalCov w (Matrix.of fun i j => sig i * sig j * M.ρ i j) M.τ2 :=
    funext fun p => funext fun q => M.cov_eq_unequalCov sig hw hσ p q
  unfold Model.Unbiased
  rw [h]
  exact Model.unbiasedCov_iff_unbiasedMean

omit [Fintype J] [DecidableEq J] [Fintype T] in
/-- The covariance of the noise of `μ̂ᵢ, μ̂ⱼ` at the thesis noise table is `σ²ᵢⱼρᵢⱼ` (eq. (37)). -/
lemma muCov_eq (i j : J) :
    M.muCov w (Matrix.of fun i j => sig i * sig j * M.ρ i j) i j = M.σ2 i j * M.ρ i j := by
  rw [M.σ2ρ_special sig hw hσ, muCov, Matrix.of_apply]

/-- PLAN G1: the weighted cross-product `Qᵢⱼ = Σ_{t∈Tᵢⱼ} √(wᵢₜwⱼₜ)(μᵢₜ - μ̂ᵢ)(μⱼₜ - μ̂ⱼ)` has
expectation `σᵢσⱼρᵢⱼ(nᵢⱼ + Sᵢⱼ²/(wᵢ*wⱼ*))`; with every cohort observed, `nᵢⱼ = T - 2`. -/
theorem qHat_unbiased (i j : J) :
    M.toModel.Unbiased (fun X => M.qHat w X i j)
      (sig i * sig j * M.ρ i j
        * (M.count w i j + M.sqrtSum w i j ^ 2 / (M.wtot w i * M.wtot w j))) :=
  ((M.unbiased_iff_mean sig hw hσ).2 ((M.qHat_unbiasedMean w hw _ _ i j).congr
    (fun _ => rfl) (by simp only [Matrix.of_apply]))).congr (fun _ => rfl) rfl

/-- Eq. (39), first line, with the per-pair count: `σ²ᵢⱼρᵢⱼ^` is unbiased whenever
the denominator is positive (or there is no shared period, when both sides are `0`).
Proof: `σ²ᵢⱼρᵢⱼ^ = Qᵢⱼ/(Sᵢⱼ + nᵢⱼwᵢ*wⱼ*/Sᵢⱼ)` and `qHat_unbiased`. -/
theorem sigRhoHat_unbiased (i j : J) (hden : (M.overlap i j).Nonempty → 0 < M.den w i j) :
    M.toModel.Unbiased (fun X => M.sigRhoHat w X i j) (M.σ2 i j * M.ρ i j) :=
  (M.unbiased_iff_mean sig hw hσ).2 <|
    (M.sigRhoHat_unbiasedMean w hw _ _ i j fun h => (hden h).ne').congr (fun _ => rfl)
      (M.muCov_eq sig hw hσ i j)

/-- `ĉⱼ` is unbiased for `cⱼ = Σᵢ (δᵢⱼ - wᵢ*/w**) σ²ᵢⱼρᵢⱼ`, whenever the
denominators are positive. -/
theorem cHat_unbiased (hden : ∀ i j, (M.overlap i j).Nonempty → 0 < M.den w i j) (j : J) :
    M.toModel.Unbiased (fun X => M.cHat w X j)
      (∑ i, ((if i = j then 1 else 0) - M.wtot w i / M.wall w) * (M.σ2 i j * M.ρ i j)) :=
  (M.unbiased_iff_mean sig hw hσ).2 <|
    (M.cHat_unbiasedMean w hw _ _ (M.den_ne w hden) j).congr (fun _ => rfl)
      (sum_congr rfl fun i _ => by rw [M.muCov_eq sig hw hσ])

/-- PLAN G1: with a common covariance `σ²ᵢⱼρᵢⱼ = c` for all `i ≠ j` (and `J ≥ 2`), the average
`ĉ` of the pair estimators is unbiased for `c`. -/
theorem commonCovHat_unbiased (hJ : 2 ≤ Fintype.card J)
    (hden : ∀ i j, (M.overlap i j).Nonempty → 0 < M.den w i j)
    {c : ℝ} (hc : ∀ i j, i ≠ j → M.σ2 i j * M.ρ i j = c) :
    M.toModel.Unbiased (M.commonCovHat w) c :=
  (M.unbiased_iff_mean sig hw hσ).2 <|
    M.commonCovHat_unbiasedMean_of w hw _ _ (M.den_ne w hden) hJ fun i j hij => by
      rw [M.muCov_eq sig hw hσ, hc i j hij]

/-- PLAN G1: with a common correlation `ρᵢⱼ = r` for all `i ≠ j`, the pooled `ρ̂` with the true
`σⱼ` in its denominator is unbiased for `r` (whenever that denominator is nonzero).
Proof: sum `qHat_unbiased` over the pairs. -/
theorem rhoPooled_unbiased {r : ℝ} (hρ : ∀ i j, i ≠ j → M.ρ i j = r)
    (hD : ∑ p ∈ (univ : Finset J).offDiag, sig p.1 * sig p.2
        * (M.count w p.1 p.2 + M.sqrtSum w p.1 p.2 ^ 2 / (M.wtot w p.1 * M.wtot w p.2)) ≠ 0) :
    M.toModel.Unbiased (M.rhoPooled w sig) r := by
  refine (M.unbiased_iff_mean sig hw hσ).2 <|
    (M.rhoPooled_unbiasedMean w hw sig _ _).congr (fun _ => rfl) ?_
  rw [sum_congr rfl fun p hp => by
    rw [Matrix.of_apply, hρ p.1 p.2 (mem_offDiag.mp hp).2.2]]
  rw [div_eq_iff hD, mul_sum]
  exact sum_congr rfl fun p _ => by ring

/-- Eq. (39): `τ̂²` is unbiased. Needs `J ≥ 2` and a positive denominator for every
overlapping pair (e.g. `|Tᵢⱼ| ≠ 1` for all `i, j`, `den_pos_of_two_le`). -/
theorem tauHat_unbiased (hJ : 2 ≤ Fintype.card J)
    (hden : ∀ i j, (M.overlap i j).Nonempty → 0 < M.den w i j) :
    M.toModel.Unbiased (M.tauHat w) M.τ2 :=
  (M.unbiased_iff_mean sig hw hσ).2 <|
    M.tauHat_unbiasedMean w hw _ _ (M.den_ne w hden) (M.wall_sub_ne_zero w hw hJ)

/-- PLAN G1: under a common covariance `σ²ᵢⱼρᵢⱼ = c` (`i ≠ j`), every entry of the
common-covariance table is unbiased for `σ²ᵢⱼρᵢⱼ`. -/
theorem sigCommon_unbiased (hJ : 2 ≤ Fintype.card J)
    (hden : ∀ i j, (M.overlap i j).Nonempty → 0 < M.den w i j)
    {c : ℝ} (hc : ∀ i j, i ≠ j → M.σ2 i j * M.ρ i j = c) (i j : J) :
    M.toModel.Unbiased (fun X => M.sigCommon w X i j) (M.σ2 i j * M.ρ i j) :=
  (M.unbiased_iff_mean sig hw hσ).2 <|
    (M.sigCommon_unbiasedMean w hw _ _ (M.den_ne w hden) hJ
      (fun i j hij => by rw [M.muCov_eq sig hw hσ, hc i j hij]) i j).congr (fun _ => rfl)
      (M.muCov_eq sig hw hσ i j)

/-- PLAN G1: under a common covariance, `ĉⱼ` on the common table is unbiased for the same
`cⱼ = Σᵢ (δᵢⱼ - wᵢ*/w**) σ²ᵢⱼρᵢⱼ` as `ĉⱼ` itself. -/
theorem cHatCommon_unbiased (hJ : 2 ≤ Fintype.card J)
    (hden : ∀ i j, (M.overlap i j).Nonempty → 0 < M.den w i j)
    {c : ℝ} (hc : ∀ i j, i ≠ j → M.σ2 i j * M.ρ i j = c) (j : J) :
    M.toModel.Unbiased (fun X => M.cHatCommon w X j)
      (∑ i, ((if i = j then 1 else 0) - M.wtot w i / M.wall w) * (M.σ2 i j * M.ρ i j)) :=
  (M.unbiased_iff_mean sig hw hσ).2 <|
    (M.cHatCommon_unbiasedMean w hw _ _ (M.den_ne w hden) hJ
      (fun i j hij => by rw [M.muCov_eq sig hw hσ, hc i j hij]) j).congr (fun _ => rfl)
      (sum_congr rfl fun i _ => by rw [M.muCov_eq sig hw hσ])

/-- PLAN G1: under a common covariance, `τ̂²` on the common table is unbiased.
Proof: it differs from `τ̂²` (39) by `Σⱼ wⱼ*(ĉⱼ - ĉⱼ^common)/D`, which has expectation 0. -/
theorem tauHatCommon_unbiased (hJ : 2 ≤ Fintype.card J)
    (hden : ∀ i j, (M.overlap i j).Nonempty → 0 < M.den w i j)
    {c : ℝ} (hc : ∀ i j, i ≠ j → M.σ2 i j * M.ρ i j = c) :
    M.toModel.Unbiased (M.tauHatCommon w) M.τ2 :=
  (M.unbiased_iff_mean sig hw hσ).2 <|
    M.tauHatCommon_unbiasedMean w hw _ _ (M.den_ne w hden) hJ (M.wall_sub_ne_zero w hw hJ)
      (fun i j hij => by rw [M.muCov_eq sig hw hσ, hc i j hij])

/-- Eq. (39), last line: `K̂ᵢⱼ` is unbiased for `Kᵢⱼ`. -/
theorem KHat_unbiased (hJ : 2 ≤ Fintype.card J)
    (hden : ∀ i j, (M.overlap i j).Nonempty → 0 < M.den w i j) (i j : J) :
    M.toModel.Unbiased (fun X => M.KHat w X i j) (M.K i j) :=
  (M.unbiased_iff_mean sig hw hσ).2 <|
    (M.KHat_unbiasedMean w hw _ _ (M.den_ne w hden) (M.wall_sub_ne_zero w hw hJ) i j).congr
      (fun _ => rfl) (by rw [M.K_apply, M.muCov_eq sig hw hσ])

omit hσ hw [Fintype T] in
/-- `K̂ᵢⱼ` reads only observed cells. -/
theorem KHat_observed (i j : J) : M.Observed (fun X => M.KHat w X i j) := by
  intro X Y hXY
  have hmu : ∀ k, M.muHat w X k = M.muHat w Y k := fun k =>
    sum_congr rfl fun t ht => by rw [hXY k t ht]
  have hsig : ∀ k l, M.sigRhoHat w X k l = M.sigRhoHat w Y k l := fun k l => by
    simp only [sigRhoHat, hmu]
    congr 1
    refine sum_congr rfl fun t ht => ?_
    rw [hXY k t (mem_inter.mp ht).1, hXY l t (mem_inter.mp ht).2]
  simp only [KHat, tauHat, cHat, hmu, hsig]

omit hσ [Fintype J] [DecidableEq J] [Fintype T] in
/-- Eq. (41) with unequal lengths: on the diagonal the estimator is Bühlmann–Straub
with the cohort's own length, `σ̂ⱼ²/wⱼ*`, `σ̂ⱼ² = Σ_{t∈Tⱼ} wⱼₜ(μⱼₜ - μ̂ⱼ)²/(|Tⱼ| - 1)`. -/
theorem sigRhoHat_self (X : J × T → ℝ) (j : J) :
    M.sigRhoHat w X j j
      = (∑ t ∈ M.obs j, w j t * (X (j, t) - M.muHat w X j) ^ 2 / ((#(M.obs j) : ℝ) - 1))
        / M.wtot w j := by
  have hW : 0 < M.wtot w j := M.wtot_pos hw j
  have hS : M.sqrtSum w j j = M.wtot w j := M.sqrtSum_self hw j
  rw [sigRhoHat, den, hS, M.count_self w hw j, ← sum_div, div_div,
    show M.wtot w j + ((#(M.obs j) : ℝ) - 2) * M.wtot w j * M.wtot w j / M.wtot w j
      = ((#(M.obs j) : ℝ) - 1) * M.wtot w j by field_simp; ring]
  congr 1
  simp only [overlap, inter_self]
  refine sum_congr rfl fun t _ => ?_
  rw [Real.sqrt_mul_self (hw j t).le]; ring

end Special

/-! ### Balance (§2.9) with unequal lengths -/

section Balance

variable {w} (s : ℝ) (hw : ∀ j t, 0 < w j t) (hσ : ∀ j t, M.σ j t = s / √(w j t))
  (hρ : ∀ i j, M.ρ i j = if i = j then 1 else 0)
include hw hσ hρ

omit [Fintype J] [DecidableEq J] [Fintype T] hρ in
/-- Bühlmann–Straub with unequal lengths, eq. (30): `σ²ⱼⱼ = s²/wⱼ*`, `wⱼ* = Σ_{t∈Tⱼ} wⱼₜ`. -/
theorem σ2_bs (j : J) : M.σ2 j j = s ^ 2 / M.wtot w j := by
  have h := M.σ2ρ_special (fun _ => s) hw hσ j j
  have hS : M.sqrtSum w j j = M.wtot w j := M.sqrtSum_self hw j
  have hW : 0 < M.wtot w j := M.wtot_pos hw j
  rw [M.ρ_self, mul_one, mul_one, hS] at h
  rw [h]
  field_simp

omit [Fintype T] in
/-- The Bühlmann–Straub factor is the proposed one: `zⱼ = wⱼ*/(wⱼ* + κ)`, `κ = s²/τ²`. -/
theorem bestZ_bs (hJ : 1 < Fintype.card J) (j : J) :
    (M.moments j).bestZ = M.wtot w j / (M.wtot w j + s ^ 2 / M.τ2) := by
  have h0 : ∀ i j, i ≠ j → M.σ2 i j * M.ρ i j = 0 := fun i j h => by
    simp [hρ, h]
  have hW : 0 < M.wtot w j := M.wtot_pos hw j
  have := M.τ2_pos.ne'
  rw [M.bestZ_of_diag h0 hJ, M.σ2_bs s hw hσ]
  field_simp

omit [Fintype T] in
/-- `bⱼ = zⱼ / z*` with `zⱼ = wⱼ*/(wⱼ* + κ)`. -/
theorem b_bs (j : J) :
    M.b j = M.wtot w j / (M.wtot w j + s ^ 2 / M.τ2)
      / ∑ i, M.wtot w i / (M.wtot w i + s ^ 2 / M.τ2) := by
  have h0 : ∀ i j, i ≠ j → M.σ2 i j * M.ρ i j = 0 := fun i j h => by
    simp [hρ, h]
  have hτ := M.τ2_pos
  have key : ∀ i, (M.τ2 + M.σ2 i i)⁻¹ = M.wtot w i / (M.wtot w i + s ^ 2 / M.τ2) / M.τ2 :=
    fun i => by
      have hW : 0 < M.wtot w i := M.wtot_pos hw i
      have : 0 ≤ s ^ 2 / M.τ2 := div_nonneg (sq_nonneg s) hτ.le
      have : M.wtot w i + s ^ 2 / M.τ2 ≠ 0 := by positivity
      rw [M.σ2_bs s hw hσ]
      field_simp
  rw [M.b_of_diag h0, key]
  simp only [key, ← sum_div]
  rw [div_div_div_cancel_right₀ hτ.ne']

omit [Fintype T] in
/-- The balance property (§2.9) with unequal lengths: in the Bühlmann–Straub case,
with `wⱼ*` summed over `Tⱼ` only, `Σⱼ wⱼ*(1 - zⱼ)(μ̂ⱼ - μ̂) = 0` for all data. -/
theorem balance (hJ : 1 < Fintype.card J) (X : J × T → ℝ) :
    ∑ j, M.wtot w j * (1 - (M.moments j).bestZ)
      * (M.muHat w X j - ∑ i, M.b i * M.muHat w X i) = 0 := by
  have : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  have hW : ∀ j, 0 < M.wtot w j := M.wtot_pos hw
  have hs : s ≠ 0 := by
    obtain ⟨j⟩ := this
    obtain ⟨t, -⟩ := M.obs_nonempty j
    intro h; have := M.σ_pos j t; rw [hσ, h, zero_div] at this; exact lt_irrefl _ this
  have hκ : 0 < s ^ 2 / M.τ2 := div_pos (by positivity) M.τ2_pos
  have key := bs_balance (M.wtot w) (s ^ 2 / M.τ2) hκ hW (M.muHat w X)
  have hb : ∑ i, M.b i * M.muHat w X i
      = (∑ i, M.wtot w i / (M.wtot w i + s ^ 2 / M.τ2) * M.muHat w X i)
        / ∑ i, M.wtot w i / (M.wtot w i + s ^ 2 / M.τ2) := by
    rw [sum_div]
    exact sum_congr rfl fun i _ => by rw [M.b_bs s hw hσ hρ]; ring
  simp only [M.bestZ_bs s hw hσ hρ hJ, hb]
  exact key

omit [Fintype T] in
/-- The balance property in its original form: charging `μ̂ⱼᵇ = zⱼμ̂ⱼ + (1 - zⱼ)μ̂` on
the observed periods reproduces the observed total, `Σⱼ Σ_{t∈Tⱼ} wⱼₜμⱼₜ`. -/
theorem balance_total (hJ : 1 < Fintype.card J) (X : J × T → ℝ) :
    ∑ j, ∑ t ∈ M.obs j, w j t * X (j, t)
      = ∑ j, ∑ t ∈ M.obs j, w j t * ((M.moments j).bestZ * M.muHat w X j
          + (1 - (M.moments j).bestZ) * ∑ i, M.b i * M.muHat w X i) := by
  have h1 : ∀ j, ∑ t ∈ M.obs j, w j t * X (j, t) = M.wtot w j * M.muHat w X j := fun j => by
    have hW : M.wtot w j ≠ 0 := (M.wtot_pos hw j).ne'
    simp only [muHat, mul_sum]
    refine sum_congr rfl fun t _ => ?_
    field_simp
  have h2 : ∀ j (c : ℝ), ∑ t ∈ M.obs j, w j t * c = M.wtot w j * c := fun j c => by
    rw [← sum_mul]; rfl
  rw [← sub_eq_zero, ← sum_sub_distrib, ← M.balance s hw hσ hρ hJ X]
  refine sum_congr rfl fun j _ => ?_
  rw [h1, h2]
  ring

end Balance
end Unequal

end Credibility
