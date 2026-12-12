import Credibility.UnequalEstimation

/-!
# Parameter estimation (thesis §2.8, eqs. (37)–(41))

Special case `σⱼₜ = σⱼ/√wⱼₜ` with known volumes `wⱼₜ > 0`: Bühlmann–Straub, but
with a cohort-dependent base variance `σⱼ²` and correlations `ρᵢⱼ`.

Expectation and unbiasedness of quadratic estimators are in `Expectation.lean`.
The thesis observes every cohort in every period: this is `Unequal` with `Tⱼ = T`
(`toUnequal`). Every estimator has one unbiasedness theorem, the `Core.UnbiasedMean` form at the
thesis noise table in `UnequalEstimation.lean` (`Unequal.sigRhoHat_unbiasedMean`, `cHat_`,
`tauHat_`, `KHat_`, `qHat_`, `commonCovHat_`, `rhoPooled_`, `cHatCommon_`, `tauHatCommon_`): with
`Tⱼ = T` and `T ≥ 2` every denominator is nonzero (`toUnequal_den_ne`), and `J ≥ 2` makes
`w** - Σⱼ wⱼ*²/w**` nonzero (`Unequal.wall_sub_ne_zero`). `unbiased_of_mean` takes such a form
back to `Model.Unbiased` for the files that still use that notion (`tauHatBS_unbiased_*`,
`Hierarchical.lean`).

Data are indexed by `p = (j, t) : J × T`.
-/

open Finset

namespace Credibility.Model

variable {J T : Type*} [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T]
variable (M : Model J T)

/-- The display before (37): `E[(μᵢₜ - μ̂ᵢ)(μⱼₜ - μ̂ⱼ)] = (1 - aᵢₜ - aⱼₜ)σᵢₜσⱼₜρᵢⱼ + σ²ᵢⱼρᵢⱼ`,
for any `σⱼₜ`. -/
theorem unbiased_dev (i j : J) (t : T) :
    M.Unbiased (fun X => (X (i, t) - ∑ s, M.a i s * X (i, s)) * (X (j, t) - ∑ s, M.a j s * X (j, s)))
      ((1 - M.a i t - M.a j t) * M.σ i t * M.σ j t * M.ρ i j + M.σ2 i j * M.ρ i j) := by
  have : Nonempty T := ⟨t⟩
  refine (M.toUnequal.unbiased_dev i j (t := t) (by simp [Unequal.overlap, toUnequal])).congr
    (fun X => by rw [toUnequal_a]; rfl) (by rw [toUnequal_a, toUnequal_σ2]; rfl)

/-! ### The special case `σⱼₜ = σⱼ/√wⱼₜ` -/

variable (w : J → T → ℝ)

/-- `wⱼ* = Σₜ wⱼₜ`. -/
def wtot (j : J) : ℝ := ∑ t, w j t

/-- `w** = Σⱼ wⱼ*`. -/
def wall : ℝ := ∑ j, wtot w j

variable {w} in
omit [Fintype J] [DecidableEq J] [DecidableEq T] in
lemma wtot_pos [Nonempty T] (hw : ∀ j t, 0 < w j t) (j : J) : 0 < wtot w j :=
  sum_pos (fun t _ => hw j t) univ_nonempty

/-- `Sᵢⱼ = Σₜ √(wᵢₜwⱼₜ)`. -/
noncomputable def sqrtSum (i j : J) : ℝ := ∑ t, √(w i t * w j t)

/-- `μ̂ⱼ = Σₜ (wⱼₜ/wⱼ*) μⱼₜ`. -/
noncomputable def muHat (X : J × T → ℝ) (j : J) : ℝ := ∑ t, w j t / wtot w j * X (j, t)

/-- The estimator of `σ²ᵢⱼρᵢⱼ`, first line of eq. (39). -/
noncomputable def sigRhoHat (X : J × T → ℝ) (i j : J) : ℝ :=
  (∑ t, √(w i t * w j t) * (X (i, t) - muHat w X i) * (X (j, t) - muHat w X j))
    / (sqrtSum w i j + ((Fintype.card T : ℝ) - 2) * wtot w i * wtot w j / sqrtSum w i j)

/-- `Qᵢⱼ = Σₜ √(wᵢₜwⱼₜ)(μᵢₜ - μ̂ᵢ)(μⱼₜ - μ̂ⱼ)`, the numerator of eq. (39). -/
noncomputable def qHat (X : J × T → ℝ) (i j : J) : ℝ :=
  ∑ t, √(w i t * w j t) * (X (i, t) - muHat w X i) * (X (j, t) - muHat w X j)

/-- PLAN G1, one common covariance: `ĉ`, the average of `σ²ᵢⱼρᵢⱼ^` over the pairs `i ≠ j`. -/
noncomputable def commonCovHat (X : J × T → ℝ) : ℝ :=
  (∑ p ∈ (univ : Finset J).offDiag, sigRhoHat w X p.1 p.2) / #(univ : Finset J).offDiag

/-- PLAN G1, one common correlation:
`ρ̂ = Σ_{i≠j} Qᵢⱼ / Σ_{i≠j} σᵢσⱼ((T - 2) + Sᵢⱼ²/(wᵢ*wⱼ*))` with given `σⱼ`. -/
noncomputable def rhoPooled (sig : J → ℝ) (X : J × T → ℝ) : ℝ :=
  (∑ p ∈ (univ : Finset J).offDiag, qHat w X p.1 p.2)
    / ∑ p ∈ (univ : Finset J).offDiag, sig p.1 * sig p.2
        * (((Fintype.card T : ℝ) - 2) + sqrtSum w p.1 p.2 ^ 2 / (wtot w p.1 * wtot w p.2))

/-- PLAN G1: the table with every off-diagonal entry replaced by the common `ĉ`. -/
noncomputable def sigCommon (X : J × T → ℝ) (i j : J) : ℝ :=
  if i = j then sigRhoHat w X j j else commonCovHat w X

/-- PLAN G1: `ĉⱼ` of eq. (39) on the common-covariance table. -/
noncomputable def cHatCommon (X : J × T → ℝ) (j : J) : ℝ :=
  ∑ i, ((if i = j then 1 else 0) - wtot w i / wall w) * sigCommon w X i j

/-- PLAN G1: `τ̂²` of eq. (39) on the common-covariance table. -/
noncomputable def tauHatCommon (X : J × T → ℝ) : ℝ :=
  (∑ j, wtot w j * ((muHat w X j - ∑ i, wtot w i / wall w * muHat w X i) ^ 2 - cHatCommon w X j))
    / (wall w - ∑ i, wtot w i ^ 2 / wall w)

/-- `ĉⱼ = Σᵢ (δᵢⱼ - wᵢ*/w**) σ²ᵢⱼρᵢⱼ^`, eq. (39). -/
noncomputable def cHat (X : J × T → ℝ) (j : J) : ℝ :=
  ∑ i, ((if i = j then 1 else 0) - wtot w i / wall w) * sigRhoHat w X i j

/-- The estimator of `τ²`, eq. (39). -/
noncomputable def tauHat (X : J × T → ℝ) : ℝ :=
  (∑ j, wtot w j * ((muHat w X j - ∑ i, wtot w i / wall w * muHat w X i) ^ 2 - cHat w X j))
    / (wall w - ∑ i, wtot w i ^ 2 / wall w)

/-- `K̂ᵢⱼ = σ²ᵢⱼρᵢⱼ^ + τ̂²δᵢⱼ`, last line of eq. (39). -/
noncomputable def KHat (X : J × T → ℝ) (i j : J) : ℝ :=
  sigRhoHat w X i j + tauHat w X * (if i = j then 1 else 0)

/-- The classical Bühlmann–Straub variance estimate, eq. (13):
`σ̂² = (1/J) Σⱼ σ̂ⱼ²` with `σ̂ⱼ² = Σₜ wⱼₜ(μⱼₜ - μ̂ⱼ)²/(T - 1)`. The thesis writes `1/T`, a typo
(Finding 7): there are `J` terms. -/
noncomputable def sigHatBS (X : J × T → ℝ) : ℝ :=
  (∑ j, ∑ t, w j t * (X (j, t) - muHat w X j) ^ 2 / ((Fintype.card T : ℝ) - 1))
    / (Fintype.card J : ℝ)

/-- The classical Bühlmann–Straub estimator of `τ²`, eq. (13):
`τ̂² = (Σⱼ wⱼ*(μ̂ⱼ - Σᵢ (wᵢ*/w**) μ̂ᵢ)² - (J - 1)σ̂²)/(w** - Σⱼ wⱼ*²/w**)`. -/
noncomputable def tauHatBS (X : J × T → ℝ) : ℝ :=
  (∑ j, wtot w j * (muHat w X j - ∑ i, wtot w i / wall w * muHat w X i) ^ 2
      - ((Fintype.card J : ℝ) - 1) * sigHatBS w X)
    / (wall w - ∑ i, wtot w i ^ 2 / wall w)

/-! ### Back to the thesis: the estimators of `Unequal` with `Tⱼ = T` -/

omit [Fintype J] [DecidableEq J] [DecidableEq T] in
lemma toUnequal_wtot [Nonempty T] : M.toUnequal.wtot w = wtot w := rfl

omit [DecidableEq J] [DecidableEq T] in
lemma toUnequal_wall [Nonempty T] : M.toUnequal.wall w = wall w := rfl

omit [Fintype J] [DecidableEq J] [DecidableEq T] in
lemma toUnequal_muHat [Nonempty T] (X : J × T → ℝ) : M.toUnequal.muHat w X = muHat w X := rfl

omit [Fintype J] [DecidableEq J] in
lemma toUnequal_sqrtSum [Nonempty T] : M.toUnequal.sqrtSum w = sqrtSum w := by
  funext i j; simp [Unequal.sqrtSum, sqrtSum, Unequal.overlap, toUnequal]

variable {w} in
omit [Fintype J] [DecidableEq J] in
/-- With `Tⱼ = T` the per-pair count is `T - 2`, so the estimators agree. -/
lemma toUnequal_sigRhoHat [Nonempty T] (hw : ∀ j t, 0 < w j t) (X : J × T → ℝ) :
    M.toUnequal.sigRhoHat w X = sigRhoHat w X := by
  funext i j
  rw [Unequal.sigRhoHat, Unequal.den, M.toUnequal.count_of_full w hw (fun _ => rfl),
    toUnequal_sqrtSum]
  simp [sigRhoHat, Unequal.overlap, toUnequal]
  rfl

variable {w} in
lemma toUnequal_tauHat [Nonempty T] (hw : ∀ j t, 0 < w j t) (X : J × T → ℝ) :
    M.toUnequal.tauHat w X = tauHat w X := by
  simp only [Unequal.tauHat, Unequal.cHat, M.toUnequal_sigRhoHat hw]; rfl

variable {w} in
omit [Fintype J] [DecidableEq J] in
/-- With `T ≥ 2` every denominator `Sᵢⱼ + (T - 2)wᵢ*wⱼ*/Sᵢⱼ` is nonzero. -/
lemma toUnequal_den_ne [Nonempty T] (hw : ∀ j t, 0 < w j t) (hT : 2 ≤ Fintype.card T) :
    ∀ i j, (M.toUnequal.overlap i j).Nonempty → M.toUnequal.den w i j ≠ 0 := fun _ _ _ =>
  (M.toUnequal.den_pos_of_two_le w hw (by simpa [Unequal.overlap, toUnequal] using hT)).ne'

variable {w} (sig : J → ℝ) (hw : ∀ j t, 0 < w j t) (hσ : ∀ j t, M.σ j t = sig j / √(w j t))
include hw hσ

/-- **The thesis model is the Core form at the thesis noise table.** With `σⱼₜ = σⱼ/√wⱼₜ` the
covariance of `M` is `unequalCov` at `Nᵢⱼ = σᵢσⱼρᵢⱼ` (`Unequal.cov_eq_unequalCov`), so a
`Core.UnbiasedMean` statement there (`Unequal.sigRhoHat_unbiasedMean`, `tauHat_unbiasedMean`, …)
is `M.Unbiased`. -/
theorem unbiased_of_mean [Nonempty T] {f : (J × T → ℝ) → ℝ} {θ : ℝ}
    (h : Core.UnbiasedMean (Unequal.unequalCov w (Matrix.of fun i j => sig i * sig j * M.ρ i j) M.τ2)
      (oneMean J T) f θ) : M.Unbiased f θ :=
  (M.toUnequal.unbiased_iff_mean sig hw hσ).2 h

/-- The noise covariance of `μ̂ᵢ, μ̂ⱼ` at the thesis table is `σ²ᵢⱼρᵢⱼ` (eq. (37)): the value of the
Core forms (`Unequal.sigRhoHat_unbiasedMean`, …) is the thesis value. -/
lemma toUnequal_muCov [Nonempty T] (i j : J) :
    M.toUnequal.muCov w (Matrix.of fun i j => sig i * sig j * M.ρ i j) i j = M.σ2 i j * M.ρ i j := by
  have := M.toUnequal.muCov_eq sig hw hσ i j
  rwa [M.toUnequal_σ2] at this

omit [Fintype J] [DecidableEq J] [DecidableEq T] in
/-- §2.8, from eq. (29): the special case still gives `aⱼₜ = wⱼₜ/wⱼ*`. -/
theorem a_special (j : J) (t : T) : M.a j t = w j t / wtot w j := by
  have : Nonempty T := ⟨t⟩
  classical
  rw [← M.toUnequal_a]
  exact M.toUnequal.a_special sig hw hσ j (mem_univ t)

omit [Fintype J] [DecidableEq J] [DecidableEq T] in
/-- Eq. (37): `σ²ᵢⱼρᵢⱼ = (Sᵢⱼ/(wᵢ*wⱼ*)) σᵢσⱼρᵢⱼ`. -/
theorem σ2ρ_special (i j : J) :
    M.σ2 i j * M.ρ i j = sqrtSum w i j / (wtot w i * wtot w j) * (sig i * sig j * M.ρ i j) := by
  rcases isEmpty_or_nonempty T with hT | hT
  · simp [σ2, sqrtSum]
  classical
  rw [← M.toUnequal_σ2, ← M.toUnequal_sqrtSum]
  exact M.toUnequal.σ2ρ_special sig hw hσ i j

omit hσ [Fintype J] [DecidableEq J] [DecidableEq T] in
/-- Eq. (41): on the diagonal the estimator is the Bühlmann–Straub one,
`σ²ⱼⱼ^ = σ̂ⱼ²/wⱼ*` with `σ̂ⱼ² = Σₜ wⱼₜ(μⱼₜ - μ̂ⱼ)²/(T - 1)` from eq. (13). -/
theorem sigRhoHat_self (X : J × T → ℝ) (j : J) :
    sigRhoHat w X j j
      = (∑ t, w j t * (X (j, t) - muHat w X j) ^ 2 / ((Fintype.card T : ℝ) - 1)) / wtot w j := by
  rcases isEmpty_or_nonempty T with hT | hT
  · simp [sigRhoHat]
  classical
  -- The estimator does not involve the model; any one will do.
  let M₀ : Model J T := ⟨1, fun _ _ => 1, fun _ _ => 1, one_pos, fun _ _ => one_pos,
    fun _ => rfl, fun _ _ => rfl⟩
  rw [← M₀.toUnequal_sigRhoHat hw, M₀.toUnequal.sigRhoHat_self hw X j]
  simp [toUnequal]
  rfl

/-- **The classical `τ̂²` on any model** (eq. (13)): `τ̂²` is unbiased for
`τ² + (Σⱼ wⱼ*cⱼ - ((J - 1)/J) Σⱼ wⱼ*σ²ⱼⱼρⱼⱼ)/D`, with `cⱼ = Σᵢ (δᵢⱼ - wᵢ*/w**)σ²ᵢⱼρᵢⱼ` and
`D = w** - Σᵢ wᵢ*²/w**`, for any correlations and base variances. Proof: it differs from the
thesis estimator (39) by `(Σⱼ wⱼ*ĉⱼ - (J - 1)σ̂²)/D`. -/
theorem tauHatBS_unbiased_general (hT : 2 ≤ Fintype.card T) (hJ : 2 ≤ Fintype.card J) :
    M.Unbiased (tauHatBS w) (M.τ2 + 1 / (wall w - ∑ i, wtot w i ^ 2 / wall w)
      * ((∑ j, wtot w j * ∑ i, ((if i = j then 1 else 0) - wtot w i / wall w)
          * (M.σ2 i j * M.ρ i j))
        + -(((Fintype.card J : ℝ) - 1) / Fintype.card J)
          * ∑ j, wtot w j * (M.σ2 j j * M.ρ j j))) := by
  have : Nonempty T := Fintype.card_pos_iff.mp (by omega)
  have hW : ∀ k, 0 < wtot w k := wtot_pos hw
  -- `wⱼ* σ²ⱼⱼ^` is the cohort's `σ̂ⱼ²`, eq. (41).
  have hself : ∀ X j, wtot w j * sigRhoHat w X j j
      = ∑ t, w j t * (X (j, t) - muHat w X j) ^ 2 / ((Fintype.card T : ℝ) - 1) := fun X j => by
    rw [sigRhoHat_self hw X j]; field_simp [(hW j).ne']
  have key : ∀ X, tauHat w X + 1 / (wall w - ∑ i, wtot w i ^ 2 / wall w)
      * ((∑ j, wtot w j * cHat w X j)
      + -(((Fintype.card J : ℝ) - 1) / Fintype.card J) * ∑ j, wtot w j * sigRhoHat w X j j)
        = tauHatBS w X := fun X => by
    simp only [tauHatBS, tauHat, sigHatBS, hself, mul_sub, sum_sub_distrib]
    field_simp
    ring
  -- The Core forms of `Unequal` at the full model (`Tⱼ = T`), at the thesis noise table.
  have hden := M.toUnequal_den_ne hw hT
  have hμ := M.toUnequal_muCov sig hw hσ
  have hs : ∀ i j, M.Unbiased (fun X => sigRhoHat w X i j) (M.σ2 i j * M.ρ i j) := fun i j =>
    M.unbiased_of_mean sig hw hσ
      ((M.toUnequal.sigRhoHat_unbiasedMean w hw _ _ i j (hden i j)).congr
        (fun X => by rw [M.toUnequal_sigRhoHat hw]) (hμ i j))
  have hc : ∀ j, M.Unbiased (fun X => cHat w X j)
      (∑ i, ((if i = j then 1 else 0) - wtot w i / wall w) * (M.σ2 i j * M.ρ i j)) := fun j =>
    M.unbiased_of_mean sig hw hσ
      ((M.toUnequal.cHat_unbiasedMean w hw _ _ hden j).congr
        (fun X => by simp only [Unequal.cHat, M.toUnequal_sigRhoHat hw]; rfl)
        (sum_congr rfl fun i _ => by rw [hμ, M.toUnequal_wtot, M.toUnequal_wall]))
  have hτ : M.Unbiased (tauHat w) M.τ2 :=
    M.unbiased_of_mean sig hw hσ
      ((M.toUnequal.tauHat_unbiasedMean w hw _ _ hden (M.toUnequal.wall_sub_ne_zero w hw hJ)).congr
        (fun X => M.toUnequal_tauHat hw X) rfl)
  exact (hτ.add
    (((Core.UnbiasedMean.sum univ fun j _ => (hc j).const_mul (wtot w j)).add
      ((Core.UnbiasedMean.sum univ fun j _ =>
        (hs j j).const_mul (wtot w j)).const_mul
          (-(((Fintype.card J : ℝ) - 1) / Fintype.card J)))).const_mul _)).congr key rfl

omit [Fintype J] [DecidableEq J] [DecidableEq T] in
/-- Under a common base variance `σⱼ = s`, `σ²ⱼⱼρⱼⱼ = s²/wⱼ*` (eqs. (37), (41)). -/
lemma σ2ρ_self_common {s : ℝ} (hs : ∀ j, sig j = s) (j : J) :
    M.σ2 j j * M.ρ j j = s ^ 2 / wtot w j := by
  rcases isEmpty_or_nonempty T with hT | hT
  · simp [σ2, wtot]
  have hS : sqrtSum w j j = wtot w j :=
    sum_congr rfl fun t _ => Real.sqrt_mul_self (hw j t).le
  rw [M.σ2ρ_special sig hw hσ, hS, hs, M.ρ_self]
  field_simp [(wtot_pos hw j).ne']

/-- **Finding 49: Bühlmann–Straub's `τ̂²` on correlated cohorts.** With a common base
variance `σⱼ = s` (the Bühlmann–Straub assumption) and any correlations, the classical `τ̂²`
of eq. (13) is unbiased not for `τ²` but for `τ² - c̄`, where
`c̄ = Σᵢ≠ₖ wᵢ*wₖ* σ²ᵢₖρᵢₖ / Σᵢ≠ₖ wᵢ*wₖ*` is the volume-weighted average noise covariance
between cohort means. So positively correlated cohorts make it low. -/
theorem tauHatBS_unbiased_corr (hT : 2 ≤ Fintype.card T) (hJ : 2 ≤ Fintype.card J) {s : ℝ}
    (hs : ∀ j, sig j = s) :
    M.Unbiased (tauHatBS w) (M.τ2
      - (∑ p ∈ (univ : Finset J).offDiag, wtot w p.1 * wtot w p.2 * (M.σ2 p.1 p.2 * M.ρ p.1 p.2))
        / ∑ p ∈ (univ : Finset J).offDiag, wtot w p.1 * wtot w p.2) := by
  have : Nonempty T := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  have hW : ∀ k, 0 < wtot w k := wtot_pos hw
  have hWall : 0 < wall w := sum_pos (fun k _ => hW k) univ_nonempty
  have hJ0 : (Fintype.card J : ℝ) ≠ 0 := by positivity
  refine (M.tauHatBS_unbiased_general sig hw hσ hT hJ).congr (fun _ => rfl) ?_
  have hdiag := M.σ2ρ_self_common sig hw hσ hs
  set N := ∑ p ∈ (univ : Finset J).offDiag,
    wtot w p.1 * wtot w p.2 * (M.σ2 p.1 p.2 * M.ρ p.1 p.2) with hN
  -- `Σᵢ≠ₖ wᵢwₖ = w**² - Σ wᵢ² = w** D`.
  have hden : ∑ p ∈ (univ : Finset J).offDiag, wtot w p.1 * wtot w p.2
      = wall w * (wall w - ∑ i, wtot w i ^ 2 / wall w) := by
    rw [Finset.sum_offDiag_eq univ fun a b => wtot w a * wtot w b, ← sum_mul_sum, ← sum_div, mul_sub,
      mul_div_cancel₀ _ hWall.ne']
    simp [wall, sq]
  -- `Σⱼ wⱼ cⱼ = Σⱼ wⱼCⱼⱼ - (N + Σⱼ wⱼ²Cⱼⱼ)/w**`.
  have h1 : ∑ j, wtot w j * ∑ i, ((if i = j then 1 else 0) - wtot w i / wall w)
        * (M.σ2 i j * M.ρ i j)
      = ∑ j, wtot w j * (M.σ2 j j * M.ρ j j)
        - (∑ j, ∑ i, wtot w i * wtot w j * (M.σ2 i j * M.ρ i j)) / wall w := by
    simp only [sub_mul, sum_sub_distrib, mul_sub, ite_mul, one_mul, zero_mul, sum_ite_eq',
      mem_univ, ite_true, mul_sum, sum_div]
    congr 1
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
  have h2 : ∑ j, ∑ i, wtot w i * wtot w j * (M.σ2 i j * M.ρ i j)
      = N + ∑ j, wtot w j * wtot w j * (M.σ2 j j * M.ρ j j) := by
    rw [sum_comm, hN, Finset.sum_offDiag_eq univ fun a b => wtot w a * wtot w b * (M.σ2 a b * M.ρ a b)]
    ring
  have h3 : ∑ j, wtot w j * (M.σ2 j j * M.ρ j j) = (Fintype.card J : ℝ) * s ^ 2 := by
    simp only [hdiag]
    rw [sum_congr rfl fun j _ => by rw [mul_div_cancel₀ _ (hW j).ne']]
    simp
  have h4 : ∑ j, wtot w j * wtot w j * (M.σ2 j j * M.ρ j j) = s ^ 2 * wall w := by
    simp only [hdiag, wall, mul_sum]
    exact sum_congr rfl fun j _ => by field_simp [(hW j).ne']
  rw [h1, h2, h3, h4, hden]
  field_simp
  ring

/-- PLAN G0, eq. (13): with uncorrelated cohorts (`ρᵢⱼ = 0` for `i ≠ j`) and a common
base variance `σⱼ = s` (the Bühlmann–Straub model), the classical `τ̂²` is unbiased: the
case `c̄ = 0` of `tauHatBS_unbiased_corr`. -/
theorem tauHatBS_unbiased (hT : 2 ≤ Fintype.card T) (hJ : 2 ≤ Fintype.card J)
    (hρ : ∀ i j, i ≠ j → M.ρ i j = 0) (s : ℝ) (hs : ∀ j, sig j = s) :
    M.Unbiased (tauHatBS w) M.τ2 := by
  refine (M.tauHatBS_unbiased_corr sig hw hσ hT hJ hs).congr (fun _ => rfl) ?_
  rw [sum_eq_zero fun p hp => by rw [hρ p.1 p.2 (mem_offDiag.mp hp).2.2]; ring]
  simp

end Credibility.Model
