import Mathlib
import Credibility.Henderson

/-!
# Tariff first, then experience (Finding 55)

Entity means `yⱼ = (Fβ)ⱼ + xⱼᵀδ + Uⱼ + εⱼ`: fixed effects `β` with design `F` (the intercept
`μ` is `F = 1`), random covariate effects `δ` with `Cov δ = Γ`, entity levels `U` with
`Cov U = τ²I` and noise `ε` with `Cov ε = R` (the thesis' `R = diag(σ²/wⱼ)`), uncorrelated.
The target is `θⱼ = (Fβ)ⱼ + xⱼᵀδ + Uⱼ`. With `D = τ²I + R` the data covariance is
`V = XΓXᵀ + D` and `Cov(y, θⱼ) = (XΓXᵀ + τ²I) eⱼ`. Only moments are used.

* `blup_eq_tariff_add` (A): the BLUP of `θⱼ` is the *ridge GLS tariff* `t = Fβ̂ + Xδ̂` in the
  metric `D` (`RidgeTariff`: `rᵀD⁻¹r + δᵀΓ⁻¹δ` stationary) followed by `τ²D⁻¹(y − t)`;
  for diagonal `R` this is Bühlmann's `zⱼ = τ²/(τ² + rⱼ)` toward the tariff
  (`blup_eq_tariff_add_z`). A corollary of `Matrix.hendersonMME` with the entity level
  absorbed into the noise `D`.
* `ridgeTariff_slope`, `ridgeTariff_zellner` (B): profiling out `β`, the ridge slope solves
  `(XᵀMX + Γ⁻¹)δ̂ = XᵀMy` with `M = offFixed F D`; under Zellner's prior `Γ = g(XᵀMX)⁻¹` it is
  `g/(1 + g)` times the plain GLS slope `glsSlope`.
* `integral_glsSlope_quad` (C): for any random data with these moments,
  `E[δ̂ᵀ(XᵀMX)δ̂] = k(1 + g)` for the plain GLS slope, `k` the number of covariates: Copas'
  `γ̂ = 1 − k/χ²` is the moment estimator of `γ = g/(1 + g)`.

Exact check: `studies/runs/two-level-exact.js`. Part (D) of the finding (year shocks, `γ_Q`)
is not formalized here.
-/

open Matrix MeasureTheory ProbabilityTheory

namespace Credibility.Core

variable {m f p : Type*} [Fintype m] [DecidableEq m] [Fintype f] [DecidableEq f]
  [Fintype p] [DecidableEq p]

/-- The tariff `t = Fβ̂ + Xδ̂`: fixed part plus covariate part. -/
def tariff (F : Matrix m f ℝ) (X : Matrix m p ℝ) (βh : f → ℝ) (δh : p → ℝ) : m → ℝ :=
  F *ᵥ βh + X *ᵥ δh

/-- `(β̂, δ̂)` is the **ridge GLS tariff** in the metric `D` with penalty `δᵀΓ⁻¹δ`: the residual
`r = y − Fβ̂ − Xδ̂` satisfies `FᵀD⁻¹r = 0` and `XᵀD⁻¹r = Γ⁻¹δ̂` (the stationarity conditions of
`rᵀD⁻¹r + δᵀΓ⁻¹δ`). With `Γ⁻¹ = 0` it is plain GLS (Hachemeister's collective). -/
def RidgeTariff (F : Matrix m f ℝ) (X : Matrix m p ℝ) (Γ : Matrix p p ℝ) (D : Matrix m m ℝ)
    (y : m → ℝ) (βh : f → ℝ) (δh : p → ℝ) : Prop :=
  Fᵀ *ᵥ (D⁻¹ *ᵥ (y - F *ᵥ βh - X *ᵥ δh)) = 0
    ∧ Xᵀ *ᵥ (D⁻¹ *ᵥ (y - F *ᵥ βh - X *ᵥ δh)) = Γ⁻¹ *ᵥ δh

omit [DecidableEq f] in
/-- The ridge GLS tariff in `D` is Henderson's mixed-model equations with noise `D`. -/
lemma ridgeTariff_iff_mmeSolution (F : Matrix m f ℝ) (X : Matrix m p ℝ) (Γ : Matrix p p ℝ)
    (D : Matrix m m ℝ) (y : m → ℝ) (βh : f → ℝ) (δh : p → ℝ) :
    RidgeTariff F X Γ D y βh δh ↔ MMESolution F X Γ D βh δh y := by
  have e1 : Fᵀ *ᵥ (D⁻¹ *ᵥ (y - F *ᵥ βh - X *ᵥ δh))
      = (Fᵀ * D⁻¹) *ᵥ y - ((Fᵀ * D⁻¹ * F) *ᵥ βh + (Fᵀ * D⁻¹ * X) *ᵥ δh) := by
    simp only [mulVec_sub, mulVec_mulVec, Matrix.mul_assoc]; abel
  have e2 : Xᵀ *ᵥ (D⁻¹ *ᵥ (y - F *ᵥ βh - X *ᵥ δh))
      = (Xᵀ * D⁻¹) *ᵥ y - ((Xᵀ * D⁻¹ * F) *ᵥ βh + (Xᵀ * D⁻¹ * X) *ᵥ δh) := by
    simp only [mulVec_sub, mulVec_mulVec, Matrix.mul_assoc]; abel
  unfold RidgeTariff MMESolution
  rw [e1, e2, sub_eq_zero, add_mulVec]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1.symm, ?_⟩
    rw [← add_assoc, ← h2]; abel
  · rintro ⟨h1, h2⟩
    refine ⟨h1.symm, ?_⟩
    rw [← h2]; abel

/-- The BLUP's value: if `β̂` is the GLS estimate in `K`, then
`d*ᵀy = x₀ᵀβ̂ + ℓᵀK⁻¹(y − Fβ̂)`. -/
lemma blup_dotProduct_of_gls {K : Matrix m m ℝ} (hK : K.PosDef) {F : Matrix m f ℝ}
    (hF : Function.Injective F.mulVec) (ℓ : m → ℝ) (x₀ : f → ℝ) {y : m → ℝ} {βh : f → ℝ}
    (hβ : (Fᵀ * K⁻¹ * F) *ᵥ βh = (Fᵀ * K⁻¹) *ᵥ y) :
    blup K F ℓ x₀ ⬝ᵥ y = x₀ ⬝ᵥ βh + ℓ ⬝ᵥ (K⁻¹ *ᵥ (y - F *ᵥ βh)) := by
  classical
  have hM : (Fᵀ * K⁻¹ * F).PosDef := info_posDef hK hF
  have hMd := (Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit
  have hKs : K⁻¹ᵀ = K⁻¹ := transpose_eq_of_posDef hK.inv
  have hMs : (Fᵀ * K⁻¹ * F)⁻¹ᵀ = (Fᵀ * K⁻¹ * F)⁻¹ := transpose_eq_of_posDef hM.inv
  set M := Fᵀ * K⁻¹ * F
  have hβ' : M⁻¹ *ᵥ (Fᵀ *ᵥ (K⁻¹ *ᵥ y)) = βh := by
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, ← mulVec_mulVec, ← hβ, mulVec_mulVec,
      nonsing_inv_mul _ hMd, one_mulVec]
  calc blup K F ℓ x₀ ⬝ᵥ y
      = ℓ ⬝ᵥ (K⁻¹ *ᵥ y) + (M⁻¹ *ᵥ (x₀ - Fᵀ *ᵥ (K⁻¹ *ᵥ ℓ))) ⬝ᵥ (Fᵀ *ᵥ (K⁻¹ *ᵥ y)) := by
        rw [blup, ← dotProduct_mulVec_of_symm hKs, add_dotProduct,
          ← dotProduct_transpose_mulVec F]
    _ = ℓ ⬝ᵥ (K⁻¹ *ᵥ y) + (x₀ ⬝ᵥ βh - (Fᵀ *ᵥ (K⁻¹ *ᵥ ℓ)) ⬝ᵥ βh) := by
        rw [← dotProduct_mulVec_of_symm hMs, hβ', sub_dotProduct]
    _ = x₀ ⬝ᵥ βh + ℓ ⬝ᵥ (K⁻¹ *ᵥ (y - F *ᵥ βh)) := by
        rw [dotProduct_comm (Fᵀ *ᵥ _) βh, dotProduct_transpose_mulVec,
          dotProduct_mulVec_of_symm hKs (F *ᵥ βh) ℓ, dotProduct_comm _ ℓ, mulVec_sub,
          dotProduct_sub]
        ring

/-- **Tariff first, then experience, is the joint BLUP** (Finding 55 (A)). Let `X`, `Γ ≻ 0` be
the covariates and the covariance of their random effects, `τ² ≥ 0` the entity variance,
`R ≻ 0` the noise, `D = τ²I + R`, and `F` (full column rank) the fixed design. If `(β̂, δ̂)` is
the ridge GLS tariff in `D` and `t = Fβ̂ + Xδ̂`, then the BLUP of `θⱼ = (Fβ)ⱼ + xⱼᵀδ + Uⱼ`
(`K = XΓXᵀ + D`, `ℓ = (XΓXᵀ + τ²I)eⱼ`, `x₀ = Fᵀeⱼ`) is `tⱼ + τ²(D⁻¹(y − t))ⱼ`. -/
theorem blup_eq_tariff_add (F : Matrix m f ℝ) (hF : Function.Injective F.mulVec)
    (X : Matrix m p ℝ) {Γ : Matrix p p ℝ} (hΓ : Γ.PosDef) {τ2 : ℝ} (hτ : 0 ≤ τ2)
    {R : Matrix m m ℝ} (hR : R.PosDef) {y : m → ℝ} {βh : f → ℝ} {δh : p → ℝ}
    (h : RidgeTariff F X Γ (τ2 • 1 + R) y βh δh) (j : m) :
    blup (X * Γ * Xᵀ + (τ2 • 1 + R)) F ((X * Γ * Xᵀ + τ2 • 1) *ᵥ Pi.single j 1)
        (Fᵀ *ᵥ Pi.single j 1) ⬝ᵥ y
      = tariff F X βh δh j + τ2 * ((τ2 • 1 + R)⁻¹ *ᵥ (y - tariff F X βh δh)) j := by
  set D := τ2 • (1 : Matrix m m ℝ) + R with hDdef
  have hD : D.PosDef := Matrix.PosDef.posSemidef_add (Matrix.PosSemidef.one.smul hτ) hR
  set V := X * Γ * Xᵀ + D with hVdef
  have hV : V.PosDef := PosDef.mul_mul_transpose_add hΓ hD
  have hVd := (Matrix.isUnit_iff_isUnit_det _).mp hV.isUnit
  have hDd := (Matrix.isUnit_iff_isUnit_det _).mp hD.isUnit
  obtain ⟨hδ, hβ⟩ :=
    (hendersonMME F X hΓ hD βh δh y).mp ((ridgeTariff_iff_mmeSolution F X Γ D y βh δh).mp h)
  rw [← hVdef] at hδ hβ
  rw [blup_dotProduct_of_gls hV hF _ _ hβ]
  set r := y - F *ᵥ βh with hr
  -- `XΓXᵀV⁻¹r = Xδ̂` and `V⁻¹r = D⁻¹(r − Xδ̂)`
  have hXδ : (X * Γ * Xᵀ) *ᵥ (V⁻¹ *ᵥ r) = X *ᵥ δh := by
    rw [hδ, mulVec_mulVec, mulVec_mulVec]; simp only [Matrix.mul_assoc]
  have hDV : D * V⁻¹ = 1 - X * Γ * Xᵀ * V⁻¹ := by
    have : D = V - X * Γ * Xᵀ := by rw [hVdef]; abel
    rw [this, Matrix.sub_mul, mul_nonsing_inv _ hVd]
  have key : V⁻¹ *ᵥ r = D⁻¹ *ᵥ (r - X *ᵥ δh) := by
    have : r - X *ᵥ δh = D *ᵥ (V⁻¹ *ᵥ r) := by
      rw [mulVec_mulVec, hDV, sub_mulVec, one_mulVec, ← hXδ, mulVec_mulVec]
    rw [this, mulVec_mulVec, nonsing_inv_mul _ hDd, one_mulVec]
  have hLs : (X * Γ * Xᵀ + τ2 • (1 : Matrix m m ℝ))ᵀ = X * Γ * Xᵀ + τ2 • 1 := by
    rw [transpose_add, transpose_smul, transpose_one, transpose_mul, transpose_mul,
      transpose_transpose, transpose_eq_of_posDef hΓ, Matrix.mul_assoc]
  have hx₀ : (Fᵀ *ᵥ Pi.single j 1) ⬝ᵥ βh = (F *ᵥ βh) j := by
    rw [dotProduct_comm, dotProduct_transpose_mulVec, dotProduct_comm, single_one_dotProduct]
  have hℓ : ((X * Γ * Xᵀ + τ2 • 1) *ᵥ Pi.single j 1) ⬝ᵥ (V⁻¹ *ᵥ r)
      = (X *ᵥ δh) j + τ2 * (V⁻¹ *ᵥ r) j := by
    rw [← dotProduct_mulVec_of_symm hLs, single_one_dotProduct, add_mulVec, hXδ,
      smul_mulVec, one_mulVec]
    rfl
  have ht : y - tariff F X βh δh = r - X *ᵥ δh := by
    rw [tariff, hr, sub_add_eq_sub_sub]
  rw [hx₀, hℓ, key, ht, tariff, Pi.add_apply]
  ring

/-- **Diagonal noise: Bühlmann's `zⱼ` toward the tariff** (Finding 55 (A)). With
`R = diag(rⱼ)`, `rⱼ > 0` (the thesis' `σ²/wⱼ`), the BLUP of `θⱼ` is
`tⱼ + zⱼ(yⱼ − tⱼ)` with `zⱼ = τ²/(τ² + rⱼ)`, the tariff fitted in the credibility weights
`1/(τ² + rⱼ) = zⱼ/τ²`. -/
theorem blup_eq_tariff_add_z (F : Matrix m f ℝ) (hF : Function.Injective F.mulVec)
    (X : Matrix m p ℝ) {Γ : Matrix p p ℝ} (hΓ : Γ.PosDef) {τ2 : ℝ} (hτ : 0 ≤ τ2)
    {r : m → ℝ} (hr : ∀ j, 0 < r j) {y : m → ℝ} {βh : f → ℝ} {δh : p → ℝ}
    (h : RidgeTariff F X Γ (τ2 • 1 + diagonal r) y βh δh) (j : m) :
    blup (X * Γ * Xᵀ + (τ2 • 1 + diagonal r)) F ((X * Γ * Xᵀ + τ2 • 1) *ᵥ Pi.single j 1)
        (Fᵀ *ᵥ Pi.single j 1) ⬝ᵥ y
      = tariff F X βh δh j + τ2 / (τ2 + r j) * (y j - tariff F X βh δh j) := by
  rw [blup_eq_tariff_add F hF X hΓ hτ (posDef_diagonal_iff.mpr hr) h j]
  have hdiag : τ2 • (1 : Matrix m m ℝ) + diagonal r = diagonal (fun i => τ2 + r i) := by
    ext a b; by_cases hab : a = b <;> simp [hab, diagonal]
  have hinv : (diagonal fun i => τ2 + r i)⁻¹ = diagonal fun i => (τ2 + r i)⁻¹ := by
    refine inv_eq_left_inv ?_
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i
    exact inv_mul_cancel₀ (by linarith [hr i, hτ])
  rw [hdiag, hinv, mulVec_diagonal, Pi.sub_apply]
  have : τ2 + r j ≠ 0 := by linarith [hr j]
  field_simp

/-! ### (B) The ridge slope and Zellner's prior -/

/-- `M = D⁻¹ − D⁻¹F(FᵀD⁻¹F)⁻¹FᵀD⁻¹`: the GLS metric of `D` with the fixed effects projected
out (for `F = 1`, off the intercept). -/
noncomputable def offFixed (F : Matrix m f ℝ) (D : Matrix m m ℝ) : Matrix m m ℝ :=
  D⁻¹ - D⁻¹ * F * (Fᵀ * D⁻¹ * F)⁻¹ * Fᵀ * D⁻¹

/-- The plain GLS slope `δ̂ = (XᵀMX)⁻¹XᵀMy`, `M = offFixed F D` (no penalty). -/
noncomputable def glsSlope (F : Matrix m f ℝ) (X : Matrix m p ℝ) (D : Matrix m m ℝ)
    (y : m → ℝ) : p → ℝ :=
  (Xᵀ * offFixed F D * X)⁻¹ *ᵥ ((Xᵀ * offFixed F D) *ᵥ y)

/-- **The ridge slope with the fixed effects profiled out**: a ridge GLS tariff has
`(XᵀMX + Γ⁻¹)δ̂ = XᵀMy`, `M = offFixed F D`. -/
theorem ridgeTariff_slope {D : Matrix m m ℝ} (hD : D.PosDef) {F : Matrix m f ℝ}
    (hF : Function.Injective F.mulVec) {X : Matrix m p ℝ} {Γ : Matrix p p ℝ} {y : m → ℝ}
    {βh : f → ℝ} {δh : p → ℝ} (h : RidgeTariff F X Γ D y βh δh) :
    (Xᵀ * offFixed F D * X + Γ⁻¹) *ᵥ δh = (Xᵀ * offFixed F D) *ᵥ y := by
  have hNd := (Matrix.isUnit_iff_isUnit_det _).mp (info_posDef hD hF).isUnit
  set N := Fᵀ * D⁻¹ * F with hN
  set s := y - X *ᵥ δh with hsdef
  have hs : y - F *ᵥ βh - X *ᵥ δh = s - F *ᵥ βh := sub_right_comm _ _ _
  obtain ⟨h1, h2⟩ := h
  rw [hs] at h1 h2
  have hNβ : N *ᵥ βh = (Fᵀ * D⁻¹) *ᵥ s := by
    have e : Fᵀ *ᵥ (D⁻¹ *ᵥ (s - F *ᵥ βh)) = (Fᵀ * D⁻¹) *ᵥ s - N *ᵥ βh := by
      simp only [hN, mulVec_sub, mulVec_mulVec, Matrix.mul_assoc]
    rw [e, sub_eq_zero] at h1
    exact h1.symm
  have hβ : βh = (N⁻¹ * (Fᵀ * D⁻¹)) *ᵥ s := by
    rw [← mulVec_mulVec, ← hNβ, mulVec_mulVec, nonsing_inv_mul _ hNd, one_mulVec]
  have hres : D⁻¹ *ᵥ (s - F *ᵥ βh) = offFixed F D *ᵥ s := by
    rw [hβ, offFixed]
    simp only [hN, mulVec_sub, sub_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  rw [hres, mulVec_mulVec] at h2
  rw [add_mulVec, ← h2, hsdef, mulVec_sub, mulVec_mulVec]
  abel

/-- **Zellner's prior: one factor for the whole tariff** (Finding 55 (B)). With
`Γ = g(XᵀMX)⁻¹`, `g > 0`, the ridge slope is the plain GLS slope times `γ = g/(1 + g)`. -/
theorem ridgeTariff_zellner {D : Matrix m m ℝ} (hD : D.PosDef) {F : Matrix m f ℝ}
    (hF : Function.Injective F.mulVec) {X : Matrix m p ℝ}
    (hA : (Xᵀ * offFixed F D * X).PosDef) {g : ℝ} (hg : 0 < g) {y : m → ℝ} {βh : f → ℝ}
    {δh : p → ℝ} (h : RidgeTariff F X (g • (Xᵀ * offFixed F D * X)⁻¹) D y βh δh) :
    δh = (g / (1 + g)) • glsSlope F X D y := by
  have hslope := ridgeTariff_slope hD hF h
  rw [glsSlope]
  set A := Xᵀ * offFixed F D * X
  set b := (Xᵀ * offFixed F D) *ᵥ y
  have hAd := (Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit
  have hinvG : (g • A⁻¹)⁻¹ = g⁻¹ • A := by
    refine inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, mul_nonsing_inv _ hAd, smul_smul,
      inv_mul_cancel₀ hg.ne', one_smul]
  rw [hinvG, show A + g⁻¹ • A = (1 + g⁻¹) • A by rw [add_smul, one_smul], smul_mulVec] at hslope
  have hAδ : A *ᵥ δh = (g / (1 + g)) • b := by
    rw [← hslope, smul_smul, show g / (1 + g) * (1 + g⁻¹) = 1 by field_simp; ring, one_smul]
  rw [← mulVec_smul, ← hAδ, mulVec_mulVec, nonsing_inv_mul _ hAd, one_mulVec]

/-! ### (C) The moment estimator of `g` -/

section OffFixed

variable {D : Matrix m m ℝ} (hD : D.PosDef) {F : Matrix m f ℝ}
  (hF : Function.Injective F.mulVec)
include hD hF

/-- `FᵀM = 0`: the metric `M` ignores the fixed effects. -/
lemma transpose_mul_offFixed : Fᵀ * offFixed F D = 0 := by
  have hNd := (Matrix.isUnit_iff_isUnit_det _).mp (info_posDef hD hF).isUnit
  rw [offFixed, Matrix.mul_sub]
  have : Fᵀ * (D⁻¹ * F * (Fᵀ * D⁻¹ * F)⁻¹ * Fᵀ * D⁻¹)
      = (Fᵀ * D⁻¹ * F) * (Fᵀ * D⁻¹ * F)⁻¹ * (Fᵀ * D⁻¹) := by simp only [Matrix.mul_assoc]
  rw [this, mul_nonsing_inv _ hNd, Matrix.one_mul, sub_self]

/-- `M` is symmetric. -/
lemma offFixed_transpose : (offFixed F D)ᵀ = offFixed F D := by
  have hDs : D⁻¹ᵀ = D⁻¹ := transpose_eq_of_posDef hD.inv
  have hNs := transpose_eq_of_posDef (info_posDef hD hF).inv
  simp only [Matrix.mul_assoc] at hNs
  simp only [offFixed, transpose_sub, transpose_mul, hDs, hNs, transpose_transpose,
    Matrix.mul_assoc]

/-- `MF = 0`. -/
lemma offFixed_mul : offFixed F D * F = 0 := by
  have h := congrArg transpose (transpose_mul_offFixed hD hF)
  rwa [transpose_mul, transpose_transpose, offFixed_transpose hD hF, transpose_zero] at h

/-- `MDM = M`. -/
lemma offFixed_mul_mul_offFixed : offFixed F D * D * offFixed F D = offFixed F D := by
  have hDd := (Matrix.isUnit_iff_isUnit_det _).mp hD.isUnit
  have hMD : offFixed F D * D = 1 - D⁻¹ * F * (Fᵀ * D⁻¹ * F)⁻¹ * Fᵀ := by
    rw [offFixed, Matrix.sub_mul, nonsing_inv_mul _ hDd]
    simp only [Matrix.mul_assoc, nonsing_inv_mul _ hDd, Matrix.mul_one]
  rw [hMD, Matrix.sub_mul, Matrix.one_mul,
    show D⁻¹ * F * (Fᵀ * D⁻¹ * F)⁻¹ * Fᵀ * offFixed F D
      = D⁻¹ * F * (Fᵀ * D⁻¹ * F)⁻¹ * (Fᵀ * offFixed F D) by simp only [Matrix.mul_assoc],
    transpose_mul_offFixed hD hF, Matrix.mul_zero, sub_zero]

end OffFixed

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [DecidableEq m] [DecidableEq p] in
/-- **Expectation of a quadratic form in linear statistics**: for any square-integrable data
with means `μ` and covariances `V`, `E[(Ly)ᵀB(Ly)] = Σₐ,b Bₐb (LVLᵀ)ₐb + (Lμ)ᵀB(Lμ)`. -/
lemma integral_quad_mulVec (L : Matrix p m ℝ) (B : Matrix p p ℝ) {V : Matrix m m ℝ}
    {μv : m → ℝ} (y : m → Ω → ℝ) (hy : ∀ i, MemLp (y i) 2 P) (hm : ∀ i, P[y i] = μv i)
    (hc : ∀ i k, cov[y i, y k; P] = V i k) :
    P[fun ω => (L *ᵥ fun i => y i ω) ⬝ᵥ (B *ᵥ (L *ᵥ fun i => y i ω))]
      = ∑ a, ∑ b, B a b * (L * V * Lᵀ) a b + (L *ᵥ μv) ⬝ᵥ (B *ᵥ (L *ᵥ μv)) := by
  set Y : p → Ω → ℝ := fun a ω => ∑ i, L a i * y i ω with hYdef
  have hY : ∀ a, MemLp (Y a) 2 P := fun a =>
    memLp_finsetSum _ fun i _ => (hy i).const_mul (L a i)
  have hmean : ∀ a, P[Y a] = (L *ᵥ μv) a := fun a => by
    rw [hYdef, integral_finsetSum _ fun i _ => ((hy i).const_mul (L a i)).integrable (by norm_num)]
    simp [integral_const_mul, hm, mulVec, dotProduct]
  have hcov : ∀ a b, cov[Y a, Y b; P] = (L * V * Lᵀ) a b := fun a b => by
    rw [hYdef, covariance_fun_sum_fun_sum (fun i => (hy i).const_mul (L a i))
      (fun k => (hy k).const_mul (L b k))]
    simp only [covariance_const_mul_left, covariance_const_mul_right, hc]
    simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring_nf
  have hprod : ∀ a b, P[fun ω => Y a ω * Y b ω] = (L * V * Lᵀ) a b
      + (L *ᵥ μv) a * (L *ᵥ μv) b := fun a b => by
    have := covariance_eq_sub (hY a) (hY b)
    rw [hcov, hmean, hmean] at this
    rw [show (fun ω => Y a ω * Y b ω) = Y a * Y b from rfl]
    linarith
  have hI : ∀ a b, Integrable (fun ω => B a b * (Y a ω * Y b ω)) P := fun a b =>
    ((hY a).integrable_mul (hY b)).const_mul _
  have hpt : (fun ω => (L *ᵥ fun i => y i ω) ⬝ᵥ (B *ᵥ (L *ᵥ fun i => y i ω)))
      = fun ω => ∑ a, ∑ b, B a b * (Y a ω * Y b ω) := by
    funext ω
    simp only [dotProduct, mulVec, hYdef, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring_nf
  rw [hpt, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hI a b]
  simp only [fun a => integral_finsetSum (μ := P) _ fun b (_ : b ∈ Finset.univ) => hI a b,
    integral_const_mul, hprod]
  simp only [dotProduct, mulVec, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring_nf

/-- **Copas' shrinkage is the moment estimator** (Finding 55 (C)). For any square-integrable
data `y` with means `Fβ` and covariance `XΓXᵀ + D` under Zellner's prior `Γ = g(XᵀMX)⁻¹`, the
plain GLS slope `δ̂` has `E[δ̂ᵀ(XᵀMX)δ̂] = k(1 + g)`, `k` the number of covariates. So
`ĝ = χ²/k − 1` is unbiased for `g`, and `γ̂ = 1 − k/χ²` estimates `γ = g/(1 + g)`. -/
theorem integral_glsSlope_quad {D : Matrix m m ℝ} (hD : D.PosDef) {F : Matrix m f ℝ}
    (hF : Function.Injective F.mulVec) {X : Matrix m p ℝ}
    (hA : (Xᵀ * offFixed F D * X).PosDef) (g : ℝ) (β : f → ℝ) (y : m → Ω → ℝ)
    (hy : ∀ i, MemLp (y i) 2 P) (hm : ∀ i, P[y i] = (F *ᵥ β) i)
    (hc : ∀ i k, cov[y i, y k; P] = (X * (g • (Xᵀ * offFixed F D * X)⁻¹) * Xᵀ + D) i k) :
    P[fun ω => glsSlope F X D (fun i => y i ω)
        ⬝ᵥ ((Xᵀ * offFixed F D * X) *ᵥ glsSlope F X D (fun i => y i ω))]
      = Fintype.card p * (1 + g) := by
  have hMs := offFixed_transpose hD hF
  have hMF := offFixed_mul hD hF
  have hMDM := offFixed_mul_mul_offFixed hD hF
  set M := offFixed F D with hMdef
  set A := Xᵀ * M * X with hAdef
  have hAd := (Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit
  have hAs : A⁻¹ᵀ = A⁻¹ := transpose_eq_of_posDef hA.inv
  set L := A⁻¹ * (Xᵀ * M) with hL
  have hsl : ∀ v, glsSlope F X D v = L *ᵥ v := fun v => by rw [glsSlope, mulVec_mulVec]
  simp only [hsl]
  rw [integral_quad_mulVec L A y hy hm hc]
  have hLF : L *ᵥ (F *ᵥ β) = 0 := by
    rw [mulVec_mulVec, hL, Matrix.mul_assoc, Matrix.mul_assoc, hMF, Matrix.mul_zero,
      Matrix.mul_zero, zero_mulVec]
  have hLt : Lᵀ = M * X * A⁻¹ := by
    rw [hL, transpose_mul, transpose_mul, hAs, hMs, transpose_transpose, Matrix.mul_assoc]
  have hLVL : L * (X * (g • A⁻¹) * Xᵀ + D) * Lᵀ = (g + 1) • A⁻¹ := by
    have e : L * (X * (g • A⁻¹) * Xᵀ + D) * Lᵀ
        = A⁻¹ * A * (g • A⁻¹) * A * A⁻¹ + A⁻¹ * (Xᵀ * (M * D * M) * X) * A⁻¹ := by
      rw [hLt, hL, hAdef]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    rw [e, hMDM, ← hAdef, nonsing_inv_mul _ hAd, Matrix.one_mul, Matrix.smul_mul,
      nonsing_inv_mul _ hAd, Matrix.smul_mul, Matrix.one_mul,
      add_smul, one_smul]
  rw [hLVL, hLF, mulVec_zero, dotProduct_zero, add_zero]
  have hs : ∀ a b, A⁻¹ a b = A⁻¹ b a := fun a b => congrFun (congrFun hAs b) a
  have htr : ∑ a, ∑ b, A a b * A⁻¹ a b = Fintype.card p := by
    calc ∑ a, ∑ b, A a b * A⁻¹ a b = ∑ a, (A * A⁻¹) a a := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Matrix.mul_apply]
          exact Finset.sum_congr rfl fun b _ => by rw [hs]
      _ = Fintype.card p := by rw [mul_nonsing_inv _ hAd]; simp
  calc ∑ a, ∑ b, A a b * ((g + 1) • A⁻¹) a b = (g + 1) * ∑ a, ∑ b, A a b * A⁻¹ a b := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by rw [Matrix.smul_apply, smul_eq_mul]; ring
    _ = Fintype.card p * (1 + g) := by rw [htr]; ring

end Moments

end Credibility.Core
