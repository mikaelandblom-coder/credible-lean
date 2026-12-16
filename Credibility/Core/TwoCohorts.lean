import Credibility.Core.Core
/-!
# Two cohorts with time-constant weights (thesis §2.7, eqs. (31)–(32))

`σᵢ` is the noise of cohort `i`'s estimate, `κᵢ = σᵢ²/τ²`.
Eq. (32), `z₁ = 1 / (1 + κ₁ - √(κ₁κ₂) ρ)`, is stated here without square roots:
`z₁ = τ² / (τ² + σ₁² - σ₁σ₂ρ)`.
-/

open Matrix

namespace Credibility.TwoCohorts

variable (σ1 σ2 τ2 ρ : ℝ)

/-- `σ₁² + σ₂² + 2τ² - 2σ₁σ₂ρ`. -/
def D : ℝ := σ1 ^ 2 + σ2 ^ 2 + 2 * τ2 - 2 * σ1 * σ2 * ρ

noncomputable def s2 : ℝ :=
  ((σ1 ^ 2 + τ2) * (σ2 ^ 2 + τ2) - σ1 ^ 2 * σ2 ^ 2 * ρ ^ 2) / D σ1 σ2 τ2 ρ

noncomputable def b1 : ℝ := (σ2 ^ 2 + τ2 - σ1 * σ2 * ρ) / D σ1 σ2 τ2 ρ

/-- The covariance matrix of the two cohort estimates. -/
def K : Matrix (Fin 2) (Fin 2) ℝ :=
  !![σ1 ^ 2 + τ2, σ1 * σ2 * ρ; σ1 * σ2 * ρ, σ2 ^ 2 + τ2]

variable {σ1 σ2 τ2 ρ}

theorem D_pos (h1 : 0 < σ1) (h2 : 0 < σ2) (hτ : 0 < τ2) (hρ : ρ ≤ 1) :
    0 < D σ1 σ2 τ2 ρ := by
  -- D = (σ₁ - σ₂)² + 2τ² + 2σ₁σ₂(1 - ρ)
  unfold D
  nlinarith [sq_nonneg (σ1 - σ2), mul_pos h1 h2, mul_nonneg (mul_pos h1 h2).le (sub_nonneg.2 hρ)]

/-- The general GLS weights specialise to (31) and the `s²` display before it. -/
theorem gls_two (h1 : 0 < σ1) (h2 : 0 < σ2) (hτ : 0 < τ2) (hρ : |ρ| ≤ 1) :
    glsWeight (K σ1 σ2 τ2 ρ) 0 = b1 σ1 σ2 τ2 ρ
      ∧ (invTotal (K σ1 σ2 τ2 ρ))⁻¹ = s2 σ1 σ2 τ2 ρ := by
  have hD := (D_pos h1 h2 hτ (abs_le.1 hρ).2).ne'
  -- det K = (σ₁² + τ²)(σ₂² + τ²) - σ₁²σ₂²ρ² > 0 since ρ² ≤ 1 and τ² > 0.
  have hρ2 : ρ ^ 2 ≤ 1 := by nlinarith [abs_le.1 hρ]
  set det := (σ1 ^ 2 + τ2) * (σ2 ^ 2 + τ2) - σ1 ^ 2 * σ2 ^ 2 * ρ ^ 2 with hdet_def
  have hdet : det ≠ 0 := by
    apply ne_of_gt; rw [hdet_def]
    nlinarith [mul_pos h1 h2, mul_nonneg (sq_nonneg (σ1 * σ2)) (sub_nonneg.2 hρ2), mul_pos hτ hτ,
      mul_pos hτ (pow_pos h1 2), mul_pos hτ (pow_pos h2 2)]
  have hinv : (K σ1 σ2 τ2 ρ)⁻¹ = det⁻¹ • !![σ2 ^ 2 + τ2, -(σ1 * σ2 * ρ); -(σ1 * σ2 * ρ), σ1 ^ 2 + τ2] := by
    rw [Matrix.inv_def, K, adjugate_fin_two_of, Matrix.det_fin_two_of, Ring.inverse_eq_inv]
    congr 2; rw [hdet_def]; ring
  have hv : (K σ1 σ2 τ2 ρ)⁻¹ *ᵥ 1 = ![det⁻¹ * (σ2 ^ 2 + τ2 - σ1 * σ2 * ρ),
      det⁻¹ * (σ1 ^ 2 + τ2 - σ1 * σ2 * ρ)] := by
    rw [hinv]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have htot : invTotal (K σ1 σ2 τ2 ρ) = det⁻¹ * D σ1 σ2 τ2 ρ := by
    rw [invTotal, hv]; simp [dotProduct, Fin.sum_univ_two, D]; ring
  refine ⟨?_, ?_⟩
  · rw [glsWeight, htot, hv, b1]; simp; field_simp
  · rw [htot, s2, ← hdet_def]; field_simp

/-- Eq. (32) and the display before it. For `|ρ| ≤ 1` this is the case `J = 2`
of `Core.bestZ_of_equalCov` with `c = σ₁σ₂ρ`; it is proved directly since it is an
algebraic identity that needs only `ρ ≤ 1`, not `K ≻ 0` (e.g. `ρ = -3`). -/
theorem z1_eq (h1 : 0 < σ1) (h2 : 0 < σ2) (hτ : 0 < τ2) (hρ : ρ ≤ 1)
    (hsing : τ2 + σ1 ^ 2 - σ1 * σ2 * ρ ≠ 0) :
    (1 - b1 σ1 σ2 τ2 ρ) * τ2 / (τ2 + σ1 ^ 2 - s2 σ1 σ2 τ2 ρ)
      = τ2 / (τ2 + σ1 ^ 2 - σ1 * σ2 * ρ) := by
  -- With A = σ₁² + τ², c = σ₁σ₂ρ: 1 - b₁ = (A - c)/D and A·D - det K = (A - c)²,
  -- so the left side is ((A - c)τ²/D) / ((A - c)²/D).
  have hD := (D_pos h1 h2 hτ hρ).ne'
  have h1b : 1 - b1 σ1 σ2 τ2 ρ = (τ2 + σ1 ^ 2 - σ1 * σ2 * ρ) / D σ1 σ2 τ2 ρ := by
    rw [b1, eq_div_iff hD, sub_mul, div_mul_cancel₀ _ hD, D]; ring
  have hs : τ2 + σ1 ^ 2 - s2 σ1 σ2 τ2 ρ
      = (τ2 + σ1 ^ 2 - σ1 * σ2 * ρ) ^ 2 / D σ1 σ2 τ2 ρ := by
    rw [s2, eq_div_iff hD, sub_mul, div_mul_cancel₀ _ hD, D]; ring
  rw [h1b, hs]
  field_simp

/-- Portfolio weight from the credibility factors: `b₁ = z₁ / (z₁ + z₂)`, with
`zᵢ = τ² / (τ² + σᵢ² - σ₁σ₂ρ)` as in eq. (32). Not in the published thesis:
it is on the defence slides and was later added to `main.tex` in §2.7.1, just
after (36). It has the Bühlmann–Straub form `b_j = z_j / z_*`, which for
correlated data holds with two cohorts but not in general with three or more
(it does under equal covariances: `Model.b_eq_of_equalCov`). -/
theorem b1_eq_z (h1 : 0 < σ1) (h2 : 0 < σ2) (hτ : 0 < τ2) (hρ : ρ ≤ 1)
    (hs1 : τ2 + σ1 ^ 2 - σ1 * σ2 * ρ ≠ 0) (hs2 : τ2 + σ2 ^ 2 - σ1 * σ2 * ρ ≠ 0) :
    b1 σ1 σ2 τ2 ρ = τ2 / (τ2 + σ1 ^ 2 - σ1 * σ2 * ρ)
      / (τ2 / (τ2 + σ1 ^ 2 - σ1 * σ2 * ρ) + τ2 / (τ2 + σ2 ^ 2 - σ1 * σ2 * ρ)) := by
  -- With Aᵢ = τ² + σᵢ² - σ₁σ₂ρ: zᵢ = τ²/Aᵢ, so z₁/(z₁ + z₂) = A₂/(A₁ + A₂),
  -- and A₁ + A₂ = D.
  have hD := (D_pos h1 h2 hτ hρ).ne'
  set A1 := τ2 + σ1 ^ 2 - σ1 * σ2 * ρ
  set A2 := τ2 + σ2 ^ 2 - σ1 * σ2 * ρ
  have hDA : D σ1 σ2 τ2 ρ = A1 + A2 := by rw [D]; ring
  rw [hDA] at hD
  have hz : τ2 / A1 + τ2 / A2 = τ2 * (A1 + A2) / (A1 * A2) := by
    field_simp; ring
  rw [hz, b1, hDA, div_div_eq_mul_div, eq_div_iff (by positivity)]
  field_simp
  ring

/-- For `|ρ| ≤ 1` the two-cohort `K` is positive definite:
`xᵀKx = τ²‖x‖² + a² + b² + 2ρab` with `a = σ₁x₁`, `b = σ₂x₂`. -/
theorem K_posDef (hτ : 0 < τ2) (hρ : |ρ| ≤ 1) : (K σ1 σ2 τ2 ρ).PosDef := by
  obtain ⟨hρ1, hρ2⟩ := abs_le.1 hρ
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [K, mul_comm]
  have hx' : 0 < x 0 ^ 2 + x 1 ^ 2 := by
    by_contra h
    apply hx
    ext i; fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  simp only [K, star_trivial, dotProduct, mulVec, Fin.sum_univ_two, of_apply, cons_val',
    cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + ρ) (sq_nonneg (σ1 * x 0 + σ2 * x 1)),
    mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - ρ) (sq_nonneg (σ1 * x 0 - σ2 * x 1)),
    mul_pos hτ hx']

/-- Eq. (32) is the general credibility factor (26) of `Core` for the two-cohort
`K`, with `vᵢ = σᵢ²`: `Core.bestZ_eq`, `gls_two` and `z1_eq`. -/
theorem bestZ_eq (h1 : 0 < σ1) (h2 : 0 < σ2) (hτ : 0 < τ2) (hρ : |ρ| ≤ 1)
    (hsing : τ2 + σ1 ^ 2 - σ1 * σ2 * ρ ≠ 0) :
    (Core.moments (K σ1 σ2 τ2 ρ) τ2 ![σ1 ^ 2, σ2 ^ 2] 0).bestZ
      = τ2 / (τ2 + σ1 ^ 2 - σ1 * σ2 * ρ) := by
  obtain ⟨hb, hs⟩ := gls_two h1 h2 hτ hρ
  rw [Core.bestZ_eq (K_posDef hτ hρ), hb, hs]
  exact z1_eq h1 h2 hτ (abs_le.1 hρ).2 hsing

/-- Finding 17: the blend is continuous through the singularity. Away from
`ρ* = (τ² + σ₁²)/(σ₁σ₂)`, `z₁ (1 - b₁) = τ²/D`, so with the gap
`μ̂₁ - μ̂ = (1 - b₁)(μ̂₁ - μ̂₂)` the best blend is
`(b₁ + τ²/D) μ̂₁ + (b₂ - τ²/D) μ̂₂`, smooth in `ρ` on `|ρ| ≤ 1`: the sign flip of
`z₁` at `ρ*` is matched by the sign flip of `1 - b₁`. -/
theorem bestZ_mul_one_sub_b1 (h1 : 0 < σ1) (h2 : 0 < σ2) (hτ : 0 < τ2) (hρ : |ρ| ≤ 1)
    (hsing : τ2 + σ1 ^ 2 - σ1 * σ2 * ρ ≠ 0) :
    (Core.moments (K σ1 σ2 τ2 ρ) τ2 ![σ1 ^ 2, σ2 ^ 2] 0).bestZ * (1 - b1 σ1 σ2 τ2 ρ)
      = τ2 / D σ1 σ2 τ2 ρ := by
  -- `z₁ = τ²/A` and `1 - b₁ = A/D` with `A = τ² + σ₁² - σ₁σ₂ρ`.
  have hD := (D_pos h1 h2 hτ (abs_le.1 hρ).2).ne'
  rw [bestZ_eq h1 h2 hτ hρ hsing, b1]
  field_simp
  rw [D]; ring

/-- Thm 5.1(i), "`b = e₁` exactly when `ρ = ρ*`": `1 - b₁ = A₁/D` with
`A₁ = σ₁σ₂(ρ* - ρ)`, so the portfolio weight is all on cohort 1 iff `ρ = ρ*`
(then `b₂ = 1 - b₁ = 0`). -/
theorem b1_eq_one_iff (h1 : 0 < σ1) (h2 : 0 < σ2) (hτ : 0 < τ2) (hρ : ρ ≤ 1) :
    b1 σ1 σ2 τ2 ρ = 1 ↔ ρ = (τ2 + σ1 ^ 2) / (σ1 * σ2) := by
  have hD := (D_pos h1 h2 hτ hρ).ne'
  have h1b : 1 - b1 σ1 σ2 τ2 ρ = (τ2 + σ1 ^ 2 - σ1 * σ2 * ρ) / D σ1 σ2 τ2 ρ := by
    rw [b1, eq_div_iff hD, sub_mul, div_mul_cancel₀ _ hD, D]; ring
  rw [eq_div_iff (mul_pos h1 h2).ne', ← sub_eq_zero (a := b1 σ1 σ2 τ2 ρ),
    ← neg_eq_zero, neg_sub, h1b, div_eq_zero_iff]
  simp only [hD, or_false]
  constructor <;> intro h <;> linarith

/-- Bühlmann–Straub is recovered at `ρ = 0`: `z₁ = τ²/(τ² + σ₁²)`. -/
theorem z1_rho_zero (h1 : 0 < σ1) (h2 : 0 < σ2) (hτ : 0 < τ2) :
    (Core.moments (K σ1 σ2 τ2 0) τ2 ![σ1 ^ 2, σ2 ^ 2] 0).bestZ = τ2 / (τ2 + σ1 ^ 2) := by
  have h := bestZ_eq (ρ := 0) h1 h2 hτ (by norm_num) (by rw [mul_zero, sub_zero]; positivity)
  rw [h, mul_zero, sub_zero]

/-- The sign flip (displays after (32)) past `ρ* = (τ² + σ₁²) / (σ₁σ₂)`. -/
theorem z1_neg_iff (h1 : 0 < σ1) (h2 : 0 < σ2) (hτ : 0 < τ2) :
    τ2 / (τ2 + σ1 ^ 2 - σ1 * σ2 * ρ) < 0 ↔ (τ2 + σ1 ^ 2) / (σ1 * σ2) < ρ := by
  -- τ² > 0, so the sign is that of the denominator.
  rw [div_lt_iff₀ (mul_pos h1 h2), div_neg_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨_, h⟩)
    · linarith
    · linarith
  · intro h; left; constructor <;> nlinarith

/-- The singularity lies in `[-1, 1]` iff `κ₂ ≥ (1 + κ₁)² / κ₁`. -/
theorem singularity_reachable_iff (h1 : 0 < σ1) (h2 : 0 < σ2) (hτ : 0 < τ2) :
    (τ2 + σ1 ^ 2) / (σ1 * σ2) ≤ 1
      ↔ (1 + σ1 ^ 2 / τ2) ^ 2 / (σ1 ^ 2 / τ2) ≤ σ2 ^ 2 / τ2 := by
  -- Both sides say (τ² + σ₁²)² ≤ σ₁²σ₂², i.e. τ² + σ₁² ≤ σ₁σ₂.
  have hp := mul_pos h1 h2
  have hA : 0 < τ2 + σ1 ^ 2 := by positivity
  have hrhs : (1 + σ1 ^ 2 / τ2) ^ 2 / (σ1 ^ 2 / τ2) = (τ2 + σ1 ^ 2) ^ 2 / (τ2 * σ1 ^ 2) := by
    field_simp
  rw [hrhs, div_le_iff₀ hp, one_mul, div_le_div_iff₀ (by positivity) hτ]
  constructor
  · intro h
    have := mul_le_mul h h hA.le hp.le
    nlinarith
  · intro h
    by_contra h'
    push Not at h'
    have := mul_lt_mul'' h' h' hp.le hp.le
    nlinarith

/-- Sharpens §2.7: the thesis notes `z₁ > 1` can occur and clips it in
eq. (34), but gives no condition. Below the singularity, correlation pushes
the credibility above one ("noise cancellation") exactly when `σ₁ < σ₂ρ`. -/
theorem z1_gt_one_iff (h1 : 0 < σ1) (h2 : 0 < σ2) (_hτ : 0 < τ2)
    (hρ : ρ < (τ2 + σ1 ^ 2) / (σ1 * σ2)) :
    1 < τ2 / (τ2 + σ1 ^ 2 - σ1 * σ2 * ρ) ↔ σ1 < σ2 * ρ := by
  -- Below the singularity the denominator is positive, so z₁ > 1 iff
  -- σ₁² < σ₁σ₂ρ, i.e. σ₁ < σ₂ρ.
  have hden : 0 < τ2 + σ1 ^ 2 - σ1 * σ2 * ρ := by
    rw [lt_div_iff₀ (mul_pos h1 h2)] at hρ; linarith
  rw [one_lt_div hden]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- Thm 5.1 for any positive definite `2 × 2` matrix `K` with `K₀₀ = τ² + v₀` (no square
roots, no correlation): the best factor of cohort `0` exceeds one iff `v₀ < K₀₁ < τ² + v₀`,
i.e. the covariance of the two estimates exceeds cohort `0`'s own noise `v₀` and stays below
the singularity `τ² + v₀` (where the denominator `τ² + v₀ - K₀₁` vanishes). The proof computes
`b₀ = (K₁₁ - K₀₁)/D` and `s² = det K/D` with `D = K₀₀ + K₁₁ - 2K₀₁`, so that
`z₀ = τ²/(K₀₀ - K₀₁)` away from the singularity. -/
theorem one_lt_bestZ_iff {K : Matrix (Fin 2) (Fin 2) ℝ} {τ2 : ℝ} {v : Fin 2 → ℝ}
    (hK : K.PosDef) (hτ : 0 < τ2) (h0 : K 0 0 = τ2 + v 0) :
    1 < (Core.moments K τ2 v 0).bestZ ↔ v 0 < K 0 1 ∧ K 0 1 < τ2 + v 0 := by
  have hsymm : K 1 0 = K 0 1 := by
    have := hK.isHermitian.apply 1 0
    simpa [eq_comm] using this
  have hdet : 0 < K.det := hK.det_pos
  rw [Matrix.det_fin_two, hsymm] at hdet
  have hD : 0 < K 0 0 + K 1 1 - 2 * K 0 1 := by
    have := hK.dotProduct_mulVec_pos (x := ![1, -1]) (by
      intro h; have := congrFun h 0; simp at this)
    simp [dotProduct, Fin.sum_univ_two, mulVec, hsymm] at this
    nlinarith
  set A := K 0 0
  set B := K 1 1
  set c := K 0 1
  set Dd := A + B - 2 * c with hDd
  -- the GLS solve
  have hx : K *ᵥ ![B - c, A - c] = (A * B - c * c) • (1 : Fin 2 → ℝ) := by
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, hsymm, A, B, c] <;> ring
  have hKinv : K⁻¹ *ᵥ 1 = (A * B - c * c)⁻¹ • ![B - c, A - c] :=
    Core.Kinv_one_eq_of_mulVec ((Matrix.isUnit_iff_isUnit_det K).mp hK.isUnit) hdet.ne' hx
  have hDne : Dd ≠ 0 := hD.ne'
  have htot : invTotal K = Dd / (A * B - c * c) := by
    rw [invTotal, hKinv]
    simp [dotProduct, Fin.sum_univ_two, hDd]
    field_simp; ring
  have hb0 : glsWeight K 0 = (B - c) / Dd := by
    rw [glsWeight, htot, hKinv]
    simp
    have : A * B - c ^ 2 ≠ 0 := by nlinarith
    field_simp
  have hg : τ2 + v 0 - (invTotal K)⁻¹ = (A - c) ^ 2 / Dd := by
    rw [htot, ← h0]
    field_simp
    simp only [hDd]; ring
  have h1b : 1 - glsWeight K 0 = (A - c) / Dd := by
    rw [hb0]; field_simp; simp only [hDd]; ring
  rw [Core.bestZ_eq hK, hg, h1b]
  rcases eq_or_ne (A - c) 0 with he | he
  · rw [he]
    simp only [zero_pow two_ne_zero, zero_div, div_zero]
    constructor
    · intro h; linarith
    · intro h; linarith [h.2]
  · have : (A - c) / Dd * τ2 / ((A - c) ^ 2 / Dd) = τ2 / (A - c) := by
      field_simp
    rw [this]
    rcases lt_or_gt_of_ne he with hn | hp
    · have : τ2 / (A - c) < 0 := div_neg_of_pos_of_neg hτ hn
      constructor
      · intro h; linarith
      · intro h; linarith [h.2]
    · rw [lt_div_iff₀ hp]
      constructor
      · intro h; constructor <;> linarith
      · intro h; linarith [h.1]

/-- Thm 5.1(i): `s² = τ² + σ₁² - A₁²/D`, so `s² ≤ τ² + σ₁²` with equality iff `ρ = ρ*`
(equivalently `b = e₁`, `b1_eq_one_iff`). -/
theorem s2_eq (h1 : 0 < σ1) (h2 : 0 < σ2) (hτ : 0 < τ2) (hρ : ρ ≤ 1) :
    s2 σ1 σ2 τ2 ρ = τ2 + σ1 ^ 2 - (τ2 + σ1 ^ 2 - σ1 * σ2 * ρ) ^ 2 / D σ1 σ2 τ2 ρ := by
  have hD := (D_pos h1 h2 hτ hρ).ne'
  rw [s2]
  field_simp
  unfold D; ring

theorem s2_le (h1 : 0 < σ1) (h2 : 0 < σ2) (hτ : 0 < τ2) (hρ : ρ ≤ 1) :
    s2 σ1 σ2 τ2 ρ ≤ τ2 + σ1 ^ 2 := by
  rw [s2_eq h1 h2 hτ hρ]
  have := div_nonneg (sq_nonneg (τ2 + σ1 ^ 2 - σ1 * σ2 * ρ)) (D_pos h1 h2 hτ hρ).le
  linarith

theorem s2_eq_iff (h1 : 0 < σ1) (h2 : 0 < σ2) (hτ : 0 < τ2) (hρ : ρ ≤ 1) :
    s2 σ1 σ2 τ2 ρ = τ2 + σ1 ^ 2 ↔ ρ = (τ2 + σ1 ^ 2) / (σ1 * σ2) := by
  have hD := D_pos h1 h2 hτ hρ
  rw [s2_eq h1 h2 hτ hρ, eq_div_iff (mul_pos h1 h2).ne']
  constructor
  · intro h
    have : (τ2 + σ1 ^ 2 - σ1 * σ2 * ρ) ^ 2 / D σ1 σ2 τ2 ρ = 0 := by linarith
    rw [div_eq_zero_iff] at this
    rcases this with h | h
    · nlinarith [pow_eq_zero_iff (two_ne_zero) |>.1 h]
    · exact absurd h hD.ne'
  · intro h
    have : τ2 + σ1 ^ 2 - σ1 * σ2 * ρ = 0 := by linarith
    rw [this]; simp

/-- Thm 5.1(iii), the first equivalence: away from the singularity,
`z₁ ∈ (0, 1]` iff `ρσ₂ ≤ σ₁`. (`z1_neg_iff` and `z1_gt_one_iff` give the other two.) -/
theorem z1_mem_Ioc_iff (h1 : 0 < σ1) (h2 : 0 < σ2) (hτ : 0 < τ2)
    (hsing : τ2 + σ1 ^ 2 - σ1 * σ2 * ρ ≠ 0) :
    τ2 / (τ2 + σ1 ^ 2 - σ1 * σ2 * ρ) ∈ Set.Ioc (0 : ℝ) 1 ↔ ρ * σ2 ≤ σ1 := by
  rw [Set.mem_Ioc]
  constructor
  · rintro ⟨hpos, hle⟩
    have hden : 0 < τ2 + σ1 ^ 2 - σ1 * σ2 * ρ := (div_pos_iff_of_pos_left hτ).1 hpos
    rw [div_le_one hden] at hle
    by_contra h
    push Not at h
    nlinarith [mul_lt_mul_of_pos_left h h1]
  · intro h
    have hden : τ2 ≤ τ2 + σ1 ^ 2 - σ1 * σ2 * ρ := by nlinarith [mul_le_mul_of_nonneg_left h h1.le]
    have hpos : 0 < τ2 + σ1 ^ 2 - σ1 * σ2 * ρ := lt_of_lt_of_le hτ hden
    exact ⟨div_pos hτ hpos, (div_le_one hpos).2 hden⟩

/-- Prop 5.2, the two formulas for `c₁ = b₁ + z₁(1 - b₁)`, the weight of `μ̂₁` in the
best blend: `c₁ = (τ² + A₂)/D = 1 - σ₁(σ₁ - ρσ₂)/D`, `A₂ = τ² + σ₂² - σ₁σ₂ρ`. -/
theorem blendWeight_eq (h1 : 0 < σ1) (h2 : 0 < σ2) (hτ : 0 < τ2) (hρ : |ρ| ≤ 1)
    (hsing : τ2 + σ1 ^ 2 - σ1 * σ2 * ρ ≠ 0) :
    b1 σ1 σ2 τ2 ρ + (Core.moments (K σ1 σ2 τ2 ρ) τ2 ![σ1 ^ 2, σ2 ^ 2] 0).bestZ
        * (1 - b1 σ1 σ2 τ2 ρ)
      = (τ2 + (τ2 + σ2 ^ 2 - σ1 * σ2 * ρ)) / D σ1 σ2 τ2 ρ
    ∧ (τ2 + (τ2 + σ2 ^ 2 - σ1 * σ2 * ρ)) / D σ1 σ2 τ2 ρ
      = 1 - σ1 * (σ1 - ρ * σ2) / D σ1 σ2 τ2 ρ := by
  have hD := (D_pos h1 h2 hτ (abs_le.1 hρ).2).ne'
  refine ⟨?_, ?_⟩
  · rw [add_comm, bestZ_mul_one_sub_b1 h1 h2 hτ hρ hsing, b1]
    field_simp
    ring
  · rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hD]
    unfold D; ring

/-- Prop 5.2, "`c₁ > 1` iff `σ₁ < ρσ₂`", whether or not `ρ < ρ*`. -/
theorem one_lt_blendWeight_iff (h1 : 0 < σ1) (h2 : 0 < σ2) (hτ : 0 < τ2) (hρ : |ρ| ≤ 1)
    (hsing : τ2 + σ1 ^ 2 - σ1 * σ2 * ρ ≠ 0) :
    1 < b1 σ1 σ2 τ2 ρ + (Core.moments (K σ1 σ2 τ2 ρ) τ2 ![σ1 ^ 2, σ2 ^ 2] 0).bestZ
        * (1 - b1 σ1 σ2 τ2 ρ) ↔ σ1 < ρ * σ2 := by
  have hDpos := D_pos h1 h2 hτ (abs_le.1 hρ).2
  rw [(blendWeight_eq h1 h2 hτ hρ hsing).1.trans (blendWeight_eq h1 h2 hτ hρ hsing).2]
  have : σ1 * (σ1 - ρ * σ2) / D σ1 σ2 τ2 ρ < 0 ↔ σ1 * (σ1 - ρ * σ2) < 0 := by
    rw [div_lt_iff₀ hDpos, zero_mul]
  constructor
  · intro h
    have := this.1 (by linarith)
    nlinarith
  · intro h
    have := this.2 (by nlinarith)
    linarith

/-- Prop 5.2, the best linear unbiased predictor of `μ₁` (uncorrelated levels, `L = τ²I`)
for every `|ρ| ≤ 1`, the singularity `ρ = ρ*` included: its weights are
`(c₁, 1 - c₁)` with `c₁ = (τ² + A₂)/D`, `A₂ = τ² + σ₂² - σ₁σ₂ρ`, the weight of
`blendWeight_eq`. A rational function of `ρ` with denominator `D > 0`. -/
theorem blupWeight_eq (h1 : 0 < σ1) (h2 : 0 < σ2) (hτ : 0 < τ2) (hρ : |ρ| ≤ 1) :
    Core.blupWeight (K σ1 σ2 τ2 ρ) (τ2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0
      = ![(τ2 + (τ2 + σ2 ^ 2 - σ1 * σ2 * ρ)) / D σ1 σ2 τ2 ρ,
          1 - (τ2 + (τ2 + σ2 ^ 2 - σ1 * σ2 * ρ)) / D σ1 σ2 τ2 ρ] := by
  have hK := K_posDef (σ1 := σ1) (σ2 := σ2) hτ hρ
  have hD := (D_pos h1 h2 hτ (abs_le.1 hρ).2).ne'
  -- Characterize by the first-order condition: `K w - τ²e₁` constant, `Σ w = 1`.
  symm
  refine Core.eq_blupWeight_of_mulVec hK _ 0
    (c := (σ1 ^ 2 + τ2) * ((τ2 + (τ2 + σ2 ^ 2 - σ1 * σ2 * ρ)) / D σ1 σ2 τ2 ρ)
      + σ1 * σ2 * ρ * (1 - (τ2 + (τ2 + σ2 ^ 2 - σ1 * σ2 * ρ)) / D σ1 σ2 τ2 ρ) - τ2)
    (fun i => ?_) ?_
  · fin_cases i
    · simp [K, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [K, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      field_simp
      unfold D; ring
  · simp [Fin.sum_univ_two]

/-- Prop 5.2: away from `ρ*` the best blend `z₁μ̂₁ + (1 - z₁)μ̂` is the best linear unbiased
predictor of `μ₁` (uncorrelated levels, `L = τ²I`): cohort 1 has one covariance `σ₁σ₂ρ ≠ K₁₁` with
the other estimate (`Core.blendWeight_eq_blupWeight_of_equalCol`). -/
theorem blendWeight_bestZ_eq_blupWeight (h1 : 0 < σ1) (h2 : 0 < σ2) (hτ : 0 < τ2)
    (hρ : |ρ| ≤ 1) (hsing : τ2 + σ1 ^ 2 - σ1 * σ2 * ρ ≠ 0) :
    Core.blendWeight (K σ1 σ2 τ2 ρ) 0 (Core.moments (K σ1 σ2 τ2 ρ) τ2 ![σ1 ^ 2, σ2 ^ 2] 0).bestZ
      = Core.blupWeight (K σ1 σ2 τ2 ρ) (τ2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 := by
  have h := Core.blendWeight_eq_blupWeight_of_equalCol (τ2 := τ2)
    (K_posDef (σ1 := σ1) (σ2 := σ2) hτ hρ) 0
    (c := σ1 * σ2 * ρ) (fun i hi => by fin_cases i <;> simp_all [K])
    (by simp only [K, of_apply, cons_val', cons_val_zero, empty_val', cons_val_fin_one]
        intro h; apply hsing; linarith)
  rw [bestZ_eq h1 h2 hτ hρ hsing]
  convert h using 3
  simp only [K, of_apply, cons_val', cons_val_zero, empty_val', cons_val_fin_one]
  ring

/-- Prop 5.2, at `ρ = ρ*` (`A₁ = 0`): no blend `zμ̂₁ + (1 - z)μ̂` is the best linear unbiased
predictor of `μ₁`, since there `μ̂ = μ̂₁` and every blend is `μ̂₁`
(`Core.exists_blendWeight_eq_blupWeight_iff`). -/
theorem not_exists_blendWeight_eq_blupWeight (hτ : 0 < τ2) (hρ : |ρ| ≤ 1)
    (hsing : τ2 + σ1 ^ 2 - σ1 * σ2 * ρ = 0) :
    ¬ ∃ z, Core.blendWeight (K σ1 σ2 τ2 ρ) 0 z
      = Core.blupWeight (K σ1 σ2 τ2 ρ) (τ2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 := by
  rw [Core.exists_blendWeight_eq_blupWeight_iff (K_posDef hτ hρ) hτ.ne']
  rintro ⟨c, hne, hc⟩
  have h := hc 1 (by decide)
  simp only [K, of_apply, cons_val', cons_val_one, cons_val_zero, empty_val',
    cons_val_fin_one] at h hne
  apply hne
  linarith

/-- Prop 5.2, the limit: the weights of the best blend of cohort 1, defined for
`ρ ≠ ρ*`, tend at every `ρ₀ ∈ [-1, 1]` to the weights of the best linear unbiased predictor
there. At `ρ₀ = ρ*` that is the limit through the singularity, `((1 + τ²/D), -τ²/D)`,
which by `not_exists_blendWeight_eq_blupWeight` is not a blend. -/
theorem tendsto_blendWeight_bestZ (h1 : 0 < σ1) (h2 : 0 < σ2) (hτ : 0 < τ2) {ρ₀ : ℝ}
    (hρ₀ : |ρ₀| ≤ 1) :
    Filter.Tendsto
      (fun r => Core.blendWeight (K σ1 σ2 τ2 r) 0
        (Core.moments (K σ1 σ2 τ2 r) τ2 ![σ1 ^ 2, σ2 ^ 2] 0).bestZ)
      (nhdsWithin ρ₀ {r | |r| ≤ 1 ∧ τ2 + σ1 ^ 2 - σ1 * σ2 * r ≠ 0})
      (nhds (Core.blupWeight (K σ1 σ2 τ2 ρ₀) (τ2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0)) := by
  set f : ℝ → ℝ := fun r => (τ2 + (τ2 + σ2 ^ 2 - σ1 * σ2 * r)) / D σ1 σ2 τ2 r with hf
  have hcont : ContinuousAt f ρ₀ := by
    have hD := (D_pos h1 h2 hτ (abs_le.1 hρ₀).2).ne'
    simp only [hf, D] at hD ⊢
    fun_prop (disch := exact hD)
  have hlim : Filter.Tendsto (fun r => ![f r, 1 - f r])
      (nhdsWithin ρ₀ {r | |r| ≤ 1 ∧ τ2 + σ1 ^ 2 - σ1 * σ2 * r ≠ 0}) (nhds ![f ρ₀, 1 - f ρ₀]) := by
    have hf' := tendsto_nhdsWithin_of_tendsto_nhds
      (s := {r | |r| ≤ 1 ∧ τ2 + σ1 ^ 2 - σ1 * σ2 * r ≠ 0}) hcont.tendsto
    rw [tendsto_pi_nhds]
    intro i; fin_cases i
    · simpa using hf'
    · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hf'
  rw [blupWeight_eq h1 h2 hτ hρ₀]
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun r hr => ?_)
  dsimp only
  rw [blendWeight_bestZ_eq_blupWeight h1 h2 hτ hr.1 hr.2, blupWeight_eq h1 h2 hτ hr.1]

/-! ### Bühlmann–Straub fitted on two correlated cohorts (Finding 49) -/

/-- The algebra behind `linMse_pseudoTrue_le`, for target cohort 1 (`u = d*₂`,
`x = e₁ - d*₁`, `D = σ₁² + σ₂² + 2τ² - 2c`): `Du = σ₁² - c` (first-order condition),
`x²D = -cx` (`Core.quad_blupWeight_shift`), so `x = 0` or `xD = -c`, and then
`(m + q)D = σ₁²(σ₂² + 2τ²) ≥ σ₁²σ₂² = c²/ρ² = qD/ρ²`. -/
lemma pseudoTrue_alg {s1 s2 τ c ρ u x m q D : ℝ} (hτ : 0 ≤ τ) (hρ : ρ ^ 2 < 1)
    (hc : c ^ 2 = ρ ^ 2 * s1 ^ 2 * s2 ^ 2) (hDdef : D = s1 ^ 2 + s2 ^ 2 + 2 * τ - 2 * c)
    (hD : 0 < D) (hu : D * u = s1 ^ 2 - c) (hm : m = D * u ^ 2 - 2 * (s1 ^ 2 - c) * u + s1 ^ 2)
    (hq : q = x ^ 2 * D) (hqx : q = -c * x) :
    (1 - ρ ^ 2) * (m + q) ≤ m := by
  -- `mD = σ₁²σ₂²(1 - ρ²) + 2σ₁²τ ≥ 0`.
  have hmD : m * D = s1 ^ 2 * s2 ^ 2 + 2 * s1 ^ 2 * τ - c ^ 2 := by
    rw [hm]; linear_combination (D * u - (s1 ^ 2 - c)) * hu + s1 ^ 2 * hDdef
  have hm0 : 0 ≤ m := by
    have : 0 ≤ m * D := by
      rw [hmD, hc]
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg s1) (sq_nonneg s2)) (sub_nonneg.2 hρ.le),
        mul_nonneg (sq_nonneg s1) hτ]
    exact nonneg_of_mul_nonneg_left this hD
  have hx : x * D * (x * D + c) = 0 := by linear_combination (-D) * (hqx.symm.trans hq)
  rcases mul_eq_zero.1 hx with h0 | h0
  · have : x = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · exact h
      · exact absurd h hD.ne'
    subst this
    rw [hq]
    nlinarith
  · -- `qD = c²` and `(m + q)D = σ₁²(σ₂² + 2τ)`.
    have hqD : q * D = c ^ 2 := by
      rw [hq]; linear_combination (x * D - c) * h0
    refine le_of_mul_le_mul_right ?_ hD
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg ρ) (sq_nonneg s1)) hτ]

/-- **Finding 49: Bühlmann–Straub on two correlated cohorts costs at most `1/(1 - ρ²)`.**
Fitted on correlated data, Bühlmann–Straub's `τ̂²` estimates `τ̃² = τ² - σ₁σ₂ρ`, whatever
the volumes (two cohorts have one covariance). Its blend is the best predictor of the
working model `K̃ = diag(τ̃² + σᵢ²)`, `L̃ = τ̃²I` (`Core.blupWeight_diag_eq_blendWeight`), and
its mean squared error is at most `1/(1 - ρ²)` times the smallest, whatever `τ²` and the
`σᵢ`: the same bound as ignoring the correlation with the true `τ²`
(`Core.linMse_ignoreCorr_le`, Finding 19). Exactly, for cohort 1 the ratio is
`1 + ρ²σ₂²/(2τ² + (1 - ρ²)σ₂²)`. Proof: `K̃ = K - c·11ᵀ` and `L̃ = L - cI` with
`c = σ₁σ₂ρ` (`Core.quad_blupWeight_shift`); the Kantorovich route
(`Core.linMse_blupWeight_working_le`) gives no bound here. Hypotheses: the working `K̃` is
positive definite (`τ̃² + σᵢ² > 0`); a negative `τ̃²` is allowed. -/
theorem linMse_pseudoTrue_le (hτ : 0 < τ2) (hρ : |ρ| < 1)
    (hk1 : 0 < τ2 - σ1 * σ2 * ρ + σ1 ^ 2) (hk2 : 0 < τ2 - σ1 * σ2 * ρ + σ2 ^ 2) (j : Fin 2) :
    (1 - ρ ^ 2) * Core.predMse (K σ1 σ2 τ2 ρ) ((τ2 • 1 : Matrix _ _ ℝ) j) ((τ2 • 1 : Matrix _ _ ℝ) j j)
        (Core.blupWeight (diagonal fun i => (τ2 - σ1 * σ2 * ρ) + ![σ1 ^ 2, σ2 ^ 2] i)
          ((τ2 - σ1 * σ2 * ρ) • 1) j)
      ≤ Core.predMse (K σ1 σ2 τ2 ρ) ((τ2 • 1 : Matrix _ _ ℝ) j) ((τ2 • 1 : Matrix _ _ ℝ) j j)
          (Core.blupWeight (K σ1 σ2 τ2 ρ) (τ2 • 1) j) := by
  set c := σ1 * σ2 * ρ
  set K' : Matrix (Fin 2) (Fin 2) ℝ := diagonal fun i => (τ2 - c) + ![σ1 ^ 2, σ2 ^ 2] i
  have hK := K_posDef (σ1 := σ1) (σ2 := σ2) hτ hρ.le
  have hK' : K'.PosDef := by
    rw [posDef_diagonal_iff]; intro i; fin_cases i
    · simpa [add_comm] using hk1
    · simpa [add_comm] using hk2
  have hc : ∀ i k, K' i k = K σ1 σ2 τ2 ρ i k - c := by
    intro i k; fin_cases i <;> fin_cases k <;> simp [K', K, c] <;> ring
  have hL : (τ2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) - c • 1) = (τ2 - c) • 1 := (sub_smul _ _ _).symm
  have hquad := Core.quad_blupWeight_shift hK hK' (τ2 • 1) j c hc
  rw [hL] at hquad
  have hpy := Core.predMse_eq_blupWeight_add hK (τ2 • 1) j
    (Core.blupWeight K' ((τ2 - c) • 1) j) (Core.sum_blupWeight hK' _ j)
  have hd1 := Core.sum_blupWeight hK (τ2 • 1) j
  have he1 := Core.sum_blupWeight hK' ((τ2 - c) • 1) j
  have hfoc := (Core.mulVec_blupWeight hK (τ2 • 1) j 0).trans
    (Core.mulVec_blupWeight hK (τ2 • 1) j 1).symm
  have hcs : c ^ 2 = ρ ^ 2 * σ1 ^ 2 * σ2 ^ 2 := by simp only [c]; ring
  have hρ2 : ρ ^ 2 < 1 := by
    have := sq_lt_sq' (abs_lt.1 hρ).1 (abs_lt.1 hρ).2; simpa using this
  rw [hpy]
  generalize Core.blupWeight K' ((τ2 - c) • 1) j = e at *
  generalize Core.blupWeight (K σ1 σ2 τ2 ρ) (τ2 • 1) j = d at *
  simp only [Fin.sum_univ_two] at hd1 he1
  simp only [K, mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul] at hfoc hquad ⊢
  simp only [Core.predMse, mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Pi.sub_apply]
  fin_cases j
  · simp at hfoc hquad ⊢
    have hd0 : d 0 = 1 - d 1 := by linarith
    have he0 : e 1 - d 1 = -(e 0 - d 0) := by linarith
    refine pseudoTrue_alg (s1 := σ1) (s2 := σ2) (u := d 1) (x := e 0 - d 0) hτ.le hρ2 hcs rfl
      (by linarith) ?_ ?_ ?_ ?_
    · rw [hd0] at hfoc; simp only [c] at hfoc ⊢; linarith
    · rw [hd0]; simp only [c]; ring
    · rw [he0]; simp only [c]; ring
    · linarith [hquad]
  · simp at hfoc hquad ⊢
    have hd0 : d 1 = 1 - d 0 := by linarith
    have he0 : e 0 - d 0 = -(e 1 - d 1) := by linarith
    refine pseudoTrue_alg (s1 := σ2) (s2 := σ1) (u := d 0) (x := e 1 - d 1) hτ.le hρ2
      (by rw [hcs]; ring) rfl (by linarith) ?_ ?_ ?_ ?_
    · rw [hd0] at hfoc; simp only [c] at hfoc ⊢; linarith
    · rw [hd0]; simp only [c]; ring
    · rw [he0]; simp only [c]; ring
    · linarith [hquad]

end Credibility.TwoCohorts
