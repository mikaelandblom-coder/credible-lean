import Credibility.Reserving.BenktanderPooled
/-!
# MINQUE on a paid triangle, pooled parameters (Finding 79)

Finding 78 (`BenktanderPooled.lean`) makes pooled Henderson III nonsingular on a paid triangle
with hand-picked forms `cell × within-year contrast`. MINQUE's forms `RVₖR` are invariant on
*both* sides, so they see the table only through pairs of contrasts
(`Model.dotProduct_mulVec_eq_zero_of_minqueR`): the newest year's single cell is in no contrast
(when `p₀ ≠ 0`) and drops out. Restricted to the observed cells (`obsTable`, `obsDesign`:
index `{x // obs x} × Unit`, so the `J × T` machinery applies) the pooled system
`(γ, c, s², τ²)` under means `μⱼpₜ` is nonsingular for every prior `W ≻ 0` if
(`minque_pool_obs_det_ne_zero`), for two years `j₀ ≠ j₁` observed at lags `t₀, t₁` and `j₀`
also at `t₂`, with `uⱼ = p_{t₁}e_{j t₀} - p_{t₀}e_{j t₁}`:

* `γ`: `λ_{j₀}λ_{j₁} ≠ 0` and `uᵀΓ₀u ≠ 0` (cross-year `u_{j₀}ᵀSu_{j₁}` sees only the factor;
  AR(1) with `|φ| < 1`: always, as `p ≠ 0`);
* `s²`: the noise of `u` differs between the years,
  `p_{t₁}²/w_{j₀t₀} + p_{t₀}²/w_{j₀t₁} ≠ p_{t₁}²/w_{j₁t₀} + p_{t₀}²/w_{j₁t₁}`;
* `c`: the contrast `p × 1` of year `j₀` on lags `t₀, t₁, t₂` is orthogonal to `1`, so it sees
  `c` alone; it is nonzero when `p_{t₁} ≠ p_{t₀}`;
* `τ²`: then `u_{j₀}ᵀSu_{j₀} = τ²(p_{t₁} - p_{t₀})²`.

On the triangle (`minque_pool_triangle_det_ne_zero`, `N ≥ 2`): years `0` and `N - 1`, lags
`0, 1, 2`, and `p₀ ≠ 0` makes `DᵀW⁻¹D` nonsingular. Compared with Finding 78, `γ` needs the
oldest year's loading instead of the newest's, and the volume condition is on the contrast's
noise. Finding 78's conditions alone are not enough (`N = 2`, `λ = (0, 1, 1)`, constant year-0
volumes: rank 3, see `FINDINGS.md`). Distribution-free throughout.
-/

open Finset Matrix

namespace Credibility

namespace Factor

section Obs

variable {J T B : Type*} [DecidableEq J] [DecidableEq T] [Fintype J] [Fintype T]
  (obs : J × T → Prop) [DecidablePred obs]

/-- A table restricted to the observed cells, indexed by `{x // obs x} × Unit`. -/
def obsTable (A : J × T → J × T → ℝ) :
    Matrix ({x // obs x} × Unit) ({x // obs x} × Unit) ℝ :=
  fun x y => A x.1.1 y.1.1

/-- A design restricted to the observed cells. -/
def obsDesign (D : Matrix (J × T) B ℝ) : Matrix ({x // obs x} × Unit) B ℝ :=
  fun x => D x.1.1

/-- The pooled basis restricted to the observed cells. -/
noncomputable def obsPoolBasis (Γ₀ : Matrix T T ℝ) (ℓ : J → ℝ) (w : J → T → ℝ) :
    Fin 4 → Matrix ({x // obs x} × Unit) ({x // obs x} × Unit) ℝ :=
  fun k => obsTable obs (poolBasis Γ₀ ℓ w k)

omit [Fintype J] [Fintype T] [DecidablePred obs] in
lemma sum_smul_obsPoolBasis_apply (Γ₀ : Matrix T T ℝ) (ℓ : J → ℝ) (w : J → T → ℝ)
    (θ : Fin 4 → ℝ) (x y : {x // obs x} × Unit) :
    (∑ k, θ k • obsPoolBasis obs Γ₀ ℓ w k) x y
      = Model.linTable (poolBasis Γ₀ ℓ w) θ x.1.1 y.1.1 := by
  simp [Matrix.sum_apply, obsPoolBasis, obsTable, Core.linCov]

omit [Fintype J] [Fintype T] [DecidablePred obs] in
/-- The pooled basis is symmetric when the shape is. -/
lemma obsPoolBasis_transpose {Γ₀ : Matrix T T ℝ} (hΓ₀ : ∀ t s, Γ₀ s t = Γ₀ t s) (ℓ : J → ℝ)
    (w : J → T → ℝ) (k : Fin 4) : (obsPoolBasis obs Γ₀ ℓ w k)ᵀ = obsPoolBasis obs Γ₀ ℓ w k := by
  ext x y
  simp only [transpose_apply, obsPoolBasis, obsTable]
  fin_cases k
  · change ℓ y.1.1.1 * ℓ x.1.1.1 * Γ₀ y.1.1.2 x.1.1.2 = ℓ x.1.1.1 * ℓ y.1.1.1 * Γ₀ x.1.1.2 y.1.1.2
    rw [hΓ₀]; ring
  · simp only [poolBasis]; simp [eq_comm]
  · simp only [poolBasis]
    by_cases h : x.1.1 = y.1.1
    · simp [h]
    · simp [h, Ne.symm h]
  · simp only [poolBasis]; simp [eq_comm]

/-- An observed cell as an index. -/
def obsCell {x : J × T} (h : obs x) : {x // obs x} × Unit := (⟨x, h⟩, ())

omit [DecidableEq J] [DecidableEq T] [Fintype J] [Fintype T] [DecidablePred obs] in
@[simp] lemma obsCell_fst {x : J × T} (h : obs x) : (obsCell obs h).1.1 = x := rfl

/-- Pairing two contrasts with two terms each. -/
lemma two_dotProduct_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ)
    (a b c d : ι) (α β γ δ : ℝ) :
    (α • Pi.single a 1 - β • Pi.single b 1) ⬝ᵥ (S *ᵥ (γ • Pi.single c 1 - δ • Pi.single d 1))
      = α * γ * S a c - α * δ * S a d - β * γ * S b c + β * δ * S b d := by
  simp only [mulVec_sub, mulVec_smul, mulVec_single_one, sub_dotProduct, dotProduct_sub,
    smul_dotProduct, dotProduct_smul, single_one_dotProduct, smul_eq_mul, Matrix.col_apply]
  ring

/-- Pairing a three-term vector with itself. -/
lemma three_dotProduct_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ)
    (a b c : ι) (α β γ : ℝ) :
    (α • Pi.single a 1 + β • Pi.single b 1 + γ • Pi.single c 1)
        ⬝ᵥ (S *ᵥ (α • Pi.single a 1 + β • Pi.single b 1 + γ • Pi.single c 1))
      = α * (α * S a a + β * S a b + γ * S a c) + β * (α * S b a + β * S b b + γ * S b c)
        + γ * (α * S c a + β * S c b + γ * S c c) := by
  simp only [mulVec_add, mulVec_smul, mulVec_single_one, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, single_one_dotProduct, smul_eq_mul, Matrix.col_apply]
  ring

/-- The restricted design applied to `Σ αᵢeₓᵢ` adds the rows. -/
lemma obsDesign_transpose_mulVec_single {D : Matrix (J × T) J ℝ} (x : {x // obs x} × Unit)
    (b : J) : ((obsDesign obs D)ᵀ *ᵥ Pi.single x 1) b = D x.1.1 b := by
  simp [obsDesign]

/-- **Pooled MINQUE is nonsingular on the observed cells** (Finding 79): for a symmetric shape,
a prior `W ≻ 0` on the observed cells, means `μⱼpₜ` (`DᵀW⁻¹D` nonsingular), two years
`j₀ ≠ j₁` observed at distinct lags `t₀, t₁`, year `j₀` also at `t₂`, if
`λ_{j₀}λ_{j₁} ≠ 0`, `uᵀΓ₀u ≠ 0` for `u = (p_{t₁}, -p_{t₀})` on lags `t₀, t₁`,
`p_{t₁} ≠ p_{t₀}`, and the noise of `u` differs between the two years. -/
theorem minque_pool_obs_det_ne_zero {Γ₀ : Matrix T T ℝ} (hΓ₀ : ∀ t s, Γ₀ s t = Γ₀ t s)
    (ℓ : J → ℝ) (w : J → T → ℝ) (p : T → ℝ)
    {W : Matrix ({x // obs x} × Unit) ({x // obs x} × Unit) ℝ} (hW : W.PosDef)
    (hD : IsUnit ((obsDesign obs (levelPattern (J := J) p))ᵀ * W⁻¹
      * obsDesign obs (levelPattern p)).det)
    {j₀ j₁ : J} {t₀ t₁ t₂ : T} (hj : j₀ ≠ j₁) (h01 : t₀ ≠ t₁) (h02 : t₀ ≠ t₂) (h12 : t₁ ≠ t₂)
    (o00 : obs (j₀, t₀)) (o01 : obs (j₀, t₁)) (o02 : obs (j₀, t₂)) (o10 : obs (j₁, t₀))
    (o11 : obs (j₁, t₁)) (hℓ : ℓ j₀ * ℓ j₁ ≠ 0)
    (hg : p t₁ ^ 2 * Γ₀ t₀ t₀ - 2 * p t₀ * p t₁ * Γ₀ t₀ t₁ + p t₀ ^ 2 * Γ₀ t₁ t₁ ≠ 0)
    (hp : p t₁ ≠ p t₀)
    (hw : p t₁ ^ 2 / w j₀ t₀ + p t₀ ^ 2 / w j₀ t₁ ≠ p t₁ ^ 2 / w j₁ t₀ + p t₀ ^ 2 / w j₁ t₁) :
    (Model.hendersonMat (Model.minqueForms W (obsDesign obs (levelPattern p))
      (obsPoolBasis obs Γ₀ ℓ w)) (obsPoolBasis obs Γ₀ ℓ w)).det ≠ 0 := by
  have hWt : Wᵀ = W := by
    have := hW.1
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have hWu : IsUnit W.det := isUnit_iff_ne_zero.mpr hW.det_pos.ne'
  refine (Model.minque_det_ne_zero_iff hW hD (obsPoolBasis_transpose obs hΓ₀ ℓ w)).mpr
    fun θ hθ => ?_
  set S := ∑ k, θ k • obsPoolBasis obs Γ₀ ℓ w k with hS
  have F := fun a b ha hb => Model.dotProduct_mulVec_eq_zero_of_minqueR (S := S) hWt hWu hθ
    (a := a) (b := b) ha hb
  -- The contrasts.
  have hcon2 : ∀ {j : J} (h0 : obs (j, t₀)) (h1 : obs (j, t₁)),
      (obsDesign obs (levelPattern (J := J) p))ᵀ
        *ᵥ (p t₁ • Pi.single (obsCell obs h0) 1 - p t₀ • Pi.single (obsCell obs h1) 1) = 0 := by
    intro j h0 h1
    ext b
    simp only [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      obsDesign_transpose_mulVec_single, obsCell_fst, levelPattern, Pi.zero_apply]
    by_cases h : j = b <;> simp [h]; ring
  have hcon3 : (obsDesign obs (levelPattern (J := J) p))ᵀ
        *ᵥ ((p t₁ - p t₂) • Pi.single (obsCell obs o00) 1
          + (p t₂ - p t₀) • Pi.single (obsCell obs o01) 1
          + (p t₀ - p t₁) • Pi.single (obsCell obs o02) 1) = 0 := by
    ext b
    simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      obsDesign_transpose_mulVec_single, obsCell_fst, levelPattern, Pi.zero_apply]
    by_cases h : j₀ = b <;> simp [h]; ring
  have e0 := F _ _ (hcon2 o00 o01) (hcon2 o10 o11)
  have e1 := F _ _ (hcon2 o00 o01) (hcon2 o00 o01)
  have e2 := F _ _ (hcon2 o10 o11) (hcon2 o10 o11)
  have e3 := F _ _ hcon3 hcon3
  rw [two_dotProduct_mulVec] at e0 e1 e2
  rw [three_dotProduct_mulVec] at e3
  simp only [hS, sum_smul_obsPoolBasis_apply, obsCell_fst, linTable_poolBasis, Prod.mk.injEq,
    hj, h01, h01.symm, h02, h02.symm, h12, h12.symm, and_false, and_true,
    ite_false, ite_true, mul_zero, add_zero, mul_one] at e0 e1 e2 e3
  have hΓ10 := hΓ₀ t₀ t₁
  -- `γ` from the cross-year pair.
  have hγ : θ 0 = 0 := by
    have : θ 0 * (ℓ j₀ * ℓ j₁)
        * (p t₁ ^ 2 * Γ₀ t₀ t₀ - 2 * p t₀ * p t₁ * Γ₀ t₀ t₁ + p t₀ ^ 2 * Γ₀ t₁ t₁) = 0 := by
      rw [hΓ10] at e0
      linear_combination e0
    rcases mul_eq_zero.mp this with h | h
    · exact (mul_eq_zero.mp h).resolve_right hℓ
    · exact absurd h hg
  -- `s²` from the two years' `u`.
  have hs : θ 2 = 0 := by
    have : θ 2 * ((p t₁ ^ 2 / w j₀ t₀ + p t₀ ^ 2 / w j₀ t₁)
        - (p t₁ ^ 2 / w j₁ t₀ + p t₀ ^ 2 / w j₁ t₁)) = 0 := by
      rw [hγ] at e1 e2
      linear_combination e1 - e2
    exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hw)
  -- `c` from the contrast orthogonal to `1`.
  have hc : θ 1 = 0 := by
    have : θ 1 * ((p t₁ - p t₂) ^ 2 + (p t₂ - p t₀) ^ 2 + (p t₀ - p t₁) ^ 2) = 0 := by
      rw [hγ, hs] at e3
      linear_combination e3
    refine (mul_eq_zero.mp this).resolve_right ?_
    have : 0 < (p t₀ - p t₁) ^ 2 := by
      have := sub_ne_zero.mpr hp.symm
      positivity
    positivity
  -- `τ²` from `u` against itself.
  have hτ : θ 3 = 0 := by
    have : θ 3 * (p t₁ - p t₀) ^ 2 = 0 := by
      rw [hγ, hs, hc] at e1
      linear_combination e1
    exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero 2 (sub_ne_zero.mpr hp))
  funext i
  fin_cases i <;> simp [hγ, hc, hs, hτ]

/-- `DᵀW⁻¹D` is nonsingular for the restricted design `μⱼpₜ` and any `W ≻ 0` if every year is
observed at a lag `t₀` with `p_{t₀} ≠ 0`. -/
theorem obsDesign_levelPattern_det_isUnit {p : T → ℝ} {t₀ : T} (hp : p t₀ ≠ 0)
    (ho : ∀ j, obs (j, t₀)) {W : Matrix ({x // obs x} × Unit) ({x // obs x} × Unit) ℝ}
    (hW : W.PosDef) :
    IsUnit ((obsDesign obs (levelPattern (J := J) p))ᵀ * W⁻¹
      * obsDesign obs (levelPattern p)).det := by
  have hinj : Function.Injective (obsDesign obs (levelPattern (J := J) p)).mulVec := by
    intro β β' h
    funext j
    have := congrFun h (obsCell obs (ho j))
    dsimp only [mulVec, dotProduct, obsDesign, obsCell, levelPattern] at this
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at this
    exact mul_left_cancel₀ hp this
  have := hW.inv.conjTranspose_mul_mul_same hinj
  rw [conjTranspose_eq_transpose_of_trivial] at this
  exact isUnit_iff_ne_zero.mpr this.det_pos.ne'

end Obs

/-! ### A paid triangle, `N ≥ 2` -/

/-- The cells `j + t ≤ N` of a paid triangle. -/
def triObs (N : ℕ) (x : Fin (N + 1) × Fin (N + 1)) : Prop := x.1.val + x.2.val ≤ N

instance (N : ℕ) : DecidablePred (triObs N) := fun x => by unfold triObs; infer_instance

/-- **Pooled MINQUE is nonsingular on a paid triangle** (Finding 79): accident years and lags
`0, …, N` with `N ≥ 2`, the pooled basis `(γ, c, s², τ²)` restricted to the cells `j + t ≤ N`,
means `μⱼpₜ`, any prior `W ≻ 0` on the triangle. The system is nonsingular if `p₀ ≠ 0`,
`p₁ ≠ p₀`, the oldest year and year `N - 1` load on the factor, `uᵀΓ₀u ≠ 0` for
`u = (p₁, -p₀)` (AR(1): `p₁² - 2φp₀p₁ + p₀² ≠ 0`, true for `|φ| < 1`), and the noise of `u`
differs between those years: `p₁²/w₀₀ + p₀²/w₀₁ ≠ p₁²/w_{N-1,0} + p₀²/w_{N-1,1}`. Unlike
Henderson III with `triForms` (`hendersonMat_pool_triangle_det_ne_zero`), MINQUE never reads the
newest cell. -/
theorem minque_pool_triangle_det_ne_zero {N : ℕ} (hN : 2 ≤ N)
    {Γ₀ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hΓ₀ : ∀ t s, Γ₀ s t = Γ₀ t s)
    (ℓ : Fin (N + 1) → ℝ) (w : Fin (N + 1) → Fin (N + 1) → ℝ) (p : Fin (N + 1) → ℝ)
    {W : Matrix ({x // triObs N x} × Unit) ({x // triObs N x} × Unit) ℝ} (hW : W.PosDef)
    (hp0 : p 0 ≠ 0) (hp : p 1 ≠ p 0) (hℓ : ℓ 0 * ℓ ⟨N - 1, by omega⟩ ≠ 0)
    (hg : p 1 ^ 2 * Γ₀ 0 0 - 2 * p 0 * p 1 * Γ₀ 0 1 + p 0 ^ 2 * Γ₀ 1 1 ≠ 0)
    (hw : p 1 ^ 2 / w 0 0 + p 0 ^ 2 / w 0 1
      ≠ p 1 ^ 2 / w ⟨N - 1, by omega⟩ 0 + p 0 ^ 2 / w ⟨N - 1, by omega⟩ 1) :
    (Model.hendersonMat (Model.minqueForms W (obsDesign (triObs N) (levelPattern p))
      (obsPoolBasis (triObs N) Γ₀ ℓ w)) (obsPoolBasis (triObs N) Γ₀ ℓ w)).det ≠ 0 := by
  have h1 : ((1 : Fin (N + 1)) : ℕ) = 1 := by simp; omega
  have h2 : ((2 : Fin (N + 1)) : ℕ) = 2 := by simp; omega
  have hne : ∀ {a b : Fin (N + 1)}, a.val ≠ b.val → a ≠ b := fun h e => h (congrArg Fin.val e)
  refine minque_pool_obs_det_ne_zero (triObs N) hΓ₀ ℓ w p hW (t₂ := 2)
    (obsDesign_levelPattern_det_isUnit (triObs N) hp0
      (fun j => by simp only [triObs, Fin.val_zero]; omega) hW)
    (hne ?_) (hne ?_) (hne ?_) (hne ?_) ?_ ?_ ?_ ?_ ?_ hℓ hg hp hw <;>
    simp only [triObs, Fin.val_zero, h1, h2] <;> omega

/-- **MINQUE on a paid triangle is unbiased** (Finding 79): under the conditions of
`minque_pool_triangle_det_ne_zero`, MINQUE with any prior `W ≻ 0` on the triangle estimates each
pooled parameter `(γ, c, s², τ²)` unbiasedly, for every level `μⱼ`, from the triangle alone. -/
theorem minque_pool_triangle_unbiased {N : ℕ} (hN : 2 ≤ N)
    {Γ₀ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hΓ₀ : ∀ t s, Γ₀ s t = Γ₀ t s)
    (ℓ : Fin (N + 1) → ℝ) (w : Fin (N + 1) → Fin (N + 1) → ℝ) (p : Fin (N + 1) → ℝ)
    {W : Matrix ({x // triObs N x} × Unit) ({x // triObs N x} × Unit) ℝ} (hW : W.PosDef)
    (hp0 : p 0 ≠ 0) (hp : p 1 ≠ p 0) (hℓ : ℓ 0 * ℓ ⟨N - 1, by omega⟩ ≠ 0)
    (hg : p 1 ^ 2 * Γ₀ 0 0 - 2 * p 0 * p 1 * Γ₀ 0 1 + p 0 ^ 2 * Γ₀ 1 1 ≠ 0)
    (hw : p 1 ^ 2 / w 0 0 + p 0 ^ 2 / w 0 1
      ≠ p 1 ^ 2 / w ⟨N - 1, by omega⟩ 0 + p 0 ^ 2 / w ⟨N - 1, by omega⟩ 1)
    (θ : Fin 4 → ℝ) (l : Fin 4) :
    Core.UnbiasedMean (Model.linTable (obsPoolBasis (triObs N) Γ₀ ℓ w) θ)
      (obsDesign (triObs N) (levelPattern p))
      (fun X => Model.henderson (Model.minqueForms W (obsDesign (triObs N) (levelPattern p))
        (obsPoolBasis (triObs N) Γ₀ ℓ w)) (obsPoolBasis (triObs N) Γ₀ ℓ w) X l) (θ l) :=
  Model.minque_unbiased W
    (obsDesign_levelPattern_det_isUnit (triObs N) hp0
      (fun j => by simp only [triObs, Fin.val_zero]; omega) hW)
    (isUnit_iff_ne_zero.mpr
      (minque_pool_triangle_det_ne_zero hN hΓ₀ ℓ w p hW hp0 hp hℓ hg hw)) θ l

end Factor

end Credibility
