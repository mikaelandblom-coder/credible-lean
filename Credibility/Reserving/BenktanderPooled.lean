import Credibility.Reserving.BenktanderEstimation
/-!
# A nonsingular plug-in `Z*` on a paid triangle: pooled parameters (Finding 78)

Finding 77 (`Factor.hendersonMat_triangle_det_eq_zero`): with per-cohort parameters (`Par J`)
Henderson III given the shape is singular on a paid triangle, because the newest year's single
cell holds `C_NN`, `s_N²` and `γλ_N²` together. Here the parameters are **pooled**:

* loadings `λⱼ` given (e.g. from exposure), so `A = γλλᵀ` has the one parameter `γ`;
* the period shock `C = c·I` and the process noise `s²` common to all cohorts;
* the cohort level `τ²` kept.

The table is then linear in four parameters `(γ, c, s², τ²)` (`poolBasis`,
`covG_zero_eq_pool`). With means "accident-year level × known pattern",
`E X_{jt} = μⱼpₜ` (`levelPattern`), and the shape `Γ₀` known (e.g. AR(1) with known `φ`), four
rank-one invariant forms reading only the triangle give a **nonsingular** system for every
`N ≥ 2` (`hendersonMat_pool_triangle_det_ne_zero`). Each form is `(Xₐ)(pₜ₁X_{j t₀} - pₜ₀X_{j t₁})`,
a cell times a within-year contrast free of `μⱼ`:

* the newest cell `(N, 0)` against year `N - 1`'s contrast sees only the factor: `γ`
  (needs `λ_{N-1}λ_N ≠ 0` and `Γ₀(0,0)p₁ ≠ Γ₀(0,1)p₀`; AR(1): `p₁ ≠ φp₀`);
* the cell `(0, 2)` against year `0`'s contrast sees `τ²` (needs `p₁ ≠ p₀`) and the factor;
* the cells `(0, 0)` and `(N - 1, 0)` against their own year's contrast see
  `p₁(c + s²/w)`: two years of different volume separate `c` from `s²`.

So the plug-in `Ẑ` of `BenktanderEstimation.lean`, with the pooled table, is a function of the
triangle with each moment estimated unbiasedly (`benktander_bestZ_plugIn_pool`,
`benktander_bestZ_plugIn_pool_triangle`, `benktanderZHatPool_eq_of_support`). The ratio itself
is not unbiased and its denominator can be `≤ 0`. Distribution-free throughout.
-/

open Finset Matrix

namespace Credibility

namespace Factor

section Pool

variable {J T : Type*} [DecidableEq J] [DecidableEq T]

/-- The pooled basis tables, parameters `(γ, c, s², τ²)` in that order: `λλᵀ ⊗ Γ₀` (loadings
given), `I` (shock `C = c·I`), `diag(1/w)` (common `s²`), `I ⊗ 11ᵀ` (`τ²`). -/
noncomputable def poolBasis (Γ₀ : Matrix T T ℝ) (ℓ : J → ℝ) (w : J → T → ℝ) :
    Fin 4 → Matrix (J × T) (J × T) ℝ :=
  ![fun x y => ℓ x.1 * ℓ y.1 * Γ₀ x.2 y.2, fun x y => if x = y then 1 else 0,
    fun x y => if x = y then 1 / w x.1 x.2 else 0, fun x y => if x.1 = y.1 then 1 else 0]

lemma linTable_poolBasis [Fintype J] [Fintype T] (Γ₀ : Matrix T T ℝ) (ℓ : J → ℝ)
    (w : J → T → ℝ) (θ : Fin 4 → ℝ) (x y : J × T) :
    Model.linTable (poolBasis Γ₀ ℓ w) θ x y
      = θ 0 * (ℓ x.1 * ℓ y.1 * Γ₀ x.2 y.2) + θ 1 * (if x = y then 1 else 0)
        + θ 2 * (if x = y then 1 / w x.1 x.2 else 0) + θ 3 * (if x.1 = y.1 then 1 else 0) := by
  simp only [Core.linCov, Fin.sum_univ_four, poolBasis]
  rfl

variable [Fintype J] [Fintype T] (M : Factor J T)

/-- **The pooled factor table is linear in `(γ, c, s², τ²)`**: if `Γ = γΓ₀`, `C = c·I` and
`sⱼ² = s²` for all cohorts, the table is `Σₗ θₗVₗ` with the pooled basis and the model's own
loadings. -/
theorem covG_zero_eq_pool {Γ₀ : Matrix T T ℝ} {γ c s : ℝ} (hΓ : M.Γ = γ • Γ₀)
    (hC : M.C = c • (1 : Matrix J J ℝ)) (hs : ∀ j, M.s2 j = s) :
    M.covG 0 = Model.linTable (poolBasis Γ₀ M.load M.w) ![γ, c, s, M.τ2] := by
  rw [M.covG_zero_eq_shapeTable hΓ]
  funext x y
  rw [linTable_poolBasis]
  simp only [shapeTable, Sym2.lift_mk, hC, hs, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Prod.ext_iff]
  by_cases ht : x.2 = y.2 <;> by_cases hj : x.1 = y.1 <;> simp [ht, hj] <;> ring

end Pool

/-! ### The design "accident-year level × known pattern" and rank-one forms -/

section Forms

variable {J T : Type*} [DecidableEq J] [DecidableEq T] [Fintype J] [Fintype T]

/-- The design of `E X_{jt} = μⱼpₜ`: a level per accident year times a known pattern. -/
def levelPattern (p : T → ℝ) : Matrix (J × T) J ℝ := fun x i => if x.1 = i then p x.2 else 0

/-- The rank-one form `eₓ(u e_y - v e_{y'})ᵀ`: `quad` of it is `Xₓ(uX_y - vX_{y'})`. -/
def rk1 (x y y' : J × T) (u v : ℝ) : Matrix (J × T) (J × T) ℝ := fun a b =>
  if a = x then (if b = y then u else 0) - (if b = y' then v else 0) else 0

/-- Pairing a rank-one form with a table reads two entries of the table. -/
lemma sum_rk1_mul (x y y' : J × T) (u v : ℝ)
    (V : J × T → J × T → ℝ) :
    ∑ a, ∑ b, rk1 x y y' u v a b * V a b = u * V x y - v * V x y' := by
  simp [rk1, ite_mul, sub_mul, sum_sub_distrib]

/-- **A within-year contrast is invariant**: `pₜ₁X_{jt₀} - pₜ₀X_{jt₁}` is free of the level
`μⱼ`, so `rk1 x (j,t₀) (j,t₁) pₜ₁ pₜ₀` annihilates the design. -/
lemma rk1_mul_levelPattern (p : T → ℝ) (x : J × T) (j : J) (t₀ t₁ : T) :
    rk1 x (j, t₀) (j, t₁) (p t₁) (p t₀) * levelPattern (J := J) p = 0 := by
  ext a i
  simp only [Matrix.mul_apply, rk1, levelPattern, Matrix.zero_apply]
  by_cases ha : a = x
  · simp only [ha, ite_true, sub_mul, ite_mul, zero_mul, sum_sub_distrib, sum_ite_eq',
      mem_univ]
    by_cases hj : j = i <;> simp [hj]; ring
  · simp [ha]

omit [Fintype J] [Fintype T] in
/-- A rank-one form vanishes off the cells it names. -/
lemma rk1_eq_zero_of_not {obs : J × T → Prop} {x y y' : J × T} (hx : obs x) (hy : obs y)
    (hy' : obs y') (u v : ℝ) {a b : J × T} (h : ¬ (obs a ∧ obs b)) : rk1 x y y' u v a b = 0 := by
  simp only [rk1]
  by_cases ha : a = x
  · subst ha
    have hb : b ≠ y ∧ b ≠ y' := ⟨fun hb => h ⟨hx, hb ▸ hy⟩, fun hb => h ⟨hx, hb ▸ hy'⟩⟩
    simp [hb.1, hb.2]
  · simp [ha]

/-- The four forms, for years `j₀` (old), `j₁`, `j₂` (newest) and lags `t₀, t₁, t₂`:
`(j₂,t₀)` and `(j₁,t₀)` against year `j₁`'s contrast on `t₀, t₁`; `(j₀,t₂)` and `(j₀,t₀)`
against year `j₀`'s contrast on `t₀, t₁`. -/
def poolForms (j₀ j₁ j₂ : J) (t₀ t₁ t₂ : T) (p : T → ℝ) : Fin 4 → Matrix (J × T) (J × T) ℝ :=
  ![rk1 (j₂, t₀) (j₁, t₀) (j₁, t₁) (p t₁) (p t₀), rk1 (j₀, t₂) (j₀, t₀) (j₀, t₁) (p t₁) (p t₀),
    rk1 (j₀, t₀) (j₀, t₀) (j₀, t₁) (p t₁) (p t₀), rk1 (j₁, t₀) (j₁, t₀) (j₁, t₁) (p t₁) (p t₀)]

/-- The four forms annihilate the design: each is a cell times a within-year contrast. -/
lemma poolForms_mul_levelPattern (j₀ j₁ j₂ : J) (t₀ t₁ t₂ : T) (p : T → ℝ) (k : Fin 4) :
    poolForms j₀ j₁ j₂ t₀ t₁ t₂ p k * levelPattern (J := J) p = 0 := by
  fin_cases k <;> exact rk1_mul_levelPattern p _ _ _ _

/-- **The pooled system is nonsingular** with these forms if: the newest two years `j₁ ≠ j₂`
have nonzero loadings; `Γ₀(t₀,t₀)p_{t₁} ≠ Γ₀(t₀,t₁)p_{t₀}` (AR(1): `p₁ ≠ φp₀`); the pattern is
not flat, `p_{t₁} ≠ p_{t₀}`, with `p_{t₁} ≠ 0`; and years `j₀`, `j₁` have different volumes at
`t₀`. The lags `t₀, t₁, t₂` are distinct. -/
theorem hendersonMat_poolForms_det_ne_zero (Γ₀ : Matrix T T ℝ) (ℓ : J → ℝ) (w : J → T → ℝ)
    (p : T → ℝ) {j₀ j₁ j₂ : J} {t₀ t₁ t₂ : T} (hj : j₁ ≠ j₂) (h01 : t₀ ≠ t₁) (h02 : t₀ ≠ t₂)
    (h12 : t₁ ≠ t₂) (hℓ : ℓ j₁ * ℓ j₂ ≠ 0) (hg : Γ₀ t₀ t₀ * p t₁ ≠ Γ₀ t₀ t₁ * p t₀)
    (hp : p t₁ ≠ p t₀) (hp1 : p t₁ ≠ 0) (hw : w j₀ t₀ ≠ w j₁ t₀) :
    IsUnit (Model.hendersonMat (poolForms j₀ j₁ j₂ t₀ t₁ t₂ p) (poolBasis Γ₀ ℓ w)).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨θ, hθ, h0⟩ := exists_mulVec_eq_zero_iff.mpr hdet
  apply hθ
  rw [Model.hendersonMat_mulVec] at h0
  have e : ∀ k, ∑ a, ∑ b, poolForms j₀ j₁ j₂ t₀ t₁ t₂ p k a b
      * Model.linTable (poolBasis Γ₀ ℓ w) θ a b = 0 := fun k => congrFun h0 k
  have e0 : ∑ a, ∑ b, rk1 (j₂, t₀) (j₁, t₀) (j₁, t₁) (p t₁) (p t₀) a b
      * Model.linTable (poolBasis Γ₀ ℓ w) θ a b = 0 := e 0
  have e1 : ∑ a, ∑ b, rk1 (j₀, t₂) (j₀, t₀) (j₀, t₁) (p t₁) (p t₀) a b
      * Model.linTable (poolBasis Γ₀ ℓ w) θ a b = 0 := e 1
  have e2 : ∑ a, ∑ b, rk1 (j₀, t₀) (j₀, t₀) (j₀, t₁) (p t₁) (p t₀) a b
      * Model.linTable (poolBasis Γ₀ ℓ w) θ a b = 0 := e 2
  have e3 : ∑ a, ∑ b, rk1 (j₁, t₀) (j₁, t₀) (j₁, t₁) (p t₁) (p t₀) a b
      * Model.linTable (poolBasis Γ₀ ℓ w) θ a b = 0 := e 3
  simp only [sum_rk1_mul, linTable_poolBasis, Prod.mk.injEq, hj.symm, h01, h02.symm,
    h12.symm, and_false, and_true, ite_false, ite_true, mul_zero,
    add_zero, mul_one] at e0 e1 e2 e3
  have hγ : θ 0 = 0 := by
    have : θ 0 * (ℓ j₁ * ℓ j₂) * (Γ₀ t₀ t₀ * p t₁ - Γ₀ t₀ t₁ * p t₀) = 0 := by
      linear_combination e0
    rcases mul_eq_zero.mp this with h | h
    · exact (mul_eq_zero.mp h).resolve_right hℓ
    · exact absurd (sub_eq_zero.mp h) hg
  rw [hγ] at e1 e2 e3
  have hτ : θ 3 = 0 := by
    have : θ 3 * (p t₁ - p t₀) = 0 := by linear_combination e1
    exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hp)
  rw [hτ] at e2 e3
  have hs : θ 2 = 0 := by
    have : θ 2 * p t₁ * (1 / w j₀ t₀ - 1 / w j₁ t₀) = 0 := by linear_combination e2 - e3
    rcases mul_eq_zero.mp this with h | h
    · exact (mul_eq_zero.mp h).resolve_right hp1
    · exact absurd (by simpa using sub_eq_zero.mp h) hw
  rw [hs] at e2
  have hc : θ 1 = 0 := by
    have : θ 1 * p t₁ = 0 := by linear_combination e2
    exact (mul_eq_zero.mp this).resolve_right hp1
  funext i
  fin_cases i <;> simp [hγ, hc, hs, hτ]

/-! ### A paid triangle, `N ≥ 2` -/

/-- The four forms on the triangle `j + t ≤ N`: years `0`, `N - 1`, `N` and lags `0, 1, 2`. -/
def triForms (N : ℕ) (p : Fin (N + 1) → ℝ) :
    Fin 4 → Matrix (Fin (N + 1) × Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ :=
  poolForms 0 ⟨N - 1, by omega⟩ (Fin.last N) 0 1 2 p

set_option linter.unusedSimpArgs false in
/-- The triangle forms read only the triangle (`N ≥ 2`). -/
lemma triForms_support {N : ℕ} (hN : 2 ≤ N) (p : Fin (N + 1) → ℝ) (k : Fin 4)
    (a b : Fin (N + 1) × Fin (N + 1))
    (h : ¬ (a.1.val + a.2.val ≤ N ∧ b.1.val + b.2.val ≤ N)) : triForms N p k a b = 0 := by
  have h1 : ((1 : Fin (N + 1)) : ℕ) = 1 := by simp; omega
  have h2 : ((2 : Fin (N + 1)) : ℕ) = 2 := by simp; omega
  fin_cases k <;>
    exact rk1_eq_zero_of_not (obs := fun x : Fin (N + 1) × Fin (N + 1) => x.1.val + x.2.val ≤ N)
      (by simp only [Fin.val_zero, Fin.val_last, h1, h2]; omega)
      (by simp only [Fin.val_zero, Fin.val_last, h1, h2]; omega)
      (by simp only [Fin.val_zero, Fin.val_last, h1, h2]; omega) _ _ h

/-- **Pooled Henderson III is nonsingular on a paid triangle** (Finding 78): accident years and
lags `0, …, N` with `N ≥ 2`, cells `j + t ≤ N`, loadings given, `C = c·I`, common `s²`, and `τ²`;
means `μⱼpₜ`. The forms `triForms` (invariant, reading only the triangle) give `det H ≠ 0` if the
newest two years load on the factor, `Γ₀(0,0)p₁ ≠ Γ₀(0,1)p₀` (AR(1): `p₁ ≠ φp₀`), `p₁ ≠ p₀`,
`p₁ ≠ 0`, and years `0` and `N - 1` differ in volume at lag `0`. Contrast with the per-cohort
`hendersonMat_triangle_det_eq_zero`. -/
theorem hendersonMat_pool_triangle_det_ne_zero {N : ℕ} (hN : 2 ≤ N)
    (Γ₀ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (ℓ : Fin (N + 1) → ℝ)
    (w : Fin (N + 1) → Fin (N + 1) → ℝ) (p : Fin (N + 1) → ℝ)
    (hℓ : ℓ ⟨N - 1, by omega⟩ * ℓ (Fin.last N) ≠ 0) (hg : Γ₀ 0 0 * p 1 ≠ Γ₀ 0 1 * p 0)
    (hp : p 1 ≠ p 0) (hp1 : p 1 ≠ 0) (hw : w 0 0 ≠ w ⟨N - 1, by omega⟩ 0) :
    IsUnit (Model.hendersonMat (triForms N p) (poolBasis Γ₀ ℓ w)).det := by
  have h1 : ((1 : Fin (N + 1)) : ℕ) = 1 := by simp; omega
  have h2 : ((2 : Fin (N + 1)) : ℕ) = 2 := by simp; omega
  refine hendersonMat_poolForms_det_ne_zero Γ₀ ℓ w p ?_ ?_ ?_ ?_ hℓ hg hp hp1 hw <;>
    · intro h
      have := congrArg Fin.val h
      simp only [Fin.val_zero, Fin.val_last, h1, h2] at this
      omega

/-- **AR(1) shape**: with `Γ₀(t, s) = φ^|t - s|` the shape condition is `p₁ ≠ φp₀`. -/
theorem hendersonMat_pool_triangle_ar1_det_ne_zero {N : ℕ} (hN : 2 ≤ N) (φ : ℝ)
    (ℓ : Fin (N + 1) → ℝ) (w : Fin (N + 1) → Fin (N + 1) → ℝ) (p : Fin (N + 1) → ℝ)
    (hℓ : ℓ ⟨N - 1, by omega⟩ * ℓ (Fin.last N) ≠ 0) (hg : p 1 ≠ φ * p 0)
    (hp : p 1 ≠ p 0) (hp1 : p 1 ≠ 0) (hw : w 0 0 ≠ w ⟨N - 1, by omega⟩ 0) :
    IsUnit (Model.hendersonMat (triForms N p)
      (poolBasis (Matrix.of fun t s : Fin (N + 1) => φ ^ Int.natAbs ((t : ℤ) - s)) ℓ w)).det := by
  have h1 : ((1 : Fin (N + 1)) : ℕ) = 1 := by simp; omega
  refine hendersonMat_pool_triangle_det_ne_zero hN _ ℓ w p hℓ ?_ hp hp1 hw
  simp only [Matrix.of_apply, h1, Fin.val_zero, sub_self, Int.natAbs_zero, pow_zero, one_mul]
  norm_num
  exact hg

end Forms

/-! ### The plug-in `Z*` with the pooled table -/

section PlugIn

variable {J T n B : Type*} [DecidableEq J] [DecidableEq T] [Fintype J] [Fintype T]
  [Fintype n] [DecidableEq n] [Fintype B] (M : Factor J T) (c : n → J × T)
  (Γ₀ : Matrix T T ℝ) (Q : Fin 4 → Matrix (J × T) (J × T) ℝ)

/-- The fitted pooled table: `poolBasis` at Henderson III's estimates from the data `X`. -/
noncomputable def poolTableHat (X : J × T → ℝ) : J × T → J × T → ℝ :=
  Model.linTable (poolBasis Γ₀ M.load M.w) (Model.henderson Q (poolBasis Γ₀ M.load M.w) X)

/-- The plug-in `Var R` from the pooled fit. -/
noncomputable def seenVarHatPool (j₀ : J) (X : J × T → ℝ) : ℝ :=
  ∑ pq : n × n, seen c j₀ pq.1 * seen c j₀ pq.2 * M.poolTableHat Γ₀ Q X (c pq.1) (c pq.2)

/-- The plug-in `Cov(V, R)` from the pooled fit, on observed and future cells. -/
noncomputable def seenCovHatPool (j₀ : J) (b : T → ℝ) (X : J × T → ℝ) : ℝ :=
  ∑ pt : n × T, seen c j₀ pt.1 * b pt.2 * M.poolTableHat Γ₀ Q X (c pt.1) (j₀, pt.2)

/-- **The pooled plug-in best CL weight**. -/
noncomputable def benktanderZHatPool (j₀ : J) (b : T → ℝ) (p : ℝ) (X : J × T → ℝ) : ℝ :=
  p * M.seenCovHatPool c Γ₀ Q j₀ b X / ((1 - p) * M.seenVarHatPool c Γ₀ Q j₀ X)

/-- **A pooled plug-in `Z*`** (Finding 78): as `benktander_bestZ_plugIn`, with the pooled table
(`Γ = γΓ₀`, `C = c·I`, common `s²`, loadings given): for invariant forms with a nonsingular
pooled system, `seenCovHatPool` and `seenVarHatPool` are unbiased for `Cov(V, R)` and `Var R`,
for every fixed effect, and `Z*` is their ratio times `p/(1 - p)`. -/
theorem benktander_bestZ_plugIn_pool {γ a s : ℝ} (hΓ : M.Γ = γ • Γ₀)
    (hC : M.C = a • (1 : Matrix J J ℝ)) (hs : ∀ j, M.s2 j = s) {D : Matrix (J × T) B ℝ}
    (hQ : ∀ k, Q k * D = 0) (hH : IsUnit (Model.hendersonMat Q (poolBasis Γ₀ M.load M.w)).det)
    (hc : Function.Injective c) {j₀ : J} (hrow : ∃ i, (c i).1 = j₀) (b : T → ℝ) {p : ℝ}
    (hp : p ≠ 0) (hp1 : p ≠ 1) :
    Core.UnbiasedMean (M.covG 0) D (M.seenCovHatPool c Γ₀ Q j₀ b)
        (seen c j₀ ⬝ᵥ M.ellL c (fun j _ => M.load j) j₀ b)
      ∧ Core.UnbiasedMean (M.covG 0) D (M.seenVarHatPool c Γ₀ Q j₀)
        (seen c j₀ ⬝ᵥ (M.KL c (fun j _ => M.load j) *ᵥ seen c j₀))
      ∧ (Benktander.moments p (seen c j₀ ⬝ᵥ (M.KL c (fun j _ => M.load j) *ᵥ seen c j₀))
          (seen c j₀ ⬝ᵥ M.ellL c (fun j _ => M.load j) j₀ b)
          (M.varL (fun j _ => M.load j) j₀ b)).bestZ
        = p * (seen c j₀ ⬝ᵥ M.ellL c (fun j _ => M.load j) j₀ b)
          / ((1 - p) * (seen c j₀ ⬝ᵥ (M.KL c (fun j _ => M.load j) *ᵥ seen c j₀))) := by
  have hT := M.covG_zero_eq_pool hΓ hC hs
  refine ⟨?_, ?_, M.benktander_bestZ (fun j _ => M.load j) hc hrow b hp hp1⟩
  · rw [hT]
    refine (Model.henderson_plugIn_unbiased hQ hH _ (fun pt : n × T => seen c j₀ pt.1 * b pt.2)
      (fun pt => c pt.1) (fun pt => (j₀, pt.2))).congr (fun X => rfl) ?_
    rw [seen_ellL_eq, ← hT]
    simp only [covG_zero_apply, obsCov_eq_obsCovL]
  · rw [hT]
    refine (Model.henderson_plugIn_unbiased hQ hH _
      (fun pq : n × n => seen c j₀ pq.1 * seen c j₀ pq.2)
      (fun pq => c pq.1) (fun pq => c pq.2)).congr (fun X => rfl) ?_
    rw [seen_KL_seen_eq, ← hT]
    simp only [covG_zero_apply, obsCov_eq_obsCovL]

omit [DecidableEq n] in
/-- **The pooled plug-in reads only the observed cells** if every form vanishes outside them. -/
theorem benktanderZHatPool_eq_of_support
    (hQ : ∀ k x y, ¬ ((∃ i, c i = x) ∧ ∃ i, c i = y) → Q k x y = 0) (j₀ : J) (b : T → ℝ)
    (p : ℝ) {X X' : J × T → ℝ} (hX : ∀ i, X (c i) = X' (c i)) :
    M.benktanderZHatPool c Γ₀ Q j₀ b p X = M.benktanderZHatPool c Γ₀ Q j₀ b p X' := by
  have h : Model.henderson Q (poolBasis Γ₀ M.load M.w) X
      = Model.henderson Q (poolBasis Γ₀ M.load M.w) X' :=
    Model.henderson_eq_of_support hQ fun x ⟨i, hi⟩ => hi ▸ hX i
  simp only [benktanderZHatPool, seenCovHatPool, seenVarHatPool, poolTableHat, h]

/-- **The pooled plug-in reads no level** (Finding 80, T1): with forms invariant on both sides
(`QₖD = 0`, `DᵀQₖ = 0`, e.g. MINQUE's), `Ẑ` is the same at `X + Dβ` as at `X`, for every noise law.
Finding 78's rank-one forms have `QD = 0` only, and their `Ẑ` does depend on the level. -/
theorem benktanderZHatPool_add_mulVec {B : Type*} [Fintype B] {D : Matrix (J × T) B ℝ}
    (h1 : ∀ k, Q k * D = 0) (h2 : ∀ k, Dᵀ * Q k = 0) (j₀ : J) (b : T → ℝ) (p : ℝ)
    (X : J × T → ℝ) (β : B → ℝ) :
    M.benktanderZHatPool c Γ₀ Q j₀ b p (X + D *ᵥ β) = M.benktanderZHatPool c Γ₀ Q j₀ b p X := by
  simp only [benktanderZHatPool, seenCovHatPool, seenVarHatPool, poolTableHat,
    Model.henderson_add_mulVec h1 h2]


end PlugIn

/-- **A plug-in `Z*` on a paid triangle** (Finding 78): years and lags `0, …, N`, `N ≥ 2`, the
pooled factor model (`Γ = γΓ₀`, `C = c·I`, common `s²`, loadings given) with means `μⱼpatₜ` and
the forms `triForms`. Under the conditions of `hendersonMat_pool_triangle_det_ne_zero` on the
model's loadings and volumes, `seenCovHatPool` and `seenVarHatPool` are unbiased for
`Cov(V, R)` and `Var R` whatever the levels `μⱼ`, `Z*` is `p/(1 - p)` times their ratio, and
the estimate is a function of the triangle `j + t ≤ N` alone. -/
theorem benktander_bestZ_plugIn_pool_triangle {N : ℕ} (hN : 2 ≤ N) {n : Type*} [Fintype n]
    [DecidableEq n] (M : Factor (Fin (N + 1)) (Fin (N + 1))) (c : n → Fin (N + 1) × Fin (N + 1))
    (Γ₀ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) {γ a s : ℝ} (hΓ : M.Γ = γ • Γ₀)
    (hC : M.C = a • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)) (hs : ∀ j, M.s2 j = s)
    (pat : Fin (N + 1) → ℝ) (hℓ : M.load ⟨N - 1, by omega⟩ * M.load (Fin.last N) ≠ 0)
    (hg : Γ₀ 0 0 * pat 1 ≠ Γ₀ 0 1 * pat 0) (hpat : pat 1 ≠ pat 0) (hpat1 : pat 1 ≠ 0)
    (hw : M.w 0 0 ≠ M.w ⟨N - 1, by omega⟩ 0)
    (hobs : ∀ x : Fin (N + 1) × Fin (N + 1), x.1.val + x.2.val ≤ N ↔ ∃ i, c i = x)
    (hc : Function.Injective c) {j₀ : Fin (N + 1)} (hrow : ∃ i, (c i).1 = j₀)
    (b : Fin (N + 1) → ℝ) {p : ℝ} (hp : p ≠ 0) (hp1 : p ≠ 1) :
    (Core.UnbiasedMean (M.covG 0) (levelPattern pat) (M.seenCovHatPool c Γ₀ (triForms N pat) j₀ b)
        (seen c j₀ ⬝ᵥ M.ellL c (fun j _ => M.load j) j₀ b)
      ∧ Core.UnbiasedMean (M.covG 0) (levelPattern pat)
        (M.seenVarHatPool c Γ₀ (triForms N pat) j₀)
        (seen c j₀ ⬝ᵥ (M.KL c (fun j _ => M.load j) *ᵥ seen c j₀))
      ∧ (Benktander.moments p (seen c j₀ ⬝ᵥ (M.KL c (fun j _ => M.load j) *ᵥ seen c j₀))
          (seen c j₀ ⬝ᵥ M.ellL c (fun j _ => M.load j) j₀ b)
          (M.varL (fun j _ => M.load j) j₀ b)).bestZ
        = p * (seen c j₀ ⬝ᵥ M.ellL c (fun j _ => M.load j) j₀ b)
          / ((1 - p) * (seen c j₀ ⬝ᵥ (M.KL c (fun j _ => M.load j) *ᵥ seen c j₀))))
      ∧ ∀ X X' : Fin (N + 1) × Fin (N + 1) → ℝ, (∀ i, X (c i) = X' (c i)) →
        M.benktanderZHatPool c Γ₀ (triForms N pat) j₀ b p X
          = M.benktanderZHatPool c Γ₀ (triForms N pat) j₀ b p X' :=
  ⟨M.benktander_bestZ_plugIn_pool c Γ₀ (triForms N pat) hΓ hC hs
      (poolForms_mul_levelPattern _ _ _ _ _ _ pat)
      (hendersonMat_pool_triangle_det_ne_zero hN Γ₀ M.load M.w pat hℓ hg hpat hpat1 hw)
      hc hrow b hp hp1,
    fun _ _ hX => M.benktanderZHatPool_eq_of_support c Γ₀ (triForms N pat)
      (fun k x y h => triForms_support hN pat k x y (by rwa [hobs, hobs])) j₀ b p hX⟩

end Factor

end Credibility
