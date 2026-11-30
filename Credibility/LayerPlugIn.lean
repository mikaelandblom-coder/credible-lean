import Credibility.Layers
import Credibility.BlupPrice

/-!
# The price of fitting the layer moments: matrix blend against split (first order)

`Layers.lean` ranks the layer blends with known `Λ`, `S`: the matrix blend `Z* = Λ(Λ + S)⁻¹` is
never worse than split (one `z_ℓ` per layer). With fitted moments (`LayerEstimation`) each blend
pays for its estimation error, and the matrix blend fits more: every off-diagonal entry. S93 found
it no better than split when `Λ̂` is near diagonal. This file prices that, as `BlupPrice` does for
the BLUP against the blend, at the level of given moments.

* `bestZ_layer`: `Z* = Λ(Λ + S)⁻¹`.
* `bestZ_sub_eq` (exact): fitted `Λ'`, `S'` give
  `Z*' − Z* = ((I − Z*)(Λ' − Λ) − Z*(S' − S))(Λ' + S')⁻¹`.
* `excess_eq`: a fixed `Z` loses `vᵀ(Λ + S)v`, `v = (Z − Z*)ᵀa`, on the premium `aᵀμⱼ`.
* `tendsto_plugInPrice`: along `Λ + tΔΛ`, `S + tΔS` the loss divided by `t²` tends to
  `plugInPrice = vᵀ(Λ + S)v` with `v = Dᵀa`, `D = ((I − Z*)ΔΛ − Z*ΔS)(Λ + S)⁻¹` (`dBestZ`).
* Diagonal truth (`Λ = diag λ`, `S = diag s`; then `Z*` is the split, `Layers.bestZ_diagonal`):
  `dBestZ_diagonal` gives `Dᵢₖ = ((1 − zᵢ)ΔΛᵢₖ − zᵢΔSᵢₖ)/gₖ`, `gₖ = λₖ + sₖ`; the split fits only
  the diagonals, and its direction is the diagonal of `D` (`dBestZ_split`). So
  `plugInPrice = Σₖ gₖ(Σᵢ aᵢDᵢₖ)²` (`plugInPrice_diagonal`) and the split pays `Σₖ gₖ(aₖDₖₖ)²`.
* `splitPrice_le_single`: for the premium of one layer the matrix blend's first-order price is at
  least the split's, for every estimation error (pathwise, so in every world).
* `matrixPrice_sub_splitPrice`: in general the difference is
  `Σₖ gₖ(oₖ² + 2aₖDₖₖoₖ)`, `oₖ = Σ_{i≠k} aᵢDᵢₖ`: the price of the fitted zeros `oₖ²` plus a cross
  term between the errors of the diagonal and the off-diagonal fits.
* `matrixPrice_lt_splitPrice_example`: for the total the cross term can win: two layers,
  `λ = s = 1`, `ΔΛ = [[1, −1], [−1, 1]]`, `ΔS = 0`: matrix `0`, split `1/4`.

So in expectation the matrix blend pays more than split at a diagonal truth unless the diagonal and
off-diagonal estimation errors are correlated (`E[DₖₖDᵢₖ] < 0` enough). For layer slices of the
same claims they are dependent in every world (a large claim fills several layers, Finding 53), so
the sign is a matter of fourth moments, not settled here.
-/

open Matrix Filter Topology Finset

namespace Credibility.Layers

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- `Z* = Λᵀ(Λ + S)⁻¹` for the layer moments. -/
lemma bestZ_layer (Λ S : Matrix P P ℝ) : (layerMoments Λ S).bestZ = Λᵀ * (Λ + S)⁻¹ := by
  simp [VecBlendMoments.bestZ, VecBlendMoments.cross, VecBlendMoments.gap, layerMoments]

omit [Fintype P] [DecidableEq P] in
lemma gap_layer (Λ S : Matrix P P ℝ) : (layerMoments Λ S).gap = Λ + S := by
  simp [VecBlendMoments.gap, layerMoments]

/-- **The fitted matrix blend's weight error, exactly.** For symmetric `Λ` and invertible
`Λ + S`, `Λ' + S'`: `Z*(Λ', S') − Z*(Λ, S) = ((I − Z*)(Λ' − Λ) − Z*(S' − S))(Λ' + S')⁻¹`. -/
theorem bestZ_sub_eq {Λ S Λ' S' : Matrix P P ℝ} (hΛ : Λᵀ = Λ) (hΛ' : Λ'ᵀ = Λ')
    (hG : IsUnit (Λ + S).det) (hG' : IsUnit (Λ' + S').det) :
    (layerMoments Λ' S').bestZ - (layerMoments Λ S).bestZ
      = ((1 - (layerMoments Λ S).bestZ) * (Λ' - Λ) - (layerMoments Λ S).bestZ * (S' - S))
          * (Λ' + S')⁻¹ := by
  rw [bestZ_layer, bestZ_layer, hΛ, hΛ']
  set Z := Λ * (Λ + S)⁻¹
  have h : Z * Λ + Z * S = Λ := by
    rw [← Matrix.mul_add, Matrix.mul_assoc, nonsing_inv_mul _ hG, Matrix.mul_one]
  have e : (1 - Z) * (Λ' - Λ) - Z * (S' - S) - (Λ' - Z * (Λ' + S')) = Z * Λ + Z * S - Λ := by
    noncomm_ring
  rw [h, sub_self] at e
  rw [sub_eq_zero.mp e, Matrix.sub_mul, Matrix.mul_assoc, mul_nonsing_inv _ hG', Matrix.mul_one]

/-- **What a fixed `Z` loses against `Z*`** on the premium `aᵀμⱼ`: `vᵀ(Λ + S)v`,
`v = (Z − Z*)ᵀa`. -/
theorem excess_eq {Λ S : Matrix P P ℝ} (hΛ : Λᵀ = Λ) (hS : Sᵀ = S) (hG : IsUnit (Λ + S).det)
    (Z : Matrix P P ℝ) (a : P → ℝ) :
    a ⬝ᵥ ((layerMoments Λ S).errVar Z *ᵥ a) - a ⬝ᵥ ((layerMoments Λ S).errVar
        (layerMoments Λ S).bestZ *ᵥ a)
      = ((Z - (layerMoments Λ S).bestZ)ᵀ *ᵥ a) ⬝ᵥ
          ((Λ + S) *ᵥ ((Z - (layerMoments Λ S).bestZ)ᵀ *ᵥ a)) := by
  have hsym : (Λ + S)ᵀ = Λ + S := by rw [transpose_add, hΛ, hS]
  have hg : IsUnit (layerMoments Λ S).gap.det := by rwa [gap_layer]
  rw [(layerMoments Λ S).errVar_eq hsym (by simp [layerMoments]) hg Z, gap_layer, add_mulVec, dotProduct_add,
    add_sub_cancel_left, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]

/-- The first-order direction of `Z*` when `Λ`, `S` move by `ΔΛ`, `ΔS`:
`D = ((I − Z*)ΔΛ − Z*ΔS)(Λ + S)⁻¹`. -/
noncomputable def dBestZ (Λ S ΔΛ ΔS : Matrix P P ℝ) : Matrix P P ℝ :=
  ((1 - (layerMoments Λ S).bestZ) * ΔΛ - (layerMoments Λ S).bestZ * ΔS) * (Λ + S)⁻¹

/-- **The first-order price** of the fitted matrix blend for the premium `aᵀμⱼ`:
`vᵀ(Λ + S)v` with `v = Dᵀa`. -/
noncomputable def plugInPrice (Λ S ΔΛ ΔS : Matrix P P ℝ) (a : P → ℝ) : ℝ :=
  ((dBestZ Λ S ΔΛ ΔS)ᵀ *ᵥ a) ⬝ᵥ ((Λ + S) *ᵥ ((dBestZ Λ S ΔΛ ΔS)ᵀ *ᵥ a))

/-- **The price at first order.** Along `Λ + tΔΛ`, `S + tΔS` (symmetric, `Λ + S` positive
definite, `Λ + S + t(ΔΛ + ΔS)` eventually invertible), the extra MSE of the fitted `Z*` for
`aᵀμⱼ`, divided by `t²`, tends to `plugInPrice`. -/
theorem tendsto_plugInPrice {Λ S ΔΛ ΔS : Matrix P P ℝ} (hΛ : Λᵀ = Λ) (hS : Sᵀ = S)
    (hΔΛ : ΔΛᵀ = ΔΛ) (hG : (Λ + S).PosDef)
    (hGt : ∀ᶠ t in 𝓝 (0 : ℝ), IsUnit ((Λ + t • ΔΛ) + (S + t • ΔS)).det) (a : P → ℝ) :
    Tendsto (fun t : ℝ => (a ⬝ᵥ ((layerMoments Λ S).errVar
          (layerMoments (Λ + t • ΔΛ) (S + t • ΔS)).bestZ *ᵥ a)
        - a ⬝ᵥ ((layerMoments Λ S).errVar (layerMoments Λ S).bestZ *ᵥ a)) / t ^ 2)
      (𝓝[≠] 0) (𝓝 (plugInPrice Λ S ΔΛ ΔS a)) := by
  have hGu : IsUnit (Λ + S).det := (Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit
  set Z := (layerMoments Λ S).bestZ
  set R := (1 - Z) * ΔΛ - Z * ΔS
  have hi := Core.continuousAt_inv_line hG (ΔΛ + ΔS)
  have hw : Tendsto (fun t : ℝ => (R * ((Λ + S) + t • (ΔΛ + ΔS))⁻¹)ᵀ *ᵥ a) (𝓝[≠] 0)
      (𝓝 ((dBestZ Λ S ΔΛ ΔS)ᵀ *ᵥ a)) := by
    have hc : Continuous fun M : Matrix P P ℝ => (R * M)ᵀ *ᵥ a :=
      ((continuous_const.matrix_mul continuous_id).matrix_transpose).matrix_mulVec continuous_const
    have := (hc.continuousAt.comp hi).tendsto
    simp only [Function.comp_def, zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hq := Core.tendsto_quad (K := Λ + S) hw
  refine hq.congr' ?_
  filter_upwards [nhdsWithin_le_nhds hGt, self_mem_nhdsWithin] with t hGt' ht
  have hsym : (Λ + t • ΔΛ)ᵀ = Λ + t • ΔΛ := by
    rw [transpose_add, transpose_smul, hΛ, hΔΛ]
  rw [excess_eq hΛ hS hGu, bestZ_sub_eq hΛ hsym hGu hGt']
  have e1 : Λ + t • ΔΛ - Λ = t • ΔΛ := by abel
  have e2 : S + t • ΔS - S = t • ΔS := by abel
  have e3 : Λ + t • ΔΛ + (S + t • ΔS) = (Λ + S) + t • (ΔΛ + ΔS) := by rw [smul_add]; abel
  have e4 : (1 - Z) * (t • ΔΛ) - Z * (t • ΔS) = t • R := by
    rw [Matrix.mul_smul, Matrix.mul_smul, ← smul_sub]
  rw [e1, e2, e3, e4, Matrix.smul_mul, transpose_smul, smul_mulVec]
  exact (Core.quad_smul_div t ht _).symm

/-! ### A diagonal truth: the matrix blend against split -/

/-- At a diagonal truth, `Dᵢₖ = ((1 − zᵢ)ΔΛᵢₖ − zᵢΔSᵢₖ)/(λₖ + sₖ)`, `zᵢ = λᵢ/(λᵢ + sᵢ)`. -/
theorem dBestZ_diagonal (lam s : P → ℝ) (hpos : ∀ k, lam k + s k ≠ 0) (ΔΛ ΔS : Matrix P P ℝ)
    (i k : P) :
    dBestZ (diagonal lam) (diagonal s) ΔΛ ΔS i k
      = ((1 - lam i / (lam i + s i)) * ΔΛ i k - lam i / (lam i + s i) * ΔS i k)
          / (lam k + s k) := by
  have hinv : (diagonal lam + diagonal s)⁻¹ = diagonal fun k => (lam k + s k)⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [diagonal_add, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext k; exact inv_mul_cancel₀ (hpos k)
  have hZ := bestZ_diagonal lam s hpos
  simp only [dBestZ, hZ, hinv, mul_diagonal, Matrix.sub_apply, Matrix.sub_mul, Matrix.one_mul,
    diagonal_mul]
  field_simp [hpos k]

/-- **The split's direction is the diagonal of the matrix blend's.** The split fits only the
diagonals of `Λ`, `S` (its `Z` is `Z*` of the diagonal moments, `bestZ_diagonal`). -/
theorem dBestZ_split (lam s : P → ℝ) (hpos : ∀ k, lam k + s k ≠ 0) (ΔΛ ΔS : Matrix P P ℝ) :
    dBestZ (diagonal lam) (diagonal s) (diagonal fun i => ΔΛ i i) (diagonal fun i => ΔS i i)
      = diagonal fun i => dBestZ (diagonal lam) (diagonal s) ΔΛ ΔS i i := by
  ext i k
  rw [dBestZ_diagonal lam s hpos]
  by_cases h : i = k
  · subst h; simp [dBestZ_diagonal lam s hpos]
  · simp [diagonal_apply_ne _ h]

/-- At a diagonal truth the price is `Σₖ gₖ(Σᵢ aᵢDᵢₖ)²`, `gₖ = λₖ + sₖ`. -/
theorem plugInPrice_diagonal (lam s : P → ℝ) (ΔΛ ΔS : Matrix P P ℝ) (a : P → ℝ) :
    plugInPrice (diagonal lam) (diagonal s) ΔΛ ΔS a
      = ∑ k, (lam k + s k) * (∑ i, a i * dBestZ (diagonal lam) (diagonal s) ΔΛ ΔS i k) ^ 2 := by
  simp only [plugInPrice, diagonal_add]
  simp only [dotProduct, mulVec_diagonal]
  simp only [mulVec, dotProduct, transpose_apply]
  refine sum_congr rfl fun k _ => ?_
  simp only [mul_comm (a _)]
  ring

/-- **Matrix against split, the difference of the prices.** At a diagonal truth,
`matrix − split = Σₖ gₖ(oₖ² + 2aₖDₖₖoₖ)`, `oₖ = Σ_{i≠k} aᵢDᵢₖ`. -/
theorem matrixPrice_sub_splitPrice (lam s : P → ℝ) (hpos : ∀ k, lam k + s k ≠ 0)
    (ΔΛ ΔS : Matrix P P ℝ) (a : P → ℝ) :
    plugInPrice (diagonal lam) (diagonal s) ΔΛ ΔS a
        - plugInPrice (diagonal lam) (diagonal s) (diagonal fun i => ΔΛ i i)
            (diagonal fun i => ΔS i i) a
      = ∑ k, (lam k + s k) *
          ((∑ i ∈ univ.erase k, a i * dBestZ (diagonal lam) (diagonal s) ΔΛ ΔS i k) ^ 2
            + 2 * (a k * dBestZ (diagonal lam) (diagonal s) ΔΛ ΔS k k)
              * ∑ i ∈ univ.erase k, a i * dBestZ (diagonal lam) (diagonal s) ΔΛ ΔS i k) := by
  rw [plugInPrice_diagonal, plugInPrice_diagonal, dBestZ_split lam s hpos, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  have h1 : ∑ i, a i * (diagonal fun i => dBestZ (diagonal lam) (diagonal s) ΔΛ ΔS i i) i k
      = a k * dBestZ (diagonal lam) (diagonal s) ΔΛ ΔS k k := by
    rw [sum_eq_single k (fun b _ hb => by simp [diagonal_apply_ne _ hb]) (by simp)]
    simp
  rw [h1, ← add_sum_erase _ _ (mem_univ k)]
  ring

/-- **For one layer's premium the split is cheaper**, for every estimation error: at a diagonal
truth with `λₖ + sₖ > 0`, the matrix blend's first-order price for `μⱼₘ` is at least the split's. -/
theorem splitPrice_le_single (lam s : P → ℝ) (hpos : ∀ k, 0 < lam k + s k)
    (ΔΛ ΔS : Matrix P P ℝ) (m : P) :
    plugInPrice (diagonal lam) (diagonal s) (diagonal fun i => ΔΛ i i)
        (diagonal fun i => ΔS i i) (Pi.single m 1)
      ≤ plugInPrice (diagonal lam) (diagonal s) ΔΛ ΔS (Pi.single m 1) := by
  refine sub_nonneg.1 ?_
  rw [matrixPrice_sub_splitPrice lam s (fun k => (hpos k).ne')]
  refine sum_nonneg fun k _ => ?_
  by_cases h : k = m
  · subst h
    have : ∑ i ∈ univ.erase k, (Pi.single k 1 : P → ℝ) i
        * dBestZ (diagonal lam) (diagonal s) ΔΛ ΔS i k = 0 :=
      sum_eq_zero fun i hi => by simp [(mem_erase.1 hi).1]
    rw [this]; simp
  · have : (Pi.single m 1 : P → ℝ) k = 0 := by simp [h]
    simp only [this, mul_zero, zero_mul, add_zero]
    exact mul_nonneg (hpos k).le (sq_nonneg _)

/-- **For the total the matrix blend can be cheaper.** Two layers, `λ = s = 1`,
`ΔΛ = [[1, −1], [−1, 1]]`, `ΔS = 0`: price `0` for the matrix blend, `1/4` for split. -/
theorem matrixPrice_lt_splitPrice_example :
    plugInPrice (diagonal fun _ : Fin 2 => (1 : ℝ)) (diagonal fun _ => 1) !![1, -1; -1, 1] 0
        (fun _ => 1) = 0 ∧
      plugInPrice (diagonal fun _ : Fin 2 => (1 : ℝ)) (diagonal fun _ => 1)
        (diagonal fun i => (!![(1 : ℝ), -1; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ) i i)
        (diagonal fun i => (0 : Matrix (Fin 2) (Fin 2) ℝ) i i) (fun _ => 1) = 1 / 4 := by
  have hp : ∀ k : Fin 2, (1 : ℝ) + 1 ≠ 0 := fun _ => by norm_num
  constructor
  · rw [plugInPrice_diagonal]
    simp only [dBestZ_diagonal _ _ hp, Fin.sum_univ_two]
    norm_num
  · rw [plugInPrice_diagonal]
    simp only [dBestZ_diagonal _ _ hp, Fin.sum_univ_two]
    norm_num

end Credibility.Layers
