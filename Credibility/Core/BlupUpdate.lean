import Credibility.Core.Blup

/-!
# Two updates of the best predictor: a known part of the target, and one more datum

Core level [B]. Two general facts about `Core.blup`, used for the Bornhuetter–Ferguson form of a
year's ultimate (`UltimatesPricing.blup_trueRatio_eq_bf`, Finding 113), and true for any `K`.

**A known part of the target** (`blup_known_add`, `predMse_known_add`). If the target is
`Y = cᵀx + r·T + F`, with `cᵀx` a fixed combination of the data, `T` another target and `F`
uncorrelated with the data and with `T`, then `Cov(x, Y) = Kc + rℓ_T`, the mean of `Y` is
`Xᵀc + r x₀_T`, and the best predictor of `Y` is the known part plus `r` times the best predictor
of `T`: `d*_Y = c + r d*_T`. Every predictor of that form, `c + r d`, has the error
`r² · MSE_T(d) + Var F`: whatever is lost on `T` is lost on `Y`, scaled by `r²`.

**One more datum** (`blup_eq_update`, `predMse_blup_update`, `predMse_sub_blup_update`). Let the
target be the signal of datum `u`: `ℓ = Ke_u - δe_u` (the datum is the target plus its own noise
of variance `δ`, uncorrelated with everything else) with the datum's mean, `Xᵀe_u = x₀`, and
`v = ℓ_u`. Let `a` be the best predictor from the other data: `a_u = 0`, `Xᵀa = x₀`, and the
first-order condition holds off `u` (`Ka - ℓ = Xc + αe_u`). With `V` the error of `a`, the best
predictor from all the data is the credibility update

  `d* = a + Z (e_u - a)`,  `Z = V / (V + δ)`,

with error `Vδ/(V + δ)`, and `a` loses `V²/(V + δ)` against it. In words: the other data give a
prior `m = aᵀx` of error `V`; the datum's own estimate gets the credibility factor `V/(V + δ)`.
This holds for any `K ≻ 0` (any correlation between the datum's signal and the other data).
Second moments are given numbers; nothing distributional.
-/

open Matrix

namespace Credibility
namespace Core

variable {n q : Type*} [Fintype n] [Fintype q] [DecidableEq n] [DecidableEq q]

/-- The best weights for the target `Kc` with mean `Xᵀc` (the target `cᵀx` itself) are `c`. -/
theorem blup_mulVec_self {K : Matrix n n ℝ} (hK : IsUnit K.det) (X : Matrix n q ℝ)
    (c : n → ℝ) : blup K X (K *ᵥ c) (Xᵀ *ᵥ c) = c := by
  have h : K⁻¹ *ᵥ (K *ᵥ c) = c := by
    rw [mulVec_mulVec, nonsing_inv_mul _ hK, one_mulVec]
  rw [blup, h, sub_self, mulVec_zero, mulVec_zero, add_zero, h]

/-- **A known part of the target**: if `Y = cᵀx + r·T + F` (so `Cov(x, Y) = Kc + rℓ`, mean
`Xᵀc + r x₀`), the best predictor of `Y` is `c + r d*_T`. Only `K` invertible is needed. -/
theorem blup_known_add {K : Matrix n n ℝ} (hK : IsUnit K.det) (X : Matrix n q ℝ) (c : n → ℝ)
    (r : ℝ) (ℓ : n → ℝ) (x₀ : q → ℝ) :
    blup K X (K *ᵥ c + r • ℓ) (Xᵀ *ᵥ c + r • x₀) = c + r • blup K X ℓ x₀ := by
  rw [add_comm (K *ᵥ c), add_comm (Xᵀ *ᵥ c), blup_smul_add, blup_mulVec_self hK, add_comm]

omit [DecidableEq n] in
/-- `xᵀKy = yᵀKx` for symmetric `K`. -/
lemma dotProduct_mulVec_comm {K : Matrix n n ℝ} (hK : K.IsHermitian) (x y : n → ℝ) :
    x ⬝ᵥ (K *ᵥ y) = y ⬝ᵥ (K *ᵥ x) := by
  have hsymm : Kᵀ = K := by rw [← conjTranspose_eq_transpose_of_trivial]; exact hK
  rw [dotProduct_mulVec, ← hsymm, vecMul_transpose, hsymm, dotProduct_comm]

omit [DecidableEq n] in
/-- **…and its error**: with `Var Y = cᵀKc + 2r cᵀℓ + r² Var T + Var F`, every predictor
`c + r d` of `Y` has the error `r² · MSE_T(d) + Var F`. -/
theorem predMse_known_add {K : Matrix n n ℝ} (hK : K.IsHermitian) (c : n → ℝ) (r : ℝ)
    (ℓ : n → ℝ) (v vF : ℝ) (d : n → ℝ) :
    predMse K (K *ᵥ c + r • ℓ) (c ⬝ᵥ (K *ᵥ c) + 2 * r * (c ⬝ᵥ ℓ) + r ^ 2 * v + vF)
        (c + r • d) = r ^ 2 * predMse K ℓ v d + vF := by
  have hs := dotProduct_mulVec_comm hK c d
  simp only [predMse, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul] at hs ⊢
  linear_combination r * hs

section Update

variable {K : Matrix n n ℝ} {X : Matrix n q ℝ} {ℓ : n → ℝ} {x₀ : q → ℝ} {v δ : ℝ} {u : n}
  {a : n → ℝ} {c : q → ℝ} {α : ℝ}

omit [DecidableEq q] in
/-- The multiplier of the leave-one-out condition at `u` is minus the leave-one-out error:
`α = -V`. -/
lemma update_alpha (hK : K.IsHermitian) (hℓ : K *ᵥ Pi.single u 1 = ℓ + δ • Pi.single u 1)
    (hx : Xᵀ *ᵥ Pi.single u 1 = x₀) (hv : v = ℓ u) (ha0 : a u = 0) (hax : Xᵀ *ᵥ a = x₀)
    (hnorm : K *ᵥ a - ℓ = X *ᵥ c + α • Pi.single u 1) :
    α = -predMse K ℓ v a := by
  have hKa : K *ᵥ a = ℓ + X *ᵥ c + α • Pi.single u 1 := by rw [add_assoc, ← hnorm]; abel
  -- `(Ka)_u` two ways
  have h1 : Pi.single u 1 ⬝ᵥ (K *ᵥ a) = a ⬝ᵥ ℓ := by
    rw [dotProduct_mulVec_comm hK, hℓ, dotProduct_add, dotProduct_smul, dotProduct_single, ha0,
      dotProduct_comm]; simp
  have h2 : Pi.single u 1 ⬝ᵥ (X *ᵥ c) = x₀ ⬝ᵥ c := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hx]
  have h3 : a ⬝ᵥ (X *ᵥ c) = x₀ ⬝ᵥ c := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hax]
  rw [hKa] at h1
  simp only [dotProduct_add, dotProduct_smul, single_dotProduct, dotProduct_single, one_mul,
    mul_one, smul_eq_mul, h2] at h1
  simp only [predMse, hKa, dotProduct_add, dotProduct_smul, dotProduct_single, ha0, h3,
    smul_eq_mul, mul_one, mul_zero, add_zero]
  simp only [Pi.single_eq_same, mul_one] at h1
  rw [hv]; linarith

omit [DecidableEq q] in
/-- `Var(x_u - aᵀx) = V + δ`: the datum against the prior from the other data. -/
lemma update_gap (hK : K.IsHermitian) (hℓ : K *ᵥ Pi.single u 1 = ℓ + δ • Pi.single u 1)
    (hx : Xᵀ *ᵥ Pi.single u 1 = x₀) (hv : v = ℓ u) (ha0 : a u = 0) (hax : Xᵀ *ᵥ a = x₀)
    (hnorm : K *ᵥ a - ℓ = X *ᵥ c + α • Pi.single u 1) :
    (Pi.single u 1 - a) ⬝ᵥ (K *ᵥ (Pi.single u 1 - a)) = predMse K ℓ v a + δ := by
  have hα := update_alpha hK hℓ hx hv ha0 hax hnorm
  have hKa : K *ᵥ a = ℓ + X *ᵥ c + α • Pi.single u 1 := by rw [add_assoc, ← hnorm]; abel
  have h2 : Pi.single u 1 ⬝ᵥ (X *ᵥ c) = x₀ ⬝ᵥ c := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hx]
  have h3 : a ⬝ᵥ (X *ᵥ c) = x₀ ⬝ᵥ c := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hax]
  have hs := dotProduct_mulVec_comm hK (Pi.single u 1) a
  have hV : predMse K ℓ v a = a ⬝ᵥ (K *ᵥ a) - 2 * (a ⬝ᵥ ℓ) + v := rfl
  have hKe : Pi.single u 1 ⬝ᵥ (K *ᵥ Pi.single u 1) = ℓ u + δ := by
    rw [hℓ]; simp
  have hea : Pi.single u 1 ⬝ᵥ (K *ᵥ a) = ℓ u + x₀ ⬝ᵥ c + α := by
    rw [hKa]; simp [dotProduct_add, h2]
  have haa : a ⬝ᵥ (K *ᵥ a) = a ⬝ᵥ ℓ + x₀ ⬝ᵥ c := by
    rw [hKa]; simp [dotProduct_add, h3, ha0]
  simp only [mulVec_sub, dotProduct_sub, sub_dotProduct]
  rw [hKe, hea, haa, ← hs, hea]
  rw [hV, haa] at hα ⊢
  rw [hv]; linarith

/-- **One more datum: the credibility update.** If `a` is the best predictor of datum `u`'s
signal from the other data (`a_u = 0`, unbiased, first-order condition off `u`) with error `V`,
and the datum is the signal plus its own noise of variance `δ` (`Ke_u = ℓ + δe_u`, `v = ℓ_u`),
then the best predictor from all the data is `a + Z(e_u - a)` with `Z = V/(V + δ)`. -/
theorem blup_eq_update (hK : K.PosDef) (hX : Function.Injective X.mulVec)
    (hℓ : K *ᵥ Pi.single u 1 = ℓ + δ • Pi.single u 1) (hx : Xᵀ *ᵥ Pi.single u 1 = x₀)
    (hv : v = ℓ u) (ha0 : a u = 0) (hax : Xᵀ *ᵥ a = x₀)
    (hnorm : K *ᵥ a - ℓ = X *ᵥ c + α • Pi.single u 1) :
    blup K X ℓ x₀ = a + (predMse K ℓ v a / (predMse K ℓ v a + δ)) • (Pi.single u 1 - a) := by
  have hα := update_alpha hK.isHermitian hℓ hx hv ha0 hax hnorm
  have hS := update_gap hK.isHermitian hℓ hx hv ha0 hax hnorm
  set V := predMse K ℓ v a
  have hne : Pi.single u 1 - a ≠ 0 := fun h => by
    have := congrFun h u; simp [ha0] at this
  have hpos : 0 < V + δ := by
    have := hK.dotProduct_mulVec_pos hne; simp only [star_trivial] at this; linarith
  set Z := V / (V + δ)
  have hZ : Z * (V + δ) = V := div_mul_cancel₀ V hpos.ne'
  have hKa : K *ᵥ a = ℓ + X *ᵥ c + α • Pi.single u 1 := by rw [add_assoc, ← hnorm]; abel
  symm
  refine eq_blup_of_normal hK hX ℓ x₀ (c := (1 - Z) • c) ?_ ?_
  · funext i
    have hKa_i := congrFun hKa i
    have hℓ_i := congrFun hℓ i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hKa_i hℓ_i
    simp only [mulVec_add, mulVec_smul, mulVec_sub, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [hKa_i, hℓ_i, hα]
    linear_combination ((Pi.single u (1 : ℝ) : n → ℝ) i) * hZ
  · rw [mulVec_add, mulVec_smul, mulVec_sub, hx, hax, sub_self, smul_zero, add_zero]

/-- **…its error is `Vδ/(V + δ)`**, and the prior from the other data loses `V²/(V + δ)`. -/
theorem predMse_sub_blup_update (hK : K.PosDef) (hX : Function.Injective X.mulVec)
    (hℓ : K *ᵥ Pi.single u 1 = ℓ + δ • Pi.single u 1) (hx : Xᵀ *ᵥ Pi.single u 1 = x₀)
    (hv : v = ℓ u) (ha0 : a u = 0) (hax : Xᵀ *ᵥ a = x₀)
    (hnorm : K *ᵥ a - ℓ = X *ᵥ c + α • Pi.single u 1) :
    predMse K ℓ v a - predMse K ℓ v (blup K X ℓ x₀)
      = predMse K ℓ v a ^ 2 / (predMse K ℓ v a + δ) := by
  have hS := update_gap hK.isHermitian hℓ hx hv ha0 hax hnorm
  have hupd := blup_eq_update hK hX hℓ hx hv ha0 hax hnorm
  set V := predMse K ℓ v a
  have hne : Pi.single u 1 - a ≠ 0 := fun h => by
    have := congrFun h u; simp [ha0] at this
  have hpos : 0 < V + δ := by
    have := hK.dotProduct_mulVec_pos hne; simp only [star_trivial] at this; linarith
  have hP := predMse_eq_blup_add hK hX ℓ v x₀ hax
  have hd : a - blup K X ℓ x₀ = -((V / (V + δ)) • (Pi.single u 1 - a)) := by
    rw [hupd]; abel
  rw [hd, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, mulVec_smul, dotProduct_smul,
    smul_dotProduct, hS, smul_eq_mul, smul_eq_mul] at hP
  change V = _ at hP
  have e : V / (V + δ) * (V / (V + δ) * (V + δ)) = V ^ 2 / (V + δ) := by
    field_simp
  linarith

theorem predMse_blup_update (hK : K.PosDef) (hX : Function.Injective X.mulVec)
    (hℓ : K *ᵥ Pi.single u 1 = ℓ + δ • Pi.single u 1) (hx : Xᵀ *ᵥ Pi.single u 1 = x₀)
    (hv : v = ℓ u) (ha0 : a u = 0) (hax : Xᵀ *ᵥ a = x₀)
    (hnorm : K *ᵥ a - ℓ = X *ᵥ c + α • Pi.single u 1) :
    predMse K ℓ v (blup K X ℓ x₀)
      = predMse K ℓ v a * δ / (predMse K ℓ v a + δ) := by
  have h := predMse_sub_blup_update hK hX hℓ hx hv ha0 hax hnorm
  have hS := update_gap hK.isHermitian hℓ hx hv ha0 hax hnorm
  set V := predMse K ℓ v a
  have hne : Pi.single u 1 - a ≠ 0 := fun h => by
    have := congrFun h u; simp [ha0] at this
  have hpos : 0 < V + δ := by
    have := hK.dotProduct_mulVec_pos hne; simp only [star_trivial] at this; linarith
  have : predMse K ℓ v (blup K X ℓ x₀) = V - V ^ 2 / (V + δ) := by linarith
  rw [this]; field_simp; ring

end Update

end Core
end Credibility
