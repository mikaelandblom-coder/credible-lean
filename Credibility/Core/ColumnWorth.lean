import Credibility.Core.Core
import Credibility.Price.SafeFit
import Credibility.Moments.BlupMoments
/-!
# Is a tariff column worth its price? One test for every target (Finding 146) [B]

A design may or may not contain some more columns `A` (a trend, a rating factor, an index year by
year), with true coefficients `γ`. Both rules are best linear unbiased rules, credibility included, for
their design. Leaving `A` out saves the price of estimating `γ` and costs a bias.

* `predMse_blup_fromCols`: for a target, let `h = a₀ − Aᵀd₁` be what the small rule `d₁` misses of the
  columns. Keeping the columns costs exactly `hᵀ(AᵀRA)⁻¹h`, `R = residK K X`.
* `coefWeight_mul_mul_transpose`: `(AᵀRA)⁻¹` is the covariance `Var γ̂` of `γ̂ = (AᵀRA)⁻¹AᵀRy`, which is
  unbiased for `γ` (`coefWeight_mul`, `coefWeight_mul_design`: weights `1` on `A`, `0` on `X`).
* `Target.mse_drop_sub_mse_keep`: error without `A` minus error with `A` is `(hᵀγ)² − hᵀ(Var γ̂)h`.
* `Target.mse_drop_le_mse_keep_iff`: **one column: leave it out iff `γ² ≤ Var γ̂`**, the same border
  for every target that the column touches (`h ≠ 0`), whatever its volume, credibility or time.
  By the identity above, equality for one such target is equality for all.
* `forall_drop_le_iff`: several columns: leaving them out is no worse for *every* target (every value
  `a₀` of the columns) iff `γᵀ(Var γ̂)⁻¹γ ≤ 1`; for the targets of one portfolio this is sufficient.
* `integral_sq_sub_two_mul_var`: `γ̂² − 2 Var γ̂` is unbiased for `γ² − Var γ̂`, so the unbiased estimate
  of the column's worth is positive when `|γ̂|` exceeds `√2` standard errors, not two. This says nothing
  about the error of a rule that *selects* the column by that border.

For fixed effects and estimation this is Toro-Vizcarrondo & Wallace (1968); the version with random
levels, correlated noise and a predicted target needs no new idea. Any `K ≻ 0`, second moments only,
known moments: the same `K` in both rules (a refitted `τ̂²` also absorbs part of the omitted column).
-/

open Finset Matrix MeasureTheory ProbabilityTheory

namespace Credibility
namespace Core

variable {n q m : Type*} [Fintype n] [Fintype q] [Fintype m] [DecidableEq n] [DecidableEq q]
  [DecidableEq m] {K : Matrix n n ℝ} {X : Matrix n q ℝ} {A : Matrix n m ℝ}

/-- `AᵀRA`, the information on the extra columns, is positive definite. -/
theorem posDef_transpose_mul_residK_mul (hK : K.PosDef)
    (hAX : Function.Injective (fromCols A X).mulVec) (hX : Function.Injective X.mulVec) :
    (Aᵀ * residK K X * A).PosDef := by
  have hKs : Kᵀ = K := hK.isHermitian.eq
  have hq : ∀ g : m → ℝ, g ⬝ᵥ ((Aᵀ * residK K X * A) *ᵥ g)
      = (residK K X *ᵥ (A *ᵥ g)) ⬝ᵥ (K *ᵥ (residK K X *ᵥ (A *ᵥ g))) := fun g => by
    rw [residK_quad hK hX, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_comm (residK K X *ᵥ _),
      dotProduct_mulVec_eq_transpose_mulVec Aᵀ, transpose_transpose]
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun g hg => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    simp only [Matrix.transpose_mul, residK_transpose hKs, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  · rw [star_trivial, hq]
    have hne : residK K X *ᵥ (A *ᵥ g) ≠ 0 := fun h0 => hg <| by
      have hu := isUnit_det_transpose_mul_residK_mul hK hAX hX
      have h1 : (Aᵀ * residK K X * A) *ᵥ g = 0 := by
        rw [← mulVec_mulVec, ← mulVec_mulVec, h0, mulVec_zero]
      have := congrArg ((Aᵀ * residK K X * A)⁻¹ *ᵥ ·) h1
      simpa [mulVec_mulVec, nonsing_inv_mul _ hu] using this
    simpa using hK.dotProduct_mulVec_pos hne

/-- The weights of the GLS estimate of the extra columns' coefficients, `γ̂ = (AᵀRA)⁻¹AᵀRy`. -/
noncomputable def coefWeight (K : Matrix n n ℝ) (X : Matrix n q ℝ) (A : Matrix n m ℝ) :
    Matrix m n ℝ := (Aᵀ * residK K X * A)⁻¹ * (Aᵀ * residK K X)

/-- `γ̂` is unbiased: weight one on its own column, … -/
theorem coefWeight_mul (hK : K.PosDef) (hAX : Function.Injective (fromCols A X).mulVec)
    (hX : Function.Injective X.mulVec) : coefWeight K X A * A = 1 := by
  rw [coefWeight, Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_det_transpose_mul_residK_mul hK hAX hX)]

/-- … and zero on the others. -/
theorem coefWeight_mul_design (hK : K.PosDef) (hX : Function.Injective X.mulVec) :
    coefWeight K X A * X = 0 := by
  rw [coefWeight, Matrix.mul_assoc (Aᵀ * residK K X * A)⁻¹, Matrix.mul_assoc Aᵀ (residK K X) X,
    residK_mul_X X (isUnit_iff_ne_zero.2 (info_posDef hK hX).det_pos.ne'), Matrix.mul_zero,
    Matrix.mul_zero]

/-- **`Var γ̂ = (AᵀRA)⁻¹`**. -/
theorem coefWeight_mul_mul_transpose (hK : K.PosDef)
    (hAX : Function.Injective (fromCols A X).mulVec) (hX : Function.Injective X.mulVec) :
    coefWeight K X A * K * (coefWeight K X A)ᵀ = (Aᵀ * residK K X * A)⁻¹ := by
  have hKs : Kᵀ = K := hK.isHermitian.eq
  have hRs := residK_transpose hKs X
  have hRK : residK K X * K * residK K X = residK K X := by
    refine Matrix.ext_of_mulVec_single fun i => ?_
    have h1 := residK_mulVec_mulVec hK hX (transpose_mulVec_residK hK hX (Pi.single i 1))
    rw [← mulVec_mulVec, ← mulVec_mulVec, h1]
  have hu := isUnit_det_transpose_mul_residK_mul hK hAX hX
  have hGs : (Aᵀ * residK K X * A)ᵀ = Aᵀ * residK K X * A := by
    simp only [Matrix.transpose_mul, hRs, Matrix.transpose_transpose, Matrix.mul_assoc]
  have e : Aᵀ * residK K X * K * (residK K X * A) = Aᵀ * residK K X * A := by
    calc _ = Aᵀ * (residK K X * K * residK K X) * A := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hRK]
  rw [coefWeight, Matrix.transpose_mul, transpose_nonsing_inv, hGs, Matrix.transpose_mul, hRs,
    Matrix.transpose_transpose]
  calc _ = (Aᵀ * residK K X * A)⁻¹ * (Aᵀ * residK K X * K * (residK K X * A))
          * (Aᵀ * residK K X * A)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [e, nonsing_inv_mul _ hu, Matrix.one_mul]

/-- **The price of keeping extra columns**: with `h = a₀ − Aᵀd₁`, `d₁` the best rule without them, the
best rule with them has error `MSE(d₁) + hᵀ(AᵀRA)⁻¹h` (whatever the true coefficients). -/
theorem predMse_blup_fromCols (hK : K.PosDef) (hAX : Function.Injective (fromCols A X).mulVec)
    (hX : Function.Injective X.mulVec) (ℓ : n → ℝ) (v : ℝ) (a₀ : m → ℝ) (x₀ : q → ℝ) :
    predMse K ℓ v (blup K (fromCols A X) ℓ (Sum.elim a₀ x₀))
      = predMse K ℓ v (blup K X ℓ x₀)
        + (a₀ - Aᵀ *ᵥ blup K X ℓ x₀) ⬝ᵥ ((Aᵀ * residK K X * A)⁻¹ *ᵥ (a₀ - Aᵀ *ᵥ blup K X ℓ x₀)) := by
  set d := blup K X ℓ x₀ with hd
  set h := a₀ - Aᵀ *ᵥ d with hh
  set g := (Aᵀ * residK K X * A)⁻¹ *ᵥ h with hg
  have hu := isUnit_det_transpose_mul_residK_mul hK hAX hX
  have hGg : Aᵀ *ᵥ (residK K X *ᵥ (A *ᵥ g)) = h := by
    rw [mulVec_mulVec, mulVec_mulVec, hg, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have hXd : Xᵀ *ᵥ d = x₀ := transpose_mulVec_blup hK hX ℓ x₀
  have hXR := transpose_mulVec_residK hK hX (A *ᵥ g)
  have key : d + residK K X *ᵥ (A *ᵥ g) = blup K (fromCols A X) ℓ (Sum.elim a₀ x₀) := by
    have hKR := mulVec_residK hK X (A *ᵥ g)
    have hKd := mulVec_blup hK X ℓ x₀
    refine eq_blup_of_normal hK hAX ℓ _ (c := Sum.elim g
      ((Xᵀ * K⁻¹ * X)⁻¹ *ᵥ (x₀ - Xᵀ *ᵥ (K⁻¹ *ᵥ ℓ))
        - (Xᵀ * K⁻¹ * X)⁻¹ *ᵥ (Xᵀ *ᵥ (K⁻¹ *ᵥ (A *ᵥ g))))) ?_ ?_
    · rw [fromCols_mulVec_sumElim, mulVec_add, hKR, mulVec_sub, ← hKd]
      abel
    · rw [transpose_fromCols, fromRows_mulVec, mulVec_add, mulVec_add, hGg, hXR, hXd, hh]
      simp
  rw [← key, predMse_eq_add_of_normal hK.isHermitian ℓ v X
    (mulVec_blup hK X ℓ x₀) (by rw [mulVec_add, hXR, add_zero]), add_sub_cancel_left,
    residK_quad hK hX, dotProduct_mulVec_eq_transpose_mulVec A, hGg]

/-- `(hᵀγ)² ≤ hᵀG⁻¹h` for every `h` iff `γᵀGγ ≤ 1` (`G ≻ 0`). -/
theorem forall_sq_dotProduct_le_iff {G : Matrix m m ℝ} (hG : G.PosDef) (γ : m → ℝ) :
    (∀ h : m → ℝ, (h ⬝ᵥ γ) ^ 2 ≤ h ⬝ᵥ (G⁻¹ *ᵥ h)) ↔ γ ⬝ᵥ (G *ᵥ γ) ≤ 1 := by
  have hu := isUnit_iff_ne_zero.2 hG.det_pos.ne'
  constructor
  · intro H
    have h := H (G *ᵥ γ)
    rw [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec, dotProduct_comm] at h
    by_contra hc
    push Not at hc
    nlinarith
  · intro H h
    have h1 := hG.posSemidef.dotProduct_mulVec_nonneg ((h ⬝ᵥ γ) • γ - G⁻¹ *ᵥ h)
    have h2 : G *ᵥ (G⁻¹ *ᵥ h) = h := by rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
    have h3 : (G⁻¹ *ᵥ h) ⬝ᵥ (G *ᵥ γ) = γ ⬝ᵥ h := by
      rw [dotProduct_mulVec_comm_of_isHermitian hG.isHermitian, h2]
    rw [star_trivial, mulVec_sub, mulVec_smul, h2, dotProduct_sub, sub_dotProduct, sub_dotProduct,
      smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, h3,
      dotProduct_comm γ h, dotProduct_comm (G⁻¹ *ᵥ h) h] at h1
    simp only [smul_eq_mul] at h1
    nlinarith [mul_nonneg (sq_nonneg (h ⬝ᵥ γ)) (sub_nonneg.2 H)]

/-- **Several columns: leaving them out is no worse for every target iff `γᵀ(Var γ̂)⁻¹γ ≤ 1`**.
Errors without and with the columns, over all values `a₀` they can take for the target. -/
theorem forall_drop_le_iff (hK : K.PosDef) (hAX : Function.Injective (fromCols A X).mulVec)
    (hX : Function.Injective X.mulVec) (ℓ : n → ℝ) (v : ℝ) (x₀ : q → ℝ) (γ : m → ℝ) :
    (∀ a₀ : m → ℝ, predMse K ℓ v (blup K X ℓ x₀) + ((a₀ - Aᵀ *ᵥ blup K X ℓ x₀) ⬝ᵥ γ) ^ 2
        ≤ predMse K ℓ v (blup K (fromCols A X) ℓ (Sum.elim a₀ x₀)))
      ↔ γ ⬝ᵥ ((Aᵀ * residK K X * A) *ᵥ γ) ≤ 1 := by
  rw [← forall_sq_dotProduct_le_iff (posDef_transpose_mul_residK_mul hK hAX hX)]
  constructor
  · intro H h
    have := H (h + Aᵀ *ᵥ blup K X ℓ x₀)
    rw [predMse_blup_fromCols hK hAX hX, add_sub_cancel_right] at this
    linarith
  · intro H a₀
    rw [predMse_blup_fromCols hK hAX hX]
    linarith [H (a₀ - Aᵀ *ᵥ blup K X ℓ x₀)]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **What the data say about it**: for an unbiased estimate `γ̂` with variance `V`, `γ̂² − 2V` is
unbiased for `γ² − V`, the column's worth per unit of `h²`. -/
theorem integral_sq_sub_two_mul_var [IsProbabilityMeasure P] {gh : Ω → ℝ} (hg : MemLp gh 2 P) :
    P[fun ω => gh ω ^ 2 - 2 * Var[gh; P]] = P[gh] ^ 2 - Var[gh; P] := by
  have h := variance_eq_sub hg
  have e : P[gh ^ 2] = P[fun ω => gh ω ^ 2] := rfl
  rw [integral_sub hg.integrable_sq (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [e] at h
  linarith

namespace Target

variable {ℓ : n → ℝ} {v : ℝ} {x₀ : q → ℝ} {β : q → ℝ} [IsProbabilityMeasure P]

omit [DecidableEq n] [DecidableEq q] in
/-- **The error of any linear rule, biased or not**: variance plus squared bias. -/
theorem mse_portLin_bias (T : Target K ℓ v X x₀ β P) (d : n → ℝ) :
    P[fun ω => (portLin T.x d ω - T.Y ω) ^ 2]
      = predMse K ℓ v d + ((Xᵀ *ᵥ d - x₀) ⬝ᵥ β) ^ 2 := by
  have hp := T.memLp_portLin d
  have hl := T.Y_memLp
  have hD : MemLp (fun ω => portLin T.x d ω - T.Y ω) 2 P := hp.sub hl
  have hDm : P[fun ω => portLin T.x d ω - T.Y ω] = (Xᵀ *ᵥ d - x₀) ⬝ᵥ β := by
    rw [integral_sub (hp.integrable (by norm_num)) (hl.integrable (by norm_num)),
      integral_portLin, T.Y_mean, sub_dotProduct]
  have hv := variance_eq_sub hD
  rw [variance_fun_sub hp hl, variance_portLin, cov_portLin_Y, T.var_Y] at hv
  have e : P[(fun ω => portLin T.x d ω - T.Y ω) ^ 2]
      = P[fun ω => (portLin T.x d ω - T.Y ω) ^ 2] := rfl
  rw [e, hDm] at hv
  rw [predMse]
  linarith

variable {a₀ : m → ℝ} {γ : m → ℝ}

/-- **Leaving columns out against keeping them**, for any target: with `h = a₀ − Aᵀd₁`,
`MSE(without) − MSE(with) = (hᵀγ)² − hᵀ(AᵀRA)⁻¹h`. True errors, any law. -/
theorem mse_drop_sub_mse_keep
    (T : Target K ℓ v (fromCols A X) (Sum.elim a₀ x₀) (Sum.elim γ β) P) (hK : K.PosDef)
    (hAX : Function.Injective (fromCols A X).mulVec) (hX : Function.Injective X.mulVec) :
    P[fun ω => (portLin T.x (blup K X ℓ x₀) ω - T.Y ω) ^ 2]
      - P[fun ω => (portLin T.x (blup K (fromCols A X) ℓ (Sum.elim a₀ x₀)) ω - T.Y ω) ^ 2]
      = ((a₀ - Aᵀ *ᵥ blup K X ℓ x₀) ⬝ᵥ γ) ^ 2
        - (a₀ - Aᵀ *ᵥ blup K X ℓ x₀)
          ⬝ᵥ ((Aᵀ * residK K X * A)⁻¹ *ᵥ (a₀ - Aᵀ *ᵥ blup K X ℓ x₀)) := by
  rw [T.mse_portLin (transpose_mulVec_blup hK hAX ℓ _), T.mse_portLin_bias,
    predMse_blup_fromCols hK hAX hX]
  have hb : ((fromCols A X)ᵀ *ᵥ blup K X ℓ x₀ - Sum.elim a₀ x₀) ⬝ᵥ Sum.elim γ β
      = -((a₀ - Aᵀ *ᵥ blup K X ℓ x₀) ⬝ᵥ γ) := by
    rw [transpose_fromCols, fromRows_mulVec, transpose_mulVec_blup hK hX, ← Sum.elim_sub_sub,
      sub_self, sumElim_dotProduct_sumElim, zero_dotProduct, add_zero, ← neg_sub a₀,
      neg_dotProduct]
  rw [hb]
  ring

/-- **One column: leave it out iff `γ² ≤ Var γ̂`** (`Var γ̂ = 1/(AᵀRA)`), the same border for every
target the column touches (`h ≠ 0`). -/
theorem mse_drop_le_mse_keep_iff {A : Matrix n Unit ℝ} {a₀ γ : Unit → ℝ}
    (T : Target K ℓ v (fromCols A X) (Sum.elim a₀ x₀) (Sum.elim γ β) P) (hK : K.PosDef)
    (hAX : Function.Injective (fromCols A X).mulVec) (hX : Function.Injective X.mulVec)
    (hh : (a₀ - Aᵀ *ᵥ blup K X ℓ x₀) () ≠ 0) :
    P[fun ω => (portLin T.x (blup K X ℓ x₀) ω - T.Y ω) ^ 2]
      ≤ P[fun ω => (portLin T.x (blup K (fromCols A X) ℓ (Sum.elim a₀ x₀)) ω - T.Y ω) ^ 2]
      ↔ γ () ^ 2 ≤ (Aᵀ * residK K X * A)⁻¹ () () := by
  rw [← sub_nonpos, T.mse_drop_sub_mse_keep hK hAX hX]
  set h := a₀ - Aᵀ *ᵥ blup K X ℓ x₀
  have e : (h ⬝ᵥ γ) ^ 2 - h ⬝ᵥ ((Aᵀ * residK K X * A)⁻¹ *ᵥ h)
      = h () ^ 2 * (γ () ^ 2 - (Aᵀ * residK K X * A)⁻¹ () ()) := by
    simp [dotProduct, mulVec]; ring
  have hp : 0 < h () ^ 2 := by positivity
  rw [e]
  constructor
  · intro H
    exact sub_nonpos.1 (nonpos_of_mul_nonpos_right H hp)
  · intro H
    exact mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.2 H)

end Target
end Core
end Credibility
