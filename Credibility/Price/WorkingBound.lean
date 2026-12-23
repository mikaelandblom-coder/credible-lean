import Credibility.Core.Core
import Credibility.Core.JointCov
/-!
# When a BLUP on a wrong table still beats a given rule (Finding 152) [E]

The true moments are `(K, ℓ, v)`, the working ones `(K̂, ℓ̂, v̂)`, any design `X`, any target. Suppose the
true variance of every combination `dᵀy + sθ` that is free of `β` (`Xᵀd + s x₀ = 0`) lies between `a` and
`A` times its working variance.

* `predMse_blup_working_le`: the BLUP on the working table has at most `(a + A)²/(4aA)` times the
  smallest error an unbiased linear rule can have (Kantorovich's constant; `Core.linMse_blupWeight_working_le`
  is the case of one cohort per column and one common mean).
* `predMse_blup_working_le_of_gap`: so it is no worse than *any* given rule `d`, a blend for instance,
  whose error is at least that factor times the best rule's, i.e. whose excess is at least
  `(A − a)²/(4aA)` of the best error. (For a biased `d`, `predMse` leaves out its squared bias, which only
  helps the BLUP.)

This is a sufficient condition for "BLUP or blend", not a ranking: nothing is said when the blend's excess
is smaller. The bounds must hold for *every* such combination, so one badly misjudged variance ruins
them. Needed: `X` of full column rank, `K, K̂ ≻ 0`, and a nonnegative stated error. The table is a given
number; for a fitted table the statement holds for each realized table that satisfies the bounds, if it
was fitted on data independent of `y`.
-/

open Matrix

namespace Credibility
namespace Core

variable {n q : Type*} [Fintype n] [Fintype q] [DecidableEq n] [DecidableEq q]
  {K K' : Matrix n n ℝ} {X : Matrix n q ℝ} {ℓ ℓ' : n → ℝ} {v v' a A : ℝ}

omit [DecidableEq n] in
/-- The variance of `s(dᵀy − θ) + u hᵀy`. -/
lemma joint_quad (hK : K.IsHermitian) (ℓ : n → ℝ) (v : ℝ) (d h : n → ℝ) (s u : ℝ) :
    padVec (s • d + u • h) (-s) ⬝ᵥ (jointCov K ℓ v *ᵥ padVec (s • d + u • h) (-s))
      = s ^ 2 * predMse K ℓ v d + 2 * s * u * (h ⬝ᵥ (K *ᵥ d - ℓ)) + u ^ 2 * (h ⬝ᵥ (K *ᵥ h)) := by
  have hs : d ⬝ᵥ (K *ᵥ h) = h ⬝ᵥ (K *ᵥ d) := by
    rw [dotProduct_mulVec_eq_transpose_mulVec, ← conjTranspose_eq_transpose_of_trivial, hK.eq,
      dotProduct_comm]
  have hq : ∀ (w : n → ℝ) (c : ℝ), padVec w c ⬝ᵥ (jointCov K ℓ v *ᵥ padVec w c)
      = c ^ 2 * v + 2 * c * (w ⬝ᵥ ℓ) + w ⬝ᵥ (K *ᵥ w) := by
    intro w c
    have h0 : (jointCov K ℓ v *ᵥ padVec w c) none = v * c + ℓ ⬝ᵥ w := by
      simp [mulVec, dotProduct, Fintype.sum_option, jointCov, padVec]
    have h1 : (fun i => (jointCov K ℓ v *ᵥ padVec w c) (some i)) = c • ℓ + K *ᵥ w := by
      funext i; rw [jointCov_mulVec_some]; simp [mul_comm]
    rw [padVec_dotProduct, h0, h1, dotProduct_add, dotProduct_smul, smul_eq_mul,
      dotProduct_comm ℓ w]
    ring
  rw [hq]
  simp only [predMse, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, dotProduct_sub, hs]
  ring

/-- **The BLUP on a wrong table, any design and target**: if every combination of data and target
free of `β` has between `a` and `A` times its working variance, then
`4aA·MSE(blup on the working table) ≤ (a + A)²·MSE(best rule)`. -/
theorem predMse_blup_working_le (hK : K.PosDef) (hK' : K'.PosDef)
    (hX : Function.Injective X.mulVec) (x₀ : q → ℝ) (ha : 0 ≤ a) (hA : 0 ≤ A)
    (hQ : 0 ≤ predMse K' ℓ' v' (blup K' X ℓ' x₀))
    (hlo : ∀ (d : n → ℝ) (s : ℝ), Xᵀ *ᵥ d + s • x₀ = 0 →
      a * (padVec d s ⬝ᵥ (jointCov K' ℓ' v' *ᵥ padVec d s))
        ≤ padVec d s ⬝ᵥ (jointCov K ℓ v *ᵥ padVec d s))
    (hhi : ∀ (d : n → ℝ) (s : ℝ), Xᵀ *ᵥ d + s • x₀ = 0 →
      padVec d s ⬝ᵥ (jointCov K ℓ v *ᵥ padVec d s)
        ≤ A * (padVec d s ⬝ᵥ (jointCov K' ℓ' v' *ᵥ padVec d s))) :
    4 * a * A * predMse K ℓ v (blup K' X ℓ' x₀)
      ≤ (a + A) ^ 2 * predMse K ℓ v (blup K X ℓ x₀) := by
  set e := blup K' X ℓ' x₀ with he
  set h := e - blup K X ℓ x₀ with hh
  have hXe : Xᵀ *ᵥ e = x₀ := transpose_mulVec_blup hK' hX _ _
  have hXh : Xᵀ *ᵥ h = 0 := by rw [hh, mulVec_sub, hXe, transpose_mulVec_blup hK hX, sub_self]
  have hpy := predMse_eq_blup_add hK hX ℓ v x₀ hXe
  rw [← hh] at hpy
  have hzero : ∀ c : q → ℝ, h ⬝ᵥ (X *ᵥ c) = 0 := fun c => by
    rw [dotProduct_mulVec_eq_transpose_mulVec, hXh, zero_dotProduct]
  have hB' : h ⬝ᵥ (K' *ᵥ e - ℓ') = 0 := by rw [he, mulVec_blup hK']; exact hzero _
  have hB : h ⬝ᵥ (K *ᵥ e - ℓ) = h ⬝ᵥ (K *ᵥ h) := by
    have h1 : K *ᵥ e - ℓ = K *ᵥ h + (K *ᵥ blup K X ℓ x₀ - ℓ) := by
      rw [hh, mulVec_sub]; abel
    rw [h1, dotProduct_add, mulVec_blup hK, hzero, add_zero]
  have hp : 0 ≤ h ⬝ᵥ (K *ᵥ h) := by simpa using hK.posSemidef.dotProduct_mulVec_nonneg h
  have hcon : ∀ s u : ℝ, Xᵀ *ᵥ (s • e + u • h) + (-s) • x₀ = 0 := fun s u => by
    rw [mulVec_add, mulVec_smul, mulVec_smul, hXe, hXh, smul_zero, add_zero, neg_smul,
      add_neg_cancel]
  have lo : ∀ s u : ℝ, a * (s ^ 2 * predMse K' ℓ' v' e + u ^ 2 * (h ⬝ᵥ (K' *ᵥ h)))
      ≤ s ^ 2 * predMse K ℓ v e + 2 * s * u * (h ⬝ᵥ (K *ᵥ h)) + u ^ 2 * (h ⬝ᵥ (K *ᵥ h)) := by
    intro s u
    have := hlo _ _ (hcon s u)
    rwa [joint_quad hK.isHermitian, joint_quad hK'.isHermitian, hB, hB', mul_zero, add_zero]
      at this
  have hi : ∀ s u : ℝ,
      s ^ 2 * predMse K ℓ v e + 2 * s * u * (h ⬝ᵥ (K *ᵥ h)) + u ^ 2 * (h ⬝ᵥ (K *ᵥ h))
        ≤ A * (s ^ 2 * predMse K' ℓ' v' e + u ^ 2 * (h ⬝ᵥ (K' *ᵥ h))) := by
    intro s u
    have := hhi _ _ (hcon s u)
    rwa [joint_quad hK.isHermitian, joint_quad hK'.isHermitian, hB, hB', mul_zero, add_zero]
      at this
  have hr : 0 ≤ predMse K ℓ v e := by
    have := lo 1 0
    simp only [one_pow, one_mul, mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] at this
    exact (mul_nonneg ha hQ).trans this
  have hW := wielandt_aux ha hA hp hr lo hi
  rw [hpy] at hW ⊢
  nlinarith

/-- **BLUP or a given rule**: the BLUP on a working table is no worse than the rule `d` (a blend, a
company's own formula; it need not be unbiased) whenever `d`'s error is at least `(a + A)²/(4aA)`
times the smallest an unbiased rule can have. -/
theorem predMse_blup_working_le_of_gap (hK : K.PosDef) (hK' : K'.PosDef)
    (hX : Function.Injective X.mulVec) (x₀ : q → ℝ) (ha : 0 < a) (hA : 0 < A)
    (hQ : 0 ≤ predMse K' ℓ' v' (blup K' X ℓ' x₀))
    (hlo : ∀ (d : n → ℝ) (s : ℝ), Xᵀ *ᵥ d + s • x₀ = 0 →
      a * (padVec d s ⬝ᵥ (jointCov K' ℓ' v' *ᵥ padVec d s))
        ≤ padVec d s ⬝ᵥ (jointCov K ℓ v *ᵥ padVec d s))
    (hhi : ∀ (d : n → ℝ) (s : ℝ), Xᵀ *ᵥ d + s • x₀ = 0 →
      padVec d s ⬝ᵥ (jointCov K ℓ v *ᵥ padVec d s)
        ≤ A * (padVec d s ⬝ᵥ (jointCov K' ℓ' v' *ᵥ padVec d s))) {d : n → ℝ}
    (hgap : (a + A) ^ 2 / (4 * a * A) * predMse K ℓ v (blup K X ℓ x₀) ≤ predMse K ℓ v d) :
    predMse K ℓ v (blup K' X ℓ' x₀) ≤ predMse K ℓ v d := by
  have h4 : 0 < 4 * a * A := by positivity
  refine le_trans ?_ hgap
  rw [div_mul_eq_mul_div, le_div_iff₀ h4, mul_comm]
  exact predMse_blup_working_le hK hK' hX x₀ ha.le hA.le hQ hlo hhi

end Core
end Credibility
