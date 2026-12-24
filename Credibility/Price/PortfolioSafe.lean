import Credibility.Price.SafeFit
import Credibility.Price.WorkingBound
/-!
# The whole portfolio against an average fitted on the same data (Finding 161) [E]

Rates fitted on working moments `K̂ = L̂ + V̂`, the average (or tariff) estimated from the same data. Several level
variances, each misjudged in its own way. The working moments are given numbers, not fitted on the same data.

* **The portfolio** (`portLoss_ruleMat_le`; in cohorts and variances `sum_predMse_blup_le_volume_average`): the total squared
  error weighted by `V̂⁻¹` (volumes, when the noise is `σ²/wⱼ`) is never larger than that of the volume-weighted
  average, if on contrasts the true levels are at least `m` times and the true noise at most `2m` times the working ones. The
  levels may have any pattern that dominates `m` times the working one (left out: harmless; invented: not): any number of level variances, crossed or correlated, any design. Against
  own experience (`portLoss_ruleMat_le_own`): levels at most `2s` times, noise at least `s` times.
  Exact excess: `portLoss_ruleMat_sub`. Both factors two are exact: `forall_portLoss_ruleMat_le_iff`.
* When the noise has the working pattern, every other average or fitted tariff has at least the error of the
  volume-weighted one in this measure (`portLoss_average_le`).
* **One cohort**: no margin protects it in every portfolio (`exists_lt_predMse_two_levels`); in a given portfolio the exact margin can
  be computed (`forall_ratio_predMse_le_iff`), and the loss is at most `(m + M)²/(4mM) − 1` of the best rule's error
  (`predMse_blup_level_working_le`, Finding 152 read in layers).

Second moments only. The weights `V̂⁻¹` matter: with equal weights the portfolio can lose
(`Core.lt_sumMse_two_levels`, there against the tariff).
-/

open Matrix Finset
open scoped MatrixOrder ComplexOrder

namespace Credibility
namespace Core

variable {n q : Type*} [Fintype n] [Fintype q] [DecidableEq n] [DecidableEq q]
  {L V L' V' S : Matrix n n ℝ} {X : Matrix n q ℝ}

/-! ### The portfolio's error in units of the noise -/

/-- `tr V̂⁻¹(DSDᵀ + (D − 1)L(D − 1)ᵀ)`: the squared errors of all rates `Dy`, weighted by `V̂⁻¹`; `S` the true noise,
`L` the true levels. -/
noncomputable def portLoss (V' L S D : Matrix n n ℝ) : ℝ :=
  (V'⁻¹ * (D * S * Dᵀ + (D - 1) * L * (D - 1)ᵀ)).trace

/-- All cohorts' rates `1 − V̂R̂`, `R̂` the residual maker of `K̂ = L̂ + V̂`. -/
noncomputable def ruleMat (L' V' : Matrix n n ℝ) (X : Matrix n q ℝ) : Matrix n n ℝ :=
  1 - V' * residK (L' + V') X

omit [DecidableEq n] in
lemma mul_mul_transpose_diag (A B : Matrix n n ℝ) (j : n) : (B * A * Bᵀ) j j = B j ⬝ᵥ (A *ᵥ B j) := by
  rw [Matrix.mul_assoc, mul_apply_eq_vecMul, vecMul_eq_sum]
  simp only [Matrix.mul_apply, mulVec, dotProduct, transpose_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- With independent noise the loss is the sum of the cohorts' mean squared errors over their working noise variances. -/
theorem portLoss_diagonal (hL : L.IsHermitian) {v : n → ℝ} (hv : ∀ i, 0 < v i) (S D : Matrix n n ℝ) :
    portLoss (diagonal v) L S D
      = ∑ j, (v j)⁻¹ * predMse (L + S) (L *ᵥ Pi.single j 1) (L j j) (D j) := by
  have hi : (diagonal v)⁻¹ = diagonal fun i => (v i)⁻¹ := by
    refine inv_eq_left_inv ?_
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; exact inv_mul_cancel₀ (hv i).ne'
  have hs : ∀ j, L j = L *ᵥ Pi.single j 1 := fun j => by
    funext i; simpa using congrFun₂ hL.eq i j
  rw [portLoss, hi, trace]
  refine sum_congr rfl fun j _ => ?_
  rw [diag_apply, diagonal_mul, Matrix.add_apply, mul_mul_transpose_diag, mul_mul_transpose_diag]
  congr 1
  have e : (D - 1) j = D j - Pi.single j 1 := by
    funext i; simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  have h1 : Pi.single j 1 ⬝ᵥ (L *ᵥ D j) = D j ⬝ᵥ (L *ᵥ Pi.single j 1) := by
    rw [dotProduct_mulVec_eq_transpose_mulVec, ← conjTranspose_eq_transpose_of_trivial, hL.eq, dotProduct_comm]
  rw [e, mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, h1, predMse, add_mulVec, dotProduct_add]
  simp
  ring

/-- Row `j` of `ruleMat` is the BLUP of cohort `j`'s level on the working moments. -/
theorem ruleMat_row (hK' : (L' + V').PosDef) (hL' : L'.IsHermitian) (hX : Function.Injective X.mulVec) (j : n) :
    ruleMat L' V' X j = blup (L' + V') X (L' *ᵥ Pi.single j 1) (X j) := by
  have hVs : V'ᵀ = V' := by
    have h := hK'.isHermitian.sub hL'
    rw [add_sub_cancel_left] at h
    rw [← conjTranspose_eq_transpose_of_trivial]; exact h
  have hKs : (L' + V')ᵀ = L' + V' := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact hK'.isHermitian
  have e : ruleMat L' V' X j = Pi.single j 1 - residK (L' + V') X *ᵥ (V' *ᵥ Pi.single j 1) := by
    have h : (ruleMat L' V' X)ᵀ *ᵥ Pi.single j 1 = ruleMat L' V' X j := by funext i; simp
    rw [← h, ruleMat, transpose_sub, transpose_mul, residK_transpose hKs, hVs, transpose_one, sub_mulVec, one_mulVec,
      mulVec_mulVec]
  rw [e]
  refine eq_blup_of_normal hK' hX _ _
    (c := (Xᵀ * (L' + V')⁻¹ * X)⁻¹ *ᵥ (Xᵀ *ᵥ ((L' + V')⁻¹ *ᵥ (V' *ᵥ Pi.single j 1)))) ?_ ?_
  · rw [mulVec_sub, mulVec_residK hK', add_mulVec]; abel
  · rw [mulVec_sub, transpose_mulVec_residK hK' hX, sub_zero]; funext i; simp

/-! ### The algebra of two residual makers -/

section algebra

variable (hL' : L'.PosSemidef) (hV' : V'.PosDef) (hX : Function.Injective X.mulVec)
include hX

omit hX [Fintype n] [DecidableEq n] in
lemma isHerm_transpose {K : Matrix n n ℝ} (hK : K.IsHermitian) : Kᵀ = K := by
  rw [← conjTranspose_eq_transpose_of_trivial]; exact hK

/-- `R₁K₂R₂ = R₁` for the residual makers of any two covariances. -/
lemma residK_mul_mul_residK_of {K₁ K₂ : Matrix n n ℝ} (h₁ : K₁.PosDef) (h₂ : K₂.PosDef) :
    residK K₁ X * K₂ * residK K₂ X = residK K₁ X := by
  have h : residK K₁ X * X = 0 :=
    residK_mul_X X (isUnit_iff_ne_zero.2 (info_posDef h₁ hX).det_pos.ne')
  have h2 : K₂ * residK K₂ X = 1 - X * ((Xᵀ * K₂⁻¹ * X)⁻¹ * Xᵀ * K₂⁻¹) := by
    rw [residK, Matrix.mul_sub, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h₂.det_pos.ne')]
    simp only [← Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h₂.det_pos.ne'), Matrix.one_mul]
  rw [Matrix.mul_assoc, h2, Matrix.mul_sub, ← Matrix.mul_assoc, h, Matrix.zero_mul, sub_zero, Matrix.mul_one]

lemma residK_posSemidef {K : Matrix n n ℝ} (hK : K.PosDef) : (residK K X).PosSemidef := by
  have h := hK.posSemidef.conjTranspose_mul_mul_same (residK K X)
  rwa [conjTranspose_eq_transpose_of_trivial, residK_transpose (isHerm_transpose hK.isHermitian),
    residK_mul_mul_residK_of hX hK hK] at h

/-- An order on the contrasts carries over to traces against `RWR`, `W ⪰ 0`. -/
lemma trace_mul_residK_le {K A B W : Matrix n n ℝ} (hK : K.PosDef) (hW : W.PosSemidef)
    (h : ∀ c, Xᵀ *ᵥ c = 0 → c ⬝ᵥ (A *ᵥ c) ≤ c ⬝ᵥ (B *ᵥ c)) :
    (A * (residK K X * W * residK K X)).trace ≤ (B * (residK K X * W * residK K X)).trace := by
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hW.nonneg
  have hs := residK_transpose (isHerm_transpose hK.isHermitian) X
  have key : ∀ M : Matrix n n ℝ, (M * (residK K X * (star C * C) * residK K X)).trace
      = ∑ i, (residK K X *ᵥ C i) ⬝ᵥ (M *ᵥ (residK K X *ᵥ C i)) := fun M => by
    have e : (M * (residK K X * (star C * C) * residK K X)).trace
        = ((C * residK K X) * M * (C * residK K X)ᵀ).trace := by
      rw [transpose_mul, hs, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
        trace_mul_comm (C * residK K X * M)]
      rw [show M * (residK K X * (Cᵀ * C) * residK K X) = (M * (residK K X * Cᵀ)) * (C * residK K X) by
        simp only [Matrix.mul_assoc], trace_mul_comm, trace_mul_comm (residK K X * Cᵀ)]
      simp only [Matrix.mul_assoc]
    rw [e, trace]
    refine sum_congr rfl fun i _ => ?_
    have hr : (C * residK K X) i = residK K X *ᵥ C i := by
      rw [mul_apply_eq_vecMul, ← mulVec_transpose, hs]
    rw [diag_apply, mul_mul_transpose_diag, hr]
  rw [key, key]
  exact sum_le_sum fun i _ => h _ (transpose_mulVec_residK hK hX _)

omit hX in
/-- Loss of rates `1 − V̂R`, `R` symmetric. -/
lemma portLoss_one_sub {R : Matrix n n ℝ} (hV' : V'.PosDef) (hR : Rᵀ = R) (L S : Matrix n n ℝ) :
    portLoss V' L S (1 - V' * R)
      = (V'⁻¹ * S).trace - 2 * (S * R).trace + (S * (R * V' * R)).trace + (L * (R * V' * R)).trace := by
  have hi : V'⁻¹ * V' = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hV'.det_pos.ne')
  have hi' : V' * V'⁻¹ = 1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hV'.det_pos.ne')
  have hT : (V' * R)ᵀ = R * V' := by rw [transpose_mul, hR, isHerm_transpose hV'.isHermitian]
  have e1 : V'⁻¹ * ((1 - V' * R) * S * (1 - V' * R)ᵀ + (1 - V' * R - 1) * L * (1 - V' * R - 1)ᵀ)
      = V'⁻¹ * S - V'⁻¹ * (S * R * V') - R * S + R * S * R * V' + R * L * R * V' := by
    have h0 : (1 : Matrix n n ℝ) - V' * R - 1 = -(V' * R) := by abel
    rw [h0, transpose_neg, transpose_sub, transpose_one, hT]
    have h2 : ∀ M : Matrix n n ℝ, V'⁻¹ * (V' * M) = M := fun M => by rw [← Matrix.mul_assoc, hi, Matrix.one_mul]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg,
      neg_neg, Matrix.mul_assoc, Matrix.mul_add, h2]
    abel
  rw [portLoss, e1]
  have c1 : (V'⁻¹ * (S * R * V')).trace = (S * R).trace := by
    rw [trace_mul_comm, Matrix.mul_assoc, hi', Matrix.mul_one]
  have c2 : ∀ M : Matrix n n ℝ, (R * M * R * V').trace = (M * (R * V' * R)).trace := fun M => by
    rw [show R * M * R * V' = R * (M * R * V') by simp only [Matrix.mul_assoc], trace_mul_comm]
    simp only [Matrix.mul_assoc]
  simp only [trace_add, trace_sub, c1, c2, trace_mul_comm R S]
  ring

/-- The relations between `R̂` (of `K̂ = L̂ + V̂`) and `R_V` (of `V̂`): `R̂V̂R_V = R̂`, `R̂L̂R_V = R_V − R̂ = R_VL̂R̂`,
`R̂V̂R̂ = R̂ − R̂L̂R̂`. -/
lemma residK_add_rel (hL' : L'.PosSemidef) (hV' : V'.PosDef) :
    residK (L' + V') X * L' * residK V' X = residK V' X - residK (L' + V') X ∧
    residK V' X * L' * residK (L' + V') X = residK V' X - residK (L' + V') X ∧
    residK (L' + V') X * V' * residK (L' + V') X
      = residK (L' + V') X - residK (L' + V') X * L' * residK (L' + V') X := by
  have hK' : (L' + V').PosDef := PosDef.posSemidef_add hL' hV'
  have a1 := residK_mul_mul_residK_of hX hK' hV'
  have a2 := residK_mul_mul_residK_of hX hV' hK'
  have a3 := residK_mul_mul_residK_of hX hK' hK'
  have hRs := residK_transpose (isHerm_transpose hK'.isHermitian) X
  have hQs := residK_transpose (isHerm_transpose hV'.isHermitian) X
  have b1 : residK (L' + V') X * L' * residK V' X = residK V' X - residK (L' + V') X := by
    have h := congrArg transpose a2
    simp only [transpose_mul, hRs, hQs, isHerm_transpose hK'.isHermitian] at h
    rw [← Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, a1] at h
    exact eq_sub_of_add_eq h
  refine ⟨b1, ?_, ?_⟩
  · have h := congrArg transpose b1
    simpa only [transpose_mul, transpose_sub, hRs, hQs, isHerm_transpose hL'.isHermitian, ← Matrix.mul_assoc] using h
  · rw [Matrix.mul_add, Matrix.add_mul] at a3
    exact eq_sub_of_add_eq' a3

/-- **The portfolio's excess over the noise-weighted average, exactly**, any true levels `L` and noise `S`. With
`R̂` the residual maker of `K̂` and `R_V` that of `V̂`, `Y = R̂L̂R_VL̂R̂ ⪰ 0`: `tr(SY) − tr(LY) − 2tr(LR̂L̂R̂)`. -/
theorem portLoss_ruleMat_sub (hL' : L'.PosSemidef) (hV' : V'.PosDef) (L S : Matrix n n ℝ) :
    let R := residK (L' + V') X
    let Y := R * (L' * residK V' X * L') * R
    portLoss V' L S (ruleMat L' V' X) - portLoss V' L S (ruleMat 0 V' X)
      = (S * Y).trace - (L * Y).trace - 2 * (L * (R * L' * R)).trace := by
  intro R Y
  have hK' : (L' + V').PosDef := PosDef.posSemidef_add hL' hV'
  have a4 : residK V' X * V' * residK V' X = residK V' X := residK_mul_mul_residK_of hX hV' hV'
  have hRs : Rᵀ = R := residK_transpose (isHerm_transpose hK'.isHermitian) X
  have hQs : (residK V' X)ᵀ = residK V' X := residK_transpose (isHerm_transpose hV'.isHermitian) X
  obtain ⟨b1, b3, b2⟩ := residK_add_rel hX hL' hV'
  rw [← show R = residK (L' + V') X from rfl] at b1 b2 b3
  set Q := residK V' X with hQ
  have hY : Y = Q - R - R * L' * R := by
    have : Y = R * L' * Q * L' * R := by simp only [Y, ← hQ, Matrix.mul_assoc]
    rw [this, b1, Matrix.sub_mul, Matrix.sub_mul, b3]
  rw [ruleMat, ruleMat, zero_add, portLoss_one_sub hV' hRs, portLoss_one_sub hV' hQs, a4, b2, hY]
  simp only [Matrix.mul_sub, trace_sub]
  ring

/-- **The whole portfolio against the noise-weighted average: no level overstated by more than twice as much as the noise.**
Working moments `K̂ = L̂ + V̂`, any `L̂ ⪰ 0` (any number of level variances, crossed, correlated), any design. If on contrasts the
true levels are at least `m` times the working ones and the true noise at most `2m` times the working noise, the rates'
total error, weighted by `V̂⁻¹`, is never larger than that of the average (or tariff) fitted with the weights `V̂⁻¹`. -/
theorem portLoss_ruleMat_le (hL' : L'.PosSemidef) (hV' : V'.PosDef) {m : ℝ}
    (hL : ∀ c, Xᵀ *ᵥ c = 0 → m * (c ⬝ᵥ (L' *ᵥ c)) ≤ c ⬝ᵥ (L *ᵥ c))
    (hS : ∀ c, Xᵀ *ᵥ c = 0 → c ⬝ᵥ (S *ᵥ c) ≤ 2 * m * (c ⬝ᵥ (V' *ᵥ c))) (hm : 0 ≤ m) :
    portLoss V' L S (ruleMat L' V' X) ≤ portLoss V' L S (ruleMat 0 V' X) := by
  have hK' : (L' + V').PosDef := PosDef.posSemidef_add hL' hV'
  have hQ := residK_posSemidef (X := X) hX hV'
  have hW : (L' * residK V' X * L').PosSemidef := by
    have := hQ.conjTranspose_mul_mul_same L'
    rwa [hL'.isHermitian.eq] at this
  have sm : ∀ (t : ℝ) (A : Matrix n n ℝ) (c : n → ℝ), c ⬝ᵥ ((t • A) *ᵥ c) = t * (c ⬝ᵥ (A *ᵥ c)) := fun t A c => by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  have e := portLoss_ruleMat_sub hX hL' hV' L S
  have e' := portLoss_ruleMat_sub hX hL' hV' L' V'
  have t1 := trace_mul_residK_le hX (A := S) (B := (2 * m) • V') hK' hW fun c hc => by rw [sm]; exact hS c hc
  have t2 := trace_mul_residK_le hX (A := m • L') (B := L) hK' hW fun c hc => by rw [sm]; exact hL c hc
  have t3 := trace_mul_residK_le hX (A := m • L') (B := L) hK' hL' fun c hc => by rw [sm]; exact hL c hc
  simp only [Matrix.smul_mul, trace_smul, smul_eq_mul] at t1 t2 t3
  -- `tr(V̂Y) = tr(L̂R̂L̂R̂)`
  have t4 : (V' * (residK (L' + V') X * (L' * residK V' X * L') * residK (L' + V') X)).trace
      = (L' * (residK (L' + V') X * L' * residK (L' + V') X)).trace := by
    obtain ⟨b1, -, b2⟩ := residK_add_rel hX hL' hV'
    set R := residK (L' + V') X
    set Q := residK V' X
    have e1 : (V' * (R * (L' * Q * L') * R)).trace = ((R * V' * R) * (L' * Q * L')).trace := by
      rw [show V' * (R * (L' * Q * L') * R) = (V' * R * (L' * Q * L')) * R by simp only [Matrix.mul_assoc],
        trace_mul_comm]
      simp only [Matrix.mul_assoc]
    have e2 : (R * V' * R) * (L' * Q * L') = (R * L' * Q) * L' - R * L' * (R * L' * Q) * L' := by
      rw [b2]; simp only [Matrix.sub_mul, Matrix.mul_assoc]
    have e4 : (R * L' * (R * L')).trace = (L' * (R * L' * R)).trace := by
      rw [show R * L' * (R * L') = R * (L' * R * L') by simp only [Matrix.mul_assoc], trace_mul_comm R,
        show L' * R * L' * R = L' * (R * L' * R) by simp only [Matrix.mul_assoc]]
    rw [e1, e2, b1, ← e4, trace_sub, Matrix.mul_sub, Matrix.sub_mul _ _ L', trace_sub, b1]
    simp only [Matrix.sub_mul, trace_sub, Matrix.mul_assoc]
    ring
  have t5 : 0 ≤ (L' * (residK (L' + V') X * (L' * residK V' X * L') * residK (L' + V') X)).trace := by
    have h := trace_mul_residK_le hX (A := 0) (B := L') hK' hW fun c _ => by
      simpa using hL'.dotProduct_mulVec_nonneg c
    simpa using h
  rw [t4] at t1
  simp only at e
  nlinarith [mul_nonneg hm t5]

/-- **…and against own experience**: true levels at most `2s` times the working ones, true noise at least `s` times. -/
theorem portLoss_ruleMat_le_own (hL' : L'.PosSemidef) (hV' : V'.PosDef) {s : ℝ}
    (hL : ∀ c, Xᵀ *ᵥ c = 0 → c ⬝ᵥ (L *ᵥ c) ≤ 2 * s * (c ⬝ᵥ (L' *ᵥ c)))
    (hS : ∀ c, Xᵀ *ᵥ c = 0 → s * (c ⬝ᵥ (V' *ᵥ c)) ≤ c ⬝ᵥ (S *ᵥ c)) (hs : 0 ≤ s) :
    portLoss V' L S (ruleMat L' V' X) ≤ portLoss V' L S 1 := by
  have hK' : (L' + V').PosDef := PosDef.posSemidef_add hL' hV'
  set R := residK (L' + V') X with hR
  have a3 : R * (L' + V') * R = R := residK_mul_mul_residK_of hX hK' hK'
  have hRs : Rᵀ = R := residK_transpose (isHerm_transpose hK'.isHermitian) X
  have sm : ∀ (t : ℝ) (A : Matrix n n ℝ) (c : n → ℝ), c ⬝ᵥ ((t • A) *ᵥ c) = t * (c ⬝ᵥ (A *ᵥ c)) := fun t A c => by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  have t1 := trace_mul_residK_le hX (A := L) (B := (2 * s) • L') hK' hV'.posSemidef fun c hc => by
    rw [sm]; exact hL c hc
  have t2 := trace_mul_residK_le hX (A := s • V') (B := S) hK' hV'.posSemidef fun c hc => by
    rw [sm]; exact hS c hc
  have t3 := trace_mul_residK_le hX (A := s • V') (B := S) hK' hL' fun c hc => by rw [sm]; exact hS c hc
  have t4 := trace_mul_residK_le hX (A := 0) (B := V') hK' hV'.posSemidef fun c _ => by
    simpa using hV'.posSemidef.dotProduct_mulVec_nonneg c
  simp only [Matrix.smul_mul, trace_smul, smul_eq_mul, Matrix.zero_mul, trace_zero, ← hR] at t1 t2 t3 t4
  have e0 : portLoss V' L S 1 = (V'⁻¹ * S).trace := by simp [portLoss]
  have b2 : R = R * L' * R + R * V' * R := by
    rw [← Matrix.add_mul, ← Matrix.mul_add]; exact a3.symm
  have c1 : (S * R).trace = (S * (R * L' * R)).trace + (S * (R * V' * R)).trace := by
    rw [← trace_add, ← Matrix.mul_add, ← b2]
  have c2 : (L' * (R * V' * R)).trace = (V' * (R * L' * R)).trace := by
    rw [show L' * (R * V' * R) = (L' * R) * (V' * R) by simp only [Matrix.mul_assoc], trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [ruleMat, portLoss_one_sub hV' hRs, e0, c1]
  nlinarith [mul_nonneg hs t4]

/-- **The noise-weighted average is the hardest one to beat in this measure**: if the noise has the working pattern
(`S = θV̂`), any other rates `X(By)`, `BX = 1`, that use the design only (the average with the model's weights, the true
GLS average, a simple mean) have at least its total error, whatever the levels. -/
theorem portLoss_average_le (hV' : V'.PosDef) (hL : L.PosSemidef) {θ : ℝ} (hθ : 0 ≤ θ) {B : Matrix q n ℝ}
    (hB : B * X = 1) :
    portLoss V' L (θ • V') (ruleMat 0 V' X) ≤ portLoss V' L (θ • V') (X * B) := by
  have hi : V'⁻¹ * V' = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hV'.det_pos.ne')
  have hVs := isHerm_transpose hV'.isHermitian
  have hQs := residK_transpose hVs X
  have hQX : residK V' X * X = 0 := residK_mul_X X (isUnit_iff_ne_zero.2 (info_posDef hV' hX).det_pos.ne')
  have hXQ : Xᵀ * residK V' X = 0 := by
    have := congrArg transpose hQX
    simpa [transpose_mul, hQs] using this
  set Q := residK V' X with hQ
  -- `A = 1 − V̂Q = X B₀`
  obtain ⟨B₀, hB₀, hB₀X⟩ : ∃ B₀ : Matrix q n ℝ, 1 - V' * Q = X * B₀ ∧ B₀ * X = 1 := by
    refine ⟨(Xᵀ * V'⁻¹ * X)⁻¹ * Xᵀ * V'⁻¹, ?_, ?_⟩
    · rw [hQ, residK, Matrix.mul_sub, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hV'.det_pos.ne')]
      simp only [← Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hV'.det_pos.ne'), Matrix.one_mul]
      abel
    · rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ]
      exact nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (info_posDef hV' hX).det_pos.ne')
  obtain ⟨E, hE⟩ : ∃ E, E = X * B - X * B₀ := ⟨_, rfl⟩
  have hEX : E.trace = 0 := by
    rw [hE, trace_sub, trace_mul_comm, hB, trace_mul_comm, hB₀X, sub_self]
  have hQE : Q * E = 0 := by
    rw [hE, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQX]; simp
  have hEQ : Eᵀ * Q = 0 := by have := congrArg transpose hQE; simpa [transpose_mul, hQs] using this
  have hD : X * B = 1 - V' * Q + E := by rw [hE, hB₀]; abel
  have pos : ∀ {M : Matrix n n ℝ}, M.PosSemidef → 0 ≤ (V'⁻¹ * (E * M * Eᵀ)).trace := fun {M} hM => by
    have h1 := hM.mul_mul_conjTranspose_same E
    rw [conjTranspose_eq_transpose_of_trivial] at h1
    obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h1.nonneg
    rw [hC, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
    exact (hV'.inv.posSemidef.mul_mul_conjTranspose_same C).trace_nonneg
  have e : portLoss V' L (θ • V') (1 - V' * Q + E) = portLoss V' L (θ • V') (1 - V' * Q)
      + (θ * (V'⁻¹ * (E * V' * Eᵀ)).trace + (V'⁻¹ * (E * L * Eᵀ)).trace) := by
    have h2 : ∀ M : Matrix n n ℝ, V'⁻¹ * (V' * M) = M := fun M => by rw [← Matrix.mul_assoc, hi, Matrix.one_mul]
    have hi' : V' * V'⁻¹ = 1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hV'.det_pos.ne')
    have c1 : ∀ M : Matrix n n ℝ, (Q * (M * Eᵀ)).trace = 0 := fun M => by
      rw [trace_mul_comm, Matrix.mul_assoc, hEQ, Matrix.mul_zero, trace_zero]
    have c2 : ∀ M : Matrix n n ℝ, (V'⁻¹ * (E * (M * (Q * V')))).trace = 0 := fun M => by
      rw [show V'⁻¹ * (E * (M * (Q * V'))) = (V'⁻¹ * (E * M * Q)) * V' by simp only [Matrix.mul_assoc],
        trace_mul_comm, ← Matrix.mul_assoc, hi', Matrix.one_mul, trace_mul_comm, ← Matrix.mul_assoc, hQE,
        Matrix.zero_mul, trace_zero]
    have c3 : (V'⁻¹ * (E * V')).trace = 0 := by
      rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, hi', Matrix.one_mul, hEX]
    have h0 : (1 : Matrix n n ℝ) - V' * Q + E - 1 = E - V' * Q := by abel
    have h0' : (1 : Matrix n n ℝ) - V' * Q - 1 = -(V' * Q) := by abel
    rw [portLoss, portLoss, h0, h0']
    simp only [transpose_add, transpose_sub, transpose_neg, transpose_one, transpose_mul, hQs, hVs, Matrix.add_mul,
      Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_neg, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, h2, trace_add, trace_sub, trace_neg, trace_smul, smul_eq_mul,
      c1, c2, c3, trace_transpose, hEX]
    ring
  rw [ruleMat, zero_add, ← hQ, hD, e]
  have p1 := pos hV'.posSemidef
  have p2 := pos hL
  nlinarith [mul_nonneg hθ p1]

/-- **In cohorts and variances.** Independent working noise `vⱼ`, any number of level variances with patterns `Gₖ ⪰ 0`
(own, group, row, column, region with neighbours, …), working `t̂ₖ`, true `tₖ ≥ m t̂ₖ`, true noise at most `2m` times the working
one. Summed over all cohorts with weights `1/vⱼ` (the volumes, when `vⱼ = σ²/wⱼ`) the credibility rates have at most the
error of the volume-weighted average, estimated from the same data. No `tₖ/t̂ₖ` can be too large, and they need not agree. -/
theorem sum_predMse_blup_le_volume_average {κ : Type*} [Fintype κ] {G : κ → Matrix n n ℝ}
    (hG : ∀ k, (G k).PosSemidef) {t t' : κ → ℝ} {m : ℝ} (hm : 0 ≤ m) (ht' : ∀ k, 0 ≤ t' k) (ht : ∀ k, m * t' k ≤ t k)
    {v : n → ℝ} (hv : ∀ i, 0 < v i)
    (hS : ∀ c, Xᵀ *ᵥ c = 0 → c ⬝ᵥ (S *ᵥ c) ≤ 2 * m * (c ⬝ᵥ (diagonal v *ᵥ c))) :
    ∑ j, (v j)⁻¹ * predMse (∑ k, t k • G k + S) ((∑ k, t k • G k) *ᵥ Pi.single j 1) ((∑ k, t k • G k) j j)
        (blup (∑ k, t' k • G k + diagonal v) X ((∑ k, t' k • G k) *ᵥ Pi.single j 1) (X j))
      ≤ ∑ j, (v j)⁻¹ * predMse (∑ k, t k • G k + S) ((∑ k, t k • G k) *ᵥ Pi.single j 1) ((∑ k, t k • G k) j j)
        (blup (diagonal v) X 0 (X j)) := by
  have hL' : (∑ k, t' k • G k).PosSemidef := posSemidef_sum _ fun k _ => (hG k).smul (ht' k)
  have hL : (∑ k, t k • G k).PosSemidef :=
    posSemidef_sum _ fun k _ => (hG k).smul ((mul_nonneg hm (ht' k)).trans (ht k))
  have hV : (diagonal v).PosDef := PosDef.diagonal hv
  have hb : ∀ c : n → ℝ, m * (c ⬝ᵥ ((∑ k, t' k • G k) *ᵥ c)) ≤ c ⬝ᵥ ((∑ k, t k • G k) *ᵥ c) := fun c => by
    simp only [sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul, mul_sum]
    refine sum_le_sum fun k _ => ?_
    have := (hG k).dotProduct_mulVec_nonneg c
    rw [star_trivial] at this
    nlinarith [mul_le_mul_of_nonneg_right (ht k) this]
  generalize ∑ k, t' k • G k = A' at hL' hb ⊢
  generalize ∑ k, t k • G k = A at hL hb ⊢
  have h := portLoss_ruleMat_le hX hL' hV (fun c _ => hb c) hS hm
  have h0 : ∀ j, ruleMat 0 (diagonal v) X j = blup (diagonal v) X 0 (X j) := fun j => by
    have := ruleMat_row (X := X) (L' := 0) (V' := diagonal v) (by rwa [zero_add]) isHermitian_zero hX j
    rwa [zero_mulVec, zero_add] at this
  rw [portLoss_diagonal hL.isHermitian hv, portLoss_diagonal hL.isHermitian hv] at h
  simpa only [ruleMat_row (PosDef.posSemidef_add hL' hV) hL'.isHermitian hX, h0] using h

/-- With equal volumes and levels proportional to the noise the residual maker is that of the noise, scaled. -/
lemma residK_smul_one_add {t : ℝ} (ht : 0 < t) :
    residK (t • (1 : Matrix n n ℝ) + 1) X = (1 + t)⁻¹ • residK 1 X := by
  have h0 : (1 + t) ≠ 0 := by positivity
  have hK : (t • (1 : Matrix n n ℝ) + 1).PosDef := (PosDef.one.smul ht).add PosDef.one
  have e : t • (1 : Matrix n n ℝ) + 1 = (1 + t) • (1 : Matrix n n ℝ) := by rw [add_smul, one_smul, add_comm]
  have h := residK_mul_mul_residK_of hX hK (PosDef.one (n := n) (R := ℝ))
  have h' := residK_mul_mul_residK_of hX (PosDef.one (n := n) (R := ℝ)) hK
  have hs := congrArg transpose h'
  simp only [transpose_mul, residK_transpose (isHerm_transpose hK.isHermitian),
    residK_transpose (isHerm_transpose (PosDef.one (n := n) (R := ℝ)).isHermitian),
    isHerm_transpose hK.isHermitian] at hs
  rw [Matrix.mul_one] at h
  rw [e, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, ← e, h] at hs
  rw [← hs, smul_smul, inv_mul_cancel₀ h0, one_smul]

/-- **Both factors two are exact**, for every design that leaves something to estimate (`residK 1 X ≠ 0`: more cohorts than
tariff parameters): equal volumes, working levels `t·1`, true levels `m·t·1`, noise right. Never worse than the
average for all `t > 0` iff `m ≥ 1/2`; never worse than own experience iff `m ≤ 2`. -/
theorem forall_portLoss_ruleMat_le_iff (hQ : residK (1 : Matrix n n ℝ) X ≠ 0) {m : ℝ} (hm : 0 ≤ m) :
    ((∀ t : ℝ, 0 < t → portLoss 1 ((m * t) • (1 : Matrix n n ℝ)) 1 (ruleMat (t • 1) 1 X)
        ≤ portLoss 1 ((m * t) • (1 : Matrix n n ℝ)) 1 (ruleMat 0 1 X)) ↔ 1 / 2 ≤ m) ∧
    ((∀ t : ℝ, 0 < t → portLoss 1 ((m * t) • (1 : Matrix n n ℝ)) 1 (ruleMat (t • 1) 1 X)
        ≤ portLoss 1 ((m * t) • (1 : Matrix n n ℝ)) 1 1) ↔ m ≤ 2) := by
  have h1 : (1 : Matrix n n ℝ).PosDef := PosDef.one
  set Q := residK (1 : Matrix n n ℝ) X with hQd
  have hQQ : Q * Q = Q := by simpa using residK_mul_mul_residK_of hX h1 h1
  have hQs : Qᵀ = Q := residK_transpose transpose_one X
  have hp : 0 < Q.trace := by
    have h := residK_posSemidef hX h1
    exact lt_of_le_of_ne h.trace_nonneg fun h0 => hQ (h.trace_eq_zero_iff.1 h0.symm)
  have hr : ∀ t : ℝ, 0 < t → portLoss 1 ((m * t) • (1 : Matrix n n ℝ)) 1 (ruleMat (t • 1) 1 X)
      = (1 : Matrix n n ℝ).trace - 2 * ((1 + t)⁻¹ * Q.trace) + ((1 + t)⁻¹ * ((1 + t)⁻¹ * Q.trace))
        + m * t * ((1 + t)⁻¹ * ((1 + t)⁻¹ * Q.trace)) := fun t ht => by
    rw [ruleMat, residK_smul_one_add hX ht, ← hQd, portLoss_one_sub h1 (by rw [transpose_smul, hQs])]
    simp only [inv_one, Matrix.mul_one, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, hQQ, trace_smul, smul_eq_mul]
    ring
  have ha : ∀ t : ℝ, portLoss 1 ((m * t) • (1 : Matrix n n ℝ)) 1 (ruleMat 0 1 X)
      = (1 : Matrix n n ℝ).trace - Q.trace + m * t * Q.trace := fun t => by
    rw [ruleMat, zero_add, portLoss_one_sub h1 hQs]
    simp only [inv_one, Matrix.mul_one, Matrix.one_mul, Matrix.smul_mul, hQQ, trace_smul, smul_eq_mul]
    ring
  have ho : ∀ t : ℝ, portLoss 1 ((m * t) • (1 : Matrix n n ℝ)) 1 1 = (1 : Matrix n n ℝ).trace := fun t => by
    simp [portLoss]
  have d1 : ∀ t : ℝ, 0 < t → portLoss 1 ((m * t) • (1 : Matrix n n ℝ)) 1 (ruleMat (t • 1) 1 X)
      - portLoss 1 ((m * t) • (1 : Matrix n n ℝ)) 1 (ruleMat 0 1 X)
      = Q.trace * t ^ 2 / (1 + t) ^ 2 * (1 - 2 * m - m * t) := fun t ht => by
    rw [hr t ht, ha]; field_simp; ring
  have d2 : ∀ t : ℝ, 0 < t → portLoss 1 ((m * t) • (1 : Matrix n n ℝ)) 1 (ruleMat (t • 1) 1 X)
      - portLoss 1 ((m * t) • (1 : Matrix n n ℝ)) 1 1
      = Q.trace / (1 + t) ^ 2 * ((m - 2) * t - 1) := fun t ht => by
    rw [hr t ht, ho]; field_simp; ring
  refine ⟨⟨fun h => ?_, fun h t ht => ?_⟩, ⟨fun h => ?_, fun h t ht => ?_⟩⟩
  · by_contra! hlt
    set t := (1 - 2 * m) with htd
    have ht : 0 < t := by linarith
    have h3 := sub_nonpos.2 (h t ht)
    rw [d1 t ht] at h3
    have h4 : 0 < Q.trace * t ^ 2 / (1 + t) ^ 2 := by positivity
    have h5 : 0 < 1 - 2 * m - m * t := by nlinarith
    exact absurd h3 (not_le.2 (mul_pos h4 h5))
  · rw [← sub_nonpos, d1 t ht]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by nlinarith [mul_nonneg hm ht.le])
  · by_contra! hlt
    set t := 2 / (m - 2) with htd
    have h2 : 0 < m - 2 := by linarith
    have ht : 0 < t := by positivity
    have h3 := sub_nonpos.2 (h t ht)
    rw [d2 t ht, show (m - 2) * t = 2 by rw [htd]; field_simp] at h3
    have h4 : 0 < Q.trace / (1 + t) ^ 2 := by positivity
    linarith
  · rw [← sub_nonpos, d2 t ht]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by nlinarith [mul_nonneg (sub_nonneg.2 h) ht.le])

end algebra

/-! ### One cohort: a border the portfolio shows, and no border for all portfolios -/

omit [DecidableEq n] in
/-- The error of fixed weights is linear in the variances: a sum over the layers (each level variance, the noise). -/
lemma predMse_layers {κ : Type*} [Fintype κ] (K : κ → Matrix n n ℝ) (ℓ : κ → n → ℝ) (v θ : κ → ℝ) (d : n → ℝ) :
    predMse (∑ k, θ k • K k) (∑ k, θ k • ℓ k) (∑ k, θ k * v k) d = ∑ k, θ k * predMse (K k) (ℓ k) (v k) d := by
  simp only [predMse, sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul, mul_sum, ← sum_sub_distrib,
    ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by ring

omit [DecidableEq n] in
/-- **How far the variances may be misjudged against each other, for one target.** Layers `k` (level variances and noise)
with working parts `(Kₖ, ℓₖ, vₖ)`, truly `θₖ` times these. `gₖ` is the difference in layer `k` between the errors of the
rate `d` and of a reference `a` (any two weight vectors). The rate is no worse for **all** ratios `θₖ ∈ [m, ρm]` iff
`ρ·Σgₖ⁺ ≤ Σgₖ⁻`. Everything in it is known from the volumes and the working variances. -/
theorem forall_ratio_predMse_le_iff {κ : Type*} [Fintype κ] (K : κ → Matrix n n ℝ) (ℓ : κ → n → ℝ) (v : κ → ℝ)
    (d a : n → ℝ) {m ρ : ℝ} (hm : 0 < m) (hρ : 1 ≤ ρ) :
    (∀ θ : κ → ℝ, (∀ k, m ≤ θ k ∧ θ k ≤ ρ * m) →
      predMse (∑ k, θ k • K k) (∑ k, θ k • ℓ k) (∑ k, θ k * v k) d
        ≤ predMse (∑ k, θ k • K k) (∑ k, θ k • ℓ k) (∑ k, θ k * v k) a) ↔
    ρ * ∑ k, max (predMse (K k) (ℓ k) (v k) d - predMse (K k) (ℓ k) (v k) a) 0
      ≤ ∑ k, max (predMse (K k) (ℓ k) (v k) a - predMse (K k) (ℓ k) (v k) d) 0 := by
  set g : κ → ℝ := fun k => predMse (K k) (ℓ k) (v k) d - predMse (K k) (ℓ k) (v k) a with hg
  have hg' : ∀ k, predMse (K k) (ℓ k) (v k) a - predMse (K k) (ℓ k) (v k) d = -g k := fun k => by simp [hg]
  have e : ∀ θ : κ → ℝ, (predMse (∑ k, θ k • K k) (∑ k, θ k • ℓ k) (∑ k, θ k * v k) d
      ≤ predMse (∑ k, θ k • K k) (∑ k, θ k • ℓ k) (∑ k, θ k * v k) a) ↔ ∑ k, θ k * g k ≤ 0 := fun θ => by
    rw [predMse_layers, predMse_layers, ← sub_nonpos, ← sum_sub_distrib]
    simp only [hg, mul_sub]
  simp only [e, hg']
  have key : ∀ θ : κ → ℝ, (∀ k, m ≤ θ k ∧ θ k ≤ ρ * m) →
      ∑ k, θ k * g k ≤ m * (ρ * ∑ k, max (g k) 0 - ∑ k, max (-g k) 0) := fun θ hθ => by
    rw [mul_sum, ← sum_sub_distrib, mul_sum]
    refine sum_le_sum fun k _ => ?_
    rcases le_total 0 (g k) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; nlinarith [(hθ k).2]
    · rw [max_eq_right h, max_eq_left (by linarith)]; nlinarith [(hθ k).1]
  constructor
  · intro h
    have h1 := h (fun k => if 0 ≤ g k then ρ * m else m) fun k => by
      split_ifs <;> constructor <;> nlinarith
    have h2 : ∑ k, (if 0 ≤ g k then ρ * m else m) * g k
        = m * (ρ * ∑ k, max (g k) 0 - ∑ k, max (-g k) 0) := by
      rw [mul_sum, ← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      split_ifs with h0
      · rw [max_eq_left h0, max_eq_right (by linarith)]; ring
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    rw [h2] at h1
    have := nonpos_of_mul_nonpos_right h1 hm
    linarith
  · intro h θ hθ
    refine (key θ hθ).trans (mul_nonpos_of_nonneg_of_nonpos hm.le (by linarith))

/-- **…and what it can cost at most, for one cohort as for a total.** If on contrasts the true levels, and everywhere the
true noise, lie between `m` and `M` times the working ones, the rate's error is at most `(m + M)²/(4mM)` times that of the
best linear unbiased rule, so of any average and of own experience: 1/8 more at a factor two between them. Any
number of level variances, any design, any target `wᵀθ`. The bound is Finding 152's, read in layers. -/
theorem predMse_blup_level_working_le (hL : L.IsHermitian) (hL'h : L'.IsHermitian) (hL' : L'.PosSemidef)
    (hV' : V'.PosDef) (hK : (L + S).PosDef) (hX : Function.Injective X.mulVec) {m M : ℝ} (hm : 0 ≤ m) (hM : 0 ≤ M)
    (h1 : ∀ c, Xᵀ *ᵥ c = 0 → m * (c ⬝ᵥ (L' *ᵥ c)) ≤ c ⬝ᵥ (L *ᵥ c) ∧ c ⬝ᵥ (L *ᵥ c) ≤ M * (c ⬝ᵥ (L' *ᵥ c)))
    (h2 : ∀ c, m * (c ⬝ᵥ (V' *ᵥ c)) ≤ c ⬝ᵥ (S *ᵥ c) ∧ c ⬝ᵥ (S *ᵥ c) ≤ M * (c ⬝ᵥ (V' *ᵥ c))) (w : n → ℝ) :
    4 * m * M * predMse (L + S) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w)) (blup (L' + V') X (L' *ᵥ w) (Xᵀ *ᵥ w))
      ≤ (m + M) ^ 2 * predMse (L + S) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w)) (blup (L + S) X (L *ᵥ w) (Xᵀ *ᵥ w)) := by
  have hK' : (L' + V').PosDef := PosDef.posSemidef_add hL' hV'
  have q : ∀ (A B : Matrix n n ℝ), A.IsHermitian → (A + B).IsHermitian → ∀ (d : n → ℝ) (s : ℝ),
      padVec d s ⬝ᵥ (jointCov (A + B) (A *ᵥ w) (w ⬝ᵥ (A *ᵥ w)) *ᵥ padVec d s)
        = (d + s • w) ⬝ᵥ (A *ᵥ (d + s • w)) + d ⬝ᵥ (B *ᵥ d) := fun A B hA hAB d s => by
    have h := joint_quad hAB (A *ᵥ w) (w ⬝ᵥ (A *ᵥ w)) 0 d (-s) 1
    simp only [smul_zero, zero_add, one_smul, neg_neg, mulVec_zero, zero_sub] at h
    have hs : w ⬝ᵥ (A *ᵥ d) = d ⬝ᵥ (A *ᵥ w) := by
      rw [dotProduct_mulVec_eq_transpose_mulVec, isHerm_transpose hA, dotProduct_comm]
    rw [h]
    simp only [predMse, add_mulVec, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, dotProduct_neg, zero_dotProduct, hs]
    ring
  have hc : ∀ (d : n → ℝ) (s : ℝ), Xᵀ *ᵥ d + s • (Xᵀ *ᵥ w) = 0 → Xᵀ *ᵥ (d + s • w) = 0 := fun d s h => by
    rwa [mulVec_add, mulVec_smul]
  refine predMse_blup_working_le (v' := w ⬝ᵥ (L' *ᵥ w)) hK hK' hX _ hm hM ?_ (fun d s h => ?_) fun d s h => ?_
  · rw [← padVec_dotProduct_jointCov, q _ _ hL'h hK'.isHermitian]
    exact add_nonneg (hL'.dotProduct_mulVec_nonneg _) (hV'.posSemidef.dotProduct_mulVec_nonneg _)
  · rw [q _ _ hL hK.isHermitian, q _ _ hL'h hK'.isHermitian]
    linarith [(h1 _ (hc d s h)).1, (h2 d).1]
  · rw [q _ _ hL hK.isHermitian, q _ _ hL'h hK'.isHermitian]
    linarith [(h1 _ (hc d s h)).2, (h2 d).2]

/-- **No margin protects a single cohort, however small the error.** A region without data in the group of one of
two cohorts with noise variances `v₁, v₂`; working variances: own 1, group `b`; everything right except that the true own
variance is `1 + δ`. For every `δ > 0` there are `b, v₁, v₂` such that its rate is worse than the average with the
model's own weights, and others such that it is worse than the volume-weighted average. -/
theorem exists_lt_predMse_two_levels {δ : ℝ} (hδ : 0 < δ) :
    let X : Matrix (Fin 2) Unit ℝ := replicateCol Unit 1
    let K' : ℝ → ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun b v₁ v₂ => diagonal ![1 + b + v₁, 1 + b + v₂]
    (∃ b v₁ v₂ : ℝ, 0 < b ∧ 0 < v₁ ∧ 0 < v₂ ∧
      predMse (K' b v₁ v₂ + δ • 1) ![b, 0] (1 + δ + b) (blup (K' b v₁ v₂) X 0 1)
        < predMse (K' b v₁ v₂ + δ • 1) ![b, 0] (1 + δ + b) (blup (K' b v₁ v₂) X ![b, 0] 1)) ∧
    (∃ b v₁ v₂ : ℝ, 0 < b ∧ 0 < v₁ ∧ 0 < v₂ ∧
      predMse (K' b v₁ v₂ + δ • 1) ![b, 0] (1 + δ + b) ![v₂ / (v₁ + v₂), v₁ / (v₁ + v₂)]
        < predMse (K' b v₁ v₂ + δ • 1) ![b, 0] (1 + δ + b) (blup (K' b v₁ v₂) X ![b, 0] 1)) := by
  intro X K'
  have hX : Function.Injective X.mulVec := fun u w h => by
    funext i; simpa [X, mulVec, dotProduct] using congrFun h 0
  have hw : ∀ {b v₁ v₂ : ℝ}, 0 < b → 0 < v₁ → 0 < v₂ → ∀ t : ℝ, blup (K' b v₁ v₂) X ![t, 0] 1
      = ![(1 + b + v₂ + t) / (2 + 2 * b + v₁ + v₂), (1 + b + v₁ - t) / (2 + 2 * b + v₁ + v₂)] := by
    intro b v₁ v₂ hb h1 h2 t
    have hT : 2 + 2 * b + v₁ + v₂ ≠ 0 := by positivity
    refine (eq_blup_of_normal (PosDef.diagonal fun i => ?_) hX _ _
      (c := fun _ => ((1 + b + v₁) * (1 + b + v₂ + t) / (2 + 2 * b + v₁ + v₂) - t)) ?_ ?_).symm
    · fin_cases i <;> simp <;> positivity
    · funext i; fin_cases i <;> simp [X, mulVec, dotProduct] <;> field_simp; ring
    · funext i; simp [X, mulVec, dotProduct, Fin.sum_univ_two]; field_simp; ring
  have hm : ∀ b v₁ v₂ x y : ℝ, predMse (K' b v₁ v₂ + δ • 1) ![b, 0] (1 + δ + b) ![x, y]
      = (1 + b + v₁ + δ) * x ^ 2 + (1 + b + v₂ + δ) * y ^ 2 - 2 * b * x + (1 + δ + b) := by
    intro b v₁ v₂ x y
    simp [predMse, K', mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply]
    ring
  constructor
  · refine ⟨δ / (4 + δ), 1, 2, by positivity, one_pos, two_pos, ?_⟩
    have hb : 0 < δ / (4 + δ) := by positivity
    have h0 := hw hb one_pos two_pos 0
    rw [show (![(0 : ℝ), 0] : Fin 2 → ℝ) = 0 by funext i; fin_cases i <;> rfl] at h0
    rw [h0, hw hb one_pos two_pos, hm, hm, ← sub_pos]
    have hb4 : δ / (4 + δ) * (4 + δ) = δ := div_mul_cancel₀ _ (by positivity)
    set b := δ / (4 + δ)
    have hb1 : b < 1 := by nlinarith
    have e : (1 + b + 1 + δ) * ((1 + b + 2 + b) / (2 + 2 * b + 1 + 2)) ^ 2
          + (1 + b + 2 + δ) * ((1 + b + 1 - b) / (2 + 2 * b + 1 + 2)) ^ 2
          - 2 * b * ((1 + b + 2 + b) / (2 + 2 * b + 1 + 2)) + (1 + δ + b)
        - ((1 + b + 1 + δ) * ((1 + b + 2 + 0) / (2 + 2 * b + 1 + 2)) ^ 2
          + (1 + b + 2 + δ) * ((1 + b + 1 - 0) / (2 + 2 * b + 1 + 2)) ^ 2
          - 2 * b * ((1 + b + 2 + 0) / (2 + 2 * b + 1 + 2)) + (1 + δ + b))
        = b / (2 + 2 * b + 1 + 2) ^ 2 * (2 * δ * (b + 1) - b * (2 + 2 * b + 1 + 2)) := by
      field_simp; ring
    rw [e]
    exact mul_pos (by positivity) (by nlinarith)
  · have hβ : (2 + δ) / (4 * (1 + δ)) * (4 * (1 + δ)) = 2 + δ := div_mul_cancel₀ _ (by positivity)
    have hβ0 : 0 < (2 + δ) / (4 * (1 + δ)) := by positivity
    set β := (2 + δ) / (4 * (1 + δ))
    have hη : 0 < 1 - 2 * β := by nlinarith
    refine ⟨1, 1 - β, 1 + β, one_pos, by linarith, by linarith, ?_⟩
    rw [hw one_pos (by linarith) (by linarith), hm, hm, ← sub_pos]
    have e : (1 + 1 + (1 - β) + δ) * ((1 + 1 + (1 + β) + 1) / (2 + 2 * 1 + (1 - β) + (1 + β))) ^ 2
          + (1 + 1 + (1 + β) + δ) * ((1 + 1 + (1 - β) - 1) / (2 + 2 * 1 + (1 - β) + (1 + β))) ^ 2
          - 2 * 1 * ((1 + 1 + (1 + β) + 1) / (2 + 2 * 1 + (1 - β) + (1 + β))) + (1 + δ + 1)
        - ((1 + 1 + (1 - β) + δ) * ((1 + β) / (1 - β + (1 + β))) ^ 2
          + (1 + 1 + (1 + β) + δ) * ((1 - β) / (1 - β + (1 + β))) ^ 2
          - 2 * 1 * ((1 + β) / (1 - β + (1 + β))) + (1 + δ + 1))
        = (1 - 2 * β) / 6 * (δ * (1 - 2 * β) / 3 + (2 * δ * β - (1 - 2 * β))) := by
      rw [show 2 + 2 * 1 + (1 - β) + (1 + β) = 6 by ring, show 1 - β + (1 + β) = 2 by ring]; ring
    rw [e]
    have h1 : 0 < 2 * δ * β - (1 - 2 * β) := by nlinarith
    positivity

end Core
end Credibility
