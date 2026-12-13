import Credibility.Fitting.YearShockCrossTerm
import Credibility.Fitting.FactorHenderson
/-!
# The balanced year-shock cross term with MINQUE forms (Finding 109)

`Core.henderson_recombine`: Henderson III depends only on the span of its forms, so any forms
`Q'ₖ = Σₘ MₖₘQₘ` with `M` invertible give the same `θ̂`, hence the same cross term. Here the
balanced MINQUE forms at the true `K` (`Model.minqueForms K 1 V`, `Qₖ = RVₖR`) are shown to be
such a recombination of the ANOVA forms `projQ` (`PVₖP`), so `crossTerm_yearShock_balanced`
holds for them unchanged (`crossTerm_yearShock_balanced_minque`).

The balanced tables live in the commutative algebra spanned by `1`, `A = [j = j']`,
`B = [t = t']` and `E = 11ᵀ` (`mk a b c d = a·1 + b·A + c·B + d·E`, products `mk_mul`). `K`,
its inverse (`kInv`), `R` (`rBal`) and the forms are all in it; no eigen-decomposition is
needed. With `σ = s²/w`, `λ_A = σ + Tτ²`, `λ_B = σ + Jc`, `λ₀ = σ + Tτ² + Jc`:
`RV₀R = PV₀P/λ_B²`, `RV₁R = PV₁P/λ_A²`,
`RV₂R = PV₂P/σ² + (1/λ_B² − 1/σ²)PV₀P/(wJ) + (1/λ_A² − 1/σ²)PV₁P/(wT)` (`minqueForms_bal`),
a lower-triangular `M` with determinant `1/(σλ_Aλ_B)²`.
-/

open Finset Matrix

namespace Credibility.YearShock

variable {J T : Type*} [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T]

section algebra

variable (J T) in
/-- Same cohort: `[j = j']`. -/
def bA : Matrix (J × T) (J × T) ℝ := of fun p p' => if p.1 = p'.1 then 1 else 0

variable (J T) in
/-- Same period: `[t = t']`. -/
def bB : Matrix (J × T) (J × T) ℝ := of fun p p' => if p.2 = p'.2 then 1 else 0

variable (J T) in
/-- All ones, `11ᵀ`. -/
def bE : Matrix (J × T) (J × T) ℝ := of fun _ _ => 1

variable (J T) in
/-- A balanced table `a·1 + b·[j = j'] + c·[t = t'] + d`. -/
noncomputable def mk (a b c d : ℝ) : Matrix (J × T) (J × T) ℝ :=
  a • 1 + b • bA J T + c • bB J T + d • bE J T

lemma mk_apply (a b c d : ℝ) (p p' : J × T) :
    mk J T a b c d p p' = a * (if p = p' then 1 else 0) + b * (if p.1 = p'.1 then 1 else 0)
      + c * (if p.2 = p'.2 then 1 else 0) + d := by
  simp [mk, bA, bB, bE, Matrix.one_apply]

lemma mk_congr {a b c d a' b' c' d' : ℝ} (h1 : a = a') (h2 : b = b') (h3 : c = c')
    (h4 : d = d') : mk J T a b c d = mk J T a' b' c' d' := by subst h1 h2 h3 h4; rfl

omit [DecidableEq T] in
lemma sum_cohort (j : J) : ∑ p' : J × T, (if j = p'.1 then (1 : ℝ) else 0) = nT T := by
  rw [Fintype.sum_prod_type]; dsimp only
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

omit [DecidableEq T] in
lemma sum_cohort' (j : J) : ∑ p' : J × T, (if p'.1 = j then (1 : ℝ) else 0) = nT T := by
  simp_rw [eq_comm (b := j)]; exact sum_cohort j

omit [DecidableEq J] in
lemma sum_period' (t : T) : ∑ p' : J × T, (if p'.2 = t then (1 : ℝ) else 0) = nJ J := by
  rw [Fintype.sum_prod_type]; dsimp only; simp

omit [DecidableEq J] in
lemma sum_period (t : T) : ∑ p' : J × T, (if t = p'.2 then (1 : ℝ) else 0) = nJ J := by
  simp_rw [eq_comm (a := t)]; exact sum_period' t

lemma bA_mul_bA : bA J T * bA J T = nT T • bA J T := by
  ext p p'; simp [bA, Matrix.mul_apply, Fintype.sum_prod_type, ite_and, eq_comm]

lemma bB_mul_bB : bB J T * bB J T = nJ J • bB J T := by
  ext p p'
  simp only [bB, Matrix.mul_apply, of_apply, Fintype.sum_prod_type, Matrix.smul_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [sum_comm]; simp [eq_comm]

lemma bA_mul_bB : bA J T * bB J T = bE J T := by
  ext p p'; simp [bA, bB, bE, Matrix.mul_apply, Fintype.sum_prod_type, ite_and, eq_comm]

lemma bB_mul_bA : bB J T * bA J T = bE J T := by
  ext p p'; simp [bA, bB, bE, Matrix.mul_apply, Fintype.sum_prod_type, ite_and, eq_comm]

lemma bA_mul_bE : bA J T * bE J T = nT T • bE J T := by
  ext p p'
  simp only [bA, bE, Matrix.mul_apply, of_apply, mul_one, Matrix.smul_apply, smul_eq_mul,
    sum_cohort]
  try ring

lemma bE_mul_bA : bE J T * bA J T = nT T • bE J T := by
  ext p p'
  simp only [bA, bE, Matrix.mul_apply, of_apply, one_mul, Matrix.smul_apply, smul_eq_mul,
    sum_cohort']
  try ring

lemma bB_mul_bE : bB J T * bE J T = nJ J • bE J T := by
  ext p p'
  simp only [bB, bE, Matrix.mul_apply, of_apply, mul_one, Matrix.smul_apply, smul_eq_mul,
    sum_period]
  try ring

lemma bE_mul_bB : bE J T * bB J T = nJ J • bE J T := by
  ext p p'
  simp only [bB, bE, Matrix.mul_apply, of_apply, one_mul, Matrix.smul_apply, smul_eq_mul,
    sum_period']
  try ring

lemma bE_mul_bE : bE J T * bE J T = (nJ J * nT T) • bE J T := by
  ext p p'; simp [bE, Matrix.mul_apply, Fintype.card_prod]

/-- **Products of balanced tables.** -/
lemma mk_mul (a b c d a' b' c' d' : ℝ) :
    mk J T a b c d * mk J T a' b' c' d' = mk J T (a * a') (a * b' + b * a' + nT T * b * b')
      (a * c' + c * a' + nJ J * c * c')
      (a * d' + d * a' + b * c' + c * b' + nT T * (b * d' + d * b') + nJ J * (c * d' + d * c')
        + nJ J * nT T * d * d') := by
  simp only [mk, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, bA_mul_bA, bB_mul_bB, bA_mul_bB, bB_mul_bA, bA_mul_bE,
    bE_mul_bA, bB_mul_bE, bE_mul_bB, bE_mul_bE, smul_smul]
  ext p p'
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma mk_add (a b c d a' b' c' d' : ℝ) :
    mk J T a b c d + mk J T a' b' c' d' = mk J T (a + a') (b + b') (c + c') (d + d') := by
  ext p p'; simp only [Matrix.add_apply, mk_apply]; ring

lemma smul_mk (r a b c d : ℝ) : r • mk J T a b c d = mk J T (r * a) (r * b) (r * c) (r * d) := by
  ext p p'; simp only [Matrix.smul_apply, smul_eq_mul, mk_apply]; ring

/-- Row sums of a balanced table. -/
lemma mk_row (a b c d : ℝ) (p : J × T) :
    ∑ p', mk J T a b c d p p' = a + nT T * b + nJ J * c + nJ J * nT T * d := by
  simp only [mk_apply, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_prod,
    nsmul_eq_mul, Nat.cast_mul, sum_cohort, sum_period, sum_ite_eq, mem_univ, ite_true]
  ring

/-- Column sums of a balanced table. -/
lemma mk_col (a b c d : ℝ) (p' : J × T) :
    ∑ p, mk J T a b c d p p' = a + nT T * b + nJ J * c + nJ J * nT T * d := by
  rw [← mk_row a b c d p']
  exact sum_congr rfl fun p _ => by simp only [mk_apply, eq_comm]

end algebra

section balanced

variable [Nonempty J] [Nonempty T]

omit [Nonempty J] [Nonempty T] in
lemma V_mk (w : ℝ) :
    V (fun _ _ => w) = ![mk J T 0 0 1 0, mk J T 0 1 0 0, mk J T (1 / w) 0 0 0] := by
  funext k
  fin_cases k <;> ext p p' <;> simp [V, mk_apply]

omit [Nonempty J] [Nonempty T] in
lemma K_mk (w c τ2 s2 : ℝ) : K (fun _ _ => w) c τ2 s2 = mk J T (s2 / w) τ2 c 0 := by
  ext p p'
  simp only [K, par, V_mk, Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply, mk_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, smul_eq_mul]
  ring

lemma projQ_mk (w : ℝ) :
    projQ J T w = ![mk J T 0 0 1 (-(1 / nT T)), mk J T 0 1 0 (-(1 / nJ J)),
      mk J T (1 / w) 0 0 (-(1 / w / (nJ J * nT T)))] := by
  have hm := nJ_ne J
  have hn := nT_ne T
  funext k
  rw [projQ_eq]
  fin_cases k <;> ext p p' <;> simp [V, rV, mk_apply] <;> field_simp <;> ring

variable (J T) in
/-- The inverse of the balanced `K`: `Σ_s P_s/λ_s` over the four ANOVA eigenspaces, written in
the basis `1, A, B, E`. -/
noncomputable def kInv (w c τ2 s2 : ℝ) : Matrix (J × T) (J × T) ℝ :=
  mk J T (1 / (s2 / w)) ((1 / (s2 / w + nT T * τ2) - 1 / (s2 / w)) / nT T)
    ((1 / (s2 / w + nJ J * c) - 1 / (s2 / w)) / nJ J)
    ((1 / (s2 / w + nT T * τ2 + nJ J * c) - 1 / (s2 / w + nT T * τ2) - 1 / (s2 / w + nJ J * c)
      + 1 / (s2 / w)) / (nJ J * nT T))

variable (J T) in
/-- The balanced MINQUE projection `R = Σ_{s ≠ 0} P_s/λ_s` (grand mean removed). -/
noncomputable def rBal (w c τ2 s2 : ℝ) : Matrix (J × T) (J × T) ℝ :=
  mk J T (1 / (s2 / w)) ((1 / (s2 / w + nT T * τ2) - 1 / (s2 / w)) / nT T)
    ((1 / (s2 / w + nJ J * c) - 1 / (s2 / w)) / nJ J)
    ((-1 / (s2 / w + nT T * τ2) - 1 / (s2 / w + nJ J * c) + 1 / (s2 / w)) / (nJ J * nT T))

section pos
variable {w c τ2 s2 : ℝ} (hw : 0 < w) (hc : 0 ≤ c) (hτ : 0 < τ2) (hs : 0 < s2)
include hw hc hτ hs

lemma K_mul_kInv : K (fun _ _ => w) c τ2 s2 * kInv J T w c τ2 s2 = 1 := by
  have hm : 0 < nJ J := by positivity
  have hn : 0 < nT T := by positivity
  have hσ : 0 < s2 / w := by positivity
  have hA : s2 / w + nT T * τ2 ≠ 0 := by positivity
  have hB : s2 / w + nJ J * c ≠ 0 := by positivity
  have h0 : s2 / w + nT T * τ2 + nJ J * c ≠ 0 := by positivity
  rw [K_mk, kInv, mk_mul, show (1 : Matrix (J × T) (J × T) ℝ) = mk J T 1 0 0 0 by simp [mk]]
  apply mk_congr <;> field_simp <;> ring

lemma kInv_mul_ones :
    kInv J T w c τ2 s2 * ones (J := J) (T := T) = (1 / (s2 / w + nT T * τ2 + nJ J * c)) • ones := by
  have hm : 0 < nJ J := by positivity
  have hn : 0 < nT T := by positivity
  have hσ : 0 < s2 / w := by positivity
  have hA : s2 / w + nT T * τ2 ≠ 0 := by positivity
  have hB : s2 / w + nJ J * c ≠ 0 := by positivity
  have h0 : s2 / w + nT T * τ2 + nJ J * c ≠ 0 := by positivity
  ext p u
  simp only [Matrix.mul_apply, ones, of_apply, mul_one, kInv, mk_row, Matrix.smul_apply,
    smul_eq_mul]
  field_simp; ring

lemma ones_mul_kInv :
    (ones (J := J) (T := T))ᵀ * kInv J T w c τ2 s2 = (1 / (s2 / w + nT T * τ2 + nJ J * c)) • (ones (J := J) (T := T))ᵀ := by
  have hm : 0 < nJ J := by positivity
  have hn : 0 < nT T := by positivity
  have hσ : 0 < s2 / w := by positivity
  have hA : s2 / w + nT T * τ2 ≠ 0 := by positivity
  have hB : s2 / w + nJ J * c ≠ 0 := by positivity
  have h0 : s2 / w + nT T * τ2 + nJ J * c ≠ 0 := by positivity
  ext u p
  simp only [Matrix.mul_apply, ones, transpose_apply, of_apply, one_mul, kInv, mk_col,
    Matrix.smul_apply, smul_eq_mul]
  field_simp; ring

/-- **The balanced MINQUE projection at the true `K`.** -/
lemma minqueR_bal :
    Model.minqueR (K (fun _ _ => w) c τ2 s2) (ones (J := J) (T := T)) = rBal J T w c τ2 s2 := by
  have hm : 0 < nJ J := by positivity
  have hn : 0 < nT T := by positivity
  have hσ : 0 < s2 / w := by positivity
  have hA : s2 / w + nT T * τ2 ≠ 0 := by positivity
  have hB : s2 / w + nJ J * c ≠ 0 := by positivity
  have h0 : 0 < s2 / w + nT T * τ2 + nJ J * c := by positivity
  set l0 := s2 / w + nT T * τ2 + nJ J * c with hl0
  have hinv : (K (fun _ _ => w) c τ2 s2)⁻¹ = kInv J T w c τ2 s2 :=
    inv_eq_right_inv (K_mul_kInv hw hc hτ hs)
  have hoo : (ones (J := J) (T := T))ᵀ * (ones (J := J) (T := T)) = (nJ J * nT T) • (1 : Matrix Unit Unit ℝ) := by
    ext u u'; simp [ones, Matrix.mul_apply, Fintype.card_prod]
  have hooT : (ones (J := J) (T := T)) * (ones (J := J) (T := T))ᵀ = mk J T 0 0 0 1 := by
    ext p p'; simp [ones, Matrix.mul_apply, mk_apply]
  have hmid : (ones (J := J) (T := T))ᵀ * kInv J T w c τ2 s2 * (ones (J := J) (T := T))
      = (nJ J * nT T / l0) • (1 : Matrix Unit Unit ℝ) := by
    rw [ones_mul_kInv hw hc hτ hs, Matrix.smul_mul, hoo, smul_smul]; congr 1; ring
  have hmidinv : ((ones (J := J) (T := T))ᵀ * kInv J T w c τ2 s2 * (ones (J := J) (T := T)))⁻¹
      = (l0 / (nJ J * nT T)) • (1 : Matrix Unit Unit ℝ) := by
    rw [hmid]
    refine inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.one_mul, smul_smul]
    rw [show nJ J * nT T / l0 * (l0 / (nJ J * nT T)) = 1 by field_simp, one_smul]
  rw [Model.minqueR, hinv, hmidinv, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
    ones_mul_kInv hw hc hτ hs, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.mul_smul, hooT, Matrix.mul_smul, kInv, mk_mul, smul_mk, smul_mk, rBal]
  have h0' : s2 / w + nT T * τ2 + nJ J * c ≠ 0 := h0.ne'
  ext p p'
  simp only [Matrix.sub_apply, mk_apply, hl0]
  field_simp
  ring

variable (J T) in
/-- The recombination taking the ANOVA forms to the MINQUE forms (rows and columns
`c, τ², s²`), with `σ = s²/w`, `λ_A = σ + Tτ²`, `λ_B = σ + Jc`. Lower triangular. -/
noncomputable def mBal (w c τ2 s2 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / (s2 / w + nJ J * c) ^ 2, 0, 0;
    0, 1 / (s2 / w + nT T * τ2) ^ 2, 0;
    (1 / (s2 / w + nJ J * c) ^ 2 - 1 / (s2 / w) ^ 2) / (w * nJ J),
      (1 / (s2 / w + nT T * τ2) ^ 2 - 1 / (s2 / w) ^ 2) / (w * nT T), 1 / (s2 / w) ^ 2]

lemma mBal_det : IsUnit (mBal J T w c τ2 s2).det := by
  have hσ : 0 < s2 / w := by positivity
  have hA : 0 < s2 / w + nT T * τ2 := by positivity
  have hB : 0 < s2 / w + nJ J * c := by positivity
  rw [isUnit_iff_ne_zero, Matrix.det_fin_three]
  simp only [mBal, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_two, head_cons,
    tail_cons, empty_val', cons_val_fin_one, head_fin_const]
  simp only [mul_zero, zero_mul, sub_zero, add_zero]
  positivity

/-- **The balanced MINQUE forms at the true `K` recombine the ANOVA forms**:
`RVₖR = Σₘ Mₖₘ PVₘP` with `M = mBal`. -/
lemma minqueForms_bal :
    Model.minqueForms (K (fun _ _ => w) c τ2 s2) (ones (J := J) (T := T)) (V (fun _ _ => w))
      = Core.recombine (mBal J T w c τ2 s2) (projQ J T w) := by
  have hm : 0 < nJ J := by positivity
  have hn : 0 < nT T := by positivity
  have hσ : 0 < s2 / w := by positivity
  have hA : s2 / w + nT T * τ2 ≠ 0 := by positivity
  have hB : s2 / w + nJ J * c ≠ 0 := by positivity
  funext k
  simp only [Model.minqueForms, minqueR_bal hw hc hτ hs, Core.recombine, Fin.sum_univ_three,
    projQ_mk, V_mk, rBal, mBal]
  fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_two, head_cons, tail_cons, empty_val', cons_val_fin_one,
      head_fin_const, mk_mul, smul_mk, mk_add] <;>
    apply mk_congr <;> field_simp <;> ring

end pos

/-- **The balanced year-shock cross term with MINQUE forms.** `crossTerm_yearShock_balanced`
holds unchanged when `(c, τ², s²)` are fitted by MINQUE at the true `K` (`Qₖ = RVₖR`, REML's
first step) instead of the ANOVA forms: the MINQUE forms are an invertible recombination of
the ANOVA ones (`minqueForms_bal`), so the estimator is the same (`Core.hendersonKnown_recombine`).
`2E[AB] = −(2(J − 1)/J²) z²(1 − z) ν (κ_u + κ_e/T)`. -/
theorem crossTerm_yearShock_balanced_minque [Nonempty J] [Nonempty T] {Ω : Type*}
    [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {β : Unit → ℝ} {w c τ2 s2 v : ℝ} (hw : 0 < w) (hc : 0 ≤ c) (hτ : 0 < τ2) (hs : 0 < s2)
    (hJ : 2 ≤ Fintype.card J) (hT : 2 ≤ Fintype.card T) (i : J)
    (Tg : Core.Target (K (fun _ _ => w) c τ2 s2) (τ2 • row i) v ones 1 β P)
    (hx : ∀ p, MeasureTheory.MemLp (Tg.x p) 4 P) (hY : MeasureTheory.MemLp Tg.Y 4 P)
    (c₄u c₄η c₄e : ℝ)
    (κ₄ : Option (J × T) → Option (J × T) → Option (J × T) → Option (J × T) → ℝ)
    (h4 : Cumulants.HasFourthCumulant Tg.joint (Core.jointMean ones 1 β)
      (Core.jointCov (K (fun _ _ => w) c τ2 s2) (τ2 • row i) v) κ₄ P)
    (h₄ : ∀ o₁ o₂ o₃ o₄, κ₄ o₁ o₂ o₃ o₄ = ∑ s, c4 c₄u c₄η (fun _ => c₄e) s
      * load i o₁ s * load i o₂ s * load i o₃ s * load i o₄ s) :
    let ν := s2 / (w * nT T)
    let z := τ2 / (τ2 + ν)
    let d := Core.blup (K (fun _ _ => w) c τ2 s2) ones (τ2 • row i) 1
    let g := fun l => Core.blupDeriv (K (fun _ _ => w) c τ2 s2) (V (fun _ _ => w) l) ones
      (τ2 • row i) (dir i l) 1
    2 * ∫ ω, (Core.portLin Tg.x d ω - Tg.Y ω)
        * ∑ l, (Core.hendersonKnown
            (Model.minqueForms (K (fun _ _ => w) c τ2 s2) ones (V (fun _ _ => w)))
            (V (fun _ _ => w)) 0 (fun p => Tg.x p ω) l
          - par c τ2 s2 l) * Core.portLin Tg.x (g l) ω ∂P
      = -(2 * (nJ J - 1) / nJ J ^ 2) * z ^ 2 * (1 - z) * ν
          * (c₄u / τ2 ^ 2 + c₄e * w ^ 2 / s2 ^ 2 / nT T) := by
  rw [minqueForms_bal hw hc hτ hs, Core.hendersonKnown_recombine (mBal_det hw hc hτ hs)]
  exact crossTerm_yearShock_balanced hw hc hτ hs hJ hT i Tg hx hY c₄u c₄η c₄e κ₄ h4 h₄

end balanced

end Credibility.YearShock
