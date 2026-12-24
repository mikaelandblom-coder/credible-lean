import Credibility.Price.CrossedTotals
import Credibility.Price.WorkingBound
/-!
# How much crossed factors can cost against the tariff (Finding 166) [E]

Cells `x`, any number of crossed factors `f` with variances `θ f`; two cells covary by the variances of the factors whose level they share
(`sharedVar`). The rule for one cell is built on working variances `θ'` with `θ' ≤ θ ≤ ρθ'`, its noise is right, the tariff is known.

* `predMse_shared_le_tariff`: its error is at most `(1 + ρ)²/(4ρ)` times the tariff's, for any number of factors and any set of cells; at a factor two `9/8`.
  A case of Finding 152 (`predMse_blup_working_le`).
* `exists_lt_predMse_many_factors`: at a factor two no smaller constant holds. `3q + 1` factors, `5q²` cells in each of `3q` groups: group `a` shares only
  factor `a` with the target, one more factor is shared by all observed cells but not by the target, so only contrasts between the groups are usable, and
  those carry no signal; `q` of the factors are given half their variance, and the rule sees a signal.

The portfolio in the second theorem is a corner: many factors, each seen by the target through its own large group. With three factors the loss of this design stays
near one per cent (`CrossedTotals.lean` has the proof that no range at all is safe there).
-/

open Matrix Finset

namespace Credibility
namespace Core

section Many

variable {F C Λ : Type*} [Fintype F] [DecidableEq Λ]

/-- Crossed factors, any number: factor `f` has variance `θ f` and gives cell `x` the level `lev f x`; the covariance of two cells is the sum of the
variances of the factors whose level they share. -/
def sharedVar (θ : F → ℝ) (lev : F → C → Λ) (x y : C) : ℝ := ∑ f, if lev f x = lev f y then θ f else 0

end Many

section Cap

variable {F O Λ : Type*} [Fintype F] [Fintype O] [DecidableEq O] [Fintype Λ] [DecidableEq Λ] {lev : F → Option O → Λ} {v : O → ℝ}

/-- The table of the observed cells: the factors they share plus their own noise `v`. -/
def sharedTable (θ : F → ℝ) (lev : F → Option O → Λ) (v : O → ℝ) : Matrix O O ℝ :=
  (Matrix.of fun x y => sharedVar θ lev (some x) (some y)) + diagonal v

omit [Fintype O] [Fintype Λ] in
lemma jointCov_shared (θ : F → ℝ) :
    jointCov (sharedTable θ lev v) (fun x => sharedVar θ lev (some x) none) (∑ f, θ f)
      = (∑ f, θ f • Model.sameGroup (lev f)) + diagonal fun x => x.elim 0 v := by
  ext x y
  have e : ∀ x y : Option O, (∑ f, θ f • Model.sameGroup (lev f)) x y = sharedVar θ lev x y := fun x y => by
    simp [Matrix.sum_apply, Model.sameGroup, sharedVar]
  rw [Matrix.add_apply, e]
  cases x <;> cases y
  · simp [jointCov, sharedVar]
  · simp [jointCov, sharedVar, eq_comm]
  · simp [jointCov]
  · simp [jointCov, sharedTable, diagonal_apply]

/-- **The cap, any number of crossed factors, any cells** (from `predMse_blup_working_le`): true over working variances between 1 and `ρ` and right noise
cost at most a factor `(1 + ρ)²/(4ρ)` on the *tariff's* error; at a factor two `9/8`. -/
theorem predMse_shared_le_tariff {θ θ' : F → ℝ} {ρ : ℝ} (hρ : 1 ≤ ρ) (h0 : ∀ f, 0 ≤ θ' f) (h1 : ∀ f, θ' f ≤ θ f) (h2 : ∀ f, θ f ≤ ρ * θ' f)
    (hv : ∀ x, 0 < v x) {d : O → ℝ} (hd : sharedTable θ' lev v *ᵥ d = fun x => sharedVar θ' lev (some x) none) :
    4 * ρ * predMse (sharedTable θ lev v) (fun x => sharedVar θ lev (some x) none) (∑ f, θ f) d ≤ (1 + ρ) ^ 2 * ∑ f, θ f := by
  have pd : ∀ t : F → ℝ, (∀ f, 0 ≤ t f) → (sharedTable t lev v).PosDef := fun t ht => by
    have e : (Matrix.of fun x y => sharedVar t lev (some x) (some y)) = ∑ f, t f • Model.sameGroup fun x => lev f (some x) := by
      ext x y; simp [Matrix.sum_apply, Model.sameGroup, sharedVar]
    rw [sharedTable, e]
    exact PosDef.posSemidef_add (posSemidef_sum _ fun f _ => (Model.sameGroup_posSemidef _).smul (ht f)) (PosDef.diagonal hv)
  have quad : ∀ (t : F → ℝ) (p : Option O → ℝ), p ⬝ᵥ (jointCov (sharedTable t lev v) (fun x => sharedVar t lev (some x) none) (∑ f, t f) *ᵥ p)
      = ∑ f, t f * (p ⬝ᵥ (Model.sameGroup (lev f) *ᵥ p)) + p ⬝ᵥ ((diagonal fun x => x.elim 0 v) *ᵥ p) := fun t p => by
    rw [jointCov_shared, add_mulVec, dotProduct_add, sum_mulVec, dotProduct_sum]
    simp only [smul_mulVec, dotProduct_smul, smul_eq_mul]
  have nz : ∀ p : Option O → ℝ, 0 ≤ p ⬝ᵥ ((diagonal fun x => x.elim 0 v) *ᵥ p) := fun p => by
    simp only [dotProduct, mulVec_diagonal]
    refine sum_nonneg fun x _ => ?_
    have : 0 ≤ (x.elim 0 v : ℝ) := by cases x <;> simp [(hv _).le]
    nlinarith [mul_nonneg this (sq_nonneg (p x))]
  have sg : ∀ (f : F) (p : Option O → ℝ), 0 ≤ p ⬝ᵥ (Model.sameGroup (lev f) *ᵥ p) := fun f p => by
    simpa using (Model.sameGroup_posSemidef (lev f)).dotProduct_mulVec_nonneg p
  have h0' : ∀ f, 0 ≤ θ f := fun f => (h0 f).trans (h1 f)
  have K' := pd θ' h0
  have K := pd θ h0'
  set X : Matrix O (Fin 0) ℝ := 0 with hX
  have iX : Function.Injective X.mulVec := fun a b _ => Subsingleton.elim a b
  have bl : ∀ {M : Matrix O O ℝ} (_ : M.PosDef) (l : O → ℝ), blup M X l 0 = M⁻¹ *ᵥ l := fun _ l => by simp [blup, hX]
  have ed : blup (sharedTable θ' lev v) X (fun x => sharedVar θ' lev (some x) none) 0 = d := by
    rw [bl K', ← hd, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 K'.det_pos.ne'), one_mulVec]
  have main := predMse_blup_working_le K K' iX (ℓ := fun x => sharedVar θ lev (some x) none) (ℓ' := fun x => sharedVar θ' lev (some x) none)
    (v := ∑ f, θ f) (v' := ∑ f, θ' f) 0 (a := 1) (A := ρ) zero_le_one (by linarith)
    (by rw [← padVec_dotProduct_jointCov, quad]; exact add_nonneg (sum_nonneg fun f _ => mul_nonneg (h0 f) (sg f _)) (nz _))
    (fun w s _ => by
      rw [quad, quad, one_mul]
      exact add_le_add (sum_le_sum fun f _ => mul_le_mul_of_nonneg_right (h1 f) (sg f _)) le_rfl)
    (fun w s _ => by
      rw [quad, quad, mul_add, mul_sum]
      refine add_le_add (sum_le_sum fun f _ => ?_) (le_mul_of_one_le_left (nz _) hρ)
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (h2 f) (sg f _))
  have opt := predMse_eq_blup_add K iX (fun x => sharedVar θ lev (some x) none) (∑ f, θ f) (d := 0) 0 (Subsingleton.elim _ _)
  have p0 := K.posSemidef.dotProduct_mulVec_nonneg ((0 : O → ℝ) - blup (sharedTable θ lev v) X (fun x => sharedVar θ lev (some x) none) 0)
  rw [star_trivial] at p0
  have t0 : predMse (sharedTable θ lev v) (fun x => sharedVar θ lev (some x) none) (∑ f, θ f) 0 = ∑ f, θ f := by simp [predMse]
  rw [ed] at main
  rw [mul_one] at main
  refine main.trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))

end Cap

section Design

variable {G I : Type*} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]

/-- The design: one factor per group and one more. The cells of group `a` share the target's level of factor `a`; the last factor has one level for
every observed cell and another for the target (`none`); all other levels are a cell's own. -/
def designLev : Option G → Option (G × I) → Option (Option (G × I))
  | some _, none => none
  | some a, some (b, i) => if a = b then none else some (some (b, i))
  | none, none => none
  | none, some _ => some none

omit [Fintype I] in
lemma sharedVar_target (θ : Option G → ℝ) (a : G) (i : I) : sharedVar θ designLev (some (a, i)) none = θ (some a) := by
  simp only [sharedVar, Fintype.sum_option, designLev]
  simp only [reduceCtorEq, ite_false, zero_add]
  rw [sum_eq_single a]
  · simp
  · intro b _ h; simp [h]
  · simp

omit [Fintype I] in
lemma sharedVar_cells (θ : Option G → ℝ) (x y : G × I) : sharedVar θ designLev (some x) (some y)
    = θ none + (if x.1 = y.1 then θ (some x.1) else 0) + if x = y then (∑ a, θ (some a)) - θ (some x.1) else 0 := by
  obtain ⟨a, i⟩ := x
  obtain ⟨b, j⟩ := y
  simp only [sharedVar, Fintype.sum_option, designLev, ite_true]
  rw [add_assoc]
  congr 1
  by_cases h : a = b
  · subst h
    by_cases hij : i = j
    · subst hij; simp
    · have : ((a, i) : G × I) ≠ (a, j) := fun h => hij (Prod.ext_iff.1 h).2
      simp only [ite_true, this, ite_false, add_zero]
      rw [sum_eq_single a]
      · simp
      · intro c _ hc; simp [hc, hij]
      · simp
  · have : ((a, i) : G × I) ≠ (b, j) := fun h' => h (Prod.ext_iff.1 h').1
    simp only [h, this, ite_false, add_zero]
    refine sum_eq_zero fun c _ => ?_
    by_cases h1 : c = a
    · subst h1; simp [h]
    · by_cases h2 : c = b
      · subst h2; simp [h1]
      · simp [h1, h2, h]

/-- The table times weights that are equal inside each group. -/
lemma sharedTable_mulVec (θ : Option G → ℝ) (v : G → ℝ) (D : G → ℝ) (x : G × I) :
    (sharedTable θ (designLev (I := I)) (fun x => v x.1) *ᵥ fun x => D x.1) x
      = θ none * ((Fintype.card I : ℝ) * ∑ a, D a) + (Fintype.card I : ℝ) * (θ (some x.1) * D x.1)
        + ((∑ a, θ (some a)) - θ (some x.1) + v x.1) * D x.1 := by
  have e : (sharedTable θ (designLev (I := I)) (fun x => v x.1) *ᵥ fun x => D x.1) x = ∑ y : G × I, (θ none * D y.1 + (if x.1 = y.1 then θ (some x.1) * D y.1 else 0)
      + if x = y then ((∑ a, θ (some a)) - θ (some x.1)) * D y.1 else 0) + v x.1 * D x.1 := by
    rw [sharedTable, add_mulVec, Pi.add_apply, mulVec_diagonal]
    congr 1
    refine sum_congr rfl fun y _ => ?_
    change sharedVar θ designLev (some x) (some y) * D y.1 = _
    rw [sharedVar_cells, add_mul, add_mul, ite_mul, ite_mul, zero_mul]
  rw [e, sum_add_distrib, sum_add_distrib, sum_ite_eq, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [sum_const, card_univ, nsmul_eq_mul, mem_univ, ite_true, ← mul_sum, sum_ite_eq]
  ring

/-- The rule's error for weights equal inside each group. -/
lemma predMse_design (θ : Option G → ℝ) (v : G → ℝ) (D : G → ℝ) (s : ℝ) :
    predMse (sharedTable θ (designLev (I := I)) (fun x => v x.1)) (fun x => sharedVar θ (designLev (I := I)) (some x) none) s (fun x => D x.1)
      = θ none * ((Fintype.card I : ℝ) * ∑ a, D a) ^ 2 + ∑ a, θ (some a) * ((Fintype.card I : ℝ) * D a) ^ 2
        + (Fintype.card I : ℝ) * ∑ a, ((∑ b, θ (some b)) - θ (some a) + v a) * D a ^ 2
        - 2 * ((Fintype.card I : ℝ) * ∑ a, θ (some a) * D a) + s := by
  have e1 : (fun x : G × I => D x.1) ⬝ᵥ (sharedTable θ (designLev (I := I)) (fun x => v x.1) *ᵥ fun x => D x.1)
      = (Fintype.card I : ℝ) * ∑ a, D a * (θ none * ((Fintype.card I : ℝ) * ∑ a, D a) + (Fintype.card I : ℝ) * (θ (some a) * D a)
        + ((∑ b, θ (some b)) - θ (some a) + v a) * D a) := by
    simp only [dotProduct, sharedTable_mulVec, Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul, mul_sum]
  have e2 : (fun x : G × I => D x.1) ⬝ᵥ (fun x => sharedVar θ (designLev (I := I)) (some x) none) = (Fintype.card I : ℝ) * ∑ a, θ (some a) * D a := by
    simp only [dotProduct]
    rw [Fintype.sum_prod_type]
    simp only [sharedVar_target, sum_const, card_univ, nsmul_eq_mul, mul_sum]
    exact sum_congr rfl fun a _ => by ring
  have e3 : ∀ A : ℝ, ∑ a, D a * (A + (Fintype.card I : ℝ) * (θ (some a) * D a) + ((∑ b, θ (some b)) - θ (some a) + v a) * D a)
      = A * ∑ a, D a + (Fintype.card I : ℝ) * ∑ a, θ (some a) * D a ^ 2 + ∑ a, ((∑ b, θ (some b)) - θ (some a) + v a) * D a ^ 2 := fun A => by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun a _ => by ring
  have e4 : ∑ a, θ (some a) * ((Fintype.card I : ℝ) * D a) ^ 2 = (Fintype.card I : ℝ) ^ 2 * ∑ a, θ (some a) * D a ^ 2 := by
    rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
  rw [predMse, e1, e2, e3, e4]
  ring

/-- Two thirds of the factors have the right working variance 1, one third half of it; the last factor is right. -/
noncomputable def workVar (q : ℕ) (κ : ℝ) : Option (Fin 3 × Fin q) → ℝ
  | none => κ
  | some a => if a.1 = 2 then 1 / 2 else 1

/-- The true variances: all 1, the last factor `κ`. -/
def trueVar (q : ℕ) (κ : ℝ) : Option (Fin 3 × Fin q) → ℝ
  | none => κ
  | some _ => 1

/-- The design with `3q + 1` factors, `5q²` cells in each of `3q` groups. The rule's error is at least `27q/8 − 10`, the tariff's at most `3q + 1`. -/
lemma design_loss {q : ℕ} (hq : 2 ≤ q) : ∃ (κ : ℝ) (v : Fin 3 × Fin q → ℝ) (d : (Fin 3 × Fin q) × Fin (5 * q ^ 2) → ℝ), 0 < κ ∧ κ ≤ 1 ∧ (∀ a, 0 < v a) ∧
    sharedTable (workVar q κ) (designLev (I := Fin (5 * q ^ 2))) (fun x => v x.1) *ᵥ d = (fun x => sharedVar (workVar q κ) designLev (some x) none) ∧
    27 * (q : ℝ) / 8 - 10 ≤ predMse (sharedTable (trueVar q κ) (designLev (I := Fin (5 * q ^ 2))) (fun x => v x.1)) (fun x => sharedVar (trueVar q κ) designLev (some x) none)
      (∑ f, trueVar q κ f) d := by
  have q2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have q0 : (0 : ℝ) < q := by linarith
  set u : ℝ := 1 / q with hu
  have u0 : 0 < u := by positivity
  have uq : u * q = 1 := div_mul_cancel₀ _ q0.ne'
  have u2 : u ≤ 1 / 2 := by rw [hu]; exact one_div_le_one_div_of_le two_pos q2
  set g : ℝ := (1 + u)⁻¹ with hg
  have g0 : 0 < g := by positivity
  have eg : g * (1 + u) = 1 := inv_mul_cancel₀ (by positivity)
  set l : ℝ := 3 / 4 - u with hl
  set κ : ℝ := l * (1 + u) / 4 with hκ
  set N : ℝ := 5 * q ^ 2 with hN
  have N0 : 0 < N := by positivity
  set D : Fin 3 × Fin q → ℝ := fun a => (if a.1 = 2 then 1 - 2 * l else 1 - l) * g / N with hD
  set v : Fin 3 × Fin q → ℝ := fun a => if a.1 = 2 then 1 / 2 else 5 / 2 * q + 1 with hv
  have cN : ((Fintype.card (Fin (5 * q ^ 2)) : ℕ) : ℝ) = N := by simp [hN]
  have S : ∀ f : Fin 3 → ℝ, ∑ a : Fin 3 × Fin q, f a.1 = q * (f 0 + f 1 + f 2) := fun f => by
    rw [Fintype.sum_prod_type]; simp [Fin.sum_univ_three]; ring
  have sD : N * ∑ a, D a = 4 * g := by
    rw [S fun t => (if t = 2 then 1 - 2 * l else 1 - l) * g / N]
    simp only [Fin.isValue, ite_true, show ((0 : Fin 3) = 2) = False by decide, show ((1 : Fin 3) = 2) = False by decide, ite_false]
    have : ∀ N l g : ℝ, N ≠ 0 → N * (q * ((1 - l) * g / N + (1 - l) * g / N + (1 - 2 * l) * g / N)) = q * (3 - 4 * l) * g := fun N l g h => by
      field_simp; ring
    rw [this _ _ _ N0.ne', hl]
    linear_combination (4 * g) * uq
  have sw : ∑ a, workVar q κ (some a) = 5 / 2 * q := by
    refine (S fun t => if t = 2 then 1 / 2 else 1).trans ?_
    simp only [Fin.isValue, ite_true, show ((0 : Fin 3) = 2) = False by decide, show ((1 : Fin 3) = 2) = False by decide, ite_false]
    ring
  have κg : κ * (4 * g) = l := by rw [hκ]; linear_combination l * eg
  have l0 : 0 < l := by rw [hl]; linarith
  have κ0 : 0 < κ := by positivity
  have κ1 : κ ≤ 1 := by rw [hκ, hl]; nlinarith
  refine ⟨κ, v, fun x => D x.1, κ0, κ1, fun a => ?_, ?_, ?_⟩
  · simp only [hv]; split_ifs <;> positivity
  · funext x
    rw [sharedTable_mulVec, sharedVar_target, cN, sD, sw]
    have e : N * u = 5 * q := by rw [hN]; linear_combination 5 * q * uq
    have k0 : N * D x.1 = (if x.1.1 = 2 then 1 - 2 * l else 1 - l) * g := by simp only [hD]; field_simp
    have k1 : 5 * q * D x.1 = u * (N * D x.1) := by rw [← e]; ring
    simp only [workVar, hv]
    split_ifs with h
    · rw [ite_eq_left h] at k0
      linear_combination κg + (1 / 2) * k0 + (1 / 2) * k1 + (1 / 2) * u * k0 + (1 / 2) * (1 - 2 * l) * eg
    · rw [ite_eq_right h] at k0
      linear_combination κg + k0 + k1 + u * k0 + (1 - l) * eg
  · rw [predMse_design, cN]
    simp only [trueVar, one_mul, Fintype.sum_option, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, mul_one]
    rw [sD]
    have h1 : ∑ a, (N * D a) ^ 2 = q * ((1 - l) ^ 2 * 2 + (1 - 2 * l) ^ 2) * g ^ 2 := by
      have : ∀ a, (N * D a) ^ 2 = (fun t : Fin 3 => ((if t = 2 then 1 - 2 * l else 1 - l) * g) ^ 2) a.1 := fun a => by
        simp only [hD]; congr 1; field_simp
      rw [sum_congr rfl fun a _ => this a, S fun t : Fin 3 => ((if t = 2 then 1 - 2 * l else 1 - l) * g) ^ 2]
      simp only [Fin.isValue, ite_true, show ((0 : Fin 3) = 2) = False by decide, show ((1 : Fin 3) = 2) = False by decide, ite_false]
      ring
    have h2 : 0 ≤ N * ∑ a, (((3 : ℕ) : ℝ) * q - 1 + v a) * D a ^ 2 := by
      refine mul_nonneg N0.le (sum_nonneg fun a _ => mul_nonneg ?_ (sq_nonneg _))
      have : 0 < v a := by simp only [hv]; split_ifs <;> positivity
      push_cast; linarith
    rw [h1]
    have g1 : g ≤ 1 := by nlinarith
    have g2 : 1 - 2 * u ≤ g ^ 2 := by nlinarith [mul_pos u0 u0, mul_pos g0 u0]
    have h3 : (1 - l) ^ 2 * 2 + (1 - 2 * l) ^ 2 = 3 / 8 - u + 6 * u ^ 2 := by rw [hl]; ring
    have h4 : 3 / 8 * q - 7 / 4 ≤ q * ((1 - l) ^ 2 * 2 + (1 - 2 * l) ^ 2) * g ^ 2 := by
      rw [h3]
      have h5 : 0 ≤ 3 / 8 - u + 6 * u ^ 2 := by nlinarith [sq_nonneg (u - 1 / 12)]
      have h6 := mul_le_mul_of_nonneg_left g2 (mul_nonneg q0.le h5)
      refine le_trans (le_of_sub_nonneg ?_) h6
      have : (q : ℝ) * (3 / 8 - u + 6 * u ^ 2) * (1 - 2 * u) - (3 / 8 * q - 7 / 4) = (u * q) * (-1 + 6 * u - 3 / 4 + 2 * u - 12 * u ^ 2) + 7 / 4 := by ring
      rw [this, uq]; nlinarith
    push_cast
    have h7 : 0 < κ * (4 * g) ^ 2 := by positivity
    push_cast at h2
    linarith

/-- **When the noise is right and variances are understated by at most a factor two, the largest loss is one eighth of the tariff's error** (Finding 166). For every `c < 9/8` there is a portfolio with crossed factors in which
every working variance is the true one or half of it, the noise is right, and one cell's rule has more than `c` times the tariff's error.
(`predMse_shared_le_tariff`: never more than `9/8` times, for any number of factors and any cells.) -/
theorem exists_lt_predMse_many_factors {c : ℝ} (hc : c < 9 / 8) :
    ∃ (F O Λ : Type) (_ : Fintype F) (_ : Fintype O) (_ : DecidableEq O) (_ : Fintype Λ) (_ : DecidableEq Λ) (lev : F → Option O → Λ) (θ θ' : F → ℝ) (v : O → ℝ) (d : O → ℝ),
      (∀ f, 0 < θ' f ∧ θ' f ≤ θ f ∧ θ f ≤ 2 * θ' f) ∧ (∀ x, 0 < v x) ∧
      sharedTable θ' lev v *ᵥ d = (fun x => sharedVar θ' lev (some x) none) ∧
      c * ∑ f, θ f < predMse (sharedTable θ lev v) (fun x => sharedVar θ lev (some x) none) (∑ f, θ f) d := by
  obtain ⟨q, hq⟩ := exists_nat_ge (max 2 (4 / (9 / 8 - c)))
  have h2 : (2 : ℝ) ≤ q := (le_max_left _ _).trans hq
  have h3 : 4 / (9 / 8 - c) ≤ q := (le_max_right _ _).trans hq
  have hη : 0 < 9 / 8 - c := by linarith
  rw [div_le_iff₀ hη] at h3
  obtain ⟨κ, v, d, k0, k1, v0, hd, hl⟩ := design_loss (q := q) (by exact_mod_cast h2)
  refine ⟨Option (Fin 3 × Fin q), (Fin 3 × Fin q) × Fin (5 * q ^ 2), _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, designLev,
    trueVar q κ, workVar q κ, fun x => v x.1, d, fun f => ?_, fun x => v0 _, hd, lt_of_lt_of_le ?_ hl⟩
  · cases f with
    | none => exact ⟨k0, le_rfl, by simp only [trueVar, workVar]; linarith⟩
    | some a => simp only [trueVar, workVar]; split_ifs <;> norm_num
  · have e : ∑ f, trueVar q κ f = κ + 3 * q := by simp [trueVar]
    rw [e]
    rcases le_total c 0 with h | h
    · nlinarith
    · nlinarith

end Design

end Core
end Credibility
