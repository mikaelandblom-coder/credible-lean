import Credibility.Reserving.BenktanderPooled
import Credibility.Fitting.CrossedPoolWeights
/-!
# The rank-one forms of Finding 78 read the level (Finding 80, T2)

Moment layer for `BenktanderPooled.lean`. A rank-one form `rk1 x y y' u v` estimates
`Xₓ(uX_y - vX_{y'})`. Finding 78 chooses the contrast `uX_y - vX_{y'}` free of the level
(`u m_y = v m_{y'}` for the mean `m`, e.g. `QD = 0`), so the estimate is unbiased whatever the
level; but the first factor `Xₓ` still carries its mean `mₓ`. With data `X = m + ε`:

* `quad_rk1_add`, `quad_rk1_add_mulVec`: `quad Q X = quad Q ε + mₓ(uε_y - vε_{y'})`, pointwise:
  the estimate is the level-free one plus the cell's own mean times a contrast of noise;
* `covQuad_rk1Sym`, `quadCovTable_rk1Sym`: in the covariance table of such forms
  (`Cumulants.covQuad`, symmetric noise: third cumulants zero) the level adds exactly
  `m_{xₖ}m_{x_l}·cₖᵀCc_l`, `cₖ` the forms' contrasts;
* `variance_quad_rk1_add_mulVec`: for random noise with zero third moments,
  `Var(quad Q X) = Var(quad Q ε) + mₓ²·Var(uε_y - vε_{y'})`, so the variance is at least
  `mₓ²·Var(uε_y - vε_{y'})` (`le_variance_quad_rk1_add_mulVec`), and
  `tendsto_variance_quad_rk1_smul`: it grows without bound in the level when that contrast has
  positive variance and `mₓ ≠ 0`.

Forms invariant on both sides (`QD = 0`, `DᵀQ = 0`, MINQUE's) have no such term
(`Model.quad_add_mulVec_of_invariant`, Finding 80 T1). Only moments up to order four, and zero
third moments of the noise, are assumed.
-/

open MeasureTheory ProbabilityTheory Finset Matrix Filter

namespace Credibility

namespace Cumulants

/-- With zero third cumulants the mean enters `covQuad` only through `4(Am)ᵀC(Bm)`. -/
lemma covQuad_zero_three {ι : Type*} [Fintype ι] (A B C : Matrix ι ι ℝ) (m : ι → ℝ)
    (κ₄ : ι → ι → ι → ι → ℝ) :
    covQuad A B C m (fun _ _ _ => 0) κ₄
      = covQuad A B C 0 (fun _ _ _ => 0) κ₄ + 4 * (A *ᵥ m) ⬝ᵥ (C *ᵥ (B *ᵥ m)) := by
  simp [covQuad]; ring

end Cumulants

namespace Factor

variable {J T : Type*} [DecidableEq J] [DecidableEq T] [Fintype J] [Fintype T]

/-- The contrast `u e_y - v e_{y'}` that a rank-one form pairs with its cell. -/
def rk1Contrast (y y' : J × T) (u v : ℝ) : J × T → ℝ := fun b =>
  (if b = y then u else 0) - (if b = y' then v else 0)

omit [Fintype J] [Fintype T] in
lemma rk1_eq_ite (x y y' : J × T) (u v : ℝ) (a b : J × T) :
    rk1 x y y' u v a b = if a = x then rk1Contrast y y' u v b else 0 := rfl

/-- Pairing the contrast with a vector reads two of its entries. -/
lemma rk1Contrast_dotProduct (y y' : J × T) (u v : ℝ) (m : J × T → ℝ) :
    rk1Contrast y y' u v ⬝ᵥ m = u * m y - v * m y' := by
  simp [rk1Contrast, dotProduct, sub_mul, sum_sub_distrib, ite_mul]

/-- `quad` of a rank-one form is the cell times the contrast. -/
lemma quad_rk1 (x y y' : J × T) (u v : ℝ) (X : J × T → ℝ) :
    Model.quad (rk1 x y y' u v) X = X x * (u * X y - v * X y') := by
  simp only [Model.quad, rk1_eq_ite, ite_mul, zero_mul]
  rw [Finset.sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)]
  simp only [ite_true]
  rw [← rk1Contrast_dotProduct, dotProduct, mul_sum]
  exact sum_congr rfl fun b _ => by ring

/-- **A rank-one form reads the level of its cell** (Finding 80, T2): if the contrast is free of
the mean (`u m_y = v m_{y'}`), then at `X = m + ε` the estimate is the one at `ε` plus the
cell's mean times the contrast of the noise, `mₓ(uε_y - vε_{y'})`. -/
theorem quad_rk1_add {x y y' : J × T} {u v : ℝ} {m : J × T → ℝ} (hm : u * m y = v * m y')
    (ε : J × T → ℝ) :
    Model.quad (rk1 x y y' u v) (m + ε)
      = Model.quad (rk1 x y y' u v) ε + m x * (u * ε y - v * ε y') := by
  rw [quad_rk1, quad_rk1]
  simp only [Pi.add_apply]
  linear_combination (m x + ε x) * hm

/-- A rank-one form annihilating the design (`QD = 0`) has a contrast free of every mean
`Dβ`. -/
lemma rk1_contrast_mulVec_eq {B : Type*} [Fintype B] {D : Matrix (J × T) B ℝ}
    {x y y' : J × T} {u v : ℝ} (hQD : rk1 x y y' u v * D = 0) (β : B → ℝ) :
    u * (D *ᵥ β) y = v * (D *ᵥ β) y' := by
  have hrow : ∀ i, u * D y i - v * D y' i = 0 := fun i => by
    have h := congrFun (congrFun hQD x) i
    simp only [Matrix.mul_apply, rk1_eq_ite, ite_true, Matrix.zero_apply] at h
    rw [← h]
    simp [rk1Contrast, sub_mul, sum_sub_distrib, ite_mul]
  have : u * (D *ᵥ β) y - v * (D *ᵥ β) y' = ∑ i, (u * D y i - v * D y' i) * β i := by
    simp only [mulVec, dotProduct, mul_sum, sub_mul, sum_sub_distrib]
    congr 1 <;> exact sum_congr rfl fun i _ => by ring
  simp only [hrow, zero_mul, sum_const_zero] at this
  linarith

/-- **Finding 80, T2, with the design**: for `rk1 x y y' u v` with `QD = 0` (Finding 78's forms,
`rk1_mul_levelPattern`) and data `X = Dβ + ε`, `quad Q X = quad Q ε + mₓ(uε_y - vε_{y'})`,
`m = Dβ`. -/
theorem quad_rk1_add_mulVec {B : Type*} [Fintype B] {D : Matrix (J × T) B ℝ}
    {x y y' : J × T} {u v : ℝ} (hQD : rk1 x y y' u v * D = 0) (β : B → ℝ) (ε : J × T → ℝ) :
    Model.quad (rk1 x y y' u v) (D *ᵥ β + ε)
      = Model.quad (rk1 x y y' u v) ε + (D *ᵥ β) x * (u * ε y - v * ε y') :=
  quad_rk1_add (rk1_contrast_mulVec_eq hQD β) ε

/-! ### The covariance table -/

/-- The symmetric matrix of a rank-one form, `(Q + Qᵀ)/2`. -/
noncomputable def rk1Sym (x y y' : J × T) (u v : ℝ) : Matrix (J × T) (J × T) ℝ :=
  Matrix.of fun a b => (rk1 x y y' u v a b + rk1 x y y' u v b a) / 2

omit [Fintype J] [Fintype T] in
lemma rk1Sym_symm (x y y' : J × T) (u v : ℝ) (a b : J × T) :
    rk1Sym x y y' u v b a = rk1Sym x y y' u v a b := by
  simp only [rk1Sym, Matrix.of_apply]; ring

/-- The symmetric matrix gives the same estimate. -/
lemma sum_rk1Sym (x y y' : J × T) (u v : ℝ) (X : J × T → ℝ) :
    ∑ a, ∑ b, rk1Sym x y y' u v a b * X a * X b = Model.quad (rk1 x y y' u v) X := by
  set Q := rk1 x y y' u v
  have hs : ∑ a, ∑ b, Q b a * X a * X b = ∑ a, ∑ b, Q a b * X a * X b := by
    rw [sum_comm]; exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  have : ∑ a, ∑ b, rk1Sym x y y' u v a b * X a * X b
      = (∑ a, ∑ b, Q a b * X a * X b + ∑ a, ∑ b, Q b a * X a * X b) / 2 := by
    simp only [rk1Sym, Matrix.of_apply, ← sum_add_distrib, sum_div]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  rw [this, hs]; unfold Model.quad; ring

/-- Applied to a mean with a level-free contrast, the symmetric matrix returns half the
cell's mean times the contrast. -/
lemma rk1Sym_mulVec {x y y' : J × T} {u v : ℝ} {m : J × T → ℝ} (hm : u * m y = v * m y') :
    rk1Sym x y y' u v *ᵥ m = (m x / 2) • rk1Contrast y y' u v := by
  funext a
  have h1 : ∑ b, rk1 x y y' u v a b * m b = if a = x then u * m y - v * m y' else 0 := by
    simp only [rk1_eq_ite, ite_mul, zero_mul]
    split_ifs
    · rw [← rk1Contrast_dotProduct, dotProduct]
    · simp
  have h2 : ∑ b, rk1 x y y' u v b a * m b = rk1Contrast y y' u v a * m x := by
    simp [rk1_eq_ite, ite_mul]
  have : (rk1Sym x y y' u v *ᵥ m) a
      = (∑ b, rk1 x y y' u v a b * m b + ∑ b, rk1 x y y' u v b a * m b) / 2 := by
    simp only [mulVec, dotProduct, rk1Sym, Matrix.of_apply, ← sum_add_distrib, sum_div]
    exact sum_congr rfl fun b _ => by ring
  rw [this, h1, h2, hm, sub_self, ite_self, Pi.smul_apply, smul_eq_mul]
  ring

/-- **The level in the covariance of two rank-one forms** (Finding 80, T2): with level-free
contrasts and symmetric noise (third cumulants zero), `cov(quad Qₖ X, quad Q_l X)` is its value
at mean zero plus `m_{xₖ}m_{x_l}·cₖᵀCc_l`. -/
theorem covQuad_rk1Sym {x y y' x₁ y₁ y₁' : J × T} {u v u₁ v₁ : ℝ} {m : J × T → ℝ}
    (hm : u * m y = v * m y') (hm₁ : u₁ * m y₁ = v₁ * m y₁')
    (C : Matrix (J × T) (J × T) ℝ) (κ₄ : J × T → J × T → J × T → J × T → ℝ) :
    Cumulants.covQuad (rk1Sym x y y' u v) (rk1Sym x₁ y₁ y₁' u₁ v₁) C m (fun _ _ _ => 0) κ₄
      = Cumulants.covQuad (rk1Sym x y y' u v) (rk1Sym x₁ y₁ y₁' u₁ v₁) C 0 (fun _ _ _ => 0) κ₄
        + m x * m x₁ * (rk1Contrast y y' u v ⬝ᵥ (C *ᵥ rk1Contrast y₁ y₁' u₁ v₁)) := by
  rw [Cumulants.covQuad_zero_three, rk1Sym_mulVec hm, rk1Sym_mulVec hm₁, mulVec_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- **The covariance table of Finding 78's forms** (Finding 80, T2): for rank-one forms with
level-free contrasts and symmetric noise, `quadCovTable` is its level-free value plus the table
`m_{xₖ}m_{x_l}·cₖᵀCc_l`; its diagonal adds `m_{xₖ}²·Var(cₖᵀε)` to each variance. -/
theorem quadCovTable_rk1Sym {I : Type*} [Fintype I] (x y y' : I → J × T) (u v : I → ℝ)
    {m : J × T → ℝ} (hm : ∀ k, u k * m (y k) = v k * m (y' k))
    (C : Matrix (J × T) (J × T) ℝ) (κ₄ : J × T → J × T → J × T → J × T → ℝ) :
    Cumulants.quadCovTable (fun k => rk1Sym (x k) (y k) (y' k) (u k) (v k)) C m
        (fun _ _ _ => 0) κ₄
      = Cumulants.quadCovTable (fun k => rk1Sym (x k) (y k) (y' k) (u k) (v k)) C 0
          (fun _ _ _ => 0) κ₄
        + Matrix.of fun k l => m (x k) * m (x l) *
          (rk1Contrast (y k) (y' k) (u k) (v k) ⬝ᵥ (C *ᵥ rk1Contrast (y l) (y' l) (u l) (v l))) := by
  ext k l
  simp only [Cumulants.quadCovTable, Matrix.add_apply, Matrix.of_apply]
  exact covQuad_rk1Sym (hm k) (hm l) C κ₄

/-! ### The variance for random noise -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **The variance of a rank-one estimate splits into a level-free part and the level's part**
(Finding 80, T2). Noise `ε` in `L⁴` with mean zero and zero third moments (e.g. symmetric), a
form `rk1 x y y' u v` with `QD = 0`, data `X = Dβ + ε`, `m = Dβ`:
`Var(quad Q X) = Var(quad Q ε) + mₓ²·Var(uε_y - vε_{y'})`. The first term is free of `β`. -/
theorem variance_quad_rk1_add_mulVec {B : Type*} [Fintype B] {D : Matrix (J × T) B ℝ}
    {x y y' : J × T} {u v : ℝ} (hQD : rk1 x y y' u v * D = 0) (β : B → ℝ)
    (ε : J × T → Ω → ℝ) (hε : ∀ i, MemLp (ε i) 4 P) (h0 : ∀ i, ∫ ω, ε i ω ∂P = 0)
    (h3 : ∀ i j k, ∫ ω, ε i ω * ε j ω * ε k ω ∂P = 0) :
    Var[fun ω => Model.quad (rk1 x y y' u v) (D *ᵥ β + fun i => ε i ω); P]
      = Var[fun ω => Model.quad (rk1 x y y' u v) (fun i => ε i ω); P]
        + (D *ᵥ β) x ^ 2 * Var[fun ω => u * ε y ω - v * ε y' ω; P] := by
  set Q := rk1 x y y' u v
  set c := rk1Contrast y y' u v
  have hlin : ∀ ω, u * ε y ω - v * ε y' ω = ∑ k, c k * ε k ω := fun ω => by
    have := rk1Contrast_dotProduct y y' u v (fun k => ε k ω)
    rw [dotProduct] at this; rw [this]
  have hF : (fun ω => Model.quad Q (fun i => ε i ω))
      = fun ω => ∑ a, ∑ b, rk1Sym x y y' u v a b * ε a ω * ε b ω :=
    funext fun ω => (sum_rk1Sym x y y' u v _).symm
  have hsplit : (fun ω => Model.quad Q (D *ᵥ β + fun i => ε i ω))
      = (fun ω => Model.quad Q (fun i => ε i ω))
        + fun ω => (D *ᵥ β) x * ∑ k, c k * ε k ω := by
    funext ω
    rw [Pi.add_apply, quad_rk1_add_mulVec hQD β, hlin]
  have hFL : MemLp (fun ω => Model.quad Q (fun i => ε i ω)) 2 P := by
    rw [hF]; exact Cumulants.memLp_quadForm hε _
  have hlinL : MemLp (fun ω => ∑ k, c k * ε k ω) 2 P :=
    memLp_finsetSum _ fun k _ => ((hε k).mono_exponent (by norm_num)).const_mul (c k)
  have hcov : cov[fun ω => Model.quad Q (fun i => ε i ω), fun ω => ∑ k, c k * ε k ω; P] = 0 := by
    rw [hF, Cumulants.covariance_quad_lin_of_cumulants ε (rk1Sym x y y' u v) _ 0
      (fun _ _ _ => 0) c (fun a b => rk1Sym_symm x y y' u v a b)
      (fun i => (hε i).mono_exponent (by norm_num)) (by simpa using h0) (fun _ _ => rfl)
      (by simpa using h3)]
    simp [Cumulants.covQuadLin]
  rw [hsplit, variance_add hFL (hlinL.const_mul _), covariance_const_mul_right, hcov,
    variance_const_mul]
  have : (fun ω => u * ε y ω - v * ε y' ω) = fun ω => ∑ k, c k * ε k ω := funext hlin
  rw [this]; ring

/-- **The variance is at least the level's part** `mₓ²·Var(uε_y - vε_{y'})`. -/
theorem le_variance_quad_rk1_add_mulVec {B : Type*} [Fintype B] {D : Matrix (J × T) B ℝ}
    {x y y' : J × T} {u v : ℝ} (hQD : rk1 x y y' u v * D = 0) (β : B → ℝ)
    (ε : J × T → Ω → ℝ) (hε : ∀ i, MemLp (ε i) 4 P) (h0 : ∀ i, ∫ ω, ε i ω ∂P = 0)
    (h3 : ∀ i j k, ∫ ω, ε i ω * ε j ω * ε k ω ∂P = 0) :
    (D *ᵥ β) x ^ 2 * Var[fun ω => u * ε y ω - v * ε y' ω; P]
      ≤ Var[fun ω => Model.quad (rk1 x y y' u v) (D *ᵥ β + fun i => ε i ω); P] := by
  rw [variance_quad_rk1_add_mulVec hQD β ε hε h0 h3]
  linarith [variance_nonneg (fun ω => Model.quad (rk1 x y y' u v) (fun i => ε i ω)) P]

/-- **The variance grows without bound in the level** (Finding 80, T2): scaling the level
`β ↦ sβ`, the variance of a rank-one estimate tends to infinity as `|s| → ∞`, if the cell's
mean `(Dβ)ₓ` is not zero and the contrast `uε_y - vε_{y'}` has positive variance. -/
theorem tendsto_variance_quad_rk1_smul {B : Type*} [Fintype B] {D : Matrix (J × T) B ℝ}
    {x y y' : J × T} {u v : ℝ} (hQD : rk1 x y y' u v * D = 0) (β : B → ℝ)
    (ε : J × T → Ω → ℝ) (hε : ∀ i, MemLp (ε i) 4 P) (h0 : ∀ i, ∫ ω, ε i ω ∂P = 0)
    (h3 : ∀ i j k, ∫ ω, ε i ω * ε j ω * ε k ω ∂P = 0) (hx : (D *ᵥ β) x ≠ 0)
    (hv : 0 < Var[fun ω => u * ε y ω - v * ε y' ω; P]) :
    Tendsto (fun s : ℝ =>
        Var[fun ω => Model.quad (rk1 x y y' u v) (D *ᵥ (s • β) + fun i => ε i ω); P])
      (cocompact ℝ) atTop := by
  have he : ∀ s : ℝ, Var[fun ω => Model.quad (rk1 x y y' u v) (D *ᵥ (s • β) + fun i => ε i ω); P]
      = Var[fun ω => Model.quad (rk1 x y y' u v) (fun i => ε i ω); P]
        + ((D *ᵥ β) x ^ 2 * Var[fun ω => u * ε y ω - v * ε y' ω; P]) * ‖s‖ ^ 2 := fun s => by
    rw [variance_quad_rk1_add_mulVec hQD (s • β) ε hε h0 h3, mulVec_smul, Pi.smul_apply,
      smul_eq_mul, Real.norm_eq_abs, sq_abs]
    ring
  simp only [he]
  refine tendsto_atTop_add_const_left _ _ (Tendsto.const_mul_atTop (by positivity) ?_)
  exact (tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop

end Factor

end Credibility
