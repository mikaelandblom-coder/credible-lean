import Credibility.Reserving.BenktanderCells
import Credibility.Fitting.FactorHenderson
/-!
# A plug-in best CL weight for a paid triangle (Finding 76, estimation)

`BenktanderCells.lean` gives the best weight of chain ladder against Bornhuetter–Ferguson in the
cell model, `Z* = p · seenᵀℓ / ((1 - p) · seenᵀK seen)` (`Factor.benktander_bestZ`), from known
second moments. Both moments are fixed linear combinations of entries of the covariance table:

* `seenᵀK seen = Σₚ,q seenₚ seen_q cov(X_{c p}, X_{c q})` (`seen_KL_seen_eq`),
* `seenᵀℓ = Σₚ,ₜ seenₚ bₜ cov(X_{c p}, X_{j₀t})` (`seen_ellL_eq`),

with `ℓ` reaching into the future cells `(j₀, t)`. So any unbiased estimator of the table's
parameters gives unbiased estimates of both, by plugging in: for a table linear in its parameters,
`Σᵢ aᵢ table(xᵢ, yᵢ)` evaluated at Henderson III / MINQUE's `θ̂` is unbiased for its true value,
whatever the fixed effects (`Model.henderson_plugIn_unbiased`). Henderson III reads only the cells
its forms touch (`Model.henderson_eq_of_support`): with forms supported on the observed cells the
estimate is a function of the triangle alone, even though the target needs the table on future
cells (the model carries it there).

**The factor model given its shape** `Γ = γΓ₀` (per-cohort loadings, `henderson_factor_unbiased`):
`seenCovHat`, `seenVarHat` are unbiased for `seenᵀℓ` and `seenᵀK seen`, and the plug-in
`ZHat = p · seenCovHat / ((1 - p) · seenVarHat)` is `Z*` with each moment replaced by an
unbiased estimate (`benktander_bestZ_plugIn`). The ratio itself is not unbiased, and its
denominator can be `≤ 0` on a given triangle; nothing here bounds its error.
**But not on a paid triangle** (Finding 77, `hendersonMat_triangle_det_eq_zero`): forms that
read only the observed cells see the tables only there (`Model.hendersonMat_det_eq_zero_of_support`);
the newest accident year is one cell, where `Cⱼⱼ` and `sⱼ²` (and `γλⱼ²`) share one entry, so the
system is singular for every shape, volume, design and choice of forms
(`hendersonMat_shape_det_eq_zero_of_const_on`). The per-cohort parameters are too many for a
triangle; a usable plug-in needs pooled parameters.
Distribution-free throughout.
-/

open Finset Matrix

namespace Credibility

namespace Model

section PlugIn

variable {J T L B : Type*} [Fintype J] [Fintype T] [Fintype L] [DecidableEq L] [Fintype B]

/-- **A linear combination of table entries, plugged in, is unbiased**: for a table
`ΣₗθₗVₗ`, invariant forms and a nonsingular Henderson system, `Σᵢ aᵢ table_θ̂(xᵢ, yᵢ)` is unbiased
for `Σᵢ aᵢ table_θ(xᵢ, yᵢ)`, for every `θ` and every fixed effect. -/
theorem henderson_plugIn_unbiased {ι : Type*} [Fintype ι] {Q V : L → Matrix (J × T) (J × T) ℝ}
    {D : Matrix (J × T) B ℝ} (hQ : ∀ k, Q k * D = 0) (hH : IsUnit (hendersonMat Q V).det)
    (θ : L → ℝ) (a : ι → ℝ) (x y : ι → J × T) :
    Core.UnbiasedMean (linTable V θ) D
      (fun X => ∑ i, a i * linTable V (henderson Q V X) (x i) (y i))
      (∑ i, a i * linTable V θ (x i) (y i)) := by
  refine (Core.UnbiasedMean.sum univ fun i _ =>
    (Core.UnbiasedMean.sum univ fun l _ =>
      (henderson_unbiased hQ hH θ l).const_mul (a i * V l (x i) (y i)))).congr
    (fun X => ?_) ?_ <;>
  · refine sum_congr rfl fun i _ => ?_
    simp only [Core.linCov, mul_sum]
    exact sum_congr rfl fun l _ => by ring

/-- **Henderson III reads only the cells its forms touch**: if every `Qₖ` vanishes outside the
observed cells (`Qₖ x y = 0` unless `obs x` and `obs y`), the estimate depends on the data only
through the observed cells. For a triangle: forms supported on the triangle give an estimate
from the triangle alone. -/
theorem henderson_eq_of_support {Q V : L → Matrix (J × T) (J × T) ℝ} {obs : J × T → Prop}
    (hQ : ∀ k x y, ¬ (obs x ∧ obs y) → Q k x y = 0) {X X' : J × T → ℝ}
    (hX : ∀ x, obs x → X x = X' x) : henderson Q V X = henderson Q V X' := by
  have h : (fun k => quad (Q k) X) = fun k => quad (Q k) X' := by
    funext k
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases hxy : obs x ∧ obs y
    · rw [hX x hxy.1, hX y hxy.2]
    · simp [hQ k x y hxy]
  show (hendersonMat Q V)⁻¹ *ᵥ (fun k => quad (Q k) X) = (hendersonMat Q V)⁻¹ *ᵥ fun k => quad (Q k) X'
  rw [h]

/-- **A dependence on the observed cells makes every system on them singular**: if every `Qₖ`
vanishes outside the observed cells and some `c ≠ 0` has `Σₗ cₗVₗ = 0` there, then `Hc = 0`.
The basis need only be dependent where the forms look (e.g. on a triangle). -/
theorem hendersonMat_det_eq_zero_of_support {Q V : L → Matrix (J × T) (J × T) ℝ}
    {obs : J × T → Prop} (hQ : ∀ k x y, ¬ (obs x ∧ obs y) → Q k x y = 0) {c : L → ℝ}
    (hc : c ≠ 0) (h : ∀ x y, obs x → obs y → linTable V c x y = 0) :
    (hendersonMat Q V).det = 0 :=
  exists_mulVec_eq_zero_iff.mp ⟨c, hc, by
    rw [hendersonMat_mulVec]
    funext k
    refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
    by_cases hxy : obs x ∧ obs y
    · rw [h x y hxy.1 hxy.2, mul_zero]
    · rw [hQ k x y hxy, zero_mul]⟩

end PlugIn

end Model

namespace Factor

variable {J T n B : Type*} [DecidableEq J] [DecidableEq T] [Fintype J] [Fintype T]
  [Fintype n] [DecidableEq n] [Fintype B] (M : Factor J T) (c : n → J × T)

omit [Fintype J] [Fintype T] [DecidableEq n] in
/-- `Var R = seenᵀK seen` as a combination of table entries over pairs of observed cells. -/
theorem seen_KL_seen_eq (L : J → T → ℝ) (j₀ : J) :
    seen c j₀ ⬝ᵥ (M.KL c L *ᵥ seen c j₀)
      = ∑ pq : n × n, seen c j₀ pq.1 * seen c j₀ pq.2
          * M.obsCovL L (c pq.1).1 (c pq.2).1 (c pq.1).2 (c pq.2).2 := by
  simp only [dotProduct, mulVec, KL, of_apply, Fintype.sum_prod_type, mul_sum]
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring

omit [Fintype J] [DecidableEq n] in
/-- `Cov(V, R) = seenᵀℓ` as a combination of table entries: observed cell against target cell. -/
theorem seen_ellL_eq (L : J → T → ℝ) (j₀ : J) (b : T → ℝ) :
    seen c j₀ ⬝ᵥ M.ellL c L j₀ b
      = ∑ pt : n × T, seen c j₀ pt.1 * b pt.2 * M.obsCovL L (c pt.1).1 j₀ (c pt.1).2 pt.2 := by
  simp only [dotProduct, ellL, Fintype.sum_prod_type, mul_sum]
  exact sum_congr rfl fun p _ => sum_congr rfl fun t _ => by ring

omit [Fintype J] [Fintype T] in
/-- The per-cohort table `covG 0` is `obsCov`. -/
theorem covG_zero_apply (x y : J × T) : M.covG 0 x y = M.obsCov x.1 y.1 x.2 y.2 := by
  simp [covG, obsCovG]

variable (Γ₀ : Matrix T T ℝ) (Q : Par J → Matrix (J × T) (J × T) ℝ)

/-- The fitted table: `shapeTable` at Henderson III's estimates from the data `X`. -/
noncomputable def tableHat (X : J × T → ℝ) : J × T → J × T → ℝ :=
  Model.linTable (shapeBasis Γ₀ M.w) (Model.henderson Q (shapeBasis Γ₀ M.w) X)

/-- The plug-in `Var R`: `seenᵀK̂ seen` from the fitted table. -/
noncomputable def seenVarHat (j₀ : J) (X : J × T → ℝ) : ℝ :=
  ∑ pq : n × n, seen c j₀ pq.1 * seen c j₀ pq.2 * M.tableHat Γ₀ Q X (c pq.1) (c pq.2)

/-- The plug-in `Cov(V, R)`: `seenᵀℓ̂` from the fitted table, on observed and future cells. -/
noncomputable def seenCovHat (j₀ : J) (b : T → ℝ) (X : J × T → ℝ) : ℝ :=
  ∑ pt : n × T, seen c j₀ pt.1 * b pt.2 * M.tableHat Γ₀ Q X (c pt.1) (j₀, pt.2)

/-- **The plug-in best CL weight**: `Z*` with both moments replaced by their estimates. -/
noncomputable def benktanderZHat (j₀ : J) (b : T → ℝ) (p : ℝ) (X : J × T → ℝ) : ℝ :=
  p * M.seenCovHat c Γ₀ Q j₀ b X / ((1 - p) * M.seenVarHat c Γ₀ Q j₀ X)

/-- **A plug-in `Z*` for a paid triangle** (Finding 76, estimation). In the factor model given its
shape `Γ = γΓ₀`, with per-cohort loadings, invariant forms (`QₖD = 0`, `D` the design of the
means, e.g. the development pattern) and a nonsingular Henderson system:
`seenCovHat` is unbiased for `Cov(V, R) = seenᵀℓ`, `seenVarHat` for `Var R = seenᵀK seen`,
for every fixed effect; and `Z* = p · seenᵀℓ / ((1 - p) · seenᵀK seen)`
(`benktander_bestZ`). So `benktanderZHat` is `Z*` with each moment replaced by an unbiased
estimate (a ratio estimator: the ratio itself is not unbiased). -/
theorem benktander_bestZ_plugIn {γ : ℝ} (hΓ : M.Γ = γ • Γ₀) {D : Matrix (J × T) B ℝ}
    (hQ : ∀ k, Q k * D = 0) (hH : IsUnit (Model.hendersonMat Q (shapeBasis Γ₀ M.w)).det)
    (hc : Function.Injective c) {j₀ : J} (hrow : ∃ i, (c i).1 = j₀) (b : T → ℝ) {p : ℝ}
    (hp : p ≠ 0) (hp1 : p ≠ 1) :
    Core.UnbiasedMean (M.covG 0) D (M.seenCovHat c Γ₀ Q j₀ b)
        (seen c j₀ ⬝ᵥ M.ellL c (fun j _ => M.load j) j₀ b)
      ∧ Core.UnbiasedMean (M.covG 0) D (M.seenVarHat c Γ₀ Q j₀)
        (seen c j₀ ⬝ᵥ (M.KL c (fun j _ => M.load j) *ᵥ seen c j₀))
      ∧ (Benktander.moments p (seen c j₀ ⬝ᵥ (M.KL c (fun j _ => M.load j) *ᵥ seen c j₀))
          (seen c j₀ ⬝ᵥ M.ellL c (fun j _ => M.load j) j₀ b)
          (M.varL (fun j _ => M.load j) j₀ b)).bestZ
        = p * (seen c j₀ ⬝ᵥ M.ellL c (fun j _ => M.load j) j₀ b)
          / ((1 - p) * (seen c j₀ ⬝ᵥ (M.KL c (fun j _ => M.load j) *ᵥ seen c j₀))) := by
  have hT := M.covG_zero_eq_shapeTable hΓ
  rw [shapeTable_eq_linTable] at hT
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
/-- **The plug-in reads only the triangle**: if every form `Qₖ` vanishes outside the observed
cells (`range c`), `benktanderZHat` is the same for any two data sets that agree on the observed
cells: a function of the paid triangle alone. -/
theorem benktanderZHat_eq_of_support
    (hQ : ∀ k x y, ¬ ((∃ i, c i = x) ∧ ∃ i, c i = y) → Q k x y = 0) (j₀ : J) (b : T → ℝ)
    (p : ℝ) {X X' : J × T → ℝ} (hX : ∀ i, X (c i) = X' (c i)) :
    M.benktanderZHat c Γ₀ Q j₀ b p X = M.benktanderZHat c Γ₀ Q j₀ b p X' := by
  have h : Model.henderson Q (shapeBasis Γ₀ M.w) X = Model.henderson Q (shapeBasis Γ₀ M.w) X' :=
    Model.henderson_eq_of_support hQ fun x ⟨i, hi⟩ => hi ▸ hX i
  simp only [benktanderZHat, seenCovHat, seenVarHat, tableHat, h]

/-! ### A paid triangle: the system given the shape is singular -/

omit [Fintype T] in
/-- Where cohort `j` is observed at volume `w j t₀`, its process-noise table is `1/w j t₀` times
its shock table. -/
lemma shapeBasis_s2_eq_smul_on {obs : J × T → Prop} (w : J → T → ℝ) {j : J} {t₀ : T}
    (hw : ∀ t, obs (j, t) → w j t = w j t₀) (x y : J × T) (hx : obs x) :
    Model.linTable (shapeBasis Γ₀ w)
      (Pi.single (.inr (.inr (.inl j))) 1 - Pi.single (.inr (.inl s(j, j))) (1 / w j t₀)) x y
      = 0 := by
  rw [Model.linTable_single_sub]
  simp only [shapeBasis, Sym2.eq_iff]
  by_cases hp : x.1 = j <;> by_cases hq : y.1 = j <;> by_cases ht : x.2 = y.2 <;>
    simp [hp, hq, ht]
  rw [← ht, hw x.2 (by rw [← hp]; exact hx), sub_self]

/-- **A cohort seen at one volume makes the system on the observed cells singular**: if every
form vanishes outside the observed cells and cohort `j`'s observed cells all have the volume
`w j t₀`, then `sⱼ²` and `Cⱼⱼ` enter what the forms see only through `Cⱼⱼ + sⱼ²/w j t₀`, and
`det H = 0` for every `Γ₀` and every choice of forms (cf. `hendersonMat_shape_det_eq_zero_of_const`
on the full grid). -/
theorem hendersonMat_shape_det_eq_zero_of_const_on {obs : J × T → Prop}
    (w : J → T → ℝ) {j : J} {t₀ : T} (hw : ∀ t, obs (j, t) → w j t = w j t₀)
    (hQ : ∀ k x y, ¬ (obs x ∧ obs y) → Q k x y = 0) :
    (Model.hendersonMat Q (shapeBasis Γ₀ w)).det = 0 := by
  have hl : (Sum.inr (Sum.inl s(j, j)) : Par J) ≠ Sum.inr (Sum.inr (Sum.inl j)) :=
    fun h => Sum.inl_ne_inr (Sum.inr_injective h)
  exact Model.hendersonMat_det_eq_zero_of_support hQ
    (Model.single_sub_single_ne_zero hl (1 / w j t₀))
    fun x y hx _ => shapeBasis_s2_eq_smul_on Γ₀ w hw x y hx

/-- **Henderson III given the shape is singular on a paid triangle** (Finding 77): with accident
years and development lags `0, …, N` and observed cells `j + t ≤ N`, the newest year is seen in
one cell, so for every `Γ₀` (e.g. AR(1) with a known `φ`), every volume and every choice of forms
reading only the triangle, `det H = 0`: the hypothesis `hH` of `benktander_bestZ_plugIn` fails. -/
theorem hendersonMat_triangle_det_eq_zero {N : ℕ} (Γ₀ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (w : Fin (N + 1) → Fin (N + 1) → ℝ)
    (Q : Par (Fin (N + 1)) → Matrix (Fin (N + 1) × Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ)
    (hQ : ∀ k x y, ¬ (x.1.val + x.2.val ≤ N ∧ y.1.val + y.2.val ≤ N) → Q k x y = 0) :
    (Model.hendersonMat Q (shapeBasis Γ₀ w)).det = 0 :=
  hendersonMat_shape_det_eq_zero_of_const_on Γ₀ Q (obs := fun x => x.1.val + x.2.val ≤ N) w
    (j := Fin.last N) (t₀ := 0) (fun t ht => by
      have : t = 0 := Fin.ext (by simp at ht; omega)
      rw [this]) hQ

end Factor

end Credibility
