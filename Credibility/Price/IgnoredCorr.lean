import Credibility.Price.CoreTotal
import Credibility.Moments.CoreMoments
/-!
# What ignoring a noise correlation costs a rate, exactly (Finding 203 (a)) [B]

Known mean `m`, level variance `τ²` and noise covariance `V = D + E` of the cohort estimates, `D` the
diagonal of `V`, `E` the rest; `K = τ²I + V ≻ 0`, `vⱼ = Vⱼⱼ`, `aⱼ = τ² + vⱼ`, `zⱼ = τ²/aⱼ`. Levels are
uncorrelated with each other and with the noise.

* The rate that ignores `E`, `m + zⱼ(Yⱼ - m)`, has mean squared error `zⱼvⱼ` for the level, whatever `E` is
  (`Estimates.mse_ownRate`).
* The best linear rule is better by exactly `zⱼ²·EⱼᵀK⁻¹Eⱼ`, `Eⱼ` column `j` of `E` (`offCol`): attained by
  the weights `K⁻¹(τ²eⱼ)`, and no rule `c + Σᵢ dᵢYᵢ` has a smaller error (`Estimates.mse_knownRate`,
  `Estimates.mse_knownRate_le`; as quadratic forms `predMse_ignoring`, `predMse_ignoring_sub_best`).
* If the noise correlation matrix has its eigenvalues in `[1 - d, 1 + D]`, `d < 1`, that cost is between
  `zⱼSⱼ/(1 + D)` and `zⱼSⱼ/(1 - d)` as a share of `zⱼvⱼ`, `Sⱼ = Σ_{i≠j}(1 - zᵢ)rᵢⱼ²`
  (`ignoredShare_bounds_of_eigenvalues`; from bounds on the quadratic form `ignoredShare_bounds`).

`Core.linMse_ignoreCorr_le_two_sided` (Findings 19, 20) bounds the *ratio* of the two errors with an
estimated mean, without `Sⱼ`; here the mean is known and the difference is exact. Second moments only.
Proof: at the weights `zⱼeⱼ` the gradient `Kd - ℓ` is `zⱼEⱼ`, so the loss `(d - d*)ᵀK(d - d*)` is
`zⱼ²·EⱼᵀK⁻¹Eⱼ`.
-/

open Finset Matrix MeasureTheory ProbabilityTheory

namespace Credibility
namespace Core

variable {J : Type*} [Fintype J] [DecidableEq J] {V : Matrix J J ℝ} {τ2 : ℝ}

/-- Column `j` of `E = V - diag V`: the noise covariances of cohort `j` with the *other* cohorts. -/
def offCol (V : Matrix J J ℝ) (j : J) : J → ℝ := fun i => if i = j then 0 else V i j

/-- The credibility `zᵢ = τ²/(τ² + vᵢ)` of cohort `i`'s own data, `vᵢ = Vᵢᵢ`. -/
noncomputable def ownZ (V : Matrix J J ℝ) (τ2 : ℝ) (i : J) : ℝ := τ2 / (τ2 + V i i)

/-- The noise correlation matrix, `rᵢⱼ = Vᵢⱼ/(√vᵢ√vⱼ)`. -/
noncomputable def noiseCorr (V : Matrix J J ℝ) : Matrix J J ℝ :=
  of fun i j => V i j / (√(V i i) * √(V j j))

/-- `Sⱼ = Σ_{i≠j} (1 - zᵢ) rᵢⱼ²`: the squared correlations of cohort `j`, each weighted by how little the
other cohort's own data are believed. -/
noncomputable def corrLoad (V : Matrix J J ℝ) (τ2 : ℝ) (j : J) : ℝ :=
  ∑ i ∈ univ.erase j, (1 - ownZ V τ2 i) * noiseCorr V i j ^ 2

omit [Fintype J] in
lemma smul_one_apply_row (j : J) : (τ2 • (1 : Matrix J J ℝ)) j = Pi.single j τ2 := by
  ext i
  by_cases h : i = j
  · subst h; simp
  · simp [h, Matrix.one_apply_ne (Ne.symm h)]

/-- **The error of the rate that ignores the correlation** is `zⱼvⱼ`, whatever the correlation. -/
theorem predMse_ignoring (hK : (τ2 • (1 : Matrix J J ℝ) + V).PosDef) (j : J) :
    predMse (τ2 • 1 + V) ((τ2 • (1 : Matrix J J ℝ)) j) τ2 (Pi.single j (ownZ V τ2 j))
      = ownZ V τ2 j * V j j := by
  have ha : τ2 + V j j ≠ 0 := by simpa using (hK.diag_pos (i := j)).ne'
  rw [predMse, smul_one_apply_row]
  simp only [single_dotProduct, mulVec_single, Pi.smul_apply, col_apply, Matrix.add_apply,
    Matrix.smul_apply, one_apply_eq, Pi.single_eq_same, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, ownZ]
  field_simp
  ring

/-- The gradient at the weights that ignore the correlation is `zⱼEⱼ`. -/
lemma mulVec_own_sub (hK : (τ2 • (1 : Matrix J J ℝ) + V).PosDef) (j : J) :
    (τ2 • (1 : Matrix J J ℝ) + V) *ᵥ Pi.single j (ownZ V τ2 j) - (τ2 • (1 : Matrix J J ℝ)) j
      = ownZ V τ2 j • offCol V j := by
  have ha : τ2 + V j j ≠ 0 := by simpa using (hK.diag_pos (i := j)).ne'
  rw [smul_one_apply_row]
  ext i
  by_cases h : i = j
  · subst h
    simp [offCol, ownZ]
    field_simp
    ring
  · simp [offCol, h, Matrix.one_apply_ne h, mul_comm]

/-- **Any weights against the best known-mean rule** `K⁻¹ℓ`. -/
lemma predMse_eq_known_add {K : Matrix J J ℝ} (hK : K.PosDef) (ℓ : J → ℝ) (v : ℝ) (d : J → ℝ) :
    predMse K ℓ v d = predMse K ℓ v (K⁻¹ *ᵥ ℓ) + (K *ᵥ d - ℓ) ⬝ᵥ (K⁻¹ *ᵥ (K *ᵥ d - ℓ)) := by
  have hdet : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).mp hK.isUnit
  have h1 : K *ᵥ (K⁻¹ *ᵥ ℓ) = ℓ := by rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have h2 : K⁻¹ *ᵥ (K *ᵥ d - ℓ) = d - K⁻¹ *ᵥ ℓ := by
    rw [mulVec_sub, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
  rw [predMse_eq_add_of_orthogonal hK.isHermitian ℓ v (d := d) (e := K⁻¹ *ᵥ ℓ)
    (by rw [h1, sub_self, dotProduct_zero]), h2, mulVec_sub, h1, dotProduct_comm]

/-- **What ignoring the correlation costs, exactly**: `zⱼ²·EⱼᵀK⁻¹Eⱼ`. -/
theorem predMse_ignoring_sub_best (hK : (τ2 • (1 : Matrix J J ℝ) + V).PosDef) (j : J) :
    predMse (τ2 • 1 + V) ((τ2 • (1 : Matrix J J ℝ)) j) τ2 (Pi.single j (ownZ V τ2 j))
        - predMse (τ2 • 1 + V) ((τ2 • (1 : Matrix J J ℝ)) j) τ2
            ((τ2 • 1 + V)⁻¹ *ᵥ (τ2 • (1 : Matrix J J ℝ)) j)
      = ownZ V τ2 j ^ 2 * (offCol V j ⬝ᵥ ((τ2 • 1 + V)⁻¹ *ᵥ offCol V j)) := by
  rw [predMse_eq_known_add hK _ _ (Pi.single j _), mulVec_own_sub hK, add_sub_cancel_left,
    mulVec_smul, smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul]
  ring

/-! ### Between two bounds -/

/-- `EⱼᵀA⁻¹Eⱼ = vⱼSⱼ`, `A = diag(τ² + vᵢ)`. -/
lemma offCol_quad_diag (hv : ∀ i, 0 < V i i) (hτ : 0 ≤ τ2) (j : J) :
    offCol V j ⬝ᵥ ((diagonal fun i => τ2 + V i i)⁻¹ *ᵥ offCol V j) = V j j * corrLoad V τ2 j := by
  have ha : ∀ i, 0 < τ2 + V i i := fun i => add_pos_of_nonneg_of_pos hτ (hv i)
  have hinv : (diagonal fun i => τ2 + V i i)⁻¹ = diagonal fun i => (τ2 + V i i)⁻¹ := by
    refine inv_eq_right_inv ?_
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext i; exact mul_inv_cancel₀ (ha i).ne'
  rw [hinv, corrLoad, mul_sum, dotProduct, ← add_sum_erase _ _ (mem_univ j)]
  simp only [mulVec_diagonal, offCol, ite_true, zero_mul, zero_add]
  refine sum_congr rfl fun i hi => ?_
  have h1 := (ha i).ne'
  have h2 := (hv i).ne'
  have h3 := (hv j).ne'
  rw [ite_eq_right (ne_of_mem_erase hi), ownZ, noiseCorr, of_apply, div_pow, mul_pow,
    Real.sq_sqrt (hv i).le, Real.sq_sqrt (hv j).le]
  field_simp
  ring

/-- **The cost as a share of `zⱼvⱼ`** lies between `zⱼSⱼ/(1 + D)` and `zⱼSⱼ/(1 - d)`, if
`(1 - d)Σvᵢyᵢ² ≤ yᵀVy ≤ (1 + D)Σvᵢyᵢ²` for every `y`: the noise correlation matrix has its eigenvalues in
`[1 - d, 1 + D]` (`ignoredShare_bounds_of_eigenvalues`). `d, D ≥ 0` follows (take `y = eⱼ`). -/
theorem ignoredShare_bounds (hK : (τ2 • (1 : Matrix J J ℝ) + V).PosDef) (hτ : 0 < τ2)
    (hv : ∀ i, 0 < V i i) {d D : ℝ} (hd : d < 1)
    (h : ∀ y : J → ℝ, (1 - d) * ∑ i, V i i * y i ^ 2 ≤ y ⬝ᵥ (V *ᵥ y) ∧
      y ⬝ᵥ (V *ᵥ y) ≤ (1 + D) * ∑ i, V i i * y i ^ 2) (j : J) :
    ownZ V τ2 j * corrLoad V τ2 j / (1 + D)
        ≤ ownZ V τ2 j ^ 2 * (offCol V j ⬝ᵥ ((τ2 • 1 + V)⁻¹ *ᵥ offCol V j)) / (ownZ V τ2 j * V j j) ∧
      ownZ V τ2 j ^ 2 * (offCol V j ⬝ᵥ ((τ2 • 1 + V)⁻¹ *ᵥ offCol V j)) / (ownZ V τ2 j * V j j)
        ≤ ownZ V τ2 j * corrLoad V τ2 j / (1 - d) := by
  have hvj := hv j
  have hz : 0 < ownZ V τ2 j := div_pos hτ (add_pos hτ hvj)
  have hA : (diagonal fun i => τ2 + V i i).PosDef := by
    rw [posDef_diagonal_iff]; exact fun i => add_pos hτ (hv i)
  -- `d, D ≥ 0`: the diagonal of a correlation matrix is one.
  have hj := h (Pi.single j 1)
  have e1 : ∑ i, V i i * (Pi.single j (1 : ℝ) : J → ℝ) i ^ 2 = V j j := by
    rw [sum_eq_single j] <;> simp +contextual
  have e2 : (Pi.single j (1 : ℝ) : J → ℝ) ⬝ᵥ (V *ᵥ Pi.single j 1) = V j j := by simp
  rw [e1, e2] at hj
  have hd0 : 0 ≤ d := by nlinarith [hj.1]
  have hD0 : 0 ≤ D := by nlinarith [hj.2]
  -- the two orders `(1 - d)A ⪯ K ⪯ (1 + D)A`
  have eA : ∀ x : J → ℝ, x ⬝ᵥ ((diagonal fun i => τ2 + V i i) *ᵥ x)
      = τ2 * ∑ i, x i ^ 2 + ∑ i, V i i * x i ^ 2 := fun x => by
    rw [mul_sum, ← sum_add_distrib, dotProduct]
    exact sum_congr rfl fun i _ => by rw [mulVec_diagonal]; ring
  have eK : ∀ x : J → ℝ, x ⬝ᵥ ((τ2 • (1 : Matrix J J ℝ) + V) *ᵥ x)
      = τ2 * ∑ i, x i ^ 2 + x ⬝ᵥ (V *ᵥ x) := fun x => by
    rw [add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    simp only [dotProduct, sq]
  have hs : ∀ x : J → ℝ, 0 ≤ τ2 * ∑ i, x i ^ 2 := fun x =>
    mul_nonneg hτ.le (sum_nonneg fun i _ => sq_nonneg _)
  have up := mul_dotProduct_inv_mulVec_le hA hK (c := 1 - d) (by linarith)
    (fun x => by rw [eA, eK]; nlinarith [(h x).1, hs x]) (offCol V j)
  have lo := mul_dotProduct_inv_mulVec_le hK hA (c := (1 + D)⁻¹) (by positivity)
    (fun x => by
      rw [eA, eK, inv_mul_le_iff₀ (by positivity)]
      nlinarith [(h x).2, hs x]) (offCol V j)
  rw [offCol_quad_diag hv hτ.le] at up lo
  set q := offCol V j ⬝ᵥ ((τ2 • (1 : Matrix J J ℝ) + V)⁻¹ *ᵥ offCol V j)
  have e : ownZ V τ2 j ^ 2 * q / (ownZ V τ2 j * V j j) = ownZ V τ2 j * (q / V j j) := by
    field_simp
  rw [e, mul_div_assoc, mul_div_assoc]
  refine ⟨mul_le_mul_of_nonneg_left ?_ hz.le, mul_le_mul_of_nonneg_left ?_ hz.le⟩
  · rw [div_le_div_iff₀ (by positivity) hvj]
    rw [inv_mul_le_iff₀ (by positivity)] at lo
    linarith
  · rw [div_le_div_iff₀ hvj (by linarith)]
    linarith

omit [DecidableEq J] in
/-- A Hermitian matrix whose eigenvalues are at most `M` has `xᵀAx ≤ M·xᵀx`. -/
lemma dotProduct_mulVec_le_of_eigenvalues_le [DecidableEq J] {A : Matrix J J ℝ} (hA : A.IsHermitian) {M : ℝ}
    (hM : ∀ i, hA.eigenvalues i ≤ M) (x : J → ℝ) : x ⬝ᵥ (A *ᵥ x) ≤ M * (x ⬝ᵥ x) := by
  have hpsd : (M • (1 : Matrix J J ℝ) - A).PosSemidef := by
    rw [posSemidef_iff_isHermitian_and_spectrum_nonneg]
    refine ⟨(isHermitian_one.smul (IsSelfAdjoint.all M)).sub hA, fun t ht => ?_⟩
    have h1 : M - t ∈ spectrum ℝ A := by
      rw [← Algebra.algebraMap_eq_smul_one, ← spectrum.singleton_sub_eq] at ht
      obtain ⟨_, rfl, s, hs, rfl⟩ := Set.mem_sub.1 ht
      simpa using hs
    rw [hA.spectrum_real_eq_range_eigenvalues] at h1
    obtain ⟨i, hi⟩ := h1
    have := hM i
    simp only [Set.mem_ofPred_eq]
    linarith
  have := hpsd.dotProduct_mulVec_nonneg x
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul] at this
  linarith

omit [Fintype J] [DecidableEq J] in
lemma noiseCorr_isHermitian (hV : V.IsHermitian) : (noiseCorr V).IsHermitian := by
  ext i j
  have := hV.apply i j
  simp only [star_trivial] at this
  simp [noiseCorr, conjTranspose_apply, this, mul_comm]

/-- **The cost as a share of `zⱼvⱼ`, by the eigenvalues of the noise correlation matrix**: if they lie in
`[1 - d, 1 + D]`, `d < 1`, ignoring the correlation costs between `zⱼSⱼ/(1 + D)` and `zⱼSⱼ/(1 - d)` of
`zⱼvⱼ`. -/
theorem ignoredShare_bounds_of_eigenvalues (hK : (τ2 • (1 : Matrix J J ℝ) + V).PosDef)
    (hτ : 0 < τ2) (hV : V.IsHermitian) (hv : ∀ i, 0 < V i i) {d D : ℝ} (hd : d < 1)
    (h : ∀ i, (noiseCorr_isHermitian hV).eigenvalues i ∈ Set.Icc (1 - d) (1 + D)) (j : J) :
    ownZ V τ2 j * corrLoad V τ2 j / (1 + D)
        ≤ ownZ V τ2 j ^ 2 * (offCol V j ⬝ᵥ ((τ2 • 1 + V)⁻¹ *ᵥ offCol V j)) / (ownZ V τ2 j * V j j) ∧
      ownZ V τ2 j ^ 2 * (offCol V j ⬝ᵥ ((τ2 • 1 + V)⁻¹ *ᵥ offCol V j)) / (ownZ V τ2 j * V j j)
        ≤ ownZ V τ2 j * corrLoad V τ2 j / (1 - d) := by
  refine ignoredShare_bounds hK hτ hv hd (fun y => ?_) j
  set x : J → ℝ := fun i => √(V i i) * y i
  have e1 : x ⬝ᵥ x = ∑ i, V i i * y i ^ 2 := by
    refine sum_congr rfl fun i _ => ?_
    simp only [x]
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (hv i).le, sq]
  have e2 : x ⬝ᵥ (noiseCorr V *ᵥ x) = y ⬝ᵥ (V *ᵥ y) := by
    simp only [dotProduct, mulVec, mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
    have h1 := (Real.sqrt_pos.2 (hv i)).ne'
    have h2 := (Real.sqrt_pos.2 (hv k)).ne'
    simp only [x, noiseCorr, of_apply]
    field_simp
  rw [← e1, ← e2]
  exact ⟨(noiseCorr_isHermitian hV).mul_dotProduct_le_dotProduct_mulVec (fun i => (h i).1) x,
    dotProduct_mulVec_le_of_eigenvalues_le _ (fun i => (h i).2) x⟩

/-! ### In true mean squared error -/

namespace Estimates

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {m : ℝ}

omit [DecidableEq J] in
/-- The true mean squared error of any rule `c + Σᵢ dᵢYᵢ` for the level `θⱼ`: its variance part plus its
squared bias. -/
theorem mse_affine {K L : Matrix J J ℝ} (E : Estimates K L m P) (j : J) (c : ℝ) (d : J → ℝ) :
    P[fun ω => (c + ∑ i, d i * E.est i ω - E.level j ω) ^ 2]
      = predMse K (L j) (L j j) d + (c + (∑ i, d i) * m - m) ^ 2 := by
  have hp : MemLp (E.portLin d) 2 P := E.memLp_portLin d
  have hl := E.level_memLp j
  have hD : MemLp (fun ω => E.portLin d ω - E.level j ω) 2 P := hp.sub hl
  have hDc : MemLp (fun ω => c + (E.portLin d ω - E.level j ω)) 2 P := (memLp_const c).add hD
  have hvar : Var[fun ω => E.portLin d ω - E.level j ω; P] = predMse K (L j) (L j j) d := by
    rw [variance_fun_sub hp hl]
    have h1 := (E.toTarget j).variance_portLin d
    have h2 := (E.toTarget j).cov_portLin_Y d
    have h3 := (E.toTarget j).var_Y
    simp only [toTarget] at h1 h2 h3
    rw [h1, h2, h3, predMse]
  have hmean : P[fun ω => c + (E.portLin d ω - E.level j ω)] = c + (∑ i, d i) * m - m := by
    rw [integral_add (integrable_const c) (hD.integrable (by norm_num)),
      integral_sub (hp.integrable (by norm_num)) (hl.integrable (by norm_num)),
      E.integral_portLin, E.level_mean]
    simp; ring
  have hv := variance_eq_sub hDc
  rw [variance_const_add hD.aestronglyMeasurable, hvar, hmean] at hv
  rw [hv, sub_add_cancel]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [portLin, Core.portLin, Pi.pow_apply]
  ring

variable (E : Estimates (τ2 • 1 + V) (τ2 • (1 : Matrix J J ℝ)) m P)

/-- **Finding 203 (a), the rate that ignores the correlation**: `m + zⱼ(Yⱼ - m)` has true mean squared
error `zⱼvⱼ` for the level, whatever the noise correlation. -/
theorem mse_ownRate (hK : (τ2 • (1 : Matrix J J ℝ) + V).PosDef) (j : J) :
    P[fun ω => (m + ownZ V τ2 j * (E.est j ω - m) - E.level j ω) ^ 2] = ownZ V τ2 j * V j j := by
  have h := E.mse_affine j (m - ownZ V τ2 j * m) (Pi.single j (ownZ V τ2 j))
  have e : (τ2 • (1 : Matrix J J ℝ)) j j = τ2 := by simp
  rw [e, predMse_ignoring hK, sum_pi_single' j (ownZ V τ2 j) univ, ite_eq_left (mem_univ j)] at h
  rw [show ownZ V τ2 j * V j j = ownZ V τ2 j * V j j
    + (m - ownZ V τ2 j * m + ownZ V τ2 j * m - m) ^ 2 by ring, ← h]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [Pi.single_apply, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  ring

/-- **Finding 203 (a), the best linear rule**: with the correlation known, the weights `d* = K⁻¹(τ²eⱼ)` on
`Yᵢ - m` have true mean squared error `zⱼvⱼ - zⱼ²·EⱼᵀK⁻¹Eⱼ`. -/
theorem mse_knownRate (hK : (τ2 • (1 : Matrix J J ℝ) + V).PosDef) (j : J) :
    P[fun ω => (m + ∑ i, ((τ2 • 1 + V)⁻¹ *ᵥ (τ2 • (1 : Matrix J J ℝ)) j) i * (E.est i ω - m)
        - E.level j ω) ^ 2]
      = ownZ V τ2 j * V j j
        - ownZ V τ2 j ^ 2 * (offCol V j ⬝ᵥ ((τ2 • 1 + V)⁻¹ *ᵥ offCol V j)) := by
  set d := (τ2 • 1 + V)⁻¹ *ᵥ (τ2 • (1 : Matrix J J ℝ)) j with hd
  have h := E.mse_affine j (m - (∑ i, d i) * m) d
  have e : (τ2 • (1 : Matrix J J ℝ)) j j = τ2 := by simp
  have hb := predMse_ignoring_sub_best hK j
  rw [predMse_ignoring hK, ← hd] at hb
  rw [e] at h
  rw [show ownZ V τ2 j * V j j
      - ownZ V τ2 j ^ 2 * (offCol V j ⬝ᵥ ((τ2 • 1 + V)⁻¹ *ᵥ offCol V j))
    = predMse (τ2 • 1 + V) ((τ2 • (1 : Matrix J J ℝ)) j) τ2 d
      + (m - (∑ i, d i) * m + (∑ i, d i) * m - m) ^ 2 by rw [← hb]; ring, ← h]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [mul_sub, sum_sub_distrib, sum_mul]
  ring

/-- **…and no linear rule is better**: every `c + Σᵢ dᵢYᵢ` has true mean squared error at least
`zⱼvⱼ - zⱼ²·EⱼᵀK⁻¹Eⱼ`. -/
theorem mse_knownRate_le (hK : (τ2 • (1 : Matrix J J ℝ) + V).PosDef) (j : J) (c : ℝ) (d : J → ℝ) :
    ownZ V τ2 j * V j j - ownZ V τ2 j ^ 2 * (offCol V j ⬝ᵥ ((τ2 • 1 + V)⁻¹ *ᵥ offCol V j))
      ≤ P[fun ω => (c + ∑ i, d i * E.est i ω - E.level j ω) ^ 2] := by
  have e : (τ2 • (1 : Matrix J J ℝ)) j j = τ2 := by simp
  have hb := predMse_ignoring_sub_best hK j
  rw [predMse_ignoring hK] at hb
  rw [E.mse_affine, e, predMse_eq_known_add hK _ _ d]
  have h1 : 0 ≤ ((τ2 • (1 : Matrix J J ℝ) + V) *ᵥ d - (τ2 • (1 : Matrix J J ℝ)) j) ⬝ᵥ
      ((τ2 • (1 : Matrix J J ℝ) + V)⁻¹ *ᵥ
        ((τ2 • (1 : Matrix J J ℝ) + V) *ᵥ d - (τ2 • (1 : Matrix J J ℝ)) j)) := by
    simpa using hK.inv.posSemidef.dotProduct_mulVec_nonneg
      ((τ2 • (1 : Matrix J J ℝ) + V) *ᵥ d - (τ2 • (1 : Matrix J J ℝ)) j)
  nlinarith [sq_nonneg (c + (∑ i, d i) * m - m)]

end Estimates

end Core
end Credibility
