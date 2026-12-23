import Credibility.Price.SafeFit
/-!
# What a wrong `k` costs, as a share of the gain (Finding 141; extension, part E)

`y = θ + ε`, `Cov θ = L`, `Cov ε = V`, `E y = Xβ`, `β` unknown (no columns: known mean), target
`wᵀθ`. The rule is the BLUP on `K̂ = λL + νV`: both patterns are right, `k` is wrong by the factor
`r = ν/λ = k̂/k`, and the average inside the rule is estimated with the wrong `k` too. It is
compared with the best rule (`r = 1`) and with two simple rates: own experience `wᵀy`, and the
average weighted by the *noise alone*, `blup V X 0 x₀` (the volume-weighted average for independent
cohorts and one mean). `Price/SafeFit` says when the rule is no worse than these; here is how much
is lost.

*Share lost* = (error of the rule − error of the best rule) / (error of the simple rate − error of
the best rule). It is stated as `loss ≤ C · gain`, so nothing is divided by zero. For every design,
every `L`, `V` and every target:

* **Bounds**: at most `(k/k̂ - 1)²` against the average (`predMse_blup_sub_le_average`, also for a
  target without data), at most `(k̂/k - 1)²` against own experience (`predMse_blup_sub_le_own`),
  strictly less when `k̂ ≠ k` and the best rule differs from the simple rate (`…_lt_…`; against the
  average this also needs `L ≻ 0`), and at most `(r - 1)²/(4r)` of the best rule's own error
  (`predMse_blup_sub_le_best`; Mahler's bound for one risk). None can be lowered, whatever the
  design, if it leaves a contrast (`forall_predMse_blup_sub_le_average_iff`, `…_own_iff`,
  `…_best_iff`).
* **One cohort is enough** (`exists_mixture_of_posSemidef`, `exists_mixture`): the four errors are
  the same mixture of the errors of single cohorts with known mean, plus a constant. Hence the exact
  share, a weighted mean of `(1 - ẑᵢ/zᵢ)²`, respectively `(1 - (1 - ẑᵢ)/(1 - zᵢ))²`
  (`exists_share_eq_mean`), and an error that falls in `k̂` up to `k` and rises after it
  (`predMse_blup_anti`, `predMse_blup_mono`).
* **When it loses, how bad**: with `k̂ < k/2` the error is at most `1/(4r(1 - r))` times the
  average's, with `k̂ > 2k` at most `r²/(4(r - 1))` times own experience's, both best possible
  (`predMse_blup_le_mul_average`, `predMse_blup_le_mul_own`, `…_iff`).
* **Any wrong covariance** (`predMse_blup_sub_le_sq_mul`): if every contrast's working variance is
  right up to a relative error `ε`, the share lost is at most `ε²`, and this is sharp
  (`forall_predMse_blup_sub_le_iff`). Against own experience only the noise pattern must be right
  (`forall_predMse_blup_sub_le_own_of_level_iff`); against an average or known tariff only the
  levels' pattern and the average itself (`predMse_blup_sub_le_average_of_noise`), and there it
  fails if the wrong noise moves the average (`lt_predMse_blup_wrong_noise_pattern`).

The tool is a basis of contrasts in which the true and the working covariance are both diagonal
(`IsCanonical`, `exists_isCanonical`). Extra hypotheses: `V ≻ 0` and `X` of full column rank
throughout. The levels may be singular (`L ⪰ 0`, e.g. `L = ZGZᵀ` for raw data cells with several per
cohort) in every `≤` bound, in `predMse_blup_anti` and `predMse_blup_mono`, in the strict bound
against own experience and in the mixture `exists_mixture_of_posSemidef`; `L ≻ 0` is used only for
the strict bound against the average and for `exists_mixture` and `exists_share_eq_mean`, whose
cohorts need a level variance. The bound against the average also allows `λ = 0` (a level variance
truncated at zero). Second moments only.

*Targets.* `wᵀθ`, with `θ` the levels of the data and any `w`: one cohort, a total, a difference.
Only the share against the average (`predMse_blup_sub_le_average`, `…_lt_…`, `…_of_noise`) and the
general `predMse_blup_sub_le_sq_mul` take any covariance `ℓ` with the data, so also a cohort without
data.

Not covered: `k̂` fitted on the same data (Finding 142; here `K̂` is given, or independent of `y`);
wrong patterns beyond the last point; the *plain* volume-weighted average when noise is correlated
(Finding 141 (e)); the choice of `k̂` in a range (141 (c)). Prior art (`studies/literature.md`
§10cz, §10da): one risk with known mean Mahler (1986); the family of rules Farebrother (1984); the
canonical coordinates Reich & Hodges (2008).
-/

open Matrix

namespace Credibility
namespace Core

variable {n q : Type*} [Fintype n] [Fintype q] [DecidableEq n] [DecidableEq q]
  {K K' L V : Matrix n n ℝ} {X : Matrix n q ℝ}

/-! ### Canonical contrasts -/

/-- **Two quadratic forms, one of them positive definite, are diagonal in one common basis.** -/
theorem exists_transpose_mul_mul_eq_one_and_diagonal {m : Type*} [Fintype m] [DecidableEq m]
    {S Q : Matrix m m ℝ} (hS : S.PosDef) (hQ : Q.IsHermitian) :
    ∃ (P : Matrix m m ℝ) (t : m → ℝ), IsUnit P.det ∧ Pᵀ * S * P = 1 ∧ Pᵀ * Q * P = diagonal t := by
  have key : ∀ {A : Matrix m m ℝ} (hA : A.IsHermitian), ∃ U : Matrix m m ℝ, Uᵀ * U = 1 ∧
      Uᵀ * A * U = diagonal hA.eigenvalues := fun {A} hA => by
    refine ⟨hA.eigenvectorUnitary, ?_, ?_⟩
    · have := Unitary.coe_star_mul_self hA.eigenvectorUnitary
      rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
    · have := hA.conjStarAlgAut_star_eigenvectorUnitary
      rw [Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose,
        conjTranspose_eq_transpose_of_trivial] at this
      rw [this]; rfl
  have hu : ∀ {U : Matrix m m ℝ}, Uᵀ * U = 1 → IsUnit U.det := fun {U} h => by
    have := congrArg det h
    rw [det_mul, det_transpose, det_one] at this
    exact IsUnit.of_mul_eq_one _ this
  obtain ⟨W, hW, hWS⟩ := key hS.isHermitian
  set s := hS.isHermitian.eigenvalues with hs
  have hs0 : ∀ i, 0 < s i := hS.eigenvalues_pos
  set D : Matrix m m ℝ := diagonal fun i => (√(s i))⁻¹ with hD
  have hDt : Dᵀ = D := diagonal_transpose _
  have h1 : (W * D)ᵀ * S * (W * D) = 1 := by
    rw [transpose_mul, hDt, show D * Wᵀ * S * (W * D) = D * (Wᵀ * S * W) * D by
      simp only [Matrix.mul_assoc], hWS, hD, diagonal_mul_diagonal, diagonal_mul_diagonal,
      ← diagonal_one]
    congr 1; funext i
    have := Real.mul_self_sqrt (hs0 i).le
    have h0 := (Real.sqrt_pos.2 (hs0 i)).ne'
    field_simp
    nlinarith
  have hQ' : ((W * D)ᵀ * Q * (W * D)).IsHermitian := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      isHermitian_conjTranspose_mul_mul (W * D) hQ
  obtain ⟨U, hU, hUQ⟩ := key hQ'
  refine ⟨W * D * U, hQ'.eigenvalues, ?_, ?_, ?_⟩
  · rw [det_mul, det_mul]
    refine ((hu hW).mul ?_).mul (hu hU)
    rw [hD, det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (Real.sqrt_pos.2 (hs0 i)).ne'
  · rw [transpose_mul, show Uᵀ * (W * D)ᵀ * S * (W * D * U) = Uᵀ * ((W * D)ᵀ * S * (W * D)) * U by
      simp only [Matrix.mul_assoc], h1, Matrix.mul_one, hU]
  · rw [transpose_mul, show Uᵀ * (W * D)ᵀ * Q * (W * D * U) = Uᵀ * ((W * D)ᵀ * Q * (W * D)) * U by
      simp only [Matrix.mul_assoc], hUQ]

/-- `N` is a system of **canonical contrasts** for the covariances `K` and `Q`: its columns are a
basis of the contrasts (`Xᵀc = 0`), uncorrelated with variance one under `K`, and uncorrelated with
variances `tᵢ` under `Q`. -/
structure IsCanonical {m : Type*} [Fintype m] [DecidableEq m] (K Q : Matrix n n ℝ)
    (X : Matrix n q ℝ) (N : Matrix n m ℝ) (t : m → ℝ) : Prop where
  design : Xᵀ * N = 0
  one : Nᵀ * K * N = 1
  diag : Nᵀ * Q * N = diagonal t
  span : ∀ c, Xᵀ *ᵥ c = 0 → ∃ y, c = N *ᵥ y

omit [Fintype q] [DecidableEq n] [DecidableEq q] in
/-- Canonical contrasts exist, for any design. -/
theorem exists_isCanonical {Q : Matrix n n ℝ} (hK : K.PosDef) (hQ : Q.IsHermitian)
    (X : Matrix n q ℝ) :
    ∃ (m : ℕ) (N : Matrix n (Fin m) ℝ) (t : Fin m → ℝ), IsCanonical K Q X N t := by
  let E := LinearMap.ker (Xᵀ).mulVecLin
  let b := Module.finBasis ℝ E
  let B : Matrix n (Fin (Module.finrank ℝ E)) ℝ := of fun i j => (b j : n → ℝ) i
  have hBv : ∀ y, B *ᵥ y = ((∑ j, y j • b j : E) : n → ℝ) := fun y => by
    funext i
    simp [B, mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hB0 : ∀ y, Xᵀ *ᵥ (B *ᵥ y) = 0 := fun y => by
    rw [hBv]; exact (∑ j, y j • b j : E).2
  have hBi : Function.Injective B.mulVec := fun y y' h => by
    have h' : (∑ j, y j • b j : E) = ∑ j, y' j • b j := Subtype.ext (by rw [← hBv, ← hBv]; exact h)
    funext j
    have := congrArg (fun e => b.repr e j) h'
    simpa only [Module.Basis.repr_sum_self] using this
  have hS : (Bᵀ * K * B).PosDef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hK.conjTranspose_mul_mul_same hBi
  have hQ' : (Bᵀ * Q * B).IsHermitian := by
    simpa [conjTranspose_eq_transpose_of_trivial] using isHermitian_conjTranspose_mul_mul B hQ
  obtain ⟨P, t, hP, h1, h2⟩ := exists_transpose_mul_mul_eq_one_and_diagonal hS hQ'
  refine ⟨_, B * P, t, ⟨?_, ?_, ?_, fun c hc => ?_⟩⟩
  · refine ext_of_mulVec_single fun j => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, hB0, zero_mulVec]
  · rw [← h1, transpose_mul]; simp only [Matrix.mul_assoc]
  · rw [← h2, transpose_mul]; simp only [Matrix.mul_assoc]
  · refine ⟨P⁻¹ *ᵥ (b.repr ⟨c, hc⟩), ?_⟩
    rw [mulVec_mulVec, Matrix.mul_assoc, mul_nonsing_inv _ hP, Matrix.mul_one, hBv, b.sum_repr]

section Canonical

variable {m : Type*} [Fintype m] [DecidableEq m] {N : Matrix n m ℝ} {t : m → ℝ}

omit [Fintype q] [DecidableEq n] [DecidableEq q] in
lemma IsCanonical.transpose_mulVec (h : IsCanonical K K' X N t) (y : m → ℝ) :
    Xᵀ *ᵥ (N *ᵥ y) = 0 := by rw [mulVec_mulVec, h.design, zero_mulVec]

omit [Fintype q] [DecidableEq n] [DecidableEq q] in
/-- The variances of a contrast `Ny`: `∑ yᵢ²` under `K` and `∑ tᵢyᵢ²` under `Q`. -/
lemma IsCanonical.quad (h : IsCanonical K K' X N t) (y : m → ℝ) :
    (N *ᵥ y) ⬝ᵥ (K *ᵥ (N *ᵥ y)) = ∑ i, y i ^ 2 ∧
      (N *ᵥ y) ⬝ᵥ (K' *ᵥ (N *ᵥ y)) = ∑ i, t i * y i ^ 2 := by
  have e : ∀ Q : Matrix n n ℝ, (N *ᵥ y) ⬝ᵥ (Q *ᵥ (N *ᵥ y)) = y ⬝ᵥ ((Nᵀ * Q * N) *ᵥ y) := fun Q => by
    rw [dotProduct_comm, dotProduct_mulVec_eq_transpose_mulVec, dotProduct_comm]
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  rw [e, e, h.one, h.diag]
  constructor
  · simp [dotProduct, sq]
  · simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring

omit [Fintype q] [DecidableEq n] [DecidableEq q] in
/-- One canonical contrast: variance one under `K`, `tᵢ` under `Q`. -/
lemma IsCanonical.quad_single (h : IsCanonical K K' X N t) (i : m) :
    (N *ᵥ Pi.single i 1) ⬝ᵥ (K *ᵥ (N *ᵥ Pi.single i 1)) = 1 ∧
      (N *ᵥ Pi.single i 1) ⬝ᵥ (K' *ᵥ (N *ᵥ Pi.single i 1)) = t i := by
  have h1 := h.quad (Pi.single i 1)
  have e : ∀ s : m → ℝ, ∑ j, s j * (Pi.single i (1 : ℝ) : m → ℝ) j ^ 2 = s i := fun s => by
    rw [Finset.sum_eq_single i] <;> simp +contextual
  have e1 := e 1
  simp only [Pi.one_apply, one_mul] at e1
  rwa [e, e1] at h1

omit [Fintype q] [DecidableEq n] [DecidableEq q] in
lemma IsCanonical.single_ne_zero (h : IsCanonical K K' X N t) (i : m) :
    N *ᵥ Pi.single i 1 ≠ 0 := fun h0 => by
  have := (h.quad_single i).1
  rw [h0, zero_dotProduct] at this
  exact zero_ne_one this

omit [Fintype q] [DecidableEq n] [DecidableEq q] in
lemma IsCanonical.pos (h : IsCanonical K K' X N t) (hK' : K'.PosDef) (i : m) : 0 < t i := by
  have := hK'.dotProduct_mulVec_pos (h.single_ne_zero i)
  rwa [star_trivial, (h.quad_single i).2] at this

/-- **The BLUP in canonical contrasts**: any unbiased weights `a` plus, for each contrast, the
covariance `gᵢ` with what `a` leaves unexplained, `g = Nᵀ(ℓ - K̂a)`, divided by its variance. -/
theorem IsCanonical.blup_eq (h : IsCanonical K K' X N t) (hK' : K'.PosDef)
    (hX : Function.Injective X.mulVec) (a ℓ : n → ℝ) :
    blup K' X ℓ (Xᵀ *ᵥ a) = a + N *ᵥ fun i => (Nᵀ *ᵥ (ℓ - K' *ᵥ a)) i / t i := by
  obtain ⟨y, hy⟩ := h.span (blup K' X ℓ (Xᵀ *ᵥ a) - a) (by
    rw [mulVec_sub, transpose_mulVec_blup hK' hX, sub_self])
  have h1 : Nᵀ *ᵥ (K' *ᵥ (N *ᵥ y)) = Nᵀ *ᵥ (ℓ - K' *ᵥ a) := by
    have h2 := mulVec_blup hK' X ℓ (Xᵀ *ᵥ a)
    have h3 : K' *ᵥ (N *ᵥ y) = (ℓ - K' *ᵥ a) + (K' *ᵥ blup K' X ℓ (Xᵀ *ᵥ a) - ℓ) := by
      rw [← hy, mulVec_sub]; abel
    have h4 : Nᵀ * X = 0 := by
      have := congrArg transpose h.design
      simpa using this
    rw [h3, h2, mulVec_add, mulVec_mulVec _ Nᵀ X, h4, zero_mulVec, add_zero]
  rw [mulVec_mulVec, mulVec_mulVec, h.diag] at h1
  have h5 : y = fun i => (Nᵀ *ᵥ (ℓ - K' *ᵥ a)) i / t i := by
    funext i
    rw [← h1, mulVec_diagonal, mul_div_cancel_left₀ _ (h.pos hK' i).ne']
  rw [← h5, ← hy, add_sub_cancel]

omit [Fintype q] [DecidableEq n] [DecidableEq q] in
/-- The error of `a + Ny` is that of `a` plus `∑ (yᵢ² - 2yᵢgᵢ)`, `g = Nᵀ(ℓ - Ka)`. -/
theorem IsCanonical.predMse_add (h : IsCanonical K K' X N t) (hK : K.IsHermitian) (a ℓ : n → ℝ)
    (v : ℝ) (y : m → ℝ) :
    predMse K ℓ v (a + N *ᵥ y)
      = predMse K ℓ v a + ∑ i, (y i ^ 2 - 2 * (y i * (Nᵀ *ᵥ (ℓ - K *ᵥ a)) i)) := by
  have h1 := predMse_add_sub hK ℓ v a (N *ᵥ y)
  have h2 : (N *ᵥ y) ⬝ᵥ (ℓ - K *ᵥ a) = ∑ i, y i * (Nᵀ *ᵥ (ℓ - K *ᵥ a)) i := by
    rw [dotProduct_comm, dotProduct_mulVec_eq_transpose_mulVec, dotProduct_comm]; rfl
  rw [(h.quad y).1] at h1
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← h2, dotProduct_sub]
  linarith

/-- **The price of wrong moments, contrast by contrast.** The rule on `(K̂, ℓ̂)` against any
unbiased reference `a` whose normal equations the working moments get right up to one factor `λ`
(`ℓ̂ - K̂a = λ(ℓ - Ka) + Xγ`). The gain of the best rule over `a` is `∑ gᵢ²`; the rule loses `∑
(λ/tᵢ - 1)²gᵢ²` of it, `tᵢ` the working variance of the `i`-th canonical contrast (true variance
one). -/
theorem IsCanonical.loss_and_gain (h : IsCanonical K K' X N t) (hK : K.PosDef) (hK' : K'.PosDef)
    (hX : Function.Injective X.mulVec) {lam : ℝ} {a ℓ ℓ' : n → ℝ} {γ : q → ℝ}
    (ha : ℓ' - K' *ᵥ a = lam • (ℓ - K *ᵥ a) + X *ᵥ γ) (v : ℝ) :
    predMse K ℓ v (blup K' X ℓ' (Xᵀ *ᵥ a)) - predMse K ℓ v (blup K X ℓ (Xᵀ *ᵥ a))
        = ∑ i, (lam / t i - 1) ^ 2 * (Nᵀ *ᵥ (ℓ - K *ᵥ a)) i ^ 2 ∧
      predMse K ℓ v a - predMse K ℓ v (blup K X ℓ (Xᵀ *ᵥ a))
        = ∑ i, (Nᵀ *ᵥ (ℓ - K *ᵥ a)) i ^ 2 := by
  have hKK : IsCanonical K K X N (fun _ => 1) :=
    ⟨h.design, h.one, by rw [h.one, diagonal_one], h.span⟩
  have h4 : Nᵀ * X = 0 := by simpa using congrArg transpose h.design
  have h5 : Nᵀ *ᵥ (ℓ' - K' *ᵥ a) = lam • (Nᵀ *ᵥ (ℓ - K *ᵥ a)) := by
    rw [ha, mulVec_add, mulVec_mulVec, h4, zero_mulVec, add_zero, mulVec_smul]
  rw [h.blup_eq hK' hX, hKK.blup_eq hK hX, h5, h.predMse_add hK.1, h.predMse_add hK.1]
  constructor
  · rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · rw [sub_add_cancel_left, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

omit [Fintype q] [DecidableEq n] [DecidableEq q] in
/-- Every contrast has `λ` times its true variance within the share `ε` of its working variance iff
every canonical one does. -/
theorem IsCanonical.forall_sq_le_iff (h : IsCanonical K K' X N t) (hK' : K'.PosDef) {lam ε : ℝ}
    (hε : 0 ≤ ε) :
    (∀ c, Xᵀ *ᵥ c = 0 → |lam * (c ⬝ᵥ (K *ᵥ c)) - c ⬝ᵥ (K' *ᵥ c)| ≤ ε * (c ⬝ᵥ (K' *ᵥ c)))
      ↔ ∀ i, (lam / t i - 1) ^ 2 ≤ ε ^ 2 := by
  have e : ∀ i, (lam / t i - 1) ^ 2 ≤ ε ^ 2 ↔ |lam - t i| ≤ ε * t i := fun i => by
    have ht := h.pos hK' i
    rw [sq_le_sq, abs_of_nonneg hε, div_sub_one ht.ne', abs_div, abs_of_pos ht, div_le_iff₀ ht]
  simp only [e]
  constructor
  · intro h1 i
    have := h1 _ (h.transpose_mulVec (Pi.single i 1))
    rwa [(h.quad_single i).1, (h.quad_single i).2, mul_one] at this
  · intro h1 c hc
    obtain ⟨y, rfl⟩ := h.span c hc
    rw [(h.quad y).1, (h.quad y).2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg (y i)), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h1 i) (sq_nonneg _)

end Canonical

/-! ### Any wrong covariance: the share lost is at most the square of the worst relative error -/

/-- **Any wrong covariance** (Finding 141 (d)). The rule is the BLUP on working moments `(K̂, ℓ̂)`,
the reference `a` any unbiased weights whose normal equations the working moments get right up to
one factor `λ`. If for every contrast `λ` times the true variance differs from the working variance
by at most the share `ε` of the latter, the rule loses at most the share `ε²` of what the best rule
gains over `a`. For every target. -/
theorem predMse_blup_sub_le_sq_mul (hK : K.PosDef) (hK' : K'.PosDef)
    (hX : Function.Injective X.mulVec) {lam ε : ℝ}
    (h : ∀ c, Xᵀ *ᵥ c = 0 → |lam * (c ⬝ᵥ (K *ᵥ c)) - c ⬝ᵥ (K' *ᵥ c)| ≤ ε * (c ⬝ᵥ (K' *ᵥ c)))
    {a ℓ ℓ' : n → ℝ} {γ : q → ℝ} (ha : ℓ' - K' *ᵥ a = lam • (ℓ - K *ᵥ a) + X *ᵥ γ) (v : ℝ) :
    predMse K ℓ v (blup K' X ℓ' (Xᵀ *ᵥ a)) - predMse K ℓ v (blup K X ℓ (Xᵀ *ᵥ a))
      ≤ ε ^ 2 * (predMse K ℓ v a - predMse K ℓ v (blup K X ℓ (Xᵀ *ᵥ a))) := by
  obtain ⟨m, N, t, hN⟩ := exists_isCanonical hK hK'.1 X
  obtain ⟨h1, h2⟩ := hN.loss_and_gain hK hK' hX ha v
  rw [h1, h2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have ht := hN.pos hK' i
  have h3 := h _ (hN.transpose_mulVec (Pi.single i 1))
  rw [(hN.quad_single i).1, (hN.quad_single i).2, mul_one] at h3
  refine sq_le_sq' ?_ ?_
  · rw [div_sub_one ht.ne', le_div_iff₀ ht]; linarith [(abs_le.1 h3).1]
  · rw [div_sub_one ht.ne', div_le_iff₀ ht]; exact (abs_le.1 h3).2

/-- The same with strict inequalities, for a target that credibility affects: the best rule is not
the reference. -/
theorem predMse_blup_sub_lt_sq_mul (hK : K.PosDef) (hK' : K'.PosDef)
    (hX : Function.Injective X.mulVec) {lam ε : ℝ}
    (h : ∀ c, Xᵀ *ᵥ c = 0 → c ≠ 0 →
      |lam * (c ⬝ᵥ (K *ᵥ c)) - c ⬝ᵥ (K' *ᵥ c)| < ε * (c ⬝ᵥ (K' *ᵥ c)))
    {a ℓ ℓ' : n → ℝ} {γ : q → ℝ} (ha : ℓ' - K' *ᵥ a = lam • (ℓ - K *ᵥ a) + X *ᵥ γ) (v : ℝ)
    (hne : blup K X ℓ (Xᵀ *ᵥ a) ≠ a) :
    predMse K ℓ v (blup K' X ℓ' (Xᵀ *ᵥ a)) - predMse K ℓ v (blup K X ℓ (Xᵀ *ᵥ a))
      < ε ^ 2 * (predMse K ℓ v a - predMse K ℓ v (blup K X ℓ (Xᵀ *ᵥ a))) := by
  obtain ⟨m, N, t, hN⟩ := exists_isCanonical hK hK'.1 X
  obtain ⟨h1, h2⟩ := hN.loss_and_gain hK hK' hX ha v
  have hpos : 0 < ∑ i, (Nᵀ *ᵥ (ℓ - K *ᵥ a)) i ^ 2 := by
    rw [← h2, sub_pos]
    by_contra! hle
    exact hne (blup_unique hK hX ℓ v _ rfl hle).symm
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  have h4 : ∀ i, (lam / t i - 1) ^ 2 < ε ^ 2 := fun i => by
    have ht := hN.pos hK' i
    have h3 := h _ (hN.transpose_mulVec (Pi.single i 1)) (hN.single_ne_zero i)
    rw [(hN.quad_single i).1, (hN.quad_single i).2, mul_one] at h3
    refine sq_lt_sq' ?_ ?_
    · rw [div_sub_one ht.ne', lt_div_iff₀ ht]; linarith [(abs_lt.1 h3).1]
    · rw [div_sub_one ht.ne', div_lt_iff₀ ht]; exact (abs_lt.1 h3).2
  rw [h1, h2, Finset.mul_sum]
  exact Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_right (h4 i).le (sq_nonneg _))
    ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_right (h4 j) (lt_of_le_of_ne (sq_nonneg _) hj.symm)⟩

/-- **…and `ε²` is best possible.** Fixed `K`, `K̂` and reference `a` (a known tariff `a = 0`, or an
average): the rule loses at most the share `ε²` for *every* target **iff** every contrast's working
variance is right up to the relative error `ε`. -/
theorem forall_predMse_blup_sub_le_iff (hK : K.PosDef) (hK' : K'.PosDef)
    (hX : Function.Injective X.mulVec) {lam ε : ℝ} (hε : 0 ≤ ε) (a : n → ℝ) :
    (∀ (ℓ : n → ℝ) (v : ℝ),
        predMse K ℓ v (blup K' X (K' *ᵥ a + lam • (ℓ - K *ᵥ a)) (Xᵀ *ᵥ a))
            - predMse K ℓ v (blup K X ℓ (Xᵀ *ᵥ a))
          ≤ ε ^ 2 * (predMse K ℓ v a - predMse K ℓ v (blup K X ℓ (Xᵀ *ᵥ a))))
      ↔ ∀ c, Xᵀ *ᵥ c = 0 → |lam * (c ⬝ᵥ (K *ᵥ c)) - c ⬝ᵥ (K' *ᵥ c)| ≤ ε * (c ⬝ᵥ (K' *ᵥ c)) := by
  have ha : ∀ ℓ, K' *ᵥ a + lam • (ℓ - K *ᵥ a) - K' *ᵥ a
      = lam • (ℓ - K *ᵥ a) + X *ᵥ (0 : q → ℝ) := fun ℓ => by
    rw [add_sub_cancel_left, mulVec_zero, add_zero]
  refine ⟨fun h => ?_, fun h ℓ v => predMse_blup_sub_le_sq_mul hK hK' hX h (ha ℓ) v⟩
  obtain ⟨m, N, t, hN⟩ := exists_isCanonical hK hK'.1 X
  refine (hN.forall_sq_le_iff hK' hε).2 fun i => ?_
  have h1 := h (K *ᵥ a + K *ᵥ (N *ᵥ Pi.single i 1)) 0
  obtain ⟨h2, h3⟩ := hN.loss_and_gain hK hK' hX (ha (K *ᵥ a + K *ᵥ (N *ᵥ Pi.single i 1))) 0
  rw [h2, h3, add_sub_cancel_left, mulVec_mulVec, mulVec_mulVec, hN.one, one_mulVec,
    Finset.sum_eq_single i (by simp +contextual) (by simp),
    Finset.sum_eq_single i (by simp +contextual) (by simp)] at h1
  simpa using h1

/-- **Own experience: only the levels are wrong** (Finding 141 (d)). Noise `νV` with the right
pattern, working levels `L̂` of any shape, the average estimated with `K̂`'s weights. The rule loses
at most the share `ε²` of the best rule's gain over own experience `wᵀy`, for every `w`, **iff**
every contrast's working variance is right up to the relative error `ε` (at the noise's scale). -/
theorem forall_predMse_blup_sub_le_own_of_level_iff (hL : L.PosSemidef) (hV : V.PosDef)
    {L' : Matrix n n ℝ} {ν ε : ℝ} (hK' : (L' + ν • V).PosDef) (hX : Function.Injective X.mulVec)
    (hε : 0 ≤ ε) :
    (∀ w : n → ℝ,
        predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w)) (blup (L' + ν • V) X (L' *ᵥ w) (Xᵀ *ᵥ w))
            - predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w)) (blup (L + V) X (L *ᵥ w) (Xᵀ *ᵥ w))
          ≤ ε ^ 2 * (w ⬝ᵥ (V *ᵥ w)
            - predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w)) (blup (L + V) X (L *ᵥ w) (Xᵀ *ᵥ w))))
      ↔ ∀ c, Xᵀ *ᵥ c = 0 → |ν * (c ⬝ᵥ ((L + V) *ᵥ c)) - c ⬝ᵥ ((L' + ν • V) *ᵥ c)|
          ≤ ε * (c ⬝ᵥ ((L' + ν • V) *ᵥ c)) := by
  have hK : (L + V).PosDef := PosDef.posSemidef_add hL hV
  have hg : ∀ w, L *ᵥ w - (L + V) *ᵥ w = -(V *ᵥ w) := fun w => by rw [add_mulVec]; abel
  have ha : ∀ w, L' *ᵥ w - (L' + ν • V) *ᵥ w
      = ν • (L *ᵥ w - (L + V) *ᵥ w) + X *ᵥ (0 : q → ℝ) := fun w => by
    rw [hg, add_mulVec, smul_mulVec, mulVec_zero]; module
  have ho : ∀ w, predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w)) w = w ⬝ᵥ (V *ᵥ w) := predMse_own hL.1 V
  constructor
  · intro h
    obtain ⟨m, N, t, hN⟩ := exists_isCanonical hK hK'.1 X
    refine (hN.forall_sq_le_iff hK' hε).2 fun i => ?_
    set w := -(V⁻¹ *ᵥ ((L + V) *ᵥ (N *ᵥ Pi.single i 1))) with hw
    have h1 := h w
    obtain ⟨h2, h3⟩ := hN.loss_and_gain hK hK' hX (ha w) (w ⬝ᵥ (L *ᵥ w))
    have h4 : Nᵀ *ᵥ (L *ᵥ w - (L + V) *ᵥ w) = Pi.single i 1 := by
      have h5 : -(V *ᵥ w) = (L + V) *ᵥ (N *ᵥ Pi.single i 1) := by
        rw [hw, mulVec_neg, neg_neg, mulVec_mulVec _ V,
          mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hV.det_pos.ne'), one_mulVec]
      rw [hg, h5, mulVec_mulVec,
        mulVec_mulVec, hN.one, one_mulVec]
    rw [← ho, h2, h3, h4, Finset.sum_eq_single i (by simp +contextual) (by simp),
      Finset.sum_eq_single i (by simp +contextual) (by simp)] at h1
    simpa using h1
  · intro h w
    rw [← ho]
    exact predMse_blup_sub_le_sq_mul hK hK' hX h (ha w) _

/-- **The average or a known tariff: only the noise is wrong** (Finding 141 (d)). `K̂ = λL + V̂`,
levels with the right pattern, working noise `V̂` of any shape for which `a` is still a
noise-weighted average (`Va` and `V̂a` in the range of `X`; always so for a known mean, `a = 0`).
The rule loses at most the share `ε²` of the best rule's gain over `a`, for every target `ℓ`.
Without the condition on `V̂a` it fails: `lt_predMse_blup_wrong_noise_pattern`. -/
theorem predMse_blup_sub_le_average_of_noise (hL : L.PosSemidef) (hV : V.PosDef)
    {V' : Matrix n n ℝ} {lam ε : ℝ} (hK' : (lam • L + V').PosDef)
    (hX : Function.Injective X.mulVec)
    (h : ∀ c, Xᵀ *ᵥ c = 0 → |lam * (c ⬝ᵥ ((L + V) *ᵥ c)) - c ⬝ᵥ ((lam • L + V') *ᵥ c)|
      ≤ ε * (c ⬝ᵥ ((lam • L + V') *ᵥ c)))
    {a : n → ℝ} {γ γ' : q → ℝ} (ha : V *ᵥ a = X *ᵥ γ) (ha' : V' *ᵥ a = X *ᵥ γ') (ℓ : n → ℝ)
    (v : ℝ) :
    predMse (L + V) ℓ v (blup (lam • L + V') X (lam • ℓ) (Xᵀ *ᵥ a))
        - predMse (L + V) ℓ v (blup (L + V) X ℓ (Xᵀ *ᵥ a))
      ≤ ε ^ 2 * (predMse (L + V) ℓ v a - predMse (L + V) ℓ v (blup (L + V) X ℓ (Xᵀ *ᵥ a))) := by
  refine predMse_blup_sub_le_sq_mul (PosDef.posSemidef_add hL hV) hK' hX h
    (γ := lam • γ - γ') ?_ v
  rw [add_mulVec, add_mulVec, smul_mulVec, ha, ha', mulVec_sub, mulVec_smul]
  module

/-! ### A wrong `k`: the bounds -/

omit [DecidableEq n] in
/-- With both patterns right, `λK - K̂ = (λ - ν)V`: the relative error of a working variance is at
most `|λ/ν - 1|`. -/
lemma abs_quad_sub_add (hV : V.PosSemidef) {lam ν : ℝ} (hν : 0 < ν) (c : n → ℝ) :
    |lam * (c ⬝ᵥ ((L + V) *ᵥ c)) - c ⬝ᵥ ((lam • L + ν • V) *ᵥ c)|
        + |lam / ν - 1| * (lam * (c ⬝ᵥ (L *ᵥ c)))
      = |lam / ν - 1| * (c ⬝ᵥ ((lam • L + ν • V) *ᵥ c)) := by
  have h2 : 0 ≤ c ⬝ᵥ (V *ᵥ c) := by simpa using hV.dotProduct_mulVec_nonneg c
  simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [show lam * (c ⬝ᵥ (L *ᵥ c) + c ⬝ᵥ (V *ᵥ c)) - (lam * (c ⬝ᵥ (L *ᵥ c)) + ν * (c ⬝ᵥ (V *ᵥ c)))
      = (lam / ν - 1) * (ν * (c ⬝ᵥ (V *ᵥ c))) by field_simp; ring, abs_mul,
    abs_of_nonneg (mul_nonneg hν.le h2)]
  ring

/-- The reference of the average half: with `a` the noise-weighted average, the working moments get
`a`'s normal equations right up to the factor `λ`. -/
lemma smul_sub_mulVec_noise_gls (hV : V.PosDef) (X : Matrix n q ℝ) (lam ν : ℝ) (ℓ : n → ℝ)
    (x₀ : q → ℝ) : ∃ γ, lam • ℓ - (lam • L + ν • V) *ᵥ blup V X 0 x₀
      = lam • (ℓ - (L + V) *ᵥ blup V X 0 x₀) + X *ᵥ γ := by
  obtain ⟨γ, hγ⟩ := mulVec_blup_zero hV X x₀
  refine ⟨(lam - ν) • γ, ?_⟩
  rw [add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, hγ, mulVec_smul]
  module

omit [DecidableEq n] [DecidableEq q] in
/-- The reference of the own-experience half: the factor is `ν`. -/
lemma smul_level_sub_mulVec (X : Matrix n q ℝ) (lam ν : ℝ) (w : n → ℝ) :
    lam • (L *ᵥ w) - (lam • L + ν • V) *ᵥ w
      = ν • (L *ᵥ w - (L + V) *ᵥ w) + X *ᵥ (0 : q → ℝ) := by
  rw [add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, mulVec_zero]
  module

/-- **What a wrong `k` costs against the average: at most the share `(k/k̂ - 1)²`** (Finding
141 (b)). `K = L + V`, `K̂ = λL + νV`, so `k̂/k = ν/λ`. The rule loses at most `(λ/ν - 1)²` of what
the best rule gains over the average (or tariff `X`) weighted by the noise alone. Any design, any
levels `L ⪰ 0` and noise `V ≻ 0`, every target `ℓ`: one cohort, a total, a cohort without data. With
no columns in `X` the average is the known mean. -/
theorem predMse_blup_sub_le_average (hL : L.PosSemidef) (hV : V.PosDef) {lam ν : ℝ} (hl : 0 ≤ lam)
    (hν : 0 < ν) (hX : Function.Injective X.mulVec) (ℓ : n → ℝ) (v : ℝ) (x₀ : q → ℝ) :
    predMse (L + V) ℓ v (blup (lam • L + ν • V) X (lam • ℓ) x₀)
        - predMse (L + V) ℓ v (blup (L + V) X ℓ x₀)
      ≤ (lam / ν - 1) ^ 2 * (predMse (L + V) ℓ v (blup V X 0 x₀)
        - predMse (L + V) ℓ v (blup (L + V) X ℓ x₀)) := by
  obtain ⟨γ, hγ⟩ := smul_sub_mulVec_noise_gls (L := L) hV X lam ν ℓ x₀
  have := predMse_blup_sub_le_sq_mul (PosDef.posSemidef_add hL hV)
    (PosDef.posSemidef_add (hL.smul hl) (hV.smul hν)) hX (ε := |lam / ν - 1|) (fun c _ => by
      have h1 := abs_quad_sub_add (L := L) hV.posSemidef (lam := lam) hν c
      have h2 : 0 ≤ c ⬝ᵥ (L *ᵥ c) := by simpa using hL.dotProduct_mulVec_nonneg c
      nlinarith [mul_nonneg (abs_nonneg (lam / ν - 1)) (mul_nonneg hl h2)]) hγ v
  rwa [transpose_mulVec_blup hV hX, sq_abs] at this

/-- Strictly less than the share `(k/k̂ - 1)²`, when `k̂ ≠ k`, `L ≻ 0` and the best rule is not the
average. -/
theorem predMse_blup_sub_lt_average (hL : L.PosDef) (hV : V.PosDef) {lam ν : ℝ} (hl : 0 < lam)
    (hν : 0 < ν) (hr : lam ≠ ν) (hX : Function.Injective X.mulVec) (ℓ : n → ℝ) (v : ℝ)
    (x₀ : q → ℝ) (hne : blup (L + V) X ℓ x₀ ≠ blup V X 0 x₀) :
    predMse (L + V) ℓ v (blup (lam • L + ν • V) X (lam • ℓ) x₀)
        - predMse (L + V) ℓ v (blup (L + V) X ℓ x₀)
      < (lam / ν - 1) ^ 2 * (predMse (L + V) ℓ v (blup V X 0 x₀)
        - predMse (L + V) ℓ v (blup (L + V) X ℓ x₀)) := by
  obtain ⟨γ, hγ⟩ := smul_sub_mulVec_noise_gls (L := L) hV X lam ν ℓ x₀
  have h0 : 0 < |lam / ν - 1| := abs_pos.2 (by rwa [Ne, sub_eq_zero, div_eq_one_iff_eq hν.ne'])
  have := predMse_blup_sub_lt_sq_mul (hL.add hV)
    ((hL.smul hl).add (hV.smul hν)) hX (ε := |lam / ν - 1|) (fun c _ hc => by
      have h1 := abs_quad_sub_add (L := L) hV.posSemidef (lam := lam) hν c
      have h2 : 0 < c ⬝ᵥ (L *ᵥ c) := by simpa using hL.dotProduct_mulVec_pos hc
      nlinarith [mul_pos h0 (mul_pos hl h2)]) hγ v (by rwa [transpose_mulVec_blup hV hX])
  rwa [transpose_mulVec_blup hV hX, sq_abs] at this

/-- **What a wrong `k` costs against own experience: at most the share `(k̂/k - 1)²`** (Finding
141 (b)). The rule loses at most `(ν/λ - 1)²` of what the best rule gains over own experience `wᵀy`,
whose error is `wᵀVw`. Any design, any `L ⪰ 0`, `V ≻ 0`, every `w` (each cohort, each total). -/
theorem predMse_blup_sub_le_own (hL : L.PosSemidef) (hV : V.PosDef) {lam ν : ℝ} (hl : 0 < lam)
    (hν : 0 < ν) (hX : Function.Injective X.mulVec) (w : n → ℝ) :
    predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w))
          (blup (lam • L + ν • V) X (lam • (L *ᵥ w)) (Xᵀ *ᵥ w))
        - predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w)) (blup (L + V) X (L *ᵥ w) (Xᵀ *ᵥ w))
      ≤ (ν / lam - 1) ^ 2 * (w ⬝ᵥ (V *ᵥ w)
        - predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w)) (blup (L + V) X (L *ᵥ w) (Xᵀ *ᵥ w))) := by
  have := predMse_blup_sub_le_sq_mul (PosDef.posSemidef_add hL hV)
    (PosDef.posSemidef_add (hL.smul hl.le) (hV.smul hν)) hX (ε := |ν / lam - 1|) (fun c _ => by
      have h1 := abs_quad_sub_add (L := V) hL (lam := ν) hl c
      rw [add_comm V, add_comm (ν • V)] at h1
      have h2 : 0 ≤ c ⬝ᵥ (V *ᵥ c) := by simpa using hV.posSemidef.dotProduct_mulVec_nonneg c
      nlinarith [mul_nonneg (abs_nonneg (ν / lam - 1)) (mul_nonneg hν.le h2)])
    (smul_level_sub_mulVec X lam ν w) (w ⬝ᵥ (L *ᵥ w))
  rwa [sq_abs, predMse_own hL.1] at this

/-- Strictly less than the share `(k̂/k - 1)²`, when `k̂ ≠ k` and the best rule is not own
experience. -/
theorem predMse_blup_sub_lt_own (hL : L.PosSemidef) (hV : V.PosDef) {lam ν : ℝ} (hl : 0 < lam)
    (hν : 0 < ν) (hr : lam ≠ ν) (hX : Function.Injective X.mulVec) (w : n → ℝ)
    (hne : blup (L + V) X (L *ᵥ w) (Xᵀ *ᵥ w) ≠ w) :
    predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w))
          (blup (lam • L + ν • V) X (lam • (L *ᵥ w)) (Xᵀ *ᵥ w))
        - predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w)) (blup (L + V) X (L *ᵥ w) (Xᵀ *ᵥ w))
      < (ν / lam - 1) ^ 2 * (w ⬝ᵥ (V *ᵥ w)
        - predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w)) (blup (L + V) X (L *ᵥ w) (Xᵀ *ᵥ w))) := by
  have h0 : 0 < |ν / lam - 1| :=
    abs_pos.2 (by rw [Ne, sub_eq_zero, div_eq_one_iff_eq hl.ne']; exact hr.symm)
  have := predMse_blup_sub_lt_sq_mul (PosDef.posSemidef_add hL hV)
    (PosDef.posSemidef_add (hL.smul hl.le) (hV.smul hν)) hX (ε := |ν / lam - 1|) (fun c _ hc => by
      have h1 := abs_quad_sub_add (L := V) hL (lam := ν) hl c
      rw [add_comm V, add_comm (ν • V)] at h1
      have h2 : 0 < c ⬝ᵥ (V *ᵥ c) := by simpa using hV.dotProduct_mulVec_pos hc
      nlinarith [mul_pos h0 (mul_pos hν h2)])
    (smul_level_sub_mulVec X lam ν w) (w ⬝ᵥ (L *ᵥ w)) hne
  rwa [sq_abs, predMse_own hL.1] at this

/-! ### One cohort is enough -/

/-- The error of a single cohort with known mean, level variance `1` and noise variance `d`, when
`r` times the right `k` is used: the factor is `ẑ = 1/(1 + rd)` and the error `ẑ²d + (1 - ẑ)²`. -/
noncomputable def oneCohortMse (d r : ℝ) : ℝ :=
  (1 / (1 + r * d)) ^ 2 * d + (1 - 1 / (1 + r * d)) ^ 2

/-- A wrong `k` for one cohort: `ε(d, r) - ε(d, 1) = d²(r - 1)²/((1 + rd)²(1 + d))`. -/
lemma oneCohortMse_sub {d r : ℝ} (hd : 0 < d) (hr : 0 < r) :
    oneCohortMse d r - oneCohortMse d 1 = (d * (r - 1) / (1 + r * d)) ^ 2 / (1 + d) := by
  have : 0 < 1 + r * d := by positivity
  have : 0 < 1 + d := by positivity
  unfold oneCohortMse
  rw [one_mul]
  field_simp
  ring

/-- **One cohort is enough, singular levels allowed** (Finding 141 (a)). For levels `L ⪰ 0` (e.g.
`ZGZᵀ` for raw data cells), noise `V ≻ 0` and any design there are single cohorts with total
variance one, level variance `zᵢ ∈ [0, 1)` and noise `1 - zᵢ`, such that for *every* target `wᵀθ`
the errors of the rule, the best rule, own experience and the average weighted by the noise alone
are one constant `ρ ≥ 0` plus the same mixture (`ωᵢ ≥ 0`) of the errors of these cohorts: `ẑ²(1 - z)
+ (1 - ẑ)²z` with `ẑ = λz/(λz + ν(1 - z))`, then `z(1 - z)`, `1 - z` and `z`. -/
theorem exists_mixture_of_posSemidef (hL : L.PosSemidef) (hV : V.PosDef)
    (hX : Function.Injective X.mulVec) :
    ∃ (m : ℕ) (z : Fin m → ℝ), (∀ i, 0 ≤ z i ∧ z i < 1) ∧ (L.PosDef → ∀ i, 0 < z i) ∧
      ∀ w : n → ℝ, ∃ (ρ : ℝ) (ω : Fin m → ℝ), 0 ≤ ρ ∧ (∀ i, 0 ≤ ω i) ∧
      (∀ lam ν : ℝ, 0 < lam → 0 < ν →
        predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w))
            (blup (lam • L + ν • V) X (lam • (L *ᵥ w)) (Xᵀ *ᵥ w))
          = ρ + ∑ i, ω i * ((lam * z i / (lam * z i + ν * (1 - z i))) ^ 2 * (1 - z i)
            + (1 - lam * z i / (lam * z i + ν * (1 - z i))) ^ 2 * z i)) ∧
      predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w)) (blup (L + V) X (L *ᵥ w) (Xᵀ *ᵥ w))
        = ρ + ∑ i, ω i * (z i * (1 - z i)) ∧
      w ⬝ᵥ (V *ᵥ w) = ρ + ∑ i, ω i * (1 - z i) ∧
      predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w)) (blup V X 0 (Xᵀ *ᵥ w))
        = ρ + ∑ i, ω i * z i := by
  have hK : (L + V).PosDef := PosDef.posSemidef_add hL hV
  obtain ⟨m, N, t, hN⟩ := exists_isCanonical hK hV.1 X
  have ht : ∀ i, 0 < t i := hN.pos hV
  have hq : ∀ i, (N *ᵥ Pi.single i 1) ⬝ᵥ (L *ᵥ (N *ᵥ Pi.single i 1)) = 1 - t i := fun i => by
    have h2 := (hN.quad_single i).1
    rw [add_mulVec, dotProduct_add, (hN.quad_single i).2] at h2
    linarith
  have ht1 : ∀ i, 0 ≤ 1 - t i := fun i => by
    have h1 := hL.dotProduct_mulVec_nonneg (N *ᵥ Pi.single i 1)
    rwa [star_trivial, hq] at h1
  -- the same contrasts are canonical for every `K̂ = λL + νV`
  have hN' : ∀ lam ν : ℝ,
      IsCanonical (L + V) (lam • L + ν • V) X N (fun i => lam * (1 - t i) + ν * t i) :=
      fun lam ν => by
    refine ⟨hN.design, hN.one, ?_, hN.span⟩
    have e : lam • L + ν • V = lam • (L + V) + (ν - lam) • V := by module
    rw [e, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul, hN.one, hN.diag, ← diagonal_one, ← diagonal_smul, ← diagonal_smul,
      diagonal_add]
    congr 1; funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨m, fun i => 1 - t i, fun i => ⟨ht1 i, by linarith [ht i]⟩, fun hL' i => ?_, fun w => ?_⟩
  · have h1 := hL'.dotProduct_mulVec_pos (hN.single_ne_zero i)
    rwa [star_trivial, hq] at h1
  simp only [sub_sub_cancel]
  set c := Nᵀ *ᵥ (V *ᵥ w) with hc
  have hg : L *ᵥ w - (L + V) *ᵥ w = -(V *ᵥ w) := by rw [add_mulVec]; abel
  have hrule : ∀ lam ν : ℝ, 0 < lam → 0 < ν →
      predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w))
          (blup (lam • L + ν • V) X (lam • (L *ᵥ w)) (Xᵀ *ᵥ w))
        = w ⬝ᵥ (V *ᵥ w) - ∑ i, c i ^ 2 / t i
          + ∑ i, c i ^ 2 / t i ^ 2 * ((lam * (1 - t i) / (lam * (1 - t i) + ν * t i)) ^ 2 * t i
            + (1 - lam * (1 - t i) / (lam * (1 - t i) + ν * t i)) ^ 2 * (1 - t i)) := by
    intro lam ν hl hν
    have e : lam • (L *ᵥ w) - (lam • L + ν • V) *ᵥ w = -(ν • (V *ᵥ w)) := by
      rw [add_mulVec, smul_mulVec, smul_mulVec]; abel
    rw [(hN' lam ν).blup_eq (PosDef.posSemidef_add (hL.smul hl.le) (hV.smul hν)) hX, e,
      hN.predMse_add hK.1, hg, predMse_own hL.1, mulVec_neg, mulVec_neg, mulVec_smul, ← hc, sub_add,
      ← Finset.sum_sub_distrib, ← sub_neg_eq_add, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := ht i
    have h3 : 0 < lam * (1 - t i) + ν * t i :=
      add_pos_of_nonneg_of_pos (mul_nonneg hl.le (ht1 i)) (mul_pos hν h1)
    have h4 : 1 - lam * (1 - t i) / (lam * (1 - t i) + ν * t i)
        = ν * t i / (lam * (1 - t i) + ν * t i) := by
      rw [eq_div_iff h3.ne', sub_mul, div_mul_cancel₀ _ h3.ne']; ring
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    rw [h4]
    field_simp
    ring
  refine ⟨w ⬝ᵥ (V *ᵥ w) - ∑ i, c i ^ 2 / t i, fun i => c i ^ 2 / t i ^ 2, ?_,
    fun i => div_nonneg (sq_nonneg _) (sq_nonneg _), hrule, ?_, ?_, ?_⟩
  · -- `ρ` is the noise of what `N` leaves of `w`
    have h1 := predMse_add_sub hV.1 0 0 w (N *ᵥ fun i => -(c i / t i))
    have h2 : (N *ᵥ fun i => -(c i / t i)) ⬝ᵥ (V *ᵥ w) = ∑ i, -(c i / t i) * c i := by
      rw [dotProduct_comm, dotProduct_mulVec_eq_transpose_mulVec, dotProduct_comm]; rfl
    have h3 := hV.posSemidef.dotProduct_mulVec_nonneg (w + N *ᵥ fun i => -(c i / t i))
    simp only [predMse, dotProduct_zero, mul_zero, sub_zero, add_zero, h2, (hN.quad _).2] at h1
    rw [star_trivial] at h3
    have h4 : ∑ i, t i * (-(c i / t i)) ^ 2 + 2 * ∑ i, -(c i / t i) * c i
        = -∑ i, c i ^ 2 / t i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := (ht i).ne'
      field_simp
      ring
    linarith
  · have := hrule 1 1 one_pos one_pos
    simp only [one_smul, one_mul, sub_add_cancel, div_one, sub_sub_cancel] at this
    rw [this]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · rw [sub_add, eq_comm, sub_eq_self, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 := (ht i).ne'
    field_simp
    ring
  · rw [hN.blup_eq hV hX, hN.predMse_add hK.1, hg, predMse_own hL.1, zero_sub, mulVec_neg, ← hc,
      sub_add, ← Finset.sum_sub_distrib, ← sub_neg_eq_add, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := (ht i).ne'
    simp only [Pi.neg_apply]
    field_simp
    ring

/-- The error of one such cohort, written out. -/
lemma mixture_term_eq {lam ν z : ℝ} (h : 0 < lam * z + ν * (1 - z)) :
    (lam * z / (lam * z + ν * (1 - z))) ^ 2 * (1 - z)
        + (1 - lam * z / (lam * z + ν * (1 - z))) ^ 2 * z
      = z * (1 - z) * (lam ^ 2 * z + ν ^ 2 * (1 - z)) / (lam * z + ν * (1 - z)) ^ 2 := by
  have e : 1 - lam * z / (lam * z + ν * (1 - z)) = ν * (1 - z) / (lam * z + ν * (1 - z)) := by
    rw [eq_div_iff h.ne', sub_mul, div_mul_cancel₀ _ h.ne']; ring
  rw [e, div_pow, div_pow, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
  congr 1
  ring

/-- …and what a wrong `k` adds to it. -/
lemma mixture_term_sub {lam ν z : ℝ} (h : 0 < lam * z + ν * (1 - z)) :
    (lam * z / (lam * z + ν * (1 - z))) ^ 2 * (1 - z)
        + (1 - lam * z / (lam * z + ν * (1 - z))) ^ 2 * z - z * (1 - z)
      = (z * (1 - z)) ^ 2 * ((lam - ν) / (lam * z + ν * (1 - z))) ^ 2 := by
  rw [mixture_term_eq h, div_pow, ← mul_div_assoc, div_sub' (pow_ne_zero 2 h.ne')]
  congr 1
  ring

/-- **One cohort is enough** (Finding 141 (a)). For given levels `L ≻ 0`, noise `V ≻ 0` and design
`X` there are noise variances `dᵢ > 0` of single cohorts (level variance one, known mean) such that
the error of *every* target `wᵀθ` is `ρ + ∑ ωᵢ ε(dᵢ, r)` with `ρ, ωᵢ ≥ 0` that do not depend on `r`:
for the rule on `K̂ = λL + νV` with `r = ν/λ = k̂/k`, the best rule (`r = 1`), own experience (`r =
0`, `ε = d`) and the average weighted by the noise alone (`r = ∞`, `ε = 1`). -/
theorem exists_mixture (hL : L.PosDef) (hV : V.PosDef) (hX : Function.Injective X.mulVec) :
    ∃ (m : ℕ) (d : Fin m → ℝ), (∀ i, 0 < d i) ∧ ∀ w : n → ℝ, ∃ (ρ : ℝ) (ω : Fin m → ℝ),
      0 ≤ ρ ∧ (∀ i, 0 ≤ ω i) ∧
      (∀ lam ν : ℝ, 0 < lam → 0 < ν →
        predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w))
            (blup (lam • L + ν • V) X (lam • (L *ᵥ w)) (Xᵀ *ᵥ w))
          = ρ + ∑ i, ω i * oneCohortMse (d i) (ν / lam)) ∧
      predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w)) (blup (L + V) X (L *ᵥ w) (Xᵀ *ᵥ w))
        = ρ + ∑ i, ω i * oneCohortMse (d i) 1 ∧
      w ⬝ᵥ (V *ᵥ w) = ρ + ∑ i, ω i * d i ∧
      predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w)) (blup V X 0 (Xᵀ *ᵥ w)) = ρ + ∑ i, ω i := by
  obtain ⟨m, z, hz, hz', h⟩ := exists_mixture_of_posSemidef hL.posSemidef hV hX
  have h0 : ∀ i, 0 < z i := hz' hL
  have h1 : ∀ i, 0 < 1 - z i := fun i => sub_pos.2 (hz i).2
  refine ⟨m, fun i => (1 - z i) / z i, fun i => div_pos (h1 i) (h0 i), fun w => ?_⟩
  obtain ⟨ρ, ω, hρ, hω, h2, h3, h4, h5⟩ := h w
  refine ⟨ρ, fun i => ω i * z i, hρ, fun i => mul_nonneg (hω i) (h0 i).le, fun lam ν hl hν => ?_,
    ?_, ?_, h5⟩
  · rw [h2 lam ν hl hν]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have h6 := h0 i
    have h7 := h1 i
    have h8 : 0 < lam * z i + ν * (1 - z i) := by positivity
    have e : 1 / (1 + ν / lam * ((1 - z i) / z i)) = lam * z i / (lam * z i + ν * (1 - z i)) := by
      have : 1 + ν / lam * ((1 - z i) / z i) = (lam * z i + ν * (1 - z i)) / (lam * z i) := by
        field_simp
      rw [this, one_div_div]
    unfold oneCohortMse
    rw [e]
    generalize lam * z i / (lam * z i + ν * (1 - z i)) = f
    field_simp
  · rw [h3]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have h6 := (h0 i).ne'
    have e : 1 / (1 + 1 * ((1 - z i) / z i)) = z i := by
      have : 1 + 1 * ((1 - z i) / z i) = 1 / z i := by field_simp; ring
      rw [this, one_div_one_div]
    unfold oneCohortMse
    rw [e]
    field_simp
    ring
  · rw [h4]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have h6 := (h0 i).ne'
    field_simp

/-- **The share lost is a weighted mean of squared relative errors in a weight** (Finding 141 (b)).
There are canonical factors `zᵢ ∈ (0, 1)`, given by `L`, `V` and `X`, and for every target `wᵀθ`
weights `αᵢ, βᵢ ≥ 0`, none depending on `k̂`, such that with `ẑᵢ` the factor that `k̂ = (ν/λ)k`
gives in place of `zᵢ`: the rule loses `∑ αᵢ(1 - ẑᵢ/zᵢ)²` when the best rule gains `∑ αᵢ` over the
average weighted by the noise alone, and the same loss is `∑ βᵢ(1 - (1 - ẑᵢ)/(1 - zᵢ))²` when the
best rule gains `∑ βᵢ` over own experience. -/
theorem exists_share_eq_mean (hL : L.PosDef) (hV : V.PosDef) (hX : Function.Injective X.mulVec) :
    ∃ (m : ℕ) (z : Fin m → ℝ), (∀ i, 0 < z i ∧ z i < 1) ∧
      ∀ w : n → ℝ, ∃ α β : Fin m → ℝ, (∀ i, 0 ≤ α i) ∧ (∀ i, 0 ≤ β i) ∧
      (∀ lam ν : ℝ, 0 < lam → 0 < ν →
        predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w))
              (blup (lam • L + ν • V) X (lam • (L *ᵥ w)) (Xᵀ *ᵥ w))
            - predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w)) (blup (L + V) X (L *ᵥ w) (Xᵀ *ᵥ w))
          = ∑ i, α i * (1 - z i / (z i + ν / lam * (1 - z i)) / z i) ^ 2 ∧
        predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w))
              (blup (lam • L + ν • V) X (lam • (L *ᵥ w)) (Xᵀ *ᵥ w))
            - predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w)) (blup (L + V) X (L *ᵥ w) (Xᵀ *ᵥ w))
          = ∑ i, β i * (1 - (1 - z i / (z i + ν / lam * (1 - z i))) / (1 - z i)) ^ 2) ∧
      predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w)) (blup V X 0 (Xᵀ *ᵥ w))
          - predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w)) (blup (L + V) X (L *ᵥ w) (Xᵀ *ᵥ w))
        = ∑ i, α i ∧
      w ⬝ᵥ (V *ᵥ w)
          - predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w)) (blup (L + V) X (L *ᵥ w) (Xᵀ *ᵥ w))
        = ∑ i, β i := by
  obtain ⟨m, d, hd, h⟩ := exists_mixture hL hV hX
  have hd1 : ∀ i, 0 < 1 + d i := fun i => by linarith [hd i]
  refine ⟨m, fun i => 1 / (1 + d i), fun i => ⟨one_div_pos.2 (hd1 i), ?_⟩, fun w => ?_⟩
  · rw [div_lt_one (hd1 i)]; linarith [hd i]
  obtain ⟨ρ, ω, -, hω, h1, h2, h3, h4⟩ := h w
  refine ⟨fun i => ω i / (1 + d i), fun i => ω i * d i ^ 2 / (1 + d i),
    fun i => div_nonneg (hω i) (hd1 i).le,
    fun i => div_nonneg (mul_nonneg (hω i) (sq_nonneg _)) (hd1 i).le, fun lam ν hl hν => ?_, ?_, ?_⟩
  · have hr : 0 < ν / lam := div_pos hν hl
    have key : ∀ i, 1 / (1 + d i) / (1 / (1 + d i) + ν / lam * (1 - 1 / (1 + d i)))
        = 1 / (1 + ν / lam * d i) := fun i => by
      have h5 := hd i
      have h6 := hd1 i
      have e : 1 / (1 + d i) + ν / lam * (1 - 1 / (1 + d i))
          = (1 + ν / lam * d i) / (1 + d i) := by
        generalize ν / lam = r
        field_simp
        ring
      have h7 : 0 < 1 + ν / lam * d i := by positivity
      rw [e]
      field_simp
    simp only [key]
    rw [h1 lam ν hl hν, h2, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    generalize ν / lam = r at hr
    constructor <;>
    · refine Finset.sum_congr rfl fun i _ => ?_
      have h5 := hd i
      have h6 := hd1 i
      have h7 : 0 < 1 + r * d i := by positivity
      have h8 := h5.ne'
      have h9 : 1 - 1 / (1 + d i) = d i / (1 + d i) := by field_simp; ring
      rw [← mul_sub, oneCohortMse_sub h5 hr]
      try rw [h9]
      field_simp
      ring
  · rw [h4, h2, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h6 := hd1 i
    simp only [oneCohortMse, one_mul]
    field_simp
    ring
  · rw [h3, h2, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h6 := hd1 i
    simp only [oneCohortMse, one_mul]
    field_simp
    ring

/-- **Against the best rule: at most the share `(r - 1)²/(4r)` of its error**, `r = ν/λ = k̂/k`
(Mahler's bound for one risk, here for every target in every portfolio; Finding 141 (b)). -/
theorem predMse_blup_sub_le_best (hL : L.PosSemidef) (hV : V.PosDef) {lam ν : ℝ} (hl : 0 < lam)
    (hν : 0 < ν) (hX : Function.Injective X.mulVec) (w : n → ℝ) :
    predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w))
          (blup (lam • L + ν • V) X (lam • (L *ᵥ w)) (Xᵀ *ᵥ w))
        - predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w)) (blup (L + V) X (L *ᵥ w) (Xᵀ *ᵥ w))
      ≤ (ν / lam - 1) ^ 2 / (4 * (ν / lam))
        * predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w)) (blup (L + V) X (L *ᵥ w) (Xᵀ *ᵥ w)) := by
  obtain ⟨m, z, hz, -, h⟩ := exists_mixture_of_posSemidef hL hV hX
  obtain ⟨ρ, ω, hρ, hω, h1, h2, -, -⟩ := h w
  rw [h1 lam ν hl hν, h2, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, mul_add,
    Finset.mul_sum]
  refine le_add_of_nonneg_of_le (by positivity) (Finset.sum_le_sum fun i _ => ?_)
  have h5 := (hz i).1
  have h6 := sub_pos.2 (hz i).2
  have h7 : 0 < lam * z i + ν * (1 - z i) :=
    add_pos_of_nonneg_of_pos (mul_nonneg hl.le h5) (mul_pos hν h6)
  rw [← mul_sub, mixture_term_sub h7, mul_left_comm (_ / _)]
  refine mul_le_mul_of_nonneg_left ?_ (hω i)
  have e : (ν / lam - 1) ^ 2 / (4 * (ν / lam)) = (lam - ν) ^ 2 / (4 * lam * ν) := by
    field_simp
    ring
  rw [e, sq (z i * (1 - z i)), mul_assoc, mul_comm (_ / _)]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg h5 h6.le)
  rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg (lam - ν)) (sq_nonneg (lam * z i - ν * (1 - z i)))]

/-- **How bad a too small `k` can be against the average**: for `r = ν/λ = k̂/k < 1` the error of
the rule is at most `1/(4r(1 - r))` times that of the average weighted by the noise alone, for every
target in every portfolio (S219 for one risk). For `r < 1/2` it is best possible
(`forall_predMse_blup_le_mul_average_iff`). -/
theorem predMse_blup_le_mul_average (hL : L.PosSemidef) (hV : V.PosDef) {lam ν : ℝ} (hν : 0 < ν)
    (h : ν < lam) (hX : Function.Injective X.mulVec) (w : n → ℝ) :
    predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w))
        (blup (lam • L + ν • V) X (lam • (L *ᵥ w)) (Xᵀ *ᵥ w))
      ≤ lam ^ 2 / (4 * ν * (lam - ν))
        * predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w)) (blup V X 0 (Xᵀ *ᵥ w)) := by
  have hl := hν.trans h
  have h' := sub_pos.2 h
  obtain ⟨m, z, hz, -, hm⟩ := exists_mixture_of_posSemidef hL hV hX
  obtain ⟨ρ, ω, hρ, hω, h1, -, -, h4⟩ := hm w
  rw [h1 lam ν hl hν, h4, mul_add, Finset.mul_sum]
  refine add_le_add (le_mul_of_one_le_left hρ ?_) (Finset.sum_le_sum fun i _ => ?_)
  · rw [one_le_div (by positivity)]
    nlinarith [sq_nonneg (lam - 2 * ν)]
  have h5 := (hz i).1
  have h6 := sub_pos.2 (hz i).2
  have h7 : 0 < lam * z i + ν * (1 - z i) :=
    add_pos_of_nonneg_of_pos (mul_nonneg hl.le h5) (mul_pos hν h6)
  rw [mixture_term_eq h7, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (hω i)
  rw [mul_assoc, mul_div_assoc, mul_comm (_ / _)]
  refine mul_le_mul_of_nonneg_left ?_ h5
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg ((lam - 2 * ν) * (ν * (1 - z i)) - lam ^ 2 * z i)]

/-- **How bad a too large `k` can be against own experience**: for `r = ν/λ = k̂/k > 1` the error of
the rule is at most `r²/(4(r - 1))` times that of own experience, for every target in every
portfolio (S219 for one risk). For `r > 2` it is best possible
(`forall_predMse_blup_le_mul_own_iff`). -/
theorem predMse_blup_le_mul_own (hL : L.PosSemidef) (hV : V.PosDef) {lam ν : ℝ} (hl : 0 < lam)
    (h : lam < ν) (hX : Function.Injective X.mulVec) (w : n → ℝ) :
    predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w))
        (blup (lam • L + ν • V) X (lam • (L *ᵥ w)) (Xᵀ *ᵥ w))
      ≤ ν ^ 2 / (4 * lam * (ν - lam)) * (w ⬝ᵥ (V *ᵥ w)) := by
  have hν := hl.trans h
  have h' := sub_pos.2 h
  obtain ⟨m, z, hz, -, hm⟩ := exists_mixture_of_posSemidef hL hV hX
  obtain ⟨ρ, ω, hρ, hω, h1, -, h4, -⟩ := hm w
  rw [h1 lam ν hl hν, h4, mul_add, Finset.mul_sum]
  refine add_le_add (le_mul_of_one_le_left hρ ?_) (Finset.sum_le_sum fun i _ => ?_)
  · rw [one_le_div (by positivity)]
    nlinarith [sq_nonneg (ν - 2 * lam)]
  have h5 := (hz i).1
  have h6 := sub_pos.2 (hz i).2
  have h7 : 0 < lam * z i + ν * (1 - z i) :=
    add_pos_of_nonneg_of_pos (mul_nonneg hl.le h5) (mul_pos hν h6)
  rw [mixture_term_eq h7, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (hω i)
  rw [mul_comm (z i), mul_assoc, mul_div_assoc, mul_comm (_ / _)]
  refine mul_le_mul_of_nonneg_left ?_ h6.le
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (ν ^ 2 * (1 - z i) - lam * (ν - 2 * lam) * z i)]

/-- **The nearer `k`, the better** (Finding 141 (b)): for every target the error of the rule falls
as `k̂/k = ν/λ` rises to one… -/
theorem predMse_blup_anti (hL : L.PosSemidef) (hV : V.PosDef) {lam ν lam' ν' : ℝ} (hl : 0 < lam)
    (hν : 0 < ν) (hl' : 0 < lam') (hν' : 0 < ν') (h1 : ν / lam ≤ ν' / lam') (h2 : ν' / lam' ≤ 1)
    (hX : Function.Injective X.mulVec) (w : n → ℝ) :
    predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w))
        (blup (lam' • L + ν' • V) X (lam' • (L *ᵥ w)) (Xᵀ *ᵥ w))
      ≤ predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w))
        (blup (lam • L + ν • V) X (lam • (L *ᵥ w)) (Xᵀ *ᵥ w)) := by
  obtain ⟨m, z, hz, -, h⟩ := exists_mixture_of_posSemidef hL hV hX
  obtain ⟨ρ, ω, hρ, hω, h3, -⟩ := h w
  rw [div_le_div_iff₀ hl hl'] at h1
  rw [div_le_one hl'] at h2
  rw [h3 _ _ hl hν, h3 _ _ hl' hν']
  refine add_le_add_right (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hω i)) _
  have h5 := (hz i).1
  have h6 := sub_pos.2 (hz i).2
  have h7 : 0 < lam * z i + ν * (1 - z i) :=
    add_pos_of_nonneg_of_pos (mul_nonneg hl.le h5) (mul_pos hν h6)
  have h8 : 0 < lam' * z i + ν' * (1 - z i) :=
    add_pos_of_nonneg_of_pos (mul_nonneg hl'.le h5) (mul_pos hν' h6)
  rw [← sub_le_sub_iff_right (z i * (1 - z i)), mixture_term_sub h7, mixture_term_sub h8]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  refine pow_le_pow_left₀ (div_nonneg (sub_nonneg.2 h2) h8.le) ?_ 2
  rw [div_le_div_iff₀ h8 h7]
  linarith

/-- …and rises after it. -/
theorem predMse_blup_mono (hL : L.PosSemidef) (hV : V.PosDef) {lam ν lam' ν' : ℝ} (hl : 0 < lam)
    (hν : 0 < ν) (hl' : 0 < lam') (hν' : 0 < ν') (h1 : 1 ≤ ν / lam) (h2 : ν / lam ≤ ν' / lam')
    (hX : Function.Injective X.mulVec) (w : n → ℝ) :
    predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w))
        (blup (lam • L + ν • V) X (lam • (L *ᵥ w)) (Xᵀ *ᵥ w))
      ≤ predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w))
        (blup (lam' • L + ν' • V) X (lam' • (L *ᵥ w)) (Xᵀ *ᵥ w)) := by
  obtain ⟨m, z, hz, -, h⟩ := exists_mixture_of_posSemidef hL hV hX
  obtain ⟨ρ, ω, hρ, hω, h3, -⟩ := h w
  rw [one_le_div hl] at h1
  rw [div_le_div_iff₀ hl hl'] at h2
  rw [h3 _ _ hl hν, h3 _ _ hl' hν']
  refine add_le_add_right (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hω i)) _
  have h5 := (hz i).1
  have h6 := sub_pos.2 (hz i).2
  have h7 : 0 < lam * z i + ν * (1 - z i) :=
    add_pos_of_nonneg_of_pos (mul_nonneg hl.le h5) (mul_pos hν h6)
  have h8 : 0 < lam' * z i + ν' * (1 - z i) :=
    add_pos_of_nonneg_of_pos (mul_nonneg hl'.le h5) (mul_pos hν' h6)
  rw [← sub_le_sub_iff_right (z i * (1 - z i)), mixture_term_sub h7, mixture_term_sub h8]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [← neg_sub ν, ← neg_sub ν', neg_div, neg_div, neg_sq, neg_sq]
  refine pow_le_pow_left₀ (div_nonneg (sub_nonneg.2 h1) h7.le) ?_ 2
  rw [div_le_div_iff₀ h7 h8]
  linarith

/-! ### The bounds are best possible -/

/-- Equal cohorts, `L = sI`, `V = uI`, and a contrast `w`: the rule is the factor
`λs/(λs + νu)` on `wᵀy`. -/
lemma blup_smul_one (hX : Function.Injective X.mulVec) {lam ν s u : ℝ} (hl : 0 < lam) (hν : 0 < ν)
    (hs : 0 < s) (hu : 0 < u) {w : n → ℝ} (hw : Xᵀ *ᵥ w = 0) :
    blup (lam • (s • (1 : Matrix n n ℝ)) + ν • (u • (1 : Matrix n n ℝ))) X
        (lam • ((s • (1 : Matrix n n ℝ)) *ᵥ w)) (Xᵀ *ᵥ w)
      = (lam * s / (lam * s + ν * u)) • w := by
  have hK' : (lam • (s • (1 : Matrix n n ℝ)) + ν • (u • (1 : Matrix n n ℝ))).PosDef :=
    ((PosDef.one.smul hs).smul hl).add ((PosDef.one.smul hu).smul hν)
  have h0 : 0 < lam * s + ν * u := by positivity
  refine (eq_blup_of_normal hK' hX _ _ (c := 0) ?_ (by rw [mulVec_smul, hw, smul_zero])).symm
  rw [mulVec_zero, sub_eq_zero]
  simp only [smul_mulVec, one_mulVec, smul_smul, ← add_smul]
  congr 1
  field_simp

omit [Fintype q] [DecidableEq q] in
/-- …and its error. -/
lemma predMse_smul_one (s u f : ℝ) (w : n → ℝ) :
    predMse (s • (1 : Matrix n n ℝ) + u • (1 : Matrix n n ℝ)) ((s • (1 : Matrix n n ℝ)) *ᵥ w)
        (w ⬝ᵥ ((s • (1 : Matrix n n ℝ)) *ᵥ w)) (f • w)
      = ((f - 1) ^ 2 * s + f ^ 2 * u) * (w ⬝ᵥ w) := by
  simp only [predMse, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  ring

/-- Equal cohorts and a contrast `w ≠ 0`: the loss, the best error and the gains over the average
(here `0`) and own experience. -/
lemma equal_cohorts (hX : Function.Injective X.mulVec) {lam ν s u : ℝ} (hl : 0 < lam) (hν : 0 < ν)
    (hs : 0 < s) (hu : 0 < u) {w : n → ℝ} (hw : Xᵀ *ᵥ w = 0) :
    let L : Matrix n n ℝ := s • 1
    let V : Matrix n n ℝ := u • 1
    let best := predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w)) (blup (L + V) X (L *ᵥ w) (Xᵀ *ᵥ w))
    predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w))
          (blup (lam • L + ν • V) X (lam • (L *ᵥ w)) (Xᵀ *ᵥ w)) - best
        = (s * u * (lam - ν) / (lam * s + ν * u)) ^ 2 / (s + u) * (w ⬝ᵥ w) ∧
      best = s * u / (s + u) * (w ⬝ᵥ w) ∧
      predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w)) (blup V X 0 (Xᵀ *ᵥ w)) - best
        = s ^ 2 / (s + u) * (w ⬝ᵥ w) ∧
      w ⬝ᵥ (V *ᵥ w) - best = u ^ 2 / (s + u) * (w ⬝ᵥ w) := by
  intro L V best
  have h0 : 0 < lam * s + ν * u := by positivity
  have h1 : 0 < s + u := by positivity
  have hb : best = s * u / (s + u) * (w ⬝ᵥ w) := by
    have := blup_smul_one hX one_pos one_pos hs hu hw
    simp only [one_smul, one_mul] at this
    change predMse (s • (1 : Matrix n n ℝ) + u • (1 : Matrix n n ℝ))
      ((s • (1 : Matrix n n ℝ)) *ᵥ w) _
      (blup (s • (1 : Matrix n n ℝ) + u • (1 : Matrix n n ℝ)) X ((s • (1 : Matrix n n ℝ)) *ᵥ w)
        (Xᵀ *ᵥ w)) = _
    rw [this, predMse_smul_one]
    field_simp
    ring
  refine ⟨?_, hb, ?_, ?_⟩
  · rw [hb, blup_smul_one hX hl hν hs hu hw, predMse_smul_one]
    field_simp
    ring
  · have e : blup V X 0 (Xᵀ *ᵥ w) = (0 : ℝ) • w := by rw [hw]; simp [blup]
    rw [hb, e, predMse_smul_one]
    field_simp
    ring
  · rw [hb]
    simp only [V, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    field_simp
    ring

/-- **`(k/k̂ - 1)²` is best possible against the average**: if the design leaves a contrast, a share
`C` bounds the loss in every portfolio and for every target **iff** `C ≥ (λ/ν - 1)²`. -/
theorem forall_predMse_blup_sub_le_average_iff (hX : Function.Injective X.mulVec)
    (hc : ∃ c : n → ℝ, Xᵀ *ᵥ c = 0 ∧ c ≠ 0) {lam ν C : ℝ} (hl : 0 < lam) (hν : 0 < ν) :
    (∀ L V : Matrix n n ℝ, L.PosDef → V.PosDef → ∀ w : n → ℝ,
        predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w))
              (blup (lam • L + ν • V) X (lam • (L *ᵥ w)) (Xᵀ *ᵥ w))
            - predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w)) (blup (L + V) X (L *ᵥ w) (Xᵀ *ᵥ w))
          ≤ C * (predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w)) (blup V X 0 (Xᵀ *ᵥ w))
            - predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w)) (blup (L + V) X (L *ᵥ w) (Xᵀ *ᵥ w))))
      ↔ (lam / ν - 1) ^ 2 ≤ C := by
  constructor
  · intro h
    obtain ⟨w, hw, hw0⟩ := hc
    have hW : 0 < w ⬝ᵥ w := by simpa using (PosDef.one (n := n) (R := ℝ)).dotProduct_mulVec_pos hw0
    have h1 : ∀ s : ℝ, 0 < s → ((lam - ν) / (lam * s + ν)) ^ 2 ≤ C := fun s hs => by
      have h2 := h (s • 1) ((1 : ℝ) • 1) (PosDef.one.smul hs) (PosDef.one.smul one_pos) w
      obtain ⟨h3, -, h4, -⟩ := equal_cohorts hX hl hν hs one_pos hw
      rw [h3, h4, ← mul_assoc, mul_le_mul_iff_left₀ hW, ← mul_div_assoc,
        div_le_div_iff_of_pos_right (by positivity), mul_one, mul_one] at h2
      have h0 : 0 < lam * s + ν := by positivity
      rw [show s * (lam - ν) / (lam * s + ν) = s * ((lam - ν) / (lam * s + ν)) by ring, mul_pow,
        mul_comm C] at h2
      exact le_of_mul_le_mul_left h2 (by positivity)
    have h2 : Filter.Tendsto (fun s : ℝ => ((lam - ν) / (lam * s + ν)) ^ 2)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (((lam - ν) / (lam * 0 + ν)) ^ 2)) := by
      refine (ContinuousAt.tendsto ?_).mono_left nhdsWithin_le_nhds
      have : lam * 0 + ν ≠ 0 := by simpa using hν.ne'
      fun_prop (disch := exact this)
    have h3 := le_of_tendsto h2 (Filter.eventually_of_mem self_mem_nhdsWithin h1)
    rwa [mul_zero, zero_add, ← div_sub_one hν.ne'] at h3
  · intro hC L V hL hV w
    refine (predMse_blup_sub_le_average hL.posSemidef hV hl.le hν hX _ _ _).trans
      (mul_le_mul_of_nonneg_right hC (sub_nonneg.2 ?_))
    exact blup_optimal (hL.add hV) hX _ _ _ (transpose_mulVec_blup hV hX _ _)

/-- **`(k̂/k - 1)²` is best possible against own experience**, in the same sense. -/
theorem forall_predMse_blup_sub_le_own_iff (hX : Function.Injective X.mulVec)
    (hc : ∃ c : n → ℝ, Xᵀ *ᵥ c = 0 ∧ c ≠ 0) {lam ν C : ℝ} (hl : 0 < lam) (hν : 0 < ν) :
    (∀ L V : Matrix n n ℝ, L.PosDef → V.PosDef → ∀ w : n → ℝ,
        predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w))
              (blup (lam • L + ν • V) X (lam • (L *ᵥ w)) (Xᵀ *ᵥ w))
            - predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w)) (blup (L + V) X (L *ᵥ w) (Xᵀ *ᵥ w))
          ≤ C * (w ⬝ᵥ (V *ᵥ w)
            - predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w)) (blup (L + V) X (L *ᵥ w) (Xᵀ *ᵥ w))))
      ↔ (ν / lam - 1) ^ 2 ≤ C := by
  constructor
  · intro h
    obtain ⟨w, hw, hw0⟩ := hc
    have hW : 0 < w ⬝ᵥ w := by simpa using (PosDef.one (n := n) (R := ℝ)).dotProduct_mulVec_pos hw0
    have h1 : ∀ u : ℝ, 0 < u → ((ν - lam) / (lam + ν * u)) ^ 2 ≤ C := fun u hu => by
      have h2 := h ((1 : ℝ) • 1) (u • 1) (PosDef.one.smul one_pos) (PosDef.one.smul hu) w
      obtain ⟨h3, -, -, h4⟩ := equal_cohorts hX hl hν one_pos hu hw
      rw [h3, h4, ← mul_assoc, mul_le_mul_iff_left₀ hW, ← mul_div_assoc,
        div_le_div_iff_of_pos_right (by positivity), one_mul, mul_one] at h2
      have h0 : 0 < lam + ν * u := by positivity
      rw [show u * (lam - ν) / (lam + ν * u) = u * -((ν - lam) / (lam + ν * u)) by ring, mul_pow,
        neg_sq, mul_comm C] at h2
      exact le_of_mul_le_mul_left h2 (by positivity)
    have h2 : Filter.Tendsto (fun u : ℝ => ((ν - lam) / (lam + ν * u)) ^ 2)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (((ν - lam) / (lam + ν * 0)) ^ 2)) := by
      refine (ContinuousAt.tendsto ?_).mono_left nhdsWithin_le_nhds
      have : lam + ν * 0 ≠ 0 := by simpa using hl.ne'
      fun_prop (disch := exact this)
    have h3 := le_of_tendsto h2 (Filter.eventually_of_mem self_mem_nhdsWithin h1)
    rwa [mul_zero, add_zero, ← div_sub_one hl.ne'] at h3
  · intro hC L V hL hV w
    refine (predMse_blup_sub_le_own hL.posSemidef hV hl hν hX _).trans
      (mul_le_mul_of_nonneg_right hC (sub_nonneg.2 ?_))
    rw [← predMse_own hL.1 V w]
    exact blup_optimal (hL.add hV) hX _ _ _ rfl

/-- **`(r - 1)²/(4r)` is best possible against the best rule**, in the same sense. -/
theorem forall_predMse_blup_sub_le_best_iff (hX : Function.Injective X.mulVec)
    (hc : ∃ c : n → ℝ, Xᵀ *ᵥ c = 0 ∧ c ≠ 0) {lam ν C : ℝ} (hl : 0 < lam) (hν : 0 < ν) :
    (∀ L V : Matrix n n ℝ, L.PosDef → V.PosDef → ∀ w : n → ℝ,
        predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w))
              (blup (lam • L + ν • V) X (lam • (L *ᵥ w)) (Xᵀ *ᵥ w))
            - predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w)) (blup (L + V) X (L *ᵥ w) (Xᵀ *ᵥ w))
          ≤ C * predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w)) (blup (L + V) X (L *ᵥ w) (Xᵀ *ᵥ w)))
      ↔ (ν / lam - 1) ^ 2 / (4 * (ν / lam)) ≤ C := by
  constructor
  · intro h
    obtain ⟨w, hw, hw0⟩ := hc
    have hW : 0 < w ⬝ᵥ w := by simpa using (PosDef.one (n := n) (R := ℝ)).dotProduct_mulVec_pos hw0
    have h2 := h (ν • 1) (lam • 1) (PosDef.one.smul hν) (PosDef.one.smul hl) w
    obtain ⟨h3, h4, -, -⟩ := equal_cohorts hX hl hν hν hl hw
    rw [h3, h4, ← mul_assoc, mul_le_mul_iff_left₀ hW, ← mul_div_assoc,
      div_le_div_iff_of_pos_right (by positivity)] at h2
    refine le_of_mul_le_mul_right (le_of_eq_of_le ?_ h2) (mul_pos hν hl)
    field_simp
    ring
  · intro hC L V hL hV w
    refine (predMse_blup_sub_le_best hL.posSemidef hV hl hν hX _).trans
      (mul_le_mul_of_nonneg_right hC ?_)
    rw [predMse_level_eq hL.1]
    have h1 := hL.posSemidef.dotProduct_mulVec_nonneg (blup (L + V) X (L *ᵥ w) (Xᵀ *ᵥ w) - w)
    have h2 := hV.posSemidef.dotProduct_mulVec_nonneg (blup (L + V) X (L *ᵥ w) (Xᵀ *ᵥ w))
    rw [star_trivial] at h1 h2
    exact add_nonneg h1 h2

/-- For `k̂ < k/2` the factor `1/(4r(1 - r))` against the average is best possible. -/
theorem forall_predMse_blup_le_mul_average_iff (hX : Function.Injective X.mulVec)
    (hc : ∃ c : n → ℝ, Xᵀ *ᵥ c = 0 ∧ c ≠ 0) {lam ν C : ℝ} (hν : 0 < ν) (h : 2 * ν < lam) :
    (∀ L V : Matrix n n ℝ, L.PosDef → V.PosDef → ∀ w : n → ℝ,
        predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w))
            (blup (lam • L + ν • V) X (lam • (L *ᵥ w)) (Xᵀ *ᵥ w))
          ≤ C * predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w)) (blup V X 0 (Xᵀ *ᵥ w)))
      ↔ lam ^ 2 / (4 * ν * (lam - ν)) ≤ C := by
  have hl : 0 < lam := by linarith
  have h' : 0 < lam - 2 * ν := by linarith
  have h'' : 0 < lam - ν := by linarith
  constructor
  · intro h1
    obtain ⟨w, hw, hw0⟩ := hc
    have hW : 0 < w ⬝ᵥ w := by simpa using (PosDef.one (n := n) (R := ℝ)).dotProduct_mulVec_pos hw0
    have hs : 0 < ν * (lam - 2 * ν) := by positivity
    have hu : 0 < lam ^ 2 := by positivity
    have h2 := h1 ((ν * (lam - 2 * ν)) • 1) (lam ^ 2 • 1) (PosDef.one.smul hs)
      (PosDef.one.smul hu) w
    obtain ⟨h3, h4, h5, -⟩ := equal_cohorts hX hl hν hs hu hw
    rw [sub_eq_iff_eq_add.1 h3, sub_eq_iff_eq_add.1 h5, h4, ← add_mul, ← add_mul, ← mul_assoc C,
      mul_le_mul_iff_left₀ hW] at h2
    refine le_of_mul_le_mul_right (le_of_eq_of_le ?_ h2)
      (by positivity : 0 < (ν * (lam - 2 * ν)) ^ 2 / (ν * (lam - 2 * ν) + lam ^ 2)
        + ν * (lam - 2 * ν) * lam ^ 2 / (ν * (lam - 2 * ν) + lam ^ 2))
    have e : lam * (ν * (lam - 2 * ν)) + ν * lam ^ 2 = 2 * (ν * lam * (lam - ν)) := by ring
    rw [e]
    field_simp
    ring
  · intro hC L V hL hV w
    refine (predMse_blup_le_mul_average hL.posSemidef hV hν (by linarith) hX _).trans
      (mul_le_mul_of_nonneg_right hC ?_)
    rw [predMse_level_eq hL.1]
    have h1 := hL.posSemidef.dotProduct_mulVec_nonneg (blup V X 0 (Xᵀ *ᵥ w) - w)
    have h2 := hV.posSemidef.dotProduct_mulVec_nonneg (blup V X 0 (Xᵀ *ᵥ w))
    rw [star_trivial] at h1 h2
    exact add_nonneg h1 h2

/-- For `k̂ > 2k` the factor `r²/(4(r - 1))` against own experience is best possible. -/
theorem forall_predMse_blup_le_mul_own_iff (hX : Function.Injective X.mulVec)
    (hc : ∃ c : n → ℝ, Xᵀ *ᵥ c = 0 ∧ c ≠ 0) {lam ν C : ℝ} (hl : 0 < lam) (h : 2 * lam < ν) :
    (∀ L V : Matrix n n ℝ, L.PosDef → V.PosDef → ∀ w : n → ℝ,
        predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w))
            (blup (lam • L + ν • V) X (lam • (L *ᵥ w)) (Xᵀ *ᵥ w))
          ≤ C * (w ⬝ᵥ (V *ᵥ w)))
      ↔ ν ^ 2 / (4 * lam * (ν - lam)) ≤ C := by
  have hν : 0 < ν := by linarith
  have h' : 0 < ν - 2 * lam := by linarith
  have h'' : 0 < ν - lam := by linarith
  constructor
  · intro h1
    obtain ⟨w, hw, hw0⟩ := hc
    have hW : 0 < w ⬝ᵥ w := by simpa using (PosDef.one (n := n) (R := ℝ)).dotProduct_mulVec_pos hw0
    have hu : 0 < lam * (ν - 2 * lam) := by positivity
    have hs : 0 < ν ^ 2 := by positivity
    have h2 := h1 (ν ^ 2 • 1) ((lam * (ν - 2 * lam)) • 1) (PosDef.one.smul hs)
      (PosDef.one.smul hu) w
    obtain ⟨h3, h4, -, h5⟩ := equal_cohorts hX hl hν hs hu hw
    rw [sub_eq_iff_eq_add.1 h3, sub_eq_iff_eq_add.1 h5, h4, ← add_mul, ← add_mul, ← mul_assoc C,
      mul_le_mul_iff_left₀ hW] at h2
    refine le_of_mul_le_mul_right (le_of_eq_of_le ?_ h2)
      (by positivity : 0 < (lam * (ν - 2 * lam)) ^ 2 / (ν ^ 2 + lam * (ν - 2 * lam))
        + ν ^ 2 * (lam * (ν - 2 * lam)) / (ν ^ 2 + lam * (ν - 2 * lam)))
    have e : lam * ν ^ 2 + ν * (lam * (ν - 2 * lam)) = 2 * (ν * lam * (ν - lam)) := by ring
    rw [e]
    field_simp
    ring
  · intro hC L V hL hV w
    refine (predMse_blup_le_mul_own hL.posSemidef hV hl (by linarith) hX _).trans
      (mul_le_mul_of_nonneg_right hC ?_)
    simpa using hV.posSemidef.dotProduct_mulVec_nonneg w

/-! ### Where it fails: a wrong noise pattern and an estimated average -/

/-- **A wrong noise pattern can lose where there is nothing to gain over an estimated average**
(Finding 141 (d)). No share bounds the loss. Three independent cohorts, `L = I`, noise variances
`(1, 2, 3)`, working ones `(3, 1, 1)`, one unknown mean. Every contrast's working variance is right
up to `80 %`, but for the target `w = (1, 1/2, 1/3)` the average with the right noise weights is
itself the best rule (error `11/6`), so there is nothing to gain, and the credibility rule has error
`413/144`. So `predMse_blup_sub_le_sq_mul` needs its condition on the reference. -/
theorem lt_predMse_blup_wrong_noise_pattern :
    let L : Matrix (Fin 3) (Fin 3) ℝ := 1
    let V : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 2, 3]
    let V' : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![3, 1, 1]
    let X : Matrix (Fin 3) Unit ℝ := replicateCol Unit 1
    let w : Fin 3 → ℝ := ![1, 1 / 2, 1 / 3]
    (∀ c, Xᵀ *ᵥ c = 0 →
        |c ⬝ᵥ ((L + V) *ᵥ c) - c ⬝ᵥ ((L + V') *ᵥ c)| ≤ 4 / 5 * (c ⬝ᵥ ((L + V') *ᵥ c))) ∧
      blup V X 0 (Xᵀ *ᵥ w) = blup (L + V) X (L *ᵥ w) (Xᵀ *ᵥ w) ∧
      predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w)) (blup V X 0 (Xᵀ *ᵥ w)) = 11 / 6 ∧
      predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w)) (blup (L + V') X (L *ᵥ w) (Xᵀ *ᵥ w))
        = 413 / 144 ∧
      predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w)) (blup V X 0 (Xᵀ *ᵥ w))
        < predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w)) (blup (L + V') X (L *ᵥ w) (Xᵀ *ᵥ w)) := by
  intro L V V' X w
  have hV : V.PosDef := PosDef.diagonal (by intro i; fin_cases i <;> simp)
  have hV' : V'.PosDef := PosDef.diagonal (by intro i; fin_cases i <;> simp)
  have hL : L.PosDef := PosDef.one
  have hX : Function.Injective X.mulVec := by
    intro u w h
    funext i
    have := congrFun h 0
    simpa [X, mulVec, dotProduct] using this
  have hXc : ∀ a : ℝ, X *ᵥ (fun _ => a) = fun _ => a := fun a => by
    funext i; simp [X, mulVec, dotProduct]
  have hd : ∀ a b : Fin 3 → ℝ, (L + diagonal a) *ᵥ b = fun i => (1 + a i) * b i := fun a b => by
    funext i; simp only [L, add_mulVec, one_mulVec, Pi.add_apply, mulVec_diagonal]; ring
  have h1 : w = blup V X 0 (Xᵀ *ᵥ w) := by
    refine eq_blup_of_normal hV hX _ _ (c := fun _ => 1) ?_ rfl
    rw [hXc]; funext i; fin_cases i <;> simp [V, w, mulVec_diagonal]
  have h2 : w = blup (L + V) X (L *ᵥ w) (Xᵀ *ᵥ w) := by
    refine eq_blup_of_normal (hL.add hV) hX _ _ (c := fun _ => 1) ?_ rfl
    rw [hXc, hd]; funext i; fin_cases i <;> simp [L, w] <;> norm_num
  have h3 : (![29 / 60, 43 / 60, 19 / 30] : Fin 3 → ℝ) = blup (L + V') X (L *ᵥ w) (Xᵀ *ᵥ w) := by
    refine eq_blup_of_normal (hL.add hV') hX _ _ (c := fun _ => 14 / 15) ?_ ?_
    · rw [hXc, hd]; funext i; fin_cases i <;> simp [L, w] <;> norm_num
    · funext i; simp [X, w, mulVec, dotProduct, Fin.sum_univ_three]; norm_num
  have h4 : predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w)) (blup V X 0 (Xᵀ *ᵥ w)) = 11 / 6 := by
    rw [← h1]
    simp only [predMse, V, hd, L, one_mulVec, dotProduct, Fin.sum_univ_three, w, cons_val_zero,
      cons_val_one, cons_val]
    norm_num
  have h5 : predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w)) (blup (L + V') X (L *ᵥ w) (Xᵀ *ᵥ w))
      = 413 / 144 := by
    rw [← h3]
    simp only [predMse, V, hd, L, one_mulVec, dotProduct, Fin.sum_univ_three, w, cons_val_zero,
      cons_val_one, cons_val]
    norm_num
  refine ⟨fun c hc => ?_, h1.symm.trans h2, h4, h5, by rw [h4, h5]; norm_num⟩
  have hc' : c 0 + c 1 + c 2 = 0 := by
    have := congrFun hc ()
    simpa [X, mulVec, dotProduct, Fin.sum_univ_three] using this
  have e0 : c 0 = -(c 1 + c 2) := by linarith
  simp only [V, V', hd, dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one, cons_val, e0]
  rw [abs_le]
  constructor <;>
    nlinarith [sq_nonneg (c 1 + c 2), sq_nonneg (c 1), sq_nonneg (c 2),
      sq_nonneg (c 1 + 9 / 10 * c 2)]

end Core
end Credibility
