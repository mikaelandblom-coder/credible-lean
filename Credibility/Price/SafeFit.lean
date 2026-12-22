import Credibility.Core.JointCov
/-!
# When a rate fitted on wrong second moments is still safe (Finding 133; extension)

Data `y` with `Cov y = K`, a target with `Cov(y, θ) = ℓ`, a design `X` (`E y = Xβ`). The rule is the
BLUP on *working* moments `K̂ ≻ 0`, `ℓ̂`. It is a fixed part plus the own-data part `cᵀy`,
`c = R̂ℓ̂` with `R̂ = residK K̂ X` (`blup_eq_add_residK`), a contrast: `Xᵀc = 0`. The reference is a
rule `a` without own data, with `Ka` in the range of `X`: a known tariff (`a = 0`) or the true GLS
weights (`mulVec_blup_zero`). Any design; no columns (`q` empty) is a known mean.

* **Exact** (`predMse_add_sub_of_range`): `MSE(a + c) - MSE(a) = cᵀKc - 2cᵀℓ`.
* **Factor two, every target at once** (`forall_predMse_add_residK_le_iff`): with `ℓ̂ = λℓ` the
  fit is no worse than the reference for every target **iff** no contrast has more than `2/λ` times
  its working variance. If every contrast has more, it is worse for every target it moves
  (`lt_predMse_add_residK`).
* **`k` within a factor two** (`K = L + V`, `K̂ = λL + νV`, target `wᵀθ`, any `w`; `ν/λ = k̂/k`):
  never worse than the tariff for all `L, V` iff `ν/λ ≥ 1/2` (`forall_predMse_tariff_le_iff`), never
  worse than own experience `wᵀy` iff `ν/λ ≤ 2` (`forall_predMse_blup_le_own_iff`), the latter also
  with the average estimated by `K̂`'s weights. Own experience is the first point with the *noise* as
  target (`blup_eq_own_sub`, `predMse_own_sub`).
* **Each half needs one pattern only**: against the tariff the levels' pattern, with noise of any
  shape not understated by more than two (`predMse_tariff_le`); against own experience the noise's
  pattern, with levels of any shape not understated by more than two
  (`predMse_blup_le_own_of_level`). By model: `Price/SafeFitModels`.
* **Against an average, one cohort at a time**: never worse than the average weighted by the noise
  alone, e.g. by volume (`predMse_blup_le_average`, `predMse_blup_le_noise_gls`), but it can be worse
  than an average with `K̂`'s weights (`lt_predMse_blup_fitted_average`: two cohorts, `k` halved).
  Both, and own experience, instantiate `predMse_blup_le_of_ref` (any unbiased reference).
* **The stated error** (`predMse_blup_le_stated`): if no combination of data and target free of `β`
  has more than `κ` times its working variance, the true MSE is at most `κ` times the stated one.

`K̂`, `ℓ̂` are given numbers: if estimated from data independent of `y`, the statements hold given
them. Second moments only; `predMse` is the actual mean squared error (`Target.mse_portLin` in
`BlupMoments`). Prior art (`studies/literature.md` §10cs): the own-experience half is of the kind of
Theobald (1974) for ridge regression; the stated error with known means is Stein (1999, §3.2);
Mahler (1986) bounds the cost of a wrong `k` against the best rule.
-/

open Matrix

namespace Credibility
namespace Core

variable {n q : Type*} [Fintype n] [Fintype q] [DecidableEq n] [DecidableEq q]
  {K K' L V : Matrix n n ℝ} {X : Matrix n q ℝ}

/-! ### The fixed part and the own-data part -/

/-- **The BLUP is a fixed part plus an own-data part**: the GLS predictor of the target's mean plus
the contrast `Rℓ`, `R = residK K X`. -/
theorem blup_eq_add_residK (K : Matrix n n ℝ) (X : Matrix n q ℝ) (ℓ : n → ℝ) (x₀ : q → ℝ) :
    blup K X ℓ x₀ = blup K X 0 x₀ + residK K X *ᵥ ℓ := by
  simp only [blup, residK, sub_mulVec, mulVec_add, mulVec_sub, mulVec_zero, zero_add, sub_zero,
    ← mulVec_mulVec]
  abel

/-- `(Rr)ᵀK(Rr) = (Rr)ᵀr`: the own-data part has the variance of its covariance with `r`. -/
theorem residK_quad (hK : K.PosDef) (hX : Function.Injective X.mulVec) (r : n → ℝ) :
    (residK K X *ᵥ r) ⬝ᵥ (K *ᵥ (residK K X *ᵥ r)) = (residK K X *ᵥ r) ⬝ᵥ r := by
  rw [mulVec_residK hK, dotProduct_sub, dotProduct_mulVec_eq_transpose_mulVec,
    transpose_mulVec_residK hK hX, zero_dotProduct, sub_zero]

/-- Every contrast is the own-data part of some target: `R(Kc) = c` if `Xᵀc = 0`. -/
theorem residK_mulVec_mulVec (hK : K.PosDef) (hX : Function.Injective X.mulVec) {c : n → ℝ}
    (hc : Xᵀ *ᵥ c = 0) : residK K X *ᵥ (K *ᵥ c) = c :=
  (eq_residK_mulVec hK hX (c := 0) hc (by rw [mulVec_zero, add_zero])).symm

/-- The GLS weights satisfy `Ka ∈ range X`. -/
theorem mulVec_blup_zero (hK : K.PosDef) (X : Matrix n q ℝ) (x₀ : q → ℝ) :
    ∃ γ, K *ᵥ blup K X 0 x₀ = X *ᵥ γ :=
  ⟨_, (sub_zero _).symm.trans (mulVec_blup hK X 0 x₀)⟩

omit [DecidableEq n] in
/-- Adding `c` to any weights `a`: `MSE(a + c) - MSE(a) = (cᵀKc - 2cᵀℓ) + 2cᵀKa`. -/
theorem predMse_add_sub (hK : K.IsHermitian) (ℓ : n → ℝ) (v : ℝ) (a c : n → ℝ) :
    predMse K ℓ v (a + c) - predMse K ℓ v a
      = (c ⬝ᵥ (K *ᵥ c) - 2 * (c ⬝ᵥ ℓ)) + 2 * (c ⬝ᵥ (K *ᵥ a)) := by
  have h := predMse_sub_predMse_sub hK ℓ v (a + c) c
  rw [add_sub_cancel_right, mulVec_add, dotProduct_sub, dotProduct_add] at h
  linarith

omit [DecidableEq n] [DecidableEq q] in
/-- **The excess of the own-data part, exactly**: `MSE(a + c) - MSE(a) = cᵀKc - 2cᵀℓ` for a
contrast `c` and a reference with `Ka ∈ range X` (a known tariff `a = 0`, or the true GLS
weights). -/
theorem predMse_add_sub_of_range (hK : K.IsHermitian) (ℓ : n → ℝ) (v : ℝ) {a c : n → ℝ}
    {γ : q → ℝ} (ha : K *ᵥ a = X *ᵥ γ) (hc : Xᵀ *ᵥ c = 0) :
    predMse K ℓ v (a + c) - predMse K ℓ v a = c ⬝ᵥ (K *ᵥ c) - 2 * (c ⬝ᵥ ℓ) := by
  classical
  rw [predMse_add_sub hK, ha, dotProduct_mulVec_eq_transpose_mulVec X, hc, zero_dotProduct]
  ring

omit [Fintype q] [DecidableEq q] in
/-- With a known mean (no columns in the design) the own-data part is `K⁻¹ℓ`. -/
theorem residK_of_isEmpty [Fintype q] [DecidableEq q] [IsEmpty q] (K : Matrix n n ℝ)
    (X : Matrix n q ℝ) : residK K X = K⁻¹ := by
  have h : X = 0 := by ext _ j; exact isEmptyElim j
  simp [residK, h]

/-! ### Factor two -/

/-- **The factor two, one target.** `ℓ = sr`, `ℓ̂ = tr`, `c = R̂ℓ̂`. If the contrast `c` has at most
`2s/t` times its working variance, then `cᵀKc ≤ 2cᵀℓ`. -/
theorem quad_residK_le (hK' : K'.PosDef) (hX : Function.Injective X.mulVec) (r : n → ℝ) {s t : ℝ}
    (ht : 0 < t)
    (h : ∀ c, Xᵀ *ᵥ c = 0 → c ⬝ᵥ (K *ᵥ c) ≤ 2 * (s / t) * (c ⬝ᵥ (K' *ᵥ c))) :
    (residK K' X *ᵥ (t • r)) ⬝ᵥ (K *ᵥ (residK K' X *ᵥ (t • r)))
      ≤ 2 * ((residK K' X *ᵥ (t • r)) ⬝ᵥ (s • r)) := by
  refine (h _ (transpose_mulVec_residK hK' hX _)).trans_eq ?_
  rw [residK_quad hK' hX, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  field_simp

/-- The other side: if every contrast `c ≠ 0` has more, then `cᵀKc > 2cᵀℓ` unless `c = 0`. -/
theorem lt_quad_residK (hK' : K'.PosDef) (hX : Function.Injective X.mulVec) (r : n → ℝ) {s t : ℝ}
    (ht : 0 < t)
    (h : ∀ c, Xᵀ *ᵥ c = 0 → c ≠ 0 → 2 * (s / t) * (c ⬝ᵥ (K' *ᵥ c)) < c ⬝ᵥ (K *ᵥ c))
    (hr : residK K' X *ᵥ (t • r) ≠ 0) :
    2 * ((residK K' X *ᵥ (t • r)) ⬝ᵥ (s • r))
      < (residK K' X *ᵥ (t • r)) ⬝ᵥ (K *ᵥ (residK K' X *ᵥ (t • r))) := by
  refine lt_of_eq_of_lt ?_ (h _ (transpose_mulVec_residK hK' hX _) hr)
  rw [residK_quad hK' hX, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  field_simp

/-- **Safe for every target iff the factor is at most two.** `ℓ̂ = λℓ`, `K̂ ≻ 0` any working
covariance, `a` a reference without own data. The fitted rate is no worse than the reference for
every target `ℓ` (each cohort, each total) **iff** `cᵀKc ≤ (2/λ)cᵀK̂c` for every contrast `c`. -/
theorem forall_predMse_add_residK_le_iff (hK : K.IsHermitian) (hK' : K'.PosDef)
    (hX : Function.Injective X.mulVec) {a : n → ℝ} {γ : q → ℝ} (ha : K *ᵥ a = X *ᵥ γ) {lam : ℝ}
    (hl : 0 < lam) :
    (∀ (ℓ : n → ℝ) (v : ℝ),
        predMse K ℓ v (a + residK K' X *ᵥ (lam • ℓ)) ≤ predMse K ℓ v a)
      ↔ ∀ c, Xᵀ *ᵥ c = 0 → c ⬝ᵥ (K *ᵥ c) ≤ 2 / lam * (c ⬝ᵥ (K' *ᵥ c)) := by
  constructor
  · intro h c hc
    have e : residK K' X *ᵥ (lam • (lam⁻¹ • (K' *ᵥ c))) = c := by
      rw [smul_smul, mul_inv_cancel₀ hl.ne', one_smul, residK_mulVec_mulVec hK' hX hc]
    have h1 := h (lam⁻¹ • (K' *ᵥ c)) 0
    rw [e, ← sub_nonpos, predMse_add_sub_of_range hK _ _ ha hc, dotProduct_smul, smul_eq_mul] at h1
    rw [div_eq_mul_inv]
    linarith
  · intro h ℓ v
    have h1 := quad_residK_le (K := K) hK' hX ℓ (s := 1) hl
      (fun c hc => (h c hc).trans_eq (by ring))
    rw [one_smul] at h1
    rw [← sub_nonpos, predMse_add_sub_of_range hK _ _ ha (transpose_mulVec_residK hK' hX _)]
    linarith

/-- **Two is sharp, target by target**: if every contrast `c ≠ 0` has more than `2/λ` times its
working variance, the fit is worse than the reference for every target with a nonzero own-data
part. -/
theorem lt_predMse_add_residK (hK : K.IsHermitian) (hK' : K'.PosDef)
    (hX : Function.Injective X.mulVec) {a : n → ℝ} {γ : q → ℝ} (ha : K *ᵥ a = X *ᵥ γ) {lam : ℝ}
    (hl : 0 < lam)
    (h : ∀ c, Xᵀ *ᵥ c = 0 → c ≠ 0 → 2 / lam * (c ⬝ᵥ (K' *ᵥ c)) < c ⬝ᵥ (K *ᵥ c))
    {ℓ : n → ℝ} (hℓ : residK K' X *ᵥ (lam • ℓ) ≠ 0) (v : ℝ) :
    predMse K ℓ v a < predMse K ℓ v (a + residK K' X *ᵥ (lam • ℓ)) := by
  have h1 := lt_quad_residK (K := K) hK' hX ℓ (s := 1) hl
    (fun c hc hc0 => lt_of_eq_of_lt (by ring) (h c hc hc0)) hℓ
  rw [one_smul] at h1
  rw [← sub_pos, predMse_add_sub_of_range hK _ _ ha (transpose_mulVec_residK hK' hX _)]
  linarith

/-! ### `k` within a factor two: `K = L + V`, `K̂ = λL + νV`

`y = θ + ε`, `L = Cov θ` (any level part, e.g. `ZGZᵀ` for data cells), `V = Cov ε`. The target is
`wᵀθ`: `ℓ = Lw`, variance `wᵀLw`. Own experience is `wᵀy`. -/

omit [DecidableEq n] in
/-- **Level error plus noise**: for the target `wᵀθ`, `MSE(d) = (d - w)ᵀL(d - w) + dᵀVd`. -/
theorem predMse_level_eq (hL : L.IsHermitian) (V : Matrix n n ℝ) (w d : n → ℝ) :
    predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w)) d
      = (d - w) ⬝ᵥ (L *ᵥ (d - w)) + d ⬝ᵥ (V *ᵥ d) := by
  have hs : w ⬝ᵥ (L *ᵥ d) = d ⬝ᵥ (L *ᵥ w) := by
    rw [dotProduct_mulVec_eq_transpose_mulVec, ← conjTranspose_eq_transpose_of_trivial, hL.eq,
      dotProduct_comm]
  simp only [predMse, add_mulVec, mulVec_sub, dotProduct_add, dotProduct_sub, sub_dotProduct, hs]
  ring

omit [DecidableEq n] in
/-- Own experience has the noise as its error: `MSE(w) = wᵀVw`. -/
theorem predMse_own (hL : L.IsHermitian) (V : Matrix n n ℝ) (w : n → ℝ) :
    predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w)) w = w ⬝ᵥ (V *ᵥ w) := by
  rw [predMse_level_eq hL, sub_self, zero_dotProduct, zero_add]

omit [DecidableEq n] in
/-- **Own experience corrected by `e` is a prediction of its noise**: the error of `w - e` for the
level `wᵀθ` is the error of `e` for the noise `wᵀε`. -/
theorem predMse_own_sub (hL : L.IsHermitian) (hV : V.IsHermitian) (w e : n → ℝ) :
    predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w)) (w - e)
      = predMse (L + V) (V *ᵥ w) (w ⬝ᵥ (V *ᵥ w)) e := by
  have h1 := predMse_level_eq hL V w (w - e)
  have h2 := predMse_level_eq hV L w e
  rw [add_comm V L] at h2
  have e1 : w - e - w = -e := by abel
  have e2 : (w - e) ⬝ᵥ (V *ᵥ (w - e)) = (e - w) ⬝ᵥ (V *ᵥ (e - w)) := by
    rw [← neg_sub e w, mulVec_neg, neg_dotProduct_neg]
  rw [h1, h2, e1, e2, mulVec_neg, neg_dotProduct_neg]
  ring

/-- **The rule is own experience minus its predicted noise**: with working noise covariance
`r = Cov(y, wᵀε)`, the BLUP of `wᵀθ` is `w - R̂r`. The average has dropped out. -/
theorem blup_eq_own_sub (hK' : K'.PosDef) (hX : Function.Injective X.mulVec) (w r : n → ℝ) :
    blup K' X (K' *ᵥ w - r) (Xᵀ *ᵥ w) = w - residK K' X *ᵥ r := by
  refine (eq_blup_of_normal hK' hX _ _
    (c := (Xᵀ * K'⁻¹ * X)⁻¹ *ᵥ (Xᵀ *ᵥ (K'⁻¹ *ᵥ r))) ?_ ?_).symm
  · rw [mulVec_sub, mulVec_residK hK']; abel
  · rw [mulVec_sub, transpose_mulVec_residK hK' hX, sub_zero]

/-- **Never worse than own experience**: working noise `νV` (right pattern), working levels
anything with `K̂ ≻ 0`. If no contrast has more than `2/ν` times its working variance, the plug-in
BLUP, its average included, is no worse than `wᵀy`, for every `w`. -/
theorem predMse_blup_le_own (hL : L.IsHermitian) (hV : V.IsHermitian) (hK' : K'.PosDef)
    (hX : Function.Injective X.mulVec) {ν : ℝ} (hν : 0 < ν)
    (h : ∀ c, Xᵀ *ᵥ c = 0 → c ⬝ᵥ ((L + V) *ᵥ c) ≤ 2 / ν * (c ⬝ᵥ (K' *ᵥ c))) (w : n → ℝ) :
    predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w)) (blup K' X (K' *ᵥ w - ν • (V *ᵥ w)) (Xᵀ *ᵥ w))
      ≤ w ⬝ᵥ (V *ᵥ w) := by
  have h1 := (forall_predMse_add_residK_le_iff (hL.add hV) hK' hX (a := 0) (γ := 0)
    (by simp) hν).2 h (V *ᵥ w) (w ⬝ᵥ (V *ᵥ w))
  rw [blup_eq_own_sub hK' hX, predMse_own_sub hL hV]
  simpa [predMse] using h1

omit [DecidableEq n] in
/-- The working covariance with the target is `λLw = K̂w - νVw`. -/
lemma smul_level (lam ν : ℝ) (L V : Matrix n n ℝ) (w : n → ℝ) :
    lam • (L *ᵥ w) = (lam • L + ν • V) *ᵥ w - ν • (V *ᵥ w) := by
  rw [add_mulVec, smul_mulVec, smul_mulVec, add_sub_cancel_right]

omit [DecidableEq n] in
/-- Right level pattern, noise of any shape not understated by more than two
(`λ cᵀVc ≤ 2 cᵀV̂c`): the combination `c` has at most `2/λ` times its working variance. -/
lemma quad_le_two_div (hL : L.PosSemidef) {V' : Matrix n n ℝ} {lam : ℝ} (hl : 0 < lam)
    {c : n → ℝ} (h : lam * (c ⬝ᵥ (V *ᵥ c)) ≤ 2 * (c ⬝ᵥ (V' *ᵥ c))) :
    c ⬝ᵥ ((L + V) *ᵥ c) ≤ 2 / lam * (c ⬝ᵥ ((lam • L + V') *ᵥ c)) := by
  have h1 : 0 ≤ c ⬝ᵥ (L *ᵥ c) := by simpa using hL.dotProduct_mulVec_nonneg c
  simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [div_mul_eq_mul_div, le_div_iff₀ hl]
  nlinarith [mul_nonneg hl.le h1]

omit [DecidableEq n] in
/-- `V̂ = νV` with `λ ≤ 2ν` is noise not understated by more than two. -/
lemma smul_quad_le (hV : V.PosSemidef) {lam ν : ℝ} (h : lam ≤ 2 * ν) (c : n → ℝ) :
    lam * (c ⬝ᵥ (V *ᵥ c)) ≤ 2 * (c ⬝ᵥ ((ν • V) *ᵥ c)) := by
  have h2 : 0 ≤ c ⬝ᵥ (V *ᵥ c) := by simpa using hV.dotProduct_mulVec_nonneg c
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_right h h2]

/-- **The tariff half needs only the level pattern.** `K̂ = λL + V̂`, noise `V̂` of *any* shape with
`λ cᵀVc ≤ 2 cᵀV̂c` for every contrast (for `V̂ = νV`: `k̂ ≥ k/2`, `smul_quad_le`): never worse than a
reference without own data, for any target `ℓ`, also one that is not in the data. -/
theorem predMse_tariff_le (hL : L.PosSemidef) (hV : V.IsHermitian) {V' : Matrix n n ℝ} {lam : ℝ}
    (hl : 0 < lam) (h : ∀ c, Xᵀ *ᵥ c = 0 → lam * (c ⬝ᵥ (V *ᵥ c)) ≤ 2 * (c ⬝ᵥ (V' *ᵥ c)))
    (hK' : (lam • L + V').PosDef) (hX : Function.Injective X.mulVec)
    {a : n → ℝ} {γ : q → ℝ} (ha : (L + V) *ᵥ a = X *ᵥ γ) (ℓ : n → ℝ) (v : ℝ) :
    predMse (L + V) ℓ v (a + residK (lam • L + V') X *ᵥ (lam • ℓ)) ≤ predMse (L + V) ℓ v a :=
  (forall_predMse_add_residK_le_iff (hL.1.add hV) hK' hX ha hl).2
    (fun c hc => quad_le_two_div hL hl (h c hc)) ℓ v

/-- **The own-experience half needs only the noise pattern.** `K̂ = L̂ + νV`, levels `L̂` of *any*
shape with `ν cᵀLc ≤ 2 cᵀL̂c` for every contrast (for `L̂ = λL`: `k̂ ≤ 2k`): never worse than `wᵀy`,
any `w`, the average estimated with `K̂`'s weights. So several level variances may each be wrong,
as long as none is understated by more than two against the noise. -/
theorem predMse_blup_le_own_of_level (hL : L.IsHermitian) (hV : V.PosSemidef) {L' : Matrix n n ℝ}
    {ν : ℝ} (hν : 0 < ν)
    (h : ∀ c, Xᵀ *ᵥ c = 0 → ν * (c ⬝ᵥ (L *ᵥ c)) ≤ 2 * (c ⬝ᵥ (L' *ᵥ c)))
    (hK' : (L' + ν • V).PosDef) (hX : Function.Injective X.mulVec) (w : n → ℝ) :
    predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w)) (blup (L' + ν • V) X (L' *ᵥ w) (Xᵀ *ᵥ w))
      ≤ w ⬝ᵥ (V *ᵥ w) := by
  have e : L' *ᵥ w = (L' + ν • V) *ᵥ w - ν • (V *ᵥ w) := by
    rw [add_mulVec, smul_mulVec, add_sub_cancel_right]
  rw [e]
  refine predMse_blup_le_own hL hV.1 hK' hX hν (fun c hc => ?_) w
  rw [add_comm L V, add_comm L']
  exact quad_le_two_div hV hν (h c hc)

/-- **Never worse than any unbiased reference `a`** for which the working moments get the reference's
normal equations right up to one factor: `ℓ̂ - K̂a = λ(ℓ - Ka) + Xγ`. The plug-in BLUP has its own
fitted average. `a = w` (own experience) and `a` the noise-weighted average
(`predMse_blup_le_average`) are instances. -/
theorem predMse_blup_le_of_ref (hK : K.IsHermitian) (hK' : K'.PosDef)
    (hX : Function.Injective X.mulVec) {lam : ℝ} (hl : 0 < lam)
    (h : ∀ c, Xᵀ *ᵥ c = 0 → c ⬝ᵥ (K *ᵥ c) ≤ 2 / lam * (c ⬝ᵥ (K' *ᵥ c))) {a ℓ ℓ' : n → ℝ}
    {γ : q → ℝ} (ha : ℓ' - K' *ᵥ a = lam • (ℓ - K *ᵥ a) + X *ᵥ γ) (v : ℝ) :
    predMse K ℓ v (blup K' X ℓ' (Xᵀ *ᵥ a)) ≤ predMse K ℓ v a := by
  set c := residK K' X *ᵥ (ℓ' - K' *ᵥ a) with hc
  have hXc : Xᵀ *ᵥ c = 0 := transpose_mulVec_residK hK' hX _
  have e : blup K' X ℓ' (Xᵀ *ᵥ a) = a + c := by
    have := blup_eq_own_sub hK' hX a (K' *ᵥ a - ℓ')
    rw [sub_sub_cancel] at this
    rw [this, hc, ← neg_sub (K' *ᵥ a) ℓ', mulVec_neg, sub_eq_add_neg]
  have h1 := h c hXc
  rw [hc, residK_quad hK' hX, ← hc, ha, dotProduct_add,
    dotProduct_mulVec_eq_transpose_mulVec X, hXc, zero_dotProduct, add_zero, dotProduct_smul,
    smul_eq_mul, dotProduct_sub, ← mul_assoc, div_mul_cancel₀ _ hl.ne'] at h1
  rw [e, ← sub_nonpos, predMse_add_sub hK]
  linarith

/-- **Never worse, cohort by cohort, than the volume-weighted average.** The reference `a` is an
average (a tariff `X`) weighted by the *noise* alone: `Va ∈ range X`, e.g. volume weights for
independent cohorts, and also under the working noise. With `K̂ = λL + V̂` and noise not understated
by more than two, the plug-in BLUP, its own average fitted with `K̂`'s weights, is no worse for
*every* target `ℓ`: one cohort, a total, a cohort without data. Contrast
`lt_predMse_blup_fitted_average`, where the reference is weighted by `K̂`. -/
theorem predMse_blup_le_average (hL : L.PosSemidef) (hV : V.IsHermitian) {V' : Matrix n n ℝ}
    {lam : ℝ} (hl : 0 < lam)
    (h : ∀ c, Xᵀ *ᵥ c = 0 → lam * (c ⬝ᵥ (V *ᵥ c)) ≤ 2 * (c ⬝ᵥ (V' *ᵥ c)))
    (hK' : (lam • L + V').PosDef) (hX : Function.Injective X.mulVec) {a : n → ℝ} {γ γ' : q → ℝ}
    (ha : V *ᵥ a = X *ᵥ γ) (ha' : V' *ᵥ a = X *ᵥ γ') (ℓ : n → ℝ) (v : ℝ) :
    predMse (L + V) ℓ v (blup (lam • L + V') X (lam • ℓ) (Xᵀ *ᵥ a)) ≤ predMse (L + V) ℓ v a := by
  refine predMse_blup_le_of_ref (γ := lam • γ - γ') (hL.1.add hV) hK' hX hl
    (fun c hc => quad_le_two_div hL hl (h c hc)) ?_ v
  rw [add_mulVec, add_mulVec, smul_mulVec, ha, ha', mulVec_sub, mulVec_smul]
  module

/-- The same with the reference written out: the GLS average for the noise `V` alone, `V̂ = νV`,
`λ ≤ 2ν` (`k̂ ≥ k/2`). -/
theorem predMse_blup_le_noise_gls (hL : L.PosSemidef) (hV : V.PosDef) {lam ν : ℝ} (hl : 0 < lam)
    (h : lam ≤ 2 * ν) (hX : Function.Injective X.mulVec) (ℓ : n → ℝ) (v : ℝ) (x₀ : q → ℝ) :
    predMse (L + V) ℓ v (blup (lam • L + ν • V) X (lam • ℓ) x₀)
      ≤ predMse (L + V) ℓ v (blup V X 0 x₀) := by
  have hν : 0 < ν := by linarith
  obtain ⟨γ, hγ⟩ := mulVec_blup_zero hV X x₀
  have := predMse_blup_le_average hL hV.1 hl (fun c _ => smul_quad_le hV.posSemidef h c)
    (PosDef.posSemidef_add (hL.smul hl.le) (hV.smul hν)) hX hγ (γ' := ν • γ)
    (by rw [smul_mulVec, hγ, mulVec_smul]) ℓ v
  rwa [transpose_mulVec_blup hV hX] at this

/-- **`k` not overstated by more than two: never worse than own experience.** `K̂ = λL + νV`,
`ν ≤ 2λ` (`k̂ ≤ 2k`), any `L, V ⪰ 0`, any `w` (each cohort, each total), the average estimated with
`K̂`'s weights. -/
theorem predMse_blup_le_own_of_le (hL : L.PosSemidef) (hV : V.PosSemidef) {lam ν : ℝ} (hν : 0 < ν)
    (h : ν ≤ 2 * lam) (hK' : (lam • L + ν • V).PosDef) (hX : Function.Injective X.mulVec)
    (w : n → ℝ) :
    predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w))
        (blup (lam • L + ν • V) X (lam • (L *ᵥ w)) (Xᵀ *ᵥ w)) ≤ w ⬝ᵥ (V *ᵥ w) := by
  rw [← smul_mulVec]
  exact predMse_blup_le_own_of_level hL.1 hV hν (fun c _ => smul_quad_le hL h c) hK' hX w

/-- With levels or noise `sI`: a contrast `w ≠ 0` has a nonzero own-data part. -/
lemma residK_smul_ne_zero (hK' : K'.PosDef) {w : n → ℝ} (hw : Xᵀ *ᵥ w = 0) (hw0 : w ≠ 0)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    residK K' X *ᵥ (t • ((s • (1 : Matrix n n ℝ)) *ᵥ w)) ≠ 0 := by
  intro h0
  have h1 := mulVec_residK hK' X (t • ((s • (1 : Matrix n n ℝ)) *ᵥ w))
  rw [h0, mulVec_zero, eq_comm, sub_eq_zero] at h1
  have h2 : w ⬝ᵥ (t • ((s • (1 : Matrix n n ℝ)) *ᵥ w)) = 0 := by
    rw [h1, dotProduct_mulVec_eq_transpose_mulVec, hw, zero_dotProduct]
  simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, mul_eq_zero,
    dotProduct_self_eq_zero, ht.ne', hs.ne', hw0, or_self] at h2

/-- `V = I`, `L = sI` with `0 < s < 1 - 2ν/λ`: every contrast has more than `2/λ` times its working
variance. -/
lemma two_div_lt_quad {lam ν s : ℝ} (hl : 0 < lam) (hs : lam * s < lam - 2 * ν)
    {c : n → ℝ} (hc : c ≠ 0) :
    2 / lam * (c ⬝ᵥ ((lam • (s • (1 : Matrix n n ℝ)) + ν • (1 : Matrix n n ℝ)) *ᵥ c))
      < c ⬝ᵥ ((s • (1 : Matrix n n ℝ) + 1) *ᵥ c) := by
  have hpos : 0 < c ⬝ᵥ c := by
    have := (PosDef.one (n := n) (R := ℝ)).dotProduct_mulVec_pos hc
    simpa using this
  simp only [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [div_mul_eq_mul_div, div_lt_iff₀ hl]
  nlinarith [mul_lt_mul_of_pos_right hs hpos]

/-- **The tariff half is exactly `k̂ ≥ k/2`.** If the design leaves a contrast, the fitted rate is no
worse than the reference (a known mean if `q` is empty, else the true GLS average) for all levels
`L ≻ 0`, noise `V ≻ 0` and targets `wᵀθ` **iff** `λ ≤ 2ν`. -/
theorem forall_predMse_tariff_le_iff (hX : Function.Injective X.mulVec)
    (hc : ∃ c : n → ℝ, Xᵀ *ᵥ c = 0 ∧ c ≠ 0) {lam ν : ℝ} (hl : 0 < lam) (hν : 0 < ν) :
    (∀ L V : Matrix n n ℝ, L.PosDef → V.PosDef → ∀ w : n → ℝ,
        predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w))
            (blup (L + V) X 0 (Xᵀ *ᵥ w) + residK (lam • L + ν • V) X *ᵥ (lam • (L *ᵥ w)))
          ≤ predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w)) (blup (L + V) X 0 (Xᵀ *ᵥ w)))
      ↔ lam ≤ 2 * ν := by
  constructor
  · intro h
    by_contra! hlt
    obtain ⟨w, hw, hw0⟩ := hc
    set s := (lam - 2 * ν) / (2 * lam) with hs
    have hs0 : 0 < s := div_pos (by linarith) (by linarith)
    have hs1 : lam * s < lam - 2 * ν := by
      have : lam * s = (lam - 2 * ν) / 2 := by rw [hs]; field_simp
      linarith
    have hL : (s • (1 : Matrix n n ℝ)).PosDef := PosDef.one.smul hs0
    have hV : (1 : Matrix n n ℝ).PosDef := PosDef.one
    have hK' := (hL.smul hl).add (hV.smul hν)
    obtain ⟨γ, hγ⟩ := mulVec_blup_zero (hL.add hV) X (Xᵀ *ᵥ w)
    refine (h _ _ hL hV w).not_gt (lt_predMse_add_residK (hL.add hV).1 hK' hX hγ hl
      (fun c _ hc0 => two_div_lt_quad hl hs1 hc0)
      (residK_smul_ne_zero hK' hw hw0 hl hs0) _)
  · intro h L V hL hV w
    obtain ⟨γ, hγ⟩ := mulVec_blup_zero (hL.add hV) X (Xᵀ *ᵥ w)
    exact predMse_tariff_le hL.posSemidef hV.1 hl (fun c _ => smul_quad_le hV.posSemidef h c)
      ((hL.smul hl).add (hV.smul hν)) hX hγ _ _

/-- **The own-experience half is exactly `k̂ ≤ 2k`.** If the design leaves a contrast, the plug-in
BLUP is no worse than own experience for all `L ≻ 0`, `V ≻ 0` and targets `wᵀθ` **iff** `ν ≤ 2λ`.
With `forall_predMse_tariff_le_iff`: safe against both iff `k̂/k ∈ [1/2, 2]`. -/
theorem forall_predMse_blup_le_own_iff (hX : Function.Injective X.mulVec)
    (hc : ∃ c : n → ℝ, Xᵀ *ᵥ c = 0 ∧ c ≠ 0) {lam ν : ℝ} (hl : 0 < lam) (hν : 0 < ν) :
    (∀ L V : Matrix n n ℝ, L.PosDef → V.PosDef → ∀ w : n → ℝ,
        predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w))
          (blup (lam • L + ν • V) X (lam • (L *ᵥ w)) (Xᵀ *ᵥ w)) ≤ w ⬝ᵥ (V *ᵥ w))
      ↔ ν ≤ 2 * lam := by
  constructor
  · intro h
    by_contra! hlt
    obtain ⟨w, hw, hw0⟩ := hc
    set s := (ν - 2 * lam) / (2 * ν) with hs
    have hs0 : 0 < s := div_pos (by linarith) (by linarith)
    have hs1 : ν * s < ν - 2 * lam := by
      have : ν * s = (ν - 2 * lam) / 2 := by rw [hs]; field_simp
      linarith
    have hV : (s • (1 : Matrix n n ℝ)).PosDef := PosDef.one.smul hs0
    have hL : (1 : Matrix n n ℝ).PosDef := PosDef.one
    have hK' := (hL.smul hl).add (hV.smul hν)
    have h1 := h _ _ hL hV w
    rw [smul_level lam ν, blup_eq_own_sub hK' hX, predMse_own_sub hL.1 hV.1] at h1
    have h2 := lt_predMse_add_residK (hL.add hV).1 hK' hX (a := 0) (γ := 0) (by simp) hν
      (fun c _ hc0 => by
        rw [add_comm (1 : Matrix n n ℝ), add_comm (lam • (1 : Matrix n n ℝ))]
        exact two_div_lt_quad hν hs1 hc0)
      (ℓ := (s • (1 : Matrix n n ℝ)) *ᵥ w)
      (residK_smul_ne_zero hK' hw hw0 hν hs0)
      (w ⬝ᵥ ((s • (1 : Matrix n n ℝ)) *ᵥ w))
    rw [zero_add] at h2
    refine h1.not_gt (lt_of_eq_of_lt ?_ h2)
    simp [predMse]
  · intro h L V hL hV w
    exact predMse_blup_le_own_of_le hL.posSemidef hV.posSemidef hν h
      ((hL.smul hl).add (hV.smul hν)) hX w

/-- **A single cohort can lose against an average with `K̂`'s weights.** Two independent cohorts,
`τ² = 1`, noise variances `(6, 2)`, `k` taken at half its value (inside the safe range): the
plug-in BLUP of cohort 1 has MSE `5/2`, the average with the same working weights `22/9`. So the
true GLS weights (or a known tariff) in the reference of `forall_predMse_tariff_le_iff` are needed;
summed over the cohorts any average will do (`sumMse_contrastFit_le`). -/
theorem lt_predMse_blup_fitted_average :
    let L : Matrix (Fin 2) (Fin 2) ℝ := 1
    let V : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![6, 2]
    let X : Matrix (Fin 2) Unit ℝ := replicateCol Unit 1
    let e : Fin 2 → ℝ := ![1, 0]
    predMse (L + V) (L *ᵥ e) (e ⬝ᵥ (L *ᵥ e)) (blup (L + (1 / 2 : ℝ) • V) X 0 (Xᵀ *ᵥ e)) = 22 / 9 ∧
      predMse (L + V) (L *ᵥ e) (e ⬝ᵥ (L *ᵥ e)) (blup (L + (1 / 2 : ℝ) • V) X (L *ᵥ e) (Xᵀ *ᵥ e))
        = 5 / 2 := by
  intro L V X e
  have hK' : (L + (1 / 2 : ℝ) • V).PosDef :=
    PosDef.one.add_posSemidef ((PosSemidef.diagonal (by
      intro i; fin_cases i <;> simp)).smul (by norm_num))
  have hX : Function.Injective X.mulVec := by
    intro u w h
    funext i
    have := congrFun h 0
    simpa [X, mulVec, dotProduct] using this
  have h1 : (![1 / 3, 2 / 3] : Fin 2 → ℝ) = blup (L + (1 / 2 : ℝ) • V) X 0 (Xᵀ *ᵥ e) := by
    refine eq_blup_of_normal hK' hX _ _ (c := fun _ => 4 / 3) ?_ ?_
    · funext i; fin_cases i <;>
        simp [L, V, X, mulVec, dotProduct] <;> norm_num
    · funext i; simp [X, e, mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  have h2 : (![1 / 2, 1 / 2] : Fin 2 → ℝ)
      = blup (L + (1 / 2 : ℝ) • V) X (L *ᵥ e) (Xᵀ *ᵥ e) := by
    refine eq_blup_of_normal hK' hX _ _ (c := fun _ => 1) ?_ ?_
    · funext i; fin_cases i <;>
        simp [L, V, X, e, mulVec, dotProduct] <;> norm_num
    · funext i; simp [X, e, mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  rw [← h1, ← h2]
  constructor <;>
    simp [predMse, L, V, e, mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply] <;> norm_num

/-! ### The stated error -/

/-- **The stated error, any shape.** Working moments `(K̂, ℓ̂, v̂)`, true ones `(K, ℓ, v)`. If no
combination `dᵀy + sθ` of data and target that is free of `β` (`Xᵀd + sx₀ = 0`) has more than `κ`
times its working variance, the true MSE of the plug-in BLUP is at most `κ` times the MSE it
states. -/
theorem predMse_blup_le_stated (hK' : K'.PosDef) (hX : Function.Injective X.mulVec)
    {ℓ ℓ' : n → ℝ} {v v' κ : ℝ} (x₀ : q → ℝ)
    (h : ∀ (d : n → ℝ) (s : ℝ), Xᵀ *ᵥ d + s • x₀ = 0 →
      padVec d s ⬝ᵥ (jointCov K ℓ v *ᵥ padVec d s)
        ≤ κ * (padVec d s ⬝ᵥ (jointCov K' ℓ' v' *ᵥ padVec d s))) :
    predMse K ℓ v (blup K' X ℓ' x₀) ≤ κ * predMse K' ℓ' v' (blup K' X ℓ' x₀) := by
  rw [← padVec_dotProduct_jointCov, ← padVec_dotProduct_jointCov]
  exact h _ _ (by rw [transpose_mulVec_blup hK' hX, neg_one_smul, add_neg_cancel])

/-- **The other direction**: if no such combination has a working variance above `κ` times its true
one, the stated MSE is at most `κ` times the smallest MSE any unbiased rule has. -/
theorem stated_le_predMse_blup (hK : K.PosDef) (hK' : K'.PosDef) (hX : Function.Injective X.mulVec)
    {ℓ ℓ' : n → ℝ} {v v' κ : ℝ} (x₀ : q → ℝ)
    (h : ∀ (d : n → ℝ) (s : ℝ), Xᵀ *ᵥ d + s • x₀ = 0 →
      padVec d s ⬝ᵥ (jointCov K' ℓ' v' *ᵥ padVec d s)
        ≤ κ * (padVec d s ⬝ᵥ (jointCov K ℓ v *ᵥ padVec d s))) :
    predMse K' ℓ' v' (blup K' X ℓ' x₀) ≤ κ * predMse K ℓ v (blup K X ℓ x₀) :=
  (blup_optimal hK' hX ℓ' v' x₀ (transpose_mulVec_blup hK hX ℓ x₀)).trans
    (predMse_blup_le_stated hK hX x₀ h)

omit [DecidableEq n] in
/-- **The stated error when the patterns are right**: `K̂ = λL + νV`, target `wᵀθ`. The true MSE is
at most `max(1/λ, 1/ν)` times the stated one (`κ` with `κλ ≥ 1`, `κν ≥ 1`), average included. -/
theorem predMse_blup_le_stated_level (hL : L.PosSemidef) (hV : V.PosSemidef) {lam ν κ : ℝ}
    (h1 : 1 ≤ κ * lam) (h2 : 1 ≤ κ * ν) (w d : n → ℝ) :
    predMse (L + V) (L *ᵥ w) (w ⬝ᵥ (L *ᵥ w)) d
      ≤ κ * predMse (lam • L + ν • V) ((lam • L) *ᵥ w) (w ⬝ᵥ ((lam • L) *ᵥ w)) d := by
  have hl : (lam • L).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, hL.1, star_trivial]
  have a1 : 0 ≤ (d - w) ⬝ᵥ (L *ᵥ (d - w)) := by simpa using hL.dotProduct_mulVec_nonneg (d - w)
  have a2 : 0 ≤ d ⬝ᵥ (V *ᵥ d) := by simpa using hV.dotProduct_mulVec_nonneg d
  rw [predMse_level_eq hL.1, predMse_level_eq hl]
  simp only [smul_mulVec, dotProduct_smul, smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_right h1 a1, mul_le_mul_of_nonneg_right h2 a2]

end Core
end Credibility
