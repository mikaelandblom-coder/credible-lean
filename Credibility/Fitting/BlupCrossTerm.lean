import Credibility.Fitting.HendersonMoments
import Credibility.Moments.BlupMoments
/-!
# The BLUP's plug-in cross term (parts E with D and G; U4b, Finding 109)

`Cumulants.crossTerm_henderson_of_orth` gives the first-order cross term `2E[AB]` of a plug-in
predictor as a pure fourth-cumulant sum, under three conditions on a joint cell vector. Here
they are proved for `Core.blup`, for any `K = D + Σₗ θₗVₗ` with a known part `D` (general `K`,
any design `X`; `θ̂ = Core.hendersonKnown`, `D = 0` for every component estimated):

* `hasDerivAt_blup`: **the derivative of the BLUP weights** along `K + tKₗ`, `ℓ + tℓₗ` is
  `blupDeriv K Kₗ X ℓ ℓₗ x₀ = blup K X (ℓₗ - Kₗd*) 0`: a BLUP itself, with target covariance
  `ℓₗ - Kₗd*` and target mean `0` (so `Xᵀgₗ = 0`); only invertibility of `K` and `XᵀK⁻¹X` is
  used. `hasDerivAt_blup_param`: the partial derivative in `θₗ` when `K`, `ℓ` are linear in `θ`;
* `padVec`, `padMat`, `jointCov`, `jointMean`, `Target.joint`: the joint data–target vector
  (`Option n`, target at `none`) of a `Core.Target`, the forms `Qₖ` and the known part `D`
  extended by zero;
* `Target.crossTerm_blup`: **for the BLUP only fourth cumulants enter the cross term**, for any
  directions `gₗ` with `Xᵀgₗ = 0`; the conditions `aᵀm = 0`, `gₗᵀm = 0` and `Qₖ(Ca) = 0` are
  proved (on the data rows `Ca = Kd* - ℓ = Xλ`, the Lagrange condition, and `QₖX = 0`);
  `Target.crossTerm_blup_deriv`: the same with `gₗ` the derivative.

No distribution is assumed (`notes/unification.md` U4).
-/

open MeasureTheory ProbabilityTheory Finset Matrix Filter Topology

namespace Credibility
namespace Core

variable {n q : Type*} [Fintype n] [Fintype q] [DecidableEq n] [DecidableEq q]

/-- The derivative of the BLUP weights along a direction `(Kₗ, ℓₗ)` of `(K, ℓ)`:
`blup K X (ℓₗ - Kₗd*) 0`. -/
noncomputable def blupDeriv (K Kₗ : Matrix n n ℝ) (X : Matrix n q ℝ) (ℓ ℓₗ : n → ℝ)
    (x₀ : q → ℝ) : n → ℝ :=
  blup K X (ℓₗ - Kₗ *ᵥ blup K X ℓ x₀) 0

/-- The step identity: `d*(t) - d*(0) = t · blup K_t X (ℓₗ - Kₗd*(0)) 0`. -/
theorem blup_sub_blup_eq_smul {K Kₗ : Matrix n n ℝ} (hK : IsUnit K.det) {X : Matrix n q ℝ}
    (hM : IsUnit (Xᵀ * K⁻¹ * X).det) {t : ℝ} (hKt : IsUnit (K + t • Kₗ).det)
    (hMt : IsUnit (Xᵀ * (K + t • Kₗ)⁻¹ * X).det) (ℓ ℓₗ : n → ℝ) (x₀ : q → ℝ) :
    blup (K + t • Kₗ) X (ℓ + t • ℓₗ) x₀ - blup K X ℓ x₀
      = t • blup (K + t • Kₗ) X (ℓₗ - Kₗ *ᵥ blup K X ℓ x₀) 0 := by
  set D := blup K X ℓ x₀
  set c₀ := (Xᵀ * K⁻¹ * X)⁻¹ *ᵥ (x₀ - Xᵀ *ᵥ (K⁻¹ *ᵥ ℓ))
  set ct := ((Xᵀ * (K + t • Kₗ)⁻¹ * X)⁻¹ *ᵥ (x₀ - Xᵀ *ᵥ ((K + t • Kₗ)⁻¹ *ᵥ (ℓ + t • ℓₗ))))
  have h0 := mulVec_blup_of_isUnit hK X ℓ x₀
  have ht := mulVec_blup_of_isUnit hKt X (ℓ + t • ℓₗ) x₀
  have hlin := blup_smul_add (K + t • Kₗ) X t (ℓₗ - Kₗ *ᵥ D) 0 0 0
  have hz : blup (K + t • Kₗ) X 0 0 = 0 := by simp [blup]
  simp only [smul_zero, add_zero, hz] at hlin
  rw [← hlin]
  refine eq_blup_of_isUnit hKt hMt (c := ct - c₀) ?_ ?_
  · rw [mulVec_sub (K + t • Kₗ), ht, add_mulVec, h0, smul_mulVec, mulVec_sub X, smul_sub]
    abel
  · rw [mulVec_sub, transpose_mulVec_blup_of_isUnit hMt, transpose_mulVec_blup_of_isUnit hM,
      sub_self]

omit [DecidableEq q] in
/-- A real matrix inverse is continuous at an invertible matrix. -/
lemma continuousAt_inv_of_isUnit {A : Matrix n n ℝ} (hA : IsUnit A.det) :
    ContinuousAt Inv.inv A :=
  continuousAt_matrix_inv A (by
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hA.ne_zero)

/-- **The derivative of the BLUP weights**: along `K + tKₗ`, `ℓ + tℓₗ`, the weights
`d*(t)` have derivative `blupDeriv K Kₗ X ℓ ℓₗ x₀ = blup K X (ℓₗ - Kₗd*) 0` at `t = 0`.
Only invertibility of `K` and `XᵀK⁻¹X` is used; no symmetry of `Kₗ`. -/
theorem hasDerivAt_blup {K : Matrix n n ℝ} (hK : IsUnit K.det) {X : Matrix n q ℝ}
    (hM : IsUnit (Xᵀ * K⁻¹ * X).det) (Kₗ : Matrix n n ℝ) (ℓ ℓₗ : n → ℝ) (x₀ : q → ℝ) :
    HasDerivAt (fun t : ℝ => blup (K + t • Kₗ) X (ℓ + t • ℓₗ) x₀)
      (blupDeriv K Kₗ X ℓ ℓₗ x₀) 0 := by
  set r := ℓₗ - Kₗ *ᵥ blup K X ℓ x₀
  have hKt : ContinuousAt (fun t : ℝ => K + t • Kₗ) 0 := by fun_prop
  have hK0 : K + (0 : ℝ) • Kₗ = K := by simp
  have hinv : ContinuousAt (fun t : ℝ => (K + t • Kₗ)⁻¹) 0 :=
    ContinuousAt.comp (f := fun t : ℝ => K + t • Kₗ) (by rw [hK0]; exact continuousAt_inv_of_isUnit hK) hKt
  have hMt : ContinuousAt (fun t : ℝ => Xᵀ * (K + t • Kₗ)⁻¹ * X) 0 :=
    ContinuousAt.comp (f := fun t : ℝ => (K + t • Kₗ)⁻¹) (g := fun A => Xᵀ * A * X)
      (by fun_prop) hinv
  have hMinv : ContinuousAt (fun t : ℝ => (Xᵀ * (K + t • Kₗ)⁻¹ * X)⁻¹) 0 :=
    ContinuousAt.comp (f := fun t : ℝ => Xᵀ * (K + t • Kₗ)⁻¹ * X)
      (by simp only [hK0]; exact continuousAt_inv_of_isUnit hM) hMt
  have hG : ContinuousAt (fun t : ℝ => blup (K + t • Kₗ) X r 0) 0 := by
    have hΦ : Continuous fun p : Matrix n n ℝ × Matrix q q ℝ =>
        p.1 *ᵥ (r + X *ᵥ (p.2 *ᵥ (0 - Xᵀ *ᵥ (p.1 *ᵥ r)))) := by fun_prop
    exact hΦ.continuousAt.comp (f := fun t : ℝ => ((K + t • Kₗ)⁻¹, (Xᵀ * (K + t • Kₗ)⁻¹ * X)⁻¹))
      (hinv.prodMk hMinv)
  have hdetK : ∀ᶠ t : ℝ in 𝓝 0, IsUnit (K + t • Kₗ).det := by
    have : ContinuousAt (fun t : ℝ => (K + t • Kₗ).det) 0 :=
      ContinuousAt.comp (f := fun t : ℝ => K + t • Kₗ) (continuous_id.matrix_det.continuousAt) hKt
    have h0 : (K + (0 : ℝ) • Kₗ).det ≠ 0 := by rw [hK0]; exact hK.ne_zero
    filter_upwards [this.eventually_ne h0] with t ht using isUnit_iff_ne_zero.2 ht
  have hdetM : ∀ᶠ t : ℝ in 𝓝 0, IsUnit (Xᵀ * (K + t • Kₗ)⁻¹ * X).det := by
    have : ContinuousAt (fun t : ℝ => (Xᵀ * (K + t • Kₗ)⁻¹ * X).det) 0 :=
      ContinuousAt.comp (f := fun t : ℝ => Xᵀ * (K + t • Kₗ)⁻¹ * X)
        (continuous_id.matrix_det.continuousAt) hMt
    have h0 : (Xᵀ * (K + (0 : ℝ) • Kₗ)⁻¹ * X).det ≠ 0 := by rw [hK0]; exact hM.ne_zero
    filter_upwards [this.eventually_ne h0] with t ht using isUnit_iff_ne_zero.2 ht
  rw [hasDerivAt_iff_tendsto_slope]
  have hlim : Tendsto (fun t : ℝ => blup (K + t • Kₗ) X r 0) (𝓝[≠] 0)
      (𝓝 (blupDeriv K Kₗ X ℓ ℓₗ x₀)) := by
    have := hG.tendsto
    simp only [hK0] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (hdetK.and hdetM), self_mem_nhdsWithin] with t ht ht0
  rw [slope_def_module]
  simp only [zero_smul, add_zero, sub_zero]
  rw [blup_sub_blup_eq_smul hK hM ht.1 ht.2, smul_smul, inv_mul_cancel₀ ht0, one_smul]

/-- **The derivative in a parameter**: with `K(θ) = Σₗ θₗVₗ` and `ℓ(θ) = Σₗ θₗwₗ`, the weights
`d*(θ)` have partial derivative `blupDeriv K (Vₗ) X ℓ (wₗ) x₀` in `θₗ`. -/
theorem hasDerivAt_blup_param {L : Type*} [Fintype L] [DecidableEq L] (V : L → Matrix n n ℝ)
    (w : L → n → ℝ) (X : Matrix n q ℝ) (x₀ : q → ℝ) (θ : L → ℝ)
    (hK : IsUnit (∑ l, θ l • V l).det) (hM : IsUnit (Xᵀ * (∑ l, θ l • V l)⁻¹ * X).det) (l : L) :
    HasDerivAt (fun t : ℝ => blup (∑ l', (θ + t • Pi.single l (1 : ℝ) : L → ℝ) l' • V l') X
        (∑ l', (θ + t • Pi.single l (1 : ℝ) : L → ℝ) l' • w l') x₀)
      (blupDeriv (∑ l, θ l • V l) (V l) X (∑ l, θ l • w l) (w l) x₀) 0 := by
  have hsum : ∀ {E : Type _} [AddCommGroup E] [Module ℝ E] (f : L → E) (t : ℝ),
      ∑ l', (θ + t • Pi.single l (1 : ℝ) : L → ℝ) l' • f l' = ∑ l', θ l' • f l' + t • f l := fun f t => by
    simp only [Pi.add_apply, Pi.smul_apply, add_smul, sum_add_distrib, smul_eq_mul,
      Pi.single_apply, mul_ite, mul_one, mul_zero, ite_smul, zero_smul, sum_ite_eq', mem_univ,
      ite_true]
  have e : (fun t : ℝ => blup (∑ l', (θ + t • Pi.single l (1 : ℝ) : L → ℝ) l' • V l') X
        (∑ l', (θ + t • Pi.single l (1 : ℝ) : L → ℝ) l' • w l') x₀)
      = fun t : ℝ => blup (∑ l, θ l • V l + t • V l) X (∑ l, θ l • w l + t • w l) x₀ :=
    funext fun t => by rw [hsum V t, hsum w t]
  rw [e]
  exact hasDerivAt_blup hK hM (V l) _ (w l) x₀

/-! ### The joint data–target vector -/

/-- A data vector `u` with the target entry `c` appended (index `none`). -/
def padVec (u : n → ℝ) (c : ℝ) : Option n → ℝ := fun o => o.elim c u

/-- A matrix on the data cells, extended by zero on the target's row and column. -/
def padMat (A : Matrix n n ℝ) : Matrix (Option n) (Option n) ℝ :=
  fun o o' => o.elim 0 fun i => o'.elim 0 fun j => A i j

/-- The joint covariance of data and target: `K` on the data, `ℓ` across, `v` on the target. -/
def jointCov (K : Matrix n n ℝ) (ℓ : n → ℝ) (v : ℝ) : Matrix (Option n) (Option n) ℝ :=
  fun o o' => o.elim (o'.elim v ℓ) fun i => o'.elim (ℓ i) (K i)

/-- The joint mean of data and target: `Xβ` on the data, `x₀ᵀβ` on the target. -/
def jointMean (X : Matrix n q ℝ) (x₀ β : q → ℝ) : Option n → ℝ :=
  padVec (X *ᵥ β) (x₀ ⬝ᵥ β)

omit [DecidableEq n] in
lemma padVec_dotProduct (u : n → ℝ) (c : ℝ) (w : Option n → ℝ) :
    padVec u c ⬝ᵥ w = c * w none + u ⬝ᵥ fun i => w (some i) := by
  simp [dotProduct, Fintype.sum_option, padVec]

omit [DecidableEq n] in
lemma padMat_mulVec (A : Matrix n n ℝ) (w : Option n → ℝ) :
    padMat A *ᵥ w = padVec (A *ᵥ fun i => w (some i)) 0 := by
  funext o; cases o <;> simp [mulVec, dotProduct, Fintype.sum_option, padMat, padVec]

omit [DecidableEq n] in
lemma jointCov_mulVec_some (K : Matrix n n ℝ) (ℓ : n → ℝ) (v : ℝ) (u : n → ℝ) (c : ℝ) (i : n) :
    (jointCov K ℓ v *ᵥ padVec u c) (some i) = ℓ i * c + (K *ᵥ u) i := by
  simp [mulVec, dotProduct, Fintype.sum_option, jointCov, padVec]

omit [DecidableEq n] in
lemma quad_padMat (A : Matrix n n ℝ) (w : Option n → ℝ) :
    quad (padMat A) w = quad A fun i => w (some i) := by
  simp [quad, Fintype.sum_option, padMat]

omit [DecidableEq n] in
lemma hendersonMat_padMat {L : Type*} [Fintype L] (Q V : L → Matrix n n ℝ) :
    hendersonMat (fun k => padMat (Q k)) (fun l => padMat (V l)) = hendersonMat Q V := by
  ext k l; simp [hendersonMat, Fintype.sum_option, padMat]

omit [DecidableEq n] in
lemma hendersonKnown_padMat {L : Type*} [Fintype L] [DecidableEq L] (Q V : L → Matrix n n ℝ)
    (D : Matrix n n ℝ) (w : Option n → ℝ) :
    hendersonKnown (fun k => padMat (Q k)) (fun l => padMat (V l)) (padMat D) w
      = hendersonKnown Q V D fun i => w (some i) := by
  simp only [hendersonKnown, hendersonMat_padMat, quad_padMat]
  congr 1
  funext k
  simp [Fintype.sum_option, padMat]

namespace Target

variable {Ω : Type*} [MeasurableSpace Ω] {K : Matrix n n ℝ} {ℓ : n → ℝ} {v : ℝ}
  {X : Matrix n q ℝ} {x₀ β : q → ℝ} {P : Measure Ω}

/-- The joint cell vector: the data cells `some i` and the target `none`. -/
def joint (T : Target K ℓ v X x₀ β P) : Option n → Ω → ℝ := fun o => o.elim T.Y T.x

omit [DecidableEq n] [DecidableEq q] in
lemma padVec_dotProduct_joint (T : Target K ℓ v X x₀ β P) (u : n → ℝ) (c : ℝ) (ω : Ω) :
    (padVec u c ⬝ᵥ fun o => T.joint o ω) = c * T.Y ω + portLin T.x u ω := by
  rw [padVec_dotProduct]; simp [joint, portLin, dotProduct]

omit [Fintype n] [DecidableEq n] [DecidableEq q] in
lemma joint_mean [IsProbabilityMeasure P] (T : Target K ℓ v X x₀ β P) (o : Option n) :
    ∫ ω, T.joint o ω ∂P = jointMean X x₀ β o := by
  cases o
  · exact T.Y_mean
  · exact T.x_mean _

omit [Fintype n] [DecidableEq n] [DecidableEq q] in
lemma joint_cov (T : Target K ℓ v X x₀ β P) (o o' : Option n) :
    covariance (T.joint o) (T.joint o') P = jointCov K ℓ v o o' := by
  cases o <;> cases o'
  · simpa [joint, jointCov] using
      (covariance_self T.Y_memLp.aestronglyMeasurable.aemeasurable).trans T.var_Y
  · simp only [joint, jointCov, Option.elim_none, Option.elim_some]
    rw [covariance_comm]; exact T.cov_x_Y _
  · exact T.cov_x_Y _
  · exact T.cov_x _ _

/-- **The BLUP's plug-in cross term: only fourth cumulants.** Data cells `x` and target `Y`
(`Core.Target`) in `L⁴`, with `K = D + Σₗ θₗVₗ` on the data cells, `D` known; `θ̂` is
Henderson III / MINQUE with the known part removed (`hendersonKnown`; `D = 0`: plain
`henderson`) and symmetric invariant forms (`QₖX = 0`) on the data. For the BLUP `d* = blup K X ℓ x₀`, error
`A = d*ᵀx - Y`, and any directions `gₗ` that keep the predictor unbiased (`Xᵀgₗ = 0`; the
derivative of `d*` in `θₗ` is one, `crossTerm_blup_deriv`), `B = Σₗ (θ̂ₗ - θₗ) gₗᵀx` has
`2E[AB] = 2 Σₗ Σₖ (H⁻¹)ₗₖ Σ (Qₖ)ᵢⱼ aₒ (gₗ)_b κ₄(i, j, o, b)`, `a = (d*, -1)` on the joint
data–target vector and `κ₄` its fourth-cumulant table: no third cumulants and no Gaussian term.
The three conditions of `Cumulants.crossTerm_henderson_of_orth` are proved here: `aᵀm = 0`,
`gₗᵀm = 0` (unbiasedness), and `Qₖ(Ca) = 0` (on the data rows `Ca = Kd* - ℓ = Xλ`, the
Lagrange condition, and `QₖX = 0`; `Qₖ` is zero on the target's row). No distribution is
assumed. -/
theorem crossTerm_blup {L : Type*} [Fintype L] [DecidableEq L] [IsProbabilityMeasure P]
    (T : Target K ℓ v X x₀ β P) (hx : ∀ i, MemLp (T.x i) 4 P) (hY : MemLp T.Y 4 P)
    (κ₄ : Option n → Option n → Option n → Option n → ℝ)
    (h4 : Cumulants.HasFourthCumulant T.joint (jointMean X x₀ β) (jointCov K ℓ v) κ₄ P)
    {Q V : L → Matrix n n ℝ} (hQs : ∀ k i j, Q k j i = Q k i j) (hQX : ∀ k, Q k * X = 0)
    (hH : IsUnit (hendersonMat Q V).det) (D : Matrix n n ℝ) (θ : L → ℝ)
    (hKθ : ∀ i j, K i j = D i j + ∑ l, θ l * V l i j)
    (hK : IsUnit K.det) (hM : IsUnit (Xᵀ * K⁻¹ * X).det)
    (g : L → n → ℝ) (hg : ∀ l, Xᵀ *ᵥ g l = 0) :
    2 * ∫ ω, (portLin T.x (blup K X ℓ x₀) ω - T.Y ω)
        * ∑ l, (hendersonKnown Q V D (fun i => T.x i ω) l - θ l) * portLin T.x (g l) ω ∂P
      = 2 * ∑ l, ∑ k, (hendersonMat Q V)⁻¹ l k
          * ∑ i, ∑ j, ∑ o, ∑ b, Q k i j * padVec (blup K X ℓ x₀) (-1) o * g l b
              * κ₄ (some i) (some j) o (some b) := by
  set d := blup K X ℓ x₀
  have hQm : ∀ k, padMat (Q k) *ᵥ jointMean X x₀ β = 0 := fun k => by
    rw [padMat_mulVec]
    have : (Q k *ᵥ fun i => jointMean X x₀ β (some i)) = 0 := by
      simp only [jointMean, padVec, Option.elim_some]
      rw [mulVec_mulVec, hQX, zero_mulVec]
    rw [this]; funext o; cases o <;> rfl
  have ha : padVec d (-1) ⬝ᵥ jointMean X x₀ β = 0 := by
    rw [padVec_dotProduct]
    simp only [jointMean, padVec, Option.elim_none, Option.elim_some]
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_mulVec_blup_of_isUnit hM]
    ring
  have hg' : ∀ l, padVec (g l) 0 ⬝ᵥ jointMean X x₀ β = 0 := fun l => by
    rw [padVec_dotProduct]
    simp only [jointMean, padVec, Option.elim_some]
    rw [dotProduct_mulVec, ← mulVec_transpose, hg, zero_dotProduct]
    simp
  have hQa : ∀ k, padMat (Q k) *ᵥ (jointCov K ℓ v *ᵥ padVec d (-1)) = 0 := fun k => by
    rw [padMat_mulVec]
    have hlag : (fun i => (jointCov K ℓ v *ᵥ padVec d (-1)) (some i))
        = X *ᵥ ((Xᵀ * K⁻¹ * X)⁻¹ *ᵥ (x₀ - Xᵀ *ᵥ (K⁻¹ *ᵥ ℓ))) := by
      funext i
      have h := congrFun (mulVec_blup_of_isUnit hK X ℓ x₀) i
      simp only [Pi.add_apply] at h
      rw [jointCov_mulVec_some, h]
      ring
    rw [hlag, mulVec_mulVec, hQX, zero_mulVec]
    funext o; cases o <;> rfl
  have hθ : hendersonMat (fun k => padMat (Q k)) (fun l => padMat (V l)) *ᵥ θ
      = fun k => ∑ p, ∑ r, padMat (Q k) p r * (jointCov K ℓ v p r - padMat D p r) := by
    rw [hendersonMat_padMat]
    funext k
    simp only [Fintype.sum_option, padMat, jointCov, Option.elim_none, Option.elim_some,
      zero_mul, sum_const_zero, zero_add, hKθ, add_sub_cancel_left, mulVec, dotProduct,
      hendersonMat, of_apply, mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => by ring
  have hZ : ∀ o, MemLp (T.joint o) 4 P := fun o => by cases o; exacts [hY, hx _]
  have key := Cumulants.crossTerm_henderson_of_orth T.joint (Q := fun k => padMat (Q k))
    (V := fun l => padMat (V l)) (fun k i j => by
      cases i <;> cases j <;> simp [padMat, hQs k]) hQm (jointCov K ℓ v) (padMat D) _ κ₄ hZ
    T.joint_mean T.joint_cov (fun _ _ _ => rfl) h4 θ (by rwa [hendersonMat_padMat]) hθ ha hg' hQa
  simp only [hendersonKnown_padMat, hendersonMat_padMat, padVec_dotProduct_joint] at key
  refine Eq.trans ?_ (key.trans ?_)
  · congr 1
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [joint, Option.elim_some]
    congr 1
    · ring
    · exact sum_congr rfl fun l _ => by ring
  · congr 1
    refine sum_congr rfl fun l _ => sum_congr rfl fun k _ => ?_
    congr 1
    simp [Fintype.sum_option, padMat, padVec]

/-- **`crossTerm_blup` with the derivative of the BLUP**: for `K = D + Σₗ θₗVₗ` and (for the
derivative's meaning) `ℓ = Σₗ θₗwₗ`, take `gₗ = blupDeriv K Vₗ X ℓ wₗ x₀`, the partial
derivative of `d*` in `θₗ` (`hasDerivAt_blup_param`). Then the plug-in's first-order cross term
is the fourth-cumulant sum alone. -/
theorem crossTerm_blup_deriv {L : Type*} [Fintype L] [DecidableEq L] [IsProbabilityMeasure P]
    (T : Target K ℓ v X x₀ β P) (hx : ∀ i, MemLp (T.x i) 4 P) (hY : MemLp T.Y 4 P)
    (κ₄ : Option n → Option n → Option n → Option n → ℝ)
    (h4 : Cumulants.HasFourthCumulant T.joint (jointMean X x₀ β) (jointCov K ℓ v) κ₄ P)
    {Q V : L → Matrix n n ℝ} (hQs : ∀ k i j, Q k j i = Q k i j) (hQX : ∀ k, Q k * X = 0)
    (hH : IsUnit (hendersonMat Q V).det) (D : Matrix n n ℝ) (θ : L → ℝ)
    (hKV : K = D + ∑ l, θ l • V l)
    (hK : IsUnit K.det) (hM : IsUnit (Xᵀ * K⁻¹ * X).det) (w : L → n → ℝ) :
    2 * ∫ ω, (portLin T.x (blup K X ℓ x₀) ω - T.Y ω)
        * ∑ l, (hendersonKnown Q V D (fun i => T.x i ω) l - θ l)
          * portLin T.x (blupDeriv K (V l) X ℓ (w l) x₀) ω ∂P
      = 2 * ∑ l, ∑ k, (hendersonMat Q V)⁻¹ l k
          * ∑ i, ∑ j, ∑ o, ∑ b, Q k i j * padVec (blup K X ℓ x₀) (-1) o
              * blupDeriv K (V l) X ℓ (w l) x₀ b * κ₄ (some i) (some j) o (some b) :=
  T.crossTerm_blup hx hY κ₄ h4 hQs hQX hH D θ
    (fun i j => by simp [hKV, Matrix.sum_apply, smul_eq_mul]) hK hM _
    (fun l => transpose_mulVec_blup_of_isUnit hM _ 0)

end Target

end Core
end Credibility
