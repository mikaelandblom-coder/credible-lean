import Credibility.Core.PremiumClass
import Credibility.Core.BlupSingular
import Credibility.Moments.BlupMoments
/-!
# The best unbiased linear premium, `K` possibly singular, as random variables [C]

The price theorem (`Core/PremiumClass`) and the bordered system (`Core/BlupSingular`) for actual random
data and target (`Core.Target`): book, `book/chapters/ch02.tex`, Theorem `thm:linear`. `K` may be
singular and `X` need not have full column rank; only first and second moments are assumed.

* `Target.unbiased_iff`: for a family of laws, one for each `β`, `dᵀx` is unbiased for every `β` iff
  `Xᵀd = x₀`. So `T.unbiased`, the premiums `dᵀx` with `Xᵀd = x₀`, is the book's class `𝒰`.
  `Target.closedUnderMixing`, `Target.sub_eq_contrast`: it is closed under mixing, differences are
  contrasts;
* `Target.isBest_iff_normal`: `dᵀx` is best in it iff `Kd - ℓ = Xλ` for some `λ`;
  `Target.isBest_iff_isBest`: so the same weights are best for every `β`;
* `Target.exists_isBest`: a best one exists if any is unbiased. `IsBest.ae_eq` gives uniqueness of
  the premium; `Target.isBest_weights_iff`, `Target.weights_unique_iff` say when the weights are unique;
* `Target.sqErr_eq_quad`, `Target.sqErr_of_normal`: the price `(d - d*)ᵀK(d - d*)`, the best error
  `v - ℓᵀd* + x₀ᵀλ`;
* `Target.jointCov_posSemidef`: the table `[K ℓ; ℓᵀ v]` of actual moments is positive semidefinite;
  `isEmpty_target_example`: no random variables have `K = 0`, `ℓ = (1, 0)` (Finding 210).
-/

open Finset Matrix MeasureTheory ProbabilityTheory

namespace Credibility
namespace Core

/-- Mixing two linear premiums mixes their weights. -/
lemma portLin_mix {Ω n : Type*} [Fintype n] (x : n → Ω → ℝ) (d e : n → ℝ) (t : ℝ) :
    portLin x d + t • (portLin x e - portLin x d) = portLin x (d + t • (e - d)) := by
  funext ω
  simp only [portLin, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← sum_sub_distrib,
    mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

namespace Target

variable {Ω : Type*} [MeasurableSpace Ω] {n q : Type*} [Fintype n] [Fintype q]
  {K : Matrix n n ℝ} {ℓ : n → ℝ} {v : ℝ} {X : Matrix n q ℝ} {x₀ : q → ℝ} {β : q → ℝ}
  {P : Measure Ω}

/-- The unbiased linear premiums: all `dᵀx` with `Xᵀd = x₀`. -/
def unbiased (T : Target K ℓ v X x₀ β P) : Set (Ω → ℝ) :=
  {p | ∃ d, Xᵀ *ᵥ d = x₀ ∧ p = portLin T.x d}

/-- **Unbiased whatever `β` is** (book, `thm:linear` (a)): with one law `P β` for each `β`,
`E(dᵀx) = E Y` for every `β` iff `Xᵀd = x₀`. -/
theorem unbiased_iff {P : (q → ℝ) → Measure Ω} [∀ β, IsProbabilityMeasure (P β)]
    (T : ∀ β, Target K ℓ v X x₀ β (P β)) (d : n → ℝ) :
    (∀ β, (P β)[portLin (T β).x d] = (P β)[(T β).Y]) ↔ Xᵀ *ᵥ d = x₀ := by
  rw [← Core.unbiased_iff X x₀ d]
  refine forall_congr' fun β => ?_
  rw [integral_portLin, (T β).Y_mean, mulVec_transpose, ← dotProduct_mulVec]

variable (T : Target K ℓ v X x₀ β P)

lemma portLin_mem {d : n → ℝ} (hd : Xᵀ *ᵥ d = x₀) : portLin T.x d ∈ T.unbiased := ⟨d, hd, rfl⟩

/-- The unbiased linear premiums are closed under mixing. -/
theorem closedUnderMixing : ClosedUnderMixing T.unbiased := by
  rintro _ ⟨d, hd, rfl⟩ _ ⟨e, he, rfl⟩ t
  exact ⟨d + t • (e - d), by rw [mulVec_add, mulVec_smul, mulVec_sub, hd, he, sub_self, smul_zero,
    add_zero], portLin_mix _ _ _ _⟩

lemma memLp_of_mem {p : Ω → ℝ} (hp : p ∈ T.unbiased) : MemLp p 2 P := by
  obtain ⟨d, -, rfl⟩ := hp
  exact T.memLp_portLin d

variable [IsProbabilityMeasure P]

/-- **Contrasts** (book, `thm:linear` (a)): two unbiased linear premiums differ by some `hᵀx` with
`Xᵀh = 0`, and such a contrast has mean zero, whatever `β` is. -/
theorem sub_eq_contrast {p p' : Ω → ℝ} (hp : p ∈ T.unbiased) (hp' : p' ∈ T.unbiased) :
    ∃ h, Xᵀ *ᵥ h = 0 ∧ p' - p = portLin T.x h ∧ P[portLin T.x h] = 0 := by
  obtain ⟨d, hd, rfl⟩ := hp
  obtain ⟨e, he, rfl⟩ := hp'
  have h0 : Xᵀ *ᵥ (e - d) = 0 := by rw [mulVec_sub, he, hd, sub_self]
  refine ⟨e - d, h0, ?_, by rw [integral_portLin, h0, zero_dotProduct]⟩
  funext ω
  simp only [portLin, Pi.sub_apply, sub_mul, sum_sub_distrib]

/-- `Var(uᵀx + cY) = uᵀKu + 2c uᵀℓ + c²v`. -/
lemma variance_portLin_add (u : n → ℝ) (c : ℝ) :
    Var[portLin T.x u + c • T.Y; P] = u ⬝ᵥ (K *ᵥ u) + 2 * c * (u ⬝ᵥ ℓ) + c ^ 2 * v := by
  rw [variance_add (T.memLp_portLin u) (T.Y_memLp.const_smul c), variance_portLin,
    covariance_smul_right, cov_portLin_Y, variance_smul, T.var_Y]
  ring

include T in
/-- **Actual moments fit together**: the table of data and target is positive semidefinite. -/
theorem jointCov_posSemidef : (jointCov K ℓ v).PosSemidef := by
  have hsym : ∀ i j, K i j = K j i := fun i j => by
    rw [← T.cov_x, ← T.cov_x, covariance_comm]
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun w => ?_
  · ext o o'
    rcases o with _ | i <;> rcases o' with _ | j <;> simp [jointCov, hsym]
  · obtain ⟨u, c, rfl⟩ : ∃ u c, w = padVec u c :=
      ⟨fun i => w (some i), w none, funext fun o => by cases o <;> rfl⟩
    have h0 : (jointCov K ℓ v *ᵥ padVec u c) none = v * c + u ⬝ᵥ ℓ := by
      simp [mulVec, dotProduct, Fintype.sum_option, jointCov, padVec, mul_comm]
    have h1 : (fun i => (jointCov K ℓ v *ᵥ padVec u c) (some i)) = c • ℓ + K *ᵥ u := by
      funext i; rw [jointCov_mulVec_some]; simp [mul_comm]
    have := variance_nonneg (portLin T.x u + c • T.Y) P
    rw [variance_portLin_add] at this
    rw [star_trivial, padVec_dotProduct, h0, h1, dotProduct_add, dotProduct_smul, smul_eq_mul]
    linarith

include T in
/-- The covariance matrix of the data is positive semidefinite. -/
lemma posSemidef : K.PosSemidef := posSemidef_of_jointCov T.jointCov_posSemidef

/-- The error of an unbiased linear premium, `Core.predMse`. -/
lemma sqErr_portLin {d : n → ℝ} (hd : Xᵀ *ᵥ d = x₀) :
    sqErr P T.Y (portLin T.x d) = predMse K ℓ v d := T.mse_portLin hd

/-- **The best unbiased linear premium** (book, `thm:linear` (b)): for `Xᵀd = x₀`, `dᵀx` is best iff
`Kd - ℓ = Xλ` for some `λ`. `K` may be singular. -/
theorem isBest_iff_normal {d : n → ℝ} (hd : Xᵀ *ᵥ d = x₀) :
    IsBest P T.Y T.unbiased (portLin T.x d) ↔ ∃ c, K *ᵥ d - ℓ = X *ᵥ c := by
  rw [← forall_predMse_le_iff_normal T.posSemidef X ℓ v d, IsBest, and_iff_right (T.portLin_mem hd)]
  constructor
  · intro h e he
    have := h _ (T.portLin_mem (he.trans hd))
    rwa [T.sqErr_portLin hd, T.sqErr_portLin (he.trans hd)] at this
  · rintro h _ ⟨e, he, rfl⟩
    rw [T.sqErr_portLin hd, T.sqErr_portLin he]
    exact h e (he.trans hd.symm)

/-- **The same weights are best for every `β`**, and for every law with these moments. -/
theorem isBest_iff_isBest {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {β' : q → ℝ} (T' : Target K ℓ v X x₀ β' P') {d : n → ℝ}
    (hd : Xᵀ *ᵥ d = x₀) :
    IsBest P T.Y T.unbiased (portLin T.x d) ↔ IsBest P' T'.Y T'.unbiased (portLin T'.x d) := by
  rw [T.isBest_iff_normal hd, T'.isBest_iff_normal hd]

/-- **Existence** (book, `thm:linear` (c)): if some linear premium is unbiased, there are weights `d`
and a vector `λ` with `Kd - ℓ = Xλ`, `Xᵀd = x₀`, and `dᵀx` is best. -/
theorem exists_isBest (hU : ∃ d, Xᵀ *ᵥ d = x₀) :
    ∃ d c, K *ᵥ d - ℓ = X *ᵥ c ∧ Xᵀ *ᵥ d = x₀ ∧ IsBest P T.Y T.unbiased (portLin T.x d) := by
  obtain ⟨d, c, hc, hd⟩ := exists_normal_of_jointCov T.jointCov_posSemidef hU
  exact ⟨d, c, hc, hd, (T.isBest_iff_normal hd).2 ⟨c, hc⟩⟩

omit [IsProbabilityMeasure P] in
/-- **Uniqueness of the premium** (book, `thm:linear` (c)): almost surely. -/
theorem isBest_ae_eq {p p' : Ω → ℝ} (h : IsBest P T.Y T.unbiased p)
    (h' : IsBest P T.Y T.unbiased p') : p' =ᵐ[P] p :=
  h.ae_eq T.Y_memLp T.closedUnderMixing (fun _ => T.memLp_of_mem) h'

/-- **All best weights**: given best weights `d`, the weights `e` are best too iff `e - d` is a
contrast without variance. -/
theorem isBest_weights_iff {d e : n → ℝ} (hd : Xᵀ *ᵥ d = x₀) (he : Xᵀ *ᵥ e = x₀)
    (h : IsBest P T.Y T.unbiased (portLin T.x d)) :
    IsBest P T.Y T.unbiased (portLin T.x e) ↔ K *ᵥ (e - d) = 0 := by
  obtain ⟨c, hc⟩ := (T.isBest_iff_normal hd).1 h
  rw [← predMse_le_iff_of_normal (v := v) T.posSemidef hc (he.trans hd.symm), ← T.sqErr_portLin hd,
    ← T.sqErr_portLin he]
  exact ⟨fun h' => h'.2 _ h.1, fun h' => ⟨T.portLin_mem he, fun p hp => h'.trans (h.2 p hp)⟩⟩

/-- **When the weights are unique** (book, `thm:linear` (c)): iff `h = 0` is the only vector with
`Xᵀh = 0` and `Kh = 0`. -/
theorem weights_unique_iff {d : n → ℝ} (hd : Xᵀ *ᵥ d = x₀)
    (h : IsBest P T.Y T.unbiased (portLin T.x d)) :
    (∀ e, Xᵀ *ᵥ e = x₀ → IsBest P T.Y T.unbiased (portLin T.x e) → e = d)
      ↔ ∀ w, Xᵀ *ᵥ w = 0 → K *ᵥ w = 0 → w = 0 := by
  constructor
  · intro H w hX hK
    have hw : Xᵀ *ᵥ (d + w) = x₀ := by rw [mulVec_add, hd, hX, add_zero]
    simpa using H (d + w) hw ((T.isBest_weights_iff hd hw h).2 (by rwa [add_sub_cancel_left]))
  · intro H e he hb
    exact sub_eq_zero.1 (H (e - d) (by rw [mulVec_sub, he, hd, sub_self])
      ((T.isBest_weights_iff hd he h).1 hb))

/-- **The price in weights** (book, `eq:pricequad`). -/
theorem sqErr_eq_quad {d e : n → ℝ} (hd : Xᵀ *ᵥ d = x₀) (he : Xᵀ *ᵥ e = x₀)
    (h : IsBest P T.Y T.unbiased (portLin T.x d)) :
    sqErr P T.Y (portLin T.x e)
      = sqErr P T.Y (portLin T.x d) + (e - d) ⬝ᵥ (K *ᵥ (e - d)) := by
  obtain ⟨c, hc⟩ := (T.isBest_iff_normal hd).1 h
  rw [T.sqErr_portLin hd, T.sqErr_portLin he,
    predMse_eq_add_of_normal T.posSemidef.isHermitian ℓ v X hc (he.trans hd.symm)]

/-- **The error of the best premium** (book, `eq:msebest`): `v - ℓᵀd + x₀ᵀλ`. -/
theorem sqErr_of_normal {d : n → ℝ} {c : q → ℝ} (hd : Xᵀ *ᵥ d = x₀)
    (hc : K *ᵥ d - ℓ = X *ᵥ c) :
    sqErr P T.Y (portLin T.x d) = v - ℓ ⬝ᵥ d + x₀ ⬝ᵥ c := by
  rw [T.sqErr_portLin hd, predMse_of_normal v hc hd]

end Target

/-- **Finding 210**: no random variables have `K = 0` and `ℓ = (1, 0)`, whatever the means and `v`. -/
theorem isEmpty_target_example {Ω : Type*} [MeasurableSpace Ω] {q : Type*} [Fintype q]
    {P : Measure Ω} [IsProbabilityMeasure P] (v : ℝ) (X : Matrix (Fin 2) q ℝ) (x₀ β : q → ℝ) :
    IsEmpty (Target (0 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 0] v X x₀ β P) := by
  refine ⟨fun T => ?_⟩
  have := dotProduct_eq_zero_of_jointCov T.jointCov_posSemidef (h := ![1, 0]) (zero_mulVec _)
  simp [dotProduct, Fin.sum_univ_two] at this

end Core
end Credibility
