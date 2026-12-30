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
* `isBest_sum_linPremiums`: best premiums add over any finite number of targets (`prop:targets` (a));
  `Target.sqErr_add_noise`: next year's outcome has the same best premium (`prop:targets` (b));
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

section Linear

variable {Ω : Type*} [MeasurableSpace Ω] {n q ι : Type*} [Fintype n] [Fintype q] [Fintype ι]
  {X : Matrix n q ℝ} {x : n → Ω → ℝ} {x₀ : q → ℝ} {P : Measure Ω}

/-- The linear premiums `dᵀx` with `Xᵀd = x₀`. -/
def linPremiums (X : Matrix n q ℝ) (x : n → Ω → ℝ) (x₀ : q → ℝ) : Set (Ω → ℝ) :=
  {p | ∃ d, Xᵀ *ᵥ d = x₀ ∧ p = portLin x d}

omit [Fintype q] in
lemma memLp_of_mem_linPremiums (hx : ∀ i, MemLp (x i) 2 P) {p : Ω → ℝ}
    (hp : p ∈ linPremiums X x x₀) : MemLp p 2 P := by
  obtain ⟨d, -, rfl⟩ := hp
  exact memLp_finsetSum _ fun i _ => (hx i).const_mul (d i)

omit [MeasurableSpace Ω] [Fintype q] in
lemma closedUnderMixing_linPremiums (X : Matrix n q ℝ) (x : n → Ω → ℝ) (x₀ : q → ℝ) :
    ClosedUnderMixing (linPremiums X x x₀) := by
  rintro _ ⟨d, hd, rfl⟩ _ ⟨e, he, rfl⟩ t
  exact ⟨d + t • (e - d), by rw [mulVec_add, mulVec_smul, mulVec_sub, hd, he, sub_self, smul_zero,
    add_zero], portLin_mix _ _ _ _⟩

/-- **Several targets** (book, `prop:targets` (a)), any finite number, `K` and `X` arbitrary: if `p k`
is the best unbiased linear premium for `m k`, whose design vector is `x₀ k`, then `∑ₖ gₖpₖ` is the
best one for `∑ₖ gₖmₖ`. -/
theorem isBest_sum_linPremiums (hx : ∀ i, MemLp (x i) 2 P) {m p : ι → Ω → ℝ} {x₀ : ι → q → ℝ}
    (hm : ∀ k, MemLp (m k) 2 P) (h : ∀ k, IsBest P (m k) (linPremiums X x (x₀ k)) (p k))
    (g : ι → ℝ) :
    IsBest P (∑ k, g k • m k) (linPremiums X x (∑ k, g k • x₀ k)) (∑ k, g k • p k) := by
  choose d hd hp using fun k => (h k).1
  have hs : ∑ k, g k • p k = portLin x (∑ k, g k • d k) := by
    funext ω
    simp only [hp, portLin, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
  have hXs : Xᵀ *ᵥ (∑ k, g k • d k) = ∑ k, g k • x₀ k := by
    simp only [mulVec_sum, mulVec_smul, hd]
  refine IsBest.sum g hm (fun k => closedUnderMixing_linPremiums X x (x₀ k))
    (fun k _ => memLp_of_mem_linPremiums hx) h (closedUnderMixing_linPremiums _ _ _)
    (fun _ => memLp_of_mem_linPremiums hx) ⟨_, hXs, hs⟩ ?_
  rintro _ ⟨e, he, rfl⟩ k
  refine ⟨d k + (e - ∑ j, g j • d j), ?_, ?_⟩
  · rw [mulVec_add, mulVec_sub, he, hXs, sub_self, add_zero, hd]
  · rw [hs, hp]
    funext ω
    simp only [portLin, Pi.add_apply, Pi.sub_apply, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring

end Linear

namespace Target

variable {Ω : Type*} [MeasurableSpace Ω] {n q : Type*} [Fintype n] [Fintype q]
  {K : Matrix n n ℝ} {ℓ : n → ℝ} {v : ℝ} {X : Matrix n q ℝ} {x₀ : q → ℝ} {β : q → ℝ}
  {P : Measure Ω}

/-- The unbiased linear premiums: all `dᵀx` with `Xᵀd = x₀`. -/
def unbiased (T : Target K ℓ v X x₀ β P) : Set (Ω → ℝ) := linPremiums X T.x x₀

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
theorem closedUnderMixing : ClosedUnderMixing T.unbiased := closedUnderMixing_linPremiums X T.x x₀

lemma memLp_of_mem {p : Ω → ℝ} (hp : p ∈ T.unbiased) : MemLp p 2 P :=
  memLp_of_mem_linPremiums T.x_memLp hp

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

/-- **Next year's outcome** (book, `prop:targets` (b)): let `ε` have mean zero and covariance zero
with every data cell and with the target. Then every unbiased linear premium has `Var ε` added to its
error for the target `Y + ε`, and the best ones are the same. -/
theorem sqErr_add_noise {ε : Ω → ℝ} (hε : MemLp ε 2 P) (h0 : P[ε] = 0)
    (hx : ∀ i, cov[T.x i, ε; P] = 0) (hY : cov[T.Y, ε; P] = 0) :
    (∀ p ∈ T.unbiased, sqErr P (T.Y + ε) p = sqErr P T.Y p + Var[ε; P])
      ∧ ∀ p, IsBest P (T.Y + ε) T.unbiased p ↔ IsBest P T.Y T.unbiased p := by
  have horth : ∀ p ∈ T.unbiased, ∫ ω, (p ω - T.Y ω) * ε ω ∂P = 0 := by
    intro p hp
    have hpL := T.memLp_of_mem hp
    obtain ⟨d, -, rfl⟩ := hp
    have hc : cov[portLin T.x d, ε; P] = 0 := by
      unfold portLin
      rw [covariance_fun_sum_left (fun i => (T.x_memLp i).const_mul (d i)) hε]
      exact sum_eq_zero fun i _ => by rw [covariance_const_mul_left, hx, mul_zero]
    have h := covariance_sub_left hpL T.Y_memLp hε
    rw [hc, hY, sub_zero, covariance_eq_sub (hpL.sub T.Y_memLp) hε, h0, mul_zero, sub_zero] at h
    exact h
  have hv : ∫ ω, ε ω ^ 2 ∂P = Var[ε; P] :=
    (variance_of_integral_eq_zero hε.aestronglyMeasurable.aemeasurable h0).symm
  exact ⟨fun p hp => by rw [sqErr_add_target T.Y_memLp (T.memLp_of_mem hp) hε (horth p hp), hv],
    fun p => isBest_add_target_iff T.Y_memLp hε (fun _ => T.memLp_of_mem) horth⟩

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
