import Credibility.Core.Core
import Credibility.Moments.BestPremium
/-!
# The staircase, a wrong table, and rates with a given total, for any premium classes [B, E]

Three uses of the price theorem (`Core/PremiumClass`), as in `book/chapters/ch04.tex`. No matrix and no
linearity: the classes are any sets of square-integrable premiums that are closed under mixing.

* `sqErr_eq_staircase` (`thm:stairs`): in nested classes the prices of the steps add;
* `IsBest.sqErr_working_le` (`thm:wrong` (b)): the best premium under a wrong law loses at most the
  factor `(a + A)²/(4aA)` if every premium's true error is between `a` and `A` times the believed one;
* `sum_sqErr_eq_total`, `sum_sqErr_total_le`, `sum_sqErr_total_eq_iff` (`thm:total` (b)): rates that must
  add up to a given total `S`: the common shift `B/g•` is the cheapest way, and the only one.
  `Target.unbiased_total`: for unbiased linear rates it stays in the class, costs each rate `Var B/g•²`
  (`thm:total` (a)), and `E B² = Var B`; `Target.sum_sqErr_total` is (b) for those rates.

The matrix forms are `Core.predMse_affine_eq_add` (one step) and `Core.predMse_blup_working_le`.
Known results; the credit is in the book's chapter 4, "Sources and credit".
-/

open Matrix MeasureTheory ProbabilityTheory

namespace Credibility
namespace Core

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P P' : Measure Ω} {m p q : Ω → ℝ}
  {𝒞 : Set (Ω → ℝ)}

/-- **The staircase** (book, `thm:stairs`): classes `𝒞 0 ⊇ 𝒞 1 ⊇ … ⊇ 𝒞 k`, each closed under mixing with a
best premium `b i`. The error of `p ∈ 𝒞 k` is that of `b 0` plus one price for each step. -/
theorem sqErr_eq_staircase (hm : MemLp m 2 P) (k : ℕ) (𝒞 : ℕ → Set (Ω → ℝ)) (b : ℕ → Ω → ℝ)
    (hsub : ∀ i < k, 𝒞 (i + 1) ⊆ 𝒞 i) (hmix : ∀ i ≤ k, ClosedUnderMixing (𝒞 i))
    (hL : ∀ i ≤ k, ∀ p ∈ 𝒞 i, MemLp p 2 P) (hb : ∀ i ≤ k, IsBest P m (𝒞 i) (b i))
    (hp : p ∈ 𝒞 k) :
    sqErr P m p = sqErr P m (b 0) + ∑ i ∈ Finset.range k, sqErr P (b (i + 1)) (b i)
      + sqErr P (b k) p := by
  induction k generalizing p with
  | zero =>
    rw [Finset.sum_range_zero, add_zero]
    exact (hb 0 le_rfl).sqErr_eq hm (hmix 0 le_rfl) (hL 0 le_rfl) hp
  | succ k ih =>
    rw [(hb (k + 1) le_rfl).sqErr_eq hm (hmix _ le_rfl) (hL _ le_rfl) hp,
      ih (fun i hi => hsub i (by omega)) (fun i hi => hmix i (by omega))
        (fun i hi => hL i (by omega)) (fun i hi => hb i (by omega))
        (hsub k (by omega) (hb (k + 1) le_rfl).1),
      Finset.sum_range_succ, sqErr_comm P (b k)]
    ring

/-! ### A wrong table -/

/-- A quadratic form that is nonnegative for `s ≠ 0` is so for `s = 0` too, by continuity. -/
lemma quad_nonneg_of_ne {α β' γ : ℝ}
    (h : ∀ s t : ℝ, s ≠ 0 → 0 ≤ s ^ 2 * α + 2 * s * t * β' + t ^ 2 * γ) (s t : ℝ) :
    0 ≤ s ^ 2 * α + 2 * s * t * β' + t ^ 2 * γ := by
  have hc : IsClosed {s : ℝ | 0 ≤ s ^ 2 * α + 2 * s * t * β' + t ^ 2 * γ} :=
    isClosed_le continuous_const (by fun_prop)
  exact (hc.closure_subset_iff (s := {0}ᶜ)).2 (fun s hs => h s t hs)
    ((dense_compl_singleton (0 : ℝ)).closure_eq ▸ Set.mem_univ s)

/-- **The cost of a wrong table** (book, `thm:wrong` (b)). `P` is the true law, `P'` the believed one, on
the same variables. If the true error of every premium of the class is between `a` and `A` times the
believed one, the premium `p'` that is best under `P'` has at most `(a + A)²/(4aA)` times the true
error of the best premium `p`. -/
theorem IsBest.sqErr_working_le {p' : Ω → ℝ} {a A : ℝ} (hp : IsBest P m 𝒞 p)
    (hp' : IsBest P' m 𝒞 p') (h𝒞 : ClosedUnderMixing 𝒞) (hm : MemLp m 2 P) (hm' : MemLp m 2 P')
    (hL : ∀ q ∈ 𝒞, MemLp q 2 P) (hL' : ∀ q ∈ 𝒞, MemLp q 2 P') (ha : 0 < a) (haA : a ≤ A)
    (hlo : ∀ q ∈ 𝒞, a * sqErr P' m q ≤ sqErr P m q)
    (hhi : ∀ q ∈ 𝒞, sqErr P m q ≤ A * sqErr P' m q) :
    sqErr P m p' ≤ (a + A) ^ 2 / (4 * a * A) * sqErr P m p := by
  have hA : 0 < A := ha.trans_le haA
  have hpy := hp.sqErr_eq hm h𝒞 hL hp'.1
  -- the cross terms at `p'`: zero under the believed law, `-E(p' - p)²` under the true one
  have hX' := (isBest_iff_orthogonal hm' h𝒞 hL' hp'.1).1 hp' p hp.1
  have hX : ∫ ω, (p' ω - m ω) * (p ω - p' ω) ∂P = -sqErr P p p' := by
    have := sqErr_mix hm (hL _ hp'.1) (hL _ hp.1) 1
    rw [one_smul, add_sub_cancel, sqErr_comm P p' p] at this
    linarith
  -- both errors along `p' + t(p - p')`, as quadratic forms
  have hform : ∀ s t : ℝ, s ≠ 0 →
      (s ^ 2 * sqErr P m p' + 2 * s * t * -sqErr P p p' + t ^ 2 * sqErr P p p'
        = s ^ 2 * sqErr P m (p' + (t / s) • (p - p')))
      ∧ s ^ 2 * sqErr P' m p' + t ^ 2 * sqErr P' p p'
        = s ^ 2 * sqErr P' m (p' + (t / s) • (p - p')) := fun s t hs => by
    rw [sqErr_mix hm (hL _ hp'.1) (hL _ hp.1), sqErr_mix hm' (hL' _ hp'.1) (hL' _ hp.1), hX, hX',
      sqErr_comm P p' p, sqErr_comm P' p' p]
    constructor <;> field_simp
    ring
  have lo : ∀ s t : ℝ, 0 ≤ s ^ 2 * (sqErr P m p' - a * sqErr P' m p')
      + 2 * s * t * -sqErr P p p' + t ^ 2 * (sqErr P p p' - a * sqErr P' p p') :=
    quad_nonneg_of_ne fun s t hs => by
      obtain ⟨h1, h2⟩ := hform s t hs
      have := mul_le_mul_of_nonneg_left (hlo _ (h𝒞 p' hp'.1 p hp.1 (t / s))) (sq_nonneg s)
      rw [← h1, mul_left_comm, ← h2] at this
      linarith
  have hi : ∀ s t : ℝ, 0 ≤ s ^ 2 * (A * sqErr P' m p' - sqErr P m p')
      + 2 * s * t * sqErr P p p' + t ^ 2 * (A * sqErr P' p p' - sqErr P p p') :=
    quad_nonneg_of_ne fun s t hs => by
      obtain ⟨h1, h2⟩ := hform s t hs
      have := mul_le_mul_of_nonneg_left (hhi _ (h𝒞 p' hp'.1 p hp.1 (t / s))) (sq_nonneg s)
      rw [← h1, mul_left_comm, ← h2] at this
      linarith
  have hW := wielandt_aux (p := sqErr P p p') (r := sqErr P m p') (P := sqErr P' p p')
    (R := sqErr P' m p') ha.le hA.le (sqErr_nonneg _ _ _) (sqErr_nonneg _ _ _)
    (fun s u => by linarith [lo s (-u)]) (fun s u => by linarith [hi s (-u)])
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  rw [hpy] at hW ⊢
  nlinarith

/-! ### Rates with a given total -/

variable {J : Type*} [Fintype J] {t : J → Ω → ℝ} {𝒟 : J → Set (Ω → ℝ)} {b r : J → Ω → ℝ}
  {g : J → ℝ} {S : Ω → ℝ}

/-- `Σⱼ gⱼDⱼ² = (Σⱼ gⱼDⱼ)²/g• + Σⱼ gⱼ(Dⱼ - (Σᵢ gᵢDᵢ)/g•)²`. -/
lemma sum_mul_sq_eq_shift (g D : J → ℝ) (hg : ∑ j, g j ≠ 0) :
    ∑ j, g j * D j ^ 2 = (∑ j, g j * D j) ^ 2 / (∑ j, g j)
      + ∑ j, g j * (D j - (∑ i, g i * D i) / ∑ i, g i) ^ 2 := by
  set B := ∑ j, g j * D j with hB
  set G := ∑ j, g j with hG
  have : ∑ j, g j * (D j - B / G) ^ 2
      = ∑ j, g j * D j ^ 2 - 2 * (B / G) * B + (B / G) ^ 2 * G := by
    conv_rhs => rw [hB, hG, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [this]
  field_simp
  ring

/-- **Rates with a given total, exact** (book, `thm:total` (b)). Let `b j` be best for the target `t j` in
the class `𝒟 j`, `r j ∈ 𝒟 j` other rates with `Σⱼ gⱼrⱼ = S`, and `B = S - Σⱼ gⱼbⱼ`. The weighted
error of the `r j` is that of the `b j`, plus `E B²/g•`, plus what they differ from the common shift. -/
theorem sum_sqErr_eq_total (hg : ∑ j, g j ≠ 0) (ht : ∀ j, MemLp (t j) 2 P)
    (hmix : ∀ j, ClosedUnderMixing (𝒟 j)) (hL : ∀ j, ∀ p ∈ 𝒟 j, MemLp p 2 P)
    (hb : ∀ j, IsBest P (t j) (𝒟 j) (b j)) (hr : ∀ j, r j ∈ 𝒟 j)
    (hS : (fun ω => ∑ j, g j * r j ω) =ᵐ[P] S) :
    ∑ j, g j * sqErr P (t j) (r j)
      = ∑ j, g j * sqErr P (t j) (b j) + (∫ ω, (S ω - ∑ j, g j * b j ω) ^ 2 ∂P) / ∑ j, g j
        + ∑ j, g j * sqErr P (fun ω => b j ω + (S ω - ∑ i, g i * b i ω) / ∑ i, g i) (r j) := by
  have hbL := fun j => hL j _ (hb j).1
  have hrL := fun j => hL j _ (hr j)
  have hBL : MemLp (fun ω => S ω - ∑ j, g j * b j ω) 2 P :=
    ((memLp_finsetSum _ fun j _ => (hrL j).const_mul (g j)).ae_eq hS).sub
      (memLp_finsetSum _ fun j _ => (hbL j).const_mul (g j))
  have i1 : ∀ j, Integrable (fun ω => g j * (r j ω - b j ω) ^ 2) P := fun j =>
    (((hrL j).sub (hbL j)).integrable_sq).const_mul _
  have hdL : ∀ j, MemLp (fun ω => r j ω - (b j ω + (S ω - ∑ i, g i * b i ω) / ∑ i, g i)) 2 P :=
    fun j => (hrL j).sub ((hbL j).add (by simpa only [div_eq_mul_inv] using hBL.mul_const _))
  have i2 : ∀ j, Integrable (fun ω =>
      g j * (r j ω - (b j ω + (S ω - ∑ i, g i * b i ω) / ∑ i, g i)) ^ 2) P := fun j =>
    (hdL j).integrable_sq.const_mul _
  have key : ∑ j, g j * sqErr P (b j) (r j)
      = (∫ ω, (S ω - ∑ j, g j * b j ω) ^ 2 ∂P) / ∑ j, g j
        + ∑ j, g j * sqErr P (fun ω => b j ω + (S ω - ∑ i, g i * b i ω) / ∑ i, g i) (r j) := by
    simp only [sqErr, ← integral_const_mul, ← integral_div]
    rw [← integral_finsetSum _ fun j _ => i1 j, ← integral_finsetSum _ fun j _ => i2 j,
      ← integral_add (hBL.integrable_sq.div_const _) (integrable_finsetSum _ fun j _ => i2 j)]
    refine integral_congr_ae (hS.mono fun ω hω => ?_)
    have hB : ∑ j, g j * (r j ω - b j ω) = S ω - ∑ j, g j * b j ω := by
      rw [← hω, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have := sum_mul_sq_eq_shift g (fun j => r j ω - b j ω) hg
    simp only [hB] at this
    simp only [this, sub_sub]
  rw [add_assoc, ← key, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by
    rw [(hb j).sqErr_eq (ht j) (hmix j) (hL j) (hr j), mul_add]

/-- **The least cost of a given total** (book, `thm:total` (b)): at least `E B²/g•`. -/
theorem sum_sqErr_total_le (hg : ∀ j, 0 < g j) [Nonempty J] (ht : ∀ j, MemLp (t j) 2 P)
    (hmix : ∀ j, ClosedUnderMixing (𝒟 j)) (hL : ∀ j, ∀ p ∈ 𝒟 j, MemLp p 2 P)
    (hb : ∀ j, IsBest P (t j) (𝒟 j) (b j)) (hr : ∀ j, r j ∈ 𝒟 j)
    (hS : (fun ω => ∑ j, g j * r j ω) =ᵐ[P] S) :
    ∑ j, g j * sqErr P (t j) (b j) + (∫ ω, (S ω - ∑ j, g j * b j ω) ^ 2 ∂P) / ∑ j, g j
      ≤ ∑ j, g j * sqErr P (t j) (r j) := by
  have hG : 0 < ∑ j, g j := Finset.sum_pos (fun j _ => hg j) Finset.univ_nonempty
  rw [sum_sqErr_eq_total hG.ne' ht hmix hL hb hr hS]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ =>
    mul_nonneg (hg j).le (sqErr_nonneg _ _ _))

/-- **The common shift is the only cheapest way** (book, `thm:total` (b)): the least cost is reached iff
`rⱼ = bⱼ + B/g•` almost surely for every `j`. -/
theorem sum_sqErr_total_eq_iff (hg : ∀ j, 0 < g j) [Nonempty J] (ht : ∀ j, MemLp (t j) 2 P)
    (hmix : ∀ j, ClosedUnderMixing (𝒟 j)) (hL : ∀ j, ∀ p ∈ 𝒟 j, MemLp p 2 P)
    (hb : ∀ j, IsBest P (t j) (𝒟 j) (b j)) (hr : ∀ j, r j ∈ 𝒟 j)
    (hS : (fun ω => ∑ j, g j * r j ω) =ᵐ[P] S) :
    ∑ j, g j * sqErr P (t j) (r j)
        = ∑ j, g j * sqErr P (t j) (b j) + (∫ ω, (S ω - ∑ j, g j * b j ω) ^ 2 ∂P) / ∑ j, g j
      ↔ ∀ j, r j =ᵐ[P] fun ω => b j ω + (S ω - ∑ i, g i * b i ω) / ∑ i, g i := by
  have hG : 0 < ∑ j, g j := Finset.sum_pos (fun j _ => hg j) Finset.univ_nonempty
  have hbL := fun j => hL j _ (hb j).1
  have hrL := fun j => hL j _ (hr j)
  have hBL : MemLp (fun ω => S ω - ∑ j, g j * b j ω) 2 P :=
    ((memLp_finsetSum _ fun j _ => (hrL j).const_mul (g j)).ae_eq hS).sub
      (memLp_finsetSum _ fun j _ => (hbL j).const_mul (g j))
  rw [sum_sqErr_eq_total hG.ne' ht hmix hL hb hr hS, add_eq_left,
    Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hg j).le (sqErr_nonneg _ _ _)]
  simp only [Finset.mem_univ, true_imp_iff, mul_eq_zero, (hg _).ne', false_or]
  exact forall_congr' fun j => sqErr_eq_zero_iff
    ((hbL j).add (by simpa only [div_eq_mul_inv] using hBL.mul_const _)) (hrL j)

/-- **The common shift for unbiased linear rates** (book, `thm:total` (a)). The targets `(T j).Y` have the
same data `x`; `d j` are best weights for target `j`, `s` unbiased weights for the total `Σⱼ gⱼYⱼ`,
`B = sᵀx - Σⱼ gⱼdⱼᵀx`. Then the shifted rates are unbiased and linear, they add up to `sᵀx`, each has the
error of `dⱼᵀx` plus `Var B/g•²`, and `E B² = Var B`, so `sum_sqErr_total_le` has `Var B/g•`. -/
theorem Target.unbiased_total [IsProbabilityMeasure P] {n q : Type*} [Fintype n] [Fintype q]
    {K : Matrix n n ℝ} {ℓ : J → n → ℝ} {v : J → ℝ} {X : Matrix n q ℝ} {x₀ : J → q → ℝ}
    {β : q → ℝ} (T : ∀ j, Target K (ℓ j) (v j) X (x₀ j) β P) {x : n → Ω → ℝ}
    (hx : ∀ j, (T j).x = x) (hg : ∑ j, g j ≠ 0) {d : J → n → ℝ} (hd : ∀ j, Xᵀ *ᵥ d j = x₀ j)
    (hb : ∀ j, IsBest P (T j).Y (T j).unbiased (portLin x (d j))) {s : n → ℝ}
    (hs : Xᵀ *ᵥ s = ∑ j, g j • x₀ j) :
    let B : Ω → ℝ := fun ω => portLin x s ω - ∑ j, g j * portLin x (d j) ω
    let r : J → Ω → ℝ := fun j ω => portLin x (d j) ω + B ω / ∑ i, g i
    (∀ j, r j ∈ (T j).unbiased) ∧ (∀ ω, ∑ j, g j * r j ω = portLin x s ω)
      ∧ (∀ j, sqErr P (T j).Y (r j)
          = sqErr P (T j).Y (portLin x (d j)) + Var[B; P] / (∑ i, g i) ^ 2)
      ∧ ∫ ω, B ω ^ 2 ∂P = Var[B; P] := by
  intro B r
  obtain ⟨j₀, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
  set w : n → ℝ := s - ∑ j, g j • d j with hw
  have hXw : Xᵀ *ᵥ w = 0 := by
    rw [hw, mulVec_sub, hs, mulVec_sum]
    simp only [mulVec_smul, hd, sub_self]
  have hB : B = portLin x w := by
    funext ω
    simp only [B, portLin, hw, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul,
      Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  have hmem : ∀ j, r j ∈ (T j).unbiased := fun j =>
    ⟨d j + (∑ i, g i)⁻¹ • w, by rw [mulVec_add, mulVec_smul, hXw, smul_zero, add_zero, hd], by
      funext ω
      simp only [r, hB, hx, portLin, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
        Finset.sum_add_distrib, div_eq_inv_mul, Finset.mul_sum, mul_assoc]⟩
  have hBL : MemLp B 2 P := by rw [hB, ← hx j₀]; exact (T j₀).memLp_portLin w
  have hvar : ∫ ω, B ω ^ 2 ∂P = Var[B; P] := by
    rw [variance_of_integral_eq_zero hBL.aestronglyMeasurable.aemeasurable]
    rw [hB, ← hx j₀, (T j₀).integral_portLin, hXw, zero_dotProduct]
  refine ⟨hmem, fun ω => ?_, fun j => ?_, hvar⟩
  · simp only [r, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, mul_div_cancel₀ _ hg, B]
    ring
  · rw [(hb j).sqErr_eq (T j).Y_memLp (T j).closedUnderMixing (fun _ => (T j).memLp_of_mem) (hmem j),
      ← hvar, ← integral_div]
    congr 1
    exact integral_congr_ae (.of_forall fun ω => by simp only [r]; ring)

/-- **Unbiased linear rates with a given total** (book, `thm:total` (b)), in the setting of
`Target.unbiased_total`: any unbiased linear rates `r j` with `Σⱼ gⱼrⱼ = sᵀx` have a weighted error of at
least that of the best rates plus `Var B/g•`, with equality iff `rⱼ = dⱼᵀx + B/g•` almost surely. -/
theorem Target.sum_sqErr_total [Nonempty J] [IsProbabilityMeasure P] {n q : Type*} [Fintype n]
    [Fintype q] {K : Matrix n n ℝ} {ℓ : J → n → ℝ} {v : J → ℝ} {X : Matrix n q ℝ}
    {x₀ : J → q → ℝ} {β : q → ℝ} (T : ∀ j, Target K (ℓ j) (v j) X (x₀ j) β P) {x : n → Ω → ℝ}
    (hx : ∀ j, (T j).x = x) (hg : ∀ j, 0 < g j) {d : J → n → ℝ} (hd : ∀ j, Xᵀ *ᵥ d j = x₀ j)
    (hb : ∀ j, IsBest P (T j).Y (T j).unbiased (portLin x (d j))) {s : n → ℝ}
    (hs : Xᵀ *ᵥ s = ∑ j, g j • x₀ j) (hr : ∀ j, r j ∈ (T j).unbiased)
    (hS : (fun ω => ∑ j, g j * r j ω) =ᵐ[P] portLin x s) :
    let B : Ω → ℝ := fun ω => portLin x s ω - ∑ j, g j * portLin x (d j) ω
    (∑ j, g j * sqErr P (T j).Y (portLin x (d j)) + Var[B; P] / ∑ j, g j
        ≤ ∑ j, g j * sqErr P (T j).Y (r j))
      ∧ (∑ j, g j * sqErr P (T j).Y (r j)
          = ∑ j, g j * sqErr P (T j).Y (portLin x (d j)) + Var[B; P] / ∑ j, g j
        ↔ ∀ j, r j =ᵐ[P] fun ω => portLin x (d j) ω + B ω / ∑ i, g i) := by
  intro B
  have hG : 0 < ∑ j, g j := Finset.sum_pos (fun j _ => hg j) Finset.univ_nonempty
  have hvar := (Target.unbiased_total T hx hG.ne' hd hb hs).2.2.2
  have ht := fun j => (T j).Y_memLp
  have hmix := fun j => (T j).closedUnderMixing
  have hL := fun j p (hp : p ∈ (T j).unbiased) => (T j).memLp_of_mem hp
  rw [← hvar]
  exact ⟨sum_sqErr_total_le hg ht hmix hL hb hr hS, sum_sqErr_total_eq_iff hg ht hmix hL hb hr hS⟩

end Core
end Credibility
