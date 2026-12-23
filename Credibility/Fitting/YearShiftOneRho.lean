import Credibility.Fitting.YearShift
/-!
# The one-correlation fit breaks down under a year effect (Finding 143 (c), S144)

The fit with every cohort's own variance `σ̂ⱼ²` and one pooled correlation `ρ̂` books a common year
effect as `ρ̂σ̂ᵢσ̂ⱼ`. The own standard deviations grow with the effect and keep a difference of bounded
size, while what is left for the cohort's own noise, `(1 - ρ̂)σ̂ⱼ²`, stays bounded. The table then
says that a combination of cohorts can cancel the common part, and the weights `b` do so: **their
absolute sum grows without bound with the size of the effect**
(`tendsto_sum_abs_glsWeight_oneRho`), whenever the effect's covariance with the data differs between
two cohorts. Volumes `wⱼₜ = vⱼuₜ`; no law is assumed.

The geometry: with `yⱼ` the residual vectors and `a` the centred effect, `σ̂ⱼ ∝ ‖yⱼ + s·a‖`
(`tendsto_sum_abs_glsWeight`).
-/

open Finset Matrix Filter

namespace Credibility.YearShift

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- One pooled correlation: `gNⱼ²` on the diagonal, `gρNᵢNⱼ` off it. -/
noncomputable def oneRhoTable (g ρ : ℝ) (N : J → ℝ) : Matrix J J ℝ := Matrix.of fun i j =>
  if i = j then g * N j ^ 2 else g * ρ * (N i * N j)

omit [Fintype J] in
lemma oneRhoTable_add_eq (g ρ t : ℝ) (N : J → ℝ) :
    oneRhoTable g ρ N + t • (1 : Matrix J J ℝ)
      = diagonal (fun j => g * ((1 - ρ) * N j ^ 2) + t) + (g * ρ) • vecMulVec N N := by
  ext i j
  by_cases h : i = j
  · subst h; simp [oneRhoTable, vecMulVec_apply]; ring
  · simp [oneRhoTable, vecMulVec_apply, h]

/-- **The weights must be large when the loadings differ a little and are themselves large.** -/
lemma sum_abs_glsWeight_ge [Nonempty J] {g ρ t : ℝ} {N : J → ℝ} (hg : 0 < g) (hρ : 1 / 2 ≤ ρ)
    (hρ1 : ρ ≤ 1) (ht : 0 < t) {D C κ : ℝ} (hD : ∀ i j, |N i - N j| ≤ D)
    (hC : ∀ j, g * ((1 - ρ) * N j ^ 2) + t ≤ C) {i j : J} (hij : i ≠ j) (hκ0 : 0 < κ)
    (hκ : κ ≤ |N i - N j|) :
    g / 2 * κ * N i / (C + g / 2 * κ * D)
      ≤ ∑ k, |glsWeight (oneRhoTable g ρ N + t • (1 : Matrix J J ℝ)) k| := by
  set K := oneRhoTable g ρ N + t • (1 : Matrix J J ℝ) with hKdef
  set n : J → ℝ := fun j => g * ((1 - ρ) * N j ^ 2) + t with hn
  have hn0 : ∀ j, 0 < n j := fun j =>
    add_pos_of_nonneg_of_pos (mul_nonneg hg.le (mul_nonneg (by linarith) (sq_nonneg _))) ht
  have hK : K.PosDef := by
    rw [hKdef, oneRhoTable_add_eq]
    exact Core.posDef_add_rankOne (posDef_diagonal_iff.2 hn0) N
      (mul_nonneg hg.le (by linarith))
  set b := glsWeight K with hb
  set B := ∑ k, |b k| with hBdef
  have hsum : ∑ k, b k = 1 := sum_glsWeight hK
  have hrow : ∀ k, (K *ᵥ b) k = n k * b k + g * ρ * ((N ⬝ᵥ b) * N k) := by
    intro k
    rw [hKdef, oneRhoTable_add_eq, add_mulVec, smul_mulVec, vecMulVec_mulVec]
    simp [mulVec_diagonal, hn]
  have heq : g * ρ * ((N ⬝ᵥ b) * (N i - N j)) = n j * b j - n i * b i := by
    have h1 := congrFun (mulVec_glsWeight hK) i
    have h2 := congrFun (mulVec_glsWeight hK) j
    rw [← hb, hrow] at h1 h2
    linarith
  have hC0 : 0 < C := (hn0 i).trans_le (hC i)
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD i j)
  have hup : |n j * b j - n i * b i| ≤ C * B := by
    have h1 : |b j| + |b i| ≤ B := by
      rw [← sum_pair hij.symm (f := fun k => |b k|)]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _
    calc |n j * b j - n i * b i| ≤ |n j * b j| + |n i * b i| := abs_sub _ _
      _ = n j * |b j| + n i * |b i| := by
          rw [abs_mul, abs_mul, abs_of_pos (hn0 j), abs_of_pos (hn0 i)]
      _ ≤ C * |b j| + C * |b i| := add_le_add
          (mul_le_mul_of_nonneg_right (hC j) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (hC i) (abs_nonneg _))
      _ ≤ C * B := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left h1 hC0.le
  have hNb : N i - D * B ≤ |N ⬝ᵥ b| := by
    have h1 : N ⬝ᵥ b = N i + ∑ k, (N k - N i) * b k := by
      simp only [sub_mul, sum_sub_distrib, ← mul_sum, hsum, dotProduct]; ring
    have h2 : |∑ k, (N k - N i) * b k| ≤ D * B := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [hBdef, mul_sum]
      exact sum_le_sum fun k _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hD k i) (abs_nonneg _)
    rw [h1]
    have := neg_abs_le (∑ k, (N k - N i) * b k)
    exact le_trans (by linarith) (le_abs_self _)
  have hlow : g / 2 * κ * |N ⬝ᵥ b| ≤ C * B := by
    rw [← heq, abs_mul (g * ρ), abs_mul (N ⬝ᵥ b),
      abs_of_pos (mul_pos hg (by linarith) : 0 < g * ρ)] at hup
    refine le_trans ?_ hup
    rw [mul_comm |N ⬝ᵥ b|, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ hκ hκ0.le (by positivity)) (abs_nonneg _)
    nlinarith
  have hden : 0 < C + g / 2 * κ * D := by positivity
  rw [div_le_iff₀ hden]
  have h5 := mul_le_mul_of_nonneg_left hNb (by positivity : 0 ≤ g / 2 * κ)
  nlinarith

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The pooled correlation of vectors `zⱼ` with pair weights `α`:
`Σ_{i≠j} αᵢⱼ⟨zᵢ, zⱼ⟩/Σ_{i≠j} αᵢⱼ‖zᵢ‖‖zⱼ‖`. -/
noncomputable def pooledCos (α : J → J → ℝ) (z : J → E) : ℝ :=
  (∑ p ∈ (univ : Finset J).offDiag, α p.1 p.2 * inner ℝ (z p.1) (z p.2))
    / ∑ p ∈ (univ : Finset J).offDiag, α p.1 p.2 * (‖z p.1‖ * ‖z p.2‖)

omit [Fintype J] [DecidableEq J] in
lemma norm_mul_norm_sub_inner (x y : E) :
    0 ≤ ‖x‖ * ‖y‖ - inner ℝ x y ∧ ‖x‖ * ‖y‖ - inner ℝ x y ≤ ‖x - y‖ ^ 2 / 2 := by
  refine ⟨sub_nonneg.2 (real_inner_le_norm x y), ?_⟩
  rw [norm_sub_sq_real]
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

omit [DecidableEq J] in
/-- Vectors at mutual distance at most `D` and of length at least `2D`: the pooled correlation is at
most 1 and leaves at most `2D²` of each squared length. -/
lemma pooledCos_bound {α : J → J → ℝ} (hα : ∀ i j, 0 < α i j) {z : J → E} {D : ℝ}
    (hz : ∀ i j, ‖z i - z j‖ ≤ D) (hN : ∀ j, 2 * D ≤ ‖z j‖) (h0 : ∀ j, 0 < ‖z j‖)
    (hne : (univ : Finset J).offDiag.Nonempty) (k : J) :
    pooledCos α z ≤ 1 ∧ (1 - pooledCos α z) * ‖z k‖ ^ 2 ≤ 2 * D ^ 2 := by
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hz k k)
  set Q := ∑ p ∈ (univ : Finset J).offDiag, α p.1 p.2 * (‖z p.1‖ * ‖z p.2‖) with hQ
  set A := ∑ p ∈ (univ : Finset J).offDiag, α p.1 p.2 with hA
  have hApos : 0 < A := sum_pos (fun p _ => hα _ _) hne
  have hQpos : 0 < Q := sum_pos (fun p _ => mul_pos (hα _ _) (mul_pos (h0 _) (h0 _))) hne
  have h1 : 1 - pooledCos α z = (∑ p ∈ (univ : Finset J).offDiag,
      α p.1 p.2 * (‖z p.1‖ * ‖z p.2‖ - inner ℝ (z p.1) (z p.2))) / Q := by
    rw [pooledCos, ← hQ, eq_div_iff hQpos.ne', sub_mul, div_mul_cancel₀ _ hQpos.ne', one_mul, hQ,
      ← sum_sub_distrib]
    exact sum_congr rfl fun p _ => by ring
  have hnum0 : 0 ≤ ∑ p ∈ (univ : Finset J).offDiag,
      α p.1 p.2 * (‖z p.1‖ * ‖z p.2‖ - inner ℝ (z p.1) (z p.2)) :=
    sum_nonneg fun p _ => mul_nonneg (hα _ _).le (norm_mul_norm_sub_inner _ _).1
  have hnum : ∑ p ∈ (univ : Finset J).offDiag,
      α p.1 p.2 * (‖z p.1‖ * ‖z p.2‖ - inner ℝ (z p.1) (z p.2)) ≤ A * (D ^ 2 / 2) := by
    rw [hA, sum_mul]
    refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (hα _ _).le
    refine (norm_mul_norm_sub_inner _ _).2.trans ?_
    have := pow_le_pow_left₀ (norm_nonneg _) (hz p.1 p.2) 2
    linarith
  have hhalf : ∀ i, ‖z k‖ / 2 ≤ ‖z i‖ := by
    intro i
    have := norm_sub_norm_le (z k) (z i)
    have := hz k i
    have := hN k
    linarith
  have hQlow : A * (‖z k‖ ^ 2 / 4) ≤ Q := by
    rw [hA, sum_mul]
    refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (hα _ _).le
    calc ‖z k‖ ^ 2 / 4 = ‖z k‖ / 2 * (‖z k‖ / 2) := by ring
      _ ≤ _ := mul_le_mul (hhalf _) (hhalf _) (by positivity) (norm_nonneg _)
  refine ⟨?_, ?_⟩
  · have : 0 ≤ 1 - pooledCos α z := by rw [h1]; exact div_nonneg hnum0 hQpos.le
    linarith
  · rw [h1, div_mul_eq_mul_div, div_le_iff₀ hQpos]
    calc _ ≤ A * (D ^ 2 / 2) * ‖z k‖ ^ 2 := mul_le_mul_of_nonneg_right hnum (sq_nonneg _)
      _ = 2 * D ^ 2 * (A * (‖z k‖ ^ 2 / 4)) := by ring
      _ ≤ 2 * D ^ 2 * Q := mul_le_mul_of_nonneg_left hQlow (by positivity)

/-- **The weights of the one-correlation fit grow without bound with a common component `s·a`**, for
any level variance `τ²(s) ∈ (0, M]`, if `a` is not equally correlated with all `yⱼ`. -/
theorem tendsto_sum_abs_glsWeight {α : J → J → ℝ} (hα : ∀ i j, 0 < α i j) {g : ℝ} (hg : 0 < g)
    (y : J → E) (a : E) {i j : J} (hij : inner ℝ a (y i - y j) ≠ 0) {τ2 : ℝ → ℝ} {M : ℝ}
    (hτ : ∀ s, 0 < τ2 s) (hτM : ∀ s, τ2 s ≤ M) :
    Tendsto (fun s : ℝ => ∑ k, |glsWeight (oneRhoTable g (pooledCos α fun k => y k + s • a)
      (fun k => ‖y k + s • a‖) + τ2 s • (1 : Matrix J J ℝ)) k|) atTop atTop := by
  have : Nonempty J := ⟨i⟩
  have hne : i ≠ j := by rintro rfl; simp at hij
  have hane : a ≠ 0 := by rintro rfl; simp at hij
  have ha : 0 < ‖a‖ := norm_pos_iff.mpr hane
  have hoff : (univ : Finset J).offDiag.Nonempty := ⟨(i, j), by simp [hne]⟩
  set D := ∑ k, ∑ l, ‖y k - y l‖ with hD
  have hDle : ∀ k l, ‖y k - y l‖ ≤ D := fun k l =>
    (single_le_sum (f := fun l => ‖y k - y l‖) (fun _ _ => norm_nonneg _) (mem_univ l)).trans
      (single_le_sum (f := fun k => ∑ l, ‖y k - y l‖)
        (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (mem_univ k))
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hDle i i)
  set Y := ∑ k, ‖y k‖ with hY
  have hYle : ∀ k, ‖y k‖ ≤ Y := fun k =>
    single_le_sum (f := fun k => ‖y k‖) (fun _ _ => norm_nonneg _) (mem_univ k)
  set h := |inner ℝ a (y i - y j)| with hh
  have hhpos : 0 < h := abs_pos.mpr hij
  set c0 := |‖y i‖ ^ 2 - ‖y j‖ ^ 2| with hc0
  set κ := h / (4 * ‖a‖) with hκdef
  have hκ : 0 < κ := by positivity
  set C := g * (2 * D ^ 2) + M with hC
  have hM : 0 < M := (hτ 0).trans_le (hτM 0)
  have hden : 0 < C + g / 2 * κ * D := by positivity
  have hlen : ∀ s : ℝ, 0 ≤ s → ∀ k, s * ‖a‖ - Y ≤ ‖y k + s • a‖ ∧ ‖y k + s • a‖ ≤ s * ‖a‖ + Y := by
    intro s hs k
    have e : ‖s • a‖ = s * ‖a‖ := by rw [norm_smul, Real.norm_of_nonneg hs]
    have h1 := norm_add_le (y k) (s • a)
    have h2 := norm_sub_norm_le (s • a) (-(y k))
    rw [sub_neg_eq_add, norm_neg, add_comm (s • a)] at h2
    have h3 := hYle k
    constructor <;> linarith
  have hlim : Tendsto (fun s : ℝ => g / 2 * κ * (s * ‖a‖ - Y) / (C + g / 2 * κ * D)) atTop atTop := by
    refine Tendsto.atTop_div_const hden ?_
    refine Tendsto.const_mul_atTop (by positivity) ?_
    exact tendsto_atTop_add_const_right _ _ (tendsto_id.atTop_mul_const ha)
  refine tendsto_atTop_mono' _ ?_ hlim
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (c0 / h),
    eventually_ge_atTop ((2 * D + Y + 1) / ‖a‖)] with s hs0 hs1 hs2
  rw [div_le_iff₀ hhpos] at hs1
  rw [div_le_iff₀ ha] at hs2
  set z : J → E := fun k => y k + s • a with hz
  have hzz : ∀ k l, z k - z l = y k - y l := fun k l => by simp [hz]
  have hzD : ∀ k l, ‖z k - z l‖ ≤ D := fun k l => by rw [hzz]; exact hDle k l
  have hzN : ∀ k, 2 * D + 1 ≤ ‖z k‖ := fun k => by have := (hlen s hs0 k).1; linarith
  have hz0 : ∀ k, 0 < ‖z k‖ := fun k => by have := hzN k; linarith
  have hb := fun k => pooledCos_bound hα hzD (fun k => by have := hzN k; linarith) hz0 hoff k
  set ρ := pooledCos α z with hρ
  have hρhalf : 1 / 2 ≤ ρ := by
    have h1 := (hb i).2
    have h2 := hzN i
    have h3 : 4 * D ^ 2 + 1 ≤ ‖z i‖ ^ 2 := by nlinarith
    by_contra hlt
    push Not at hlt
    nlinarith [(hb i).1]
  have hgap : κ ≤ |‖z i‖ - ‖z j‖| := by
    have e1 : ‖z i‖ ^ 2 - ‖z j‖ ^ 2 = (‖y i‖ ^ 2 - ‖y j‖ ^ 2) + 2 * s * inner ℝ a (y i - y j) := by
      simp only [hz, norm_add_sq_real, inner_smul_right, inner_sub_right, real_inner_comm a]
      ring
    have e2 : s * h ≤ |‖z i‖ ^ 2 - ‖z j‖ ^ 2| := by
      rw [e1]
      have h1 := abs_sub_abs_le_abs_sub (2 * s * inner ℝ a (y i - y j)) (-(‖y i‖ ^ 2 - ‖y j‖ ^ 2))
      rw [sub_neg_eq_add, abs_neg, add_comm (2 * s * _), abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ 2 * s)] at h1
      linarith
    have e3 : ‖z i‖ + ‖z j‖ ≤ 4 * ‖a‖ * s := by
      have := (hlen s hs0 i).2
      have := (hlen s hs0 j).2
      have : 0 ≤ Y := (norm_nonneg _).trans (hYle i)
      nlinarith
    have hspos : 0 < s := by
      by_contra hns
      have : s = 0 := le_antisymm (not_lt.mp hns) hs0
      have hY0 : 0 ≤ Y := (norm_nonneg _).trans (hYle i)
      rw [this] at hs2; linarith
    have e4 : |‖z i‖ ^ 2 - ‖z j‖ ^ 2| = |‖z i‖ - ‖z j‖| * (‖z i‖ + ‖z j‖) := by
      rw [show ‖z i‖ ^ 2 - ‖z j‖ ^ 2 = (‖z i‖ - ‖z j‖) * (‖z i‖ + ‖z j‖) by ring, abs_mul,
        abs_of_pos (add_pos (hz0 i) (hz0 j))]
    rw [e4] at e2
    have e5 := e2.trans (mul_le_mul_of_nonneg_left e3 (abs_nonneg _))
    rw [hκdef, div_le_iff₀ (by positivity)]
    have e6 : s * h ≤ s * (|‖z i‖ - ‖z j‖| * (4 * ‖a‖)) := by linarith
    exact le_of_mul_le_mul_left e6 hspos
  refine le_trans ?_ (sum_abs_glsWeight_ge (N := fun k => ‖z k‖) hg hρhalf (hb i).1 (hτ s) (D := D)
    (C := C) (fun k l => (abs_norm_sub_norm_le _ _).trans (hzD k l)) (fun k => ?_) hne hκ hgap)
  · refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hlen s hs0 i).1 ?_) hden.le
    positivity
  · exact add_le_add (mul_le_mul_of_nonneg_left (hb k).2 hg.le) (hτM s)

end Geometry

/-! ### The fit on data -/

section Data

variable {T : Type*} [Fintype T] [DecidableEq T]

/-- The fitted noise table with each cohort's own `σ̂ⱼ` (eq. (41)) and one pooled `ρ̂`:
`ρ̂σ̂ᵢσ̂ⱼSᵢⱼ/(wᵢ*wⱼ*)` off the diagonal, `σ̂ⱼ²/wⱼ*` on it. -/
noncomputable def oneRhoHat (w : J → T → ℝ) (X : J × T → ℝ) : Matrix J J ℝ := Matrix.of fun i j =>
  if i = j then YearEffect.sigHat w X j ^ 2 / Model.wtot w j
  else Model.rhoPooled w (YearEffect.sigHat w X) X * (YearEffect.sigHat w X i * YearEffect.sigHat w X j)
    * Model.sqrtSum w i j / (Model.wtot w i * Model.wtot w j)

/-- **The one-correlation fit breaks down under a common year effect.** Volumes `wⱼₜ = vⱼuₜ`; the
effect `s·eₜ` added to every cohort. If its volume-weighted covariance with the data differs between
two cohorts, the absolute sum of the fitted portfolio weights tends to infinity with `s`, for any
fitted `τ̂² ∈ (0, M]`. (Bühlmann–Straub's weights stay in `[0, 1]`, and eq. (39)'s `τ̂²` does not
move, `tauHat_addYear`.) -/
theorem tendsto_sum_abs_glsWeight_oneRho {w : J → T → ℝ} {v : J → ℝ} {u : T → ℝ}
    (hT : 2 ≤ Fintype.card T) (hu : ∀ t, 0 < u t) (hw : ∀ j t, w j t = v j * u t)
    (hv : ∀ j, 0 < v j) (X : J × T → ℝ) (e : T → ℝ) {i j : J}
    (hij : ∑ t, u t * ((e t - ∑ s, u s / (∑ r, u r) * e s) * (X (i, t) - X (j, t))) ≠ 0)
    {τ2 : ℝ → ℝ} {M : ℝ} (hτ : ∀ s, 0 < τ2 s) (hτM : ∀ s, τ2 s ≤ M) :
    Tendsto (fun s : ℝ => ∑ k, |glsWeight (oneRhoHat w (addYear X fun t => s * e t)
      + τ2 s • (1 : Matrix J J ℝ)) k|) atTop atTop := by
  have : Nonempty T := Fintype.card_pos_iff.mp (by omega)
  have hw' : ∀ j t, 0 < w j t := fun j t => by rw [hw]; exact mul_pos (hv j) (hu t)
  have hU : 0 < ∑ t, u t := sum_pos (fun t _ => hu t) univ_nonempty
  have hT1 : (0 : ℝ) < (Fintype.card T : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card T := by exact_mod_cast hT
    linarith
  set d : T → ℝ := fun t => e t - ∑ s, u s / (∑ r, u r) * e s with hd
  set y : J → EuclideanSpace ℝ T := fun k =>
    WithLp.toLp 2 fun t => √(u t) * (X (k, t) - Model.muHat w X k) with hy
  set a : EuclideanSpace ℝ T := WithLp.toLp 2 fun t => √(u t) * d t with ha
  have hin : ∀ f h : T → ℝ, inner ℝ (WithLp.toLp 2 fun t => √(u t) * f t : EuclideanSpace ℝ T)
      (WithLp.toLp 2 fun t => √(u t) * h t) = ∑ t, u t * (f t * h t) := by
    intro f h
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine sum_congr rfl fun t _ => ?_
    have := Real.mul_self_sqrt (hu t).le
    linear_combination (f t * h t) * this
  have hud : ∑ t, u t * d t = 0 := by
    simp only [hd, mul_sub, sum_sub_distrib, ← sum_mul]
    rw [mul_sum]
    rw [sub_eq_zero]
    exact sum_congr rfl fun t _ => by field_simp
  have hinner : inner ℝ a (y i - y j) ≠ 0 := by
    rw [inner_sub_right, ha, hy, hin, hin, ← sum_sub_distrib]
    convert hij using 1
    have h0 : ∑ t, u t * d t * (Model.muHat w X i - Model.muHat w X j) = 0 := by
      rw [← sum_mul, hud, zero_mul]
    rw [← sub_eq_zero, ← sum_sub_distrib, ← neg_eq_zero, ← sum_neg_distrib, ← h0]
    exact sum_congr rfl fun t _ => by ring
  have hα : ∀ i j, 0 < √(v i * v j) := fun i j => Real.sqrt_pos.mpr (mul_pos (hv i) (hv j))
  have hg : 0 < 1 / ((∑ t, u t) * ((Fintype.card T : ℝ) - 1)) := by positivity
  refine (tendsto_sum_abs_glsWeight hα hg y a hinner hτ hτM).congr fun s => ?_
  -- the residuals of the shifted data are the vectors `yₖ + s·a`
  set X' := addYear X fun t => s * e t with hX'
  set z : J → EuclideanSpace ℝ T := fun k => y k + s • a with hz
  have hres : ∀ k t, X' (k, t) - Model.muHat w X' k = X (k, t) - Model.muHat w X k + s * d t := by
    intro k t
    rw [hX', muHat_addYear]
    simp only [share_profile hv hw, addYear, hd, mul_sub, mul_sum]
    rw [sum_congr rfl fun t _ => show u t / (∑ r, u r) * (s * e t) = s * (u t / (∑ r, u r) * e t) by
      ring]
    ring
  have hzE : ∀ k, z k = WithLp.toLp 2 fun t => √(u t) * (X' (k, t) - Model.muHat w X' k) := by
    intro k
    ext t
    simp only [hz, hy, ha, hres, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hq : ∀ k l, Model.qHat w X' k l = √(v k * v l) * inner ℝ (z k) (z l) := by
    intro k l
    rw [qHat_profile hu hw hv, hzE, hzE, hin]
  have hsig : ∀ k, YearEffect.sigHat w X' k = √(v k) * ‖z k‖ / √((Fintype.card T : ℝ) - 1) := by
    intro k
    rw [YearEffect.sigHat, hq, real_inner_self_eq_norm_sq, Real.sqrt_mul_self (hv k).le,
      Real.sqrt_div' _ hT1.le, Real.sqrt_mul (hv k).le, Real.sqrt_sq (norm_nonneg _)]
  have hsq := Real.mul_self_sqrt hT1.le
  have hsT : 0 < √((Fintype.card T : ℝ) - 1) := Real.sqrt_pos.mpr hT1
  have hss : ∀ k l, YearEffect.sigHat w X' k * YearEffect.sigHat w X' l
      = √(v k * v l) * (‖z k‖ * ‖z l‖) / ((Fintype.card T : ℝ) - 1) := by
    intro k l
    rw [hsig, hsig, Real.sqrt_mul (hv k).le, div_mul_div_comm, hsq]
    congr 1; ring
  have hvs : ∀ k l, √(v k * v l) * √(v k * v l) = v k * v l := fun k l =>
    Real.mul_self_sqrt (mul_pos (hv k) (hv l)).le
  have hcount : ∀ k l, Core.count (fun _ => univ) w k l
      + Model.sqrtSum w k l ^ 2 / (Model.wtot w k * Model.wtot w l) = (Fintype.card T : ℝ) - 1 := by
    intro k l
    rw [Core.count_univ w (Model.wtot_pos hw' k).ne' (Model.wtot_pos hw' l).ne',
      sqrtSum_profile hu hw hv, wtot_profile hw, wtot_profile hw,
      show (√(v k * v l) * ∑ t, u t) ^ 2 = (√(v k * v l) * √(v k * v l)) * (∑ t, u t) ^ 2 by ring,
      hvs, show v k * v l * (∑ t, u t) ^ 2 = v k * (∑ t, u t) * (v l * ∑ t, u t) by ring,
      div_self (mul_pos (mul_pos (hv k) hU) (mul_pos (hv l) hU)).ne']
    ring
  have hrho : Model.rhoPooled w (YearEffect.sigHat w X') X' = pooledCos (fun i j => √(v i * v j)) z := by
    simp only [Model.rhoPooled, Core.rhoPooled, hcount, pooledCos, hq, hss,
      div_mul_cancel₀ _ hT1.ne']
  have hK : oneRhoHat w X' = oneRhoTable (1 / ((∑ t, u t) * ((Fintype.card T : ℝ) - 1)))
      (pooledCos (fun i j => √(v i * v j)) z) fun k => ‖z k‖ := by
    ext k l
    by_cases h : k = l
    · subst h
      simp only [oneRhoHat, oneRhoTable, Matrix.of_apply, ite_true]
      rw [sq, hss, wtot_profile hw, Real.sqrt_mul_self (hv k).le]
      have := (hv k).ne'
      field_simp
    · simp only [oneRhoHat, oneRhoTable, Matrix.of_apply, h, ite_false]
      rw [hrho, hss, sqrtSum_profile hu hw hv, wtot_profile hw, wtot_profile hw]
      have h1 := (hv k).ne'
      have h2 := (hv l).ne'
      rw [show pooledCos (fun i j => √(v i * v j)) z
          * (√(v k * v l) * (‖z k‖ * ‖z l‖) / ((Fintype.card T : ℝ) - 1)) * (√(v k * v l) * ∑ t, u t)
        = (√(v k * v l) * √(v k * v l)) * (pooledCos (fun i j => √(v i * v j)) z
          * (‖z k‖ * ‖z l‖) * ∑ t, u t) / ((Fintype.card T : ℝ) - 1) by ring, hvs]
      field_simp
  rw [hK]

end Data

end Credibility.YearShift
