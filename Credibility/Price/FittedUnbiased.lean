import Credibility.Price.FittedTwo
/-!
# The random `τ̂²` when claims are unbiased given everything else: `5/2` instead of `4`, however skewed (Finding 197) [E]

`two_fitted_le_anyLaw` allows the own noise to conspire with the other quantities and pays up to 4 times own experience. Here the noise of cohort
`i` has mean zero *given* the levels, the other cohort's noise and the noise estimate `s`: the usual assumption `E[X | Θ] = μ(Θ)` with
independent cohorts. Nothing is asked of skewness, tails, or how the variance depends on the level.

* `two_fitted_le_unbiased`: two cohorts, at most `min(1 + 3r, 2.2 + 0.3r) < 5/2` times own experience's error `v₁`, `r = w₂/(w₁ + w₂)`. A shock
  common to both cohorts is allowed.
* `two_fitted_lt_indep`: the case of independent noise.

Limits. `s` must not be tied to the own noise: `σ²` known, or estimated from other data; with skewed claims a `σ̂²` from the same claims is tied to it.
Its mean must not exceed `w₁v₁`: a pooled estimate that is too high for a quieter cohort is outside. `v₁` is the whole own error, a shared shock included,
and everything is a mean over the levels: no bound for a cohort given its level.
-/

open Finset Matrix MeasureTheory ProbabilityTheory
open Credibility.SpreadPrice

namespace Credibility.FittedBest

/-! ### The pointwise inequalities -/

/-- The pull towards the other cohort in standard units: `t` up to 1, then `1/t`. -/
noncomputable def pull (t : ℝ) : ℝ := t / max (t ^ 2) 1

lemma measurable_pull : Measurable pull := by unfold pull; fun_prop

lemma pull_neg (t : ℝ) : pull (-t) = -pull t := by simp [pull, neg_div]

lemma pull_of_le {t : ℝ} (h : |t| ≤ 1) : pull t = t := by
  rw [pull, max_eq_right ((sq_le_one_iff_abs_le_one t).2 h), div_one]

lemma pull_of_ge {t : ℝ} (h : 1 ≤ |t|) : pull t = 1 / t := by
  have h0 : t ≠ 0 := by rintro rfl; norm_num at h
  rw [pull, max_eq_left ((one_le_sq_iff_one_le_abs t).2 h)]; field_simp

lemma abs_pull_le (t : ℝ) : |pull t| ≤ 1 := by
  rcases le_total |t| 1 with h | h
  · rwa [pull_of_le h]
  · rw [pull_of_ge h, abs_div, abs_one]; exact div_le_one_of_le₀ h (abs_nonneg t)

/-- `t + pull t` increases: the pull never falls faster than its argument grows. -/
lemma pull_slope (u e : ℝ) : -e ^ 2 ≤ e * (pull (u + e) - pull u) := by
  have mono : Monotone fun t => t + pull t := by
    have key : ∀ x y : ℝ, x ≤ y → x + pull x ≤ y + pull y := by
      intro x y hxy
      rcases le_total |x| 1 with hx | hx <;> rcases le_total |y| 1 with hy | hy
      · rw [pull_of_le hx, pull_of_le hy]; linarith
      · rw [pull_of_le hx, pull_of_ge hy]
        have hx' := abs_le.1 hx
        rcases le_abs.1 hy with h | h
        · have : 2 ≤ y + 1 / y := by
            rw [← sub_nonneg]; have : y + 1 / y - 2 = (y - 1) ^ 2 / y := by field_simp; ring
            rw [this]; positivity
          linarith
        · have : y = -1 := by linarith
          subst this; norm_num; linarith
      · rw [pull_of_ge hx, pull_of_le hy]
        have hy' := abs_le.1 hy
        rcases le_abs.1 hx with h | h
        · have : x = 1 := by linarith
          subst this; norm_num; linarith
        · have hx0 : x < 0 := by linarith
          have : x + 1 / x + 2 ≤ 0 := by
            have : x + 1 / x + 2 = (x + 1) ^ 2 / x := by have := hx0.ne; field_simp; ring
            rw [this]; exact div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hx0.le
          linarith
      · rw [pull_of_ge hx, pull_of_ge hy]
        rcases le_abs.1 hx with h | h <;> rcases le_abs.1 hy with h' | h'
        · have : y + 1 / y - (x + 1 / x) = (y - x) * (x * y - 1) / (x * y) := by field_simp; ring
          have h2 : 0 ≤ (y - x) * (x * y - 1) / (x * y) := by
            apply div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (by positivity)
          linarith
        · linarith
        · have h1 : 1 / x ≤ 0 := one_div_nonpos.2 (by linarith)
          have h2 : 0 ≤ 1 / y := one_div_nonneg.2 (by linarith)
          linarith
        · have hx0 : x < 0 := by linarith
          have hy0 : y < 0 := by linarith
          have : y + 1 / y - (x + 1 / x) = (y - x) * (x * y - 1) / (x * y) := by have := hx0.ne; have := hy0.ne; field_simp; ring
          have h2 : 0 ≤ (y - x) * (x * y - 1) / (x * y) := by
            apply div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (mul_pos_of_neg_of_neg hx0 hy0).le
          linarith
    exact fun x y h => key x y h
  rcases le_total 0 e with h | h
  · have := mono (by linarith : u ≤ u + e); simp only at this; nlinarith
  · have := mono (by linarith : u + e ≤ u); simp only at this; nlinarith

/-- First certificate, good for the larger cohort. -/
lemma cert_slope {r : ℝ} (hr : 0 ≤ r) (u e : ℝ) : -2 * e * pull (u + e) + r * pull (u + e) ^ 2 ≤ r + -2 * pull u * e + 2 * e ^ 2 := by
  have h1 := pull_slope u e
  have h2 : pull (u + e) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (abs_pull_le _)
  nlinarith [mul_le_mul_of_nonneg_left h2 hr]

/-- The multiplier of the second certificate, for `u ≥ 0`. -/
noncomputable def mult (u : ℝ) : ℝ := if u ≤ 1 then 0 else if u ≤ 7 / 2 then -(153 / 100) else -(59 / 50)

/-- The same, odd. -/
noncomputable def oddMult (u : ℝ) : ℝ := if 0 ≤ u then mult u else -mult (-u)

lemma measurable_oddMult : Measurable oddMult := by
  have h : Measurable mult := by
    unfold mult
    exact Measurable.ite measurableSet_Iic measurable_const (Measurable.ite measurableSet_Iic measurable_const measurable_const)
  exact Measurable.ite measurableSet_Ici h (h.comp measurable_neg).neg

lemma abs_oddMult_le (u : ℝ) : |oddMult u| ≤ 2 := by
  unfold oddMult mult; split_ifs <;> norm_num [abs_of_pos, abs_of_neg]

lemma cert_flat_nonneg {u : ℝ} (hu : 0 ≤ u) (e : ℝ) : -2 * e * pull (u + e) + pull (u + e) ^ 2 ≤ 6 / 5 + mult u * e + 3 / 10 * e ^ 2 := by
  obtain ⟨D, rfl⟩ : ∃ D, e = D - u := ⟨u + e, by ring⟩
  rw [add_sub_cancel]
  rcases le_total |D| 1 with h | h
  · rw [pull_of_le h]
    have h' := abs_le.1 h
    unfold mult; split_ifs with h1 h2
    · nlinarith [sq_nonneg (D - u), mul_nonneg hu (sub_nonneg.2 h'.2), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h'.2)]
    · nlinarith [mul_nonneg (sub_nonneg.2 h'.2) (by linarith : 0 ≤ u - 1), sq_nonneg (u - 1 - 47 / 60), sq_nonneg (D - 1)]
    · nlinarith [mul_nonneg (sub_nonneg.2 h'.2) (by linarith : 0 ≤ u - 7 / 2), sq_nonneg (D - 1), sq_nonneg (u - 7 / 2)]
  · rw [pull_of_ge h]
    have hD0 : D ≠ 0 := by rintro rfl; norm_num at h
    have hD2 : 0 < D ^ 2 := by positivity
    suffices hs : 0 ≤ D ^ 2 * (6 / 5 + mult u * (D - u) + 3 / 10 * (D - u) ^ 2) + 2 * D * (D - u) - 1 by
      have e1 : 6 / 5 + mult u * (D - u) + 3 / 10 * (D - u) ^ 2 - (-2 * (D - u) * (1 / D) + (1 / D) ^ 2)
          = (D ^ 2 * (6 / 5 + mult u * (D - u) + 3 / 10 * (D - u) ^ 2) + 2 * D * (D - u) - 1) / D ^ 2 := by field_simp; ring
      have := div_nonneg hs hD2.le
      linarith
    have hu' : mult u = if u ≤ 1 then 0 else if u ≤ 7 / 2 then -(153 / 100) else -(59 / 50) := rfl
    have hm : mult u ≤ 0 := by rw [hu']; split_ifs <;> norm_num
    have hsq : 1 ≤ D ^ 2 := (one_le_sq_iff_one_le_abs D).2 h
    -- same sign of `D` and `D - u`, and nothing lost to the multiplier: the bound is plain
    have easy : 0 ≤ mult u * (D - u) → 0 ≤ D * (D - u) → 0 ≤ D ^ 2 * (6 / 5 + mult u * (D - u) + 3 / 10 * (D - u) ^ 2) + 2 * D * (D - u) - 1 :=
      fun h1 h2 => by nlinarith [mul_nonneg hD2.le h1, mul_nonneg hD2.le (sq_nonneg (D - u))]
    -- the discriminant in `u`
    have disc : 0 ≤ 6 / 5 * (6 / 5 * D ^ 2 - 1) - (2 + mult u * D) ^ 2 →
        0 ≤ D ^ 2 * (6 / 5 + mult u * (D - u) + 3 / 10 * (D - u) ^ 2) + 2 * D * (D - u) - 1 := fun h1 => by
      nlinarith [sq_nonneg (3 / 5 * D * (D - u) + (2 + mult u * D))]
    rcases le_abs.1 h with hD | hD
    · rw [hu'] at easy disc ⊢
      split_ifs at easy disc ⊢ with h1 h2
      · exact easy (by simp) (mul_nonneg (by linarith) (by linarith))
      · rcases le_total D (11 / 2) with h3 | h3
        · exact disc (by nlinarith)
        · obtain ⟨t, rfl⟩ : ∃ t, u = D - t := ⟨D - u, by ring⟩
          rw [sub_sub_cancel]
          have ht : 2 ≤ t := by linarith
          have hq : 3 / 10 ≤ D * (6 / 5 + -(153 / 100) * t + 3 / 10 * t ^ 2) + 2 * t := by
            rcases le_total 0 (6 / 5 + -(153 / 100) * t + 3 / 10 * t ^ 2) with h4 | h4
            · nlinarith [mul_nonneg (by linarith : 0 ≤ D) h4]
            · have h5 := mul_nonneg_of_nonpos_of_nonpos (by linarith : D - (t + 7 / 2) ≤ 0) h4
              have h6 : 0 ≤ 3 / 10 * t ^ 3 - 48 / 100 * t ^ 2 - 2155 / 1000 * t + 39 / 10 := by
                nlinarith [mul_nonneg (by linarith : 0 ≤ t - 2) (sq_nonneg (t - 9 / 4)), sq_nonneg (t - 9 / 4)]
              nlinarith
          nlinarith [mul_le_mul_of_nonneg_left hq (by linarith : 0 ≤ D)]
      · rcases le_total D (11 / 10) with h3 | h3
        · have h4 : 12 / 5 ≤ u - D := by linarith
          nlinarith [mul_nonneg hD2.le (mul_nonneg (by linarith : 0 ≤ u - D - 12 / 5) (by linarith : 0 ≤ u - D)),
            mul_nonneg (sub_nonneg.2 hsq) (by linarith : 0 ≤ u - D), mul_nonneg (sub_nonneg.2 h3) (by linarith : 0 ≤ u - D)]
        · exact disc (by nlinarith)
    · exact easy (mul_nonneg_of_nonpos_of_nonpos hm (by linarith)) (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))

/-- Second certificate: constants `6/5` and `3/10`. -/
lemma cert_flat {r : ℝ} (hr1 : r ≤ 1) (u e : ℝ) :
    -2 * e * pull (u + e) + r * pull (u + e) ^ 2 ≤ 6 / 5 + oddMult u * e + 3 / 10 * e ^ 2 := by
  have h2 : r * pull (u + e) ^ 2 ≤ pull (u + e) ^ 2 := by nlinarith [sq_nonneg (pull (u + e))]
  unfold oddMult; split_ifs with h
  · linarith [cert_flat_nonneg h e]
  · have := cert_flat_nonneg (by linarith : 0 ≤ -u) (-e)
    rw [← neg_add, pull_neg] at this
    nlinarith

/-! ### The bound -/

variable {J : Type*} [Fintype J] [DecidableEq J] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {m τ2 σ2 : ℝ} {N : J → J → ℝ} {L e : J → Ω → ℝ} {s : Ω → ℝ}

/-- From a pointwise certificate `(α, B, γ)` to the mean loss. `V` is the estimated noise variance of `D = U + f`, `r` the own share of it. -/
lemma integral_cert_le {f U V : Ω → ℝ} {r α γ C : ℝ} {B : ℝ → ℝ} (hr : 0 ≤ r) (hγ : 0 ≤ γ) (mB : Measurable B) (hB : ∀ u, |B u| ≤ C)
    (cert : ∀ u e, -2 * e * pull (u + e) + r * pull (u + e) ^ 2 ≤ α + B u * e + γ * e ^ 2)
    (mU : Measurable U) (mV : Measurable V) (hV : ∀ x, 0 ≤ V x) (iV : Integrable V P) (hf : MemLp f 2 P)
    (h0 : P[f | MeasurableSpace.comap (fun x => (U x, V x)) inferInstance] =ᵐ[P] 0) :
    ∫ x, (f x - r * V x / max ((U x + f x) ^ 2) (V x) * (U x + f x)) ^ 2 ∂P
      ≤ (1 + r * γ) * ∫ x, f x ^ 2 ∂P + r * α * ∫ x, V x ∂P := by
  let k : ℝ × ℝ → ℝ := fun z => r * (√z.2 * B (z.1 / √z.2))
  have mk : Measurable k := by fun_prop
  have mZ : Measurable fun x => (U x, V x) := mU.prodMk mV
  have C0 : 0 ≤ C := (abs_nonneg _).trans (hB 0)
  have ik : Integrable (fun x => k (U x, V x) * f x) P := by
    refine ((iV.add hf.integrable_sq).const_mul (r * C)).mono' ((mk.comp mZ).aestronglyMeasurable.mul hf.aestronglyMeasurable) (.of_forall fun x => ?_)
    simp only [k, Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg hr, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h1 := Real.sq_sqrt (hV x)
    have h2 : √(V x) * |f x| ≤ V x + f x ^ 2 := by
      nlinarith [sq_nonneg (√(V x) - |f x|), sq_abs (f x), sq_nonneg (√(V x)), sq_nonneg (f x)]
    have h3 := mul_le_mul_of_nonneg_left (hB (U x / √(V x))) (mul_nonneg (Real.sqrt_nonneg (V x)) (abs_nonneg (f x)))
    have h4 := mul_le_mul_of_nonneg_left h2 C0
    calc r * (√(V x) * |B (U x / √(V x))|) * |f x| = r * (√(V x) * |f x| * |B (U x / √(V x))|) := by ring
      _ ≤ r * (C * (V x + f x ^ 2)) := mul_le_mul_of_nonneg_left (by linarith) hr
      _ = _ := by ring
  have hk := integral_comp_mul_eq_zero mZ h0 (hf.integrable one_le_two) mk ik
  have hp : ∀ x, (f x - r * V x / max ((U x + f x) ^ 2) (V x) * (U x + f x)) ^ 2
      ≤ (1 + r * γ) * f x ^ 2 + r * α * V x + k (U x, V x) * f x := fun x => by
    rcases (hV x).eq_or_lt with h | h
    · simp only [k, ← h]
      simp; nlinarith [mul_nonneg (mul_nonneg hr hγ) (sq_nonneg (f x))]
    · have hT : 0 < √(V x) := Real.sqrt_pos.2 h
      have hTT := Real.sq_sqrt h.le
      set T := √(V x)
      have c := cert (U x / T) (f x / T)
      have e1 : r * V x / max ((U x + f x) ^ 2) (V x) * (U x + f x) = r * T * pull (U x / T + f x / T) := by
        rw [pull, ← add_div, ← hTT]
        have : max ((U x + f x) ^ 2) (T ^ 2) = T ^ 2 * max (((U x + f x) / T) ^ 2) 1 := by
          rw [mul_max_of_nonneg _ _ (sq_nonneg T), mul_one, div_pow]; field_simp
        rw [this]
        have : 0 < max (((U x + f x) / T) ^ 2) 1 := lt_max_of_lt_right one_pos
        field_simp
      rw [e1]
      simp only [k]
      set q := pull (U x / T + f x / T)
      set b := B (U x / T)
      have c2 := mul_le_mul_of_nonneg_left c (mul_nonneg hr (sq_nonneg T))
      have e2 : r * T ^ 2 * (-2 * (f x / T) * q + r * q ^ 2) = -2 * f x * (r * T * q) + (r * T * q) ^ 2 := by field_simp
      have e3 : r * T ^ 2 * (α + b * (f x / T) + γ * (f x / T) ^ 2) = r * α * T ^ 2 + r * (T * b) * f x + r * γ * f x ^ 2 := by field_simp
      rw [e2, e3, hTT] at c2
      linarith
  have i1 := hf.integrable_sq.const_mul (1 + r * γ)
  have i2 := iV.const_mul (r * α)
  refine (integral_mono_of_nonneg (.of_forall fun x => sq_nonneg _) ((i1.add i2).add ik) (.of_forall hp)).trans (le_of_eq ?_)
  rw [integral_add' (i1.add i2) ik, integral_add' i1 i2, integral_const_mul, integral_const_mul, hk, add_zero]

/-- **Two cohorts, claims unbiased given everything else: Bühlmann–Straub with its own random `τ̂²` has less than `5/2` times own experience's error,
however skewed or heavy-tailed the claims.** Own noise `e i = g + f`: `g` a shock that cohort `k` shares (`0` for independent cohorts), `f` the
cohort's own part. `hf`: given the difference without `f`, and `s`, the own part has mean zero; `hg`: given the difference between the cohorts, in which a shared shock
cancels, and `s`, the shock has mean zero. The bound is `min(1 + 3r, 2.2 + 0.3r)·v₁` with `r = w₂/(w₁ + w₂) < 1`. -/
theorem two_fitted_le_unbiased {i k : J} {w : J → ℝ} (H : World P m τ2 N L e) (hik : i ≠ k) (hU : (univ : Finset J) = {i, k}) (hw : ∀ j, 0 < w j)
    (ha : N i i = σ2 / w i) (ms : Measurable s) (hs : ∀ x, 0 ≤ s x) (is : Integrable s P) (hsσ : ∫ x, s x ∂P ≤ σ2)
    {g f : Ω → ℝ} (hgf : ∀ x, e i x = g x + f x) (mg : Measurable g) (g2 : MemLp g 2 P) (hort : ∫ x, g x * f x ∂P = 0)
    (hg : P[g | MeasurableSpace.comap (fun x => (L i x + e i x - (L k x + e k x), s x)) inferInstance] =ᵐ[P] 0)
    (hf : P[f | MeasurableSpace.comap (fun x => (L i x + g x - (L k x + e k x), s x)) inferInstance] =ᵐ[P] 0) :
    ∫ x, (fitted w (s x) (fun j => L j x + e j x) i - L i x) ^ 2 ∂P
      ≤ min (1 + 3 * (w k / (w i + w k))) (11 / 5 + 3 / 10 * (w k / (w i + w k))) * (σ2 / w i) := by
  have hi := hw i
  have hk := hw k
  have mL := H.measL
  have me := H.mease
  set r := w k / (w i + w k) with hr
  have r0 : 0 ≤ r := by positivity
  have r1 : r ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have ef : f = fun x => e i x - g x := by funext x; rw [hgf]; ring
  have f2 : MemLp f 2 P := ef ▸ (H.meme i).sub g2
  set c := 1 / w i + 1 / w k with hc
  have c0 : 0 < c := by positivity
  let U : Ω → ℝ := fun x => L i x + g x - (L k x + e k x)
  let D : Ω → ℝ := fun x => L i x + e i x - (L k x + e k x)
  have mU : Measurable U := by fun_prop
  have mD : Measurable D := by fun_prop
  have hUD : ∀ x, U x + f x = D x := fun x => by simp only [U, D, hgf]; ring
  let V : Ω → ℝ := fun x => s x * c
  have mV : Measurable V := ms.mul_const c
  have V0 : ∀ x, 0 ≤ V x := fun x => mul_nonneg (hs x) c0.le
  have iV : Integrable V P := is.mul_const c
  have hcomap : MeasurableSpace.comap (fun x => (U x, V x)) inferInstance ≤ MeasurableSpace.comap (fun x => (U x, s x)) inferInstance := by
    have h : (fun x => (U x, V x)) = (fun z : ℝ × ℝ => (z.1, z.2 * c)) ∘ fun x => (U x, s x) := rfl
    rw [h, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (Measurable.comap_le (by fun_prop))
  have hf' : P[f | MeasurableSpace.comap (fun x => (U x, V x)) inferInstance] =ᵐ[P] 0 := by
    refine (condExp_condExp_of_le hcomap (mU.prodMk ms).comap_le).symm.trans ?_
    exact (condExp_congr_ae hf).trans (by rw [condExp_zero])
  -- the shared shock does not meet the fit
  let ψ : Ω → ℝ := fun x => r * V x / max (D x ^ 2) (V x) * D x
  have D2 : MemLp D 2 P := (((H.memL i).add (H.meme i)).sub ((H.memL k).add (H.meme k)))
  have mψ : Measurable ψ := by fun_prop
  have bψ : ∀ x, |ψ x| ≤ r * |D x| := fun x => by
    simp only [ψ, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rcases (V0 x).eq_or_lt with h | h
    · simp [← h, r0]
    · have h1 : 0 < max (D x ^ 2) (V x) := lt_max_of_lt_right h
      rw [abs_of_nonneg (by positivity), div_le_iff₀ h1]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) r0
  have ψ2 : MemLp ψ 2 P := (D2.const_mul r).mono mψ.aestronglyMeasurable (.of_forall fun x => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul r, abs_of_nonneg r0]; exact bψ x)
  have hgψ : ∫ x, g x * ψ x ∂P = 0 := by
    have h := integral_comp_mul_eq_zero (h := fun z : ℝ × ℝ => r * (z.2 * c) / max (z.1 ^ 2) (z.2 * c) * z.1) (mD.prodMk ms) hg
      (g2.integrable one_le_two) (by fun_prop) (ψ2.integrable_mul g2)
    rw [← h]; exact integral_congr_ae (.of_forall fun x => mul_comm _ _)
  have e2 : ∀ x, (fitted w (s x) (fun j => L j x + e j x) i - L i x) ^ 2
      = g x ^ 2 + 2 * (g x * f x) - 2 * (g x * ψ x) + (f x - ψ x) ^ 2 := fun x => by
    rw [fitted_two hik hU hw (hs x)]
    have f1 : s x / w i = r * V x := by simp only [hr, V, hc]; field_simp; ring
    have f3 : s x / w i + s x / w k = V x := by simp only [V, hc]; ring
    rw [f3, f1]
    change (L i x + e i x - ψ x - L i x) ^ 2 = _
    rw [hgf]; ring
  have j1 := g2.integrable_sq
  have j2 : Integrable (fun x => 2 * (g x * f x)) P := (g2.integrable_mul f2).const_mul 2
  have j3 : Integrable (fun x => 2 * (g x * ψ x)) P := (g2.integrable_mul ψ2).const_mul 2
  have j4 : Integrable (fun x => (f x - ψ x) ^ 2) P := (f2.sub ψ2).integrable_sq
  have j12 : Integrable (fun x => g x ^ 2 + 2 * (g x * f x)) P := j1.add j2
  have j123 : Integrable (fun x => g x ^ 2 + 2 * (g x * f x) - 2 * (g x * ψ x)) P := j12.sub j3
  have hO : ∫ x, g x ^ 2 ∂P + ∫ x, f x ^ 2 ∂P = σ2 / w i := by
    have h1 : ∫ x, e i x ^ 2 ∂P = σ2 / w i := by simp only [sq]; rw [H.cove, ha]
    have h2 : ∀ x, e i x ^ 2 = g x ^ 2 + 2 * (g x * f x) + f x ^ 2 := fun x => by rw [hgf]; ring
    simp only [h2] at h1
    rw [integral_add j12 f2.integrable_sq, integral_add j1 j2, integral_const_mul, hort] at h1
    linarith
  have main : ∀ {α γ C : ℝ} {B : ℝ → ℝ}, 0 ≤ α → 0 ≤ γ → Measurable B → (∀ u, |B u| ≤ C) →
      (∀ u e, -2 * e * pull (u + e) + r * pull (u + e) ^ 2 ≤ α + B u * e + γ * e ^ 2) →
      ∫ x, (fitted w (s x) (fun j => L j x + e j x) i - L i x) ^ 2 ∂P ≤ (1 + α + γ * r) * (σ2 / w i) := by
    intro α γ C B α0 γ0 mB hB cert
    have key := integral_cert_le (P := P) r0 γ0 mB hB cert mU mV V0 iV f2 hf'
    simp only [hUD] at key
    simp only [e2]
    rw [integral_add j123 j4, integral_sub j12 j3, integral_add j1 j2, integral_const_mul, integral_const_mul, hort, hgψ]
    have hVσ : r * α * ∫ x, V x ∂P ≤ α * (σ2 / w i) := by
      have h1 : ∫ x, V x ∂P = (∫ x, s x ∂P) * c := integral_mul_const _ _
      have h2 : r * c = 1 / w i := by simp only [hr, hc]; field_simp; ring
      calc r * α * ∫ x, V x ∂P = α * (r * c) * ∫ x, s x ∂P := by rw [h1]; ring
        _ ≤ α * (r * c) * σ2 := mul_le_mul_of_nonneg_left hsσ (by positivity)
        _ = _ := by rw [h2]; ring
    have hg0 : 0 ≤ ∫ x, g x ^ 2 ∂P := integral_nonneg fun x => sq_nonneg _
    change _ + ∫ x, (f x - ψ x) ^ 2 ∂P ≤ _
    change ∫ x, (f x - ψ x) ^ 2 ∂P ≤ _ at key
    have h3 := mul_nonneg (mul_nonneg r0 γ0) hg0
    have h4 := congrArg (fun z => r * γ * z) hO
    simp only [mul_add] at h4
    linarith
  have hσ : 0 ≤ σ2 / w i := hO ▸ add_nonneg (integral_nonneg fun x => sq_nonneg _) (integral_nonneg fun x => sq_nonneg _)
  rw [min_mul_of_nonneg _ _ hσ]
  refine le_min ?_ ?_
  · refine (main r0 zero_le_two (measurable_pull.const_mul (-2)) (C := 2) (fun u => ?_) (cert_slope r0)).trans (le_of_eq (by ring))
    rw [abs_mul]; have := abs_pull_le u; norm_num; linarith
  · exact (main (by norm_num) (by norm_num) measurable_oddMult abs_oddMult_le (cert_flat r1)).trans (le_of_eq (by ring))

/-- **Independent own noise: less than `5/2` times own experience's error, for any claims law with a variance.** The noise of cohort `i` is independent of the
levels, the other cohort's noise and the noise estimate, together. -/
theorem two_fitted_lt_indep {i k : J} {w : J → ℝ} (H : World P m τ2 N L e) (hik : i ≠ k) (hU : (univ : Finset J) = {i, k}) (hw : ∀ j, 0 < w j)
    (hσ : 0 < σ2) (ha : N i i = σ2 / w i) (ms : Measurable s) (hs : ∀ x, 0 ≤ s x) (is : Integrable s P) (hsσ : ∫ x, s x ∂P ≤ σ2)
    (hind : IndepFun (e i) (fun x => (L i x, L k x, e k x, s x)) P) :
    ∫ x, (fitted w (s x) (fun j => L j x + e j x) i - L i x) ^ 2 ∂P < 5 / 2 * (σ2 / w i) := by
  have mL := H.measL
  have me := H.mease
  have h1 : IndepFun (e i) (fun x => (L i x + 0 - (L k x + e k x), s x)) P :=
    hind.comp (φ := id) (ψ := fun z : ℝ × ℝ × ℝ × ℝ => (z.1 + 0 - (z.2.1 + z.2.2.1), z.2.2.2)) measurable_id (by fun_prop)
  have h2 := condExp_indep_eq (me i).comap_le (Measurable.comap_le (by fun_prop)) (comap_measurable (e i)).stronglyMeasurable h1
  have b := two_fitted_le_unbiased H hik hU hw ha ms hs is hsσ (g := fun _ => 0) (f := e i) (fun x => (zero_add _).symm) measurable_const
    (memLp_const 0) (by simp) (.of_forall fun x => by simp [← Pi.zero_def, condExp_zero])
    (h2.trans (.of_forall fun x => by simp [H.meane i]))
  refine b.trans_lt (mul_lt_mul_of_pos_right ((min_le_right _ _).trans_lt ?_) (div_pos hσ (hw i)))
  have : w k / (w i + w k) < 1 := (div_lt_one (add_pos (hw i) (hw k))).2 (by linarith [hw i])
  linarith

end Credibility.FittedBest
