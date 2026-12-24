import Credibility.Selection.OwnYears
/-!
# Choosing `k` by the score with each cohort's own noise estimate (Finding 175)

Finding 167 needs one noise variance per unit of volume. With unequal ones a pooled estimate can cost a fixed share of the total noise. If the score uses each cohort's **own**
estimate instead, the price is of order `√(V·vₘ)`, `V` the total noise and `vₘ` the largest cohort's (`integral_loss_own_le`, `integral_ownScore_le`): order `√J` again when no cohort dominates.
The reason: cohort `j`'s error in the score is then `eⱼ² − sⱼ`, independent of the other cohorts'. If `sⱼ` is the usual estimate from `n` independent years of equal volume, that is a sum over
pairs of different years, and its variance is at most `2n/(n − 1)·vⱼ²` for **every** claims law with a variance (`years_sq`, `OwnYears.lean`): no kurtosis in the term that grows with the portfolio.
-/

open Finset MeasureTheory ProbabilityTheory

open Credibility.SpreadPrice (wAvg)

namespace Credibility.KPrice

variable {J q : Type*} [Fintype J] [Fintype q] [DecidableEq q] {u : q → J → ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {e : J → Ω → ℝ}

omit [IsProbabilityMeasure P] in
/-- Independent terms with mean zero: the mean square of the sum is the sum of the mean squares. -/
lemma integral_sum_sq [IsProbabilityMeasure P] {Y : J → Ω → ℝ} (hi : iIndepFun Y P) (h2 : ∀ j, MemLp (Y j) 2 P) (h0 : ∀ j, ∫ ω, Y j ω ∂P = 0) :
    ∫ ω, (∑ j, Y j ω) ^ 2 ∂P = ∑ j, ∫ ω, Y j ω ^ 2 ∂P := by
  have k : ∀ ω, (∑ j, Y j ω) ^ 2 = ∑ j, (∑ i, 1 * Y i ω) * Y j ω := fun ω => by simp only [one_mul]; rw [← mul_sum, sq]
  have L : MemLp (fun ω => ∑ i, 1 * Y i ω) 2 P := memLp_finsetSum univ fun i _ => (h2 i).const_mul _
  simp only [k]
  rw [integral_finsetSum _ fun j _ => integrable_mul₂ L (h2 j)]
  exact sum_congr rfl fun j _ => by rw [integral_lin_mul_own hi h2 h0 (fun _ => rfl) j fun _ => 1, one_mul]

/-- **The price of choosing `k` by the score with own noise estimates**, own-noise units. Independent cohorts; `e j` has mean zero and variance `v j ≤ vm`; `s j ≥ 0` is cohort `j`'s own unbiased
estimate of `v j`, in any dependence on `e j`. `κ` bounds the variance of `e² − s`, `κ₁` that of `e²` and `κ₂` that of `s`, each in units of `v²`. -/
theorem integral_loss_own_le {v : J → ℝ} {vm κ κ₁ κ₂ : ℝ} (hu : ∀ k l, ∑ j, u k j * u l j = if k = l then 1 else 0) {w : J → ℝ} (hw : ∀ j, 0 < w j) (a : J → ℝ)
    (hv : ∀ j, 0 ≤ v j) (hvm : ∀ j, v j ≤ vm) (hV : 0 < ∑ j, v j) (hκ : 0 ≤ κ) (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂) {s : J → Ω → ℝ}
    (hi : iIndepFun (fun j ω => (e j ω, s j ω)) P) (h4 : ∀ j, MemLp (e j) 4 P) (m0 : ∀ j, ∫ ω, e j ω ∂P = 0) (m2 : ∀ j, ∫ ω, e j ω ^ 2 ∂P = v j)
    (hs : ∀ j, MemLp (s j) 2 P) (s0 : ∀ j ω, 0 ≤ s j ω) (sm : ∀ j, ∫ ω, s j ω ∂P = v j)
    (m4 : ∀ j, ∫ ω, (e j ω ^ 2 - s j ω) ^ 2 ∂P ≤ κ * v j ^ 2) (m4e : ∀ j, ∫ ω, (e j ω ^ 2 - v j) ^ 2 ∂P ≤ κ₁ * v j ^ 2)
    (m4s : ∀ j, ∫ ω, (s j ω - v j) ^ 2 ∂P ≤ κ₂ * v j ^ 2) {ph : Ω → ℝ} (hph : ∀ ω, 0 ≤ ph ω ∧ ph ω ≤ 1)
    (hbest : ∀ ω p, 0 ≤ p → p ≤ 1 →
      score w (fun j => ∑ k, u k j ^ 2) (fun j => a j + rest u (fun i => e i ω) j) (fun j => s j ω) (ph ω)
        ≤ score w (fun j => ∑ k, u k j ^ 2) (fun j => a j + rest u (fun i => e i ω) j) (fun j => s j ω) p)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫ ω, loss w (fun j => e j ω) (fun j => a j + rest u (fun i => e i ω) j) (ph ω) ∂P
      ≤ ∫ ω, loss w (fun j => e j ω) (fun j => a j + rest u (fun i => e i ω) j) p ∂P
        + 2 * √(72 + 8 * κ) * √(vm * ∑ j, v j) + (6 * Fintype.card q + 29 * (κ₁ + κ₂)) * vm := by
  set V := ∑ j, v j with hVd
  have hm : 0 ≤ vm := by
    obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero hV.ne'
    exact (hv j).trans (hvm j)
  have h2 : ∀ j, MemLp (e j) 2 P := fun j => (h4 j).mono_exponent (by norm_num)
  have hq : ∀ j, MemLp (fun ω => e j ω ^ 2) 2 P := fun j => by
    have := ENNReal.holderTriple_four_four_two
    have := (h4 j).mul (h4 j) (p := 4) (q := 4) (r := 2)
    exact (memLp_congr_ae (.of_forall fun x => by simp [pow_two])).1 this
  have sumsq : ∀ (Y : J → Ω → ℝ) (c : ℝ), iIndepFun Y P → 0 ≤ c → (∀ j, MemLp (Y j) 2 P) → (∀ j, ∫ ω, Y j ω ∂P = v j) → (∀ j, ∫ ω, (Y j ω - v j) ^ 2 ∂P ≤ c * v j ^ 2) →
      MemLp (fun ω => ∑ j, Y j ω - V) 2 P ∧ ∫ ω, (∑ j, Y j ω - V) ^ 2 ∂P ≤ c * (vm * V) := fun Y c hY c0 hY2 hYm hYv => by
    have e1 : ∀ ω, ∑ j, Y j ω - V = ∑ j, (Y j ω - v j) := fun ω => by rw [sum_sub_distrib]
    have l : ∀ j, MemLp (fun ω => Y j ω - v j) 2 P := fun j => (hY2 j).sub (memLp_const _)
    simp only [e1]
    refine ⟨memLp_finsetSum univ fun j _ => l j, ?_⟩
    rw [integral_sum_sq (Y := fun j ω => Y j ω - v j) (hY.comp (fun j y => y - v j) fun j => by fun_prop) l fun j => by
      rw [integral_sub ((hY2 j).integrable one_le_two) (integrable_const _), hYm]; simp]
    refine (sum_le_sum fun j _ => hYv j).trans ?_
    rw [hVd, mul_sum, mul_sum]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (by nlinarith [hv j, hvm j]) c0
  obtain ⟨S1, S2⟩ := sumsq s κ₂ (hi.comp (fun _ y => y.2) fun j => by fun_prop) hκ₂ hs sm m4s
  obtain ⟨X1, X2⟩ := sumsq (fun j ω => e j ω ^ 2) κ₁ (hi.comp (fun _ y => y.1 ^ 2) fun j => by fun_prop) hκ₁ hq m2 m4e
  have h01 : ∀ j, 0 ≤ 1 - ∑ k, u k j ^ 2 ∧ 1 - ∑ k, u k j ^ 2 ≤ 1 := fun j =>
    ⟨by linarith [lev_le_one hu j], by linarith [sum_nonneg fun k (_ : k ∈ univ) => sq_nonneg (u k j)]⟩
  have iDj : ∀ j, Integrable (fun ω => shrink w p j * (1 - ∑ k, u k j ^ 2) * (s j ω - v j)) P := fun j =>
    (((hs j).integrable one_le_two).sub (integrable_const _)).const_mul _
  have iD : Integrable (fun ω => -2 * ∑ j, shrink w p j * (1 - ∑ k, u k j ^ 2) * (s j ω - v j)) P := (integrable_finsetSum _ fun j _ => iDj j).const_mul _
  have D0 : ∫ ω, -2 * ∑ j, shrink w p j * (1 - ∑ k, u k j ^ 2) * (s j ω - v j) ∂P = 0 := by
    rw [integral_const_mul, integral_finsetSum _ fun j _ => iDj j]
    have : ∀ j, ∫ ω, shrink w p j * (1 - ∑ k, u k j ^ 2) * (s j ω - v j) ∂P = 0 := fun j => by
      rw [integral_const_mul, integral_sub ((hs j).integrable one_le_two) (integrable_const _), sm]; simp
    simp [this]
  have i1 := S1.integrable_sq.div_const V
  have i2 := X1.integrable_sq.div_const V
  have key := integral_loss_le_gen (t := s) hu hw a hv hvm hm hκ hi h2 m0 m2 (fun j => (hq j).sub (hs j)) sm m4 s0 hph hbest hp0 hp1
    (D := fun ω => -2 * ∑ j, shrink w p j * (1 - ∑ k, u k j ^ 2) * (s j ω - v j))
    (ρ := fun ω => 29 * ((∑ j, s j ω - V) ^ 2 / V + (∑ j, e j ω ^ 2 - V) ^ 2 / V)) iD ((integrable_add₂ i1 i2).const_mul 29) (fun ω c c0 c1 => ?_)
    (fun ω => by positivity) fun ω hc => ?_
  · refine key.trans ?_
    rw [D0, integral_const_mul, integral_add i1 i2, integral_div, integral_div]
    have f1 : (∫ ω, (∑ j, s j ω - V) ^ 2 ∂P) / V ≤ κ₂ * vm := by rw [div_le_iff₀ hV]; linarith
    have f2 : (∫ ω, (∑ j, e j ω ^ 2 - V) ^ 2 ∂P) / V ≤ κ₁ * vm := by rw [div_le_iff₀ hV]; linarith
    linarith
  · refine le_of_eq ?_
    simp only [sub_self, mul_zero, zero_sub, sum_neg_distrib]; ring
  · have k1 : ∑ j, shrink w p j * (1 - ∑ k, u k j ^ 2) * (s j ω - v j) ≤ ∑ j, s j ω := by
      refine sum_le_sum fun j _ => ?_
      have a0 := mul_nonneg (shrink_nonneg hw hp0 hp1 j) (h01 j).1
      have a1 := (mul_le_of_le_one_left (h01 j).1 (shrink_le_one hw hp0 hp1 j)).trans (h01 j).2
      nlinarith [mul_nonneg a0 (hv j), mul_le_of_le_one_left (s0 j ω) a1]
    set X := ∑ j, e j ω ^ 2
    set S := ∑ j, s j ω
    set α := X / V - 1 with hα
    set β := S / V - 1 with hβ
    have eX : X = V * (1 + α) := by rw [hα]; field_simp; ring
    have es : S = V * (1 + β) := by rw [hβ]; field_simp; ring
    have E7 : 1 < α + β := by
      rw [eX, es] at hc
      have : V * 9 < V * (6 + 3 * α + 3 * β) := by nlinarith
      linarith [lt_of_mul_lt_mul_left this hV.le]
    have E8 : 10 + 2 * α + 6 * β ≤ 29 * (α ^ 2 + β ^ 2) := by nlinarith [sq_nonneg (α - β + 2 / 29), sq_nonneg (α + β - 1)]
    have E9 : 29 * ((S - V) ^ 2 / V + (X - V) ^ 2 / V) = V * (29 * (α ^ 2 + β ^ 2)) := by
      rw [eX, es]; field_simp; ring
    rw [E9]
    have := mul_le_mul_of_nonneg_left E8 hV.le
    rw [es] at k1
    rw [eX, es]
    linarith

/-- The unbiased score with own noise estimates: what the actuary computes for each `k`. -/
noncomputable def ownScore (w y s : J → ℝ) (p : ℝ) : ℝ :=
  ∑ j, w j * (rateP w y (wAvg w y) p j - y j) ^ 2 - 2 * ∑ j, shrink w p j * (s j * (1 - w j / ∑ i, w i))

/-- The score in own-noise units, with the volume-weighted average as fitted reference, is the one the actuary computes. -/
lemma score_volCol [Nonempty J] {w : J → ℝ} (hw : ∀ j, 0 < w j) (μ ε s : J → ℝ) (p : ℝ) :
    score w (fun j => ∑ k, volCol w k j ^ 2) (fun j => √(w j) * (μ j - wAvg w μ) + rest (volCol w) (fun i => √(w i) * ε i) j) s p = ownScore w (fun j => μ j + ε j) s p := by
  simp only [score, ownScore, volCol_rest hw, volCol_sq hw, rateP]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  nth_rewrite 2 [← Real.sq_sqrt (hw j).le]; ring

/-- The loss in own-noise units is the volume-weighted squared error of the rates. -/
lemma loss_volCol [Nonempty J] {w : J → ℝ} (hw : ∀ j, 0 < w j) (μ ε : J → ℝ) (p : ℝ) :
    loss w (fun j => √(w j) * ε j) (fun j => √(w j) * (μ j - wAvg w μ) + rest (volCol w) (fun i => √(w i) * ε i) j) p
      = ∑ j, w j * (rateP w (fun j => μ j + ε j) (wAvg w fun j => μ j + ε j) p j - μ j) ^ 2 := by
  simp only [loss, volCol_rest hw, rateP]
  refine sum_congr rfl fun j _ => ?_
  nth_rewrite 3 [← Real.sq_sqrt (hw j).le]; ring

/-- **The same in volumes and levels**, with the volume-weighted average of the same data: cohort `j`'s own mean has variance `v j/w j`, its own `v j`, and `s j` estimates that `v j`. -/
theorem integral_ownScore_le {w μ v : J → ℝ} {vm κ κ₁ κ₂ : ℝ} (hw : ∀ j, 0 < w j) (hv : ∀ j, 0 ≤ v j) (hvm : ∀ j, v j ≤ vm) (hV : 0 < ∑ j, v j)
    (hκ : 0 ≤ κ) (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂) {ε s : J → Ω → ℝ} (hi : iIndepFun (fun j ω => (ε j ω, s j ω)) P) (h4 : ∀ j, MemLp (ε j) 4 P)
    (m0 : ∀ j, ∫ ω, ε j ω ∂P = 0) (m2 : ∀ j, ∫ ω, ε j ω ^ 2 ∂P = v j / w j) (hs : ∀ j, MemLp (s j) 2 P) (s0 : ∀ j ω, 0 ≤ s j ω) (sm : ∀ j, ∫ ω, s j ω ∂P = v j)
    (m4 : ∀ j, ∫ ω, (w j * ε j ω ^ 2 - s j ω) ^ 2 ∂P ≤ κ * v j ^ 2) (m4e : ∀ j, ∫ ω, (w j * ε j ω ^ 2 - v j) ^ 2 ∂P ≤ κ₁ * v j ^ 2)
    (m4s : ∀ j, ∫ ω, (s j ω - v j) ^ 2 ∂P ≤ κ₂ * v j ^ 2) {ph : Ω → ℝ} (hph : ∀ ω, 0 ≤ ph ω ∧ ph ω ≤ 1)
    (hbest : ∀ ω p, 0 ≤ p → p ≤ 1 → ownScore w (fun j => μ j + ε j ω) (fun j => s j ω) (ph ω) ≤ ownScore w (fun j => μ j + ε j ω) (fun j => s j ω) p)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫ ω, ∑ j, w j * (rateP w (fun j => μ j + ε j ω) (wAvg w fun j => μ j + ε j ω) (ph ω) j - μ j) ^ 2 ∂P
      ≤ ∫ ω, ∑ j, w j * (rateP w (fun j => μ j + ε j ω) (wAvg w fun j => μ j + ε j ω) p j - μ j) ^ 2 ∂P
        + 2 * √(72 + 8 * κ) * √(vm * ∑ j, v j) + (6 + 29 * (κ₁ + κ₂)) * vm := by
  have ne : Nonempty J := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hV
  have sq' : ∀ j, √(w j) ^ 2 = w j := fun j => Real.sq_sqrt (hw j).le
  have key := integral_loss_own_le (u := volCol w) (e := fun j ω => √(w j) * ε j ω) (s := s) (ph := ph) (p := p) (volCol_orth hw) hw
    (fun j => √(w j) * (μ j - wAvg w μ)) hv hvm hV hκ hκ₁ hκ₂ (hi.comp (fun j y => (√(w j) * y.1, y.2)) fun j => by fun_prop)
    (fun j => (h4 j).const_mul _) (fun j => by rw [integral_const_mul, m0, mul_zero])
    (fun j => by simp only [mul_pow, sq']; rw [integral_const_mul, m2, mul_div_cancel₀ _ (hw j).ne']) hs s0 sm
    (fun j => by simpa only [mul_pow, sq'] using m4 j) (fun j => by simpa only [mul_pow, sq'] using m4e j) m4s hph
    (fun ω p h h' => by rw [score_volCol hw, score_volCol hw]; exact hbest ω p h h') hp0 hp1
  simpa only [loss_volCol hw, Fintype.card_unit, Nat.cast_one, mul_one] using key

/-- **From the claims history**: cohorts independent of each other, each with the same number `n ≥ 2` of independent years `x j t` of equal volume `w j/n`; own noise estimate from the spread of the years.
The leading term's `κ` is `2n/(n − 1)` for every claims law; `κ₁` and `κ₂` still depend on it. -/
theorem integral_ownScore_years_le {T : Type*} [Fintype T] (hT : 1 < Fintype.card T) {w μ v : J → ℝ} {vm κ₁ κ₂ : ℝ} (hw : ∀ j, 0 < w j) {x : J → T → Ω → ℝ} {τ : J → T → ℝ}
    (hv : ∀ j, v j = w j * ((∑ t, τ j t) / Fintype.card T ^ 2)) (v0 : ∀ j, 0 ≤ v j) (hvm : ∀ j, v j ≤ vm) (hV : 0 < ∑ j, v j) (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂)
    (hJ : iIndepFun (fun j ω t => x j t ω) P) (hi : ∀ j, iIndepFun (x j) P) (h4 : ∀ j t, MemLp (x j t) 4 P) (m0 : ∀ j t, ∫ ω, x j t ω ∂P = 0)
    (m2 : ∀ j t, ∫ ω, x j t ω ^ 2 ∂P = τ j t)
    (m4e : ∀ j, ∫ ω, (w j * ((∑ t, x j t ω) / Fintype.card T) ^ 2 - v j) ^ 2 ∂P ≤ κ₁ * v j ^ 2)
    (m4s : ∀ j, ∫ ω, (w j * yearVar (fun t => x j t ω) - v j) ^ 2 ∂P ≤ κ₂ * v j ^ 2) {ph : Ω → ℝ} (hph : ∀ ω, 0 ≤ ph ω ∧ ph ω ≤ 1)
    (hbest : ∀ ω p, 0 ≤ p → p ≤ 1 →
      ownScore w (fun j => μ j + (∑ t, x j t ω) / Fintype.card T) (fun j => w j * yearVar fun t => μ j + x j t ω) (ph ω)
        ≤ ownScore w (fun j => μ j + (∑ t, x j t ω) / Fintype.card T) (fun j => w j * yearVar fun t => μ j + x j t ω) p)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫ ω, ∑ j, w j * (rateP w (fun j => μ j + (∑ t, x j t ω) / Fintype.card T) (wAvg w fun j => μ j + (∑ t, x j t ω) / Fintype.card T) (ph ω) j - μ j) ^ 2 ∂P
      ≤ ∫ ω, ∑ j, w j * (rateP w (fun j => μ j + (∑ t, x j t ω) / Fintype.card T) (wAvg w fun j => μ j + (∑ t, x j t ω) / Fintype.card T) p j - μ j) ^ 2 ∂P
        + 2 * √(72 + 8 * (2 * Fintype.card T / (Fintype.card T - 1))) * √(vm * ∑ j, v j) + (6 + 29 * (κ₁ + κ₂)) * vm := by
  have n1 : (1 : ℝ) < Fintype.card T := by exact_mod_cast hT
  have Y := fun j => years_sq hT (hi j) (fun t => (h4 j t).mono_exponent (by norm_num)) (m0 j) (m2 j)
  have he : ∀ j, MemLp (fun ω => (∑ t, x j t ω) / Fintype.card T) 4 P := fun j => by
    simpa only [div_eq_mul_inv, mul_comm _ (_ : ℝ)⁻¹] using (memLp_finsetSum univ fun t _ => h4 j t).const_mul (Fintype.card T : ℝ)⁻¹
  have hq : ∀ j, MemLp (fun ω => ((∑ t, x j t ω) / Fintype.card T) ^ 2) 2 P := fun j => by
    have := ENNReal.holderTriple_four_four_two
    have := (he j).mul (he j) (p := 4) (q := 4) (r := 2)
    exact (memLp_congr_ae (.of_forall fun x => by simp [pow_two])).1 this
  have hs : ∀ j, MemLp (fun ω => w j * yearVar fun t => x j t ω) 2 P := fun j => by
    refine MemLp.const_mul ((memLp_congr_ae (.of_forall fun ω => ?_)).1 ((hq j).sub (Y j).1)) _
    simp only [Pi.sub_apply]; ring
  simp only [yearVar_add _ hT] at hbest
  refine integral_ownScore_le (ε := fun j ω => (∑ t, x j t ω) / Fintype.card T) (s := fun j ω => w j * yearVar fun t => x j t ω) hw v0 hvm hV (by have := sub_pos.2 n1; positivity) hκ₁ hκ₂
    (hJ.comp (fun j y => ((∑ t, y t) / Fintype.card T, w j * yearVar y)) fun j => by unfold yearVar; fun_prop) he (fun j => ?_) (fun j => ?_) hs
    (fun j ω => mul_nonneg (hw j).le (yearVar_nonneg _ hT)) (fun j => ?_) (fun j => ?_) m4e m4s hph hbest hp0 hp1
  · rw [integral_div, integral_finsetSum _ fun t _ => (h4 j t).integrable (by norm_num)]; simp [m0]
  · rw [(Y j).2.1, hv, mul_div_cancel_left₀ _ (hw j).ne']
  · rw [integral_const_mul, (Y j).2.2.1, hv]
  · have : ∀ ω, (w j * ((∑ t, x j t ω) / Fintype.card T) ^ 2 - w j * yearVar fun t => x j t ω) ^ 2
        = w j ^ 2 * (((∑ t, x j t ω) / Fintype.card T) ^ 2 - yearVar fun t => x j t ω) ^ 2 := fun ω => by ring
    simp only [this]
    rw [integral_const_mul, hv, mul_pow, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (Y j).2.2.2 (sq_nonneg _)

end Credibility.KPrice
