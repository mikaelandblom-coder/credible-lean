import Mathlib
/-!
# Full credibility at `8κ`, and the geometric mean of a range for `κ` [E]

One cohort with known mean, own mean `Ȳ` of volume `w`, `κ = σ²/τ²` (book, `prop:sqrt` and
`cor:geo`). The *relative loss* of the factor `z` is what `zȲ + (1 - z)μ` loses against the best
factor, as a share of the best error; it depends on `x = w/κ` and `z` only (`relLoss_eq`).

* The square-root rule `z = min(1, √(w/F))`, `R = F/κ`: the largest loss over all volumes is
  `max(1/R, (R/4 - 1)²/R)` (`isGreatest_relLoss_sqrtRule`), smallest exactly at `R = 8`, where it is
  `1/8` (`one_eighth_le_sqrtRule_worst`, `sqrtRule_worst_eq_iff`).
* `κ` only known to lie in `[κ₁, κ₂]`, factor `w/(w + κ')`: the largest loss is `h(M)` with
  `h(f) = (f - 1)²/(4f)` and `M = max(κ'/κ₁, κ₂/κ')` (`isGreatest_relLoss_range`), smallest for
  `κ' = √(κ₁κ₂)` and no other (`kappaLoss_sqrt_le`, `kappaLoss_eq_sqrt_iff`).

Known or a short step from the known: Mahler (1986) has the losses of the square-root rule.
-/

namespace Credibility

/-- The relative loss of the factor `z` at `x = w/κ`: `MSE(z)/MSE(z*) - 1` with `τ² = 1`. -/
noncomputable def relLoss (x z : ℝ) : ℝ := (z ^ 2 / x + (1 - z) ^ 2) * (x + 1) - 1

/-- `relLoss` is the relative loss: noise variance `τ²κ/w`, best error `τ²κ/(w + κ)`. -/
lemma relLoss_eq {τ2 κ w : ℝ} (hτ : τ2 ≠ 0) (hκ : 0 < κ) (hw : 0 < w) (z : ℝ) :
    (z ^ 2 * (τ2 * κ / w) + (1 - z) ^ 2 * τ2) / (τ2 * κ / (w + κ)) - 1
      = relLoss (w / κ) z := by
  have := hκ.ne'
  have := hw.ne'
  have : w + κ ≠ 0 := (add_pos hw hκ).ne'
  unfold relLoss
  field_simp

/-- The square-root rule's factor at `x = w/κ` with `R = F/κ`: `min(1, √(w/F))`. -/
noncomputable def sqrtRule (R x : ℝ) : ℝ := min 1 √(x / R)

/-- The largest loss of the square-root rule over all volumes. -/
noncomputable def sqrtRuleWorst (R : ℝ) : ℝ := max (1 / R) ((R / 4 - 1) ^ 2 / R)

lemma relLoss_sqrtRule_of_le {R x : ℝ} (hR : 0 < R) (hx : 0 < x) (h : x ≤ R) :
    relLoss x (sqrtRule R x) = (x + 1 - √x * √R) ^ 2 / R := by
  have hz : sqrtRule R x = √x / √R := by
    rw [sqrtRule, Real.sqrt_div hx.le, min_eq_right]
    exact (div_le_one (Real.sqrt_pos.2 hR)).2 (Real.sqrt_le_sqrt h)
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ x = s ^ 2 :=
    ⟨√x, Real.sqrt_pos.2 hx, (Real.sq_sqrt hx.le).symm⟩
  obtain ⟨r, hr, rfl⟩ : ∃ r, 0 < r ∧ R = r ^ 2 :=
    ⟨√R, Real.sqrt_pos.2 hR, (Real.sq_sqrt hR.le).symm⟩
  rw [hz, Real.sqrt_sq hs.le, Real.sqrt_sq hr.le]
  unfold relLoss
  have := hs.ne'
  have := hr.ne'
  field_simp
  ring

lemma relLoss_sqrtRule_of_ge {R x : ℝ} (hR : 0 < R) (h : R ≤ x) :
    relLoss x (sqrtRule R x) = 1 / x := by
  have hz : sqrtRule R x = 1 := by
    rw [sqrtRule, min_eq_left]
    rw [Real.one_le_sqrt]
    exact (one_le_div hR).2 h
  have := (hR.trans_le h).ne'
  rw [hz, relLoss]
  field_simp
  ring

/-- **The worst loss of the square-root rule** (book, `prop:sqrt`): over all volumes it is attained
and equals `max(1/R, (R/4 - 1)²/R)`. -/
theorem isGreatest_relLoss_sqrtRule {R : ℝ} (hR : 0 < R) :
    IsGreatest ((fun x => relLoss x (sqrtRule R x)) '' Set.Ioi 0) (sqrtRuleWorst R) := by
  refine ⟨?_, ?_⟩
  · unfold sqrtRuleWorst
    rcases max_cases (1 / R) ((R / 4 - 1) ^ 2 / R) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · exact ⟨R, hR, relLoss_sqrtRule_of_ge hR le_rfl⟩
    · have h4 : 0 < R / 4 := by positivity
      refine ⟨R / 4, h4, ?_⟩
      dsimp only
      rw [relLoss_sqrtRule_of_le hR h4 (by linarith), ← Real.sqrt_mul h4.le,
        show R / 4 * R = (R / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      ring
  · rintro _ ⟨x, hx : 0 < x, rfl⟩
    dsimp only
    rcases le_total x R with h | h
    · rw [relLoss_sqrtRule_of_le hR hx h, sqrtRuleWorst, max_div_div_right hR.le]
      refine div_le_div_of_nonneg_right ?_ hR.le
      have hs := Real.sq_sqrt hx.le
      have hr := Real.sq_sqrt hR.le
      have hsr : √x ≤ √R := Real.sqrt_le_sqrt h
      have hs0 := Real.sqrt_nonneg x
      -- `x + 1 - √x√R` lies between its value at `x = R/4` and `1`.
      have hhi : x + 1 - √x * √R ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hsr hs0]
      have hlo : -(R / 4 - 1) ≤ x + 1 - √x * √R := by nlinarith [sq_nonneg (√x - √R / 2)]
      rcases le_total 0 (x + 1 - √x * √R) with h0 | h0
      · exact le_max_of_le_left (pow_le_one₀ h0 hhi)
      · exact le_max_of_le_right (by nlinarith)
    · rw [relLoss_sqrtRule_of_ge hR h]
      exact le_max_of_le_left (one_div_le_one_div_of_le hR h)

lemma one_eighth_lt_sqrtRuleWorst {R : ℝ} (hR : 0 < R) (h : R ≠ 8) :
    1 / 8 < sqrtRuleWorst R := by
  rcases lt_or_gt_of_ne h with h | h
  · exact lt_max_of_lt_left (one_div_lt_one_div_of_lt hR h)
  · refine lt_max_of_lt_right ?_
    rw [lt_div_iff₀ hR]
    nlinarith [mul_pos (sub_pos.2 h) (show (0 : ℝ) < R - 2 by linarith)]

lemma sqrtRuleWorst_eight : sqrtRuleWorst 8 = 1 / 8 := by
  norm_num [sqrtRuleWorst]

/-- **Full credibility at `8κ`**: no threshold has a worst loss below `1/8`. -/
theorem one_eighth_le_sqrtRule_worst {R : ℝ} (hR : 0 < R) : 1 / 8 ≤ sqrtRuleWorst R := by
  rcases eq_or_ne R 8 with rfl | h
  · rw [sqrtRuleWorst_eight]
  · exact (one_eighth_lt_sqrtRuleWorst hR h).le

/-- …and `F = 8κ` is the only threshold that reaches it. -/
theorem sqrtRule_worst_eq_iff {R : ℝ} (hR : 0 < R) : sqrtRuleWorst R = 1 / 8 ↔ R = 8 := by
  refine ⟨fun h => ?_, fun h => h ▸ sqrtRuleWorst_eight⟩
  by_contra hne
  exact (one_eighth_lt_sqrtRuleWorst hR hne).ne' h

/-- The loss at the worst volume when `f` times the right `κ` is used: `(f - 1)²/(4f)`. -/
noncomputable def kappaLoss (f : ℝ) : ℝ := (f - 1) ^ 2 / (4 * f)

/-- The loss of `z = w/(w + κ')` when `κ` is right, in `x = w/κ` and `f = κ'/κ`. -/
lemma relLoss_wrongKappa {x f : ℝ} (hx : 0 < x) (hf : 0 < f) :
    relLoss x (x / (x + f)) = x * (f - 1) ^ 2 / (x + f) ^ 2 := by
  have := hx.ne'
  have : x + f ≠ 0 := (add_pos hx hf).ne'
  unfold relLoss
  field_simp
  ring

/-- `h(f) ≤ h(M)` for `f ∈ [1/M, M]`. -/
lemma kappaLoss_le {f M : ℝ} (hf : 0 < f) (hfM : f ≤ M) (h1 : 1 ≤ f * M) :
    kappaLoss f ≤ kappaLoss M := by
  have hM : 0 < M := hf.trans_le hfM
  unfold kappaLoss
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.2 hfM) (sub_nonneg.2 h1)]

/-- **The worst loss over a range for `κ`** (book, `cor:geo`): over all `κ ∈ [κ₁, κ₂]` and all
volumes it is attained and equals `h(max(κ'/κ₁, κ₂/κ'))`. -/
theorem isGreatest_relLoss_range {κ₁ κ₂ κ' : ℝ} (h1 : 0 < κ₁) (h12 : κ₁ ≤ κ₂) (h' : 0 < κ') :
    IsGreatest {L | ∃ κ ∈ Set.Icc κ₁ κ₂, ∃ w > 0, L = relLoss (w / κ) (w / (w + κ'))}
      (kappaLoss (max (κ' / κ₁) (κ₂ / κ'))) := by
  have h2 : 0 < κ₂ := h1.trans_le h12
  have key : ∀ κ > 0, ∀ w > 0, relLoss (w / κ) (w / (w + κ'))
      = w / κ * (κ' / κ - 1) ^ 2 / (w / κ + κ' / κ) ^ 2 := by
    intro κ hκ w hw
    have e : w / (w + κ') = w / κ / (w / κ + κ' / κ) := by
      rw [← add_div, div_div_div_cancel_right₀ hκ.ne']
    rw [e, relLoss_wrongKappa (div_pos hw hκ) (div_pos h' hκ)]
  -- At the volume `w = κ'` the loss is `h(κ'/κ)`.
  have att : ∀ κ > 0, relLoss (κ' / κ) (κ' / (κ' + κ')) = kappaLoss (κ' / κ) := by
    intro κ hκ
    rw [key κ hκ κ' h', kappaLoss]
    have : κ' / κ ≠ 0 := (div_pos h' hκ).ne'
    field_simp
    ring
  refine ⟨?_, ?_⟩
  · rcases max_cases (κ' / κ₁) (κ₂ / κ') with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · exact ⟨κ₁, ⟨le_rfl, h12⟩, κ', h', (att κ₁ h1).symm⟩
    · refine ⟨κ₂, ⟨h12, le_rfl⟩, κ', h', ?_⟩
      rw [att κ₂ h2, kappaLoss, kappaLoss]
      have := h'.ne'
      have := h2.ne'
      field_simp
      ring
  · rintro L ⟨κ, ⟨hk1, hk2⟩, w, hw, rfl⟩
    have hκ : 0 < κ := h1.trans_le hk1
    have hx : 0 < w / κ := div_pos hw hκ
    have hf : 0 < κ' / κ := div_pos h' hκ
    have hfM : κ' / κ ≤ max (κ' / κ₁) (κ₂ / κ') :=
      le_max_of_le_left (div_le_div_of_nonneg_left h'.le h1 hk1)
    have h1M : 1 ≤ κ' / κ * max (κ' / κ₁) (κ₂ / κ') := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) hf.le)
      rw [div_mul_div_comm, one_le_div (mul_pos hκ h')]
      nlinarith [mul_le_mul_of_nonneg_left hk2 h'.le]
    refine le_trans ?_ (kappaLoss_le hf hfM h1M)
    rw [key κ hκ w hw, kappaLoss, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg (κ' / κ - 1)) (sq_nonneg (w / κ - κ' / κ))]

/-- `√(κ₂/κ₁) ≤ max(κ'/κ₁, κ₂/κ')`, with equality only at `κ' = √(κ₁κ₂)`. -/
lemma sqrt_le_max_and_eq_iff {κ₁ κ₂ κ' : ℝ} (h1 : 0 < κ₁) (h2 : 0 < κ₂) (h' : 0 < κ') :
    √(κ₂ / κ₁) ≤ max (κ' / κ₁) (κ₂ / κ')
      ∧ (max (κ' / κ₁) (κ₂ / κ') = √(κ₂ / κ₁) ↔ κ' = √(κ₁ * κ₂)) := by
  set q := √(κ₂ / κ₁) with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 (div_pos h2 h1)
  have hqq : q ^ 2 = κ₂ / κ₁ := Real.sq_sqrt (div_pos h2 h1).le
  have hg : √(κ₁ * κ₂) = q * κ₁ := by
    have e : (q * κ₁) ^ 2 = κ₁ * κ₂ := by
      rw [mul_pow, hqq]
      field_simp
    rw [← e, Real.sqrt_sq (by positivity)]
  have hk2 : κ₂ = q ^ 2 * κ₁ := by rw [hqq]; field_simp
  have ha : q ≤ κ' / κ₁ ↔ q * κ₁ ≤ κ' := le_div_iff₀ h1
  have hb : q ≤ κ₂ / κ' ↔ κ' ≤ q * κ₁ := by
    rw [le_div_iff₀ h', hk2, sq, mul_assoc, mul_le_mul_iff_right₀ hq0]
  have hle : q ≤ max (κ' / κ₁) (κ₂ / κ') := by
    rcases le_total (q * κ₁) κ' with h | h
    · exact le_max_of_le_left (ha.2 h)
    · exact le_max_of_le_right (hb.2 h)
  refine ⟨hle, ?_⟩
  rw [hg]
  constructor
  · intro h
    have c : κ' / κ₁ ≤ q := h ▸ le_max_left _ _
    have d : κ₂ / κ' ≤ q := h ▸ le_max_right _ _
    refine le_antisymm ((div_le_iff₀ h1).1 c) ?_
    rw [div_le_iff₀ h', hk2, sq, mul_assoc, mul_le_mul_iff_right₀ hq0] at d
    exact d
  · rintro rfl
    refine le_antisymm (max_le ?_ ?_) hle
    · rw [mul_div_cancel_right₀ _ h1.ne']
    · refine le_of_eq ?_
      rw [hk2]
      field_simp

/-- **The geometric mean is the safest `κ'`**: its worst loss is `h(√(κ₂/κ₁))`, and no `κ'` has a
smaller one. -/
theorem kappaLoss_sqrt_le {κ₁ κ₂ κ' : ℝ} (h1 : 0 < κ₁) (h12 : κ₁ ≤ κ₂) (h' : 0 < κ') :
    kappaLoss √(κ₂ / κ₁) ≤ kappaLoss (max (κ' / κ₁) (κ₂ / κ')) := by
  have h2 : 0 < κ₂ := h1.trans_le h12
  have hq1 : 1 ≤ √(κ₂ / κ₁) := Real.one_le_sqrt.2 ((one_le_div h1).2 h12)
  have h := (sqrt_le_max_and_eq_iff h1 h2 h').1
  exact kappaLoss_le (one_pos.trans_le hq1) h
    (one_le_mul_of_one_le_of_one_le hq1 (hq1.trans h))

/-- …and no other `κ'` reaches it. -/
theorem kappaLoss_eq_sqrt_iff {κ₁ κ₂ κ' : ℝ} (h1 : 0 < κ₁) (h12 : κ₁ ≤ κ₂) (h' : 0 < κ') :
    kappaLoss (max (κ' / κ₁) (κ₂ / κ')) = kappaLoss √(κ₂ / κ₁) ↔ κ' = √(κ₁ * κ₂) := by
  have h2 : 0 < κ₂ := h1.trans_le h12
  have hq1 : 1 ≤ √(κ₂ / κ₁) := Real.one_le_sqrt.2 ((one_le_div h1).2 h12)
  obtain ⟨hle, hiff⟩ := sqrt_le_max_and_eq_iff h1 h2 h'
  rw [← hiff]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  set M := max (κ' / κ₁) (κ₂ / κ')
  set q := √(κ₂ / κ₁)
  by_contra hne
  have hlt : q < M := lt_of_le_of_ne hle (Ne.symm hne)
  have hq0 : 0 < q := one_pos.trans_le hq1
  have hM0 : 0 < M := hq0.trans hlt
  have : kappaLoss q < kappaLoss M := by
    unfold kappaLoss
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have : 1 < q * M := lt_of_lt_of_le (hq1.trans_lt hlt) (le_mul_of_one_le_left hM0.le hq1)
    nlinarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 this)]
  exact this.ne' h

end Credibility
