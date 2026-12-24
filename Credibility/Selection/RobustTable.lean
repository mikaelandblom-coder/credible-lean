import Credibility.Selection.CellNoise
import Credibility.Selection.TablePrice
/-!
# One rule and one bound for a realistic portfolio (Finding 184)

Cohort `j` has volume `w j`, spread over the years with shares `π j t` that may differ between cohorts and change from year to year. A cell of the adjusted table is `m j + z j t + D j t`: `z` the claims' noise, any law with a
variance and any variance per cell; `D` whatever the adjustment gets wrong (a year effect only partly removed). The noise numbers `cellScore` give each year a vector `u j · t`, no longer than one, whose
volume-weighted sum is zero: no level enters, and no kurtosis. `robust_price_le`: `k` chosen by the score costs order `√J` cohorts' noise plus terms in the size of `D`; `robust_balanced_le`: with the total kept.
-/

open Finset MeasureTheory ProbabilityTheory

open Credibility.SpreadPrice (wAvg)

namespace Credibility.KPrice

variable {J T L : Type*} [Fintype J] [Fintype T] [Fintype L] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Own mean of the table's row. -/
def rowMean (π : T → ℝ) (x : T → ℝ) : ℝ := ∑ t, π t * x t

/-- The noise number computed from the table: `w·|Σ πₜ xₜ uₜ|²`. -/
def cellScore (w : ℝ) (π : T → ℝ) (u : L → T → ℝ) (x : T → ℝ) : ℝ := w * ∑ l, (∑ t, u l t * (π t * x t)) ^ 2

lemma cellScore_nonneg {w : ℝ} (hw : 0 ≤ w) (π : T → ℝ) (u : L → T → ℝ) (x : T → ℝ) : 0 ≤ cellScore w π u x := mul_nonneg hw (sum_nonneg fun _ _ => sq_nonneg _)

/-- The level does not enter. -/
lemma cellScore_add (w : ℝ) {π : T → ℝ} {u : L → T → ℝ} (h : ∀ l, ∑ t, u l t * π t = 0) (m : ℝ) (x : T → ℝ) : cellScore w π u (fun t => m + x t) = cellScore w π u x := by
  have : ∀ l, ∑ t, u l t * (π t * (m + x t)) = ∑ t, u l t * (π t * x t) := fun l => by
    have e : ∀ t, u l t * (π t * (m + x t)) = m * (u l t * π t) + u l t * (π t * x t) := fun t => by ring
    simp only [e, sum_add_distrib, ← mul_sum, h, mul_zero, zero_add]
  simp only [cellScore, this]

/-- An error in the table moves the noise numbers, over all cohorts, by at most twice the product of the sizes and the error's square. -/
lemma sum_cellScore_le {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) (π : J → T → ℝ) (u : J → L → T → ℝ) (z D : J → T → ℝ) {c : J → ℝ} (c0 : ∀ j, 0 ≤ c j) (c1 : ∀ j, c j ≤ 1) :
    ∑ j, c j * (cellScore (w j) (π j) (u j) (fun t => z j t + D j t) - cellScore (w j) (π j) (u j) (z j))
        ≤ 2 * (√(∑ j, cellScore (w j) (π j) (u j) (z j)) * √(∑ j, cellScore (w j) (π j) (u j) (D j))) + ∑ j, cellScore (w j) (π j) (u j) (D j)
      ∧ -(2 * (√(∑ j, cellScore (w j) (π j) (u j) (z j)) * √(∑ j, cellScore (w j) (π j) (u j) (D j))))
        ≤ ∑ j, c j * (cellScore (w j) (π j) (u j) (fun t => z j t + D j t) - cellScore (w j) (π j) (u j) (z j)) := by
  set a : J → L → ℝ := fun j l => ∑ t, u j l t * (π j t * z j t) with ha
  set b : J → L → ℝ := fun j l => ∑ t, u j l t * (π j t * D j t) with hb
  have e : ∀ j l, ∑ t, u j l t * (π j t * (z j t + D j t)) = a j l + b j l := fun j l => by
    simp only [ha, hb, ← sum_add_distrib]; exact sum_congr rfl fun t _ => by ring
  have sA : ∀ f : J → L → ℝ, ∑ j, w j * ∑ l, f j l ^ 2 = ∑ x : J × L, (√(w x.1) * f x.1 x.2) ^ 2 := fun f => by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun l _ => by rw [mul_pow, Real.sq_sqrt (hw j)]
  have B0 : 0 ≤ ∑ j, w j * ∑ l, b j l ^ 2 := sum_nonneg fun j _ => mul_nonneg (hw j) (sum_nonneg fun _ _ => sq_nonneg _)
  have cs : |∑ x : J × L, c x.1 * (√(w x.1) * a x.1 x.2) * (√(w x.1) * b x.1 x.2)| ≤ √(∑ j, w j * ∑ l, a j l ^ 2) * √(∑ j, w j * ∑ l, b j l ^ 2) := by
    rw [sA, sA]
    refine (abs_le_of_sq_le_sq (b := √(∑ x : J × L, (c x.1 * (√(w x.1) * a x.1 x.2)) ^ 2) * √(∑ x : J × L, (√(w x.1) * b x.1 x.2) ^ 2)) ?_ (by positivity)).trans ?_
    · rw [mul_pow, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]; exact sum_mul_sq_le_sq_mul_sq _ _ _
    · refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (sum_le_sum fun x _ => ?_)) (Real.sqrt_nonneg _)
      rw [mul_pow (c x.1)]; exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (c0 _) (c1 _))
  have k : ∑ j, c j * (cellScore (w j) (π j) (u j) (fun t => z j t + D j t) - cellScore (w j) (π j) (u j) (z j))
      = 2 * ∑ x : J × L, c x.1 * (√(w x.1) * a x.1 x.2) * (√(w x.1) * b x.1 x.2) + ∑ j, c j * (w j * ∑ l, b j l ^ 2) := by
    rw [Fintype.sum_prod_type, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [cellScore, e]
    have e2 : ∀ l, c j * (√(w j) * a j l) * (√(w j) * b j l) = c j * w j * (a j l * b j l) := fun l => by
      linear_combination (c j * a j l * b j l) * Real.mul_self_sqrt (hw j)
    have e3 : ∑ l, (a j l + b j l) ^ 2 = ∑ l, a j l ^ 2 + 2 * ∑ l, a j l * b j l + ∑ l, b j l ^ 2 := by
      rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun l _ => by ring
    simp only [e2, ← mul_sum, e3]; ring
  rw [k]
  have k2 : ∑ j, c j * (w j * ∑ l, b j l ^ 2) ≤ ∑ j, w j * ∑ l, b j l ^ 2 := sum_le_sum fun j _ =>
    mul_le_of_le_one_left (mul_nonneg (hw j) (sum_nonneg fun _ _ => sq_nonneg _)) (c1 j)
  have k3 : 0 ≤ ∑ j, c j * (w j * ∑ l, b j l ^ 2) := sum_nonneg fun j _ => mul_nonneg (c0 j) (mul_nonneg (hw j) (sum_nonneg fun _ _ => sq_nonneg _))
  change _ ≤ 2 * (√(∑ j, w j * ∑ l, a j l ^ 2) * √(∑ j, w j * ∑ l, b j l ^ 2)) + ∑ j, w j * ∑ l, b j l ^ 2 ∧ -(2 * (√(∑ j, w j * ∑ l, a j l ^ 2) * √(∑ j, w j * ∑ l, b j l ^ 2))) ≤ _
  have k4 := abs_le.1 cs
  constructor <;> linarith [k4.1, k4.2]

section Main
variable [DecidableEq T] [Nonempty J] {w m : J → ℝ} {π : J → T → ℝ} {u : J → L → T → ℝ} {z D : J → T → Ω → ℝ} {τ : J → T → ℝ} {vm : ℝ}

omit [Fintype J] [Nonempty J] in
/-- What the theorems use about one cohort: own mean's noise `ε`, and `t`, the noise number of the table without `D` with what short vectors leave out added back. -/
lemma row_facts (hw : ∀ j, 0 < w j) (hJ : iIndepFun (fun j ω t => z j t ω) P) (hT : ∀ j, iIndepFun (z j) P) (z2 : ∀ j t, MemLp (z j t) 2 P) (z0 : ∀ j t, ∫ ω, z j t ω ∂P = 0)
    (zv : ∀ j t, ∫ ω, z j t ω ^ 2 ∂P = τ j t) (hu : ∀ j t, ∑ l, u j l t ^ 2 ≤ 1) :
    let ε := fun j ω => rowMean (π j) fun t => z j t ω
    let n := fun j ω => w j * cellNoise (u j) fun t => π j t * z j t ω
    let v := fun j => w j * ∑ t, π j t ^ 2 * τ j t
    iIndepFun (fun j ω => (ε j ω, n j ω)) P ∧ (∀ j, MemLp (ε j) 2 P) ∧ (∀ j, ∫ ω, ε j ω ∂P = 0) ∧ (∀ j, ∫ ω, ε j ω ^ 2 ∂P = v j / w j)
      ∧ (∀ j, MemLp (fun ω => w j * ε j ω ^ 2 - n j ω) 2 P) ∧ (∀ j ω, 0 ≤ n j ω) ∧ (∀ j, ∫ ω, n j ω ∂P = v j) ∧ (∀ j, ∫ ω, (w j * ε j ω ^ 2 - n j ω) ^ 2 ∂P ≤ 4 * v j ^ 2)
      ∧ ∀ j ω, cellScore (w j) (π j) (u j) (fun t => z j t ω) ≤ n j ω := by
  intro ε n v
  have F := fun j => cellNoise_facts (y := fun t ω => π j t * z j t ω) (τ := fun t => π j t ^ 2 * τ j t) ((hT j).comp (fun t x => π j t * x) fun t => by fun_prop)
    (fun t => (z2 j t).const_mul _) (fun t => by rw [integral_const_mul, z0, mul_zero]) (fun t => by simp only [mul_pow]; rw [integral_const_mul, zv]) (hu j)
  refine ⟨hJ.comp (fun j y => (rowMean (π j) y, w j * cellNoise (u j) fun t => π j t * y t)) fun j => by unfold rowMean cellNoise; fun_prop,
    fun j => memLp_finsetSum univ fun t _ => (z2 j t).const_mul _, fun j => ?_, fun j => ?_, fun j => ?_, fun j ω => mul_nonneg (hw j).le (cellNoise_nonneg (hu j) _), fun j => ?_, fun j => ?_, fun j ω => ?_⟩
  · simp only [ε, rowMean]; rw [integral_finsetSum _ fun t _ => ((z2 j t).integrable one_le_two).const_mul _]; simp [integral_const_mul, z0]
  · simp only [ε, rowMean, v]; rw [(F j).2.1, mul_div_cancel_left₀ _ (hw j).ne']
  · simpa only [ε, n, rowMean, mul_sub] using (F j).1.const_mul (w j)
  · simp only [n, v]; rw [integral_const_mul, (F j).2.2.1]
  · have : ∀ ω, (w j * ε j ω ^ 2 - n j ω) ^ 2 = w j ^ 2 * ((∑ t, π j t * z j t ω) ^ 2 - cellNoise (u j) fun t => π j t * z j t ω) ^ 2 := fun ω => by simp only [ε, n, rowMean]; ring
    simp only [this, v]
    rw [integral_const_mul, mul_pow, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (F j).2.2.2 (sq_nonneg _)
  · refine mul_le_mul_of_nonneg_left ?_ (hw j).le
    simp only [cellNoise]
    linarith [sum_nonneg fun t (_ : t ∈ univ) => mul_nonneg (by linarith [hu j t] : 0 ≤ 1 - ∑ l, u j l t ^ 2) (sq_nonneg (π j t * z j t ω))]

omit [DecidableEq T] [Nonempty J] [IsProbabilityMeasure P] in
lemma memLp_cell (hw : ∀ j, 0 ≤ w j) {f : J → T → Ω → ℝ} (hf : ∀ j t, MemLp (f j t) 2 P) : MemLp (fun ω => √(∑ j, cellScore (w j) (π j) (u j) fun t => f j t ω)) 2 P := by
  have k := memLp_sqrt_sum_sq (P := P) (f := fun (x : J × L) ω => √(w x.1) * ∑ t, u x.1 x.2 t * (π x.1 t * f x.1 t ω)) fun x =>
    (memLp_finsetSum univ fun t _ => ((hf x.1 t).const_mul _).const_mul _).const_mul _
  convert k using 3 with ω
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [cellScore, mul_sum]; exact sum_congr rfl fun l _ => by rw [mul_pow, Real.sq_sqrt (hw j)]

omit [DecidableEq T] [Nonempty J] [IsProbabilityMeasure P] in
/-- The mean of all noise numbers together, for a table with the error `D`. -/
lemma integral_cell_le (hw : ∀ j, 0 ≤ w j) (z2 : ∀ j t, MemLp (z j t) 2 P) (D2 : ∀ j t, MemLp (D j t) 2 P) {V Δ : ℝ} (hV : ∫ ω, ∑ j, cellScore (w j) (π j) (u j) (fun t => z j t ω) ∂P ≤ V)
    (hΔ : ∫ ω, ∑ j, cellScore (w j) (π j) (u j) (fun t => D j t ω) ∂P ≤ Δ) :
    (∀ j, Integrable (fun ω => cellScore (w j) (π j) (u j) fun t => z j t ω + D j t ω) P) ∧ ∫ ω, ∑ j, cellScore (w j) (π j) (u j) (fun t => z j t ω + D j t ω) ∂P ≤ (√V + √Δ) ^ 2
      ∧ Integrable (fun ω => √(∑ j, cellScore (w j) (π j) (u j) fun t => z j t ω) * √(∑ j, cellScore (w j) (π j) (u j) fun t => D j t ω)) P
      ∧ ∫ ω, √(∑ j, cellScore (w j) (π j) (u j) fun t => z j t ω) * √(∑ j, cellScore (w j) (π j) (u j) fun t => D j t ω) ∂P ≤ √V * √Δ
      ∧ Integrable (fun ω => ∑ j, cellScore (w j) (π j) (u j) fun t => D j t ω) P := by
  have ic : ∀ {f : J → T → Ω → ℝ}, (∀ j t, MemLp (f j t) 2 P) → ∀ j, Integrable (fun ω => cellScore (w j) (π j) (u j) fun t => f j t ω) P := fun {f} hf j =>
    (integrable_finsetSum _ fun l _ => (memLp_finsetSum univ fun t _ => ((hf j t).const_mul (π j t)).const_mul (u j l t)).integrable_sq).const_mul _
  have q0 : ∀ f : J → T → ℝ, 0 ≤ ∑ j, cellScore (w j) (π j) (u j) (f j) := fun f => sum_nonneg fun j _ => cellScore_nonneg (hw j) _ _ _
  have V0 : 0 ≤ V := (integral_nonneg fun ω => q0 _).trans hV
  have Δ0 : 0 ≤ Δ := (integral_nonneg fun ω => q0 _).trans hΔ
  have mz := memLp_cell (π := π) (u := u) hw z2
  have mD := memLp_cell (π := π) (u := u) hw D2
  have iD : Integrable (fun ω => ∑ j, cellScore (w j) (π j) (u j) fun t => D j t ω) P := integrable_finsetSum _ fun j _ => ic D2 j
  have iz : Integrable (fun ω => ∑ j, cellScore (w j) (π j) (u j) fun t => z j t ω) P := integrable_finsetSum _ fun j _ => ic z2 j
  have cs := integral_mul_le_sqrt mz mD (A := V) (B := Δ) (by simpa only [Real.sq_sqrt (q0 _)] using hV) (by simpa only [Real.sq_sqrt (q0 _)] using hΔ)
  have izD := integrable_mul₂ mz mD
  refine ⟨ic fun j t => (z2 j t).add (D2 j t), ?_, izD, cs, iD⟩
  have k := integral_mono (integrable_finsetSum _ fun j _ => ic (fun j t => (z2 j t).add (D2 j t)) j) (integrable_add₂ (integrable_add₂ iz (izD.const_mul 2)) iD) fun ω => by
    have := (sum_cellScore_le hw π u (fun j t => z j t ω) (fun j t => D j t ω) (fun _ => zero_le_one) fun _ => le_rfl).1
    simp only [one_mul, sum_sub_distrib] at this
    simp only [Pi.add_apply]
    linarith
  rw [integral_add (integrable_add₂ iz (izD.const_mul 2)) iD, integral_add iz (izD.const_mul 2), integral_const_mul] at k
  refine k.trans ?_
  rw [add_sq, Real.sq_sqrt V0, Real.sq_sqrt Δ0]; linarith

/-- **One rule for a realistic portfolio.** `w j` cohort `j`'s volume, `π j` its years' shares, any and different for every cohort. The table's cells are `m j + z j t + D j t`: `z` independent claims noise with mean zero
and variance `τ j t`, any law; `D` any error of the table. `k` (`ph`) is chosen by the score with the noise numbers `cellScore` and only has to score no worse than own experience; one constant then restores own
experience's total. `b` is the target, random or not: this year's level or next year's. `V` is own experience's noise, `vm` the noisiest cohort's; `H` and `Δ` measure `D`, `G` how much more the gap to the target
differs between cohorts. -/
theorem robust_balanced_le {V H Δ G δ w₁ : ℝ} (h1 : 0 < w₁) (hlo : ∀ j, w₁ ≤ w j) (hhi : ∀ j, (1 - δ) * w j ≤ w₁) (d0 : 0 ≤ δ) (d1 : δ < 1) (hπ : ∀ j, ∑ t, π j t = 1)
    (hu : ∀ j t, ∑ l, u j l t ^ 2 ≤ 1) (hc : ∀ j l, ∑ t, u j l t * π j t = 0) (hJ : iIndepFun (fun j ω t => z j t ω) P) (hT : ∀ j, iIndepFun (z j) P) (z2 : ∀ j t, MemLp (z j t) 2 P)
    (z0 : ∀ j t, ∫ ω, z j t ω ∂P = 0) (zv : ∀ j t, ∫ ω, z j t ω ^ 2 ∂P = τ j t) (hvm : ∀ j, w j * ∑ t, π j t ^ 2 * τ j t ≤ vm) (hV : V = ∑ j, w j * ∑ t, π j t ^ 2 * τ j t)
    (D2 : ∀ j t, MemLp (D j t) 2 P) (hH : ∫ ω, ∑ j, w j * rowMean (π j) (fun t => D j t ω) ^ 2 ∂P ≤ H) (hΔ : ∫ ω, ∑ j, cellScore (w j) (π j) (u j) (fun t => D j t ω) ∂P ≤ Δ)
    {b : J → Ω → ℝ} (b2 : ∀ j, MemLp (b j) 2 P) (hG : ∫ ω, ∑ j, w j * (m j + rowMean (π j) (fun t => D j t ω) - b j ω - wAvg w fun j => m j + rowMean (π j) (fun t => D j t ω) - b j ω) ^ 2 ∂P ≤ G)
    {y s : J → Ω → ℝ} (hy : ∀ j ω, y j ω = rowMean (π j) fun t => m j + (z j t ω + D j t ω)) (hs : ∀ j ω, s j ω = cellScore (w j) (π j) (u j) fun t => m j + (z j t ω + D j t ω))
    {ph : Ω → ℝ} (mp : Measurable ph) (hph : ∀ ω, 0 ≤ ph ω ∧ ph ω ≤ 1) (hown : ∀ ω, ownScore w (fun j => y j ω) (fun j => s j ω) (ph ω) ≤ ownScore w (fun j => y j ω) (fun j => s j ω) 1) :
    ∫ ω, ∑ j, w j * (balanced w (fun j => y j ω) (rateP w (fun j => y j ω) (wAvg w fun j => y j ω) (ph ω)) j - b j ω) ^ 2 ∂P
      ≤ ∫ ω, ∑ j, w j * (y j ω - b j ω) ^ 2 ∂P + lawCost δ 4 * √(vm * V) + 7 * vm + 2 * √(vm * spreadCost δ) * (√2 * √Δ + √H) + 2 * √V * (2 * √Δ + √H) + 2 * Δ
        + 2 * √2 * (√V + √Δ) * √G := by
  have hw : ∀ j, 0 < w j := fun j => h1.trans_le (hlo j)
  have τ0 : ∀ j t, 0 ≤ τ j t := fun j t => by rw [← zv]; exact integral_nonneg fun _ => sq_nonneg _
  have v0 : ∀ j, 0 ≤ w j * ∑ t, π j t ^ 2 * τ j t := fun j => mul_nonneg (hw j).le (sum_nonneg fun t _ => mul_nonneg (sq_nonneg _) (τ0 j t))
  have V0 : 0 ≤ V := hV ▸ sum_nonneg fun j _ => v0 j
  have hm : 0 ≤ vm := (v0 (Classical.arbitrary J)).trans (hvm _)
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := row_facts (w := w) (π := π) (u := u) hw hJ hT z2 z0 zv hu
  have in' : ∀ j, Integrable (fun ω => w j * cellNoise (u j) fun t => π j t * z j t ω) P := fun j => by
    refine (((f2 j).integrable_sq.const_mul (w j)).sub ((f5 j).integrable one_le_two)).congr (.of_forall fun ω => ?_)
    simp only [Pi.sub_apply]; ring
  have EV : ∫ ω, ∑ j, cellScore (w j) (π j) (u j) (fun t => z j t ω) ∂P ≤ V := by
    refine (integral_mono_of_nonneg (.of_forall fun ω => sum_nonneg fun j _ => cellScore_nonneg (hw j).le _ _ _) (integrable_finsetSum _ fun j _ => in' j) (.of_forall fun ω => sum_le_sum fun j _ => f9 j ω)).trans ?_
    rw [integral_finsetSum _ fun j _ => in' j, hV]; exact le_of_eq (sum_congr rfl fun j _ => f7 j)
  obtain ⟨c1, c2, c3, c4, c5⟩ := integral_cell_le (π := π) (u := u) (fun j => (hw j).le) z2 D2 EV hΔ
  have ey : ∀ j ω, y j ω = m j + rowMean (π j) (fun t => z j t ω) + rowMean (π j) fun t => D j t ω := fun j ω => by
    rw [hy]; simp only [rowMean, mul_add, sum_add_distrib, ← sum_mul, hπ, one_mul]; ring
  have es : ∀ j ω, s j ω = cellScore (w j) (π j) (u j) fun t => z j t ω + D j t ω := fun j ω => by rw [hs, cellScore_add _ (hc j)]
  simp only [ey, es] at hown ⊢
  have W0 : 0 < ∑ j, w j := sum_pos (fun j _ => hw j) univ_nonempty
  have key := balanced_table_price_le (m := m) (vm := vm) (κ := 4) (S := (√V + √Δ) ^ 2) (H := H) (G := G) h1 hlo hhi d0 d1 v0 hvm hm (by norm_num) f1 f2 f3 f4 f5 f6 f7 f8
    (fun j ω => cellScore_nonneg (hw j).le _ _ _) (integrable_finsetSum _ fun j _ => c1 j) (fun _ => le_rfl) (η := fun j ω => rowMean (π j) fun t => D j t ω) (fun j => memLp_finsetSum univ fun t _ => (D2 j t).const_mul _) b2 c2 hH hG mp hph hown
    (N := fun ω => 2 * (2 * (√(∑ j, cellScore (w j) (π j) (u j) fun t => z j t ω) * √(∑ j, cellScore (w j) (π j) (u j) fun t => D j t ω)) + ∑ j, cellScore (w j) (π j) (u j) fun t => D j t ω))
    ((integrable_add₂ (c3.const_mul 2) c5).const_mul 2) fun ω => by
      refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      have h0 : ∀ j, 0 ≤ 1 - w j / ∑ i, w i ∧ 1 - w j / ∑ i, w i ≤ 1 := fun j =>
        ⟨sub_nonneg.2 ((div_le_one W0).2 (single_le_sum (fun i _ => (hw i).le) (mem_univ j))), by linarith [div_nonneg (hw j).le W0.le]⟩
      have s0 := shrink_nonneg hw (hph ω).1 (hph ω).2
      have s1 := shrink_le_one hw (hph ω).1 (hph ω).2
      refine le_trans (sum_le_sum fun j _ => ?_) (sum_cellScore_le (fun j => (hw j).le) π u (fun j t => z j t ω) (fun j t => D j t ω) (c := fun j => shrink w (ph ω) j * (1 - w j / ∑ i, w i))
        (fun j => mul_nonneg (s0 j) (h0 j).1) fun j => (mul_le_of_le_one_left (h0 j).1 (s1 j)).trans (h0 j).2).1
      exact mul_le_mul_of_nonneg_left (by linarith [f9 j ω]) (mul_nonneg (s0 j) (h0 j).1)
  rw [integral_const_mul, integral_add (c3.const_mul 2) c5, integral_const_mul, ← hV, Real.sqrt_mul zero_le_two, Real.sqrt_sq (by positivity), show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)] at key
  refine key.trans ?_
  have e1 : √V * √(vm * spreadCost δ) = √(spreadCost δ) * √(vm * V) := by rw [Real.sqrt_mul hm, Real.sqrt_mul hm]; ring
  rw [lawCost, show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)]
  have e2 : (2 * √2 + 2) * (√V * √(vm * spreadCost δ)) = (2 * √2 + 2) * (√(spreadCost δ) * √(vm * V)) := by rw [e1]
  linarith

/-- **Against any fixed `k`** (`p`), the same rule without the constant. `R` bounds what vectors shorter than one leave out of the noise numbers, zero when all have length one; `U` the mean of the fixed rule's own squared
adjustments; `G` the mean of `Σw(m + η − b)²`, `η` the error `D` leaves in own mean. -/
theorem robust_price_le {V H Δ G U R δ w₁ p : ℝ} (h1 : 0 < w₁) (hlo : ∀ j, w₁ ≤ w j) (hhi : ∀ j, (1 - δ) * w j ≤ w₁) (d0 : 0 ≤ δ) (d1 : δ < 1) (hπ : ∀ j, ∑ t, π j t = 1)
    (hu : ∀ j t, ∑ l, u j l t ^ 2 ≤ 1) (hc : ∀ j l, ∑ t, u j l t * π j t = 0) (hJ : iIndepFun (fun j ω t => z j t ω) P) (hT : ∀ j, iIndepFun (z j) P) (z2 : ∀ j t, MemLp (z j t) 2 P)
    (z0 : ∀ j t, ∫ ω, z j t ω ∂P = 0) (zv : ∀ j t, ∫ ω, z j t ω ^ 2 ∂P = τ j t) (hvm : ∀ j, w j * ∑ t, π j t ^ 2 * τ j t ≤ vm) (hV : V = ∑ j, w j * ∑ t, π j t ^ 2 * τ j t)
    (D2 : ∀ j t, MemLp (D j t) 2 P) (hH : ∫ ω, ∑ j, w j * rowMean (π j) (fun t => D j t ω) ^ 2 ∂P ≤ H) (hΔ : ∫ ω, ∑ j, cellScore (w j) (π j) (u j) (fun t => D j t ω) ∂P ≤ Δ)
    (hR : ∑ j, w j * ∑ t, (1 - ∑ l, u j l t ^ 2) * (π j t ^ 2 * τ j t) ≤ R)
    {b : J → Ω → ℝ} (b2 : ∀ j, MemLp (b j) 2 P) (hG : ∫ ω, ∑ j, w j * (m j + rowMean (π j) (fun t => D j t ω) - b j ω) ^ 2 ∂P ≤ G)
    {y s : J → Ω → ℝ} (hy : ∀ j ω, y j ω = rowMean (π j) fun t => m j + (z j t ω + D j t ω)) (hs : ∀ j ω, s j ω = cellScore (w j) (π j) (u j) fun t => m j + (z j t ω + D j t ω))
    {ph : Ω → ℝ} (hph : ∀ ω, 0 ≤ ph ω ∧ ph ω ≤ 1) (hown : ∀ ω, ownScore w (fun j => y j ω) (fun j => s j ω) (ph ω) ≤ ownScore w (fun j => y j ω) (fun j => s j ω) 1)
    (p0 : 0 ≤ p) (p1 : p ≤ 1) (hbest : ∀ ω, ownScore w (fun j => y j ω) (fun j => s j ω) (ph ω) ≤ ownScore w (fun j => y j ω) (fun j => s j ω) p)
    (hU : ∫ ω, ∑ j, w j * (y j ω - rateP w (fun j => y j ω) (wAvg w fun j => y j ω) p j) ^ 2 ∂P ≤ U) :
    ∫ ω, ∑ j, w j * (rateP w (fun j => y j ω) (wAvg w fun j => y j ω) (ph ω) j - b j ω) ^ 2 ∂P
      ≤ ∫ ω, ∑ j, w j * (rateP w (fun j => y j ω) (wAvg w fun j => y j ω) p j - b j ω) ^ 2 ∂P + lawCost δ 4 * √(vm * V) + 6 * vm + 2 * √(vm * spreadCost δ) * (√2 * √Δ + √H)
        + 2 * √V * (4 * √Δ + √H) + 2 * Δ + 2 * R + 2 * (√2 * (√V + √Δ) + √U) * √G := by
  have hw : ∀ j, 0 < w j := fun j => h1.trans_le (hlo j)
  have τ0 : ∀ j t, 0 ≤ τ j t := fun j t => by rw [← zv]; exact integral_nonneg fun _ => sq_nonneg _
  have v0 : ∀ j, 0 ≤ w j * ∑ t, π j t ^ 2 * τ j t := fun j => mul_nonneg (hw j).le (sum_nonneg fun t _ => mul_nonneg (sq_nonneg _) (τ0 j t))
  have V0 : 0 ≤ V := hV ▸ sum_nonneg fun j _ => v0 j
  have hm : 0 ≤ vm := (v0 (Classical.arbitrary J)).trans (hvm _)
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := row_facts (w := w) (π := π) (u := u) hw hJ hT z2 z0 zv hu
  have in' : ∀ j, Integrable (fun ω => w j * cellNoise (u j) fun t => π j t * z j t ω) P := fun j => by
    refine (((f2 j).integrable_sq.const_mul (w j)).sub ((f5 j).integrable one_le_two)).congr (.of_forall fun ω => ?_)
    simp only [Pi.sub_apply]; ring
  have EV : ∫ ω, ∑ j, cellScore (w j) (π j) (u j) (fun t => z j t ω) ∂P ≤ V := by
    refine (integral_mono_of_nonneg (.of_forall fun ω => sum_nonneg fun j _ => cellScore_nonneg (hw j).le _ _ _) (integrable_finsetSum _ fun j _ => in' j) (.of_forall fun ω => sum_le_sum fun j _ => f9 j ω)).trans ?_
    rw [integral_finsetSum _ fun j _ => in' j, hV]; exact le_of_eq (sum_congr rfl fun j _ => f7 j)
  obtain ⟨c1, c2, c3, c4, c5⟩ := integral_cell_le (π := π) (u := u) (fun j => (hw j).le) z2 D2 EV hΔ
  have ey : ∀ j ω, y j ω = m j + rowMean (π j) (fun t => z j t ω) + rowMean (π j) fun t => D j t ω := fun j ω => by
    rw [hy]; simp only [rowMean, mul_add, sum_add_distrib, ← sum_mul, hπ, one_mul]; ring
  have es : ∀ j ω, s j ω = cellScore (w j) (π j) (u j) fun t => z j t ω + D j t ω := fun j ω => by rw [hs, cellScore_add _ (hc j)]
  simp only [ey, es] at hown hbest hU ⊢
  have W0 : 0 < ∑ j, w j := sum_pos (fun j _ => hw j) univ_nonempty
  set X : Ω → ℝ := fun ω => √(∑ j, cellScore (w j) (π j) (u j) fun t => z j t ω) * √(∑ j, cellScore (w j) (π j) (u j) fun t => D j t ω) with hX
  set M : Ω → ℝ := fun ω => ∑ j, w j * ∑ t, (1 - ∑ l, u j l t ^ 2) * (π j t * z j t ω) ^ 2 with hM
  have iMj : ∀ j t, Integrable (fun ω => (1 - ∑ l, u j l t ^ 2) * (π j t * z j t ω) ^ 2) P := fun j t => ((z2 j t).const_mul _).integrable_sq.const_mul _
  have iM : Integrable M P := integrable_finsetSum _ fun j _ => (integrable_finsetSum _ fun t _ => iMj j t).const_mul _
  have EM : ∫ ω, M ω ∂P ≤ R := by
    refine le_trans (le_of_eq ?_) hR
    simp only [hM]; rw [integral_finsetSum _ fun j _ => (integrable_finsetSum _ fun t _ => iMj j t).const_mul _]
    refine sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, integral_finsetSum _ fun t _ => iMj j t]
    simp only [mul_pow, integral_const_mul, zv]
  have key := integral_table_price_le (m := m) (vm := vm) (κ := 4) (S := (√V + √Δ) ^ 2) (H := H) (G := G) (U := U) h1 hlo hhi d0 d1 v0 hvm hm (by norm_num) f1 f2 f3 f4 f5 f6 f7 f8
    (fun j ω => cellScore_nonneg (hw j).le _ _ _) (integrable_finsetSum _ fun j _ => c1 j) (fun _ => le_rfl) (η := fun j ω => rowMean (π j) fun t => D j t ω) (fun j => memLp_finsetSum univ fun t _ => (D2 j t).const_mul _) b2 c2 hH hG hph p0 p1 hbest hown hU
    (N := fun ω => 4 * (2 * X ω) + 2 * (∑ j, cellScore (w j) (π j) (u j) fun t => D j t ω) + 2 * M ω)
    (integrable_add₂ (integrable_add₂ ((c3.const_mul 2).const_mul 4) (c5.const_mul 2)) (iM.const_mul 2)) fun ω => by
      have h0 : ∀ j, 0 ≤ 1 - w j / ∑ i, w i ∧ 1 - w j / ∑ i, w i ≤ 1 := fun j =>
        ⟨sub_nonneg.2 ((div_le_one W0).2 (single_le_sum (fun i _ => (hw i).le) (mem_univ j))), by linarith [div_nonneg (hw j).le W0.le]⟩
      have s0 := shrink_nonneg hw (hph ω).1 (hph ω).2
      have s1 := shrink_le_one hw (hph ω).1 (hph ω).2
      have q0 := shrink_nonneg hw p0 p1
      have q1 := shrink_le_one hw p0 p1
      have a1 := (sum_cellScore_le (fun j => (hw j).le) π u (fun j t => z j t ω) (fun j t => D j t ω) (c := fun j => shrink w (ph ω) j * (1 - w j / ∑ i, w i))
        (fun j => mul_nonneg (s0 j) (h0 j).1) fun j => (mul_le_of_le_one_left (h0 j).1 (s1 j)).trans (h0 j).2).1
      have a2 := (sum_cellScore_le (fun j => (hw j).le) π u (fun j t => z j t ω) (fun j t => D j t ω) (c := fun j => shrink w p j * (1 - w j / ∑ i, w i))
        (fun j => mul_nonneg (q0 j) (h0 j).1) fun j => (mul_le_of_le_one_left (h0 j).1 (q1 j)).trans (h0 j).2).2
      have miss : ∀ j, w j * cellNoise (u j) (fun t => π j t * z j t ω) = cellScore (w j) (π j) (u j) (fun t => z j t ω) + w j * ∑ t, (1 - ∑ l, u j l t ^ 2) * (π j t * z j t ω) ^ 2 := fun j => by
        rw [cellNoise, cellScore, mul_add]
      have m0 : ∀ j, 0 ≤ w j * ∑ t, (1 - ∑ l, u j l t ^ 2) * (π j t * z j t ω) ^ 2 := fun j => mul_nonneg (hw j).le (sum_nonneg fun t _ => mul_nonneg (by linarith [hu j t]) (sq_nonneg _))
      have a3 : ∑ j, (shrink w p j - shrink w (ph ω) j) * (1 - w j / ∑ i, w i) * (w j * ∑ t, (1 - ∑ l, u j l t ^ 2) * (π j t * z j t ω) ^ 2) ≤ M ω := sum_le_sum fun j _ => by
        refine mul_le_of_le_one_left (m0 j) ?_
        nlinarith [mul_nonneg (s0 j) (h0 j).1, mul_le_of_le_one_left (h0 j).1 (q1 j), (h0 j).2]
      have e1 : ∑ j, (shrink w (ph ω) j - shrink w p j) * (1 - w j / ∑ i, w i)
            * (cellScore (w j) (π j) (u j) (fun t => z j t ω + D j t ω) - w j * cellNoise (u j) fun t => π j t * z j t ω)
          = ∑ j, shrink w (ph ω) j * (1 - w j / ∑ i, w i) * (cellScore (w j) (π j) (u j) (fun t => z j t ω + D j t ω) - cellScore (w j) (π j) (u j) fun t => z j t ω)
            - ∑ j, shrink w p j * (1 - w j / ∑ i, w i) * (cellScore (w j) (π j) (u j) (fun t => z j t ω + D j t ω) - cellScore (w j) (π j) (u j) fun t => z j t ω)
            + ∑ j, (shrink w p j - shrink w (ph ω) j) * (1 - w j / ∑ i, w i) * (w j * ∑ t, (1 - ∑ l, u j l t ^ 2) * (π j t * z j t ω) ^ 2) := by
        rw [← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by rw [miss]; ring
      rw [e1]
      simp only [hX]
      linarith
  have r4 : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have i1 := (c3.const_mul 2).const_mul 4
  have i2 := c5.const_mul 2
  rw [integral_add (integrable_add₂ i1 i2) (iM.const_mul 2), integral_add i1 i2, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, ← hV, Real.sqrt_mul zero_le_two,
    Real.sqrt_sq (by positivity), r4] at key
  refine key.trans ?_
  have e1 : √V * √(vm * spreadCost δ) = √(spreadCost δ) * √(vm * V) := by rw [Real.sqrt_mul hm, Real.sqrt_mul hm]; ring
  have e2 : (2 * √2 + 2) * (√V * √(vm * spreadCost δ)) = (2 * √2 + 2) * (√(spreadCost δ) * √(vm * V)) := by rw [e1]
  rw [lawCost, r4]
  linarith

end Main

end Credibility.KPrice
