import Credibility.Selection.AnyLaw
/-!
# Choosing `k` on a table that is itself adjusted (Finding 184)

Finding 178 lets the noise numbers be a little wrong but not the table: the own means must be the levels plus independent noise. Here the table may carry any extra error `η` (an estimated index, a common
shock), and the target may differ from the level behind the table (drift, next year). `integral_loss_table_le`: the price keeps its order as long as `η` and the noise numbers' error stay small.
`integral_table_price_le` is the same in volumes; `balanced_table_price_le` adds one constant to all rates, after which only differences *between* cohorts count.
-/

open Finset MeasureTheory ProbabilityTheory

open Credibility.SpreadPrice (wAvg)

namespace Credibility.KPrice

variable {J q : Type*} [Fintype J] [Fintype q] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Minkowski, squared. -/
lemma integral_add_sq_le {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) {A B : ℝ} (hA : ∫ ω, f ω ^ 2 ∂P ≤ A) (hB : ∫ ω, g ω ^ 2 ∂P ≤ B) :
    ∫ ω, (f ω + g ω) ^ 2 ∂P ≤ (√A + √B) ^ 2 := by
  have A0 : 0 ≤ A := (integral_nonneg fun _ => sq_nonneg _).trans hA
  have B0 : 0 ≤ B := (integral_nonneg fun _ => sq_nonneg _).trans hB
  have k := integral_mul_le_sqrt hf hg hA hB
  have e : ∀ ω, (f ω + g ω) ^ 2 = f ω ^ 2 + 2 * (f ω * g ω) + g ω ^ 2 := fun ω => by ring
  have i := (integrable_mul₂ hf hg).const_mul 2
  simp only [e]
  rw [integral_add (integrable_add₂ hf.integrable_sq i) hg.integrable_sq, integral_add hf.integrable_sq i, integral_const_mul, add_sq, Real.sq_sqrt A0, Real.sq_sqrt B0]
  linarith

/-- The size of a family of square integrable numbers, as one of them. -/
lemma memLp_sqrt_sum_sq {f : J → Ω → ℝ} (h : ∀ j, MemLp (f j) 2 P) : MemLp (fun ω => √(∑ j, f j ω ^ 2)) 2 P := by
  have i : Integrable (fun ω => ∑ j, f j ω ^ 2) P := integrable_finsetSum _ fun j _ => (h j).integrable_sq
  refine (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable i.aestronglyMeasurable)).2 (i.congr (.of_forall fun ω => ?_))
  simp only [Real.sq_sqrt (sum_nonneg fun j _ => sq_nonneg (f j ω))]

variable [DecidableEq q] {u : q → J → ℝ} [IsProbabilityMeasure P] {e : J → Ω → ℝ} {κ : ℝ}

/-- **The price of choosing `k` on a table with an error in it**, own-noise units. `e`, `t`, `vm`, `κ` as in `integral_loss_law_le`. The table seen is `a + rest u e + d`, own experience's error `e + g`, the
noise numbers used `s ≥ 0`; `d`, `g`, `s` may depend on everything. `S`, `H`, `G` bound the means of `σ ≥ Σs`, `Σd²`, `Σg²`, `U` that of the fixed rule's squared adjustments (`0` against own experience, `p = 1`), and `N` pays for
`s − t`. -/
theorem integral_loss_table_le {v : J → ℝ} {vm δ w₁ : ℝ} (hu : ∀ k l, ∑ j, u k j * u l j = if k = l then 1 else 0) {w : J → ℝ} (h1 : 0 < w₁) (hlo : ∀ j, w₁ ≤ w j)
    (hhi : ∀ j, (1 - δ) * w j ≤ w₁) (d0 : 0 ≤ δ) (d1 : δ < 1) (a : J → ℝ) (hv : ∀ j, 0 ≤ v j) (hvm : ∀ j, v j ≤ vm) (hm : 0 ≤ vm) (hκ : 0 ≤ κ) {t : J → Ω → ℝ}
    (hi : iIndepFun (fun j ω => (e j ω, t j ω)) P) (h2 : ∀ j, MemLp (e j) 2 P) (m0 : ∀ j, ∫ ω, e j ω ∂P = 0) (m2 : ∀ j, ∫ ω, e j ω ^ 2 ∂P = v j)
    (hq : ∀ j, MemLp (fun ω => e j ω ^ 2 - t j ω) 2 P) (t0 : ∀ j ω, 0 ≤ t j ω) (tm : ∀ j, ∫ ω, t j ω ∂P = v j) (m4 : ∀ j, ∫ ω, (e j ω ^ 2 - t j ω) ^ 2 ∂P ≤ κ * v j ^ 2)
    {s d g : J → Ω → ℝ} (s0 : ∀ j ω, 0 ≤ s j ω) {σ : Ω → ℝ} (iσ : Integrable σ P) (hσ : ∀ ω, ∑ j, s j ω ≤ σ ω) (d2 : ∀ j, MemLp (d j) 2 P) (g2 : ∀ j, MemLp (g j) 2 P) {S H G U : ℝ} (hS : ∫ ω, σ ω ∂P ≤ S)
    (hH : ∫ ω, ∑ j, d j ω ^ 2 ∂P ≤ H) (hG : ∫ ω, ∑ j, g j ω ^ 2 ∂P ≤ G) {ph : Ω → ℝ} (hph : ∀ ω, 0 ≤ ph ω ∧ ph ω ≤ 1) {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (hbest : ∀ ω, score w (fun j => ∑ k, u k j ^ 2) (fun j => a j + rest u (fun i => e i ω) j + d j ω) (fun j => s j ω) (ph ω)
      ≤ score w (fun j => ∑ k, u k j ^ 2) (fun j => a j + rest u (fun i => e i ω) j + d j ω) (fun j => s j ω) p)
    (hown : ∀ ω, score w (fun j => ∑ k, u k j ^ 2) (fun j => a j + rest u (fun i => e i ω) j + d j ω) (fun j => s j ω) (ph ω)
      ≤ score w (fun j => ∑ k, u k j ^ 2) (fun j => a j + rest u (fun i => e i ω) j + d j ω) (fun j => s j ω) 1)
    (hU : ∫ ω, ∑ j, (shrink w p j * (a j + rest u (fun i => e i ω) j + d j ω)) ^ 2 ∂P ≤ U)
    {N : Ω → ℝ} (iN : Integrable N P) (hN : ∀ ω, 2 * ∑ j, (shrink w (ph ω) j - shrink w p j) * (1 - ∑ k, u k j ^ 2) * (s j ω - t j ω) ≤ N ω) :
    ∫ ω, loss w (fun j => e j ω + g j ω) (fun j => a j + rest u (fun i => e i ω) j + d j ω) (ph ω) ∂P
      ≤ ∫ ω, loss w (fun j => e j ω + g j ω) (fun j => a j + rest u (fun i => e i ω) j + d j ω) p ∂P
        + 2 * (√(2 * S) + √(∑ j, v j) + √H) * √(vm * spreadCost δ) + 4 * √κ * √(vm * ∑ j, v j) + 6 * vm * Fintype.card q
        + ∫ ω, N ω ∂P + 2 * (√(∑ j, v j) * √H) + 2 * (√(2 * S) + √U) * √G := by
  have hw : ∀ j, 0 < w j := fun j => h1.trans_le (hlo j)
  set V := ∑ j, v j with hV
  set x : J → Ω → ℝ := fun j ω => a j + rest u (fun i => e i ω) j + d j ω with hx
  have x2 : ∀ j, MemLp (x j) 2 P := fun j =>
    ((memLp_const (a j)).add ((h2 j).sub (memLp_finsetSum univ fun k _ => (memLp_finsetSum univ fun i _ => (h2 i).const_mul (u k i)).const_mul _))).add (d2 j)
  -- the four sizes
  set A : Ω → ℝ := fun ω => √(2 * σ ω) with hA
  set E : Ω → ℝ := fun ω => √(∑ j, e j ω ^ 2) with hE
  set D : Ω → ℝ := fun ω => √(∑ j, d j ω ^ 2) with hD
  set C : Ω → ℝ := fun ω => √(∑ j, (shrink w p j * x j ω) ^ 2) with hC
  set K : Ω → ℝ := fun ω => √(∑ j, g j ω ^ 2) with hK
  have sq0 : ∀ f : J → ℝ, 0 ≤ ∑ j, f j ^ 2 := fun f => sum_nonneg fun j _ => sq_nonneg _
  have iS : Integrable (fun ω => 2 * σ ω) P := iσ.const_mul 2
  have S0 : ∀ ω, 0 ≤ 2 * σ ω := fun ω => mul_nonneg zero_le_two ((sum_nonneg fun j _ => s0 j ω).trans (hσ ω))
  have sA : ∀ ω, √(2 * ∑ j, s j ω) ≤ A ω := fun ω => Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hσ ω) zero_le_two)
  have A2 : MemLp A 2 P := by
    refine (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable iS.aestronglyMeasurable)).2 (iS.congr (.of_forall fun ω => ?_))
    simp only [Real.sq_sqrt (S0 ω)]
  have E2 : MemLp E 2 P := memLp_sqrt_sum_sq h2
  have D2 : MemLp D 2 P := memLp_sqrt_sum_sq d2
  have C2 : MemLp C 2 P := memLp_sqrt_sum_sq fun j => (x2 j).const_mul (shrink w p j)
  have K2 : MemLp K 2 P := memLp_sqrt_sum_sq g2
  have EA : ∫ ω, A ω ^ 2 ∂P ≤ 2 * S := by simp only [hA, Real.sq_sqrt (S0 _)]; rw [integral_const_mul]; linarith
  have EE : ∫ ω, E ω ^ 2 ∂P ≤ V := by
    simp only [hE, Real.sq_sqrt (sq0 _)]; rw [integral_finsetSum _ fun j _ => (h2 j).integrable_sq]; simp only [m2, hV, le_refl]
  have ED : ∫ ω, D ω ^ 2 ∂P ≤ H := by simpa only [hD, Real.sq_sqrt (sq0 _)] using hH
  have EC : ∫ ω, C ω ^ 2 ∂P ≤ U := by simpa only [hC, Real.sq_sqrt (sq0 _)] using hU
  have EK : ∫ ω, K ω ^ 2 ∂P ≤ G := by simpa only [hK, Real.sq_sqrt (sq0 _)] using hG
  have contr : ∀ b : J → ℝ, ∑ j, rest u b j ^ 2 ≤ ∑ j, b j ^ 2 := fun b => by rw [sum_sq_rest hu]; linarith [sum_nonneg fun k (_ : k ∈ univ) => sq_nonneg (∑ i, u k i * b i)]
  have EY := integral_add_sq_le (A2.add E2) D2 ((integral_add_sq_le A2 E2 EA EE)) ED
  have iED := (integrable_mul₂ E2 D2).const_mul 2
  have iAK := (integrable_mul₂ (A2.add C2) K2).const_mul 2
  simp only [Pi.add_apply] at iAK
  have key := integral_loss_path_le (F := fun ω => N ω + 2 * (E ω * D ω) + 2 * ((A ω + C ω) * K ω)) hu h1 hlo hhi d0 d1 a hv hvm hm hκ hi h2 m0 m2 hq t0 tm m4 d2 g2 hph hbest ((A2.add E2).add D2) EY
    (fun ω => (sqrt_shrink_level_le (lev_le_one hu) contr hw a (fun j => e j ω) (fun j => d j ω) (fun j => s0 j ω) (hph ω).1 (hph ω).2 (hown ω)).trans
      (add_le_add_left (add_le_add_left (sA ω) _) _))
    (integrable_add₂ (integrable_add₂ iN iED) iAK) fun ω => by
      have c0 := shrink_nonneg hw (hph ω).1 (hph ω).2
      have c1 := shrink_le_one hw (hph ω).1 (hph ω).2
      have q0 := shrink_nonneg hw p0 p1
      have q1 := shrink_le_one hw p0 p1
      have cs : ∀ f g : J → ℝ, |∑ j, f j * g j| ≤ √(∑ j, f j ^ 2) * √(∑ j, g j ^ 2) := fun f g =>
        abs_le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt (sq0 _), Real.sq_sqrt (sq0 _)]; exact sum_mul_sq_le_sq_mul_sq _ _ _) (by positivity)
      have b1 : -∑ j, (shrink w (ph ω) j - shrink w p j) * e j ω * d j ω ≤ E ω * D ω := by
        have k := cs (fun j => (shrink w (ph ω) j - shrink w p j) * e j ω) fun j => d j ω
        have k2 : √(∑ j, ((shrink w (ph ω) j - shrink w p j) * e j ω) ^ 2) ≤ E ω := by
          refine Real.sqrt_le_sqrt (sum_le_sum fun j _ => ?_)
          rw [mul_pow]; refine mul_le_of_le_one_left (sq_nonneg _) ?_
          rw [sq_le_one_iff_abs_le_one, abs_le]; constructor <;> linarith [c0 j, c1 j, q0 j, q1 j]
        have k3 := mul_le_mul_of_nonneg_right k2 (Real.sqrt_nonneg (∑ j, d j ω ^ 2))
        linarith [neg_abs_le (∑ j, (shrink w (ph ω) j - shrink w p j) * e j ω * d j ω)]
      have b2 : -∑ j, shrink w (ph ω) j * x j ω * g j ω ≤ A ω * K ω := by
        have k := cs (fun j => shrink w (ph ω) j * x j ω) fun j => g j ω
        have k2 : √(∑ j, (shrink w (ph ω) j * x j ω) ^ 2) ≤ A ω :=
          (Real.sqrt_le_sqrt (sum_shrink_sq_le hw (fun j => sum_nonneg fun _ _ => sq_nonneg _) (lev_le_one hu) (fun j => s0 j ω) (hph ω).1 (hph ω).2 (hown ω))).trans (sA ω)
        have k3 := mul_le_mul_of_nonneg_right k2 (Real.sqrt_nonneg (∑ j, g j ω ^ 2))
        linarith [neg_abs_le (∑ j, shrink w (ph ω) j * x j ω * g j ω)]
      have b3 : ∑ j, shrink w p j * x j ω * g j ω ≤ C ω * K ω := (le_abs_self _).trans (cs (fun j => shrink w p j * x j ω) fun j => g j ω)
      have e1 : ∑ j, (shrink w (ph ω) j - shrink w p j) * ((1 - ∑ k, u k j ^ 2) * (s j ω - t j ω) - e j ω * d j ω - g j ω * (a j + rest u (fun i => e i ω) j + d j ω))
          = ∑ j, (shrink w (ph ω) j - shrink w p j) * (1 - ∑ k, u k j ^ 2) * (s j ω - t j ω) - ∑ j, (shrink w (ph ω) j - shrink w p j) * e j ω * d j ω
            - ∑ j, shrink w (ph ω) j * x j ω * g j ω + ∑ j, shrink w p j * x j ω * g j ω := by
        rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by simp only [hx]; ring
      rw [e1]
      linarith [hN ω]
  have k1 := integral_mul_le_sqrt E2 D2 EE ED
  have k2 := integral_mul_le_sqrt (A2.add C2) K2 (integral_add_sq_le A2 C2 EA EC) EK
  rw [Real.sqrt_sq (by positivity)] at k2
  rw [integral_add (integrable_add₂ iN iED) iAK, integral_add iN iED, integral_const_mul, integral_const_mul, Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at key
  simp only [Pi.add_apply] at k2 key ⊢
  linarith

/-! ### In volumes -/

omit [DecidableEq q] in
lemma rest_add (u : q → J → ℝ) (b c : J → ℝ) (j : J) : rest u (fun i => b i + c i) j = rest u b j + rest u c j := by
  simp only [rest, mul_add, sum_add_distrib]; ring

section Volumes
variable [Nonempty J] {w : J → ℝ}

/-- The table in own-noise units: levels, independent noise `ε`, any other error `η`. -/
lemma volCol_table (hw : ∀ j, 0 < w j) (m ε η : J → ℝ) (j : J) :
    √(w j) * (m j - wAvg w m) + rest (volCol w) (fun i => √(w i) * ε i) j + rest (volCol w) (fun i => √(w i) * η i) j
      = √(w j) * ((m j + ε j + η j) - wAvg w fun i => m i + ε i + η i) := by
  have := volCol_rest hw m (fun i => ε i + η i) j
  simp only [mul_add, ← add_assoc] at this ⊢
  rw [← this, rest_add]; ring

lemma score_table (hw : ∀ j, 0 < w j) (m ε η s : J → ℝ) (p : ℝ) :
    score w (fun j => ∑ k, volCol w k j ^ 2) (fun j => √(w j) * (m j - wAvg w m) + rest (volCol w) (fun i => √(w i) * ε i) j + rest (volCol w) (fun i => √(w i) * η i) j) s p
      = ownScore w (fun j => m j + ε j + η j) s p := by
  simp only [score, ownScore, volCol_table hw, volCol_sq hw, rateP]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  nth_rewrite 2 [← Real.sq_sqrt (hw j).le]; ring

/-- The loss against any target `b`. -/
lemma loss_table (hw : ∀ j, 0 < w j) (m ε η b : J → ℝ) (p : ℝ) :
    loss w (fun j => √(w j) * ε j + √(w j) * (m j + η j - b j)) (fun j => √(w j) * (m j - wAvg w m) + rest (volCol w) (fun i => √(w i) * ε i) j + rest (volCol w) (fun i => √(w i) * η i) j) p
      = ∑ j, w j * (rateP w (fun j => m j + ε j + η j) (wAvg w fun j => m j + ε j + η j) p j - b j) ^ 2 := by
  simp only [loss, volCol_table hw, rateP]
  refine sum_congr rfl fun j _ => ?_
  conv_rhs => rw [← Real.sq_sqrt (hw j).le]
  ring

/-- **The price of choosing `k` on a table with an error in it, in volumes.** Own mean `y = m + ε + η`: `m` the level behind the table, `ε` independent noise of variance `v/w` with own estimate `t`, `η` any
other error (mean of `Σwη²` at most `H`). The rates aim at `b`, which may be random and need not be `m`; `G` bounds the mean of `Σw(m + η − b)²`. `s` the noise numbers used, `S` bounds their mean total (that of `σ ≥ Σs`). `p = 1` is
own experience, with `U = 0`. -/
theorem integral_table_price_le {m v : J → ℝ} {vm δ w₁ : ℝ} (h1 : 0 < w₁) (hlo : ∀ j, w₁ ≤ w j) (hhi : ∀ j, (1 - δ) * w j ≤ w₁) (d0 : 0 ≤ δ) (d1 : δ < 1)
    (hv : ∀ j, 0 ≤ v j) (hvm : ∀ j, v j ≤ vm) (hm : 0 ≤ vm) (hκ : 0 ≤ κ) {ε t : J → Ω → ℝ} (hi : iIndepFun (fun j ω => (ε j ω, t j ω)) P) (h2 : ∀ j, MemLp (ε j) 2 P)
    (m0 : ∀ j, ∫ ω, ε j ω ∂P = 0) (m2 : ∀ j, ∫ ω, ε j ω ^ 2 ∂P = v j / w j) (hq : ∀ j, MemLp (fun ω => w j * ε j ω ^ 2 - t j ω) 2 P) (t0 : ∀ j ω, 0 ≤ t j ω)
    (tm : ∀ j, ∫ ω, t j ω ∂P = v j) (m4 : ∀ j, ∫ ω, (w j * ε j ω ^ 2 - t j ω) ^ 2 ∂P ≤ κ * v j ^ 2)
    {s η b : J → Ω → ℝ} (s0 : ∀ j ω, 0 ≤ s j ω) {σ : Ω → ℝ} (iσ : Integrable σ P) (hσ : ∀ ω, ∑ j, s j ω ≤ σ ω) (η2 : ∀ j, MemLp (η j) 2 P) (b2 : ∀ j, MemLp (b j) 2 P) {S H G U : ℝ} (hS : ∫ ω, σ ω ∂P ≤ S)
    (hH : ∫ ω, ∑ j, w j * η j ω ^ 2 ∂P ≤ H) (hG : ∫ ω, ∑ j, w j * (m j + η j ω - b j ω) ^ 2 ∂P ≤ G) {ph : Ω → ℝ} (hph : ∀ ω, 0 ≤ ph ω ∧ ph ω ≤ 1) {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (hbest : ∀ ω, ownScore w (fun j => m j + ε j ω + η j ω) (fun j => s j ω) (ph ω) ≤ ownScore w (fun j => m j + ε j ω + η j ω) (fun j => s j ω) p)
    (hown : ∀ ω, ownScore w (fun j => m j + ε j ω + η j ω) (fun j => s j ω) (ph ω) ≤ ownScore w (fun j => m j + ε j ω + η j ω) (fun j => s j ω) 1)
    (hU : ∫ ω, ∑ j, w j * (m j + ε j ω + η j ω - rateP w (fun j => m j + ε j ω + η j ω) (wAvg w fun j => m j + ε j ω + η j ω) p j) ^ 2 ∂P ≤ U)
    {N : Ω → ℝ} (iN : Integrable N P) (hN : ∀ ω, 2 * ∑ j, (shrink w (ph ω) j - shrink w p j) * (1 - w j / ∑ i, w i) * (s j ω - t j ω) ≤ N ω) :
    ∫ ω, ∑ j, w j * (rateP w (fun j => m j + ε j ω + η j ω) (wAvg w fun j => m j + ε j ω + η j ω) (ph ω) j - b j ω) ^ 2 ∂P
      ≤ ∫ ω, ∑ j, w j * (rateP w (fun j => m j + ε j ω + η j ω) (wAvg w fun j => m j + ε j ω + η j ω) p j - b j ω) ^ 2 ∂P
        + 2 * (√(2 * S) + √(∑ j, v j) + √H) * √(vm * spreadCost δ) + 4 * √κ * √(vm * ∑ j, v j) + 6 * vm
        + ∫ ω, N ω ∂P + 2 * (√(∑ j, v j) * √H) + 2 * (√(2 * S) + √U) * √G := by
  have hw : ∀ j, 0 < w j := fun j => h1.trans_le (hlo j)
  have sq' : ∀ j, √(w j) ^ 2 = w j := fun j => Real.sq_sqrt (hw j).le
  have hu := volCol_orth hw
  have η2' : ∀ j, MemLp (fun ω => √(w j) * η j ω) 2 P := fun j => (η2 j).const_mul _
  have d2 : ∀ j, MemLp (fun ω => rest (volCol w) (fun i => √(w i) * η i ω) j) 2 P := fun j =>
    (η2' j).sub (memLp_finsetSum univ fun k _ => (memLp_finsetSum univ fun i _ => (η2' i).const_mul (volCol w k i)).const_mul _)
  have key := integral_loss_table_le (u := volCol w) (e := fun j ω => √(w j) * ε j ω) (t := t) (s := s) (d := fun j ω => rest (volCol w) (fun i => √(w i) * η i ω) j)
    (g := fun j ω => √(w j) * (m j + η j ω - b j ω)) (ph := ph) (p := p) (S := S) (H := H) (G := G) (U := U) hu h1 hlo hhi d0 d1
    (fun j => √(w j) * (m j - wAvg w m)) hv hvm hm hκ (hi.comp (fun j y => (√(w j) * y.1, y.2)) fun j => by fun_prop)
    (fun j => (h2 j).const_mul _) (fun j => by rw [integral_const_mul, m0, mul_zero])
    (fun j => by simp only [mul_pow, sq']; rw [integral_const_mul, m2, mul_div_cancel₀ _ (hw j).ne']) (fun j => by simpa only [mul_pow, sq'] using hq j) t0 tm
    (fun j => by simpa only [mul_pow, sq'] using m4 j) s0 iσ hσ d2 (fun j => (((memLp_const _).add (η2 j)).sub (b2 j)).const_mul _) hS ?_ (by simpa only [mul_pow, sq'] using hG) hph p0 p1
    (fun ω => by rw [score_table hw, score_table hw]; exact hbest ω) (fun ω => by rw [score_table hw, score_table hw]; exact hown ω) ?_ iN
    fun ω => by simpa only [volCol_sq hw] using hN ω
  · simpa only [loss_table hw, Fintype.card_unit, Nat.cast_one, mul_one] using key
  · refine (integral_mono (integrable_finsetSum _ fun j _ => (d2 j).integrable_sq) (integrable_finsetSum _ fun j _ => (η2 j).integrable_sq.const_mul (w j)) fun ω => ?_).trans hH
    have := sum_sq_rest hu fun i => √(w i) * η i ω
    simp only [mul_pow, sq'] at this
    simp only [this]
    linarith [sum_nonneg fun k (_ : k ∈ univ) => sq_nonneg (∑ i, volCol w k i * (√(w i) * η i ω))]
  · refine le_trans (le_of_eq ?_) hU
    refine integral_congr_ae (.of_forall fun ω => sum_congr rfl fun j _ => ?_)
    simp only [volCol_table hw, rateP]
    conv_rhs => rw [← sq' j]
    ring

/-- The rates `r` with one constant added, so that they pay for the same total as own experience `y`. -/
noncomputable def balanced (w y r : J → ℝ) (j : J) : ℝ := r j + (∑ i, w i * (y i - r i)) / ∑ i, w i

omit [Nonempty J] in
lemma sum_balanced {w : J → ℝ} (hW : ∑ j, w j ≠ 0) (y r : J → ℝ) : ∑ j, w j * balanced w y r j = ∑ j, w j * y j := by
  simp only [balanced, mul_add, sum_add_distrib, ← sum_mul, mul_sub, sum_sub_distrib]; field_simp; ring

omit [Nonempty J] in
/-- **In every data set**: after balancing, an error `γ` that all cohorts share costs credibility nothing beyond what it costs own experience: only `γ − γ̄` meets the adjustments. `E` is any split of own
experience's error `ε + γ`, own experience `y = b + ε + γ`. -/
lemma balanced_loss_shift_le {w : J → ℝ} (hW : 0 < ∑ j, w j) (b ε γ r : J → ℝ) :
    ∑ j, w j * (balanced w (fun j => b j + ε j + γ j) r j - b j) ^ 2 ≤ ∑ j, w j * (b j + ε j + γ j - b j) ^ 2
      + (∑ j, w j * (r j - (b j + wAvg w γ)) ^ 2 - ∑ j, w j * (b j + ε j + γ j - (b j + wAvg w γ)) ^ 2) + (∑ j, w j * ε j) ^ 2 / ∑ i, w i := by
  set W := ∑ j, w j with hWd
  set d : J → ℝ := fun j => b j + ε j + γ j - r j with hd
  have er : ∀ j, r j = b j + ε j + γ j - d j := fun j => by simp only [hd]; ring
  set D := (∑ j, w j * d j) / W with hD
  set z := wAvg w γ with hz
  set X := ∑ j, w j * ε j with hX
  have hDW : ∑ j, w j * d j = D * W := (div_mul_cancel₀ _ hW.ne').symm
  have hm : ∑ j, w j * γ j = z * W := by simp only [hz, wAvg]; rw [div_mul_cancel₀ _ hW.ne']
  have e1 : ∀ j, w j * (balanced w (fun j => b j + ε j + γ j) r j - b j) ^ 2 = w j * (b j + ε j + γ j - b j) ^ 2 + (w j * (r j - (b j + z)) ^ 2 - w j * (b j + ε j + γ j - (b j + z)) ^ 2)
      - 2 * z * (w j * d j) + 2 * D * (w j * ε j) + 2 * D * (w j * γ j) + D ^ 2 * w j - 2 * D * (w j * d j) := fun j => by
    have : balanced w (fun j => b j + ε j + γ j) r j = r j + D := rfl
    rw [this, er]; ring
  simp only [e1, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [hm, hDW, ← hWd, ← hX]
  have : 2 * D * X - W * D ^ 2 ≤ X ^ 2 / W := by
    rw [le_div_iff₀ hW]; nlinarith [sq_nonneg (X - W * D)]
  linarith

/-- **The same with the total kept.** One constant is added to the chosen rates so that they pay for the total of own experience. `G` now bounds only what differs *between* cohorts: the mean of `Σw(γ − γ̄)²`,
`γ = m + η − b`. The comparison is with own experience. -/
theorem balanced_table_price_le {m v : J → ℝ} {vm δ w₁ : ℝ} (h1 : 0 < w₁) (hlo : ∀ j, w₁ ≤ w j) (hhi : ∀ j, (1 - δ) * w j ≤ w₁) (d0 : 0 ≤ δ) (d1 : δ < 1)
    (hv : ∀ j, 0 ≤ v j) (hvm : ∀ j, v j ≤ vm) (hm : 0 ≤ vm) (hκ : 0 ≤ κ) {ε t : J → Ω → ℝ} (hi : iIndepFun (fun j ω => (ε j ω, t j ω)) P) (h2 : ∀ j, MemLp (ε j) 2 P)
    (m0 : ∀ j, ∫ ω, ε j ω ∂P = 0) (m2 : ∀ j, ∫ ω, ε j ω ^ 2 ∂P = v j / w j) (hq : ∀ j, MemLp (fun ω => w j * ε j ω ^ 2 - t j ω) 2 P) (t0 : ∀ j ω, 0 ≤ t j ω)
    (tm : ∀ j, ∫ ω, t j ω ∂P = v j) (m4 : ∀ j, ∫ ω, (w j * ε j ω ^ 2 - t j ω) ^ 2 ∂P ≤ κ * v j ^ 2)
    {s η b : J → Ω → ℝ} (s0 : ∀ j ω, 0 ≤ s j ω) {σ : Ω → ℝ} (iσ : Integrable σ P) (hσ : ∀ ω, ∑ j, s j ω ≤ σ ω) (η2 : ∀ j, MemLp (η j) 2 P) (b2 : ∀ j, MemLp (b j) 2 P) {S H G : ℝ} (hS : ∫ ω, σ ω ∂P ≤ S)
    (hH : ∫ ω, ∑ j, w j * η j ω ^ 2 ∂P ≤ H) (hG : ∫ ω, ∑ j, w j * (m j + η j ω - b j ω - wAvg w fun j => m j + η j ω - b j ω) ^ 2 ∂P ≤ G)
    {ph : Ω → ℝ} (mp : Measurable ph) (hph : ∀ ω, 0 ≤ ph ω ∧ ph ω ≤ 1)
    (hown : ∀ ω, ownScore w (fun j => m j + ε j ω + η j ω) (fun j => s j ω) (ph ω) ≤ ownScore w (fun j => m j + ε j ω + η j ω) (fun j => s j ω) 1)
    {N : Ω → ℝ} (iN : Integrable N P) (hN : ∀ ω, 2 * ∑ j, shrink w (ph ω) j * (1 - w j / ∑ i, w i) * (s j ω - t j ω) ≤ N ω) :
    ∫ ω, ∑ j, w j * (balanced w (fun j => m j + ε j ω + η j ω) (rateP w (fun j => m j + ε j ω + η j ω) (wAvg w fun j => m j + ε j ω + η j ω) (ph ω)) j - b j ω) ^ 2 ∂P
      ≤ ∫ ω, ∑ j, w j * (m j + ε j ω + η j ω - b j ω) ^ 2 ∂P
        + 2 * (√(2 * S) + √(∑ j, v j) + √H) * √(vm * spreadCost δ) + 4 * √κ * √(vm * ∑ j, v j) + 7 * vm
        + ∫ ω, N ω ∂P + 2 * (√(∑ j, v j) * √H) + 2 * √(2 * S) * √G := by
  have hw : ∀ j, 0 < w j := fun j => h1.trans_le (hlo j)
  have W0 : 0 < ∑ j, w j := sum_pos (fun j _ => hw j) univ_nonempty
  have h11 : ∀ j, shrink w 1 j = 0 := fun j => by simp [shrink]
  set y : J → Ω → ℝ := fun j ω => m j + ε j ω + η j ω with hy
  have y2 : ∀ j, MemLp (y j) 2 P := fun j => ((memLp_const _).add (h2 j)).add (η2 j)
  have avg2 : ∀ {f : J → Ω → ℝ}, (∀ j, MemLp (f j) 2 P) → MemLp (fun ω => wAvg w fun j => f j ω) 2 P := fun {f} hf => by
    simpa only [wAvg, div_eq_mul_inv, mul_comm _ (_ : ℝ)⁻¹] using (memLp_finsetSum univ fun j _ => (hf j).const_mul (w j)).const_mul (∑ j, w j)⁻¹
  set γ : J → Ω → ℝ := fun j ω => m j + η j ω - b j ω with hγ
  have γ2 : ∀ j, MemLp (γ j) 2 P := fun j => ((memLp_const _).add (η2 j)).sub (b2 j)
  set r : Ω → J → ℝ := fun ω => rateP w (fun j => y j ω) (wAvg w fun j => y j ω) (ph ω) with hr
  have rm : ∀ j, MemLp (fun ω => r ω j) 2 P := fun j => by
    have mc : Measurable fun ω => shrink w (ph ω) j := by unfold shrink; fun_prop
    refine (y2 j).sub (((y2 j).sub (avg2 y2)).mono (mc.aestronglyMeasurable.mul ((y2 j).sub (avg2 y2)).aestronglyMeasurable) (.of_forall fun ω => ?_))
    simp only [norm_mul, Real.norm_eq_abs, Pi.sub_apply]
    refine mul_le_of_le_one_left (abs_nonneg _) ?_
    rw [abs_of_nonneg (shrink_nonneg hw (hph ω).1 (hph ω).2 j)]; exact shrink_le_one hw (hph ω).1 (hph ω).2 j
  have b2' : ∀ j, MemLp (fun ω => b j ω + wAvg w fun j => γ j ω) 2 P := fun j => (b2 j).add (avg2 γ2)
  have own1 : ∀ ω j, rateP w (fun j => m j + ε j ω + η j ω) (wAvg w fun j => m j + ε j ω + η j ω) 1 j = m j + ε j ω + η j ω := fun ω j => by rw [rateP, h11]; ring
  have base := integral_table_price_le (m := m) (s := s) (η := η) (b := fun j ω => b j ω + wAvg w fun j => γ j ω) (S := S) (H := H) (G := G) (U := 0) (ph := ph) (p := 1)
    h1 hlo hhi d0 d1 hv hvm hm hκ hi h2 m0 m2 hq t0 tm m4 s0 iσ hσ η2 b2' hS hH (by simpa only [hγ, ← sub_sub] using hG) hph zero_le_one le_rfl hown hown
    (by simp only [own1]; simp) iN fun ω => by simpa only [h11, sub_zero] using hN ω
  simp only [own1, Real.sqrt_zero, add_zero] at base
  have hie : iIndepFun ε P := hi.comp (fun _ y => y.1) fun j => by fun_prop
  have E2 : MemLp (fun ω => ∑ i, w i * ε i ω) 2 P := memLp_finsetSum univ fun i _ => (h2 i).const_mul _
  have Ev : ∫ ω, (∑ i, w i * ε i ω) ^ 2 ∂P = ∑ i, w i * v i := by
    have k1 : ∀ ω, (∑ i, w i * ε i ω) ^ 2 = ∑ j, w j * ((∑ i, w i * ε i ω) * ε j ω) := fun ω => by
      rw [sq, mul_sum]; exact sum_congr rfl fun j _ => by ring
    simp only [k1]
    rw [integral_finsetSum _ fun j _ => (integrable_mul₂ E2 (h2 j)).const_mul _]
    simp only [integral_const_mul, integral_lin_mul_own hie h2 m0 m2]
    exact sum_congr rfl fun j _ => by rw [mul_div_cancel₀ _ (hw j).ne']
  have Eb : ∫ ω, (∑ i, w i * ε i ω) ^ 2 / ∑ i, w i ∂P ≤ vm := by
    rw [integral_div, Ev, div_le_iff₀ W0, mul_sum]
    exact sum_le_sum fun j _ => by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hvm j) (hw j).le
  have i1 : Integrable (fun ω => ∑ j, w j * (y j ω - b j ω) ^ 2) P := integrable_finsetSum _ fun j _ => ((y2 j).sub (b2 j)).integrable_sq.const_mul _
  have i2 : Integrable (fun ω => ∑ j, w j * (r ω j - (b j ω + wAvg w fun j => γ j ω)) ^ 2) P := integrable_finsetSum _ fun j _ => ((rm j).sub (b2' j)).integrable_sq.const_mul _
  have i3 : Integrable (fun ω => ∑ j, w j * (y j ω - (b j ω + wAvg w fun j => γ j ω)) ^ 2) P := integrable_finsetSum _ fun j _ => ((y2 j).sub (b2' j)).integrable_sq.const_mul _
  have i5 : Integrable (fun ω => (∑ i, w i * ε i ω) ^ 2 / ∑ i, w i) P := E2.integrable_sq.div_const _
  have i12 := integrable_add₂ i1 (integrable_sub₂ i2 i3)
  refine (integral_mono_of_nonneg (.of_forall fun ω => sum_nonneg fun j _ => mul_nonneg (hw j).le (sq_nonneg _)) (integrable_add₂ i12 i5) (.of_forall fun ω => ?_)).trans ?_
  · have k := balanced_loss_shift_le W0 (fun j => b j ω) (fun j => ε j ω) (fun j => γ j ω) (r ω)
    have e : ∀ j, b j ω + ε j ω + γ j ω = y j ω := fun j => by simp only [hγ, hy]; ring
    simp only [e] at k
    exact k
  · rw [integral_add i12 i5, integral_add i1 (integrable_sub₂ i2 i3), integral_sub i2 i3]
    simp only [hr, hy] at base ⊢
    linarith

end Volumes

end Credibility.KPrice
