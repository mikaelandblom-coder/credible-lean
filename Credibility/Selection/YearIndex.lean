import Credibility.Selection.RobustTable
/-!
# A new multiplying shock every year, removed by an index (Finding 184)

Claims per volume `x j t = f t·μ j + ξ j t`, `f t` a factor common to all cohorts, new each year. Weights `q` that do not change over the years give a `basket`, so that a change of mix does not enter; each cell is divided by
its year's basket, floored at `1/Γ` of the reference `Q`.
* `others_error_le`: a basket without the cohort itself leaves in a cell a mean square of at most `Γ²·Var(basket)·(level² + noise)`, any claims law with a variance.
* `all_error_le`: the same, doubled, for the basket of all cohorts, plus `2Γ²` times the mean of (the cell's share of the basket)² times (its noise)².
* `index_price_le`: the rule of `robust_balanced_le` on the indexed table, with everything in given numbers.
* `exists_unit_vectors`: the noise numbers' vectors have length one if and only if no year holds more than half of the cohort's volume.
-/

open Finset MeasureTheory ProbabilityTheory

open Credibility.SpreadPrice (wAvg)

namespace Credibility.KPrice

/-! ### Vectors for the years -/

/-- Three sides, none longer than the other two together, close to a triangle: unit vectors with `Σ side·vector = 0`. -/
lemma exists_triangle {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (a : A ≤ B + C) (b : B ≤ A + C) (c : C ≤ A + B) :
    ∃ x : Fin 3 → Fin 2 → ℝ, (∀ i, ∑ l, x i l ^ 2 = 1) ∧ ∀ l, A * x 0 l + B * x 1 l + C * x 2 l = 0 := by
  rcases hA.eq_or_lt with h | hA'
  · subst h
    have e : B = C := by linarith
    refine ⟨![![1, 0], ![1, 0], ![-1, 0]], ?_, ?_⟩
    · intro i; fin_cases i <;> simp
    · intro l; fin_cases l <;> simp [e]
  rcases hB.eq_or_lt with h | hB'
  · subst h
    have e : A = C := by linarith
    refine ⟨![![1, 0], ![1, 0], ![-1, 0]], ?_, ?_⟩
    · intro i; fin_cases i <;> simp
    · intro l; fin_cases l <;> simp [e]
  set r := (C ^ 2 - A ^ 2 - B ^ 2) / (2 * A * B) with hr
  have r1 : r ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one, abs_le, hr, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    constructor <;> nlinarith
  have er : 2 * A * B * r = C ^ 2 - A ^ 2 - B ^ 2 := by rw [hr]; field_simp
  have sr := Real.sq_sqrt (sub_nonneg.2 r1)
  rcases hC.eq_or_lt with h | hC'
  · subst h
    have e : A = B := by linarith
    refine ⟨![![1, 0], ![-1, 0], ![1, 0]], ?_, ?_⟩
    · intro i; fin_cases i <;> simp
    · intro l; fin_cases l <;> simp [e]
  refine ⟨![![1, 0], ![r, √(1 - r ^ 2)], ![-(A + B * r) / C, -(B * √(1 - r ^ 2)) / C]], ?_, ?_⟩
  · intro i
    fin_cases i
    · simp
    · simp [Fin.sum_univ_two, sr]
    · simp only [Fin.sum_univ_two, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, div_pow, ← add_div]
      rw [div_eq_one_iff_eq (by positivity)]
      nlinarith
  · intro l; fin_cases l <;> simp <;> field_simp <;> ring

section Vectors
variable {T : Type*} [Fintype T] {π : T → ℝ}

/-- **If no year holds more than half of the volume** the years can be given vectors of length one whose volume-weighted sum is zero (three blocks of years are enough). -/
theorem exists_unit_vectors [DecidableEq T] (h0 : ∀ t, 0 ≤ π t) (h1 : ∑ t, π t = 1) (h : ∀ t, π t ≤ 1 / 2) :
    ∃ u : Fin 2 → T → ℝ, (∀ t, ∑ l, u l t ^ 2 = 1) ∧ ∀ l, ∑ t, u l t * π t = 0 := by
  -- the largest block with at most half
  obtain ⟨A, hA, best⟩ := exists_max_image ((univ : Finset T).powerset.filter fun A => ∑ t ∈ A, π t ≤ 1 / 2) (fun A => ∑ t ∈ A, π t) ⟨∅, by simp⟩
  simp only [mem_filter, mem_powerset, subset_univ, true_and] at hA best
  have split := sum_add_sum_compl A π
  by_cases ex : ∃ a ∈ Aᶜ, 0 < π a
  · obtain ⟨a, ha, a0⟩ := ex
    have ha' : a ∉ A := by simpa using ha
    have big : 1 / 2 < ∑ t ∈ insert a A, π t := by
      by_contra k
      have := best _ (not_lt.1 k)
      rw [sum_insert ha'] at this; linarith
    rw [sum_insert ha'] at big
    have split2 := add_sum_erase Aᶜ π ha
    set a₁ := ∑ t ∈ A, π t
    set a₃ := ∑ t ∈ Aᶜ.erase a, π t with h3
    have p1 : 0 ≤ a₁ := sum_nonneg fun t _ => h0 t
    have p3 : 0 ≤ a₃ := sum_nonneg fun t _ => h0 t
    obtain ⟨x, x1, x0⟩ := exists_triangle p1 a0.le p3 (by linarith) (by linarith [h a]) (by linarith)
    refine ⟨fun l t => if t ∈ A then x 0 l else if t = a then x 1 l else x 2 l, fun t => ?_, fun l => ?_⟩
    · dsimp only; split_ifs <;> exact x1 _
    · rw [← x0 l, ← sum_add_sum_compl A, ← add_sum_erase Aᶜ _ ha, ← add_assoc]
      congr 1
      · congr 1
        · rw [sum_mul]; exact sum_congr rfl fun t ht => by simp [ht]; ring
        · simp [ha']; ring
      · rw [h3, mul_comm, mul_sum]
        refine sum_congr rfl fun t ht => ?_
        have := mem_erase.1 ht
        simp [this.1, mem_compl.1 this.2]
  · push Not at ex
    have : ∑ t ∈ Aᶜ, π t ≤ 0 := sum_nonpos ex
    linarith

omit [Fintype T] in
/-- **If one year holds more than half** no such vectors exist, in any dimension. -/
theorem no_unit_vectors [Fintype T] [DecidableEq T] {L : Type*} [Fintype L] (h0 : ∀ t, 0 ≤ π t) (h1 : ∑ t, π t = 1) {a : T} (h : 1 / 2 < π a) {u : L → T → ℝ} (hu : ∀ t, ∑ l, u l t ^ 2 = 1) :
    ¬ ∀ l, ∑ t, u l t * π t = 0 := by
  intro z
  have k1 : ∑ t, π t * ∑ l, u l a * u l t = 0 := by
    have : ∑ t, π t * ∑ l, u l a * u l t = ∑ l, u l a * ∑ t, u l t * π t := by
      simp only [mul_sum]; rw [sum_comm]; exact sum_congr rfl fun l _ => sum_congr rfl fun t _ => by ring
    simp [this, z]
  have k2 : ∀ t, -π t ≤ π t * ∑ l, u l a * u l t := fun t => by
    have : (∑ l, u l a * u l t) ^ 2 ≤ 1 := by have := sum_mul_sq_le_sq_mul_sq univ (fun l => u l a) fun l => u l t; rwa [hu, hu, one_mul] at this
    nlinarith [(abs_le.1 ((sq_le_one_iff_abs_le_one _).1 this)).1, h0 t]
  rw [← add_sum_erase univ _ (mem_univ a)] at k1 h1
  have k3 := sum_le_sum fun t (_ : t ∈ univ.erase a) => k2 t
  simp only [sum_neg_distrib, ← sq, hu, mul_one] at k1 k3
  linarith

end Vectors

/-! ### The error an estimated index leaves -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- One over a number not let below `1/Γ`, instead of one over `r`. -/
lemma index_abs_le {r Γ : ℝ} (hΓ : 0 < Γ) (hr : 1 / Γ ≤ r) (s : ℝ) : |1 / max s (1 / Γ) - 1 / r| ≤ Γ * (1 / r) * |s - r| := by
  have g0 : 0 < 1 / Γ := by positivity
  have r0 : 0 < r := g0.trans_le hr
  have M0 : 0 < max s (1 / Γ) := g0.trans_le (le_max_right _ _)
  have e : 1 / max s (1 / Γ) - 1 / r = (r - max s (1 / Γ)) * (1 / max s (1 / Γ)) * (1 / r) := by field_simp
  have k1 : |r - max s (1 / Γ)| ≤ |s - r| := by
    have := abs_max_sub_max_le_abs r s (1 / Γ)
    rwa [max_eq_left hr, abs_sub_comm r s] at this
  have k2 : 1 / max s (1 / Γ) ≤ Γ := by rw [div_le_iff₀ M0]; have := mul_le_mul_of_nonneg_left (le_max_right s (1 / Γ)) hΓ.le; rwa [mul_one_div_cancel hΓ.ne'] at this
  rw [e, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / r), abs_of_pos (by positivity : 0 < 1 / max s (1 / Γ))]
  have := mul_le_mul k1 k2 (by positivity) (abs_nonneg _)
  have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ 1 / r)
  linarith

/-- **One cell.** `S` the basket, right on average (`r`), independent of the cell's own claims `X`. Dividing by `max S (1/Γ)` instead of `r` leaves an error of mean square at most `Γ²·Var S·E(X/r)²`. -/
lemma index_error_le {S X : Ω → ℝ} (hS : MemLp S 2 P) (hX : MemLp X 2 P) (hi : IndepFun S X P) {r Γ : ℝ} (hΓ : 0 < Γ) (hr : 1 / Γ ≤ r) :
    MemLp (fun ω => (1 / max (S ω) (1 / Γ) - 1 / r) * X ω) 2 P
      ∧ ∫ ω, ((1 / max (S ω) (1 / Γ) - 1 / r) * X ω) ^ 2 ∂P ≤ Γ ^ 2 * (∫ ω, (S ω - r) ^ 2 ∂P) * ((1 / r) ^ 2 * ∫ ω, X ω ^ 2 ∂P) := by
  have g0 : 0 < 1 / Γ := by positivity
  have r0 : 0 < r := g0.trans_le hr
  have pt := index_abs_le hΓ hr
  have S2 : MemLp (fun ω => S ω - r) 2 P := hS.sub (memLp_const _)
  have ind : IndepFun (fun ω => (S ω - r) ^ 2) (fun ω => X ω ^ 2) P := hi.comp (φ := fun s => (s - r) ^ 2) (ψ := fun x => x ^ 2) (by fun_prop) (by fun_prop)
  have iprod : Integrable (fun ω => (S ω - r) ^ 2 * X ω ^ 2) P := ind.integrable_mul S2.integrable_sq hX.integrable_sq
  have Eprod : ∫ ω, (S ω - r) ^ 2 * X ω ^ 2 ∂P = (∫ ω, (S ω - r) ^ 2 ∂P) * ∫ ω, X ω ^ 2 ∂P :=
    ind.integral_fun_mul_eq_mul_integral S2.integrable_sq.aestronglyMeasurable hX.integrable_sq.aestronglyMeasurable
  have dom : ∀ ω, ((1 / max (S ω) (1 / Γ) - 1 / r) * X ω) ^ 2 ≤ (Γ * (1 / r)) ^ 2 * ((S ω - r) ^ 2 * X ω ^ 2) := fun ω => by
    have := pow_le_pow_left₀ (abs_nonneg _) (pt (S ω)) 2
    rw [sq_abs, mul_pow _ |_|, sq_abs] at this
    rw [mul_pow, ← mul_assoc]; exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  have meas : AEStronglyMeasurable (fun ω => (1 / max (S ω) (1 / Γ) - 1 / r) * X ω) P := by
    have h1 : AEMeasurable S P := hS.aestronglyMeasurable.aemeasurable
    have h2 : AEMeasurable X P := hX.aestronglyMeasurable.aemeasurable
    exact AEMeasurable.aestronglyMeasurable (by fun_prop)
  have L : MemLp (fun ω => (1 / max (S ω) (1 / Γ) - 1 / r) * X ω) 2 P := by
    refine (memLp_two_iff_integrable_sq meas).2 ((iprod.const_mul ((Γ * (1 / r)) ^ 2)).mono (meas.pow 2) (.of_forall fun ω => ?_))
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity)]; exact dom ω
  refine ⟨L, (integral_mono L.integrable_sq (iprod.const_mul _) dom).trans (le_of_eq ?_)⟩
  rw [integral_const_mul, Eprod]; ring

variable {J T L : Type*} [Fintype J] [Fintype T] [Fintype L]

/-- Both sizes of the table's error that `robust_balanced_le` asks for are at most the volume-weighted sum over the cells. -/
lemma row_error_le {w : ℝ} (hw : 0 ≤ w) {π : T → ℝ} (h0 : ∀ t, 0 ≤ π t) (h1 : ∑ t, π t = 1) {u : L → T → ℝ} (hu : ∀ t, ∑ l, u l t ^ 2 ≤ 1) (D : T → ℝ) :
    w * rowMean π D ^ 2 ≤ w * ∑ t, π t * D t ^ 2 ∧ cellScore w π u D ≤ w * ∑ t, π t * D t ^ 2 := by
  have cs : ∀ g : T → ℝ, (∑ t, π t * g t) ^ 2 ≤ ∑ t, π t * g t ^ 2 := fun g => by
    have := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (r := fun t => π t * g t) (f := π) (g := fun t => π t * g t ^ 2) (fun t _ => h0 t) (fun t _ => mul_nonneg (h0 t) (sq_nonneg _))
      fun t _ => le_of_eq (by ring)
    rwa [h1, one_mul] at this
  refine ⟨mul_le_mul_of_nonneg_left (cs D) hw, mul_le_mul_of_nonneg_left ?_ hw⟩
  calc ∑ l, (∑ t, u l t * (π t * D t)) ^ 2 = ∑ l, (∑ t, π t * (u l t * D t)) ^ 2 := sum_congr rfl fun l _ => by congr 1; exact sum_congr rfl fun t _ => by ring
    _ ≤ ∑ l, ∑ t, π t * (u l t * D t) ^ 2 := sum_le_sum fun l _ => cs fun t => u l t * D t
    _ = ∑ t, (∑ l, u l t ^ 2) * (π t * D t ^ 2) := by rw [sum_comm]; exact sum_congr rfl fun t _ => by rw [sum_mul]; exact sum_congr rfl fun l _ => by ring
    _ ≤ _ := sum_le_sum fun t _ => mul_le_of_le_one_left (mul_nonneg (h0 t) (sq_nonneg _)) (hu t)

omit [IsProbabilityMeasure P] in
/-- Differences between cohorts: an error `η` and a gap `g` to the target up to any common number `c`. -/
lemma centred_le [Nonempty J] {w : J → ℝ} (hw : ∀ j, 0 < w j) {η g : J → Ω → ℝ} {c : Ω → ℝ} (η2 : ∀ j, MemLp (η j) 2 P) (g2 : ∀ j, MemLp (fun ω => g j ω - c ω) 2 P) {H G : ℝ}
    (hH : ∫ ω, ∑ j, w j * η j ω ^ 2 ∂P ≤ H) (hG : ∫ ω, ∑ j, w j * (g j ω - c ω) ^ 2 ∂P ≤ G) :
    ∫ ω, ∑ j, w j * (η j ω + g j ω - wAvg w fun j => η j ω + g j ω) ^ 2 ∂P ≤ (√H + √G) ^ 2 := by
  have W0 : 0 < ∑ j, w j := sum_pos (fun j _ => hw j) univ_nonempty
  have sq' : ∀ j, √(w j) ^ 2 = w j := fun j => Real.sq_sqrt (hw j).le
  have m1 := memLp_sqrt_sum_sq fun j => (η2 j).const_mul (√(w j))
  have m2 := memLp_sqrt_sum_sq fun j => (g2 j).const_mul (√(w j))
  have n0 : ∀ f : J → ℝ, 0 ≤ ∑ j, w j * f j ^ 2 := fun f => sum_nonneg fun j _ => mul_nonneg (hw j).le (sq_nonneg _)
  simp only [mul_pow, sq'] at m1 m2
  have k := integral_add_sq_le m1 m2 (A := H) (B := G) (by simpa only [Real.sq_sqrt (n0 _)] using hH) (by simpa only [Real.sq_sqrt (n0 _)] using hG)
  refine le_trans (integral_mono_of_nonneg (.of_forall fun ω => n0 _) (m1.add m2).integrable_sq (.of_forall fun ω => ?_)) k
  simp only [Pi.add_apply]
  -- the average is the best constant
  have b1 : ∑ j, w j * (η j ω + g j ω - wAvg w fun j => η j ω + g j ω) ^ 2 ≤ ∑ j, w j * (η j ω + (g j ω - c ω)) ^ 2 := by
    set a := wAvg w fun j => η j ω + g j ω with ha
    have e : ∑ j, w j * (η j ω + g j ω) = a * ∑ j, w j := by rw [ha, wAvg, div_mul_cancel₀ _ W0.ne']
    have e2 : ∑ j, w j * (η j ω + (g j ω - c ω)) ^ 2 = ∑ j, w j * (η j ω + g j ω - a) ^ 2 + (∑ j, w j) * (a - c ω) ^ 2 + 2 * (a - c ω) * (∑ j, w j * (η j ω + g j ω) - a * ∑ j, w j) := by
      rw [mul_sub, mul_sum, mul_sum, mul_sum, sum_mul, ← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
    rw [e2, e]; nlinarith [mul_nonneg W0.le (sq_nonneg (a - c ω))]
  have b2 := sqrt_sum_sub_le (fun j => √(w j) * η j ω) fun j => -(√(w j) * (g j ω - c ω))
  have e3 : ∀ j, (√(w j) * η j ω - -(√(w j) * (g j ω - c ω))) ^ 2 = w j * (η j ω + (g j ω - c ω)) ^ 2 := fun j => by linear_combination (η j ω + (g j ω - c ω)) ^ 2 * sq' j
  simp only [e3, neg_sq, mul_pow, sq'] at b2
  have := pow_le_pow_left₀ (Real.sqrt_nonneg _) b2 2
  rw [Real.sq_sqrt (n0 _)] at this
  exact b1.trans this

/-! ### The whole rule -/

section Rule
variable [DecidableEq J] [Nonempty J]

/-- The table that `k` is chosen on: every cell over its index `S`, which is not let below `1/Γ`. -/
noncomputable def indexed (Γ : ℝ) (S x : T → ℝ) (t : T) : ℝ := 1 / max (S t) (1 / Γ) * x t

/-- A basket of cohorts `s` with weights `q` that do not change over the years: its claims per unit in one year, over the reference `Q`. -/
noncomputable def basket (q : J → ℝ) (Q : ℝ) (s : Finset J) (x : J → ℝ) : ℝ := ∑ i ∈ s, q i / Q * x i

omit [Fintype J] [DecidableEq J] [Nonempty J] in
/-- The basket of independent cohorts: its mean and its variance. -/
lemma basket_facts {ξ : J → Ω → ℝ} {σ2 : J → ℝ} (hJ : iIndepFun ξ P) (h2 : ∀ j, MemLp (ξ j) 2 P) (m0 : ∀ j, ∫ ω, ξ j ω ∂P = 0) (m2 : ∀ j, ∫ ω, ξ j ω ^ 2 ∂P = σ2 j) (μ q : J → ℝ) (Q : ℝ) (s : Finset J) :
    MemLp (fun ω => basket q Q s fun i => μ i + ξ i ω) 2 P ∧ ∫ ω, (basket q Q s (fun i => μ i + ξ i ω) - ∑ i ∈ s, q i / Q * μ i) ^ 2 ∂P = ∑ i ∈ s, (q i / Q) ^ 2 * σ2 i := by
  refine ⟨memLp_finsetSum _ fun i _ => ((memLp_const _).add (h2 i)).const_mul _, ?_⟩
  have e : ∀ ω, basket q Q s (fun i => μ i + ξ i ω) - ∑ i ∈ s, q i / Q * μ i = ∑ i ∈ s, q i / Q * ξ i ω := fun ω => by
    rw [basket, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
  simp only [e]
  exact (pairs_sq (x := fun i ω => q i / Q * ξ i ω) (τ := fun i => (q i / Q) ^ 2 * σ2 i) (hJ.comp (fun i y => q i / Q * y) fun i => by fun_prop) (fun i => (h2 i).const_mul _)
    (fun i => by rw [integral_const_mul, m0, mul_zero]) (fun i => by simp only [mul_pow]; rw [integral_const_mul, m2]) s).2.2.1

omit [IsProbabilityMeasure P] [Nonempty J] in
/-- The basket of the other cohorts is independent of the cohort. -/
lemma basket_indep {ξ : J → Ω → ℝ} (hJ : iIndepFun ξ P) (h2 : ∀ j, MemLp (ξ j) 2 P) (μ q : J → ℝ) (Q : ℝ) (j : J) :
    IndepFun (fun ω => basket q Q (univ.erase j) fun i => μ i + ξ i ω) (fun ω => μ j + ξ j ω) P := by
  have k := hJ.indepFun_finset₀ (univ.erase j) {j} (disjoint_singleton_right.2 (notMem_erase j _)) fun i => (h2 i).aestronglyMeasurable.aemeasurable
  have := k.comp (φ := fun y : ↥(univ.erase j) → ℝ => ∑ i : ↥(univ.erase j), q i / Q * (μ i + y i)) (ψ := fun y : ↥({j} : Finset J) → ℝ => μ j + y ⟨j, mem_singleton_self j⟩) (by fun_prop) (by fun_prop)
  have e : (fun ω => basket q Q (univ.erase j) fun i => μ i + ξ i ω) = (fun y : ↥(univ.erase j) → ℝ => ∑ i : ↥(univ.erase j), q i / Q * (μ i + y i)) ∘ fun ω i => ξ i ω := by
    ext ω; exact (sum_coe_sort (univ.erase j) fun i => q i / Q * (μ i + ξ i ω)).symm
  rw [e]; exact this

lemma cell_sq {ξ : Ω → ℝ} (h2 : MemLp ξ 2 P) (m0 : ∫ ω, ξ ω ∂P = 0) (μ : ℝ) : ∫ ω, (μ + ξ ω) ^ 2 ∂P = μ ^ 2 + ∫ ω, ξ ω ^ 2 ∂P := by
  have i1 := (h2.integrable one_le_two).const_mul (2 * μ)
  simp only [show ∀ ω, (μ + ξ ω) ^ 2 = μ ^ 2 + 2 * μ * ξ ω + ξ ω ^ 2 from fun ω => by ring]
  rw [integral_add (integrable_add₂ (integrable_const _) i1) h2.integrable_sq, integral_add (integrable_const _) i1, integral_const_mul, m0]; simp

omit [Nonempty J] in
/-- **The index without the cohort itself**, one year: nothing is asked of the claims but a variance. `μ j` are the year's means, `r` the mean of the basket without `j`. -/
theorem others_error_le {ξ : J → Ω → ℝ} {σ2 : J → ℝ} (hJ : iIndepFun ξ P) (h2 : ∀ j, MemLp (ξ j) 2 P) (m0 : ∀ j, ∫ ω, ξ j ω ∂P = 0) (m2 : ∀ j, ∫ ω, ξ j ω ^ 2 ∂P = σ2 j) (μ q : J → ℝ) (Q : ℝ) {Γ : ℝ} (hΓ : 0 < Γ)
    (j : J) {r : ℝ} (er : r = ∑ i ∈ univ.erase j, q i / Q * μ i) (hr : 1 / Γ ≤ r) {D : Ω → ℝ} (hD : ∀ ω, D ω = (1 / max (basket q Q (univ.erase j) fun i => μ i + ξ i ω) (1 / Γ) - 1 / r) * (μ j + ξ j ω)) :
    MemLp D 2 P ∧ ∫ ω, D ω ^ 2 ∂P ≤ Γ ^ 2 * (∑ i ∈ univ.erase j, (q i / Q) ^ 2 * σ2 i) * ((μ j ^ 2 + σ2 j) / r ^ 2) := by
  obtain rfl : D = _ := funext hD
  obtain ⟨S2, Sv⟩ := basket_facts hJ h2 m0 m2 μ q Q (univ.erase j)
  have k := index_error_le S2 ((memLp_const (μ j)).add (h2 j)) (basket_indep hJ h2 μ q Q j) hΓ hr
  refine ⟨k.1, k.2.trans (le_of_eq ?_)⟩
  simp only [Pi.add_apply]
  rw [er, Sv, cell_sq (h2 j) (m0 j), m2]; ring

omit [Nonempty J] in
/-- **The index with every cohort in it**, one year. The cohort's own claims now move its index; `ρ` bounds the mean of (its cell's share of the reference)² times (its noise)²,
a fourth moment: `ε²·σ²` if the share is never above `ε`. -/
theorem all_error_le {ξ : J → Ω → ℝ} {σ2 : J → ℝ} (hJ : iIndepFun ξ P) (h2 : ∀ j, MemLp (ξ j) 2 P) (m0 : ∀ j, ∫ ω, ξ j ω ∂P = 0) (m2 : ∀ j, ∫ ω, ξ j ω ^ 2 ∂P = σ2 j) (μ q : J → ℝ) (Q : ℝ) {Γ : ℝ} (hΓ : 0 < Γ)
    (j : J) {r ρ : ℝ} (er : r = ∑ i, q i / Q * μ i) (hr : 1 / Γ ≤ r) (iρ : Integrable (fun ω => (q j / Q * (μ j + ξ j ω)) ^ 2 * ξ j ω ^ 2) P)
    (hρ : ∫ ω, (q j / Q * (μ j + ξ j ω)) ^ 2 * ξ j ω ^ 2 ∂P ≤ ρ) {D : Ω → ℝ}
    (hD : ∀ ω, D ω = (1 / max (basket q Q univ fun i => μ i + ξ i ω) (1 / Γ) - 1 / r) * (μ j + ξ j ω)) :
    MemLp D 2 P ∧ ∫ ω, D ω ^ 2 ∂P ≤ 2 * Γ ^ 2 * ((∑ i ∈ univ.erase j, (q i / Q) ^ 2 * σ2 i) * ((μ j ^ 2 + σ2 j) / r ^ 2) + ρ / r ^ 2) := by
  obtain rfl : D = _ := funext hD
  have r0 : 0 < r := (by positivity : 0 < 1 / Γ).trans_le hr
  obtain ⟨S2, Sv⟩ := basket_facts hJ h2 m0 m2 μ q Q (univ.erase j)
  obtain ⟨A2, -⟩ := basket_facts hJ h2 m0 m2 μ q Q univ
  have X2 : MemLp (fun ω => μ j + ξ j ω) 2 P := (memLp_const (μ j)).add (h2 j)
  set c := ∑ i ∈ univ.erase j, q i / Q * μ i
  set R : Ω → ℝ := fun ω => basket q Q (univ.erase j) fun i => μ i + ξ i ω
  have sp : ∀ ω, basket q Q univ (fun i => μ i + ξ i ω) - r = (R ω - c) + q j / Q * ξ j ω := fun ω => by
    simp only [R, c, basket]; rw [er, ← add_sum_erase univ _ (mem_univ j), ← add_sum_erase univ (fun i => q i / Q * μ i) (mem_univ j)]; ring
  have ind : IndepFun (fun ω => (R ω - c) ^ 2) (fun ω => (μ j + ξ j ω) ^ 2) P := (basket_indep hJ h2 μ q Q j).comp (φ := fun s => (s - c) ^ 2) (ψ := fun x => x ^ 2) (by fun_prop) (by fun_prop)
  have Rc : MemLp (fun ω => R ω - c) 2 P := S2.sub (memLp_const _)
  have ip : Integrable (fun ω => (R ω - c) ^ 2 * (μ j + ξ j ω) ^ 2) P := ind.integrable_mul Rc.integrable_sq X2.integrable_sq
  have Ep := ind.integral_fun_mul_eq_mul_integral Rc.integrable_sq.aestronglyMeasurable X2.integrable_sq.aestronglyMeasurable
  have dom : ∀ ω, ((1 / max (basket q Q univ fun i => μ i + ξ i ω) (1 / Γ) - 1 / r) * (μ j + ξ j ω)) ^ 2 ≤ 2 * (Γ * (1 / r)) ^ 2 * ((R ω - c) ^ 2 * (μ j + ξ j ω) ^ 2 + (q j / Q * (μ j + ξ j ω)) ^ 2 * ξ j ω ^ 2) := fun ω => by
    have k := pow_le_pow_left₀ (abs_nonneg _) (index_abs_le hΓ hr (basket q Q univ fun i => μ i + ξ i ω)) 2
    rw [sq_abs, mul_pow _ |_|, sq_abs, sp] at k
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_right k (sq_nonneg _)).trans ?_
    have h1 : ((R ω - c) + q j / Q * ξ j ω) ^ 2 * (μ j + ξ j ω) ^ 2 ≤ 2 * ((R ω - c) ^ 2 * (μ j + ξ j ω) ^ 2 + (q j / Q * (μ j + ξ j ω)) ^ 2 * ξ j ω ^ 2) := by
      nlinarith [mul_nonneg (sq_nonneg ((R ω - c) - q j / Q * ξ j ω)) (sq_nonneg (μ j + ξ j ω))]
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (Γ * (1 / r)))]
  have ib : Integrable (fun ω => (R ω - c) ^ 2 * (μ j + ξ j ω) ^ 2 + (q j / Q * (μ j + ξ j ω)) ^ 2 * ξ j ω ^ 2) P := ip.add iρ
  have meas : AEStronglyMeasurable (fun ω => (1 / max (basket q Q univ fun i => μ i + ξ i ω) (1 / Γ) - 1 / r) * (μ j + ξ j ω)) P := by
    have h1 := A2.aestronglyMeasurable.aemeasurable
    have h2 := X2.aestronglyMeasurable.aemeasurable
    exact AEMeasurable.aestronglyMeasurable (by fun_prop)
  have L : MemLp (fun ω => (1 / max (basket q Q univ fun i => μ i + ξ i ω) (1 / Γ) - 1 / r) * (μ j + ξ j ω)) 2 P := by
    refine (memLp_two_iff_integrable_sq meas).2 ((ib.const_mul (2 * (Γ * (1 / r)) ^ 2)).mono (meas.pow 2) (.of_forall fun ω => ?_))
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity)]; exact dom ω
  refine ⟨L, (integral_mono L.integrable_sq (ib.const_mul _) dom).trans ?_⟩
  rw [integral_const_mul, integral_add ip iρ, Ep, Sv, cell_sq (h2 j) (m0 j), m2]
  refine (mul_le_mul_of_nonneg_left (add_le_add_right hρ _) (by positivity)).trans (le_of_eq ?_)
  ring

omit [DecidableEq J] in
/-- **The realistic portfolio in given numbers.** Cell `x j t = f t·μ j + ξ j t`: a new factor `f t` every year (any numbers), cohorts and years independent, any claims law with a variance `σ² j t`, volumes `w j·π j t` that
change differently between cohorts. The rule: divide by an index `S j t` of mean `f t·B j`, take the own means and the noise numbers of that table, choose `k` by the score, restore the total.
`d j t` bounds what the estimated index leaves in a cell (`others_error_le`, `all_error_le`), `E` is its volume-weighted sum. The rates are compared with `b` up to one number `c` added to all. Given the factors `f`. -/
theorem index_price_le {w μ B : J → ℝ} {π : J → T → ℝ} {u : J → L → T → ℝ} {f : T → ℝ} {ξ S : J → T → Ω → ℝ} {σ2 d : J → T → ℝ} {Γ vm V E G δ w₁ : ℝ}
    (h1 : 0 < w₁) (hlo : ∀ j, w₁ ≤ w j) (hhi : ∀ j, (1 - δ) * w j ≤ w₁) (d0 : 0 ≤ δ) (d1 : δ < 1) (π0 : ∀ j t, 0 ≤ π j t) (hπ : ∀ j, ∑ t, π j t = 1)
    (hu : ∀ j t, ∑ l, u j l t ^ 2 ≤ 1) (hc : ∀ j l, ∑ t, u j l t * π j t = 0) (hJ : iIndepFun (fun j ω t => ξ j t ω) P) (hT : ∀ j, iIndepFun (ξ j) P) (h2 : ∀ j t, MemLp (ξ j t) 2 P)
    (m0 : ∀ j t, ∫ ω, ξ j t ω ∂P = 0) (m2 : ∀ j t, ∫ ω, ξ j t ω ^ 2 ∂P = σ2 j t) (r0 : ∀ j t, 0 < f t * B j)
    {D : J → T → Ω → ℝ} (hD : ∀ j t ω, D j t ω = (1 / max (S j t ω) (1 / Γ) - 1 / (f t * B j)) * (f t * μ j + ξ j t ω)) (cell : ∀ j t, MemLp (D j t) 2 P ∧ ∫ ω, D j t ω ^ 2 ∂P ≤ d j t)
    (hvm : ∀ j, w j * ∑ t, π j t ^ 2 * (σ2 j t / (f t * B j) ^ 2) ≤ vm) (hV : V = ∑ j, w j * ∑ t, π j t ^ 2 * (σ2 j t / (f t * B j) ^ 2)) (hE : E = ∑ j, w j * ∑ t, π j t * d j t)
    {b : J → Ω → ℝ} (b2 : ∀ j, MemLp (b j) 2 P) {c : Ω → ℝ} (c2 : MemLp c 2 P) (hG : ∫ ω, ∑ j, w j * (μ j / B j - b j ω - c ω) ^ 2 ∂P ≤ G)
    {y s : J → Ω → ℝ} (hy : ∀ j ω, y j ω = rowMean (π j) (indexed Γ (fun t => S j t ω) fun t => f t * μ j + ξ j t ω))
    (hs : ∀ j ω, s j ω = cellScore (w j) (π j) (u j) (indexed Γ (fun t => S j t ω) fun t => f t * μ j + ξ j t ω))
    {ph : Ω → ℝ} (mp : Measurable ph) (hph : ∀ ω, 0 ≤ ph ω ∧ ph ω ≤ 1) (hown : ∀ ω, ownScore w (fun j => y j ω) (fun j => s j ω) (ph ω) ≤ ownScore w (fun j => y j ω) (fun j => s j ω) 1) :
    ∫ ω, ∑ j, w j * (balanced w (fun j => y j ω) (rateP w (fun j => y j ω) (wAvg w fun j => y j ω) (ph ω)) j - b j ω) ^ 2 ∂P
      ≤ ∫ ω, ∑ j, w j * (y j ω - b j ω) ^ 2 ∂P + lawCost δ 4 * √(vm * V) + 7 * vm + 2 * (1 + √2) * √(vm * spreadCost δ) * √E + 6 * √V * √E + 2 * E
        + 2 * √2 * (√V + √E) * (√E + √G) := by
  classical
  have hw : ∀ j, 0 < w j := fun j => h1.trans_le (hlo j)
  have f0 : ∀ j t, f t ≠ 0 := fun j t => left_ne_zero_of_mul (r0 j t).ne'
  set z : J → T → Ω → ℝ := fun j t ω => 1 / (f t * B j) * ξ j t ω with hz
  have split : ∀ j t ω, indexed Γ (fun t => S j t ω) (fun t => f t * μ j + ξ j t ω) t = μ j / B j + (z j t ω + D j t ω) := fun j t ω => by
    have hb : B j ≠ 0 := right_ne_zero_of_mul (r0 j t).ne'
    have hf := f0 j t
    simp only [indexed, hz, hD]; field_simp; ring
  have ED : ∫ ω, ∑ j, w j * ∑ t, π j t * D j t ω ^ 2 ∂P ≤ E := by
    have i1 : ∀ j t, Integrable (fun ω => π j t * D j t ω ^ 2) P := fun j t => (cell j t).1.integrable_sq.const_mul _
    rw [integral_finsetSum _ fun j _ => (integrable_finsetSum _ fun t _ => i1 j t).const_mul _, hE]
    refine sum_le_sum fun j _ => ?_
    rw [integral_const_mul, integral_finsetSum _ fun t _ => i1 j t]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => ?_) (hw j).le
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (cell j t).2 (π0 j t)
  have D2 := fun j t => (cell j t).1
  have iDD : Integrable (fun ω => ∑ j, w j * ∑ t, π j t * D j t ω ^ 2) P := integrable_finsetSum _ fun j _ => (integrable_finsetSum _ fun t _ => (D2 j t).integrable_sq.const_mul _).const_mul _
  have HH : ∫ ω, ∑ j, w j * rowMean (π j) (fun t => D j t ω) ^ 2 ∂P ≤ E :=
    (integral_mono_of_nonneg (.of_forall fun ω => sum_nonneg fun j _ => mul_nonneg (hw j).le (sq_nonneg _)) iDD (.of_forall fun ω => sum_le_sum fun j _ => (row_error_le (hw j).le (π0 j) (hπ j) (hu j) _).1)).trans ED
  have HΔ : ∫ ω, ∑ j, cellScore (w j) (π j) (u j) (fun t => D j t ω) ∂P ≤ E :=
    (integral_mono_of_nonneg (.of_forall fun ω => sum_nonneg fun j _ => cellScore_nonneg (hw j).le _ _ _) iDD (.of_forall fun ω => sum_le_sum fun j _ => (row_error_le (hw j).le (π0 j) (hπ j) (hu j) _).2)).trans ED
  have η2 : ∀ j, MemLp (fun ω => rowMean (π j) fun t => D j t ω) 2 P := fun j => memLp_finsetSum univ fun t _ => (D2 j t).const_mul _
  have HG := centred_le hw η2 (g := fun j ω => μ j / B j - b j ω) (c := c) (fun j => ((memLp_const _).sub (b2 j)).sub c2) HH hG
  have key := robust_balanced_le (m := fun j => μ j / B j) (z := z) (D := D) (π := π) (u := u) (τ := fun j t => σ2 j t / (f t * B j) ^ 2) (vm := vm) (V := V) (H := E) (Δ := E) (G := (√E + √G) ^ 2)
    h1 hlo hhi d0 d1 hπ hu hc (hJ.comp (fun j y t => 1 / (f t * B j) * y t) fun j => by fun_prop) (fun j => (hT j).comp (fun t y => 1 / (f t * B j) * y) fun t => by fun_prop)
    (fun j t => (h2 j t).const_mul _) (fun j t => by simp only [hz]; rw [integral_const_mul, m0, mul_zero])
    (fun j t => by simp only [hz, mul_pow]; rw [integral_const_mul, m2]; ring) hvm hV D2 HH HΔ b2
    (by simp only [show ∀ j ω, μ j / B j + rowMean (π j) (fun t => D j t ω) - b j ω = rowMean (π j) (fun t => D j t ω) + (μ j / B j - b j ω) from fun j ω => by ring]; exact HG) (y := y) (s := s) (fun j ω => by rw [hy]; congr 1; ext t; exact split j t ω) (fun j ω => by rw [hs]; congr 1; ext t; exact split j t ω) mp hph hown
  rw [Real.sqrt_sq (by positivity)] at key
  linarith

end Rule

end Credibility.KPrice
