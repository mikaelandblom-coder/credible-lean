import Credibility.Selection.GainPortfolio
import Credibility.Selection.AnyLaw
/-!
# A gain shown for the `k` actually used (Finding 179)

Finding 173's lower limit for the mean gain holds for a `k` fixed before looking at the data. Two different gains can be meant when `k` is chosen on the same data.
* The mean gain a *fixed* `k` equal to the chosen one has at these levels. `levels_le_all`: all `k` at once, so any choice, for `D/T²` in place of `1/(1 + t²)`; `D = 1` at equal volumes, `5/2` when no volume
  exceeds five times the smallest. `first_stop`: whether there is a gain at all costs nothing, if `k` is scanned upwards from a fixed one and never taken beyond the first no.
* The mean gain of the *procedure*, the choice included. `procedure_shown`: the same numbers less the price `C` of choosing, for any rule with a proved price; `procedure_shown_five`, `procedure_shown_equal`:
  the score with own noise estimates, whose price holds for every claims law (`AnyLaw.lean`).
-/

open Finset MeasureTheory ProbabilityTheory

open Credibility.SpreadPrice (wAvg)
open Credibility.KPrice

namespace Credibility.GainShown

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {J q ι : Type*} [Fintype J] [DecidableEq J] [Fintype q] [DecidableEq q]
  {u : q → J → ℝ} {e : J → Ω → ℝ} {v : ℝ}

/-- **What the levels can hide, for a whole family of weight tables at once.** `g i` are the weights of table `i`, any index set. If they are all mixtures, with nonnegative weights `lam i n`, of the same
countable list of tables `φ n ≥ 0`, and `Σ (largest lam i n/γᵢ²)·(largest φ n) ≤ D`, then one event of probability at least `1 − D/T²` serves every table. Uncorrelated cohorts, any claims law. -/
theorem levels_le_all (hu : ∀ k l, ∑ j, u k j * u l j = if k = l then 1 else 0) (hv : 0 < v) (h2 : ∀ j, MemLp (e j) 2 P)
    (cov : ∀ i j, ∫ ω, e i ω * e j ω ∂P = if i = j then v else 0) {g : ι → J → ℝ} {γ : ι → ℝ} (hγ : ∀ i, 0 ≤ γ i) {φ : ℕ → J → ℝ} (φ0 : ∀ n j, 0 ≤ φ n j)
    {m : ℕ → ℝ} (mp : ∀ n, 0 ≤ m n) (φm : ∀ n j, φ n j ≤ m n) {lam : ι → ℕ → ℝ} (l0 : ∀ i n, 0 ≤ lam i n) {Λ : ℕ → ℝ} (Λ0 : ∀ n, 0 ≤ Λ n) (hl : ∀ i n, lam i n ≤ γ i ^ 2 * Λ n)
    (hg : ∀ i j, HasSum (fun n => lam i n * φ n j) (g i j)) {D : ℝ} (hD : ∀ N, ∑ n ∈ range N, Λ n * m n ≤ D) (a : J → ℝ) {T : ℝ} (hT : 0 < T) :
    P.real {ω | ∃ i, √(∑ j, g i j * (a j + rest u (fun i => e i ω) j) ^ 2) + T * γ i * √v < √(∑ j, g i j * a j ^ 2)} ≤ D / T ^ 2 := by
  set B : ℕ → ℝ := fun n => ∑ j, φ n j * a j ^ 2 with hB
  have B0 : ∀ n, 0 ≤ B n := fun n => sum_nonneg fun j _ => mul_nonneg (φ0 n j) (sq_nonneg _)
  set F : ℕ → Ω → ℝ := fun n ω => ∑ j, φ n j * a j * rest u (fun i => e i ω) j with hF
  have F2 : ∀ n, MemLp (F n) 2 P := fun n => by
    simp only [hF, sum_mul_rest]; exact memLp_finsetSum univ fun i _ => (h2 i).const_mul _
  have Fv : ∀ n, ∫ ω, F n ω ^ 2 ∂P ≤ v * (m n * B n) := fun n => by
    simp only [hF, sum_mul_rest]
    rw [integral_lin_sq h2 cov]
    refine mul_le_mul_of_nonneg_left ((sum_rest_sq_le hu _).trans ?_) hv.le
    rw [hB, mul_sum]
    exact sum_le_sum fun j _ => by nlinarith [mul_le_mul_of_nonneg_right (φm n j) (mul_nonneg (φ0 n j) (sq_nonneg (a j)))]
  have Fz : ∀ n ω, B n = 0 → F n ω = 0 := fun n ω h => by
    rw [hB, sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (φ0 n j) (sq_nonneg _)] at h
    refine sum_eq_zero fun j hj => ?_
    rcases mul_eq_zero.1 (h j hj) with h | h
    · rw [h]; ring
    · rw [pow_eq_zero_iff two_ne_zero] at h; rw [h]; ring
  -- one number that controls every table
  set W : ℕ → Ω → ℝ := fun N ω => ∑ n ∈ range N, Λ n * (F n ω ^ 2 / B n) with hW
  have t0 : ∀ n ω, 0 ≤ Λ n * (F n ω ^ 2 / B n) := fun n ω => mul_nonneg (Λ0 n) (div_nonneg (sq_nonneg _) (B0 n))
  have iW : ∀ N, Integrable (W N) P := fun N => integrable_finsetSum _ fun n _ => ((F2 n).integrable_sq.div_const _).const_mul _
  have EW : ∀ N, ∫ ω, W N ω ∂P ≤ v * D := fun N => by
    simp only [hW]
    rw [integral_finsetSum _ fun n _ => ((F2 n).integrable_sq.div_const _).const_mul _]
    refine le_trans (sum_le_sum fun n _ => ?_) (le_trans (le_of_eq (mul_sum _ _ v).symm) (mul_le_mul_of_nonneg_left (hD N) hv.le))
    rw [integral_const_mul, integral_div]
    have : (∫ ω, F n ω ^ 2 ∂P) / B n ≤ v * m n := by
      rcases (B0 n).eq_or_lt with h | h
      · have := mp n
        rw [← h, div_zero]; positivity
      · rw [div_le_iff₀ h]; linarith [Fv n]
    nlinarith [mul_le_mul_of_nonneg_left this (Λ0 n)]
  have mono : Monotone fun N => {ω | T ^ 2 * v < W N ω} := by
    intro N M hNM ω h
    exact lt_of_lt_of_le (show T ^ 2 * v < W N ω from h) (sum_le_sum_of_subset_of_nonneg (range_mono hNM) fun n _ _ => t0 n ω)
  have each : ∀ N, P {ω | T ^ 2 * v < W N ω} ≤ ENNReal.ofReal (D / T ^ 2) := fun N => by
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    have k := mul_meas_ge_le_integral_of_nonneg (μ := P) (.of_forall fun ω => sum_nonneg fun n _ => t0 n ω) (iW N) (T ^ 2 * v)
    have k' : P.real {ω | T ^ 2 * v < W N ω} ≤ P.real {ω | T ^ 2 * v ≤ W N ω} := measureReal_mono fun ω (h : T ^ 2 * v < W N ω) => h.le
    rw [le_div_iff₀ (by positivity)]
    have : T ^ 2 * v * P.real {ω | T ^ 2 * v < W N ω} ≤ v * D := (mul_le_mul_of_nonneg_left k' (by positivity)).trans (k.trans (EW N))
    nlinarith
  have D0 : 0 ≤ D := by simpa using hD 0
  rw [measureReal_def]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  refine le_trans (measure_mono (t := ⋃ N, {ω | T ^ 2 * v < W N ω}) ?_) (by rw [mono.measure_iUnion]; exact iSup_le each)
  rintro ω ⟨i, hi⟩
  have g0 : ∀ j, 0 ≤ g i j := fun j => (hg i j).nonneg fun n => mul_nonneg (l0 i n) (φ0 n j)
  set A := ∑ j, g i j * a j ^ 2 with hA
  have A0 : 0 ≤ A := sum_nonneg fun j _ => mul_nonneg (g0 j) (sq_nonneg _)
  set x : J → ℝ := fun j => a j + rest u (fun i => e i ω) j with hx
  set X := ∑ j, g i j * (a j + rest u (fun i => e i ω) j) ^ 2 with hX
  have X0 : 0 ≤ X := sum_nonneg fun j _ => mul_nonneg (g0 j) (sq_nonneg _)
  have A1 : 0 < √A := lt_of_le_of_lt (by have := hγ i; positivity) hi
  have cs : ∑ j, g i j * (a j * x j) ≤ √A * √X := by
    rw [← Real.sqrt_mul A0]
    exact Real.le_sqrt_of_sq_le (sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ => mul_nonneg (g0 j) (sq_nonneg _)) (fun j _ => mul_nonneg (g0 j) (sq_nonneg _))
      fun j _ => le_of_eq (by simp only [hx]; ring))
  set G := ∑ j, g i j * a j * rest u (fun i => e i ω) j with hG
  have ex : ∑ j, g i j * (a j * x j) = A + G := by
    rw [hA, hG, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by simp only [hx]; ring
  have G1 : √A * (T * γ i * √v) < -G := by
    have := Real.mul_self_sqrt A0
    nlinarith [mul_lt_mul_of_pos_right hi A1]
  have G2 : A * (T * γ i * √v) ^ 2 < G ^ 2 := by
    have := pow_lt_pow_left₀ G1 (by have := hγ i; positivity) two_ne_zero
    rwa [mul_pow, Real.sq_sqrt A0, neg_sq] at this
  -- the sums over the list
  have sG : HasSum (fun n => lam i n * F n ω) G := by
    have := hasSum_sum (s := univ) fun j (_ : j ∈ univ) => (hg i j).mul_right (a j * rest u (fun i => e i ω) j)
    simp only [hF, hG, mul_sum, mul_assoc] at this ⊢
    exact this
  have sA : HasSum (fun n => lam i n * B n) A := by
    have := hasSum_sum (s := univ) fun j (_ : j ∈ univ) => (hg i j).mul_right (a j ^ 2)
    simp only [hB, mul_sum, ← mul_assoc]
    exact this
  obtain ⟨N, hN⟩ := ((sG.tendsto_sum_nat.pow 2).eventually (lt_mem_nhds G2)).exists
  refine Set.mem_iUnion.2 ⟨N, ?_⟩
  simp only [Set.mem_ofPred_eq]
  have c1 : (∑ n ∈ range N, lam i n * F n ω) ^ 2 ≤ (∑ n ∈ range N, lam i n * B n) * ∑ n ∈ range N, lam i n * (F n ω ^ 2 / B n) :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun n _ => mul_nonneg (l0 i n) (B0 n)) (fun n _ => mul_nonneg (l0 i n) (div_nonneg (sq_nonneg _) (B0 n))) fun n _ => by
      rcases (B0 n).eq_or_lt with h | h
      · rw [Fz n ω h.symm]; simp
      · refine le_of_eq ?_; field_simp
  have c2 : ∑ n ∈ range N, lam i n * B n ≤ A := sum_le_hasSum _ (fun n _ => mul_nonneg (l0 i n) (B0 n)) sA
  have c3 : ∑ n ∈ range N, lam i n * (F n ω ^ 2 / B n) ≤ γ i ^ 2 * W N ω := by
    rw [hW, mul_sum]
    exact sum_le_sum fun n _ => by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hl i n) (div_nonneg (sq_nonneg _) (B0 n))
  have c4 : A * (T * γ i * √v) ^ 2 < A * (γ i ^ 2 * W N ω) :=
    hN.trans_le (c1.trans (mul_le_mul c2 c3 (sum_nonneg fun n _ => mul_nonneg (l0 i n) (div_nonneg (sq_nonneg _) (B0 n))) A0))
  have c5 := lt_of_mul_lt_mul_left c4 A0
  rw [mul_pow, mul_pow, Real.sq_sqrt hv.le] at c5
  have c6 : γ i ^ 2 * (T ^ 2 * v) < γ i ^ 2 * W N ω := by linarith
  exact lt_of_mul_lt_mul_left c6 (sq_nonneg _)

/-- **A gain shown for the `k` actually used**: the lower limit of `gain_shown_less` for every table of the family at once, so for one chosen on the same data in any way. `L i` is a lower bound for the mean
gain of table `i`, less `C` cohorts' noise, wherever it is positive; one event of probability at most `D/T² + β` covers all `i`. -/
theorem gain_shown_all (hu : ∀ k l, ∑ j, u k j * u l j = if k = l then 1 else 0) (hv : 0 < v) (h2 : ∀ j, MemLp (e j) 2 P)
    (cov : ∀ i j, ∫ ω, e i ω * e j ω ∂P = if i = j then v else 0) {c : ι → J → ℝ} {γ : ι → ℝ} (hγ : ∀ i, 0 ≤ γ i) {φ : ℕ → J → ℝ} (φ0 : ∀ n j, 0 ≤ φ n j)
    {m : ℕ → ℝ} (mp : ∀ n, 0 ≤ m n) (φm : ∀ n j, φ n j ≤ m n) {lam : ι → ℕ → ℝ} (l0 : ∀ i n, 0 ≤ lam i n) {Λ : ℕ → ℝ} (Λ0 : ∀ n, 0 ≤ Λ n) (hl : ∀ i n, lam i n ≤ γ i ^ 2 * Λ n)
    (hg : ∀ i j, HasSum (fun n => lam i n * φ n j) (c i j ^ 2)) {D : ℝ} (hD : ∀ N, ∑ n ∈ range N, Λ n * m n ≤ D) (a : J → ℝ) {T : ℝ} (hT : 0 < T)
    {vL : Ω → ℝ} (vL0 : ∀ ω, 0 ≤ vL ω) {β : ℝ} (hβ : P.real {ω | v < vL ω} ≤ β) (C : ℝ)
    {L : ι → Ω → ℝ} (hL : ∀ i ω, L i ω = vL ω * (∑ j, (2 * c i j - c i j ^ 2) * (1 - ∑ l, u l j ^ 2) - C)
      - (√(∑ j, c i j ^ 2 * (a j + rest u (fun i => e i ω) j) ^ 2) + T * γ i * √(vL ω)) ^ 2) :
    P.real {ω | ∃ i, 0 < L i ω ∧ gain (c i) 0 a (fun j => ∑ l, u l j ^ 2) v - v * C < L i ω} ≤ D / T ^ 2 + β := by
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans (add_le_add (levels_le_all hu hv h2 cov hγ φ0 mp φm l0 Λ0 hl hg hD a hT) hβ))
  rintro ω ⟨i, h1, h2⟩
  rw [hL] at h1 h2
  simp only [Set.mem_ofPred_eq, Set.mem_union]
  by_contra! hc
  have := le_gain hv (hγ i) hT (fun j => sq_nonneg (c i j)) (vL0 ω) hc.2 (hc.1 i) h1
  simp only [gain, Pi.zero_apply, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h2
  linarith

/-! ### Credibilities `k/(w + k)` -/

/-- `x ≤ e^(x − 1)`, twice: `z²(1 − z)ⁿ` is at most `z₀²(1 − z₀)ⁿ` when `(z/z₀ − 1)(2 − n z₀/(1 − z₀)) ≤ 0`. -/
lemma sq_mul_pow_le {z z₀ : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 1) (a : 0 < z₀) (b : z₀ < 1) (n : ℕ) (h : (z / z₀ - 1) * (2 - n * (z₀ / (1 - z₀))) ≤ 0) :
    z ^ 2 * (1 - z) ^ n ≤ z₀ ^ 2 * (1 - z₀) ^ n := by
  have b' : 0 < 1 - z₀ := by linarith
  have e1 : z / z₀ ≤ Real.exp (z / z₀ - 1) := by linarith [Real.add_one_le_exp (z / z₀ - 1)]
  have e2 : (1 - z) / (1 - z₀) ≤ Real.exp ((1 - z) / (1 - z₀) - 1) := by linarith [Real.add_one_le_exp ((1 - z) / (1 - z₀) - 1)]
  have k : (z / z₀) ^ 2 * ((1 - z) / (1 - z₀)) ^ n ≤ 1 := by
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity) e1 2) (pow_le_pow_left₀ (div_nonneg (by linarith) b'.le) e2 n) (pow_nonneg (div_nonneg (by linarith) b'.le) n)
      (by positivity)).trans ?_
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_one_iff]
    refine le_trans (le_of_eq ?_) h
    push_cast; field_simp; ring
  rw [div_pow, div_pow, div_mul_div_comm, div_le_one (by positivity)] at k
  exact k

/-- Bounds for the list `z²(1 − z)ⁿ` when no volume exceeds five times the smallest, `z` in `[1/5, 1]`. -/
noncomputable def tileMax (n : ℕ) : ℝ := if n < 8 then (2 / (n + 2)) ^ 2 * (n / (n + 2)) ^ n else 1 / 25 * (4 / 5) ^ n

lemma tileMax_nonneg (n : ℕ) : 0 ≤ tileMax n := by unfold tileMax; split_ifs <;> positivity

lemma le_tileMax {z : ℝ} (z0 : 1 / 5 ≤ z) (z1 : z ≤ 1) (n : ℕ) : z ^ 2 * (1 - z) ^ n ≤ tileMax n := by
  unfold tileMax
  split_ifs with h
  · rcases n.eq_zero_or_pos with rfl | hn
    · simp only [CharP.cast_eq_zero, zero_add, pow_zero, mul_one]; norm_num; rw [abs_le]; constructor <;> linarith
    · have n0 : (0 : ℝ) < n := by exact_mod_cast hn
      have k := sq_mul_pow_le (z₀ := 2 / (n + 2)) (by linarith) z1 (by positivity) (by rw [div_lt_one (by positivity)]; linarith) n (le_of_eq ?_)
      · have : 1 - 2 / ((n : ℝ) + 2) = n / (n + 2) := by field_simp; ring
        rwa [this] at k
      · have : 1 - 2 / ((n : ℝ) + 2) = n / (n + 2) := by field_simp; ring
        rw [this]; field_simp; ring
  · have hn : (8 : ℝ) ≤ n := by exact_mod_cast not_lt.1 h
    have k := sq_mul_pow_le (z₀ := 1 / 5) (by linarith) z1 (by norm_num) (by norm_num) n (by nlinarith)
    norm_num at k ⊢
    linarith

lemma sum_tileMax_le (N : ℕ) : ∑ n ∈ range N, ((n : ℝ) + 1) * tileMax n ≤ 5 / 2 := by
  have t0 : ∀ n : ℕ, 0 ≤ ((n : ℝ) + 1) * tileMax n := fun n => mul_nonneg (by positivity) (tileMax_nonneg n)
  have k : ∀ M : ℕ, ∑ n ∈ range (8 + M), ((n : ℝ) + 1) * tileMax n + 1 / 25 * (4 / 5) ^ (8 + M) * (5 * M + 65) ≤ 5 / 2 := fun M => by
    induction M with
    | zero => simp only [tileMax, sum_range_succ, sum_range_zero]; norm_num
    | succ M ih =>
      rw [← add_assoc, sum_range_succ, tileMax, ite_eq_right (by omega)]
      refine le_trans (le_of_eq ?_) ih
      push_cast; rw [pow_succ]; ring
  exact (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_left N 8)) fun n _ _ => t0 n).trans (le_trans (le_add_of_nonneg_right (by positivity)) (k N))

omit [Fintype J] [DecidableEq J] in
/-- `(k/(w + k))²` as a mixture of the list `z²(1 − z)ⁿ`, `z` the smallest volume over the own one; `γ < 1` is the credibility taken off at the smallest volume. -/
lemma hasSum_shrink_sq {w : J → ℝ} (hw : ∀ j, 0 < w j) {w₁ : ℝ} (h1 : 0 < w₁) (hlo : ∀ j, w₁ ≤ w j) {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (j : J) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * ((1 - p) / (1 - p + p * w₁)) ^ (n + 2) * ((w₁ / w j) ^ 2 * (1 - w₁ / w j) ^ n)) (shrink w p j ^ 2) := by
  obtain ⟨g0, g1, gc⟩ := shrink_eq hw h1 p0 p1
  set γ := (1 - p) / (1 - p + p * w₁)
  have z0 : 0 < w₁ / w j := div_pos h1 (hw j)
  have z1 : w₁ / w j ≤ 1 := (div_le_one (hw j)).2 (hlo j)
  set z := w₁ / w j
  have q : ‖γ * (1 - z)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg g0 (by linarith))]
    nlinarith
  have k := (hasSum_choose_mul_geometric_of_norm_lt_one 1 q).mul_left (γ ^ 2 * z ^ 2)
  convert k using 1
  · ext n
    simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one, mul_pow, pow_add]; ring
  · rw [gc, sub_sub_cancel, div_pow, mul_pow]; norm_num; ring

/-! ### Stop at the first no -/

/-- **Is there a gain? Choosing `k` costs nothing if one stops at the first no.** Tables `c x`, `x ≥ x₀`, a path fixed in advance and starting at a fixed `x₀` (all `k` from a small one up). `L x > 0` is the yes of
`gain_shown_less` at `x`. If one only uses an `x̂` with a yes at every `x` from `x₀` to `x̂`, the mean gain at `x̂` exceeds `C` cohorts' noise, but for the same small probability as for one fixed `x`: the first
`x` at which it does not is fixed by the levels. -/
theorem first_stop [Nonempty J] (hu : ∀ k l, ∑ j, u k j * u l j = if k = l then 1 else 0) (hv : 0 < v) (h2 : ∀ j, MemLp (e j) 2 P) (m0 : ∀ j, ∫ ω, e j ω ∂P = 0)
    (cov : ∀ i j, ∫ ω, e i ω * e j ω ∂P = if i = j then v else 0) {x₀ : ℝ} {c : ℝ → J → ℝ} (hc : ∀ j, ContinuousOn (fun x => c x j) (Set.Ici x₀)) {γ : ℝ → ℝ} (c0 : ∀ x j, x₀ ≤ x → 0 ≤ c x j)
    (cγ : ∀ x j, x₀ ≤ x → c x j ≤ γ x) (a : J → ℝ) {t : ℝ} (ht : 0 < t) {vL : Ω → ℝ} (vL0 : ∀ ω, 0 ≤ vL ω) {β : ℝ} (hβ : P.real {ω | v < vL ω} ≤ β) (C : ℝ)
    {L : ℝ → Ω → ℝ} (hL : ∀ x ω, L x ω = vL ω * (∑ j, (2 * c x j - c x j ^ 2) * (1 - ∑ l, u l j ^ 2) - C)
      - (√(∑ j, c x j ^ 2 * (a j + rest u (fun i => e i ω) j) ^ 2) + t * γ x * √(vL ω)) ^ 2)
    {xh : Ω → ℝ} (hx : ∀ ω, x₀ ≤ xh ω) :
    P.real {ω | (∀ x, x₀ ≤ x → x ≤ xh ω → 0 < L x ω) ∧ gain (c (xh ω)) 0 a (fun j => ∑ l, u l j ^ 2) v ≤ v * C} ≤ 1 / (1 + t ^ 2) + β := by
  have b0 : 0 ≤ 1 / (1 + t ^ 2) + β := add_nonneg (by positivity) (measureReal_nonneg.trans hβ)
  set Z : Set ℝ := {x | x₀ ≤ x ∧ gain (c x) 0 a (fun j => ∑ l, u l j ^ 2) v ≤ v * C} with hZ
  rcases Z.eq_empty_or_nonempty with h | h
  · refine le_trans (le_of_eq ?_) b0
    have : {ω | (∀ x, x₀ ≤ x → x ≤ xh ω → 0 < L x ω) ∧ gain (c (xh ω)) 0 a (fun j => ∑ l, u l j ^ 2) v ≤ v * C} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun ω hω => ?_
      have : xh ω ∈ Z := ⟨hx ω, hω.2⟩
      rw [h] at this; exact this
    rw [this, measureReal_empty]
  · have cg : ContinuousOn (fun x => gain (c x) 0 a (fun j => ∑ l, u l j ^ 2) v) (Set.Ici x₀) := by
      simp only [gain]
      refine ContinuousOn.sub (continuousOn_const.mul (continuousOn_finsetSum _ fun j _ => ContinuousOn.mul ?_ continuousOn_const)) (continuousOn_finsetSum _ fun j _ => ContinuousOn.mul ?_ continuousOn_const)
      · exact ((continuousOn_const.mul (hc j)).sub ((hc j).pow 2)).sub continuousOn_const
      · exact ((hc j).pow 2).sub continuousOn_const
    have cl : IsClosed Z := by
      have := cg.preimage_isClosed_of_isClosed isClosed_Ici (isClosed_Iic (a := v * C))
      convert this using 1
      ext x; simp [hZ]
    have bd : BddBelow Z := ⟨x₀, fun x hx => hx.1⟩
    have hs := cl.csInf_mem h bd
    set xs := sInf Z
    have γ0 : 0 ≤ γ xs := (c0 xs (Classical.arbitrary J) hs.1).trans (cγ xs _ hs.1)
    refine le_trans (measureReal_mono ?_) (gain_shown_less hu hv h2 m0 cov (c := c xs) (d := 0) (γ := γ xs) (fun _ => le_rfl) (fun j => c0 xs j hs.1) γ0
      (fun j => by simpa using pow_le_pow_left₀ (c0 xs j hs.1) (cγ xs j hs.1) 2) a ht vL0 hβ C (L := L xs) fun ω => by rw [hL]; simp)
    intro ω hω
    have l := hω.1 xs hs.1 (csInf_le bd ⟨hx ω, hω.2⟩)
    exact ⟨l, lt_of_le_of_lt (sub_nonpos.2 hs.2) l⟩

/-! ### Volumes and levels -/

section Volumes

variable [Nonempty J] {w μ : J → ℝ} {ε : J → Ω → ℝ}

omit [DecidableEq J] [Nonempty J] in
/-- `total` with the credibilities of one `k`, in the notation of the score. -/
lemma total_shrink (w μ ε : J → ℝ) (p : ℝ) : total w (shrink w p) μ ε = ∑ j, w j * (rateP w (fun j => μ j + ε j) (wAvg w fun j => μ j + ε j) p j - μ j) ^ 2 := rfl

/-- **A gain over own experience, less `C` cohorts' noise, for every `k` at once**, any claims law, volumes and levels: `y = μ + ε` uncorrelated own means with variance `v/w`, their volume-weighted average fitted on
the same data. No volume exceeds `R` times the smallest, `w₁`: `D = 1` at equal volumes, `5/2` at `R = 5` (`vol_gain_shown_five`), in general any bound on `Σ(n + 1)·max z²(1 − z)ⁿ`. -/
theorem vol_gain_shown_all (hv : 0 < v) (h2 : ∀ j, MemLp (ε j) 2 P) (m0 : ∀ j, ∫ ω, ε j ω ∂P = 0) (cov : ∀ i j, ∫ ω, ε i ω * ε j ω ∂P = if i = j then v / w j else 0)
    {w₁ : ℝ} (h1 : 0 < w₁) (hlo : ∀ j, w₁ ≤ w j) {m : ℕ → ℝ} (mp : ∀ n, 0 ≤ m n) (hm : ∀ n j, (w₁ / w j) ^ 2 * (1 - w₁ / w j) ^ n ≤ m n) {D : ℝ}
    (hD : ∀ N, ∑ n ∈ range N, ((n : ℝ) + 1) * m n ≤ D) {T : ℝ} (hT : 0 < T) {vL : Ω → ℝ} (vL0 : ∀ ω, 0 ≤ vL ω) {β : ℝ} (hβ : P.real {ω | v < vL ω} ≤ β) (C : ℝ)
    {L : ℝ → Ω → ℝ} (hL : ∀ p ω, L p ω = vL ω * (∑ j, (2 * shrink w p j - shrink w p j ^ 2) * (1 - w j / ∑ i, w i) - C)
      - (√(seen w (fun j => shrink w p j ^ 2) fun j => μ j + ε j ω) + T * ((1 - p) / (1 - p + p * w₁)) * √(vL ω)) ^ 2) :
    P.real {ω | ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ 0 < L p ω ∧ ∫ ω, total w 0 μ (fun j => ε j ω) ∂P - ∫ ω, total w (shrink w p) μ (fun j => ε j ω) ∂P - v * C < L p ω} ≤ D / T ^ 2 + β := by
  have hw : ∀ j, 0 < w j := fun j => h1.trans_le (hlo j)
  have e2 : ∀ j, MemLp (fun ω => √(w j) * ε j ω) 2 P := fun j => (h2 j).const_mul _
  have e0 : ∀ j, ∫ ω, √(w j) * ε j ω ∂P = 0 := fun j => by rw [integral_const_mul, m0, mul_zero]
  have ec : ∀ i j, ∫ ω, √(w i) * ε i ω * (√(w j) * ε j ω) ∂P = if i = j then v else 0 := fun i j => by
    have : ∀ ω, √(w i) * ε i ω * (√(w j) * ε j ω) = √(w i) * √(w j) * (ε i ω * ε j ω) := fun ω => by ring
    simp only [this, integral_const_mul, cov]
    split_ifs with h
    · subst h; rw [Real.mul_self_sqrt (hw i).le, mul_div_cancel₀ _ (hw i).ne']
    · simp
  have G := fun p : Set.Icc (0 : ℝ) 1 => shrink_eq hw h1 p.2.1 p.2.2
  have k := gain_shown_all (u := volCol w) (ι := Set.Icc (0 : ℝ) 1) (volCol_orth hw) hv e2 ec (c := fun p => shrink w p) (γ := fun p => (1 - p) / (1 - p + p * w₁)) (fun p => (G p).1)
    (φ := fun n j => (w₁ / w j) ^ 2 * (1 - w₁ / w j) ^ n) (fun n j => mul_nonneg (sq_nonneg _) (pow_nonneg (sub_nonneg.2 ((div_le_one (hw j)).2 (hlo j))) n)) mp hm
    (lam := fun p n => ((n : ℝ) + 1) * ((1 - p) / (1 - p + p * w₁)) ^ (n + 2)) (fun p n => mul_nonneg (by positivity) (pow_nonneg (G p).1 _)) (Λ := fun n => (n : ℝ) + 1) (fun n => by positivity)
    (fun p n => by
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact pow_le_pow_of_le_one (G p).1 (G p).2.1 (Nat.le_add_left 2 n))
    (fun p j => hasSum_shrink_sq hw h1 hlo p.2.1 p.2.2 j) hD (fun j => √(w j) * (μ j - wAvg w μ)) hT vL0 hβ C (L := fun p => L p)
    fun p ω => by simp only [volCol_adj hw, volCol_sq hw, hL, seen]
  refine le_trans (measureReal_mono ?_) k
  rintro ω ⟨p, p0, p1, l0, l1⟩
  refine ⟨⟨p, p0, p1⟩, l0, ?_⟩
  have g := integral_gain (u := volCol w) (volCol_orth hw) e2 e0 ec (shrink w p) 0 fun j => √(w j) * (μ j - wAvg w μ)
  rw [← g]
  simpa only [volCol_err hw, total] using l1

/-- `vol_gain_shown_all` when no volume exceeds five times the smallest: `D = 5/2`. -/
theorem vol_gain_shown_five (hv : 0 < v) (h2 : ∀ j, MemLp (ε j) 2 P) (m0 : ∀ j, ∫ ω, ε j ω ∂P = 0) (cov : ∀ i j, ∫ ω, ε i ω * ε j ω ∂P = if i = j then v / w j else 0)
    {w₁ : ℝ} (h1 : 0 < w₁) (hlo : ∀ j, w₁ ≤ w j) (hhi : ∀ j, w j ≤ 5 * w₁) {T : ℝ} (hT : 0 < T) {vL : Ω → ℝ} (vL0 : ∀ ω, 0 ≤ vL ω) {β : ℝ} (hβ : P.real {ω | v < vL ω} ≤ β) (C : ℝ)
    {L : ℝ → Ω → ℝ} (hL : ∀ p ω, L p ω = vL ω * (∑ j, (2 * shrink w p j - shrink w p j ^ 2) * (1 - w j / ∑ i, w i) - C)
      - (√(seen w (fun j => shrink w p j ^ 2) fun j => μ j + ε j ω) + T * ((1 - p) / (1 - p + p * w₁)) * √(vL ω)) ^ 2) :
    P.real {ω | ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ 0 < L p ω ∧ ∫ ω, total w 0 μ (fun j => ε j ω) ∂P - ∫ ω, total w (shrink w p) μ (fun j => ε j ω) ∂P - v * C < L p ω} ≤ 5 / 2 / T ^ 2 + β :=
  vol_gain_shown_all hv h2 m0 cov h1 hlo tileMax_nonneg (fun n j => le_tileMax (by rw [div_le_div_iff₀ (by norm_num) (h1.trans_le (hlo j))]; linarith [hhi j])
    ((div_le_one (h1.trans_le (hlo j))).2 (hlo j)) n) sum_tileMax_le hT vL0 hβ C hL

/-- **A lower limit for the mean gain of a whole procedure**: any rule whose mean total error `ℓ` is known to exceed that of every fixed `k` by at most `C` cohorts' noise. The numbers `L p` are those of
`vol_gain_shown_all`; the largest over all `p` may be used, since one event covers them all. -/
theorem procedure_shown (hv : 0 < v) (h2 : ∀ j, MemLp (ε j) 2 P) (m0 : ∀ j, ∫ ω, ε j ω ∂P = 0) (cov : ∀ i j, ∫ ω, ε i ω * ε j ω ∂P = if i = j then v / w j else 0)
    {ℓ C : ℝ} (hC : ∀ p, 0 ≤ p → p ≤ 1 → ℓ ≤ ∫ ω, total w (shrink w p) μ (fun j => ε j ω) ∂P + v * C)
    {w₁ : ℝ} (h1 : 0 < w₁) (hlo : ∀ j, w₁ ≤ w j) {m : ℕ → ℝ} (mp : ∀ n, 0 ≤ m n) (hm : ∀ n j, (w₁ / w j) ^ 2 * (1 - w₁ / w j) ^ n ≤ m n) {D : ℝ}
    (hD : ∀ N, ∑ n ∈ range N, ((n : ℝ) + 1) * m n ≤ D) {T : ℝ} (hT : 0 < T) {vL : Ω → ℝ} (vL0 : ∀ ω, 0 ≤ vL ω) {β : ℝ} (hβ : P.real {ω | v < vL ω} ≤ β)
    {L : ℝ → Ω → ℝ} (hL : ∀ p ω, L p ω = vL ω * (∑ j, (2 * shrink w p j - shrink w p j ^ 2) * (1 - w j / ∑ i, w i) - C)
      - (√(seen w (fun j => shrink w p j ^ 2) fun j => μ j + ε j ω) + T * ((1 - p) / (1 - p + p * w₁)) * √(vL ω)) ^ 2) :
    P.real {ω | ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ 0 < L p ω ∧ ∫ ω, total w 0 μ (fun j => ε j ω) ∂P - ℓ < L p ω} ≤ D / T ^ 2 + β := by
  refine le_trans (measureReal_mono ?_) (vol_gain_shown_all hv h2 m0 cov h1 hlo mp hm hD hT vL0 hβ C hL)
  rintro ω ⟨p, p0, p1, l0, l1⟩
  exact ⟨p, p0, p1, l0, by linarith [hC p p0 p1]⟩

omit [IsProbabilityMeasure P] [Fintype J] [Nonempty J] in
lemma cov_of_indep {t : J → Ω → ℝ} (hi : iIndepFun (fun j ω => (ε j ω, t j ω)) P) (h2 : ∀ j, MemLp (ε j) 2 P) (m0 : ∀ j, ∫ ω, ε j ω ∂P = 0)
    (m2 : ∀ j, ∫ ω, ε j ω ^ 2 ∂P = v / w j) (i j : J) : ∫ ω, ε i ω * ε j ω ∂P = if i = j then v / w j else 0 := by
  have hie : iIndepFun ε P := hi.comp (fun _ y => y.1) fun j => by fun_prop
  split_ifs with h
  · subst h; rw [← m2 i]; simp only [sq]
  · have := (hie.indepFun h).integral_mul_eq_mul_integral (h2 i).aestronglyMeasurable (h2 j).aestronglyMeasurable
    simp only [Pi.mul_apply, m0, mul_zero] at this
    exact this

/-- **The gain of credibility with `k` chosen by the score with own noise estimates on the same data**, any claims law with a variance. `t j` is cohort `j`'s own unbiased estimate of the one `v`, with
`E(wε² − t)² ≤ κv²`: `κ = 2n/(n − 1)` with `n` separate years, for every law (`years_sq`). No volume exceeds five times the smallest. `vL` as from `lower_limit`. -/
theorem procedure_shown_five {κ : ℝ} (hv : 0 < v) (hκ : 0 ≤ κ) {t : J → Ω → ℝ} (hi : iIndepFun (fun j ω => (ε j ω, t j ω)) P) (h2 : ∀ j, MemLp (ε j) 2 P)
    (m0 : ∀ j, ∫ ω, ε j ω ∂P = 0) (m2 : ∀ j, ∫ ω, ε j ω ^ 2 ∂P = v / w j) (hq : ∀ j, MemLp (fun ω => w j * ε j ω ^ 2 - t j ω) 2 P) (t0 : ∀ j ω, 0 ≤ t j ω)
    (tm : ∀ j, ∫ ω, t j ω ∂P = v) (m4 : ∀ j, ∫ ω, (w j * ε j ω ^ 2 - t j ω) ^ 2 ∂P ≤ κ * v ^ 2) {ph : Ω → ℝ} (hph : ∀ ω, 0 ≤ ph ω ∧ ph ω ≤ 1)
    (hbest : ∀ ω p, 0 ≤ p → p ≤ 1 → ownScore w (fun j => μ j + ε j ω) (fun j => t j ω) (ph ω) ≤ ownScore w (fun j => μ j + ε j ω) (fun j => t j ω) p)
    {w₁ : ℝ} (h1 : 0 < w₁) (hlo : ∀ j, w₁ ≤ w j) (hhi : ∀ j, w j ≤ 5 * w₁) {T : ℝ} (hT : 0 < T) {vL : Ω → ℝ} (vL0 : ∀ ω, 0 ≤ vL ω)
    {β : ℝ} (hβ : P.real {ω | v < vL ω} ≤ β) {L : ℝ → Ω → ℝ}
    (hL : ∀ p ω, L p ω = vL ω * (∑ j, (2 * shrink w p j - shrink w p j ^ 2) * (1 - w j / ∑ i, w i) - (lawCost (4 / 5) κ * √(Fintype.card J) + 6))
      - (√(seen w (fun j => shrink w p j ^ 2) fun j => μ j + ε j ω) + T * ((1 - p) / (1 - p + p * w₁)) * √(vL ω)) ^ 2) :
    P.real {ω | ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ 0 < L p ω ∧
      ∫ ω, total w 0 μ (fun j => ε j ω) ∂P - ∫ ω, total w (shrink w (ph ω)) μ (fun j => ε j ω) ∂P < L p ω} ≤ 5 / 2 / T ^ 2 + β := by
  have hw : ∀ j, 0 < w j := fun j => h1.trans_le (hlo j)
  refine procedure_shown hv h2 m0 (cov_of_indep hi h2 m0 m2) (fun p p0 p1 => ?_) h1 hlo tileMax_nonneg (fun n j => le_tileMax (by rw [div_le_div_iff₀ (by norm_num) (hw j)]; linarith [hhi j])
    ((div_le_one (hw j)).2 (hlo j)) n) sum_tileMax_le hT vL0 hβ hL
  have k := integral_ownScore_law_le (μ := μ) (v := fun _ => v) (vm := v) (δ := 4 / 5) h1 hlo (fun j => by linarith [hhi j]) (by norm_num) (by norm_num) (fun _ => hv.le) (fun _ => le_rfl) hv.le hκ hi h2 m0 m2 hq
    t0 tm m4 t0 (fun _ => le_rfl) hph (p := p) (fun ω => hbest ω p p0 p1) (fun ω => hbest ω 1 zero_le_one le_rfl) (F := fun _ => 0) (integrable_const _) fun ω => by simp
  have e1 : √(v * ∑ _j : J, v) = v * √(Fintype.card J) := by
    rw [sum_const, nsmul_eq_mul, card_univ, show v * (Fintype.card J * v) = v ^ 2 * Fintype.card J by ring, Real.sqrt_mul (sq_nonneg v), Real.sqrt_sq hv.le]
  rw [e1, integral_zero] at k
  simp only [total_shrink]
  linarith

/-- **The same at equal volumes**, with smaller constants: `D = 1` and `C = (4 + √κ)√J + 2`. -/
theorem procedure_shown_equal {κ : ℝ} (hv : 0 < v) (hκ : 0 ≤ κ) {t : J → Ω → ℝ} (hi : iIndepFun (fun j ω => (ε j ω, t j ω)) P) (h2 : ∀ j, MemLp (ε j) 2 P)
    (m0 : ∀ j, ∫ ω, ε j ω ∂P = 0) (m2 : ∀ j, ∫ ω, ε j ω ^ 2 ∂P = v / w j) (hq : ∀ j, MemLp (fun ω => w j * ε j ω ^ 2 - t j ω) 2 P) (t0 : ∀ j ω, 0 ≤ t j ω)
    (tm : ∀ j, ∫ ω, t j ω ∂P = v) (m4 : ∀ j, ∫ ω, (w j * ε j ω ^ 2 - t j ω) ^ 2 ∂P ≤ κ * v ^ 2) {ph : Ω → ℝ} (hph : ∀ ω, 0 ≤ ph ω ∧ ph ω ≤ 1)
    (hbest : ∀ ω p, 0 ≤ p → p ≤ 1 → ownScore w (fun j => μ j + ε j ω) (fun j => t j ω) (ph ω) ≤ ownScore w (fun j => μ j + ε j ω) (fun j => t j ω) p)
    {w₁ : ℝ} (h1 : 0 < w₁) (he : ∀ j, w j = w₁) {T : ℝ} (hT : 0 < T) {vL : Ω → ℝ} (vL0 : ∀ ω, 0 ≤ vL ω)
    {β : ℝ} (hβ : P.real {ω | v < vL ω} ≤ β) {L : ℝ → Ω → ℝ}
    (hL : ∀ p ω, L p ω = vL ω * (∑ j, (2 * shrink w p j - shrink w p j ^ 2) * (1 - w j / ∑ i, w i) - ((4 + √κ) * √(Fintype.card J) + 2))
      - (√(seen w (fun j => shrink w p j ^ 2) fun j => μ j + ε j ω) + T * ((1 - p) / (1 - p + p * w₁)) * √(vL ω)) ^ 2) :
    P.real {ω | ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ 0 < L p ω ∧
      ∫ ω, total w 0 μ (fun j => ε j ω) ∂P - ∫ ω, total w (shrink w (ph ω)) μ (fun j => ε j ω) ∂P < L p ω} ≤ 1 / T ^ 2 + β := by
  have hw : ∀ j, 0 < w j := fun j => by rw [he]; exact h1
  refine procedure_shown hv h2 m0 (cov_of_indep hi h2 m0 m2) (fun p p0 p1 => ?_) h1 (fun j => (he j).ge) (m := fun n => if n = 0 then 1 else 0) (fun n => by split_ifs <;> norm_num)
    (fun n j => by rw [he, div_self h1.ne']; split_ifs with h <;> simp [h]) (fun N => ?_) hT vL0 hβ hL
  · have k := integral_ownScore_law_equal_le (μ := μ) (v := fun _ => v) (vm := v) hw (fun i j => by rw [he, he]) (fun _ => hv.le) (fun _ => le_rfl) hv.le hκ hi h2 m0 m2 hq
      t0 tm m4 hph hbest p0 p1
    have e1 : √(v * ∑ _j : J, v) = v * √(Fintype.card J) := by
      rw [sum_const, nsmul_eq_mul, card_univ, show v * (Fintype.card J * v) = v ^ 2 * Fintype.card J by ring, Real.sqrt_mul (sq_nonneg v), Real.sqrt_sq hv.le]
    rw [e1] at k
    simp only [total_shrink]
    linarith
  · simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_range]; split_ifs <;> simp

end Volumes

end Credibility.GainShown
