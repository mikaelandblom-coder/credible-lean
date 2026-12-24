import Credibility.Price.FitCrossTerm
import Mathlib.Probability.Moments.Variance
/-!
# A guarantee for the portfolio: the weight chosen by an unbiased error estimate (Finding 157) [F]

Cohorts `j` with own mean `Xⱼ`, a reference `Rⱼ` (tariff, average, last year's rate), true level `μⱼ`, weights `qⱼ ≥ 0`.
Write `u = X − R`, `δ = μ − R`, noise `u − δ = X − μ`. A rate `R + ωu` has total squared error `Σq(ωu − δ)²`.

* `loss_sub_loss_eq`: rates `R + Σₖ ωₖhₖ`, any columns `hₖ` (`h = u`: own experience against the reference; a second
  column: any fitted rate), the weights solving the normal equations with the noise term replaced by
  an estimate `ĉₖ`. **In every data set the loss exceeds that of any weights whatever by at most
  `ξᵀG⁻¹ξ`**, `G` the columns' Gram matrix, `ξₖ` the error of `ĉₖ` for `Σⱼ qⱼhⱼₖ(Xⱼ − μⱼ)`.
* `truncated_regret_le`: one factor `ω̂ = (1 − N̂/S)⁺`, `S = Σq u²`, `N̂` an estimate of the total noise
  `Σq v`: `max(S, N̂)·(loss(ω̂) − loss(ω)) ≤ ξ²` for every `ω ∈ [0, 1]`, so against own experience
  (`ω = 1`), the reference (`ω = 0`) and any common factor between them. `R` may be the portfolio average; then the
  total to estimate is `Σq uε`, which for the volume-weighted average and `q = w` has mean `(J − 1)σ²`. With equal volumes and
  that `N̂` the factor is Bühlmann–Straub's.
* `integral_truncated_regret_le`: a given reference (`δⱼ` numbers), independent cohorts, any law, `N` the true total noise:
  on average at most `Σⱼ qⱼ² Var(uⱼεⱼ)/N`. With normal noise and `q` the volumes that is two cohorts' noise plus one
  average cohort's `wδ²`; more for skewed claims. It says something against own experience only if `J` exceeds that.
  Without the level term, and with reference and noise from the same data: `PortfolioRegret` (Finding 162).
* `loss_le_of_monotone`: unequal volumes: `ẑ` the best factors by the unbiased score among a class of factors
  increasing in volume (Bühlmann–Straub's `w/(w + k)` for all `k ∈ [0, ∞]`, `monotone_bsZk`): the loss
  exceeds that of any member by at most `4M`, `M` the largest tail sum of the scoring errors in the
  order of the volumes (the technique of Li 1986 and Xie, Kou & Brown 2012; the scoring-error argument of Finding 153). `M` grows like
  `√J`, the total noise like `J`: informative for large portfolios only. It is about the `k` chosen by the score, not Bühlmann–Straub's `k̂`.

These guarantees add an amount. **No rule but the reference itself stays within a fixed factor of the reference**, for a portfolio
as for one cohort (`mse_eq_sq_level_of_exact_at_reference`): it must equal the reference when that is exact, and then loses the
whole `δ²` when it is not. For one cohort the amount is as large as the error itself.
Against own experience alone there is a factor (`mse_le_of_within`): a rate kept within `c` own standard errors of
own experience has at most `(1 + c)²` times its error, for every cohort, level, law and correlation.
-/

open Finset Matrix MeasureTheory ProbabilityTheory

namespace Credibility.SafetyMultiplier

variable {J : Type*} [Fintype J]

section Columns

variable {p : Type*} [Fintype p]

/-- Total squared error of the rates `R + Σₖ ωₖhₖ`, `δ` the levels minus `R`. -/
def loss (q δ : J → ℝ) (h : J → p → ℝ) (ω : p → ℝ) : ℝ := ∑ j, q j * (∑ k, h j k * ω k - δ j) ^ 2

/-- **The regret in every data set, exactly.** `ω̂` solves `Σⱼqⱼhⱼₖ(Σₗhⱼₗω̂ₗ − uⱼ) = −ĉₖ`; `ξₖ = Σⱼqⱼhⱼₖ(uⱼ − δⱼ) − ĉₖ`;
`b` solves `Gb = ξ`. The excess over *any* `ω` is `ξᵀb` minus a square. -/
theorem loss_sub_loss_eq (q u δ : J → ℝ) (h : J → p → ℝ) (c wh : p → ℝ)
    (hw : ∀ k, ∑ j, q j * h j k * (∑ l, h j l * wh l - u j) = -c k) (b : p → ℝ)
    (hb : ∀ k, ∑ j, q j * h j k * ∑ l, h j l * b l = ∑ j, q j * h j k * (u j - δ j) - c k)
    (ω : p → ℝ) :
    loss q δ h wh - loss q δ h ω = ∑ k, (∑ j, q j * h j k * (u j - δ j) - c k) * b k
      - ∑ j, q j * (∑ k, h j k * (wh k - ω k - b k)) ^ 2 := by
  have sw : ∀ (y : J → ℝ) (x : p → ℝ), ∑ k, (∑ j, q j * h j k * y j) * x k
      = ∑ j, q j * y j * ∑ k, h j k * x k := fun y x => by
    simp only [sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  -- the true normal equations at `ω̂` are off by `ξ = Gb`
  have h1 : ∀ x : p → ℝ, ∑ j, q j * (∑ l, h j l * wh l - δ j) * ∑ k, h j k * x k
      = ∑ j, q j * (∑ l, h j l * b l) * ∑ k, h j k * x k := fun x => by
    rw [← sw, ← sw]
    refine sum_congr rfl fun k _ => ?_
    rw [hb k]
    have := hw k
    congr 1
    calc _ = ∑ j, q j * h j k * (∑ l, h j l * wh l - u j) + ∑ j, q j * h j k * (u j - δ j) := by
          rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
      _ = _ := by rw [this]; ring
  have h2 : ∑ k, (∑ j, q j * h j k * (u j - δ j) - c k) * b k
      = ∑ j, q j * (∑ l, h j l * b l) * ∑ k, h j k * b k := by
    rw [← sw]; exact sum_congr rfl fun k _ => by rw [hb k]
  have h3 : ∑ j, (q j * ∑ l, h j l * wh l - q j * δ j) * (∑ k, h j k * wh k - ∑ k, h j k * ω k)
      = ∑ j, q j * (∑ l, h j l * b l) * (∑ k, h j k * wh k - ∑ k, h j k * ω k) := by
    have a1 := h1 wh
    have a2 := h1 ω
    simp only [mul_sub, sub_mul, sum_sub_distrib] at a1 a2 ⊢
    linarith
  rw [h2]
  simp only [loss, mul_sub, sum_sub_distrib]
  have e : ∀ j, q j * (∑ k, h j k * wh k - δ j) ^ 2 - q j * (∑ k, h j k * ω k - δ j) ^ 2
      - (q j * (∑ l, h j l * b l) * ∑ k, h j k * b k
        - q j * (∑ k, h j k * wh k - ∑ k, h j k * ω k - ∑ k, h j k * b k) ^ 2)
      = 2 * ((q j * ∑ l, h j l * wh l - q j * δ j) * (∑ k, h j k * wh k - ∑ k, h j k * ω k))
        - 2 * (q j * (∑ l, h j l * b l) * (∑ k, h j k * wh k - ∑ k, h j k * ω k)) := fun j => by
    ring
  rw [← sub_eq_zero, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib,
    sum_congr rfl fun j _ => e j, sum_sub_distrib, ← mul_sum, ← mul_sum]
  rw [h3, sub_self]

/-- **…so at most `ξᵀG⁻¹ξ` above any weights.** -/
theorem loss_le_add (q u δ : J → ℝ) (hq : ∀ j, 0 ≤ q j) (h : J → p → ℝ) (c wh : p → ℝ)
    (hw : ∀ k, ∑ j, q j * h j k * (∑ l, h j l * wh l - u j) = -c k) (b : p → ℝ)
    (hb : ∀ k, ∑ j, q j * h j k * ∑ l, h j l * b l = ∑ j, q j * h j k * (u j - δ j) - c k)
    (ω : p → ℝ) :
    loss q δ h wh ≤ loss q δ h ω + ∑ k, (∑ j, q j * h j k * (u j - δ j) - c k) * b k := by
  have h1 := loss_sub_loss_eq q u δ h c wh hw b hb ω
  have h2 : 0 ≤ ∑ j, q j * (∑ k, h j k * (wh k - ω k - b k)) ^ 2 :=
    sum_nonneg fun j _ => mul_nonneg (hq j) (sq_nonneg _)
  linarith

end Columns

/-! ### One factor, cut at zero -/

/-- The fitted factor `(1 − N̂/S)⁺`, `S = Σq u²`. -/
noncomputable def factor (q u : J → ℝ) (N : ℝ) : ℝ := max (1 - N / ∑ j, q j * u j ^ 2) 0

/-- **One factor for the portfolio against the best common factor**, in every data set and for every `ω ∈ [0, 1]`,
own experience (`1`) and the reference (`0`) included. `ξ = Σq u(u − δ) − N`: the error of `N` for the
total noise. -/
theorem truncated_regret_le (q u δ : J → ℝ) {N : ℝ} (hN : 0 ≤ N)
    (hS : 0 < ∑ j, q j * u j ^ 2) {ω : ℝ} (h0 : 0 ≤ ω) (h1 : ω ≤ 1) :
    max (∑ j, q j * u j ^ 2) N * (∑ j, q j * (factor q u N * u j - δ j) ^ 2
        - ∑ j, q j * (ω * u j - δ j) ^ 2) ≤ (∑ j, q j * (u j * (u j - δ j)) - N) ^ 2 := by
  set S := ∑ j, q j * u j ^ 2 with hSd
  set Q := ∑ j, q j * (u j * δ j) with hQ
  have e : ∀ x : ℝ, ∑ j, q j * (x * u j - δ j) ^ 2 = x ^ 2 * S - 2 * x * Q + ∑ j, q j * δ j ^ 2 := by
    intro x
    simp only [hSd, hQ, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  have e2 : ∑ j, q j * (u j * (u j - δ j)) = S - Q := by
    simp only [hSd, hQ, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [e, e, e2, factor]
  rcases le_total N S with h | h
  · have h3 : 0 ≤ 1 - N / S := sub_nonneg.2 ((div_le_one hS).2 h)
    rw [max_eq_left h3, max_eq_left h]
    have h4 : S * (((1 - N / S) ^ 2 * S - 2 * (1 - N / S) * Q + ∑ j, q j * δ j ^ 2)
        - (ω ^ 2 * S - 2 * ω * Q + ∑ j, q j * δ j ^ 2))
        = (S - Q - N) ^ 2 - (ω * S - Q) ^ 2 := by field_simp; ring
    rw [h4]
    linarith [sq_nonneg (ω * S - Q)]
  · have h3 : 1 - N / S ≤ 0 := sub_nonpos.2 ((one_le_div hS).2 h)
    rw [max_eq_right h3, max_eq_right h]
    -- the difference is a square plus `Nω(2 − ω)(N − S)`
    have h5 : 0 ≤ N * ω * (2 - ω) * (N - S) :=
      mul_nonneg (mul_nonneg (mul_nonneg hN h0) (by linarith)) (by linarith)
    nlinarith [sq_nonneg (Q - N * ω + (N - S))]

/-- **On average, for independent cohorts and any laws**: with `N = Σqⱼvⱼ` the true total noise, the fitted
factor loses at most `Σqⱼ²Var(uⱼεⱼ)/N` against every `ω ∈ [0, 1]`. `ε` the noise, `δ` the levels minus the
reference (numbers, so the reference is not computed from the same data), `u = δ + ε`. `vⱼ` is the noise variance when
`E εⱼ = 0`. -/
theorem integral_truncated_regret_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : J → Ω → ℝ} {q δ v : J → ℝ} (hN : 0 < ∑ j, q j * v j)
    (h2 : ∀ j, MemLp (fun x => (δ j + ε j x) * ε j x) 2 P)
    (hv : ∀ j, P[fun x => (δ j + ε j x) * ε j x] = v j)
    (hind : Pairwise fun i j => IndepFun (ε i) (ε j) P)
    (hS : ∀ᵐ x ∂P, 0 < ∑ j, q j * (δ j + ε j x) ^ 2) {ω : ℝ} (h0 : 0 ≤ ω) (h1 : ω ≤ 1)
    (hi : Integrable (fun x => ∑ j, q j * (factor q (fun j => δ j + ε j x) (∑ j, q j * v j)
        * (δ j + ε j x) - δ j) ^ 2 - ∑ j, q j * (ω * (δ j + ε j x) - δ j) ^ 2) P) :
    P[fun x => ∑ j, q j * (factor q (fun j => δ j + ε j x) (∑ j, q j * v j)
        * (δ j + ε j x) - δ j) ^ 2 - ∑ j, q j * (ω * (δ j + ε j x) - δ j) ^ 2]
      ≤ (∑ j, q j ^ 2 * Var[fun x => (δ j + ε j x) * ε j x; P]) / ∑ j, q j * v j := by
  set N := ∑ j, q j * v j with hNd
  have hY : ∀ j, MemLp (fun x => q j * ((δ j + ε j x) * ε j x)) 2 P := fun j => (h2 j).const_mul _
  have hsum : MemLp (fun x => ∑ j, q j * ((δ j + ε j x) * ε j x)) 2 P :=
    memLp_finsetSum _ fun j _ => hY j
  have hmean : P[fun x => ∑ j, q j * ((δ j + ε j x) * ε j x)] = N := by
    rw [integral_finsetSum _ fun j _ => (hY j).integrable one_le_two]
    exact sum_congr rfl fun j _ => by rw [integral_const_mul, hv]
  have hvar : P[fun x => (∑ j, q j * ((δ j + ε j x) * ε j x) - N) ^ 2]
      = ∑ j, q j ^ 2 * Var[fun x => (δ j + ε j x) * ε j x; P] := by
    have e1 := variance_eq_integral hsum.aestronglyMeasurable.aemeasurable
    rw [hmean] at e1
    rw [← e1]
    have e2 : (fun x => ∑ j, q j * ((δ j + ε j x) * ε j x))
        = ∑ j, fun x => q j * ((δ j + ε j x) * ε j x) := by funext x; simp
    rw [e2, IndepFun.variance_sum (fun j _ => hY j) fun i _ j _ hij => ?_]
    · exact sum_congr rfl fun j _ => variance_const_mul _ _ _
    · exact (hind hij).comp (φ := fun y => q i * ((δ i + y) * y))
        (ψ := fun y => q j * ((δ j + y) * y)) (by fun_prop) (by fun_prop)
  have hsq : Integrable (fun x => (∑ j, q j * ((δ j + ε j x) * ε j x) - N) ^ 2) P :=
    (hsum.sub (memLp_const N)).integrable_sq
  rw [le_div_iff₀ hN, ← hvar, mul_comm, ← integral_const_mul]
  refine integral_mono_ae (hi.const_mul N) hsq (hS.mono fun x hx => ?_)
  have h3 := truncated_regret_le q (fun j => δ j + ε j x) δ hN.le hx h0 h1
  simp only [add_sub_cancel_left] at h3
  rcases le_total 0 (∑ j, q j * (factor q (fun j => δ j + ε j x) N * (δ j + ε j x) - δ j) ^ 2
      - ∑ j, q j * (ω * (δ j + ε j x) - δ j) ^ 2) with h | h
  · exact (mul_le_mul_of_nonneg_right (le_max_right _ _) h).trans h3
  · exact (mul_nonpos_of_nonneg_of_nonpos hN.le h).trans (sq_nonneg _)

/-! ### Factors that increase with the volume -/

/-- Summation by parts: factors increasing from `0` to at most `B` pick up at most `B` times the largest tail sum. -/
lemma abs_sum_mul_le_of_monotone : ∀ {n : ℕ} (z ξ : Fin n → ℝ) {B M : ℝ}, Monotone z → (∀ i, 0 ≤ z i) →
    (∀ i, z i ≤ B) → 0 ≤ B → (∀ m : Fin n, |∑ i with m ≤ i, ξ i| ≤ M) → 0 ≤ M →
    |∑ i, z i * ξ i| ≤ B * M := by
  intro n
  induction n with
  | zero => intro z ξ B M _ _ _ hB _ hM; simpa using mul_nonneg hB hM
  | succ n ih =>
    intro z ξ B M hz h0 hB hB0 hM hM0
    have e : ∑ i, z i * ξ i = z 0 * ∑ i, ξ i + ∑ i : Fin n, (z i.succ - z 0) * ξ i.succ := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := ξ), mul_add, mul_sum, add_assoc,
        ← sum_add_distrib]
      congr 1
      exact sum_congr rfl fun i _ => by ring
    have h1 : |∑ i, ξ i| ≤ M := by simpa using hM 0
    have h2 := ih (fun i => z i.succ - z 0) (fun i => ξ i.succ) (B := B - z 0) (M := M)
      (fun i j hij => sub_le_sub_right (hz (Fin.succ_le_succ_iff.2 hij)) _)
      (fun i => sub_nonneg.2 (hz (Fin.zero_le _))) (fun i => sub_le_sub_right (hB _) _)
      (sub_nonneg.2 (hB 0)) (fun m => by
        have := hM m.succ
        rw [sum_filter, Fin.sum_univ_succ] at this
        simpa [sum_filter, Fin.succ_le_succ_iff] using this) hM0
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (h0 0)]
    have := mul_le_mul_of_nonneg_left h1 (h0 0)
    linarith

omit [Fintype J] in
/-- Bühlmann–Straub's factor increases with the volume, for every `k ≥ 0`. -/
lemma monotone_bsZk [Preorder J] {W : J → ℝ} (hW : ∀ j, 0 < W j) (hm : Monotone W) {k : ℝ}
    (hk : 0 ≤ k) : Monotone (Cumulants.bsZk W k) := fun i j hij => by
  have h1 := hW i
  have h2 := hm hij
  unfold Cumulants.bsZk
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right h2 hk]

/-- **Unequal volumes: every factor that increases with the volume at once**, in every data set. Cohorts in the
order of their volumes, `v̂ⱼ` an estimate of the noise. If `ẑ` scores at least as well as `z` by
`Σqⱼ((1 − zⱼ)²uⱼ² + 2zⱼv̂ⱼ)`, both increasing with values in `[0, 1]`, its loss is at most `4M` larger, `M` a bound on the
tail sums of `ξⱼ = qⱼ(v̂ⱼ − uⱼεⱼ)`. -/
theorem loss_le_of_monotone {n : ℕ} (q u δ vh z zh : Fin n → ℝ) (hz : Monotone z) (hzh : Monotone zh)
    (h0 : ∀ i, 0 ≤ z i) (h1 : ∀ i, z i ≤ 1) (h0' : ∀ i, 0 ≤ zh i) (h1' : ∀ i, zh i ≤ 1)
    (hscore : ∑ j, q j * ((1 - zh j) ^ 2 * u j ^ 2 + 2 * zh j * vh j)
      ≤ ∑ j, q j * ((1 - z j) ^ 2 * u j ^ 2 + 2 * z j * vh j)) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ m : Fin n, |∑ j with m ≤ j, q j * (vh j - u j * (u j - δ j))| ≤ M) :
    ∑ j, q j * (zh j * u j - δ j) ^ 2 ≤ ∑ j, q j * (z j * u j - δ j) ^ 2 + 4 * M := by
  have a1 := abs_le.1 (abs_sum_mul_le_of_monotone z _ hz h0 h1 zero_le_one hM hM0)
  have a2 := abs_le.1 (abs_sum_mul_le_of_monotone zh _ hzh h0' h1' zero_le_one hM hM0)
  -- score = loss + 2Σzξ + a term common to all rules
  have e : ∀ x : Fin n → ℝ, ∑ j, q j * ((1 - x j) ^ 2 * u j ^ 2 + 2 * x j * vh j)
      = ∑ j, q j * (x j * u j - δ j) ^ 2
        + 2 * ∑ j, x j * (q j * (vh j - u j * (u j - δ j)))
        + ∑ j, q j * (u j ^ 2 - δ j ^ 2) := fun x => by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [e, e] at hscore
  linarith [a1.1, a1.2, a2.1, a2.2]

/-! ### One cohort -/

section One

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **No factor against the reference.** `P₀` the law of all data when the reference is exact, `P₁` when the
cohort's level is `δ` away, with no event impossible under `P₀` but possible under `P₁` (normal noise, for example).
A rule (its distance `r` from the reference) without error under `P₀`, as any rule within a fixed factor
of the reference must be, has error `δ²` under `P₁`, however small the error of own experience. -/
theorem mse_eq_sq_level_of_exact_at_reference {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hac : P₁ ≪ P₀) {r : Ω → ℝ} (hr : MemLp r 2 P₀) (h0 : P₀[fun x => r x ^ 2] = 0) (δ : ℝ) :
    P₁[fun x => (r x - δ) ^ 2] = δ ^ 2 := by
  have h1 : (fun x => r x ^ 2) =ᵐ[P₀] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hr.integrable_sq).1 h0
  have h2 : (fun x => (r x - δ) ^ 2) =ᵐ[P₁] fun _ => δ ^ 2 := by
    filter_upwards [hac.ae_le h1] with x hx
    have : r x = 0 := by simpa using hx
    rw [this]; ring
  rw [integral_congr_ae h2]; simp

/-- **Own experience as the benchmark, one cohort**: a rate `r` that stays within `c·s` of own experience `X`,
`s²` with mean at most the own error `E(X − μ)²`, has error at most `(1 + c)²E(X − μ)²`: any level, law, dependence. -/
theorem mse_le_of_within {P : Measure Ω} {X r s μ : Ω → ℝ} (hX : MemLp (fun x => X x - μ x) 2 P)
    (hr : MemLp (fun x => r x - μ x) 2 P) (hs : MemLp s 2 P) {c : ℝ} (hc : 0 ≤ c)
    (hw : ∀ x, |r x - X x| ≤ c * s x)
    (hE : P[fun x => s x ^ 2] ≤ P[fun x => (X x - μ x) ^ 2]) :
    P[fun x => (r x - μ x) ^ 2] ≤ (1 + c) ^ 2 * P[fun x => (X x - μ x) ^ 2] := by
  have hpt : ∀ x, (r x - μ x) ^ 2 ≤ (1 + c) * ((X x - μ x) ^ 2 + c * s x ^ 2) := fun x => by
    have h1 : |r x - μ x| ≤ |X x - μ x| + c * s x := by
      have := abs_sub_le (r x) (X x) (μ x); linarith [hw x]
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h2
    have h3 := sq_abs (X x - μ x)
    nlinarith [mul_nonneg hc (sq_nonneg (|X x - μ x| - s x))]
  have h4 := integral_mono hr.integrable_sq
    ((hX.integrable_sq.add (hs.integrable_sq.const_mul c)).const_mul (1 + c)) hpt
  have e : P[fun x => (1 + c) * ((X x - μ x) ^ 2 + c * s x ^ 2)]
      = (1 + c) * (P[fun x => (X x - μ x) ^ 2] + c * P[fun x => s x ^ 2]) := by
    rw [integral_const_mul, integral_add hX.integrable_sq (hs.integrable_sq.const_mul c),
      integral_const_mul]
  refine h4.trans (e.le.trans ?_)
  have := mul_le_mul_of_nonneg_left hE hc
  nlinarith

end One

end Credibility.SafetyMultiplier
