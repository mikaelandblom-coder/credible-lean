import Credibility.Moments.CoreMoments
/-!
# Where to put a large-loss cap: the cut-dependence (Finding 66)

A cap at `c` is the layer split at `c` with the top layer at `z = 0` (Finding 52): experience on
the capped losses `L(c) = Σᵢ min(Yᵢ, c)`, the excess at the collective. At a fixed cut nothing is
new (`Layers.mse_diagonal` for the split cap; Gisler's semi-linear premium is the aggregated BLUP,
`Core.predMse_aggregate_eq_blup_add`). Here only the dependence on `c` is proved, distribution-free.

* `hasDerivWithinAt_cappedSum`: pathwise, `L(c)` has right derivative `N(c) = #{Yᵢ > c}`, the
  count above the cut (`hasDerivWithinAt_min_const` per claim).
* `hasDerivWithinAt_const_sub_sq_div`: for `C`, `V` differentiable with `V ≠ 0`,
  `d/dc (λ − C²/V) = −2(C/V)(C' − (C/V)V'/2)`.
* Moment form, for any square-integrable variables whose paths have a right derivative `D` with
  bounded difference quotients (`hasDerivWithinAt_covariance`, `hasDerivWithinAt_variance`):
  `d/dc Cov(μ, X(c)) = Cov(μ, D)` and `d/dc Var X(c) = 2 Cov(X(c), D)`. For the capped mean
  `X̄_L = a·L(c)` (`a = 1/W`) this is `C' = Cov(μ, N̄_c)`, `V' = 2 Cov(X̄_L, N̄_c)`
  (`hasDerivWithinAt_cov_capped`, `hasDerivWithinAt_var_capped`), and Gisler's MSE
  `λ − C²/V` (`gislerMse`) moves at `−2 z_G (Cov(μ, N̄_c) − z_G Cov(X̄_L, N̄_c))` (`hasDerivWithinAt_gislerMse`).
* `gislerMse_lt_iff`: between two cuts (band `Δ`), the higher cut has the smaller MSE iff
  `(C + Cov(μ, Δ))²/(V + 2 Cov(X̄_L, Δ) + Var Δ) > C²/V`, the break-even.
-/

open Filter Topology MeasureTheory ProbabilityTheory Set

noncomputable section

namespace Credibility.LayerCut

/-! ### The pathwise slope -/

/-- The capped loss `Σᵢ min(Yᵢ, c)`. -/
def cappedSum {ι : Type*} [Fintype ι] (Y : ι → ℝ) (c : ℝ) : ℝ := ∑ i, min (Y i) c

/-- The count above the cut, `#{i | Yᵢ > c}`, as a real number. -/
def countAbove {ι : Type*} [Fintype ι] (Y : ι → ℝ) (c : ℝ) : ℝ := ∑ i, if c < Y i then 1 else 0

/-- One claim: `c ↦ min(y, c)` has right derivative `1` if the claim is above the cut and `0`
otherwise. -/
theorem hasDerivWithinAt_min_const (y c : ℝ) :
    HasDerivWithinAt (fun x => min y x) (if c < y then 1 else 0) (Ici c) c := by
  split_ifs with h
  · refine (hasDerivAt_id c).hasDerivWithinAt.congr_of_eventuallyEq ?_ (min_eq_right h.le)
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h)] with x hx
    exact min_eq_right (le_of_lt hx)
  · push Not at h
    refine (hasDerivWithinAt_const c (Ici c) y).congr (fun x hx => ?_) (min_eq_left h)
    exact min_eq_left (h.trans hx)

/-- **The capped loss has slope the count above the cut**: `d⁺/dc Σᵢ min(Yᵢ, c) = #{Yᵢ > c}`. -/
theorem hasDerivWithinAt_cappedSum {ι : Type*} [Fintype ι] (Y : ι → ℝ) (c : ℝ) :
    HasDerivWithinAt (cappedSum Y) (countAbove Y c) (Ici c) c := by
  have h := HasDerivWithinAt.fun_sum (u := Finset.univ) (A := fun i x => min (Y i) x)
    (fun i _ => hasDerivWithinAt_min_const (Y i) c)
  convert h using 1
  · funext x; simp [cappedSum]
  · simp [countAbove]

/-- Each claim's capped size moves by at most the move of the cut. -/
lemma abs_min_sub_min_le (y c c' : ℝ) : |min y c' - min y c| ≤ |c' - c| := by
  simpa using abs_min_sub_min_le_max y c' y c

/-! ### The quotient -/

/-- **Gisler's MSE along the cut**: for `C`, `V` with derivatives `C'`, `V'` and `V ≠ 0`,
`d/dc (λ − C²/V) = −2(C/V)(C' − (C/V)V'/2)`. -/
theorem hasDerivWithinAt_const_sub_sq_div {C V : ℝ → ℝ} {C' V' lam c : ℝ} {s : Set ℝ}
    (hC : HasDerivWithinAt C C' s c) (hV : HasDerivWithinAt V V' s c) (hV0 : V c ≠ 0) :
    HasDerivWithinAt (fun x => lam - C x ^ 2 / V x)
      (-2 * (C c / V c) * (C' - C c / V c * V' / 2)) s c := by
  have h := ((hC.pow 2).div hV hV0).const_sub lam
  convert h using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

/-! ### The moment form -/

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Gisler's MSE for a premium linear in `X` (Gisler 1980): `λ − Cov(M, X)²/Var X`, with `λ` the
variance of the target `M`. At a fixed cut it is the aggregated BLUP's
(`Core.predMse_aggregate_eq_blup_add`); here `X` is the capped mean at the cut. -/
def gislerMse (P : Measure Ω) (lam : ℝ) (M X : Ω → ℝ) : ℝ := lam - cov[M, X; P] ^ 2 / Var[X; P]

/-- Dominated convergence for covariances: if `Fₙ → f`, `Gₙ → g` pointwise, dominated by
`bF`, `bG` with `bF`, `bG`, `bF·bG` integrable, then `cov(Fₙ, Gₙ) → cov(f, g)`. -/
lemma tendsto_covariance_of_dominated {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {F G : ι → Ω → ℝ} {f g bF bG : Ω → ℝ}
    (hF : ∀ᶠ n in l, MemLp (F n) 2 P) (hG : ∀ᶠ n in l, MemLp (G n) 2 P)
    (hf : MemLp f 2 P) (hg : MemLp g 2 P)
    (hbF : ∀ᶠ n in l, ∀ ω, |F n ω| ≤ bF ω) (hbG : ∀ᶠ n in l, ∀ ω, |G n ω| ≤ bG ω)
    (iF : Integrable bF P) (iG : Integrable bG P) (iFG : Integrable (fun ω => bF ω * bG ω) P)
    (limF : ∀ ω, Tendsto (fun n => F n ω) l (𝓝 (f ω)))
    (limG : ∀ ω, Tendsto (fun n => G n ω) l (𝓝 (g ω))) :
    Tendsto (fun n => cov[F n, G n; P]) l (𝓝 cov[f, g; P]) := by
  have hcov : ∀ᶠ n in l, cov[F n, G n; P] = P[F n * G n] - P[F n] * P[G n] := by
    filter_upwards [hF, hG] with n h1 h2 using covariance_eq_sub h1 h2
  rw [covariance_eq_sub hf hg]
  refine Tendsto.congr' (EventuallyEq.symm hcov) (Tendsto.sub ?_ (Tendsto.mul ?_ ?_))
  · refine tendsto_integral_filter_of_dominated_convergence (fun ω => bF ω * bG ω) ?_ ?_ iFG
      (Eventually.of_forall fun ω => (limF ω).mul (limG ω))
    · filter_upwards [hF, hG] with n h1 h2
      exact h1.aestronglyMeasurable.mul h2.aestronglyMeasurable
    · filter_upwards [hbF, hbG] with n h1 h2
      exact Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
        exact mul_le_mul (h1 ω) (h2 ω) (abs_nonneg _) ((abs_nonneg _).trans (h1 ω))
  · refine tendsto_integral_filter_of_dominated_convergence bF ?_ ?_ iF
      (Eventually.of_forall limF)
    · filter_upwards [hF] with n h1 using h1.aestronglyMeasurable
    · filter_upwards [hbF] with n h1 using Eventually.of_forall fun ω => h1 ω
  · refine tendsto_integral_filter_of_dominated_convergence bG ?_ ?_ iG
      (Eventually.of_forall limG)
    · filter_upwards [hG] with n h1 using h1.aestronglyMeasurable
    · filter_upwards [hbG] with n h1 using Eventually.of_forall fun ω => h1 ω

/-- The difference quotient `(X(c') − X(c))/(c' − c)` as a random variable. -/
def quot (X : ℝ → Ω → ℝ) (c c' : ℝ) : Ω → ℝ := fun ω => (c' - c)⁻¹ * (X c' ω - X c ω)

/-- Standing hypotheses of the moment form: square-integrable paths with right derivative `D`
and difference quotients bounded by `B` to the right of `c`. -/
structure RightSlope (P : Measure Ω) (X : ℝ → Ω → ℝ) (D : Ω → ℝ) (c B : ℝ) : Prop where
  memLp : ∀ x, MemLp (X x) 2 P
  deriv : ∀ ω, HasDerivWithinAt (fun x => X x ω) (D ω) (Ici c) c
  bound : ∀ x, c < x → ∀ ω, |X x ω - X c ω| ≤ B * (x - c)

namespace RightSlope

variable {X : ℝ → Ω → ℝ} {D : Ω → ℝ} {c B : ℝ} (h : RightSlope P X D c B)
include h

omit [IsProbabilityMeasure P] in
lemma memLp_quot (x : ℝ) : MemLp (quot X c x) 2 P :=
  ((h.memLp x).sub (h.memLp c)).const_mul _

omit [IsProbabilityMeasure P] in
lemma tendsto_quot (ω : Ω) : Tendsto (fun x => quot X c x ω) (𝓝[>] c) (𝓝 (D ω)) := by
  have := (hasDerivWithinAt_iff_tendsto_slope.1 (h.deriv ω))
  rw [Ici_sdiff_left] at this
  refine this.congr' (Eventually.of_forall fun x => ?_)
  simp [slope_def_field, quot, div_eq_inv_mul]

omit [IsProbabilityMeasure P] in
lemma abs_quot_le {x : ℝ} (hx : c < x) (ω : Ω) : |quot X c x ω| ≤ B := by
  have hpos : 0 < x - c := sub_pos.2 hx
  rw [quot, abs_mul, abs_inv, abs_of_pos hpos, inv_mul_le_iff₀ hpos, mul_comm]
  exact h.bound x hx ω

omit [IsProbabilityMeasure P] in
lemma abs_deriv_le (ω : Ω) : |D ω| ≤ B :=
  le_of_tendsto ((continuous_abs.tendsto _).comp (h.tendsto_quot ω))
    (eventually_nhdsWithin_of_forall fun _ hx => h.abs_quot_le hx ω)

lemma memLp_deriv : MemLp D 2 P := by
  have hm : AEStronglyMeasurable D P :=
    aestronglyMeasurable_of_tendsto_ae (𝓝[>] c) (fun x => (h.memLp_quot x).aestronglyMeasurable)
      (Eventually.of_forall h.tendsto_quot)
  exact MemLp.of_bound hm B (Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs]; exact h.abs_deriv_le ω)

end RightSlope

/-- **Moment form, covariance**: `d⁺/dc Cov(M, X(c)) = Cov(M, D)` for any square-integrable `M`
fixed in `c` (e.g. the cohort's total level). -/
theorem hasDerivWithinAt_covariance {X : ℝ → Ω → ℝ} {D M : Ω → ℝ} {c B : ℝ}
    (h : RightSlope P X D c B) (hM : MemLp M 2 P) :
    HasDerivWithinAt (fun x => cov[M, X x; P]) cov[M, D; P] (Ici c) c := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left]
  have hslope : ∀ x, slope (fun x => cov[M, X x; P]) c x = cov[M, quot X c x; P] := by
    intro x
    rw [slope_def_field, show quot X c x = fun ω => (x - c)⁻¹ * (X x ω - X c ω) from rfl,
      covariance_const_mul_right, div_eq_inv_mul,
      ← covariance_fun_sub_right hM (h.memLp x) (h.memLp c)]
  refine Tendsto.congr (fun x => (hslope x).symm) ?_
  have iM : Integrable (fun ω => |M ω|) P := (hM.integrable one_le_two).abs
  refine tendsto_covariance_of_dominated (bF := fun ω => |M ω|) (bG := fun _ => B)
    (Eventually.of_forall fun _ => hM) (Eventually.of_forall h.memLp_quot) hM h.memLp_deriv
    (Eventually.of_forall fun _ ω => le_rfl)
    (eventually_nhdsWithin_of_forall fun _ hx ω => h.abs_quot_le hx ω)
    iM (integrable_const B) (iM.mul_const B)
    (fun ω => tendsto_const_nhds) h.tendsto_quot

/-- **Moment form, variance**: `d⁺/dc Var X(c) = 2 Cov(X(c), D)`. -/
theorem hasDerivWithinAt_variance {X : ℝ → Ω → ℝ} {D : Ω → ℝ} {c B : ℝ}
    (h : RightSlope P X D c B) :
    HasDerivWithinAt (fun x => Var[X x; P]) (2 * cov[X c, D; P]) (Ici c) c := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left]
  have hvar : ∀ x, Var[X x; P] = cov[X x, X x; P] := fun x =>
    (covariance_self (h.memLp x).aestronglyMeasurable.aemeasurable).symm
  -- `Var A − Var B = cov(A − B, A + B)`.
  have hslope : ∀ x, slope (fun x => Var[X x; P]) c x
      = cov[quot X c x, fun ω => X x ω + X c ω; P] := by
    intro x
    have h1 := h.memLp x
    have h2 := h.memLp c
    rw [slope_def_field, show quot X c x = fun ω => (x - c)⁻¹ * (X x ω - X c ω) from rfl,
      hvar, hvar, covariance_const_mul_left, div_eq_inv_mul,
      show (fun ω => X x ω + X c ω) = X x + X c from rfl,
      covariance_fun_sub_left h1 h2 (h1.add h2), covariance_add_right h1 h1 h2,
      covariance_add_right h2 h1 h2, covariance_comm (X c) (X x)]
    ring
  refine Tendsto.congr (fun x => (hslope x).symm) ?_
  have hlim : 2 * cov[X c, D; P] = cov[D, fun ω => X c ω + X c ω; P] := by
    rw [covariance_comm, show (fun ω => X c ω + X c ω) = fun ω => 2 * X c ω by
      funext ω; ring, covariance_const_mul_right]
  rw [hlim]
  have iX : Integrable (fun ω => |X c ω|) P := ((h.memLp c).integrable one_le_two).abs
  have iG : Integrable (fun ω => 2 * |X c ω| + B) P := (iX.const_mul 2).add (integrable_const B)
  have hnear : ∀ᶠ x in 𝓝[>] c, x ∈ Ioo c (c + 1) := Ioo_mem_nhdsGT (by linarith)
  refine tendsto_covariance_of_dominated (bF := fun _ => B) (bG := fun ω => 2 * |X c ω| + B)
    (Eventually.of_forall h.memLp_quot)
    (Eventually.of_forall fun x => (h.memLp x).add (h.memLp c)) h.memLp_deriv
    ((h.memLp c).add (h.memLp c))
    (eventually_nhdsWithin_of_forall fun _ hx ω => h.abs_quot_le hx ω) ?_
    (integrable_const B) iG (iG.const_mul B) h.tendsto_quot ?_
  · filter_upwards [hnear] with x hx ω
    have hb := h.bound x hx.1 ω
    have hB : 0 ≤ B := (abs_nonneg _).trans (h.abs_quot_le hx.1 ω)
    have : B * (x - c) ≤ B := by
      nlinarith [hx.2]
    calc |X x ω + X c ω| = |(X x ω - X c ω) + 2 * X c ω| := by ring_nf
      _ ≤ |X x ω - X c ω| + |2 * X c ω| := abs_add_le _ _
      _ ≤ 2 * |X c ω| + B := by rw [abs_mul, abs_two]; linarith
  · intro ω
    have hcont : ContinuousWithinAt (fun x => X x ω) (Ici c) c := (h.deriv ω).continuousWithinAt
    have := (hcont.mono Ioi_subset_Ici_self).tendsto
    exact this.add tendsto_const_nhds

/-! ### The capped cohort mean -/

/-- The capped cohort mean `a·Σᵢ min(Yᵢ, c)` (`a = 1/W`) as a random variable. -/
def cappedMean {ι : Type*} [Fintype ι] (a : ℝ) (Y : ι → Ω → ℝ) (c : ℝ) : Ω → ℝ :=
  fun ω => a * cappedSum (fun i => Y i ω) c

/-- The count above the cut per unit, `a·#{i | Yᵢ > c}`. -/
def countMean {ι : Type*} [Fintype ι] (a : ℝ) (Y : ι → Ω → ℝ) (c : ℝ) : Ω → ℝ :=
  fun ω => a * countAbove (fun i => Y i ω) c

/-- Square-integrable claims give the standing hypotheses for the capped mean, with
`B = |a|·#claims`. -/
theorem rightSlope_cappedMean {ι : Type*} [Fintype ι] (a : ℝ) {Y : ι → Ω → ℝ}
    (hY : ∀ i, MemLp (Y i) 2 P) (c : ℝ) :
    RightSlope P (cappedMean a Y) (countMean a Y c) c (|a| * Fintype.card ι) where
  memLp x := by
    exact (memLp_finsetSum Finset.univ fun i _ => (hY i).inf (memLp_const x)).const_mul a
  deriv ω := (hasDerivWithinAt_cappedSum (fun i => Y i ω) c).const_mul a
  bound x hx ω := by
    have hpos : 0 ≤ x - c := (sub_pos.2 hx).le
    simp only [cappedMean, cappedSum, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg a)
    calc |∑ i, (min (Y i ω) x - min (Y i ω) c)| ≤ ∑ i, |min (Y i ω) x - min (Y i ω) c| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, (x - c) := Finset.sum_le_sum fun i _ => by
          simpa [abs_of_nonneg hpos] using abs_min_sub_min_le (Y i ω) c x
      _ = Fintype.card ι * (x - c) := by simp; ring

/-- **`C' = Cov(μ, N̄_c)`**: the covariance of the level with the capped mean moves with the
count above the cut. -/
theorem hasDerivWithinAt_cov_capped {ι : Type*} [Fintype ι] (a : ℝ) {Y : ι → Ω → ℝ}
    (hY : ∀ i, MemLp (Y i) 2 P) {M : Ω → ℝ} (hM : MemLp M 2 P) (c : ℝ) :
    HasDerivWithinAt (fun x => cov[M, cappedMean a Y x; P]) cov[M, countMean a Y c; P]
      (Ici c) c :=
  hasDerivWithinAt_covariance (rightSlope_cappedMean a hY c) hM

/-- **`V' = 2 Cov(X̄_L, N̄_c)`**: the variance of the capped mean moves with its covariance with
the count above the cut. -/
theorem hasDerivWithinAt_var_capped {ι : Type*} [Fintype ι] (a : ℝ) {Y : ι → Ω → ℝ}
    (hY : ∀ i, MemLp (Y i) 2 P) (c : ℝ) :
    HasDerivWithinAt (fun x => Var[cappedMean a Y x; P])
      (2 * cov[cappedMean a Y c, countMean a Y c; P]) (Ici c) c :=
  hasDerivWithinAt_variance (rightSlope_cappedMean a hY c)

/-- **Finding 66, the cut**: Gisler's MSE `λ − C(c)²/V(c)` (`C = Cov(μ, X̄_L)`, `V = Var X̄_L`)
has right derivative `−2 z_G (Cov(μ, N̄_c) − z_G Cov(X̄_L, N̄_c))`, `z_G = C/V`. Raising the cut
pays iff the count above it predicts the level better than the current `z_G` says. -/
theorem hasDerivWithinAt_gislerMse {ι : Type*} [Fintype ι] (a : ℝ) {Y : ι → Ω → ℝ}
    (hY : ∀ i, MemLp (Y i) 2 P) {M : Ω → ℝ} (hM : MemLp M 2 P) (lam c : ℝ)
    (hV : Var[cappedMean a Y c; P] ≠ 0) :
    HasDerivWithinAt (fun x => gislerMse P lam M (cappedMean a Y x))
      (-2 * (cov[M, cappedMean a Y c; P] / Var[cappedMean a Y c; P])
        * (cov[M, countMean a Y c; P] - cov[M, cappedMean a Y c; P] / Var[cappedMean a Y c; P]
          * cov[cappedMean a Y c, countMean a Y c; P])) (Ici c) c := by
  have h := hasDerivWithinAt_const_sub_sq_div (lam := lam) (hasDerivWithinAt_cov_capped a hY hM c)
    (hasDerivWithinAt_var_capped a hY c) hV
  unfold gislerMse
  convert h using 2
  ring

/-- **Two-cut break-even**: with `X₂ = X₁ + Δ` (the higher cut adds the band `Δ`), Gisler's MSE
is smaller at the higher cut iff `(C + Cov(μ, Δ))²/(V + 2 Cov(X₁, Δ) + Var Δ) > C²/V`. -/
theorem gislerMse_lt_iff {M X₁ Δ : Ω → ℝ} (hM : MemLp M 2 P) (h₁ : MemLp X₁ 2 P)
    (hΔ : MemLp Δ 2 P) (lam : ℝ) :
    gislerMse P lam M (fun ω => X₁ ω + Δ ω) < gislerMse P lam M X₁
      ↔ cov[M, X₁; P] ^ 2 / Var[X₁; P]
        < (cov[M, X₁; P] + cov[M, Δ; P]) ^ 2
          / (Var[X₁; P] + 2 * cov[X₁, Δ; P] + Var[Δ; P]) := by
  have hV : Var[fun ω => X₁ ω + Δ ω; P] = Var[X₁; P] + 2 * cov[X₁, Δ; P] + Var[Δ; P] := by
    have e := covariance_add_add h₁ hΔ h₁ hΔ
    rw [covariance_self (X := fun ω => X₁ ω + Δ ω) (h₁.add hΔ).aestronglyMeasurable.aemeasurable,
      covariance_self h₁.aestronglyMeasurable.aemeasurable,
      covariance_self hΔ.aestronglyMeasurable.aemeasurable, covariance_comm Δ X₁] at e
    rw [e]; ring
  rw [gislerMse, gislerMse, hV, show (fun ω => X₁ ω + Δ ω) = X₁ + Δ from rfl,
    covariance_add_right hM h₁ hΔ, sub_lt_sub_iff_left]

end Moments

end Credibility.LayerCut

end
