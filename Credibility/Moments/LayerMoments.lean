import Credibility.Models.Layers
/-!
# Moments of claim-size layers in one cell (Finding 53, moment layer)

A cell (cohort × year) has `N` claims with sizes `Y₀, Y₁, …`, the count independent of the sizes
and the sizes of each other. A *band function* `g` picks a part of each claim: the loss in a layer,
`g y = min (max (y − a) 0) (b − a)`, or the indicator that a claim reaches it. The cell's band
total is the random sum `Σ_{i < N} g(Yᵢ)` (`csum`). Only moments enter: `E g(Y)`, `E h(Y)`,
`E g(Y)h(Y)`, and `E N`, `E N²`; no claim-count or size law is assumed (the count is bounded,
`N ≤ M`, so all sums are finite).

* `integral_csum`: `E Σ g(Yᵢ) = E N · E g(Y)` (Wald's identity);
* `integral_csum_mul`: `E[Σ g(Yᵢ) · Σ h(Yₖ)] = E N · E[gh] + E[N(N − 1)] · E g · E h`;
* `covariance_csum`: `cov = E N · E[gh] + (Var N − E N) · E g · E h`;
* `covariance_csum_disjoint`: for *disjoint* bands (`g h = 0`: claims by size band, e.g. the
  count or loss of claims below 25k and of claims from 25k to 250k)
  `cov = (Var N − E N) · E g · E h`. So size bands of one cell are uncorrelated exactly when the
  count is equidispersed (`Var N = E N`, as for a Poisson count), and positively correlated when it
  is overdispersed. Layer *slices* of the same claims are not disjoint (a claim above 25k fills the
  first layer and enters the second), so their covariance keeps the `E N · E[gh] > 0` term in
  every world. With uncorrelated noise the joint blend of the band pieces equals the separate
  ones when the levels are uncorrelated too (`FreqSev.blupW_eq_separate`).
* `bandCov_eq_diagonal`, `bestZ_bands_of_equidispersed`: for size bands with an equidispersed
  count the noise matrix of a cell's band totals is diagonal, `E N · E[g_a²]`, so with
  uncorrelated band levels the best matrix blend of the bands (`Layers.layerMoments`) is the
  separate one, `Z* = diag(λ_a/(λ_a + E N · E[g_a²]))` (`Layers.bestZ_diagonal`);
* `covariance_csum_streams` (Finding 54): with a claim stream per band (counts dependent in any
  way, independent of the sizes), `cov = cov(N₁, N₂) · E g · E h`. So band noise is uncorrelated
  iff the band *counts* are, whatever each band's own dispersion: only shocks shared by the bands
  correlate them (Lindskog & McNeil 2003's common shocks are the case `cov(N₁, N₂) > 0`).

The identity is classical compound-sum algebra (e.g. Klugman, Panjer & Willmot, *Loss Models*,
for `g = h`); its use to decide when layered pieces can be blended separately is new here.
-/

open MeasureTheory ProbabilityTheory Finset

namespace Credibility.LayerMoments

variable {Ω : Type*}

/-- The sources of a cell: the claim count (as a real number) and the claim sizes. -/
def src (N : Ω → ℕ) (Y : ℕ → Ω → ℝ) : Option ℕ → Ω → ℝ
  | none => fun ω => (N ω : ℝ)
  | some i => Y i

/-- `1{i < N}`, whether the cell has an `i`-th claim. -/
def ind (N : Ω → ℕ) (i : ℕ) (ω : Ω) : ℝ := if i < N ω then 1 else 0

/-- The cell's band total `Σ_{i < N} g(Yᵢ)`. -/
def csum (N : Ω → ℕ) (Y : ℕ → Ω → ℝ) (g : ℝ → ℝ) (ω : Ω) : ℝ :=
  ∑ i ∈ range (N ω), g (Y i ω)

lemma csum_eq (N : Ω → ℕ) (Y : ℕ → Ω → ℝ) (g : ℝ → ℝ) {M : ℕ} (hNM : ∀ ω, N ω ≤ M) (ω : Ω) :
    csum N Y g ω = ∑ i ∈ range M, ind N i ω * g (Y i ω) := by
  rw [← sum_range_add_sum_Ico _ (hNM ω), csum]
  have h1 : ∑ i ∈ range (N ω), ind N i ω * g (Y i ω) = ∑ i ∈ range (N ω), g (Y i ω) :=
    sum_congr rfl fun i hi => by simp [ind, mem_range.1 hi]
  have h2 : ∑ i ∈ Ico (N ω) M, ind N i ω * g (Y i ω) = 0 :=
    sum_eq_zero fun i hi => by simp [ind, not_lt.2 (mem_Ico.1 hi).1]
  rw [h1, h2, add_zero]

lemma sum_ind (N : Ω → ℕ) {M : ℕ} (hNM : ∀ ω, N ω ≤ M) (ω : Ω) :
    ∑ i ∈ range M, ind N i ω = (N ω : ℝ) := by
  have := csum_eq N (fun _ _ => 0) (fun _ => 1) hNM ω
  simp only [csum, sum_const, card_range, nsmul_eq_mul, mul_one] at this
  exact this.symm

lemma ind_sq (N : Ω → ℕ) (i : ℕ) (ω : Ω) : ind N i ω * ind N i ω = ind N i ω := by
  unfold ind; split_ifs <;> norm_num

lemma ind_eq_comp (N : Ω → ℕ) (Y : ℕ → Ω → ℝ) (i : ℕ) :
    ind N i = (fun x : ℝ => if (i : ℝ) < x then (1 : ℝ) else 0) ∘ src N Y none := by
  funext ω; simp [ind, src, Nat.cast_lt]

lemma norm_ind_le (N : Ω → ℕ) (i : ℕ) (ω : Ω) : ‖ind N i ω‖ ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

variable [MeasurableSpace Ω] {P : Measure Ω}

lemma measurable_step (i : ℕ) : Measurable fun x : ℝ => if (i : ℝ) < x then (1 : ℝ) else 0 :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

lemma measurable_ind (N : Ω → ℕ) (Y : ℕ → Ω → ℝ) (hmeas : ∀ o, Measurable (src N Y o)) (i : ℕ) :
    Measurable (ind N i) := by
  rw [ind_eq_comp N Y i]; exact (measurable_step i).comp (hmeas none)

variable (N : Ω → ℕ) (Y : ℕ → Ω → ℝ) (hind : iIndepFun (src N Y) P)
  (hmeas : ∀ o, Measurable (src N Y o)) {g h : ℝ → ℝ}

include hind hmeas in
/-- `E[1{i < N} f(Yᵢ)] = P(N > i) · E f(Yᵢ)`. -/
lemma integral_ind_mul (i : ℕ) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ ω, ind N i ω * f (Y i ω) ∂P = (∫ ω, ind N i ω ∂P) * ∫ ω, f (Y i ω) ∂P := by
  have hI : IndepFun (src N Y none) (src N Y (some i)) P := hind.indepFun (by simp)
  have h := hI.comp (measurable_step i) hf
  rw [ind_eq_comp N Y i]
  exact h.integral_fun_mul_eq_mul_integral
    ((measurable_step i).comp (hmeas none)).aestronglyMeasurable
    (hf.comp (hmeas (some i))).aestronglyMeasurable

include hind hmeas in
/-- For `i ≠ k`: `E[1{i<N}1{k<N} g(Yᵢ)h(Yₖ)] = E[1{i<N}1{k<N}] · E g(Yᵢ) · E h(Yₖ)`. -/
lemma integral_ind_mul_ne {i k : ℕ} (hik : i ≠ k) (hg : Measurable g) (hh : Measurable h) :
    ∫ ω, ind N i ω * ind N k ω * (g (Y i ω) * h (Y k ω)) ∂P
      = (∫ ω, ind N i ω * ind N k ω ∂P) * ((∫ ω, g (Y i ω) ∂P) * ∫ ω, h (Y k ω) ∂P) := by
  have hd : Disjoint ({none} : Finset (Option ℕ)) {some i, some k} := by simp
  have hφ : Measurable fun x : ((o : ({none} : Finset (Option ℕ))) → ℝ) =>
      (if (i : ℝ) < x ⟨none, mem_singleton_self _⟩ then (1 : ℝ) else 0) *
        (if (k : ℝ) < x ⟨none, mem_singleton_self _⟩ then (1 : ℝ) else 0) :=
    ((measurable_step i).comp (measurable_pi_apply _)).mul
      ((measurable_step k).comp (measurable_pi_apply _))
  have hψ : Measurable fun x : ((o : ({some i, some k} : Finset (Option ℕ))) → ℝ) =>
      g (x ⟨some i, by simp⟩) * h (x ⟨some k, by simp⟩) :=
    (hg.comp (measurable_pi_apply _)).mul (hh.comp (measurable_pi_apply _))
  have H := (hind.indepFun_finset {none} {some i, some k} hd hmeas).comp hφ hψ
  have H2 := H.integral_fun_mul_eq_mul_integral (hφ.comp (by fun_prop)).aestronglyMeasurable
    (hψ.comp (by fun_prop)).aestronglyMeasurable
  have hgk : IndepFun (src N Y (some i)) (src N Y (some k)) P := hind.indepFun (by simpa using hik)
  have H3 := (hgk.comp hg hh).integral_fun_mul_eq_mul_integral
    (hg.comp (hmeas (some i))).aestronglyMeasurable (hh.comp (hmeas (some k))).aestronglyMeasurable
  simp only [Function.comp, src] at H2 H3
  simp only [ind_eq_comp N Y, Function.comp, src]
  rw [H2, H3]

variable [IsProbabilityMeasure P]

include hmeas in
lemma integrable_ind (i : ℕ) : Integrable (ind N i) P := by
  refine Integrable.of_bound (measurable_ind N Y hmeas i).aestronglyMeasurable 1 ?_
  exact Filter.Eventually.of_forall (norm_ind_le N i)

include hind hmeas in
/-- **Wald's identity**: `E Σ_{i<N} g(Yᵢ) = E N · E g(Y)`. -/
theorem integral_csum {M : ℕ} (hNM : ∀ ω, N ω ≤ M) (hg : Measurable g)
    (hgi : ∀ i, Integrable (fun ω => g (Y i ω)) P) {mg : ℝ} (hmg : ∀ i, ∫ ω, g (Y i ω) ∂P = mg) :
    ∫ ω, csum N Y g ω ∂P = (∫ ω, (N ω : ℝ) ∂P) * mg := by
  simp only [csum_eq N Y g hNM]
  rw [integral_finsetSum _ fun i _ => (hgi i).bdd_mul (measurable_ind N Y hmeas i).aestronglyMeasurable
    (Filter.Eventually.of_forall (norm_ind_le N i))]
  simp only [integral_ind_mul N Y hind hmeas _ hg, hmg, ← sum_mul]
  rw [← integral_finsetSum _ fun i _ => integrable_ind N Y hmeas i]
  simp only [sum_ind N hNM]

include hind hmeas in
/-- **The second moment of two band totals of one cell**:
`E[Σ g(Yᵢ) · Σ h(Yₖ)] = E N · E[gh] + (E N² − E N) · E g · E h`. -/
theorem integral_csum_mul {M : ℕ} (hNM : ∀ ω, N ω ≤ M) (hg : Measurable g) (hh : Measurable h)
    (hgi : ∀ i, Integrable (fun ω => g (Y i ω)) P) (hhi : ∀ i, Integrable (fun ω => h (Y i ω)) P)
    (hghi : ∀ i, Integrable (fun ω => g (Y i ω) * h (Y i ω)) P)
    {mg mh mgh : ℝ} (hmg : ∀ i, ∫ ω, g (Y i ω) ∂P = mg) (hmh : ∀ i, ∫ ω, h (Y i ω) ∂P = mh)
    (hmgh : ∀ i, ∫ ω, g (Y i ω) * h (Y i ω) ∂P = mgh) :
    ∫ ω, csum N Y g ω * csum N Y h ω ∂P
      = (∫ ω, (N ω : ℝ) ∂P) * mgh
        + ((∫ ω, (N ω : ℝ) ^ 2 ∂P) - ∫ ω, (N ω : ℝ) ∂P) * (mg * mh) := by
  have hb := fun i => (measurable_ind N Y hmeas i).aestronglyMeasurable (μ := P)
  have hbd : ∀ i, ∀ᵐ ω ∂P, ‖ind N i ω‖ ≤ 1 := fun i => Filter.Eventually.of_forall (norm_ind_le N i)
  -- the summand, rearranged
  set t : ℕ → ℕ → Ω → ℝ := fun i k ω => ind N i ω * ind N k ω * (g (Y i ω) * h (Y k ω)) with ht
  have hprod : ∀ ω, csum N Y g ω * csum N Y h ω = ∑ i ∈ range M, ∑ k ∈ range M, t i k ω := by
    intro ω; rw [csum_eq N Y g hNM, csum_eq N Y h hNM, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by simp only [ht]; ring
  have hti : ∀ i k, Integrable (t i k) P := by
    intro i k
    have hm : AEStronglyMeasurable (fun ω => ind N i ω * ind N k ω) P :=
      ((measurable_ind N Y hmeas i).mul (measurable_ind N Y hmeas k)).aestronglyMeasurable
    have hbound : ∀ᵐ ω ∂P, ‖ind N i ω * ind N k ω‖ ≤ 1 := Filter.Eventually.of_forall fun ω => by
      rw [norm_mul]; nlinarith [norm_ind_le N i ω, norm_ind_le N k ω, norm_nonneg (ind N i ω),
        norm_nonneg (ind N k ω)]
    by_cases hik : i = k
    · subst hik; exact (hghi i).bdd_mul hm hbound
    · have hI : IndepFun (src N Y (some i)) (src N Y (some k)) P := hind.indepFun (by simpa using hik)
      exact ((hI.comp hg hh).integrable_mul (hgi i) (hhi k)).bdd_mul hm hbound
  have hval : ∀ i k, ∫ ω, t i k ω ∂P = if i = k then (∫ ω, ind N i ω ∂P) * mgh
      else (∫ ω, ind N i ω * ind N k ω ∂P) * (mg * mh) := by
    intro i k
    split_ifs with hik
    · subst hik
      simp only [ht, ind_sq]
      rw [show (fun ω => ind N i ω * (g (Y i ω) * h (Y i ω)))
          = fun ω => ind N i ω * (fun y => g y * h y) (Y i ω) from rfl,
        integral_ind_mul N Y hind hmeas i (f := fun y => g y * h y) (hg.mul hh)]
      simp only [hmgh]
    · simp only [ht]; rw [integral_ind_mul_ne N Y hind hmeas hik hg hh, hmg, hmh]
  simp only [hprod]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hti i k]
  simp only [fun i => integral_finsetSum (range M) fun k _ => hti i k, hval]
  -- Σᵢ Σₖ (if i = k then aᵢ·mgh else cᵢₖ·mg·mh) = Σ aᵢ·mgh + (Σ cᵢₖ − Σ cᵢᵢ)·mg·mh
  have hsplit : ∀ i k, (if i = k then (∫ ω, ind N i ω ∂P) * mgh
      else (∫ ω, ind N i ω * ind N k ω ∂P) * (mg * mh))
      = (∫ ω, ind N i ω * ind N k ω ∂P) * (mg * mh)
        + if i = k then (∫ ω, ind N i ω ∂P) * mgh - (∫ ω, ind N i ω ∂P) * (mg * mh) else 0 := by
    intro i k; split_ifs with hik
    · subst hik; simp only [ind_sq]; ring
    · ring
  have hN : ∑ i ∈ range M, ∫ ω, ind N i ω ∂P = ∫ ω, (N ω : ℝ) ∂P := by
    rw [← integral_finsetSum _ fun i _ => integrable_ind N Y hmeas i]; simp only [sum_ind N hNM]
  have hik : ∀ i k, Integrable (fun ω => ind N i ω * ind N k ω) P := fun i k =>
    (integrable_ind N Y hmeas k).bdd_mul (hb i) (hbd i)
  have hN2 : ∑ i ∈ range M, ∑ k ∈ range M, ∫ ω, ind N i ω * ind N k ω ∂P
      = ∫ ω, (N ω : ℝ) ^ 2 ∂P := by
    rw [show (∑ i ∈ range M, ∑ k ∈ range M, ∫ ω, ind N i ω * ind N k ω ∂P)
        = ∑ i ∈ range M, ∫ ω, ∑ k ∈ range M, ind N i ω * ind N k ω ∂P from
        sum_congr rfl fun i _ => (integral_finsetSum _ fun k _ => hik i k).symm,
      ← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hik i k]
    congr 1; funext ω
    rw [sq, ← sum_ind N hNM ω, sum_mul_sum]
  have hdiag : ∀ i ∈ range M, ∑ k ∈ range M, (if i = k then (∫ ω, ind N i ω ∂P) * mgh
      - (∫ ω, ind N i ω ∂P) * (mg * mh) else 0)
      = (∫ ω, ind N i ω ∂P) * mgh - (∫ ω, ind N i ω ∂P) * (mg * mh) := fun i hi => by
    rw [sum_ite_eq]; simp [mem_range.1 hi]
  rw [sum_congr rfl fun i _ => sum_congr rfl fun k _ => hsplit i k,
    sum_congr rfl fun i _ => sum_add_distrib, sum_add_distrib, sum_congr rfl hdiag,
    sum_sub_distrib, ← sum_mul, ← sum_mul]
  simp only [← sum_mul]
  rw [hN, hN2]
  ring

include hind hmeas in
/-- **The covariance of two band totals of one cell**:
`cov(Σ g(Yᵢ), Σ h(Yₖ)) = E N · E[gh] + (Var N − E N) · E g · E h`. -/
theorem covariance_csum {M : ℕ} (hNM : ∀ ω, N ω ≤ M) (hg : Measurable g) (hh : Measurable h)
    (hgi : ∀ i, Integrable (fun ω => g (Y i ω)) P) (hhi : ∀ i, Integrable (fun ω => h (Y i ω)) P)
    (hghi : ∀ i, Integrable (fun ω => g (Y i ω) * h (Y i ω)) P)
    {mg mh mgh : ℝ} (hmg : ∀ i, ∫ ω, g (Y i ω) ∂P = mg) (hmh : ∀ i, ∫ ω, h (Y i ω) ∂P = mh)
    (hmgh : ∀ i, ∫ ω, g (Y i ω) * h (Y i ω) ∂P = mgh) :
    ∫ ω, csum N Y g ω * csum N Y h ω ∂P - (∫ ω, csum N Y g ω ∂P) * ∫ ω, csum N Y h ω ∂P
      = (∫ ω, (N ω : ℝ) ∂P) * mgh
        + ((∫ ω, (N ω : ℝ) ^ 2 ∂P) - (∫ ω, (N ω : ℝ) ∂P) ^ 2 - ∫ ω, (N ω : ℝ) ∂P) * (mg * mh) := by
  rw [integral_csum_mul N Y hind hmeas hNM hg hh hgi hhi hghi hmg hmh hmgh,
    integral_csum N Y hind hmeas hNM hg hgi hmg, integral_csum N Y hind hmeas hNM hh hhi hmh]
  ring

include hind hmeas in
/-- **Disjoint bands are uncorrelated iff the count is equidispersed** (Finding 53). If `g h = 0`
(two layers; the claims in one band and the loss in another), `cov = (Var N − E N) · E g · E h`:
zero when `Var N = E N` (a Poisson count, say), positive when the count is overdispersed and the
bands have positive means. -/
theorem covariance_csum_disjoint {M : ℕ} (hNM : ∀ ω, N ω ≤ M) (hg : Measurable g)
    (hh : Measurable h) (hdisj : ∀ y, g y * h y = 0)
    (hgi : ∀ i, Integrable (fun ω => g (Y i ω)) P) (hhi : ∀ i, Integrable (fun ω => h (Y i ω)) P)
    {mg mh : ℝ} (hmg : ∀ i, ∫ ω, g (Y i ω) ∂P = mg) (hmh : ∀ i, ∫ ω, h (Y i ω) ∂P = mh) :
    ∫ ω, csum N Y g ω * csum N Y h ω ∂P - (∫ ω, csum N Y g ω ∂P) * ∫ ω, csum N Y h ω ∂P
      = ((∫ ω, (N ω : ℝ) ^ 2 ∂P) - (∫ ω, (N ω : ℝ) ∂P) ^ 2 - ∫ ω, (N ω : ℝ) ∂P) * (mg * mh) := by
  rw [covariance_csum N Y hind hmeas hNM hg hh hgi hhi (fun i => by simp [hdisj]) hmg hmh
    (mgh := 0) (fun i => by simp [hdisj])]
  ring

/-! ### Size bands: the noise matrix and the best blend -/

variable {B : Type*} [Fintype B] [DecidableEq B]

/-- The covariance matrix of a cell's band totals, bands `G a`. -/
noncomputable def bandCov (G : B → ℝ → ℝ) : Matrix B B ℝ := fun a b =>
  ∫ ω, csum N Y (G a) ω * csum N Y (G b) ω ∂P - (∫ ω, csum N Y (G a) ω ∂P) * ∫ ω, csum N Y (G b) ω ∂P

omit [Fintype B] in
include hind hmeas in
/-- **Equidispersed counts make disjoint bands' noise diagonal**: with `Var N = E N` and
`G a · G b = 0` for `a ≠ b`, the band totals' covariance is `diag(E N · E[G_a(Y)²])`. -/
theorem bandCov_eq_diagonal {M : ℕ} (hNM : ∀ ω, N ω ≤ M) (G : B → ℝ → ℝ)
    (hG : ∀ a, Measurable (G a)) (hdisj : ∀ a b, a ≠ b → ∀ y, G a y * G b y = 0)
    (hGi : ∀ a i, Integrable (fun ω => G a (Y i ω)) P)
    (hG2 : ∀ a i, Integrable (fun ω => G a (Y i ω) * G a (Y i ω)) P)
    {m m2 : B → ℝ} (hm : ∀ a i, ∫ ω, G a (Y i ω) ∂P = m a)
    (hm2 : ∀ a i, ∫ ω, G a (Y i ω) * G a (Y i ω) ∂P = m2 a)
    (hequi : (∫ ω, (N ω : ℝ) ^ 2 ∂P) - (∫ ω, (N ω : ℝ) ∂P) ^ 2 = ∫ ω, (N ω : ℝ) ∂P) :
    bandCov N Y (P := P) G = Matrix.diagonal fun a => (∫ ω, (N ω : ℝ) ∂P) * m2 a := by
  ext a b
  simp only [bandCov, Matrix.diagonal_apply]
  split_ifs with hab
  · subst hab
    rw [covariance_csum N Y hind hmeas hNM (hG a) (hG a) (hGi a) (hGi a) (hG2 a) (hm a) (hm a)
      (hm2 a), hequi]
    ring
  · rw [covariance_csum_disjoint N Y hind hmeas hNM (hG a) (hG b) (hdisj a b hab) (hGi a) (hGi b)
      (hm a) (hm b), hequi]
    ring

include hind hmeas in
/-- **Separate blending of size bands is the best joint blend** (Finding 53): with an
equidispersed count, disjoint bands and uncorrelated band levels (`Λ = diag λ`), the best
credibility matrix for the bands' totals is `diag(λ_a/(λ_a + E N · E[G_a(Y)²]))`, one Bühlmann
`z` per band, each on its own band. -/
theorem bestZ_bands_of_equidispersed {M : ℕ} (hNM : ∀ ω, N ω ≤ M) (G : B → ℝ → ℝ)
    (hG : ∀ a, Measurable (G a)) (hdisj : ∀ a b, a ≠ b → ∀ y, G a y * G b y = 0)
    (hGi : ∀ a i, Integrable (fun ω => G a (Y i ω)) P)
    (hG2 : ∀ a i, Integrable (fun ω => G a (Y i ω) * G a (Y i ω)) P)
    {m m2 : B → ℝ} (hm : ∀ a i, ∫ ω, G a (Y i ω) ∂P = m a)
    (hm2 : ∀ a i, ∫ ω, G a (Y i ω) * G a (Y i ω) ∂P = m2 a)
    (hequi : (∫ ω, (N ω : ℝ) ^ 2 ∂P) - (∫ ω, (N ω : ℝ) ∂P) ^ 2 = ∫ ω, (N ω : ℝ) ∂P)
    (lam : B → ℝ) (hpos : ∀ a, lam a + (∫ ω, (N ω : ℝ) ∂P) * m2 a ≠ 0) :
    (Layers.layerMoments (Matrix.diagonal lam) (bandCov N Y (P := P) G)).bestZ
      = Matrix.diagonal fun a => lam a / (lam a + (∫ ω, (N ω : ℝ) ∂P) * m2 a) := by
  rw [bandCov_eq_diagonal N Y hind hmeas hNM G hG hdisj hGi hG2 hm hm2 hequi]
  exact Layers.bestZ_diagonal lam _ hpos

/-! ### Separate claim streams per band: only shared shocks correlate the bands -/

omit [IsProbabilityMeasure P] in
/-- For two claim streams with counts `(N₁, N₂)` (dependent in any way) independent of the sizes
`(Y₁ᵢ, Y₂ₖ)`, and the sizes of each other: `E[1{i<N₁}1{k<N₂} g(Y₁ᵢ)h(Y₂ₖ)] = E[1{i<N₁}1{k<N₂}] · E g(Y₁ᵢ) · E h(Y₂ₖ)`. -/
lemma integral_ind_mul_streams (N₁ N₂ : Ω → ℕ) (Y₁ Y₂ : ℕ → Ω → ℝ) (i k : ℕ)
    (hN₁ : Measurable fun ω => (N₁ ω : ℝ)) (hN₂ : Measurable fun ω => (N₂ ω : ℝ))
    (hY₁ : Measurable (Y₁ i)) (hY₂ : Measurable (Y₂ k))
    (hc : IndepFun (fun ω => ((N₁ ω : ℝ), (N₂ ω : ℝ))) (fun ω => (Y₁ i ω, Y₂ k ω)) P)
    (hy : IndepFun (Y₁ i) (Y₂ k) P) (hg : Measurable g) (hh : Measurable h) :
    ∫ ω, ind N₁ i ω * ind N₂ k ω * (g (Y₁ i ω) * h (Y₂ k ω)) ∂P
      = (∫ ω, ind N₁ i ω * ind N₂ k ω ∂P) * ((∫ ω, g (Y₁ i ω) ∂P) * ∫ ω, h (Y₂ k ω) ∂P) := by
  have hφ : Measurable fun x : ℝ × ℝ =>
      (if (i : ℝ) < x.1 then (1 : ℝ) else 0) * (if (k : ℝ) < x.2 then (1 : ℝ) else 0) :=
    ((measurable_step i).comp measurable_fst).mul ((measurable_step k).comp measurable_snd)
  have hψ : Measurable fun y : ℝ × ℝ => g y.1 * h y.2 :=
    (hg.comp measurable_fst).mul (hh.comp measurable_snd)
  have H := (hc.comp hφ hψ).integral_fun_mul_eq_mul_integral
    (hφ.comp (hN₁.prodMk hN₂)).aestronglyMeasurable (hψ.comp (hY₁.prodMk hY₂)).aestronglyMeasurable
  have H2 := (hy.comp hg hh).integral_fun_mul_eq_mul_integral (hg.comp hY₁).aestronglyMeasurable
    (hh.comp hY₂).aestronglyMeasurable
  simp only [Function.comp] at H H2
  have e : ∀ (M : Ω → ℕ) (j : ℕ) ω, ind M j ω = if (j : ℝ) < (M ω : ℝ) then 1 else 0 := fun M j ω => by
    simp [ind, Nat.cast_lt]
  simp only [e]
  rw [H, H2]

omit [IsProbabilityMeasure P] in
lemma measurable_ind' (M : Ω → ℕ) (hM : Measurable fun ω => (M ω : ℝ)) (i : ℕ) :
    Measurable (ind M i) := by
  have : ind M i = (fun x : ℝ => if (i : ℝ) < x then (1 : ℝ) else 0) ∘ fun ω => (M ω : ℝ) := by
    funext ω; simp [ind, Nat.cast_lt]
  rw [this]; exact (measurable_step i).comp hM

/-- **Two claim streams: the bands' covariance is the counts' covariance** (Finding 54). Counts
`N₁, N₂ ≤ M` dependent in any way, independent of the sizes, sizes independent across streams:
`cov(Σ_{i<N₁} g(Y₁ᵢ), Σ_{k<N₂} h(Y₂ₖ)) = cov(N₁, N₂) · E g · E h`. Each stream may be overdispersed;
only a shock shared by the two counts correlates them. -/
theorem covariance_csum_streams {M : ℕ} (N₁ N₂ : Ω → ℕ) (Y₁ Y₂ : ℕ → Ω → ℝ)
    (hNM₁ : ∀ ω, N₁ ω ≤ M) (hNM₂ : ∀ ω, N₂ ω ≤ M)
    (hN₁ : Measurable fun ω => (N₁ ω : ℝ)) (hN₂ : Measurable fun ω => (N₂ ω : ℝ))
    (hY₁ : ∀ i, Measurable (Y₁ i)) (hY₂ : ∀ k, Measurable (Y₂ k))
    (hc : ∀ i k, IndepFun (fun ω => ((N₁ ω : ℝ), (N₂ ω : ℝ))) (fun ω => (Y₁ i ω, Y₂ k ω)) P)
    (hy : ∀ i k, IndepFun (Y₁ i) (Y₂ k) P) (hg : Measurable g) (hh : Measurable h)
    (hgi : ∀ i, Integrable (fun ω => g (Y₁ i ω)) P) (hhi : ∀ k, Integrable (fun ω => h (Y₂ k ω)) P)
    {mg mh : ℝ} (hmg : ∀ i, ∫ ω, g (Y₁ i ω) ∂P = mg) (hmh : ∀ k, ∫ ω, h (Y₂ k ω) ∂P = mh) :
    ∫ ω, csum N₁ Y₁ g ω * csum N₂ Y₂ h ω ∂P - (∫ ω, csum N₁ Y₁ g ω ∂P) * ∫ ω, csum N₂ Y₂ h ω ∂P
      = ((∫ ω, (N₁ ω : ℝ) * (N₂ ω : ℝ) ∂P) - (∫ ω, (N₁ ω : ℝ) ∂P) * ∫ ω, (N₂ ω : ℝ) ∂P)
        * (mg * mh) := by
  have hm₁ := measurable_ind' N₁ hN₁
  have hm₂ := measurable_ind' N₂ hN₂
  have hI : ∀ (Mc : Ω → ℕ) (hMc : Measurable fun ω => (Mc ω : ℝ)) j, Integrable (ind Mc j) P :=
    fun Mc hMc j => Integrable.of_bound (measurable_ind' Mc hMc j).aestronglyMeasurable 1
      (Filter.Eventually.of_forall (norm_ind_le Mc j))
  -- Wald for each stream, from the pairwise hypotheses
  have wald : ∀ (Mc : Ω → ℕ) (Yc : ℕ → Ω → ℝ) (f : ℝ → ℝ) (m : ℝ), (∀ ω, Mc ω ≤ M) →
      (hMc : Measurable fun ω => (Mc ω : ℝ)) → (∀ i, Measurable (Yc i)) → Measurable f →
      (∀ i, IndepFun (fun ω => (Mc ω : ℝ)) (Yc i) P) → (∀ i, Integrable (fun ω => f (Yc i ω)) P) →
      (∀ i, ∫ ω, f (Yc i ω) ∂P = m) → ∫ ω, csum Mc Yc f ω ∂P = (∫ ω, (Mc ω : ℝ) ∂P) * m := by
    intro Mc Yc f m hMb hMc hYc hf hind hfi hm
    simp only [csum_eq Mc Yc f hMb]
    rw [integral_finsetSum _ fun i _ => (hfi i).bdd_mul (measurable_ind' Mc hMc i).aestronglyMeasurable
      (Filter.Eventually.of_forall (norm_ind_le Mc i))]
    have hterm : ∀ i, ∫ ω, ind Mc i ω * f (Yc i ω) ∂P = (∫ ω, ind Mc i ω ∂P) * m := fun i => by
      have e : ind Mc i = (fun x : ℝ => if (i : ℝ) < x then (1 : ℝ) else 0) ∘ fun ω => (Mc ω : ℝ) := by
        funext ω; simp [ind, Nat.cast_lt]
      have H := ((hind i).comp (measurable_step i) hf).integral_fun_mul_eq_mul_integral
        ((measurable_step i).comp hMc).aestronglyMeasurable (hf.comp (hYc i)).aestronglyMeasurable
      rw [e]; simp only [Function.comp] at H ⊢; rw [H, hm]
    simp only [hterm, ← sum_mul]
    rw [← integral_finsetSum _ fun i _ => hI Mc hMc i]
    simp only [sum_ind Mc hMb]
  have hind₁ : ∀ i, IndepFun (fun ω => (N₁ ω : ℝ)) (Y₁ i) P := fun i =>
    (hc i 0).comp measurable_fst measurable_fst
  have hind₂ : ∀ k, IndepFun (fun ω => (N₂ ω : ℝ)) (Y₂ k) P := fun k =>
    (hc 0 k).comp measurable_snd measurable_snd
  rw [wald N₁ Y₁ g mg hNM₁ hN₁ hY₁ hg hind₁ hgi hmg, wald N₂ Y₂ h mh hNM₂ hN₂ hY₂ hh hind₂ hhi hmh]
  -- the cross moment
  have hti : ∀ i k, Integrable (fun ω => ind N₁ i ω * ind N₂ k ω * (g (Y₁ i ω) * h (Y₂ k ω))) P := by
    intro i k
    have hm : AEStronglyMeasurable (fun ω => ind N₁ i ω * ind N₂ k ω) P :=
      ((hm₁ i).mul (hm₂ k)).aestronglyMeasurable
    have hbound : ∀ᵐ ω ∂P, ‖ind N₁ i ω * ind N₂ k ω‖ ≤ 1 := Filter.Eventually.of_forall fun ω => by
      rw [norm_mul]; nlinarith [norm_ind_le N₁ i ω, norm_ind_le N₂ k ω, norm_nonneg (ind N₁ i ω),
        norm_nonneg (ind N₂ k ω)]
    exact (((hy i k).comp hg hh).integrable_mul (hgi i) (hhi k)).bdd_mul hm hbound
  have hprod : ∀ ω, csum N₁ Y₁ g ω * csum N₂ Y₂ h ω
      = ∑ i ∈ range M, ∑ k ∈ range M, ind N₁ i ω * ind N₂ k ω * (g (Y₁ i ω) * h (Y₂ k ω)) := by
    intro ω; rw [csum_eq N₁ Y₁ g hNM₁, csum_eq N₂ Y₂ h hNM₂, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
  have hik : ∀ i k, Integrable (fun ω => ind N₁ i ω * ind N₂ k ω) P := fun i k =>
    (hI N₂ hN₂ k).bdd_mul (hm₁ i).aestronglyMeasurable (Filter.Eventually.of_forall (norm_ind_le N₁ i))
  have hcross : ∫ ω, csum N₁ Y₁ g ω * csum N₂ Y₂ h ω ∂P
      = (∫ ω, (N₁ ω : ℝ) * (N₂ ω : ℝ) ∂P) * (mg * mh) := by
    simp only [hprod]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hti i k]
    simp only [fun i => integral_finsetSum (range M) fun k _ => hti i k]
    simp only [fun i k => integral_ind_mul_streams N₁ N₂ Y₁ Y₂ i k hN₁ hN₂ (hY₁ i) (hY₂ k) (hc i k)
      (hy i k) hg hh, hmg, hmh, ← sum_mul]
    congr 1
    rw [show (∑ i ∈ range M, ∑ k ∈ range M, ∫ ω, ind N₁ i ω * ind N₂ k ω ∂P)
        = ∑ i ∈ range M, ∫ ω, ∑ k ∈ range M, ind N₁ i ω * ind N₂ k ω ∂P from
        sum_congr rfl fun i _ => (integral_finsetSum _ fun k _ => hik i k).symm,
      ← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hik i k]
    congr 1; funext ω
    rw [← sum_ind N₁ hNM₁ ω, ← sum_ind N₂ hNM₂ ω, sum_mul_sum]
  rw [hcross]
  ring

end Credibility.LayerMoments
