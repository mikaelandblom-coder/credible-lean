import Credibility.Core.Blend
/-!
# A client against a market that contains it (Parodi & Bonche; Finding 118)

Parodi & Bonche (*Variance* 4(1), 2010, Prop. 1 and (3.9)–(3.11)) blend a client's premium
estimate `φ̂_c = φ_c + e_c` with a market estimate `φ̂_m = φ_m + e_m`, the true client premium
being `φ_c = φ_m + h` (heterogeneity `σ_h² = Var h`, `h` uncorrelated with the errors). The
market is the exposure-weighted average of independent client estimates, so with the client's
exposure share `s = w_c/w_m` its error is `e_m = s e_c + (1 - s) e₋`, where `e₋` is the error of
the market without the client, uncorrelated with `e_c`. Then
`σ_m² = s²σ_c² + (1 - s)²σ₋²` (their (3.10), `σ₋² = Σ_{c' ≠ c} (w_{c'}/(w_m - w_c))² σ_{c'}²`)
and `ρσ_mσ_c = s σ_c²` (their (3.11)). `clientMarket s σ_h² σ_c² σ₋²` holds these moments, and
its `bestZ` is their eq. (3.5) (`bestZ_clientMarket`).

Results (all for `0 ≤ σ_h²`, `0 ≤ σ₋²`, `0 < σ_c²`, `s < 1`, any number of clients):
* `bestZ_clientMarket_lt_one`, `neg_div_le_bestZ_clientMarket`: `-s/(1 - s) ≤ Z < 1`; the lower
  end is reached when `σ_h² = σ₋² = 0` (`bestZ_clientMarket_of_zero`).
* `bestZ_clientMarket_neg_iff`: `Z < 0` iff `σ_h² + (1 - s)²σ₋² < s(1 - s)σ_c²`, which happens
  with true moments, not only with an estimated `σ_h² < 0`. Example `bestZ_clientMarket_ex`:
  `σ_h² = 0`, two clients with `σ_c² = 1`, shares `0.9/0.1`, `Z = -4`.
* Leave-one-out market: blending against the market without the client gives the same
  predictor (`BlendMoments.bestZ_reanchor`); its factor `Z₋ = s + (1 - s)Z` lies in `[0, 1)`
  (`bestZ_reanchor_clientMarket_mem`), and `Z < 0` iff `Z₋ < s`
  (`bestZ_clientMarket_neg_iff_reanchor`). With `σ_h² = 0`, `Z₋ = σ₋²/(σ_c² + σ₋²)`, the
  inverse-variance rule for two uncorrelated estimates.
-/

namespace Credibility
namespace BlendMoments

/-- The Parodi–Bonche moments of client estimate, market estimate and true client premium:
exposure share `s`, heterogeneity `vh = σ_h²`, client error `vc = σ_c²`, error of the market
without the client `vo = σ₋²`. -/
def clientMarket (s vh vc vo : ℝ) : BlendMoments where
  varCohort := vh + vc
  varPortfolio := s ^ 2 * vc + (1 - s) ^ 2 * vo
  varTarget := vh
  covEst := s * vc
  covCohortTarget := vh
  covPortfolioTarget := 0

/-- `bestZ` is Parodi & Bonche's eq. (3.5),
`Z = (σ_h² + σ_m² - ρσ_mσ_c)/(σ_h² + σ_m² + σ_c² - 2ρσ_mσ_c)`, with `σ_m² = s²σ_c² + (1 - s)²σ₋²`
and `ρσ_mσ_c = sσ_c²`. -/
theorem bestZ_clientMarket (s vh vc vo : ℝ) :
    (clientMarket s vh vc vo).bestZ =
      (vh + (s ^ 2 * vc + (1 - s) ^ 2 * vo) - s * vc) /
        (vh + (s ^ 2 * vc + (1 - s) ^ 2 * vo) + vc - 2 * (s * vc)) := by
  simp only [bestZ, gap, clientMarket]; ring_nf

/-- `Var(φ̂_c - φ̂_m) = (1 - s)²(σ_c² + σ₋²) + σ_h²`. -/
theorem gap_clientMarket (s vh vc vo : ℝ) :
    (clientMarket s vh vc vo).gap = (1 - s) ^ 2 * (vc + vo) + vh := by
  simp only [gap, clientMarket]; ring

/-- `Z = 1 - (1 - s)σ_c²/Var(φ̂_c - φ̂_m)`. -/
theorem bestZ_clientMarket_eq (s vh vc vo : ℝ) (hg : (clientMarket s vh vc vo).gap ≠ 0) :
    (clientMarket s vh vc vo).bestZ = 1 - (1 - s) * vc / (clientMarket s vh vc vo).gap := by
  rw [eq_sub_iff_add_eq, bestZ, ← add_div, div_eq_one_iff_eq hg]
  simp only [gap, clientMarket]
  ring

variable {s vh vc vo : ℝ}

lemma gap_clientMarket_ge (hh : 0 ≤ vh) (ho : 0 ≤ vo) :
    (1 - s) ^ 2 * vc ≤ (clientMarket s vh vc vo).gap := by
  rw [gap_clientMarket]
  nlinarith [sq_nonneg (1 - s), mul_nonneg (sq_nonneg (1 - s)) ho]

lemma gap_clientMarket_pos (hs : s < 1) (hh : 0 ≤ vh) (ho : 0 ≤ vo) (hc : 0 < vc) :
    0 < (clientMarket s vh vc vo).gap :=
  lt_of_lt_of_le (mul_pos (pow_pos (sub_pos.2 hs) 2) hc) (gap_clientMarket_ge hh ho)

/-- **`Z < 1`**: the client in the market never gets full or more than full credibility. -/
theorem bestZ_clientMarket_lt_one (hs : s < 1) (hh : 0 ≤ vh) (ho : 0 ≤ vo) (hc : 0 < vc) :
    (clientMarket s vh vc vo).bestZ < 1 := by
  have hg := gap_clientMarket_pos hs hh ho hc
  rw [bestZ_clientMarket_eq s vh vc vo hg.ne']
  have : 0 < (1 - s) * vc / (clientMarket s vh vc vo).gap :=
    div_pos (mul_pos (sub_pos.2 hs) hc) hg
  linarith

/-- **`Z ≥ -s/(1 - s)`**, the bound of the market's own share of the client. -/
theorem neg_div_le_bestZ_clientMarket (hs : s < 1) (hh : 0 ≤ vh) (ho : 0 ≤ vo) (hc : 0 < vc) :
    -s / (1 - s) ≤ (clientMarket s vh vc vo).bestZ := by
  have hg := gap_clientMarket_pos hs hh ho hc
  have h1 : 0 < 1 - s := sub_pos.2 hs
  rw [bestZ_clientMarket_eq s vh vc vo hg.ne']
  have hle : (1 - s) * vc / (clientMarket s vh vc vo).gap ≤ 1 / (1 - s) := by
    rw [div_le_div_iff₀ hg h1]
    nlinarith [gap_clientMarket_ge hh ho (vc := vc) (s := s)]
  have : -s / (1 - s) = 1 - 1 / (1 - s) := by field_simp; ring
  linarith

/-- The lower bound is reached when neither heterogeneity nor the other clients add error. -/
theorem bestZ_clientMarket_of_zero (hs : s < 1) (hc : 0 < vc) :
    (clientMarket s 0 vc 0).bestZ = -s / (1 - s) := by
  have h1 : (1 - s) ≠ 0 := (sub_pos.2 hs).ne'
  rw [bestZ_clientMarket]
  rw [div_eq_div_iff (by
    have : (0:ℝ) + (s ^ 2 * vc + (1 - s) ^ 2 * 0) + vc - 2 * (s * vc) = (1 - s) ^ 2 * vc := by ring
    rw [this]; positivity) h1]
  ring

/-- **`Z < 0` iff `σ_h² + (1 - s)²σ₋² < s(1 - s)σ_c²`**: a client with a large share whose own
error exceeds the heterogeneity and the rest of the market's error gets negative credibility,
with the true moments. -/
theorem bestZ_clientMarket_neg_iff (hs : s < 1) (hh : 0 ≤ vh) (ho : 0 ≤ vo) (hc : 0 < vc) :
    (clientMarket s vh vc vo).bestZ < 0 ↔ vh + (1 - s) ^ 2 * vo < s * (1 - s) * vc := by
  have hg := gap_clientMarket_pos hs hh ho hc
  rw [bestZ, div_neg_iff]
  simp only [gap, clientMarket] at hg ⊢
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · linarith
    · nlinarith
  · intro h
    right; constructor <;> nlinarith

/-- Parodi–Bonche example: no heterogeneity, two clients with unit error variance and exposure
shares `0.9` and `0.1` (`σ_m² = 0.82`): `Z = -0.08/0.02 = -4`. -/
theorem bestZ_clientMarket_ex : (clientMarket (9 / 10) 0 1 1).bestZ = -4 := by
  rw [bestZ_clientMarket]; norm_num

/-- **Leave-one-out market.** Against the market without the client, the best factor
`Z₋ = s + (1 - s)Z` lies in `[0, 1)`. -/
theorem bestZ_reanchor_clientMarket_mem (hs : s < 1) (hh : 0 ≤ vh) (ho : 0 ≤ vo) (hc : 0 < vc) :
    0 ≤ ((clientMarket s vh vc vo).reanchor s).bestZ ∧
      ((clientMarket s vh vc vo).reanchor s).bestZ < 1 := by
  have hg := gap_clientMarket_pos hs hh ho hc
  have h1 : 0 < 1 - s := sub_pos.2 hs
  rw [bestZ_reanchor _ hs.ne hg.ne']
  have hlo := neg_div_le_bestZ_clientMarket hs hh ho hc
  have hhi := bestZ_clientMarket_lt_one hs hh ho hc
  rw [div_le_iff₀ h1] at hlo
  constructor <;> nlinarith

/-- With the true moments, `Z < 0` exactly when the leave-one-out credibility is below the
client's exposure share. -/
theorem bestZ_clientMarket_neg_iff_reanchor (hs : s < 1) (hh : 0 ≤ vh) (ho : 0 ≤ vo)
    (hc : 0 < vc) :
    (clientMarket s vh vc vo).bestZ < 0 ↔ ((clientMarket s vh vc vo).reanchor s).bestZ < s := by
  have hg := gap_clientMarket_pos hs hh ho hc
  have h1 : 0 < 1 - s := sub_pos.2 hs
  rw [bestZ_reanchor _ hs.ne hg.ne']
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- Without heterogeneity the leave-one-out factor is the inverse-variance rule
`σ₋²/(σ_c² + σ₋²)` of two uncorrelated estimates. -/
theorem bestZ_reanchor_clientMarket_of_vh_zero (hs : s < 1) (ho : 0 ≤ vo) (hc : 0 < vc) :
    ((clientMarket s 0 vc vo).reanchor s).bestZ = vo / (vc + vo) := by
  have hg := gap_clientMarket_pos hs le_rfl ho hc
  have h1 : (1 - s) ≠ 0 := (sub_pos.2 hs).ne'
  have hco : vc + vo ≠ 0 := by positivity
  rw [bestZ_reanchor _ hs.ne hg.ne', bestZ_clientMarket_eq s 0 vc vo hg.ne', gap_clientMarket]
  field_simp
  ring

end BlendMoments
end Credibility
