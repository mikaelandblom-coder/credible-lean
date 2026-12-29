# Plan for the book (draft 2, 2026-12-29)

*Status:* draft for discussion. "Owner" marks what the owner has decided (`notes/decisions.md`, 2026-12-29); the rest is Claude's proposal.
Working title: *Credibility from error terms*.

## 1. What it is for
- **For us** (owner): a long-run project in which writing is how we learn. The articles exposed gaps that updating the paper did not. A chapter that
  shows a result to be false, already known or still open has done its job.
- **For a pricing actuary** (owner): "how do I do this, and can I trust it?" The proofs are in the book, for the reader who wants to check.
- **Promise:** one model language, one identity, and every rule compared through it. Bühlmann–Straub, then correlation, then the extensions.
  Known results are welcome and credited; the book claims coherence, not novelty.

## 2. The spine
**One language.** Data are a mean plus a sum of error terms: `y = Xβ + e₁ + e₂ + …`, each centred, with only variances and covariances assumed.
Cohort levels, period noise, a common shock, a group level, a drifting level: each is one more term. When the terms are uncorrelated with each other,
their covariances add: `K = θ₁V₁ + θ₂V₂ + …`. A new model is a new list of terms, and the same list says what has to be estimated.

**One identity.** Predict a target with variance `v` and covariance `ℓ` with the data, by a linear rule with weights `d`. Its error is
`MSE(d) = v − 2dᵀℓ + dᵀKd`. Among unbiased rules (`Xᵀd = x₀`), with `K` positive definite and `X` of full column rank, there is one best rule `d*`, and

> `MSE(d) = MSE(d*) + (d − d*)ᵀ K (d − d*)`.

*Proof.* `d*` satisfies `Kd* − ℓ = Xc` for some `c`. With `h = d − d*`, unbiasedness gives `Xᵀh = 0`, so the cross term `2hᵀ(Kd* − ℓ) = 2(Xᵀh)ᵀc` is zero. ∎
(Lean: `Core.predMse_eq_blup_add`. Classical; its sources are to be traced in the chapter.)

So ignoring correlation, using the blend, keeping the total or merging cohorts each have a price: the distance to `d*`.

**Where it stops.** It holds for fixed weights and a true `K`. Weights fitted on the same data are not fixed, so Part III needs more tools. Choosing a
model from the data and non-linear rules do not follow from it either. The book says so rather than stretching it.

## 3. Notation: settle first
Start from the paper's table (`paper/paper.tex`, "Notation"). To fix before the pilot:
1. **Observed and true look alike:** `μ_jt` is observed, `μ_j` is true. Proposal: `Y_jt` for observations, `μ` only for true levels.
2. **Letters used twice:** `φ` (share within a group; dispersion) and `κ` (`σ²/τ²`; cumulants). One meaning each.
3. **`σ_ij²` is not a square** when `i ≠ j`. Proposal: a covariance gets its own letter.
4. **`K` depends on the data used:** single observations or cohort means. Each chapter says which in its first line.

Lean names stay as they are; an appendix translates between Lean, the book and Bühlmann and Gisler. The Python library follows the book.

## 4. A chapter
In this order, so that an actuary can stop halfway: (1) the question; (2) the answer in words; (3) a small example by hand; (4) how to do it;
(5) theorems with proofs, long ones at the end of the chapter; (6) **what is open**; (7) sources and credit.

No page or word limits (owner). The test is whether a paragraph helps the reader understand, use or check something; if not, it goes.
Each chapter lists the chapters it needs, so a reviewer can take one alone.

### One data set through the whole book (owner's idea)
A simulated portfolio, published with its script, used in every chapter. The truth is known, so a reader can check every number and see how far each estimate is off.
- **Built like the model.** Each error term is its own column: cohort level, noise, common shock, group level, drift. An observation is the mean plus the
  columns a chapter uses. Chapter 3 needs level and noise; chapter 6 adds the shock. So no chapter has to handle every feature at once, and what a new term changes can be seen directly.
- **Views, not copies.** Months add up to years. A corner of three cohorts and four years is small enough for the examples by hand.
- **Grown with the book.** It starts with what the pilot needs. Each term has its own random stream, so a new column leaves the old ones unchanged.
- **What does not fit the sum:** single large claims, claims development and a multiplicative tariff. These need extra tables for the same cohorts, consistent with their true levels where possible; designed with chapters 8, 9 and 14.
- **Noise is skewed, not normal,** so that the examples do not suggest an assumption the theory does not make.
- **Rules.** Design and seed are written down before any result is seen. We change the data set when a chapter needs a feature, never because a result looks bad; each change gets a
  version and a line in the log. The numbers in the text come from a script, so a change updates them all.
- **Limits.** It is one draw: a method may win or lose on it by luck, so it illustrates and never ranks methods. It also cannot show that the model fits reality; that is what the real portfolios in chapter 15 are for.

## 5. Chapters (rough)
| Part | Chapters | Main sources (blueprint chapter) |
|---|---|---|
| I. The core | 1 Two estimates of one rate · 2 **Error terms and the best rule (pilot)** · 3 Bühlmann–Straub and correlated cohorts · 4 Simpler rules, their price and the total | 01–05, 07, 10 |
| II. More error terms | 5 Unequal histories, groups and crossed levels · 6 Common shocks and monthly data · 7 Trends and drifting levels · 8 Several quantities and large claims · 9 Reserving | 09, 11–14, 17, 18, 22, 23 |
| III. Not knowing the parameters | 10 Estimating variances and correlations · 11 Covariance tables that are valid · 12 What estimation costs · 13 Choosing: merging, cohorts, which model | 06, 08, 15, 16, 19, 21, 24, 25 |
| IV. In use | 14 Credibility on top of a tariff · 15 Real portfolios from start to finish | 15; paper, "Four public data sets" |
| Appendices | Matrix tools · beyond second moments (cumulants, normal noise) · notation · Lean and the repo, two pages | 10, 20 |

**Left out:** the project's history, rankings seen only in simulation, the app, and results that need an obscure assumption (they stay in `FINDINGS.md`).

## 6. What a statement may rest on
- Each result is marked **proved** (printed proof, and Lean checks the statement), **proved on paper only**, **from a source** (cited), or **open**.
- Real data support a statement about those portfolios only. Simulation illustrates, or shows that something can happen; it never carries a claim (owner).
- Open questions are welcome (owner). Each says what is known, what was tried and what would settle it. If the practical question "which should I use?" is open, the how-to page says so.
- Lean does not check the printed proof. A fresh `sceptic` compares each one with its Lean statement: same conditions, no missing step.
- Credit is by result. Where we have not looked for the source, the text says "not traced". Any claim of novelty needs its row in `studies/novelty.md`.
- The book stands alone: everything needed to check a result or number is in it or in a public source.

## 7. How we work
- **The learning log:** each chapter ends with a dated entry in this note: gaps found, conditions that were missing, claims that fell, new questions. An error is also logged as a Finding.
- **No waiting for the owner's reading** (owner). The AI statement says what the owner has read and what only AI has checked.
- One chapter per chat or a few. Opus for printed proofs and new mathematics, Sonnet for the rest. A new question is logged as open first, and followed up only if we choose to.
- Chapters are never final, but releases are: numbered, so a reviewer can say which version they read.
- **Replacing the paper and the handbook** (owner: in the long run). When a chapter is done, the old section shrinks to a pointer but keeps its heading and labels,
  because the companion's CI check fails if a label it cites is gone.
- **Later:** the Python library, after Part I has settled the notation; posting, not decided.

## 8. The pilot: chapter 2
Contents: the error-term model, why `K` is a real covariance, the best rule, the identity, one example by hand. No fitting.

**Bar, set before writing:**
1. Every printed proof is complete: after one round of fixes a fresh `sceptic` finds no missing step or condition.
2. A reader with only the chapter and the data set can recompute every number in the example: a fresh agent does so, given nothing else.
3. Writing it teaches us something: at least one gap, missing condition or new question that matters, named in the log.

If 1 or 2 fails, change the template before the next chapter. If only 3 fails, that is one chapter on well-trodden ground: judge the point again after chapter 3.

## 9. For the owner to decide
1. **The notation change `Y_jt`** (section 3, item 1). Recommended: yes. It costs a translation table and is cheapest now.
2. **The pilot and its bar** (section 8).
3. **Articles 2 and 3 become chapter material** (article 2, what fitting costs: chapters 12 and 13; article 3, cohort means and immature years: chapters 4 and 9), and routine catch-ups of the paper and handbook stop; only errors are corrected there.
   Recommended: yes. Article 1, version 2, is finished as planned, because it corrects a posted article.

## Learning log
*(empty)*
