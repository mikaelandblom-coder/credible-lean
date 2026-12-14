# External review of the journal article, 2026-12-14 (ChatGPT, review 1 of 2)

A review of `paper/journal/article.tex` (draft of 14 Dec 2026, 29 pp.), pasted by the owner
and triaged in a Default chat on 2026-12-14. The reviewer recomputed the §10 example (agrees).
Step 8 of `paper/journal/PLAN.md`.

**Verdict in one line:** promising, not ready unchanged; fix the singularity qualifiers, have a
human check the statements against Lean, move §9 out and shorten the abstract.

## A. Mathematics

1. **`z_1 > 1` condition incomplete in the abstract.** Thm 5.1(iii) needs `σ_1 < ρσ_2` *and*
   `ρ < ρ*`; the abstract gave only the first. Counterexample: `τ² = 0.1, σ_1 = 0.5, σ_2 = 2,
   ρ = 0.5` gives `ρ* = 0.35`, `z_1 = −2/3`. Valid. **Fixed** (abstract: "below a singularity
   past which it is negative"; the introduction already said so).
2. **Zero price for two cohorts fails at the singularity.** Thm 6.2 excludes `b = e_j`, but the
   abstract, introduction, Remark 6.3(b), §10 and the conclusion said "zero for two cohorts".
   At `ρ = ρ*` every factor gives `μ̂_1`, while the BLUP uses `μ̂_2`: `τ² = 0.1, σ_1² = 0.25,
   σ_2² = 4, K_12 = 0.35` gives `d* ≈ (1.027, −0.027)`, price `0.00267` (recomputed). Valid,
   and stronger in general (triage): at `b = e_j` the price is *always* positive, since
   `b = e_j` forces `K_ij = K_jj` for all `i`, and `d* = e_j` would need `τ² = 0`.
   **Fixed** in all five places; Remark 6.3 now has this argument and the example. The
   paper had the same wording (§1 table, §11 list): fixed there too.
   *Lean:* the positive price at `b = e_j` is in a remark only; a small Lean lemma would cover
   it (Pending in `PLAN.md` step 8).
3. **Common correlation, Prop 6.5.** For a valid noise correlation table `ρ ≥ −1/(J−1)`;
   `K ≻ 0` alone allows smaller `ρ`. Not an error (the proposition is a `K`-level statement
   and holds for any such `K ≻ 0`), but worth saying. **Fixed** (first sentence of Remark 6.6).

## B. Scope

4. **§9 (immature years)** belongs in the companion paper or its own note: new notation, new
   problem, outside the title. Triage: agree. **Done:** owner agreed; moved to `paper/journal/next/immature-years.tex`, kept as written for a later article.
5. **§8 (estimation):** keep the recipe, move the unequal-history derivation to an appendix.
   Optional. **Owner to decide.**
6. **Abstract:** too long, advertises everything; three contributions and one Lean sentence.
   Partly done (it had to shrink to stay under 1920 characters after fixes 1–2: dropped "which
   explains the classical exposure balance" and shortened the own-data sentence). **Done:** rewritten
   around the three contributions after §9 moved out (1745 characters).

## C. AI disclosure (the reviewer's most important point)

7. "No human has checked that the formal Lean statements say what the article claims" is a
   problem for a mathematical publication: Lean checks proof against formal statement, not
   formal statement against the article. Recommends a human audit of each numbered result
   (hypotheses, conclusion, boundary cases, the example), not of the Lean proof code, and a
   shorter disclosure. Triage: agree. The cheap version is the owner checking the central
   groups of `paper/journal/statement-check.md` (5, 8, 10, 11, 12); the disclosure must stay
   truthful either way. **Owner:** will check groups 5, 8, 10, 11, 12 before publishing.

## D. Taste

8. Title: *Optimal credibility blending under correlated cohort noise: factor, efficiency and
   balance* ("efficiency" over "price"). Owner to decide.
9. Keep the restraint on empirical usefulness (conclusion handles it well). No change.
