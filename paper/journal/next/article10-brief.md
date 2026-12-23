# Article 10, brief: "How precisely must `k` be known?" (written 2026-12-23, after article 8 failed the gate)

Owner, 2026-12-23: fold article 8 into article 10 and take article 10 next. Nothing is written or scored yet. Working state goes to `paper/journal/a10/STATUS.md` once the folder exists.

## Material
- `notes/goal-safety.md` and Findings 133–137 (all in Lean: `Credibility/Price/SafeFit*.lean`, `Credibility/Moments/IndependentWeights.lean`), studies S210–S213.
- From article 8 (`a8/article.tex`, `a8/STATUS.md` with claim sheet, score and open objections): Findings 121–123, S183–S192, S217–S219.
- Prior art read so far: `studies/literature.md` §10cs, §10ct, §10cv, §10cy.
- Where the pieces were placed for other articles: `SERIES.md`, "Where recent results go". Article 9 (planned) rests on the same condition (Finding 132): the common theorem is stated in one of the two.

## Known in print (cannot carry the novelty)
| Result | Who |
|---|---|
| A wrong `k` against the best rule, one risk: at most `(T−1)²/(4T)` | Mahler (1986) |
| Against the tariff, one insured, known mean: no loss iff `Z < 2Z_m` | Meyers (1985) |
| Against own experience, any design: ridge with prior information | Theobald (1974), Swindel (1976), Farebrother (1984), Tamaschke, Trenkler and Wei (1997) |
| A fitted factor independent of the data: the criterion of Finding 135 (a), normal data | Brown and Cohen (1974) |
| Stated against true error, known mean | Stein (1999) |
| One `k` for all sizes gives small insureds too little; `k` as a function of size | Meyers (1985), Gillam (1992) |

"Not found" elsewhere in §10cv means a search mostly of abstracts. One such statement was wrong already (Meyers), and it was found only by reading the casualty actuarial proceedings in full text.

## Not found in print so far
134 (c) the volume-weighted average, cohort by cohort; 135 (b)–(e), the common-shock counterexample and the repair; 136; 137 (a)–(c) and the counterexamples; the exact range over portfolios for every cohort, total and correlation (133);
the range of company sizes for which one `k` is safe (S219, by hand).

## Open questions that could give the article more weight
- Finding 135 does not cover a factor fitted **with** the cohort itself included (the usual practice), nor shocks with unknown loadings.
- The article's question has an empirical half that nobody here has answered: how far off is a fitted `k` in practice? In the repo: Schedule P workers' compensation, commercial auto and other liability, and further public sets (`studies/data/`). Workers' compensation is heavily used already (S181–S218).
- Finding 136 has no simple border for correlated noise; 137 has an open case (totals in crossed tables).
- Prose for the user, who does not know `k`: which way to err, and what to check.

## Unverified ideas (the approach is the new chat's)
- Lead with the fitted factor: the safe range is wide for a given `k`, and what breaks it is how `k` was fitted, not its size.
- Article 8's material as one row and one worked example, with S218's intervals (0 to 71 of 83; one clear split of three), not as evidence of harm.

## Constraints that outlive the chat
- `a8/` stays where it is (article 3 cites article 8, Section 4). Retiring number 8 means: its status and a pointer to article 10, done when article 10's draft holds the material.
- Results found by hand are marked as such; Lean work is queued in `SERIES.md` for a *lean* chat.
