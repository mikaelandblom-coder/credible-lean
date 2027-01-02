# How we write an article

Draft of 2026-12-27, from the references the owner sent; the owner decides what stays. `SERIES.md` says *what* goes in an article
and collects lessons on correctness. This file is about the reader. It adds nothing to a posted article (frozen).

Read for it: Halmos, *How to write mathematics* (whole); Tsitsiklis, *A few tips on writing papers with mathematical content*
(2020, whole); Knuth, Larrabee and Roberts, *Mathematical writing*, §§1–3 only (the owner's nine-page extract); Tao, *On writing*
(terrytao.wordpress.com/advice-on-writing-papers) and its fifteen posts on writing and submitting a paper (six long ones cut off before the end).

## What is wrong now

Rough count, 2026-12-27 (LaTeX stripped, a formula counted as one word, list items as sentences):

| Article | Words in the abstract | Sentences over 40 words | Figures |
|---|---|---|---|
| 1 (posted) | 318 | 36 | 0 |
| 2 | 452 | 51 | 0 |
| 3 | 586 | 42 | 0 |

The likely cause is how we revise. Each review finds a missing condition, and the condition is added as a clause where it was missing.
Every clause is right, and together they hide the claim. "Every summary line repeats its theorem's qualifiers" (`SERIES.md`) stays
true, but it needs rule 3 below to be readable.

## Eight rules

1. **One reader, one point.** Before drafting, write down the reader (default: a pricing actuary who knows Bühlmann–Straub and
   has not read our other articles) and the main point in one sentence without symbols. What does not serve the point goes to the
   paper or an appendix. (Halmos §§3–5; Tsitsiklis §2)
2. **Skeleton before prose.** First only the definitions and theorem statements in order, one line on what each section is for, and no
   proofs. The order is settled there, while it is cheap to move things. The main result comes early, technical parts late, and the introduction
   is written last. (Tao, "rapid prototype", "organise"; Tsitsiklis §2)
3. **Name the conditions once, then use the name.** Define the setting early, in one place, and give it a name that says something
   ("known noise pattern", "no dominant cohort"). Summaries then carry the name instead of the list. A summary may use a name only if
   its meaning is given there in a few plain words, or before it. No qualifier is dropped this way. (Tsitsiklis §5, items 5 and 7; Halmos §11)
4. **Abstract: 200 to 250 words, no references cited.** The question, the setting in one sentence, the two or three results, what is known already, one
   sentence on Lean and AI. No lists of side results, no advice with exceptions to exceptions. The main result against us stays in. It ends in what a
   practitioner can do with it. (Tsitsiklis §3.3; NAAJ asks for 200–400 words, the lower cap is ours)
5. **Introduction: the problem and an example first.** Then the main result, or a simpler special case of it. An informal version is
   called informal and points to the theorem. Then the closest work, *compared* with ours and not listed. What we have not read is said at the claim that depends on it. The conclusion does not repeat
   the introduction. (Tao, "sell the key points", "motivate"; Tsitsiklis §§3.4–3.5; Knuth 24)
6. **A theorem is short, and does not stand alone.** Definitions come before it, consequences after it. Then: what it says in words,
   one example with numbers, and an example of what fails without its main condition. More than two or three remarks after a theorem means
   a new subsection or an appendix. Before a long proof, its idea in a sentence or two; the proof runs forward. (Halmos §11; Tsitsiklis §5, items 5–12)
7. **At least one figure for the main result**, with a caption that can be read alone. (Tsitsiklis §5, item 13)
8. **Rewrite, do not patch.** After a round of review, write the abstract, introduction and conclusion again from the list of claims, on a blank page.
   Then check each sentence against its theorem, condition by condition. Stop when a round finds only wording. (Halmos §§7, 20)

## Sentence by sentence (last pass)

- Split a sentence over 40 words, and most over 30. One step of the argument per sentence.
- Read it with every formula replaced by "blah": it must still make sense (Knuth 13).
- No sentence starts with a symbol; two formulas are separated by a word (Knuth 1–2).
- "Each" or "every", not "any" (Halmos §14). "If …, then …". "Assume that …".
- "This", "it" and "which" point to one thing only.
- No symbol that is used once. No display number that is never referred to (Halmos §16).
- One thing, one word, all through; the same for notation.
- "We" is author and reader together (Knuth 6). No "easy", "obvious", "trivial" (Tsitsiklis §6.1).
- Say where each statement stands: proved here, proved elsewhere, computed, not known (Halmos §10).

## Where the advice disagrees, and what we do

- *Repeat or not?* Knuth: say things twice, in complementary ways. Halmos: near-repetition makes the reader wonder what changed. We say
  it once formally and once in words, next to each other, and not a third time.
- *Number important formulas nobody refers to?* Knuth yes, Halmos no. We follow Halmos.
- *Background first?* Tsitsiklis: not in the abstract. We allow one sentence that puts the practical question.
- *A conclusion?* Tao: pure mathematics papers usually have none; Tsitsiklis: not a summary. We keep it, because the practical points are
  what an actuary looks for, but it only says what to do and what is open.
- *Our own rules win* where they clash with style: reproducible without the repo, no claim on simulation alone, results against us shown.
  If the length hurts, the detail moves to an appendix; it is not left out.

## Example: article 2's abstract

An illustration of rules 3 and 4, 247 words instead of 452. Applied to article 2 on 2026-12-27 in a changed wording, checked against the theorems: use the abstract in `a2/article.tex`, not this one.

> A credibility factor is estimated from the same few years of data that are being priced. When is the fitted rate still better than the
> portfolio average, and should one test for differences between the cohorts first? We study normal data with a *known noise pattern*:
> the noise covariances are known, up to at most one well and separately estimated scale. Negative variance estimates are set to zero.
>
> With many cohorts, and no dominant cohort or combination of cohorts, one number decides: the variance between the cohorts divided by the
> standard error of its estimate. The fitted rate beats the average when this ratio is above 0.84, for every cohort, volume and correlation.
> In the same limit, no cut-off beats always fitting at every value of the ratio, and a strict test can cost much more.
> For few cohorts we give an exact formula. With six independent, equal cohorts and five periods, a 5% test makes the error up to 27% larger than
> always fitting, and helps only when the true credibility factor is below 0.22. If the cohorts do not differ at all, always fitting has an error
> about 69% larger than the average.
>
> The number 0.84 is known from the choice between two nested models, and the advice to always fit from simulations in small-area estimation. We have
> not found in print that one threshold serves every cohort, volume and correlation. Proofs are by hand, some also in Lean 4; written with an AI assistant.

What it leaves to the introduction: the bound on what always fitting can cost, the 20% test,
and the cross term without normality.

## If we aim at the North American Actuarial Journal

Read: the Society of Actuaries' *NAAJ Instructions for Authors*, revision 2023-12-20 (soa.org, eight pages, whole). The publisher's own page blocks
automated reading and may be newer: check it before submitting.

| They ask for | Us now |
|---|---|
| Abstract 200–400 words: problem, methods, findings, practical use; broadly accessible; no references cited | Articles 2 and 3 are too long; article 2 cites Hjort (1994) in it |
| 25–40 double-spaced pages, 12-point Times, one-inch margins; if longer, consider dividing. Long technical parts in an appendix after the references, or as supplement | Not measured in that format |
| Double-blind: a second copy without name, funding, acknowledgments or other clues | Needs a version without the repository link, and with article 1 cited so that it does not reveal the author |
| Data and computational methods available, unless confidential; enough detail to judge computed results | Close to our own rule of reproducibility without the repository |
| At least one JEL code, up to five keywords, declaration of interest | Missing |
| American spelling, Chicago style (17th ed.), author-year citations, few footnotes | Author-year already; the rest not checked |
| Figures readable in black and white; tables numbered 1, 2, 3; no "above" or "below" when pointing to them | Not checked |
| AI cannot be an author (Taylor & Francis policy; the policy itself is not read) | AI is not an author; whether our AI statement meets the policy is open |
| The work "has not been previously published in either a printed or electronic format" | **Ask the journal first** whether a posted SSRN or alphaXiv version counts. The instructions do not say |

They welcome new applications of existing research and insights useful to practicing actuaries, not only new theory. Questions: NAAJ@soa.org.
