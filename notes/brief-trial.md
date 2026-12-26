# `scripts/brief.py`: measure, baseline and proposed bar (2026-12-25)

Written before the script has been used in a Lean chat (CLAUDE.md, "Keep improving how we work"). The owner decided to
build it (`notes/decisions.md`); the bar below is a proposal and the owner can change it.

## Measure

Characters of tool output a Lean chat reads before it first writes Lean. Count: `python3 -I notes/brief_count.py DIR`,
with every page of `list_events` (kinds `user`, `assistant`) saved in `DIR`. It sums the text of the tool results of the
calls before the first call that writes a `.lean` file; that call's own output is left out. Skill texts are not tool
output and are left out (10,117 in the Finding 193 chat). An output too large for the tool counts as the preview shown.
"First write" is found by a text rule (Write or Edit of a `.lean` file, or a shell command that writes one): check the
call the script prints.

## Baseline

The chat named in the decision, session_01XPXm16TGTZzykLeMioUMUW (Finding 193): **166,619** characters in 19 calls,
of which 31,948 from two literature searches. All transcript pages were read, back to the first event (3 pages,
180 events). Two earlier Lean chats of the same day, counted the same way, to see the spread:

| Chat | Finding | Measure | literature search | rest |
|---|---|---|---|---|
| session_01XPXm16KyuuMErL7XdRw2mG | 191 | 150,482 | 0 | 150,482 |
| session_01XPXm15EL4Be8YQXjCnwFr5 | 192 | 176,964 | 35,213 | 141,751 |
| session_01XPXm16TGTZzykLeMioUMUW | 193 | 166,619 | 31,948 | 134,671 |

The last two also read the notes of the lean-lsp trial, which a chat today would not.

## What the script gives

Sizes on 2026-12-25 (characters):

| Finding | Brief | Lean files it outlines, whole | their outline |
|---|---|---|---|
| 191 | 32,273 (2 parts) | 53,590 | 19,925 |
| 192 | 31,749 (2 parts) | 61,363 | 24,095 |
| 193 | 32,860 (2 parts) | 68,259 | 25,393 |
| 130 | 21,545 | 21,937 | 17,443 (mostly definitions and statements already) |
| 20 | 11,428 | 163,186 | 6,898 (only the declarations named) |

The session tool cuts an output at about 30,000 characters, so a longer brief comes in parts (`--part N`).
The 193 chat started from 191 and 192: run on the files as they then were, `brief.py 191 192` is 57,000 to 61,000
characters (without or with the mentions), against 123,519 characters of repo reading before it wrote. That is not a
saving of the difference: the chat also read other files, and would still read some proofs.

Checked: over the whole library, every declaration the other parsers know is found (four apparent exceptions are
docstring lines beginning with "instance of"), no docstring or code is dropped, and every theorem, lemma and instance is
cut with brackets balanced and not after an operator. That is not a proof that no statement is cut short. By eye:
191 to 193, 8, 20 and part of a long file (`VarianceBlend`).

Known limits: a definition used in a statement but kept in a file the finding does not name is not shown
(`--proof NAME` or `--file PATH` shows it); mentions are found only as "Finding n" or "→ n".

## Proposed bar

Judged on the next **three** Lean chats whose task names a Finding, or a roadmap item left by one. Keep the script if
all of these hold:

1. **Used:** in at least two of the three, `brief.py` is run before the first Lean write without the prompt asking for it
   (the line in the `lean` skill is the only nudge).
2. **Less read:** the median of the measure **without literature and web search** is at most **100,000**
   (baseline median 141,751, so about 30 % less).
3. **Not misleading:** no case where a statement in a brief was cut short, lacked a condition or sent the chat wrong.
   One such case: fix it; if it cannot be fixed, remove the script.

Also report, without a bar: characters later spent reading whole files that the brief had outlined.

Why:
- Search results are taken out because the script cannot change them and they are 0 to 35,000 characters by task, about
  as large as the effect looked for. *This was chosen after seeing the baselines.*
- The three baselines without search lie within 12 % of each other (135,000 to 150,000). 30 % is well outside that,
  and below what the sizes above suggest is possible.
- Use comes first: a script nobody runs cannot save anything.

**What it can and cannot show.** Three chats against three, on different tasks, with no random assignment: it can show
a large drop together with use of the script, not that the script caused it, and not a drop of 10 or 20 %. A small task
passes easily and a new topic fails through no fault of the script; say so if that happens. It says nothing about the
quality of the proofs.

**What is at stake is small.** Rough estimate, not measured: 40,000 characters less is about 12,000 tokens; written to
cache once and re-read over some twenty calls, that is about 2 to 3 % of the 193 chat's usage (weights as in
`notes/lean-lsp-trial.md`, 3.5 characters per token assumed). Meeting the bar would justify keeping 300 lines of script,
not expecting longer weeks.

## Log (owner, 2026-12-25)

The next three Lean chats that the bar counts each add one entry, a few lines, committed with their work. No counting in
the Lean chat: the numbers come afterwards from the transcript (`brief_count.py`). The log holds what a count cannot
show. The third entry ends the logging: that chat proposes a Sonnet chat for the verdict, which counts the three,
judges them by the bar, reads the log, and removes the logging line from the `lean` skill.

Asking for a log mentions the script, so criterion 1 (used without being asked) is a weaker test than first written.

Entry:

- **Date, session id, task.**
- **Ran `brief.py`?** With what arguments; before or after the first Lean write. If not, why not.
- **Still read** whole or in large parts after the brief, and why (proof wanted, definition missing, other).
- **Wrong, cut or missing** in the brief, or "nothing seen".

### Entries

- **2026-12-25, session_01XPXm14evPLcXtG67yMea5b, Finding 194** (a bound for the fitted Bühlmann–Straub, left open by 49, 50).
  - *Ran `brief.py`:* yes, `49 50`, then `20`, both before the first Lean write; the `lean` skill's line was the nudge.
  - *Still read after it:* parts of `Core.lean` (the Misspec section, for lemma names and proof style), `Estimation.lean` from line 210, the start of `Hierarchical.lean` and `Model.lean` (definitions of `errCov`, `σ2`, `K`: used in statements, in files the Findings do not name). No file whole.
  - *Wrong, cut or missing:* nothing wrong seen; the definitions above were missing, the known limit.
- **2026-12-25, session_01XPXm15wiTVTDyfqqLpCr59, Finding 195** (the random `τ̂²`, left open by 49, 50, 194).
  - *Ran `brief.py`:* no. The session's clone was 23 commits behind `main` when the Lean work was done and did not have the script or its line in the skill; seen only at the first pull. So this chat says nothing about whether the script gets used.
  - *Still read:* the usual reading by hand, before the pull.
  - *Wrong, cut or missing:* not tried.
- **2026-12-25, session_01XPXm16CVheHSZwdi2CRWFj, Finding 196** (the blend, left open by 132).
  - *Ran `brief.py`:* no. The skill was loaded in the same step as the first pull, so the copy shown did not have the line on the script; seen only at the end. Pull before loading the skill.
  - *Still read:* `DampedTable.lean` whole, parts of `Core.lean`, `Blup.lean`, `Weights.lean`, `Blend.lean`, the note on 132.
  - *Wrong, cut or missing:* not tried.
- **2026-12-26, session_01XPXm15XNjxL7D8RFThYBNn, Finding 197** (skewness and the random `τ̂²`, left open by 195). A fourth entry, the second chat that ran the script.
  - *Ran `brief.py`:* yes, `195`, before the first Lean write.
  - *Still read after it:* `FittedTwo.lean` and `FittedAnyLaw.lean` whole (254 lines), for proofs to copy; the S240 script and output.
  - *Wrong, cut or missing:* the output is over the tool's limit in one go, so only a preview came and the first 140 lines of the saved file were read in a second call.

## Result (counted 2026-12-26 with `brief_count.py`, all transcripts complete)

| Chat | Finding | saw the script's line in the skill | runs before the first Lean write | measure | literature search | rest |
|---|---|---|---|---|---|---|
| session_01XPXm14evPLcXtG67yMea5b | 194 | yes | 2 | 155,006 | 48,585 | **106,421** |
| session_01XPXm15wiTVTDyfqqLpCr59 | 195 | no (old clone) | 0 | 195,983 | 0 | 195,983 |
| session_01XPXm16CVheHSZwdi2CRWFj | 196 | no (old skill text) | 0 | 153,923 | 29,938 | 123,985 |
| session_01XPXm15XNjxL7D8RFThYBNn | 197 | yes | 1 | 72,102 | 0 | **72,102** |
| session_01XPXm15Le541NpVsz1ji1qL | 198 | yes | 1 | 202,162 | 50,689 | **151,473** |

*Which chats count.* The bar says the next three (194, 195, 196). 195 and 196 never saw the script, for a reason that has nothing to do with it (chats started by
another chat opened on an old clone; `scripts/session_branch.sh`, fixed 2026-12-25), so 197 and 198 were run in their place. *Decided after the first three were known.*

1. **Used:** met in the replaced set (3 of 3, no prompt named it); not met in the first three (1 of 3).
2. **Less read: missed either way.** Median 106,421 with 194, 197, 198; 123,985 with the first three, and with all five. The bar was 100,000. The trial's own note was part of
   what was read (5,670 characters in the 194 chat); without it the median is 100,751, still over.
3. **Not misleading:** met as far as reported; the 198 chat left no log entry. One nuisance: a brief near 30,000 characters is cut by the tool (195's), although `--part` exists.

Median 25 % below the baseline (141,751), but the range with the script, 72,000 to 151,000, overlaps the range without, 124,000 to 196,000 (195, 196 and the three baselines). The lowest is a
direct follow-up on one Finding, the highest a topic new to the last chats. So: no clear effect seen, and not shown that there is none.

Files outlined by a brief and then read whole or nearly so before the first write: none (194), two in one output of 16,314 characters (197), one, most of an output of 22,838 (198). After the first write: not counted.

## Verdict (owner, 2026-12-26): removed

The script missed criterion 2, and the bar said "keep if all of these hold". `scripts/brief.py`, `notes/brief_count.py` and the line in the `lean` skill are gone;
both files are in git at commit `4c9a30b`. The commands named above no longer work.
