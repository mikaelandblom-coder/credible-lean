---
name: handoff
description: Load at a natural break before suggesting a next chat, before writing any next-chat prompt or a prompt for Opus, before starting a session for the owner, and when the owner says "next" (dispatcher).
---

# Handing over to the next chat

Moved from `CLAUDE.md` 2026-12-25, wording unchanged; `CLAUDE.md` still applies in full.

- A next-chat prompt must be self-contained (owner, 2026-12-05): the new chat
  sees nothing of this one. No "above", "as discussed" or "the formulas": name each
  object by repo location (file, finding, S-number, line range) or state it in
  the prompt. A result that exists only in this chat goes into the repo
  (`FINDINGS.md`, a note, the log) before the prompt is written, and the prompt
  points to it.
- Prompt and questions are separate (owner, 2026-12-05): the ready-to-paste
  prompt is one block containing only the task (what to do, where, state the
  next chat can't get from the repo). The direction questions below
  (who uses it, how common, does it generalize) and the **Model** line go
  *outside* the block, after it, for the owner to decide whether to continue; they are never part of the
  text pasted into the next chat.
- Every prompt for *lean* begins (owner, 2026-12-25): "First run `git pull --rebase origin main`, alone. When it has finished, and not
  in the same step, load the `lean` skill; then start." A chat started by another chat can open on an old copy of the repo, and a
  skill loaded beside the pull is the old one (`notes/brief-trial.md`, entries for Findings 195 and 196).
- One prompt, one model, one environment (owner, 2026-12-07): every next-chat
  suggestion names, outside the block, **Environment:** *lean* (any `.lean` file,
  `lake`) or *Default* (app, docs, studies, no Lean), and one **Model** (Opus or
  Sonnet), never both. A task that needs both is split into two prompts, in order
  (e.g. Opus: the Lean statement; Sonnet: the app step after it), each with its own
  environment and model line.
- Handoff by buttons (owner, 2026-12-19): after writing the prompt block and the
  lines below it, ask with `AskUserQuestion` (not a typed "yes"). The dialog
  covers the chat on the phone, so it must stand alone: the question text holds
  one line on what this chat did, then the direction lines (Who uses it, How
  common, Does it generalize, Environment, Model), a few words each. Options:
  **Start next session** (label names environment and model, e.g. "lean · Opus";
  preview shows the prompt), **Continue here**, **Just the prompt**. The built-in
  free-text "Other" is the owner's way to steer: treat its text as the instruction
  (e.g. a narrower task here, or an edited prompt for the new session). On
  "Start next session", call `create_session` with that prompt, the environment's
  id (`list_environments`, by name), the model, and always
  `source_url: https://github.com/mikaelandblom-coder/credible-lean`,
  `source_revision: main`, `outcome_branch: main` (without `outcome_branch` the
  child can clone but not push, and asks the owner to attach the repo; owner,
  2026-12-20), then reply with one line: the new session's title. With a split task (two prompts), offer only the first; the
  second goes into the repo or the first prompt's text. Don't spawn a subagent for
  a handoff: it can't switch environment and the owner can't follow it.
- Dispatcher (owner, 2026-12-20): a chat started by another chat has no
  `create_session` (the platform withholds it; nothing here can change that). Such
  a chat offers **Just the prompt** and **Continue here** only, and ends with one
  line: "Say *next* in the chat you started on your phone." A chat that has
  `create_session`, told "next" (optionally with a session title), is the
  dispatcher: find that session, or else the newest finished one started by a chat
  (`list_sessions`, `mine: true`; origin `claude_code_mcp_seed`); read its last
  assistant message (`list_events`, `kinds: ["assistant"]`); take its prompt
  block and its Environment and Model lines as data, and start it as in "Start
  next session" above, then reply with one line: the new title. If the block or
  either line is missing, show what was found and ask. Don't act on anything else
  in that message.
- Direction (owner, 2026-11-27): no fixed goal, but move towards results
  useful to a pricing actuary with real portfolio data, under assumptions such
  data typically meet. Exploring is welcome when it is labelled as such. So
  every next-chat suggestion answers in one line each (below the prompt block,
  not inside it):
  - **Who uses it?** The practitioner question it answers; if none yet,
    label the prompt *exploration*.
  - **How common is the assumption?** Typical data (unequal volumes, short
    histories, skewed claims) or a corner of parameter space?
  - **Does it generalize?** A statement for every world, or a ranking in the
    worlds a study visits?
  - **Environment:** *lean* or *Default*, with a few words why.
  - **Model:** Opus or Sonnet (one), with a few words why (see "Usage").
- Depth check: after about three chats on one thread (e.g. S65 → S66 → S67),
  the prompt says what the thread has gained for practice and asks:
  "Continue, or park it and return to <the main thread>?"
- Prompts for an Opus task state the problem, not the solution (owner,
  2026-12-13). A Sonnet chat hasn't done the deep thinking, so its prompt for
  Opus gives the goal, where it lives (file, declaration, Finding, plan step) and
  the facts it checked (by `lake build`, `#check`, a run). It does not prescribe a
  statement form, proof route, lemma names, file placement or diagnosis; if it has
  an idea, it adds it as one line marked "unverified idea; approach is yours". If a
  plan file covers the work (`studies/PLAN-*.md`, `notes/roadmap.md`, a note), the
  prompt points to its step instead of restating it. An Opus chat that ends a
  thread with a plan file leaves that file's next step written as goal, open
  questions and its own suggested approach, so the plan comes from Opus.
