# Theory map: an interactive replacement for the dependency graph (prototype, 2026-12-26)

`scripts/blueprint_map.py` reads the blueprint chapters and writes `blueprint/web/map/` (`index.html` from
`blueprint/map/index.html`, plus `data.json`). No list is kept by hand: a new chapter, statement or `\uses` shows up
at the next build. Needs only Python; about half a second. Not built by CI yet (the owner decides).

- Tree (the first view; owner, 2026-12-26: like a game's skill tree, a cloud that shows its logic when you zoom in): one
  arm per blueprint part around an emblem `K`. A statement hangs on one main link, the deepest statement it uses, in its
  own chapter if possible; its other links appear when it is chosen. Within a chapter, further out means built on more.
  Size: how many statements rest on it. The dotted lines from `K` only mark the ways in: formally 146 statements rest on
  `def:K`, not all of them, so the emblem is an organising idea and the page must not call it a proof link.
- Chapters: the same statements in reading order. Choosing one, in either view, colours everything it rests on and
  everything that rests on it.
- Prior work (button, and a section in each sheet): only what the repo records. Works named with a year in the statement, proof
  or Lean docstring; thesis equation numbers; `studies/novelty.md` rows tagged on a remark that `\uses` the statement.
  2026-12-26: 30, 69 and 108 statements; **1,164 of 1,371 have none**. The page says that this does not make them new.
  The extraction finds mentions, not verified attributions. `scripts/blueprint_map.py --check` prints the counts.
- Flowchart: the chosen statement with what it uses above and what uses it below, 1 to 6 steps. Large rows show the
  most used statements first. Dashed links are implied by a longer route shown.
- Sheet: statement, proof, links to the Lean source and the blueprint.

**Bar, set before use:** keep it if, four weeks after it goes on the site, the owner opens it rather than
`dep_graph_document.html`, and no commit has been needed only to keep it in step with the blueprint. Otherwise remove
the script, the page and this note. New TeX commands outside formulas give a warning, not a failure.

Found while building it: `thm:ShrinkBorder` labels two theorems in `24-price.tex` ("When shrinking pays, for a quadratic
loss" and "The border with a fitted pool"), so the dependency graph draws them as one. The second has no `\uses` and no
other statement uses it: with a label of its own, `blueprint_check.py --components` should report it as an island.
Open: a new label and a real edge.
