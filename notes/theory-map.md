# Theory map: an interactive replacement for the dependency graph (prototype, 2026-12-26)

`scripts/blueprint_map.py` reads the blueprint chapters and writes `blueprint/web/map/` (`index.html` from
`blueprint/map/index.html`, plus `data.json`). No list is kept by hand: a new chapter, statement or `\uses` shows up
at the next build. Needs only Python; about half a second. Not built by CI yet (the owner decides).

- Map: every statement on one canvas, grouped by chapter in reading order. Choosing one colours everything it rests on
  and everything that rests on it.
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
