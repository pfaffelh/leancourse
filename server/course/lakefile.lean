import Lake
open Lake DSL

-- Lean for the live decks of the course (lean.mathematik.uni-freiburg.de/leancourse/lean), on polya in
-- ~/lean/course-v4.34: Mathlib of the course's version, and the one file of the course that a deck
-- imports, Leancourse/DoDraw.lean (`do_draw`, deck 2-7), copied there by server/deploy.sh. The games
-- keep ~/lean/journal (v4.36).
require mathlib from git
  "https://github.com/leanprover-community/mathlib4"@"v4.34.0"

package course

lean_lib Leancourse where
  roots := #[`Leancourse.DoDraw]
