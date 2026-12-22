import VersoManual

open Verso.Genre Manual

#doc (Manual) "Organization" =>
%%%
tag := "organization"
file := "Organization"
htmlSplit := .never
%%%

What happens when, what the short tests are for, the slides, and the
recordings. Winter term 2026/27, University of Freiburg.

Lecture Monday 16:15-17:45, lab Wednesday 16:15-17:45. The lecture starts on
19 October 2026 and ends on 10 February 2027, with a break from
23 December to 6 January.


# Slides
%%%
tag := "slides"
%%%

Most chapters have a deck, used in the lecture and readable on its
own.  The figures and claims are those of the text, so either can be
used without the other.

* [Why formalize?](slides/0-introduction/) — the first lecture: what
  formalizing means, where things stand in 2026, the four episodes and
  the landmark formalizations.
* Lean and its type theory, one deck per chapter:
  * [The natural numbers and reduction rules](slides/1-1-nat/) —
    {ref "nat"}[chapter]
  * [Functions, inductive types, structures](slides/1-2-functions-inductive-structures/) —
    {ref "types"}[chapter]
  * [Pattern matching and recursion](slides/1-3-pattern-matching-recursion/) —
    {ref "pattern-matching-and-recursion"}[chapter]
  * [Pairs, subtypes, families, quotients](slides/1-4-pairs-subtypes-quotients/) —
    {ref "type-formers"}[chapter]
  * [Rules for building types](slides/1-5-rules/) —
    {ref "rules"}[chapter]
  * [Typeclasses](slides/1-6-typeclasses/) —
    {ref "typeclasses"}[chapter]
  * [Coercions and hierarchies](slides/1-7-coercions-hierarchies/) —
    {ref "coercions-hierarchies"}[chapter]
  * [Notation and abbreviations](slides/1-8-notation/) —
    {ref "notation"}[chapter]
* Mathematics:
  * [Numbers and foundations](slides/2-1-numbers-foundations/) — one
    lecture, chapters {ref "numbers"}[2.1] and
    {ref "universes-axioms"}[2.2]
  * [Sets and orders](slides/2-3-sets-orders/) — one lecture, chapters
    {ref "sets-and-types"}[2.3] and {ref "orders-and-lattices"}[2.4]
  * [The algebraic hierarchy](slides/2-5-algebra/) —
    {ref "algebraic-hierarchy-mathlib"}[chapter], opens the lecture
    that continues with the filters
  * [Filters in Mathlib](slides/2-6-filters/) —
    {ref "filters"}[chapter], two lectures
  * [Topology](slides/2-7-topology/) — {ref "topology"}[chapter],
    for reading, no lecture
  * [Monads and discrete probability](slides/2-8-probability/) —
    {ref "probability"}[chapter]

Press `s` in a deck for the speaker notes, `o` for an overview of all
slides, and `?` for the remaining keys.  Every slide carries a link in
its upper right corner that leads back to this page.

# Recordings
%%%
tag := "recordings"
%%%

The lectures and lab sessions are recorded and published on
[*Formally proven*](https://www.youtube.com/channel/UCdCtAPNg3baUKSOT5YY28BA), the course's YouTube channel. Each
recording carries chapter marks that follow the slides, so a single
topic can be found without watching the whole hour.

# What comes when
%%%
tag := "schedule"
%%%

Sheets are named after the chapter they belong to, so `2.6-b` is the
second sheet on chapter 2.6. `L-a` to `L-g` are the logic block, which
belongs to no chapter and runs alongside the first five weeks; `A-a`
and `A-b` are the appendix, which has no lecture of its own; `X-a`
and `2.7-a` are extra sheets.

From week 11 on, the labs work in three games instead of on sheets;
week 11 also has the appendix sheets `A-a` and `A-b`.
They use Mathlib's definitions; a level is solved step by step,
because automation such as `simp` with all of Mathlib is not
available there.

Each week has two rows: the lecture on Monday presents a chapter, the
lab on Wednesday works on the sheets of that week. The short tests are
written at the start of the lab.

:::table (align := left) +header
* + W
  + Date
  + Session
  + Content
  + Chapter / sheets
* + 1
  + Mon 19.10.
  + Lecture
  + Why formalize?
  + {ref "introduction"}[Introduction]
* + 1
  + Wed 21.10.
  + Lab
  + Installation, then sheets
  + `L-a`
* + 2
  + Mon 26.10.
  + Lecture
  + `Nat`, `Bool`, reduction rules
  + {ref "nat"}[1.1]
* + 2
  + Wed 28.10.
  + Lab
  + Sheets
  + `L-b`, `L-c`, `1.1-a`
* + 3
  + Mon 02.11.
  + Lecture
  + Universes, functions, inductive types, structures
  + {ref "types"}[1.2]
* + 3
  + Wed 04.11.
  + Lab
  + Sheets
  + `L-d`, `1.2-a`, `1.1-b`
* + 4
  + Mon 09.11.
  + Lecture
  + Pattern matching and recursion
  + {ref "pattern-matching-and-recursion"}[1.3]
* + 4
  + Wed 11.11.
  + Lab
  + *Test 1* ([practice tasks, PDF](static/tests/test1-practice.pdf)), then sheets
  + `L-f`, `1.1-c`
* + 5
  + Mon 16.11.
  + Lecture
  + Σ, subtypes, type families, quotients
  + {ref "type-formers"}[1.4]
* + 5
  + Wed 18.11.
  + Lab
  + Sheets
  + `L-e`, `L-g`, `1.2-b`, extra `X-a`
* + 6
  + Mon 23.11.
  + Lecture
  + Rules for building types, `Prop`
  + {ref "rules"}[1.5]
* + 6
  + Wed 25.11.
  + Lab
  + Sheets
  + `1.3-a`, `1.4-b`
* + 7
  + Mon 30.11.
  + Lecture
  + Typeclasses: instances, resolution, `Decidable`, `classical`
  + {ref "typeclasses"}[1.6]
* + 7
  + Wed 02.12.
  + Lab
  + *Test 2* ([practice tasks, PDF](static/tests/test2-practice.pdf)), then sheets
  + `1.4-a`, `1.4-c`, `1.5-a`
* + 8
  + Mon 07.12.
  + Lecture
  + Typeclasses: coercions, hierarchies
  + {ref "coercions-hierarchies"}[1.7]
* + 8
  + Wed 09.12.
  + Lab
  + Sheets
  + `1.6-a`, `1.6-b`
* + 9
  + Mon 14.12.
  + Lecture
  + Notation and abbreviations
  + {ref "notation"}[1.8]
* + 9
  + Wed 16.12.
  + Lab
  + *Test 3* ([practice tasks, PDF](static/tests/test3-practice.pdf)), then sheets
  + `1.7-a`
* + 10
  + Mon 21.12.
  + Lecture
  + Numbers; foundations, on the slides, over the break
  + {ref "numbers"}[2.1], {ref "universes-axioms"}[2.2]
* + 10
  + —
  + Lab
  + No lab; sheets over the break
  + `1.8-a`, `2.1-a`, `2.2-a`, `2.2-b`
* + 11
  + Mon 11.01.
  + Lecture
  + Sets and types; orders, lattices, Galois connections
  + {ref "sets-and-types"}[2.3], {ref "orders-and-lattices"}[2.4]
* + 11
  + Wed 13.01.
  + Lab
  + Proof engineering from the {ref "tactics"}[Appendix]; the game [Orders and Algebra](https://lean.mathematik.uni-freiburg.de/ag/), worlds *Sets* and *Functions* to *Galois Connections*
  + `A-a`, `A-b`; the game replaces `2.3-a`, `2.3-b`, `2.3-c`, `2.4-a`
* + 12
  + Mon 18.01.
  + Lecture
  + The algebraic hierarchy; filters, part 1
  + {ref "algebraic-hierarchy-mathlib"}[2.5], {ref "filters"}[2.6]
* + 12
  + Wed 20.01.
  + Lab
  + The game [Orders and Algebra](https://lean.mathematik.uni-freiburg.de/ag/), from world *Group Axioms* on
  + replaces `2.5-a`
* + 13
  + Mon 25.01.
  + Lecture
  + Filters, part 2
  + {ref "filters"}[2.6]
* + 13
  + Wed 27.01.
  + Lab
  + *Test 4*, then the game [The Filter Game](https://lean.mathematik.uni-freiburg.de/fg/)
  + replaces `2.6-a`, `2.6-b`
* + 14
  + Mon 01.02.
  + Lecture
  + Buffer; projects
  + {ref "projects"}[Projects]
* + 14
  + Wed 03.02.
  + Lab
  + The game [The Filter Game](https://lean.mathematik.uni-freiburg.de/fg/), continued; projects
  + —
* + 15
  + Mon 08.02.
  + Lecture
  + Monads and discrete probability
  + {ref "probability"}[2.8]
* + 15
  + Wed 10.02.
  + Lab
  + *Test 5*, then the game [The Probability Game](https://lean.mathematik.uni-freiburg.de/pg/)
  + replaces `2.8-a`, `2.8-b`
* + —
  + —
  + Extra
  + Topology, for reading
  + {ref "topology"}[2.7], `2.7-a`
:::


# The short tests
%%%
tag := "short-tests"
%%%

Five tests, 20 minutes each, at the start of the lab, on paper.
**Three of the five must be passed** for the _Studienleistung_.
A test has six tasks with three parts each. Every part is worth one
point and is either right or wrong; the test is passed with 10 of the
18 points. A test not taken counts as not passed.

Dates: **11.11., 02.12., 16.12., 27.01., 10.02.**

What is tested is the proof state and understanding. Here are some typical
questions:

* The state is `h : P ∧ Q`, the goal `⊢ R`. You write
  `obtain ⟨hP, hQ⟩ := h`. What does the state look like afterwards?
* Is `¬(P ∧ Q) → (¬P ∨ ¬Q)` provable constructively? If not, where
  does the excluded middle come in?
* This proof fails with "no binders to introduce". Why?

Practice tasks of the same kinds as the six in the test (there each
task has three parts), with answers on the last pages or without:

* Test 1, twelve tasks:
  [with answers (PDF)](static/tests/test1-practice.pdf),
  [without answers (PDF)](static/tests/test1-practice-tasks.pdf)
* Test 2, eighteen tasks:
  [with answers (PDF)](static/tests/test2-practice.pdf),
  [without answers (PDF)](static/tests/test2-practice-tasks.pdf)
* Test 3, twelve tasks:
  [with answers (PDF)](static/tests/test3-practice.pdf),
  [without answers (PDF)](static/tests/test3-practice-tasks.pdf)

# Goals
%%%
tag := "goals"
%%%

The course is for mathematics students.

* *Reading formal statements.* Judging whether a formal statement says what the informal one claims ({ref "why-formalize"}[see above]).
* *Interactive theorem proving.* A small kernel checks every logical step of a proof, and the editor reports what remains to be proved as you write ({ref "term"}[the proof state]). This is not the older use of computers in mathematics, which was to work through many cases ({ref "four-colour-episode"}[the four colour theorem]).
* *Mathematical content.* The mathematics in the first half is deliberately easy, because explaining a proof to a computer requires understanding it first, and a proof of more than a few lines has to be planned so that the commands — {ref "tactics"}[*tactics*] — fit together. The second half goes deeper into the mathematics.
* *Functional programming.* {ref "inductive"}[Inductive types], {ref "structures"}[structures], {ref "typeclasses"}[typeclasses] and {ref "coercions"}[coercions], needed both to use Lean and to read *Mathlib*.
* *Type theory.* Lean rests on dependent type theory: the {ref "curry-howard"}[Curry-Howard correspondence], {ref "types"}[dependent types], the {ref "type-universes"}[universe hierarchy], and {ref "lean-axioms"}[Lean's axioms].
* *Mathematics in Mathlib.* How the library organizes {ref "orders-and-lattices"}[order theory], the {ref "algebraic-hierarchy-mathlib"}[algebraic hierarchy], {ref "filters"}[filters] (a single framework for limits), {ref "topology"}[topology] and {ref "probability"}[discrete probability]. Textbooks rarely treat these from the point of view of formalization.
* *Proof engineering.* Automation tactics, {ref "navigating-mathlib"}[searching *Mathlib*], and the {ref "common-pitfalls"}[common pitfalls] of a large formal library.

# Getting Lean running
%%%
tag := "practical"
%%%

*Hardware.* Lean memory-maps all of *Mathlib* while it works, and every exercise sheet begins with `import Mathlib`. A two-line sheet therefore needs as much memory as the hardest one in the course.

:::table (align := left) +header
* + Resource
  + Minimum
  + Comfortable
* + RAM
  + 16 GB
  + 32 GB
* + Free disk space
  + 20 GB
  + 20 GB
* + Disk
  + SSD
  + NVMe SSD
:::

Most of the RAM requirement comes from memory-mapped library data, which the system can drop and read back from disk, so less memory does not break anything, it only slows everything down by a large margin.

*If your machine is below the minimum, talk to the teachers at the start of the course.* A server with 128 GB of RAM is available and we can give you an account on it.

Run the `git clone` and `lake exe cache get` below at home: `lake exe cache get` downloads several gigabytes, and twenty people doing that at once on one network is slow for all of them.

* Install [*VS Code*](https://code.visualstudio.com/).
* Open *VS Code*, hit the _extensions_ icon (fifth from the top) on the left, and install the _Lean 4 language extension_.
* Install `git`, if you do not have it: open *VS Code*, hit the _git_ icon (third from the top on the left), and follow the instructions.
* The exercises repository. Go to where you want the course materials and run
```
git clone https://github.com/pfaffelh/leancourse_exercises
cd leancourse_exercises
lake exe cache get
code .
```
*VS Code* opens with the course materials. (These notes are generated from a second repository, [pfaffelh/leancourse](https://github.com/pfaffelh/leancourse), which you do not need to clone.)

:::paragraph
Another description of the installation is [here](https://leanprover-community.github.io/get_started.html#regular-install).
:::


After `code .` in the `leancourse_exercises` folder, open `Exercises/0-Logic/a-Propositions.lean`. It works once the orange and red bars disappear and moving the cursor on the left changes the infoview on the right.
Then copy the `Exercises` directory to `MyExercises` and work there. To get updates, run `git pull` in `leancourse_exercises`. `MyExercises` is ignored by git, so an update never overwrites your files.

If the installation gives you trouble, talk to the teachers.

# How these notes are organized
%%%
tag := "notes-layout"
%%%

The notes have six parts.

* *Lean and its type theory*: the natural numbers and reduction; functions, inductive types and structures; pattern matching and recursion; pairs, subtypes, propositions as types and quotients; the rules of the type theory; typeclasses; coercions and hierarchies; notation.
* *Mathematics*: numbers, sets and types, the foundations (axioms, well-foundedness, ZFC), then the areas of *Mathlib* listed above. Pointers into the API, not full formalizations.
* *Appendix*: the glossary of tactics (a longer list is [here](https://github.com/haruhisa-enomoto/mathlib4-all-tactics/blob/main/all-tactics.md)), the structure of a Lean file, navigating *Mathlib*, common pitfalls, and small reference topics such as the diagnostic commands (`#print axioms`, `#find_home`, `#lint`).
* *Projects*: eight topics for the individual formalization projects, each with a description, a sketch of an implementation, comments and references.
* *Bibliography*: the works cited throughout, with links.
* *Organization*: what comes when, the short tests, the slides and the recordings.

Tactics and theory are interleaved. You usually meet a tactic in a working example before you read its entry in the glossary, which is meant for looking things up, not for reading in order. The {ref "cheatsheet"}[cheatsheet] lists the tactics needed first.

The exercises carry the course (the `Exercises` folder of the exercises repository, see below). Feedback is immediate: error messages from the elaborator, and the *proof state* in the infoview, which shows what remains to be proved at every cursor position. Start with the first sheet; the sheets explain as they go.

In addition to the sheets, which run through the whole semester, you work on an individual project of about 90 hours, mostly self-chosen — an exercise from your first year, or a part of *Mathlib* you want to know; the {ref "projects"}[Projects chapter] has eight suggestions.

Before the first lab session, get Lean running on your own machine.
