import VersoSlides
import Slides.Live
import Verso.Doc.Concrete
import Mathlib

open VersoSlides
open VersoLive
open scoped ENNReal NNReal

set_option pp.rawOnError true

/-
Deck for the chapter "Orders, Lattices, and Complete Lattices" of part 2
(Mathematics). It follows the chapter section by section: partial
orders, the power set, lattices, complete lattices, monotone maps,
Knaster–Tarski, Galois connections. Each notion is first stated
mathematically, then in Lean.
-/

namespace SlidesOrders

#doc (Slides) "Orders and lattices" =>

```css
.reveal section:has(.thm, .proof, .mslide) h2 { text-align: left; font-size: 1.05em; border-bottom: 2px solid #34499a; padding-bottom: 0.15em; margin-bottom: 0.4em; }
.reveal section:has(.thm, .proof, .mslide) p { text-align: left; font-size: 0.68em; margin: 0.3em 0; line-height: 1.25; }
.reveal section:has(.thm, .proof, .mslide) ol, .reveal section:has(.thm, .proof, .mslide) ul { display: block; margin: 0.1em 0 0.1em 1.6em; }
.reveal section:has(.thm, .proof, .mslide) li { font-size: 0.68em; margin: 0.05em 0; line-height: 1.25; }
.reveal section:has(.thm, .proof, .mslide) li p { font-size: 1em; margin: 0; }
.reveal .r-vstack.thm, .reveal .r-vstack.proof { align-items: stretch; justify-content: flex-start; }
.reveal .r-vstack.thm { background: #eef0f7; border-radius: 6px; box-shadow: 2px 3px 6px rgba(0,0,0,0.25); padding: 0 0.6em 0.15em; margin: 0.2em 0 0.35em; overflow: hidden; }
.reveal .r-vstack.thm > p:first-child { margin-top: 0; }
.reveal .r-vstack.thm > p:first-child > strong:first-child { display: block; background: #34499a; color: #fff; font-weight: normal; margin: 0 -0.88em 0.2em; padding: 0.06em 0.88em; }
.reveal section:has(.thm, .proof, .mslide) .katex-display { margin: 0.2em 0; }
.reveal .r-vstack.proof::after { content: "\25A1"; align-self: flex-end; font-size: 0.8em; margin-top: -1.3em; }
.reveal section p { font-size: 0.8em; line-height: 1.32; margin: 0.42em 0; }
.reveal section p.key, .reveal section .key p { color: #1b91ff; }
.reveal section p.tight, .reveal section .tight p { margin: 0.2em 0; line-height: 1.2; }
.reveal section .tight ol, .reveal section .tight ul { margin-top: 0; margin-bottom: 0; }
.reveal section .tight li { line-height: 1.1; margin: 0; }
.reveal section .gclist li { font-size: 0.7em; margin: 0.15em 0; }
.reveal section .gclist li p { margin: 0; }
.reveal section table { font-size: 0.62em; margin: 0.2em auto 0.4em; }
.reveal section table th,
.reveal section table td { padding: 0.18em 0.9em; }
.reveal section li { font-size: 0.8em; }
.reveal section .small table, .reveal section table.small { font-size: 0.5em; }
.reveal section table.mid { font-size: 0.6em; }
.reveal section table.mid td { padding: 0.08em 0.7em; }
.reveal section .small table code, .reveal section table.small code { font-size: 0.95em; }
.reveal section .small td, .reveal section table.small td { padding: 0.1em 0.6em; }
.reveal .r-hstack { align-items: flex-start; justify-content: center; gap: 0.6em; }
.reveal .r-hstack > .r-vstack:has(.hasse-arrow) { align-self: center; }
.reveal .r-hstack .r-vstack > * { margin: 0.1em 0; }
.reveal section img.hasse { height: 200px; max-width: none; margin: 0.1em 0; }
.reveal .r-hstack > .r-vstack { flex-shrink: 0; }
.reveal .r-hstack .r-vstack > p:first-child:not(.hasse-arrow) { font-size: 0.5em; margin: 0; white-space: nowrap; }
.reveal section p.hasse-cap, .reveal section .hasse-cap p { font-size: 0.55em; color: #52514e; text-align: center; white-space: nowrap; }
.reveal section p.hasse-arrow, .reveal section .hasse-arrow p { font-size: 0.5em; color: #2a78d6; margin: 0; }
.reveal section p.hasse-arrow.head, .reveal section .head p { font-size: 1.4em; line-height: 0.8; }
```

# Orders and lattices

Mathematics — chapter 4

:::class "key"
The subsets of a type form a complete lattice. Monotone maps on a complete lattice have fixed points, and Galois connections relate two orders.
:::

# Notation for orders

::::class "small"
:::table +colHeaders +rowSeps
*
  * symbol
  * reads as
  * typed as
*
  * `≤`, `<`
  * less than or equal, strictly less
  * `\le`, `\lt`
*
  * `⊔`, `⊓`
  * join (sup) and meet (inf) of two elements
  * `\sup`, `\inf`
*
  * `⊤`, `⊥`
  * top and bottom
  * `\top`, `\bot`
*
  * `sSup s`, `sInf s`
  * supremum, infimum of a set `s : Set α`
  * ASCII
*
  * `iSup f`, `iInf f`
  * indexed supremum, infimum of `f : ι → α`
  * ASCII
*
  * `α →o β`
  * monotone maps, `OrderHom α β`
  * `\to o`
:::
::::

*Remark.* Names read the conclusion left to right, hypotheses after `of`: `le_sup_left` (`a ≤ a ⊔ b`), `sup_le` (`… → a ⊔ b ≤ c`), `le_of_lt` (`a < b → a ≤ b`).

# Partial orders

:::::class "thm"
::::vstack
*Definition (preorder).* A relation $`\le` on a set $`P` is a _preorder_ if

1. $`\forall a \in P:\; a \le a` (reflexive),
2. $`\forall a, b, c \in P:\; a \le b \wedge b \le c \Rightarrow a \le c` (transitive).
::::
:::::

:::::class "thm"
::::vstack
*Definition (strict order).* For a preorder, $`a < b :\Leftrightarrow a \le b \wedge \neg (b \le a)`.
::::
:::::

:::::class "thm"
::::vstack
*Definition (partial order).* A preorder $`\le` on $`P` is a _partial order_ if $`\forall a, b \in P:\; a \le b \wedge b \le a \Rightarrow a = b` (antisymmetric).
::::
:::::

:::::class "thm"
::::vstack
*Definition (linear order).* A partial order $`\le` on $`P` is _linear_ if $`\forall a, b \in P:\; a \le b \vee b \le a`.
::::
:::::

*Remark.* In a partial order, $`a < b \iff a \le b \wedge a \ne b`.

# Examples of orders

:::class "mslide"
*Examples.*
:::

- $`(\mathbb{N}, \le)` and $`(\mathbb{R}, \le)` are linear orders.
- $`(\mathcal{P}(X), \subseteq)` is a partial order, not linear if $`X` has two elements.
- $`(\mathbb{N}, \mid)` is a partial order, not linear: $`2 \nmid 3` and $`3 \nmid 2`.
- $`a \preceq b :\Leftrightarrow |a| \le |b|` on $`\mathbb{Z}` is a preorder, not antisymmetric: $`1 \preceq -1`, $`-1 \preceq 1`, $`1 \ne -1`.

# Drawing an order

:::::class "thm"
::::vstack
*Definition (Hasse diagram).* An arrow `a → b` for each covering pair `a ⋖ b`: `a < b ∧ ∀ c, a < c → ¬ c < b`.
::::
:::::

:::::::hstack
::::::vstack
{name}`Preorder`: {name}`le_refl`, {name}`le_trans`

{image "../static/figures/hasse_preorder.png" (class := "hasse")}[Hasse diagram of the preorder |a| ≤ |b| on -2 to 2]

:::class "hasse-cap"
`a ≼ b` iff `|a| ≤ |b|`
:::
::::::
::::::vstack
:::class "hasse-arrow"
\+ {name}`le_antisymm`
:::
::::class "hasse-arrow"
:::class "head"
⟶
:::
::::
::::::
::::::vstack
{name}`PartialOrder`

{image "../static/figures/hasse_partial.png" (class := "hasse")}[Hasse diagram of the subsets of 0, 1, 2 under inclusion, a cube]

:::class "hasse-cap"
`⊆` on `Set {0, 1, 2}`
:::
::::::
::::::vstack
:::class "hasse-arrow"
\+ {name}`le_total`
:::
::::class "hasse-arrow"
:::class "head"
⟶
:::
::::
::::::
::::::vstack
{name}`LinearOrder`

{image "../static/figures/hasse_linear.png" (class := "hasse")}[Hasse diagram of the natural numbers, a chain]

:::class "hasse-cap"
`≤` on `ℕ`
:::
::::::
:::::::

:::class "hasse-cap"
A box: equivalent elements. Blue: a cycle, so the diagram is not a tree.
:::

:::class "key"
A → B: B is stronger, every B is an A.
:::

# Partial orders in Lean

:::table +colHeaders +rowSeps
*
  * class
  * adds
  * lemma
*
  * `Preorder α`
  * reflexive, transitive
  * `le_refl : a ≤ a`, `le_trans : a ≤ b → b ≤ c → a ≤ c`
*
  * `PartialOrder α`
  * antisymmetric
  * `le_antisymm : a ≤ b → b ≤ a → a = b`
*
  * `LinearOrder α`
  * total
  * `le_total : a ≤ b ∨ b ≤ a`
:::

`ℕ`, `ℤ`, `ℚ`, `ℝ` are linear. `<` is a field: `a < b ↔ a ≤ b ∧ ¬ b ≤ a`.

*Lemma* ({name}`lt_iff_le_and_ne`). Partial order: `a < b ↔ a ≤ b ∧ a ≠ b`.

*Remark.* `LinearOrder` also carries `min`, `max`, decidable `≤`.

Game, world *Orders*: rules {name}`le_refl`, {name}`le_trans`, {name}`le_antisymm`.

:::class "key"
`PartialOrder` extends `Preorder` (chapter 1.7).
:::

# Using the order axioms

```live -panel -stretch
#check (inferInstance : LinearOrder ℕ)

example (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    a ≤ c :=
  le_trans hab hbc

example (a b : ℕ) (hab : a ≤ b) (hba : b ≤ a) :
    a = b :=
  le_antisymm hab hba

example (a b : ℕ) (h : a < b) : a ≤ b := le_of_lt h
example (a b : ℕ) (h : a < b) : a ≠ b := ne_of_lt h
```

In Lean `≤` on `ℕ` is the usual order. Divisibility has its own lemmas, e.g. {name}`Nat.dvd_antisymm` : `a ∣ b → b ∣ a → a = b`.

# The power set as a partial order

*Example.* `Set α` is partially ordered by `⊆`. In general the order is not linear: `{0}` and `{1}` are incomparable.

```live -panel -stretch
example (A B C : Set ℕ) (hAB : A ⊆ B) (hBC : B ⊆ C) :
    A ⊆ C :=
  Set.Subset.trans hAB hBC

example (A B : Set ℕ) (hAB : A ⊆ B) (hBA : B ⊆ A) :
    A = B :=
  Set.Subset.antisymm hAB hBA

example (A B : Set ℕ) : (A ≤ B) = (A ⊆ B) := rfl
```

# Lattices

:::::class "thm"
::::vstack
*Definition (join-semilattice).* A partial order $`(P, \le)` with a map $`\sqcup : P \times P \to P` is a _join-semilattice_ if for all $`a, b, c \in P`:

$$`a \le a \sqcup b, \qquad b \le a \sqcup b, \qquad a \le c \wedge b \le c \Rightarrow a \sqcup b \le c.`
::::
:::::

:::::class "thm"
::::vstack
*Definition (meet-semilattice).* Dually, with $`\sqcap : P \times P \to P`, for all $`a, b, c \in P`:

$$`a \sqcap b \le a, \qquad a \sqcap b \le b, \qquad c \le a \wedge c \le b \Rightarrow c \le a \sqcap b.`
::::
:::::

:::::class "thm"
::::vstack
*Definition (lattice).* A partial order with $`\sqcup` and $`\sqcap` is a _lattice_ if it is a join- and a meet-semilattice.
::::
:::::

*Remark.* $`a \sqcup b` (join) is the least upper bound of $`a, b`, $`a \sqcap b` (meet) the greatest lower bound. Textbook: any two elements have both.

# Examples of lattices

:::class "mslide"
*Examples.*
:::

:::table +colHeaders +rowSeps
*
  * order
  * $`a \sqcup b`
  * $`a \sqcap b`
*
  * $`(\mathbb{N}, \le)`
  * $`\max(a, b)`
  * $`\min(a, b)`
*
  * $`(\mathcal{P}(X), \subseteq)`
  * $`a \cup b`
  * $`a \cap b`
*
  * $`(\mathbb{N}, \mid)`
  * $`\operatorname{lcm}(a, b)`
  * $`\gcd(a, b)`
:::

# Lattices in Lean

Class `Lattice α` extends `SemilatticeSup α` and `SemilatticeInf α`. The six fields are the six axioms:

:::table +colHeaders +rowSeps
*
  * join
  * meet
*
  * `le_sup_left : a ≤ a ⊔ b`
  * `inf_le_left : a ⊓ b ≤ a`
*
  * `le_sup_right : b ≤ a ⊔ b`
  * `inf_le_right : a ⊓ b ≤ b`
*
  * `sup_le : a ≤ c → b ≤ c → a ⊔ b ≤ c`
  * `le_inf : a ≤ b → a ≤ c → a ≤ b ⊓ c`
:::

In the game: world *Lattices* gives exactly these six rules.

:::class "key"
In `Set α`, the join is `∪` and the meet is `∩`.
:::

# Proofs in a lattice

```live -panel -stretch
example (A B : Set ℕ) : A ⊔ B = A ∪ B := rfl

example (A B : Set ℕ) : A ⊆ A ∪ B :=
  Set.subset_union_left

example {α : Type*} [Lattice α] (a b c : α)
    (ha : a ≤ c) (hb : b ≤ c) : a ⊔ b ≤ c :=
  sup_le ha hb

example {α : Type*} (s t : Set α) :
    s ∩ (s ∪ t) = s :=
  le_antisymm inf_le_left (le_inf le_rfl le_sup_left)
```

*Lemma* (absorption). In every lattice, $`a \sqcap (a \sqcup b) = a`. The last proof uses only the lattice rules, so it proves this.

# Complete lattices

:::::class "thm"
::::vstack
*Definition (complete lattice).* A lattice $`(L, \le, \sqcup, \sqcap)` with maps $`\sup, \inf : \mathcal{P}(L) \to L` and elements $`\top, \bot \in L` is a _complete lattice_ if for all $`S \subseteq L` and $`a, c \in L`:

$$`\begin{gathered} \forall s \in S:\; s \le \sup S, \qquad (\forall s \in S:\; s \le c) \Rightarrow \sup S \le c, \\ \forall s \in S:\; \inf S \le s, \qquad (\forall s \in S:\; c \le s) \Rightarrow c \le \inf S, \\ \bot \le a \le \top. \end{gathered}`
::::
:::::

*Remark.* $`\sup S` is the least upper bound of $`S`, $`\inf S` the greatest lower bound. Textbook: a partial order in which every subset has a least upper bound. Then $`\bot = \sup \emptyset`, $`\top = \sup L`, $`a \sqcup b = \sup \{a, b\}`, $`a \sqcap b = \inf \{a, b\}`; Mathlib stores them as fields so that they can be given directly (e.g. $`\cup`, $`\cap` for sets).

# Examples of complete lattices

:::class "mslide"
*Examples.*
:::

- $`(\mathcal{P}(X), \subseteq)` with $`\sup S = \bigcup S` and $`\inf S = \bigcap S`.
- $`[0, 1]` and $`\mathbb{N} \cup \{\infty\}` with $`\le`.
- Not complete: $`(\mathbb{N}, \le)`, since $`\mathbb{N}` has no upper bound, and $`(\mathbb{Q}, \le)`, since $`\{x : x^2 < 2\}` has no supremum in $`\mathbb{Q}`.

# Complete lattices in Lean

Class `CompleteLattice α`, with `sSup s` and `sInf s` for `s : Set α`.

::::class "small"
:::table +colHeaders +rowSeps
*
  * supremum
  * infimum
*
  * `le_sSup : a ∈ s → a ≤ sSup s`
  * `sInf_le : a ∈ s → sInf s ≤ a`
*
  * `sSup_le : (∀ b ∈ s, b ≤ a) → sSup s ≤ a`
  * `le_sInf : (∀ b ∈ s, a ≤ b) → a ≤ sInf s`
*
  * `bot_le : ⊥ ≤ a`
  * `le_top : a ≤ ⊤`
:::
::::

```live -panel -stretch
example (S : Set (Set ℕ)) : sSup S = ⋃₀ S := rfl
example (S : Set (Set ℕ)) : sInf S = ⋂₀ S := rfl
```

In the game: world *Complete Lattices*, with these six rules.

# Monotone maps

:::::class "thm"
::::vstack
*Definition (monotone).* Let $`P`, $`Q` be preorders. A map $`f : P \to Q` is _monotone_ if $`\forall a, b \in P:\; a \le b \Rightarrow f(a) \le f(b)`.
::::
:::::

:::::class "thm"
::::vstack
*Definition (antitone).* A map $`f : P \to Q` is _antitone_ if $`\forall a, b \in P:\; a \le b \Rightarrow f(b) \le f(a)`.
::::
:::::

*Examples.*

- $`n \mapsto 2n` on $`\mathbb{N}`; every constant map.
- For $`f : X \to Y`, the preimage $`T \mapsto f^{-1}(T)` on $`\mathcal{P}(Y)` and the image $`S \mapsto f(S)` on $`\mathcal{P}(X)`.
- The complement $`S \mapsto X \setminus S` on $`\mathcal{P}(X)` is antitone.

:::::class "thm"
::::vstack
*Lemma.* A composition of two monotone maps is monotone, and so is a composition of two antitone maps.
::::
:::::

# Monotone maps in Lean

`Monotone f` unfolds to `∀ ⦃a b⦄, a ≤ b → f a ≤ f b`, so a proof starts with `intro a b h`. Also {name}`Antitone` and {name}`StrictMono` (`a < b → f a < f b`).

```live -panel -stretch
example : Monotone (fun n : ℕ ↦ n + 1) :=
  fun _ _ h ↦ Nat.add_le_add_right h 1

example {X Y : Type*} (f : X → Y) :
    Monotone (Set.preimage f) := by
  intro s t h
  exact Set.preimage_mono h
```

In the game: world *Orders*, from the level *The identity is monotone* on.

# Fixed points

:::::class "thm"
::::vstack
*Definition (fixed point).* Let $`X` be a set and $`f : X \to X`. An $`a \in X` is a _fixed point_ of $`f` if $`f(a) = a`.
::::
:::::

:::::class "thm"
::::vstack
*Definition (prefixed, postfixed point).* Let $`L` be a preorder and $`f : L \to L`. An $`a \in L` is a _prefixed point_ of $`f` if $`f(a) \le a`, a _postfixed point_ if $`a \le f(a)`.
::::
:::::

# The Knaster–Tarski theorem

:::::class "thm"
::::vstack
*Theorem (Knaster–Tarski).* Let $`L` be a complete lattice and $`f : L \to L` monotone. Then

1. $`\inf \{a \in L : f(a) \le a\}`, the infimum of the prefixed points, is the least fixed point of $`f`;
2. $`\sup \{a \in L : a \le f(a)\}`, the supremum of the postfixed points, is the greatest fixed point of $`f`;
3. the fixed points of $`f` form a complete lattice in the induced order.
::::
:::::

*Notation.* These two fixed points are $`\operatorname{lfp} f` and $`\operatorname{gfp} f`.

*Remark.* Knaster 1928 for $`\mathcal{P}(X)`, Tarski 1955 for complete lattices.

:::class "key"
The theorem needs only completeness of $`L` and monotonicity of $`f`.
:::

# Proof of part 1

:::::class "proof"
::::vstack
*Proof* (part 1). Let $`S = \{x : f(x) \le x\}` (the prefixed points) and $`a = \inf S`.

- Step 1: for $`x \in S`, $`a \le x`, so $`f(a) \le f(x) \le x`. Hence $`f(a)` is a lower bound of $`S`, so $`f(a) \le a`, and $`a \in S`.
- Step 2: by monotonicity $`f(f(a)) \le f(a)`, so $`f(a) \in S`, hence $`a \le f(a)`.
- Step 3: antisymmetry gives $`f(a) = a`.
- Step 4: every fixed point $`y = f(y)` lies in $`S`, so $`a \le y`.

Part 2 is the dual statement.
::::
:::::

# Knaster–Tarski in Mathlib

`α →o α` is the type of monotone maps `α → α` (`OrderHom`): a function bundled with the proof that it is monotone.

::::class "small"
:::table +colHeaders +rowSeps
*
  * least fixed point
  * greatest fixed point
*
  * `OrderHom.lfp f`
  * `OrderHom.gfp f`
*
  * `map_lfp : f (lfp f) = lfp f`
  * `map_gfp : f (gfp f) = gfp f`
*
  * `lfp_le : f a ≤ a → lfp f ≤ a`
  * `le_gfp : a ≤ f a → a ≤ gfp f`
*
  * `le_lfp : (∀ b, f b ≤ b → a ≤ b) → a ≤ lfp f`
  * `gfp_le : (∀ b ≤ f b, b ≤ a) → gfp f ≤ a`
:::
::::

```live -panel -stretch
example {α : Type*} [CompleteLattice α] (f : α →o α) :
    OrderHom.lfp f = sInf {a | f a ≤ a} := rfl
```

In the game this is the rule `lfp_def` (world *Complete Lattices*).

:::class "key"
`lfp_le` is the proof principle: to bound the least fixed point, find a prefixed point.
:::

# A fixed point in ℝ≥0∞

:::::class "thm"
::::vstack
*Proposition.* Every monotone $`f : [0,\infty] \to [0,\infty]` has a fixed point. Continuity is not needed.
::::
:::::

:::::class "proof"
::::vstack
*Proof.* $`[0,\infty]` is a complete lattice, so Knaster–Tarski applies: $`a = \inf\{x : f(x) \le x\}` is a fixed point (the set contains $`\infty`).
::::
:::::

*Non-examples.*
1. On $`[0,\infty)`, $`x \mapsto x + 1` is monotone and has no fixed point: completeness is needed. On $`[0,\infty]` its fixed point is $`\infty`.
2. $`f(x) = 1` for $`x < \tfrac12`, $`f(x) = 0` for $`x \ge \tfrac12` has no fixed point; it is antitone.

*Remark.* Other uses of Knaster–Tarski: semantics of recursive definitions; Schröder–Bernstein (an operator on `Set α`); inductive types (1.3: strictly positive = monotone).

# A fixed point in ℝ≥0∞ in Lean

```live -panel -stretch
example (f : ℝ≥0∞ → ℝ≥0∞) (hf : Monotone f) :
    ∃ x, f x = x :=
  ⟨OrderHom.lfp ⟨f, hf⟩, OrderHom.map_lfp ⟨f, hf⟩⟩

example : (⊤ : ℝ≥0∞) + 1 = ⊤ := by simp

example : ¬ ∃ x : ℝ≥0, x + 1 = x := by
  rintro ⟨x, hx⟩
  have := congrArg (fun y : ℝ≥0 ↦ (y : ℝ)) hx
  push_cast at this
  linarith
```

`⟨f, hf⟩ : ℝ≥0∞ →o ℝ≥0∞` bundles `f` with its monotonicity; `ℝ≥0∞` is a complete lattice, `ℝ≥0` is not.

# Galois connections

:::::class "thm"
::::vstack
*Definition (Galois connection).* Let $`(A, \le)` and $`(B, \le)` be preorders. Maps $`l : A \to B` and $`u : B \to A` form a _Galois connection_, written $`l \dashv u`, with _lower adjoint_ $`l` and _upper adjoint_ $`u`, if

$$`\forall a \in A, \; b \in B:\quad l(a) \le b \iff a \le u(b).`
::::
:::::

*Examples.*

- $`f : X \to Y`: $`f(S) \subseteq T \iff S \subseteq f^{-1}(T)`, so image $`\dashv` preimage.
- $`k \ge 1` on $`\mathbb{N}`: $`n k \le m \iff n \le \lfloor m / k \rfloor`.
- $`\mathbb{R}` and $`\mathbb{Z}`: $`\lceil x \rceil \le n \iff x \le n`.
- $`G` a group, $`\langle S \rangle` the subgroup generated by $`S`: $`\langle S \rangle \le H \iff S \subseteq H`.

# Galois connections in Lean

Mathlib's definition (`Mathlib/Order/GaloisConnection/Defs.lean`):

```
def GaloisConnection [Preorder α] [Preorder β]
    (l : α → β) (u : β → α) : Prop :=
  ∀ a b, l a ≤ b ↔ a ≤ u b
```

```live -panel -stretch
example {α β : Type*} [Preorder α] [Preorder β]
    {l : α → β} {u : β → α} (gc : GaloisConnection l u)
    (a : α) (b : β) (h : a ≤ u b) : l a ≤ b :=
  (gc a b).mpr h
```

# Examples of Galois connections

:::class "gclist"
- image $`\dashv` preimage: `f '' s ⊆ t ↔ s ⊆ f ⁻¹' t`, {name}`Set.image_preimage`.
- preimage $`\dashv` {name}`Set.kernImage`: `f ⁻¹' t ⊆ s ↔ t ⊆ kernImage f s`, {name}`Set.preimage_kernImage`.
- `(· * k) ⊣ (· / k)` on `ℕ`, `0 < k`: `n * k ≤ m ↔ n ≤ m / k`, {name}`Nat.galoisConnection_mul_div`.
- `(· - k) ⊣ (· + k)` on `ℕ`: `m - k ≤ n ↔ m ≤ n + k`, {name}`tsub_le_iff_right`.
- {name}`Int.cast` $`\dashv` {name}`Int.floor`: `(n : ℝ) ≤ x ↔ n ≤ ⌊x⌋`, {name}`Int.gc_coe_floor`.
- {name}`Int.ceil` $`\dashv` {name}`Int.cast`: `⌈x⌉ ≤ n ↔ x ≤ n`, {name}`Int.gc_ceil_coe`.
- `(p ∧ ·) ⊣ (p → ·)` on `Prop`: `(p ∧ q → r) ↔ (q → p → r)`, {name}`gc_inf_himp`.
- {name}`Subgroup.closure` $`\dashv` underlying set: `closure S ≤ H ↔ S ⊆ H`, {name}`Subgroup.gi` (2.5).
:::

*Remarks.* `kernImage f s = {y | ∀ x, f x = y → x ∈ s}`. Preimage and {name}`Int.cast` have adjoints on both sides, so they preserve `⊔` and `⊓`; image preserves only `⊔`.

# A proof with `f ''` and `f ⁻¹'`

```live -panel -stretch
example {α β : Type*} (f : α → β) (s : Set α) :
    f '' (f ⁻¹' (f '' s)) = f '' s := by
  apply le_antisymm
  · rw [Set.image_subset_iff]
  · apply Set.image_mono
    rw [← Set.image_subset_iff]
```

{name}`Set.image_subset_iff` moves `f ''` to the other side as `f ⁻¹'`. Both times `x ⊆ x` is left, and `rw` closes it.

:::class "key"
The proof uses only `l a ≤ b ↔ a ≤ u b` and monotonicity, nothing about sets. So it works for every Galois connection.
:::

# Eight theorems

:::class "mslide"
*Setting.* $`A`, $`B` preorders, $`l : A \to B`, $`u : B \to A` with $`l \dashv u`; further hypotheses in each theorem.
:::

::::class "mid"
:::table +colHeaders +rowSeps
*
  * theorem
  * statement
*
  * 1
  * $`a \le u(l(a))` and $`l(u(b)) \le b`
*
  * 2
  * $`l \dashv u` iff $`l`, $`u` are monotone and 1 holds
*
  * 3
  * $`u(b)` is a greatest element of $`\{a \in A : l(a) \le b\}`
*
  * 4
  * $`l \circ u \circ l = l`, and $`u \circ l` is a closure operator
*
  * 5
  * $`l(a \sqcup a') = l(a) \sqcup l(a')` and $`u(b \sqcap b') = u(b) \sqcap u(b')`
*
  * 6
  * $`u \dashv l` between the dual orders; $`l_2 \circ l_1 \dashv u_1 \circ u_2`
*
  * 7
  * $`l \circ u = \mathrm{id}_B` iff $`u` is injective
*
  * 8
  * if $`l \circ u = \mathrm{id}_B` and $`A` is a complete lattice, then so is $`B`
:::
::::

:::class "key"
Each theorem, proved once, holds for every Galois connection on the list.
:::

# Theorem 1: unit and counit

:::::class "thm"
::::vstack
*Theorem 1 (unit and counit).* Let $`l \dashv u`. Then

1. $`\forall a \in A:\; a \le u(l(a))`,
2. $`\forall b \in B:\; l(u(b)) \le b`.
::::
:::::

:::::class "proof"
::::vstack
*Proof.*

1. Put $`b := l(a)` in the definition. Since $`l(a) \le l(a)` by reflexivity, $`a \le u(l(a))`.
2. Put $`a := u(b)`. Since $`u(b) \le u(b)`, $`l(u(b)) \le b`.
::::
:::::

*Examples.* $`S \subseteq f^{-1}(f(S))`, $`f(f^{-1}(T)) \subseteq T`, $`S \subseteq \langle S \rangle`, $`\lfloor x \rfloor \le x`.

# Theorem 1 in Lean

`gc : GaloisConnection l u` is the hypothesis $`l \dashv u`, and `gc a b : l a ≤ b ↔ a ≤ u b`.

```live -panel -stretch
theorem le_u_l' {α β : Type*} [Preorder α] [Preorder β]
    {l : α → β} {u : β → α} (gc : GaloisConnection l u)
    (a : α) : a ≤ u (l a) :=
  (gc a (l a)).mp le_rfl

theorem l_u_le' {α β : Type*} [Preorder α] [Preorder β]
    {l : α → β} {u : β → α} (gc : GaloisConnection l u)
    (b : β) : l (u b) ≤ b :=
  (gc (u b) b).mpr le_rfl
```

`(gc a (l a)).mp le_rfl`: the definition at $`b := l(a)`, applied to reflexivity.

# Theorem 2: monotone maps

:::::class "thm"
::::vstack
*Theorem 2 (monotone maps).* Let $`l : A \to B` and $`u : B \to A`. Then $`l \dashv u` if and only if

1. $`l` is monotone,
2. $`u` is monotone,
3. $`\forall a \in A:\; a \le u(l(a))`,
4. $`\forall b \in B:\; l(u(b)) \le b`.
::::
:::::

:::::class "proof"
::::vstack
*Proof.* '⇒': 3 and 4 are Theorem 1. For 1 let $`a \le a'`. By Theorem 1, $`a' \le u(l(a'))`, so $`a \le u(l(a'))` by transitivity, i.e. $`l(a) \le l(a')`. For 2 let $`b \le b'`. Then $`l(u(b)) \le b \le b'`, i.e. $`u(b) \le u(b')`.

'⇐': Let $`a \in A` and $`b \in B`. If $`l(a) \le b`, then $`a \le u(l(a)) \le u(b)` by 3 and 2. If $`a \le u(b)`, then $`l(a) \le l(u(b)) \le b` by 1 and 4.
::::
:::::

# Theorem 2 in Lean

```live -panel -stretch
theorem monotone_l' {α β : Type*} [Preorder α] [Preorder β]
    {l : α → β} {u : β → α} (gc : GaloisConnection l u) :
    Monotone l := fun a a' h =>
  (gc a (l a')).mpr (le_trans h (le_u_l' gc a'))

theorem monotone_u' {α β : Type*} [Preorder α] [Preorder β]
    {l : α → β} {u : β → α} (gc : GaloisConnection l u) :
    Monotone u := fun b b' h =>
  (gc (u b) b').mp (le_trans (l_u_le' gc b) h)

example {α β : Type*} [Preorder α] [Preorder β]
    {l : α → β} {u : β → α} (hl : Monotone l)
    (hu : Monotone u) (h₁ : ∀ a, a ≤ u (l a))
    (h₂ : ∀ b, l (u b) ≤ b) : GaloisConnection l u :=
  fun a b => ⟨fun h => le_trans (h₁ a) (hu h),
    fun h => le_trans (hl h) (h₂ b)⟩
```

# Theorem 3: uniqueness

:::::class "thm"
::::vstack
*Theorem 3 (uniqueness).* Let $`l \dashv u` and $`b \in B`.

1. $`u(b)` is a greatest element of $`\{a \in A : l(a) \le b\}`, i.e. $`l(u(b)) \le b` and $`\forall a \in A:\; l(a) \le b \Rightarrow a \le u(b)`.
2. If $`A` is a partial order and also $`l \dashv u'`, then $`u(b) = u'(b)`.

Dually, $`l(a)` is a least element of $`\{b \in B : a \le u(b)\}`, and $`u` determines $`l`.
::::
:::::

:::::class "proof"
::::vstack
*Proof.*

1. The first part is Theorem 1, the second is '⇒' of the definition.
2. By 1 for $`u`, $`l(u(b)) \le b`, so $`u(b) \le u'(b)` by the definition for $`u'`. Likewise $`u'(b) \le u(b)`. Antisymmetry gives $`u(b) = u'(b)`.
::::
:::::

*Examples.* $`\lfloor x \rfloor = \max\{n \in \mathbb{Z} : n \le x\}`, $`\lfloor m / k \rfloor = \max\{n \in \mathbb{N} : n k \le m\}`, $`m \mathbin{\dot{-}} k = \min\{n \in \mathbb{N} : m \le n + k\}`, and $`\langle S \rangle` is the least subgroup containing $`S`.

# Theorem 3 in Lean

```live -panel -stretch
theorem isGreatest_u' {α β : Type*} [Preorder α]
    [Preorder β] {l : α → β} {u : β → α}
    (gc : GaloisConnection l u)
    (b : β) : IsGreatest {a | l a ≤ b} (u b) :=
  ⟨l_u_le' gc b, fun _ h => (gc _ _).mp h⟩

theorem u_unique' {α β : Type*} [PartialOrder α]
    [Preorder β] {l : α → β} {u u' : β → α}
    (gc : GaloisConnection l u)
    (gc' : GaloisConnection l u') (b : β) : u b = u' b :=
  le_antisymm ((gc' _ _).mp (l_u_le' gc b))
    ((gc _ _).mp (l_u_le' gc' b))
```

In Mathlib: {name}`GaloisConnection.u_unique`, {name}`GaloisConnection.l_unique`.

# Closure operators

:::::class "thm"
::::vstack
*Definition (closure operator).* Let $`A` be a preorder. A map $`c : A \to A` is a _closure operator_ if

1. $`c` is monotone,
2. $`\forall a \in A:\; a \le c(a)`,
3. $`\forall a \in A:\; c(c(a)) = c(a)`.
::::
:::::

*Examples.* $`S \mapsto \langle S \rangle` on subsets of a group; $`S \mapsto f^{-1}(f(S))` on subsets of $`X` for $`f : X \to Y`; $`x \mapsto \lceil x \rceil` on $`\mathbb{R}`. Theorem 4 shows that all three come from Galois connections.

# Theorem 4: closure operators

:::::class "thm"
::::vstack
*Theorem 4 (closure operators).* Let $`l \dashv u`, and let $`B` be a partial order. Then

1. $`\forall a \in A:\; l(u(l(a))) = l(a)`,
2. $`u \circ l` is a closure operator on $`A`.
::::
:::::

:::::class "proof"
::::vstack
*Proof.*

1. '≤': Theorem 1.2 for $`b := l(a)`. '≥': $`a \le u(l(a))` by Theorem 1.1, and $`l` is monotone by Theorem 2. Antisymmetry in $`B`.
2. Monotone: composition of monotone maps (Theorem 2). $`a \le u(l(a))`: Theorem 1.1. Idempotent: apply $`u` to both sides of part 1.
::::
:::::

# Theorem 4 in Lean

```live -panel -stretch
theorem l_u_l' {α β : Type*} [Preorder α] [PartialOrder β]
    {l : α → β} {u : β → α} (gc : GaloisConnection l u)
    (a : α) : l (u (l a)) = l a :=
  le_antisymm (l_u_le' gc (l a))
    (monotone_l' gc (le_u_l' gc a))

theorem u_l_idem' {α β : Type*} [Preorder α]
    [PartialOrder β] {l : α → β} {u : β → α}
    (gc : GaloisConnection l u)
    (a : α) : u (l (u (l a))) = u (l a) :=
  congrArg u (l_u_l' gc a)

example {α β : Type*} (f : α → β) (s : Set α) :
    f '' (f ⁻¹' (f '' s)) = f '' s :=
  l_u_l' Set.image_preimage s
```

# Theorem 5: suprema

:::::class "thm"
::::vstack
*Theorem 5 ($`l` preserves suprema).* Let $`l \dashv u`, and let $`A` and $`B` be lattices. Then

1. $`\forall a, a' \in A:\; l(a \sqcup a') = l(a) \sqcup l(a')`,
2. $`\forall b, b' \in B:\; u(b \sqcap b') = u(b) \sqcap u(b')`.

If $`A` and $`B` are complete lattices, then $`l(\sup S) = \sup l(S)` for all $`S \subseteq A`, and dually for $`u` and infima.
::::
:::::

:::::class "proof"
::::vstack
*Proof.*

1. '≥': $`a \le a \sqcup a'` and $`l` is monotone, so $`l(a) \le l(a \sqcup a')`; likewise $`l(a') \le l(a \sqcup a')`. Hence $`l(a) \sqcup l(a') \le l(a \sqcup a')`.
'≤': By the definition this is $`a \sqcup a' \le u(l(a) \sqcup l(a'))`. It suffices to show $`a \le u(l(a) \sqcup l(a'))`, i.e. $`l(a) \le l(a) \sqcup l(a')`, which holds; likewise for $`a'`.
2. This is 1 for the dual orders (Theorem 6.1). The complete case is the same argument with $`\sup`.
::::
:::::

# Theorem 5 in Lean

```live -panel -stretch
theorem l_sup' {α β : Type*} [SemilatticeSup α]
    [SemilatticeSup β] {l : α → β} {u : β → α}
    (gc : GaloisConnection l u) (a a' : α) :
    l (a ⊔ a') = l a ⊔ l a' := by
  apply le_antisymm
  · apply (gc _ _).mpr
    exact sup_le ((gc _ _).mp le_sup_left)
      ((gc _ _).mp le_sup_right)
  · exact sup_le (monotone_l' gc le_sup_left)
      (monotone_l' gc le_sup_right)
```

The proof uses only $`\sqcup`, so {name}`SemilatticeSup` suffices. In Mathlib: {name}`GaloisConnection.l_sup`, {name}`GaloisConnection.u_inf`, {name}`GaloisConnection.l_sSup`.

# Theorem 5, applied

```live -panel -stretch
example (p q r : Prop) :
    (p ∧ (q ∨ r)) = ((p ∧ q) ∨ (p ∧ r)) :=
  l_sup' gc_inf_himp q r

example {G : Type*} [Group G] (s t : Set G) :
    Subgroup.closure (s ∪ t)
      = Subgroup.closure s ⊔ Subgroup.closure t :=
  l_sup' (Subgroup.gi G).gc s t

example (x y : ℝ) : ⌈max x y⌉ = max ⌈x⌉ ⌈y⌉ :=
  l_sup' Int.gc_ceil_coe x y
```

*Examples* (dual statement). `f ⁻¹' (s ∩ t) = f ⁻¹' s ∩ f ⁻¹' t`, `⌊min x y⌋ = min ⌊x⌋ ⌊y⌋`, `(p → q ∧ r) ↔ (p → q) ∧ (p → r)`.

:::class "key"
Distributivity of `∧` over `∨` is Theorem 5 for `(p ∧ ·) ⊣ (p → ·)`.
:::

# Theorem 6: duality and composition

:::::class "thm"
::::vstack
*Definition (dual order).* For a preorder $`A`, $`A^{\mathrm{op}}` is the set $`A` with $`a \le^{\mathrm{op}} a' :\iff a' \le a`.
::::
:::::

:::::class "thm"
::::vstack
*Theorem 6 (duality and composition).*

1. If $`l \dashv u` from $`A` to $`B`, then $`u \dashv l` from $`B^{\mathrm{op}}` to $`A^{\mathrm{op}}`.
2. If $`l_1 \dashv u_1` from $`A` to $`B` and $`l_2 \dashv u_2` from $`B` to $`C`, then $`l_2 \circ l_1 \dashv u_1 \circ u_2` from $`A` to $`C`.
::::
:::::

:::::class "proof"
::::vstack
*Proof.*

1. $`u(b) \le^{\mathrm{op}} a \iff a \le u(b) \iff l(a) \le b \iff b \le^{\mathrm{op}} l(a)`.
2. $`l_2(l_1(a)) \le c \iff l_1(a) \le u_2(c) \iff a \le u_1(u_2(c))`.
::::
:::::

*Examples.* By 1, Theorem 4 gives $`u(l(u(b))) = u(b)` if $`A` is a partial order. By 2, $`g(f(S)) \subseteq T \iff S \subseteq f^{-1}(g^{-1}(T))`.

# Theorem 6 in Lean

```live -panel -stretch
theorem compose' {α β γ : Type*} [Preorder α] [Preorder β]
    [Preorder γ] {l₁ : α → β} {u₁ : β → α} {l₂ : β → γ}
    {u₂ : γ → β} (gc₁ : GaloisConnection l₁ u₁)
    (gc₂ : GaloisConnection l₂ u₂) :
    GaloisConnection (l₂ ∘ l₁) (u₁ ∘ u₂) := fun a c =>
  (gc₂ (l₁ a) c).trans (gc₁ a (u₂ c))

theorem u_l_u' {α β : Type*} [PartialOrder α] [Preorder β]
    {l : α → β} {u : β → α} (gc : GaloisConnection l u)
    (b : β) : u (l (u b)) = u b :=
  l_u_l' gc.dual b
```

$`A^{\mathrm{op}}` is `αᵒᵈ`, and {name}`GaloisConnection.dual` is part 1. `u_l_u'` is Theorem 4 applied to `gc.dual`.

# Galois insertions

:::::class "thm"
::::vstack
*Definition (Galois insertion).* A Galois connection $`l \dashv u` between preorders $`A` and $`B` is a _Galois insertion_ if $`\forall b \in B:\; b \le l(u(b))`.
::::
:::::

*Remark.* Every Galois connection has $`l(u(b)) \le b` (Theorem 1). So for a partial order $`B` the condition says $`\forall b \in B:\; l(u(b)) = b`, the textbook definition.

:::::class "thm"
::::vstack
*Definition (closed element).* An $`a \in A` is _closed_ if $`u(l(a)) = a`.
::::
:::::

:::::class "thm"
::::vstack
*Lemma.* For a Galois insertion into a partial order $`B`, $`u` is injective and maps $`B` bijectively onto the closed elements of $`A`.
::::
:::::

# Examples of Galois insertions

*Examples.*

- Subgroups of $`G` inside $`\mathcal{P}(G)`: $`\langle H \rangle = H` for every subgroup $`H`.
- $`f : X \to Y` surjective: $`f(f^{-1}(T)) = T`, so image $`\dashv` preimage is an insertion.
- $`\lceil n \rceil = n` for $`n \in \mathbb{Z}`, so $`\lceil \cdot \rceil \dashv (\mathbb{Z} \hookrightarrow \mathbb{R})` is an insertion.

In Lean, {name}`GaloisInsertion` is a structure with the fields `gc`, `le_l_u : ∀ b, b ≤ l (u b)` and a function `choice` that only controls definitional equalities.

# Theorem 7: Galois insertions

:::::class "thm"
::::vstack
*Theorem 7 (Galois insertions).* Let $`l \dashv u`, and let $`A` and $`B` be partial orders. Then

$$`(\forall b \in B:\; l(u(b)) = b) \iff u \text{ is injective}.`
::::
:::::

:::::class "proof"
::::vstack
*Proof.*

- '⇒': If $`u(b) = u(b')`, then $`b = l(u(b)) = l(u(b')) = b'`.
- '⇐': Let $`b \in B`. By Theorem 6, $`u(l(u(b))) = u(b)`. Since $`u` is injective, $`l(u(b)) = b`.
::::
:::::

*Remark.* '⇒' uses neither $`l \dashv u` nor the partial orders.

# Theorem 7 in Lean

```live -panel -stretch
theorem u_injective' {α β : Type*} [Preorder α]
    [PartialOrder β] {l : α → β} {u : β → α}
    (h : ∀ b, l (u b) = b) : Function.Injective u :=
  fun b b' e => by rw [← h b, e, h b']

theorem l_u_eq' {α β : Type*} [PartialOrder α]
    [PartialOrder β] {l : α → β} {u : β → α}
    (gc : GaloisConnection l u) (hu : Function.Injective u)
    (b : β) : l (u b) = b :=
  hu (u_l_u' gc b)
```

# Theorem 8: lattices carry over

:::::class "thm"
::::vstack
*Theorem 8 (lattices carry over).* Let $`A` be a complete lattice, $`B` a partial order, and $`l \dashv u` with $`l(u(b)) = b` for all $`b \in B`. Then every $`S \subseteq B` has the least upper bound $`l(\sup u(S))`. In particular, $`B` is a complete lattice.
::::
:::::

:::::class "proof"
::::vstack
*Proof.* Let $`s := \sup u(S)`.

- Upper bound: for $`b \in S`, $`u(b) \le s`, so $`b = l(u(b)) \le l(s)`, since $`l` is monotone.
- Least: let $`c` be an upper bound of $`S`. By the definition, $`l(s) \le c \iff s \le u(c)`. And $`s \le u(c)` holds, since $`u(b) \le u(c)` for all $`b \in S` ($`u` is monotone).
::::
:::::

# Theorem 8 in Lean

```live -panel -stretch
theorem isLUB_l_sSup {α β : Type*} [CompleteLattice α]
    [PartialOrder β] {l : α → β} {u : β → α}
    (gc : GaloisConnection l u) (h : ∀ b, l (u b) = b)
    (S : Set β) : IsLUB S (l (sSup (u '' S))) := by
  refine ⟨fun b hb => ?_, fun c hc => ?_⟩
  · rw [← h b]
    exact monotone_l' gc (le_sSup ⟨b, hb, rfl⟩)
  · refine (gc _ _).mpr (sSup_le ?_)
    rintro _ ⟨b, hb, rfl⟩
    exact monotone_u' gc (hc hb)
```

In Mathlib: {name}`GaloisInsertion.liftCompleteLattice`.

# Generated substructures

Theorem 8 ({name}`GaloisInsertion.liftCompleteLattice`) is how Mathlib makes many substructures a complete lattice:

::::class "small"
:::table +colHeaders +rowSeps
*
  * `α`
  * `β`
  * `l` (generated by)
  * `u`
  * Galois insertion
*
  * `Set A`
  * `Subalgebra R A`
  * `Algebra.adjoin R`
  * carrier
  * `Algebra.gi`
*
  * `Set E`
  * `IntermediateField F E`
  * `IntermediateField.adjoin F`
  * carrier
  * `IntermediateField.gi`
:::
::::

Here `A` is an `R`-algebra and `E` a field extension of `F`; `l : α → β`, `u : β → α`.

Subgroups and submodules have the same Galois insertion ({name}`Subgroup.gi`, {name}`Submodule.gi`), but Mathlib builds their lattice directly from intersections.

:::class "key"
In each, `⊓` is the intersection and `⊔` is generated by the union: `H ⊔ K = closure (H ∪ K)`.
:::

# How general this is

::::class "small"
:::table +colHeaders +rowSeps
*
  * area
  * `α`
  * `β`
  * `l ⊣ u`
  * Theorem 5 gives
*
  * sets
  * `Set X`
  * `Set Y`
  * `f ''` ⊣ `f ⁻¹'`, `f : X → Y`
  * `f '' (s ∪ t) = f '' s ∪ f '' t`
*
  * numbers
  * `ℝ`
  * `ℤ`
  * `Int.ceil` ⊣ `Int.cast`
  * `⌈max x y⌉ = max ⌈x⌉ ⌈y⌉`
*
  * numbers
  * `ℤ`
  * `ℝ`
  * `Int.cast` ⊣ `Int.floor`
  * `⌊min x y⌋ = min ⌊x⌋ ⌊y⌋`
*
  * logic
  * `Prop`
  * `Prop`
  * `(p ∧ ·)` ⊣ `(p → ·)`
  * `p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r)`
*
  * algebra
  * `Set G`
  * `Subgroup G`
  * `Subgroup.closure` ⊣ carrier
  * `closure (s ∪ t) = closure s ⊔ closure t`
:::
::::

Here `l : α → β` and `u : β → α`.

*Remark.* In category theory a Galois connection is an adjunction between two preorders, and Theorems 1 to 6 are special cases of facts about adjoint functors. We do not use categories.

:::class "key"
Find `l` and `u` with `l a ≤ b ↔ a ≤ u b`. Then Theorems 1 to 6 hold without further proof, and 7 and 8 if `l ∘ u = id`.
:::

# Summary: orders

- Orders form a chain of classes: `Preorder`, `PartialOrder`, `Lattice`, `CompleteLattice`; `Set α` is a complete lattice.
- Knaster–Tarski: a monotone map on a complete lattice has least and greatest fixed points, `OrderHom.lfp` and `OrderHom.gfp`.
- Galois connection: `l a ≤ b ↔ a ≤ u b`. From this alone: unit and counit, monotonicity, each map determines the other, `l ∘ u ∘ l = l`, `l` preserves suprema and `u` infima.
- Galois insertion (`l ∘ u = id`): a complete lattice carries over; this is how generated substructures form a lattice.
