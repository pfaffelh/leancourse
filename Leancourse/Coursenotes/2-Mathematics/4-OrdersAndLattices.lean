import VersoManual
import Manual.Meta
import Leancourse.Markup
import Mathlib

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open MyDef

set_option pp.rawOnError true
set_option verso.docstring.allowMissing true

#doc (Manual) "Orders, Lattices, and Complete Lattices" =>
%%%
htmlSplit := .never
tag := "orders-and-lattices"
%%%

Order structures run through all of mathematics: partial orders in set
inclusion, in divisibility of natural numbers and in subgroup relations;
lattices wherever meets and joins exist; complete lattices in fixed-point
theorems and in topology. Mathlib encodes them as a
hierarchy of typeclasses, and the aim here is to say which assumption each
result actually needs.

This chapter is read in one lecture with {ref "sets-and-types"}[chapter 2.3]; its [slides](slides/2-4-orders-lattices/) follow it section by section. Each section first gives the mathematical definitions and examples, then the Lean version. The game [Orders and Algebra](https://lean.mathematik.uni-freiburg.de/ag/) practises the material in its worlds *Orders*, *Lattices*, *Complete Lattices* and *Galois Connections*; the chapter uses the game's names for the rules.

# Notation and naming conventions
%%%
tag := "orders-notation"
%%%

:::table +header
* + Symbol
  + Lean name
  + Reads as
  + Typed as
* + `≤`
  + `LE.le a b`
  + "a less than or equal to b"
  + `\le`
* + `<`
  + `LT.lt a b`
  + "a strictly less than b"
  + `\lt`
* + `⊆`
  + `LE.le s t` (on `Set α`, `⊆` is notation for `≤`)
  + "s is a subset of t"
  + `\sub`
* + `⊔`
  + `Max.max a b`
  + "a join b" / "a sup b"
  + `\sup`
* + `⊓`
  + `Min.min a b`
  + "a meet b" / "a inf b"
  + `\inf`
* + `⊤`
  + `Top.top`
  + "top"
  + `\top`
* + `⊥`
  + `Bot.bot`
  + "bottom"
  + `\bot`
* + `sSup`
  + `sSup s`
  + "supremum of the set s"
  + (ASCII)
* + `sInf`
  + `sInf s`
  + "infimum of the set s"
  + (ASCII)
* + `iSup`
  + `iSup f`
  + "indexed supremum"
  + (ASCII)
* + `iInf`
  + `iInf f`
  + "indexed infimum"
  + (ASCII)
* + `→o`
  + `OrderHom α β`
  + "order homomorphism α to β"
  + `\to o` or `\too`
:::

Naming hints:

- The prefix `s` in `sSup`, `sInf` stands for *set*: it takes a `Set α`.
- The prefix `i` in `iSup`, `iInf` stands for *indexed*: it takes a function.
- The bare operators `⊔` and `⊓` are *binary*; `sSup`, `sInf`, `iSup`, `iInf` are their *set/indexed* counterparts.
- Names read the conclusion left to right, hypotheses after `of`: `le_sup_left` (`a ≤ a ⊔ b`), `sup_le` (`… → a ⊔ b ≤ c`), `le_of_lt` (`a < b → a ≤ b`).

# Partial orders
%%%
tag := "partial-orders"
%%%

*Definition* (preorder). A relation $`\le` on a set $`P` is a
_preorder_ if

1. $`\forall a \in P:\; a \le a` (reflexive),
2. $`\forall a, b, c \in P:\; a \le b \wedge b \le c \Rightarrow a \le c`
   (transitive).

*Definition* (strict order). For a preorder $`\le` on $`P` and
$`a, b \in P`, $`a < b :\Leftrightarrow a \le b \wedge \neg (b \le a)`.

*Definition* (partial order). A preorder $`\le` on $`P` is a _partial
order_ if
$`\forall a, b \in P:\; a \le b \wedge b \le a \Rightarrow a = b`
(antisymmetric).

*Definition* (linear order). A partial order $`\le` on $`P` is _linear_
if $`\forall a, b \in P:\; a \le b \vee b \le a`.

*Remark.* In a partial order, $`a < b \iff a \le b \wedge a \ne b`.
Textbooks often take this as the definition of $`<`; for preorders
the two differ.

*Examples.*

- $`(\mathbb{N}, \le)` and $`(\mathbb{R}, \le)` are linear orders.
- $`(\mathcal{P}(X), \subseteq)` is a partial order. It is not linear if
  $`X` contains two elements $`x \ne y`: neither of $`\{x\}` and
  $`\{y\}` contains the other.
- $`(\mathbb{N}, \mid)` is a partial order. It is not linear:
  $`2 \nmid 3` and $`3 \nmid 2`.
- $`a \preceq b :\Leftrightarrow |a| \le |b|` on $`\mathbb{Z}` is a
  preorder. It is not antisymmetric: $`-1 \preceq 1` and
  $`1 \preceq -1`, but $`1 \ne -1`.

*Definition* (covering, Hasse diagram). Let $`\le` be a preorder on
$`P`. An element $`b` _covers_ $`a`, written $`a \lessdot b`, if
$`a < b \wedge \forall c \in P:\; a < c \Rightarrow \neg (c < b)`. The
_Hasse diagram_ of $`P` has an arrow $`a \to b` for each pair with
$`a \lessdot b`.

*Remark.* In a finite partial order, $`a \le b` holds iff a path of
arrows leads from $`a` to $`b`. In a preorder, equivalent elements
($`a \preceq b` and $`b \preceq a`) are drawn in one box.

:::figure "Hasse diagrams of a preorder, a partial order and a linear order. Left: |a| ≤ |b| on the integers from −2 to 2; equivalent elements share a box. Middle: inclusion on the subsets of 0, 1, 2, a cube; the blue arrows form a cycle, so the diagram is not a tree. Right: ≤ on ℕ, a chain. From left to right, each order satisfies one more law: antisymmetry, then totality."
![Hasse diagram of the preorder |a| ≤ |b| on the integers from -2 to 2: boxes 0, then -1 and 1, then -2 and 2, with arrows upwards](/static/figures/hasse_preorder.png) ![Hasse diagram of the subsets of 0, 1, 2 under inclusion, drawn as a cube from the empty set to the full set](/static/figures/hasse_partial.png) ![Hasse diagram of the natural numbers, a chain 0, 1, 2, 3 with arrows upwards](/static/figures/hasse_linear.png)
:::

*In Lean.* The three notions are typeclasses, and each extends the
previous one ({ref "algebraic-hierarchy"}[chapter 1.7]): every partial
order is a preorder, every linear order a partial order.

:::table +header
* + Class
  + Adds
  + Lemma
* + `Preorder α`
  + reflexive, transitive
  + `le_refl : a ≤ a`, `le_trans : a ≤ b → b ≤ c → a ≤ c`
* + `PartialOrder α`
  + antisymmetric
  + `le_antisymm : a ≤ b → b ≤ a → a = b`
* + `LinearOrder α`
  + total
  + `le_total : a ≤ b ∨ b ≤ a`
:::

The world *Orders* of the game has exactly `le_refl`, `le_trans` and
`le_antisymm` as rules. The types `ℕ`, `ℤ`, `ℚ` and `ℝ` carry linear
orders. On `ℕ`, Mathlib's `≤` is the usual order, not divisibility.
Divisibility has its own lemmas, such as `Nat.dvd_antisymm`.

```lean
-- Lean already knows that ℕ is linearly ordered:
#check (inferInstance : LinearOrder ℕ)

-- Every linear order is a partial order:
#check (inferInstance : PartialOrder ℕ)

-- A simple proof using transitivity
example (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    a ≤ c :=
  le_trans hab hbc

-- Antisymmetry
example (a b : ℕ) (hab : a ≤ b) (hba : b ≤ a) :
    a = b :=
  le_antisymm hab hba

-- Antisymmetry of divisibility
example (a b : ℕ) (hab : a ∣ b) (hba : b ∣ a) : a = b :=
  Nat.dvd_antisymm hab hba
```

The strict order `<` is a separate field of `Preorder`, together with
the law `lt_iff_le_not_ge : a < b ↔ a ≤ b ∧ ¬ b ≤ a`, the definition
of a strict order above.

*Lemma* (`lt_iff_le_and_ne`). In a partial order,
`a < b ↔ a ≤ b ∧ a ≠ b`.

```lean
example (a b : ℕ) (h : a < b) : a ≤ b :=
  le_of_lt h

example (a b : ℕ) (h : a < b) : a ≠ b :=
  ne_of_lt h
```

# The power set as a partial order
%%%
tag := "powerset-order"
%%%

*Example.* For any type `α`, the type {ref "foundations-sets"}[`Set α`] carries a partial order given by set
inclusion `⊆`; `A ≤ B` and `A ⊆ B` are the same proposition. The order
is not linear in general: `{0}` and `{1}` are incomparable.

```lean
example (A B C : Set ℕ) (hAB : A ⊆ B) (hBC : B ⊆ C) :
    A ⊆ C :=
  Set.Subset.trans hAB hBC

example (A B : Set ℕ) (hAB : A ⊆ B) (hBA : B ⊆ A) : A = B :=
  Set.Subset.antisymm hAB hBA

example (A B : Set ℕ) : (A ≤ B) = (A ⊆ B) := rfl
```

# Lattices
%%%
tag := "lattices"
%%%

*Definition* (join-semilattice). A partial order $`(P, \le)` with a map
$`\sqcup : P \times P \to P` is a _join-semilattice_ if for all
$`a, b, c \in P`:

$$`a \le a \sqcup b, \qquad b \le a \sqcup b, \qquad a \le c \wedge b \le c \Rightarrow a \sqcup b \le c.`

*Definition* (meet-semilattice). A partial order $`(P, \le)` with a map
$`\sqcap : P \times P \to P` is a _meet-semilattice_ if for all
$`a, b, c \in P`:

$$`a \sqcap b \le a, \qquad a \sqcap b \le b, \qquad c \le a \wedge c \le b \Rightarrow c \le a \sqcap b.`

*Definition* (lattice). A partial order with maps $`\sqcup` and
$`\sqcap` is a _lattice_ if it is a join-semilattice and a
meet-semilattice.

*Remark.* The axioms say that $`a \sqcup b` (the _join_ or
_supremum_) is the least upper bound of $`a` and $`b`, and
$`a \sqcap b` (the _meet_ or _infimum_) their greatest lower bound.
Equivalently, for all $`a, b, c \in P`:

$$`a \sqcup b \le c \iff a \le c \wedge b \le c, \qquad c \le a \sqcap b \iff c \le a \wedge c \le b.`

By antisymmetry least upper and greatest lower bounds are unique. So
the textbook definition, a partial order in which any two elements
have a least upper bound and a greatest lower bound, describes the
same structures; Mathlib stores $`\sqcup` and $`\sqcap` as data so that
they can be given by a formula, such as $`\cup` and $`\cap` for sets.

*Examples.*

:::table +header
* + Order
  + $`a \sqcup b`
  + $`a \sqcap b`
* + $`(\mathbb{N}, \le)`
  + $`\max(a, b)`
  + $`\min(a, b)`
* + $`(\mathcal{P}(X), \subseteq)`
  + $`a \cup b`
  + $`a \cap b`
* + $`(\mathbb{N}, \mid)`
  + $`\operatorname{lcm}(a, b)`
  + $`\gcd(a, b)`
:::

*Remark.* In the last row the two equivalences of the remark above say:
a number is a common multiple of $`a` and $`b` iff it is a multiple of
$`\operatorname{lcm}(a, b)`, and a common divisor iff it divides
$`\gcd(a, b)`.

*In Lean.* The class is `Lattice α`, with `⊔` (typed `\sup`) and `⊓`
(typed `\inf`); it extends `SemilatticeSup α` and `SemilatticeInf α`.
Its six fields are the six axioms of the definition, and they are the
rules of the world *Lattices* of the game.

:::table +header
* + Join
  + Meet
* + `le_sup_left : a ≤ a ⊔ b`
  + `inf_le_left : a ⊓ b ≤ a`
* + `le_sup_right : b ≤ a ⊔ b`
  + `inf_le_right : a ⊓ b ≤ b`
* + `sup_le : a ≤ c → b ≤ c → a ⊔ b ≤ c`
  + `le_inf : a ≤ b → a ≤ c → a ≤ b ⊓ c`
:::

In `Set α` the join is `∪` and the meet is `∩`, by definition.

```lean
-- Sets form a lattice with ∪ as ⊔ and ∩ as ⊓
example (A B : Set ℕ) : A ⊔ B = A ∪ B := rfl

example (A B : Set ℕ) : A ⊆ A ∪ B :=
  Set.subset_union_left

example (A B C : Set ℕ) (hA : C ⊆ A) (hB : C ⊆ B) :
    C ⊆ A ∩ B :=
  Set.subset_inter hA hB

-- In a general lattice:
example {α : Type*} [Lattice α] (a b c : α)
    (ha : a ≤ c) (hb : b ≤ c) :
    a ⊔ b ≤ c :=
  sup_le ha hb

example {α : Type*} [Lattice α] (a b : α) : a ⊓ b ≤ a :=
  inf_le_left
```

## Proofs in a lattice
%%%
tag := "lattice-proofs"
number := false
%%%

A proof that uses only the six rules holds in every lattice.

*Lemma* (absorption). In every lattice,
$`\forall a, b:\; a \sqcap (a \sqcup b) = a`.

*Proof.* By antisymmetry it suffices to show both inequalities. The
inequality $`a \sqcap (a \sqcup b) \le a` is `inf_le_left`. For the
other one, `le_inf` reduces $`a \le a \sqcap (a \sqcup b)` to
$`a \le a` and $`a \le a \sqcup b`.

```lean
example {α : Type*} (s t : Set α) :
    s ∩ (s ∪ t) = s :=
  le_antisymm inf_le_left (le_inf le_rfl le_sup_left)

example {α : Type*} [Lattice α] (a b : α) :
    a ⊓ (a ⊔ b) = a :=
  le_antisymm inf_le_left (le_inf le_rfl le_sup_left)
```

The two proofs are the same term, once in `Set α` and once in an
arbitrary lattice.

# Complete lattices
%%%
tag := "complete-lattices"
%%%

*Definition* (complete lattice). A lattice $`(L, \le, \sqcup, \sqcap)`
with maps $`\sup, \inf : \mathcal{P}(L) \to L` and elements
$`\top, \bot \in L` is a _complete lattice_ if for all
$`S \subseteq L` and $`a, c \in L`:

$$`\begin{gathered} \forall s \in S:\; s \le \sup S, \qquad (\forall s \in S:\; s \le c) \Rightarrow \sup S \le c, \\ \forall s \in S:\; \inf S \le s, \qquad (\forall s \in S:\; c \le s) \Rightarrow c \le \inf S, \\ \bot \le a \le \top. \end{gathered}`

*Remark.* The axioms say that $`\sup S` is the least upper bound of
$`S` and $`\inf S` the greatest lower bound. The textbook definition
is a partial order in which every subset has a least upper bound (then
every subset also has a greatest lower bound, the supremum of its lower
bounds). From it one gets $`\bot = \sup \emptyset`, $`\top = \sup L`,
$`a \sqcup b = \sup \{a, b\}` and $`a \sqcap b = \inf \{a, b\}`;
Mathlib stores them as fields so that they can be given directly (for
sets: $`\emptyset`, the whole type, $`\cup`, $`\cap`).

*Examples.*

- $`(\mathcal{P}(X), \subseteq)` with $`\sup S = \bigcup S` and
  $`\inf S = \bigcap S`.
- The unit interval $`[0, 1]` with $`\le`. Every subset is bounded, so
  it has a supremum in $`\mathbb{R}`, which lies in $`[0, 1]`; the
  empty set has supremum $`0` and infimum $`1`.
- $`\mathbb{N} \cup \{\infty\}` with $`\le`. An unbounded set has
  supremum $`\infty`.

*Non-examples.* $`(\mathbb{N}, \le)` is a lattice but not complete:
$`\mathbb{N}` itself has no upper bound. $`(\mathbb{Q}, \le)` is not
complete: $`\{x : x^2 < 2\}` is bounded but has no supremum in
$`\mathbb{Q}`.

*In Lean.* The class is `CompleteLattice α`; it extends `Lattice α`.
The operations are:
- `sSup S` : the supremum of a set `S : Set α`
- `sInf S` : the infimum of a set `S : Set α`
- `⊤` (`\top`) : the greatest element (`sSup_univ : sSup Set.univ = ⊤`)
- `⊥` (`\bot`) : the least element (`sInf_univ : sInf Set.univ = ⊥`)
- `iSup` and `iInf` for indexed suprema and infima.

Six rules, the axioms of the definition above, describe them. They are
the rules of the world *Complete Lattices* of the game.

:::table +header
* + Supremum
  + Infimum
* + `le_sSup : a ∈ s → a ≤ sSup s`
  + `sInf_le : a ∈ s → sInf s ≤ a`
* + `sSup_le : (∀ b ∈ s, b ≤ a) → sSup s ≤ a`
  + `le_sInf : (∀ b ∈ s, a ≤ b) → a ≤ sInf s`
* + `bot_le : ⊥ ≤ a`
  + `le_top : a ≤ ⊤`
:::

```lean
-- Set α is a complete lattice
#check (inferInstance : CompleteLattice (Set ℕ))

-- So are ℕ ∪ {∞} and the unit interval
#check (inferInstance : CompleteLattice ℕ∞)
#check (inferInstance :
  CompleteLattice (Set.Icc (0 : ℝ) 1))

-- sSup of a family of sets is their union,
-- sInf their intersection
example (S : Set (Set ℕ)) : sSup S = ⋃₀ S :=
  rfl
example (S : Set (Set ℕ)) : sInf S = ⋂₀ S :=
  rfl

-- Every element of the family is below the sSup
example {α : Type*} [CompleteLattice α] (s : Set α)
    (a : α) (ha : a ∈ s) :
    a ≤ sSup s :=
  le_sSup ha
```

# Monotone and antitone functions
%%%
tag := "monotone-antitone"
%%%

*Definition* (monotone). Let $`P` and $`Q` be preorders. A map
$`f : P \to Q` is _monotone_ if
$`\forall a, b \in P:\; a \le b \Rightarrow f(a) \le f(b)`.

*Definition* (antitone). Let $`P` and $`Q` be preorders. A map
$`f : P \to Q` is _antitone_ if
$`\forall a, b \in P:\; a \le b \Rightarrow f(b) \le f(a)`.

*Examples.*

- $`n \mapsto 2n` on $`\mathbb{N}` is monotone. A constant map is
  monotone and antitone.
- For $`f : X \to Y`, the preimage $`T \mapsto f^{-1}(T)` on
  $`\mathcal{P}(Y)` and the image $`S \mapsto f(S)` on
  $`\mathcal{P}(X)` are monotone.
- The complement $`S \mapsto X \setminus S` on $`\mathcal{P}(X)` is
  antitone.

*Lemma* (compositions). If $`f` and $`g` are both monotone or both
antitone, then $`g \circ f` is monotone. If one is monotone and the
other antitone, $`g \circ f` is antitone.

*Proof* (both antitone). If $`a \le b`, then $`f(b) \le f(a)`, hence
$`g(f(a)) \le g(f(b))`. The other cases are analogous.

*In Lean.* `Monotone f` unfolds to `∀ ⦃a b⦄, a ≤ b → f a ≤ f b`, so a
proof starts with `intro a b h`. Likewise there are `Antitone f` and
`StrictMono f` (`a < b → f a < f b`). The rules for compositions are
`Monotone.comp`, `Antitone.comp` and `Monotone.comp_antitone`. The
world *Orders* of the game treats monotone maps from the level *The
identity is monotone* on.

```lean
example : Monotone (fun n : ℕ ↦ n + 1) :=
  fun _ _ h ↦ Nat.add_le_add_right h 1

-- A constant function is both monotone and antitone
example {α β : Type*} [Preorder α] [Preorder β] (c : β) :
    Monotone (fun _ : α ↦ c) :=
  fun _ _ _ ↦ le_refl c

example {X Y : Type*} (f : X → Y) :
    Monotone (Set.preimage f) := by
  intro s t h
  exact Set.preimage_mono h

example {X : Type*} : Antitone (fun s : Set X ↦ sᶜ) :=
  fun _ _ h ↦ Set.compl_subset_compl.mpr h

-- Two antitone maps compose to a monotone map
example {X : Type*} :
    Monotone (fun s : Set X ↦ sᶜᶜ) :=
  Antitone.comp (fun _ _ h ↦ Set.compl_subset_compl.mpr h)
    (fun _ _ h ↦ Set.compl_subset_compl.mpr h)
```

# The Knaster-Tarski fixed point theorem
%%%
tag := "fixed-points"
%%%

Knaster and Tarski proved the following theorem in 1928 for the
lattice of subsets of a set; Tarski stated it for all complete lattices
in 1955. It is used in logic, denotational semantics and set theory
(e.g. for the Schröder-Bernstein theorem).

*Definition* (fixed point). Let $`X` be a set and $`f : X \to X`. An
$`a \in X` is a _fixed point_ of $`f` if $`f(a) = a`.

*Definition* (prefixed, postfixed point). Let $`L` be a preorder and
$`f : L \to L`. An $`a \in L` is a _prefixed point_ of $`f` if
$`f(a) \le a`, and a _postfixed point_ if $`a \le f(a)`.

*Definition* (lfp, gfp). Let $`L` be a complete lattice and
$`f : L \to L` monotone. Then

$$`\operatorname{lfp} f := \inf \{a \in L : f(a) \le a\}, \qquad \operatorname{gfp} f := \sup \{a \in L : a \le f(a)\}.`

*Theorem* (Knaster-Tarski). Let $`L` be a complete lattice and
$`f : L \to L` monotone. Then:

1. $`\operatorname{lfp} f` is the least fixed point of $`f`;
2. $`\operatorname{gfp} f` is the greatest fixed point of $`f`;
3. the fixed points of $`f` form a complete lattice in the induced
   order.

*Remark.* The theorem needs only completeness of $`L` and monotonicity
of $`f`.

*Proof* (part 1). Let $`S = \{x : f(x) \le x\}` be the set of prefixed
points and $`a = \inf S`.

- Step 1 ($`a \in S`): for $`x \in S` we have $`a \le x`, so
  $`f(a) \le f(x) \le x`. Hence $`f(a)` is a lower bound of $`S`, so
  $`f(a) \le a`.
- Step 2 ($`f(a) \in S`): by monotonicity, $`f(f(a)) \le f(a)`. Hence
  $`a \le f(a)`.
- Step 3: antisymmetry gives $`f(a) = a`.
- Step 4 (least): every fixed point $`y = f(y)` lies in $`S`, so
  $`a \le y`.

Part 2 is the dual statement. We do not prove part 3.

*In Lean.* The type `α →o α` consists of the monotone maps `α → α`
(`OrderHom`): a function bundled with the proof that it is monotone.
The least fixed point is `OrderHom.lfp` and the greatest is
`OrderHom.gfp`.

:::table +header
* + Least fixed point
  + Greatest fixed point
* + `OrderHom.lfp f`
  + `OrderHom.gfp f`
* + `map_lfp : f (lfp f) = lfp f`
  + `map_gfp : f (gfp f) = gfp f`
* + `lfp_le : f a ≤ a → lfp f ≤ a`
  + `le_gfp : a ≤ f a → a ≤ gfp f`
* + `le_lfp : (∀ b, f b ≤ b → a ≤ b) → a ≤ lfp f`
  + `gfp_le : (∀ b ≤ f b, b ≤ a) → gfp f ≤ a`
:::

The lemma `lfp_le` is the proof principle for least fixed points: to
show `lfp f ≤ a`, it suffices that `a` is a prefixed point.
`OrderHom.lfp f` is defined by the formula of the definition (lfp, gfp), so the following
equation holds by `rfl`. In the game it is the rule `lfp_def` (world
*Complete Lattices*).

```lean
example {α : Type*} [CompleteLattice α] (f : α →o α) :
    OrderHom.lfp f = sInf {a | f a ≤ a} := rfl
```

The least fixed point and its main lemmas in Mathlib:

{docstring OrderHom.lfp}

{docstring OrderHom.map_lfp}

{docstring OrderHom.lfp_le}

Dually, the greatest fixed point:

{docstring OrderHom.gfp}

{docstring OrderHom.map_gfp}

{docstring OrderHom.le_gfp}

The anonymous constructor `⟨f, h⟩` builds an element of `α →o α` from a function `f` and a
proof `h` that it is monotone.  In the following example, `bot_le`
says `⊥ ≤ a`, and in `Set X` the bottom element `⊥` is `∅`:

```lean
-- The lfp of the constant ∅ map on Set X is ∅:
example {X : Type*} :
    OrderHom.lfp
      ⟨(fun _ : Set X ↦ (∅ : Set X)),
        fun _ _ _ ↦ le_refl _⟩
      = ∅ := by
  apply le_antisymm
  · exact OrderHom.lfp_le _ (le_refl _)
  · exact bot_le
```

*Remark* (applications).

- *Recursive definitions.*  The semantics of recursion in programming
  languages is given by least fixed points of monotone functionals on
  a domain of partial functions.
- *The Schröder-Bernstein theorem.*  Given injections `f : α → β` and
  `g : β → α`, one constructs a bijection by taking the least fixed
  point of a certain monotone operator on `Set α`.
- *Inductively defined sets.*  Many sets in mathematics (the natural
  numbers, syntactic terms, the accessible part `Acc r` of a relation,
  {ref "wf-acc"}[chapter 2.2]) are defined as least fixed points of
  monotone operators.  An inductive type is such a fixed point; strict
  positivity makes the operator monotone
  ({ref "positivity-sufficient"}[chapter 1.3]).

# Galois connections
%%%
tag := "galois-connections"
%%%

For `f : α → β` we have `f '' s ⊆ t ↔ s ⊆ f ⁻¹' t`
({ref "image-preimage"}[chapter 2.3]). The same pattern relates the
subgroup generated by a set and the set of elements of a subgroup
({ref "algebraic-hierarchy-mathlib"}[chapter 2.5]), and many more pairs
in Mathlib. It has a name.

*Definition* (Galois connection). Let $`(A, \le)` and $`(B, \le)` be
preorders. Maps $`l : A \to B` and $`u : B \to A` form a _Galois
connection_, written $`l \dashv u`, with _lower adjoint_ $`l` and
_upper adjoint_ $`u`, if

$$`\forall a \in A, \; b \in B:\quad l(a) \le b \iff a \le u(b).`

*Examples.*

- For $`f : X \to Y`: $`f(S) \subseteq T \iff S \subseteq f^{-1}(T)`,
  so image $`\dashv` preimage.
- For $`k \ge 1` on $`\mathbb{N}`:
  $`n k \le m \iff n \le \lfloor m / k \rfloor`, so multiplication by
  $`k` $`\dashv` division by $`k` with rounding down.
- Between $`\mathbb{R}` and $`\mathbb{Z}`:
  $`\lceil x \rceil \le n \iff x \le n`, so the ceiling $`\dashv` the
  inclusion $`\mathbb{Z} \hookrightarrow \mathbb{R}`.
- For a group $`G`, with $`\langle S \rangle` the subgroup generated by
  $`S \subseteq G`: $`\langle S \rangle \le H \iff S \subseteq H` for
  every subgroup $`H`. So generating $`\dashv` taking the underlying
  set.

*In Lean.* `GaloisConnection` is a definition. In Mathlib
(`Mathlib/Order/GaloisConnection/Defs.lean`) it reads

```
def GaloisConnection [Preorder α] [Preorder β]
    (l : α → β) (u : β → α) : Prop :=
  ∀ a b, l a ≤ b ↔ a ≤ u b
```

So `GaloisConnection l u` is the formula above and has type `Prop`. It
has no fields (unlike `GaloisInsertion`, a structure), and `Iff.rfl`
unfolds it; in the game this is the rule `gc_def` (world *Galois
Connections*). For `gc : GaloisConnection l u`, the term `gc a b` is a
proof of `l a ≤ b ↔ a ≤ u b`, and `(gc a b).mp`, `(gc a b).mpr` are its
two directions.

{docstring GaloisConnection}

```lean
example {α β : Type*} [Preorder α] [Preorder β]
    (l : α → β) (u : β → α) : GaloisConnection l u ↔
      ∀ a b, l a ≤ b ↔ a ≤ u b :=
  Iff.rfl

example {α β : Type*} [Preorder α] [Preorder β]
    {l : α → β} {u : β → α} (gc : GaloisConnection l u)
    (a : α) (b : β) (h : a ≤ u b) : l a ≤ b :=
  (gc a b).mpr h
```

*Examples.* For image and preimage the connection is
`Set.image_subset_iff` at every pair of sets. Truncated subtraction on `ℕ` is a lower adjoint of
addition (more examples in the table at the end of this section):

```lean
example {α β : Type*} (f : α → β) :
    GaloisConnection (Set.image f) (Set.preimage f) :=
  fun _ _ => Set.image_subset_iff

example (k : ℕ) : GaloisConnection (· - k) (· + k) :=
  fun _ _ => tsub_le_iff_right
```

In a proof, the connection moves `f ''` to the other side of `⊆`,
where it becomes `f ⁻¹'`.

*Example.* For `f : α → β` and `s : Set α`,
`f '' (f ⁻¹' (f '' s)) = f '' s`, that is, `l (u (l a)) = l a` for
image and preimage.

*Proof.* In both directions `Set.image_subset_iff` leaves `x ⊆ x`,
which `rw` closes.

```lean
example {α β : Type*} (f : α → β) (s : Set α) :
    f '' (f ⁻¹' (f '' s)) = f '' s := by
  apply le_antisymm
  · rw [Set.image_subset_iff]
  · apply Set.image_mono
    rw [← Set.image_subset_iff]
```

The proof uses only `l a ≤ b ↔ a ≤ u b` and monotonicity, nothing
about sets. The following eight theorems therefore hold for every
Galois connection between preorders, in particular for every row of
the table at the end of this section.

*Notation.* `l ⊣ u` stands for `GaloisConnection l u`.

## The theorems
%%%
number := false
%%%

:::table +header
* + Theorem
  + Statement
* + 1
  + `a ≤ u (l a)` and `l (u b) ≤ b`
* + 2
  + `l ⊣ u` iff `l`, `u` are monotone and 1 holds
* + 3
  + `u b` is the greatest `a` with `l a ≤ b`
* + 4
  + `l ∘ u ∘ l = l`; `u ∘ l` is a closure operator
* + 5
  + `l` preserves suprema, `u` infima
* + 6
  + duality and composition
* + 7
  + `l ∘ u = id` iff `u` is injective (Galois insertion)
* + 8
  + along a Galois insertion, a complete lattice carries over
:::

*Theorem 1* (unit and counit). If `l ⊣ u`, then `∀ a, a ≤ u (l a)`
and `∀ b, l (u b) ≤ b`.

*Proof.* Put `b := l a`, resp. `a := u b`, in the definition, and use
`le_rfl`.

```lean
theorem le_u_l' {α β : Type*} [Preorder α] [Preorder β]
    {l : α → β} {u : β → α} (gc : GaloisConnection l u)
    (a : α) : a ≤ u (l a) :=
  (gc a (l a)).mp le_rfl

theorem l_u_le' {α β : Type*} [Preorder α] [Preorder β]
    {l : α → β} {u : β → α} (gc : GaloisConnection l u)
    (b : β) : l (u b) ≤ b :=
  (gc (u b) b).mpr le_rfl
```

*Examples.* `s ⊆ f ⁻¹' (f '' s)`, `f '' (f ⁻¹' t) ⊆ t`,
`k ⊆ closure k`, `(⌊x⌋ : ℝ) ≤ x`.

*Theorem 2* (monotone maps). `l ⊣ u` holds iff `l` and `u` are
monotone, `a ≤ u (l a)` and `l (u b) ≤ b` for all `a`, `b`.

*Proof.* '⇒': for `a ≤ a'` Theorem 1 gives `a ≤ u (l a')`, and the
connection turns this into `l a ≤ l a'`; `u` dually. '⇐': second
`example`.

```lean
theorem monotone_l' {α β : Type*} [Preorder α] [Preorder β]
    {l : α → β} {u : β → α} (gc : GaloisConnection l u) :
    Monotone l := fun a a' h =>
  (gc a (l a')).mpr (le_trans h (le_u_l' gc a'))

example {α β : Type*} [Preorder α] [Preorder β]
    {l : α → β} {u : β → α} (hl : Monotone l)
    (hu : Monotone u) (h₁ : ∀ a, a ≤ u (l a))
    (h₂ : ∀ b, l (u b) ≤ b) : GaloisConnection l u :=
  fun a b => ⟨fun h => le_trans (h₁ a) (hu h),
    fun h => le_trans (hl h) (h₂ b)⟩
```

*Theorem 3* (uniqueness). `u b` is the greatest `a` with `l a ≤ b`;
dually, `l a` is the least `b` with `a ≤ u b`. So `l` determines `u`
(`GaloisConnection.u_unique`) and vice versa.

*Proof.* `l (u b) ≤ b` is Theorem 1, so `u b` lies in the set. If
`l a ≤ b`, the connection gives `a ≤ u b`.

```lean
theorem isGreatest_u' {α β : Type*} [Preorder α]
    [Preorder β] {l : α → β} {u : β → α}
    (gc : GaloisConnection l u)
    (b : β) : IsGreatest {a | l a ≤ b} (u b) :=
  ⟨l_u_le' gc b, fun _ h => (gc _ _).mp h⟩
```

*Examples.* This is how adjoints are specified in practice: `⌊x⌋` is the
greatest `n : ℤ` with `(n : ℝ) ≤ x`, `m / k` the greatest `n` with
`n * k ≤ m`, `m - k` on `ℕ` the least `n` with `m ≤ n + k`, and
`closure k` the least subgroup containing `k`.

*Definition* (closure operator). Let $`A` be a preorder. A map
$`c : A \to A` is a _closure operator_ if $`c` is monotone,
$`\forall a \in A:\; a \le c(a)` and
$`\forall a \in A:\; c(c(a)) = c(a)`.

*Theorem 4* (closure operator). If `β` is a partial order, then
`l (u (l a)) = l a`; dually `u (l (u b)) = u b` if `α` is one. Hence,
if `α` is a partial order, `u ∘ l` is a closure operator
(`GaloisConnection.closureOperator`).

*Proof.* `≤` is Theorem 1 at `l a`; `≥` is Theorem 1 at `a` followed
by the monotone map `l` (Theorem 2). For the closure operator: `u ∘ l`
is monotone (Theorem 2), `a ≤ u (l a)` is Theorem 1, and idempotence is
`u (l (u b)) = u b` at `b := l a`.

```lean
theorem l_u_l' {α β : Type*} [Preorder α] [PartialOrder β]
    {l : α → β} {u : β → α} (gc : GaloisConnection l u)
    (a : α) : l (u (l a)) = l a :=
  le_antisymm (l_u_le' gc (l a))
    (monotone_l' gc (le_u_l' gc a))

example {α β : Type*} (f : α → β) (s : Set α) :
    f '' (f ⁻¹' (f '' s)) = f '' s :=
  l_u_l' Set.image_preimage s
```

*Examples.* Closure operators of this form: `s ↦ f ⁻¹' (f '' s)`,
`k ↦ closure k`, `x ↦ (⌈x⌉ : ℝ)`.

*Theorem 5* (suprema and infima). In lattices,
`l (a ⊔ a') = l a ⊔ l a'` and dually `u (b ⊓ b') = u b ⊓ u b'`. In
complete lattices, `l (sSup s) = ⨆ a ∈ s, l a`
(`GaloisConnection.l_sSup`) and dually for `u` and `sInf`.

*Proof* (for `⊔`). `≤`: by the connection it suffices that
`a ⊔ a' ≤ u (l a ⊔ l a')`, and both `a` and `a'` are below it, again by
the connection. `≥`: `l` is monotone (Theorem 2).

```lean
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

*Examples.* Theorem 5 gives identities in very different areas without further
proof. Distributivity of `∧` over `∨` is Theorem 5 for
`(p ∧ ·) ⊣ (p → ·)`:

```lean
example (p q r : Prop) :
    (p ∧ (q ∨ r)) = ((p ∧ q) ∨ (p ∧ r)) :=
  l_sup' gc_inf_himp q r

example {α β : Type*} (f : α → β) (s t : Set α) :
    f '' (s ∪ t) = f '' s ∪ f '' t :=
  l_sup' Set.image_preimage s t

example {G : Type*} [Group G] (s t : Set G) :
    Subgroup.closure (s ∪ t)
      = Subgroup.closure s ⊔ Subgroup.closure t :=
  l_sup' (Subgroup.gi G).gc s t

example (x y : ℝ) : ⌈max x y⌉ = max ⌈x⌉ ⌈y⌉ :=
  l_sup' Int.gc_ceil_coe x y
```

*Examples* (dual statement). `f ⁻¹' (s ∩ t) = f ⁻¹' s ∩ f ⁻¹' t`,
`⌊min x y⌋ = min ⌊x⌋ ⌊y⌋` and
`(p → q ∧ r) ↔ (p → q) ∧ (p → r)`.

*Remark.* The image does not preserve intersections: `f ''` is a lower
adjoint, so Theorem 5 gives suprema only.

*Theorem 6* (duality and composition).

1. If `l ⊣ u`, then `u ⊣ l` between the order duals `βᵒᵈ` and `αᵒᵈ`
   (`GaloisConnection.dual`). So every theorem about `l` has a dual
   one about `u`.
2. If `l₁ ⊣ u₁` and `l₂ ⊣ u₂`, then `l₂ ∘ l₁ ⊣ u₁ ∘ u₂`
   (`GaloisConnection.compose`).

*Proof.* 1: the order on `αᵒᵈ` and `βᵒᵈ` is reversed, so the defining
equivalence for `u ⊣ l` is the one for `l ⊣ u` read backwards. 2: chain
the two equivalences, `l₂ (l₁ a) ≤ c ↔ l₁ a ≤ u₂ c ↔ a ≤ u₁ (u₂ c)`.

```lean
theorem compose' {α β γ : Type*} [Preorder α] [Preorder β]
    [Preorder γ] {l₁ : α → β} {u₁ : β → α} {l₂ : β → γ}
    {u₂ : γ → β} (gc₁ : GaloisConnection l₁ u₁)
    (gc₂ : GaloisConnection l₂ u₂) :
    GaloisConnection (l₂ ∘ l₁) (u₁ ∘ u₂) := fun a c =>
  (gc₂ (l₁ a) c).trans (gc₁ a (u₂ c))
```

*Example* (for 2). `g '' ∘ f ''` ⊣ `f ⁻¹' ∘ g ⁻¹'`, that is,
`(g ∘ f) ''` ⊣ `(g ∘ f) ⁻¹'`.

## Galois insertions
%%%
number := false
%%%

*Definition* (Galois insertion). A Galois connection $`l \dashv u`
between preorders $`A` and $`B` is a _Galois insertion_ if
$`\forall b \in B:\; b \le l(u(b))`.

*Remark.* Every Galois connection has $`l(u(b)) \le b` (Theorem 1). So
for a partial order $`B` the condition says
$`\forall b \in B:\; l(u(b)) = b`, the textbook definition.

*Definition* (closed element). For a Galois connection
$`l \dashv u`, an $`a \in A` is _closed_ if $`u(l(a)) = a`.

*Lemma.* For a Galois insertion into a partial order $`B`, $`u` is
injective (Theorem 7) and maps $`B` bijectively onto the closed
elements of $`A`.

*Proof.* Each $`u(b)` is closed, since $`l(u(b)) = b`. A closed
$`a` is $`u(l(a))`, so it lies in the image of $`u`.

*Examples.*

- Subgroups of $`G` inside $`\mathcal{P}(G)`: $`\langle H \rangle = H`
  for every subgroup $`H`. The closed sets are the subgroups.
- For surjective $`f : X \to Y`: $`f(f^{-1}(T)) = T`, so image
  $`\dashv` preimage is an insertion.
- $`\lceil n \rceil = n` for $`n \in \mathbb{Z}`, so
  $`\lceil \cdot \rceil \dashv (\mathbb{Z} \hookrightarrow \mathbb{R})`
  is an insertion.

*In Lean.* `GaloisInsertion l u` is a structure with the fields `gc`
and `le_l_u : ∀ b, b ≤ l (u b)`; two further fields, `choice` and
`choice_eq`, only control definitional unfolding. For subgroups,
`closure ↑K = K` (`Subgroup.closure_eq`).

*Theorem 7* (insertions). Let `l ⊣ u` between partial orders. Then
`l (u b) = b` for all `b` iff `u` is injective.

*Proof.* '⇒': if `u b = u b'`, then `b = l (u b) = l (u b') = b'`.
'⇐': `u (l (u b)) = u b` (Theorem 4, dual), and `u` is injective.

```lean
theorem u_injective' {α β : Type*} [Preorder α]
    [PartialOrder β] {l : α → β} {u : β → α}
    (h : ∀ b, l (u b) = b) : Function.Injective u :=
  fun b b' e => by rw [← h b, e, h b']

theorem l_u_eq' {α β : Type*} [PartialOrder α]
    [PartialOrder β] {l : α → β} {u : β → α}
    (gc : GaloisConnection l u) (hu : Function.Injective u)
    (b : β) : l (u b) = b :=
  hu (gc.u_l_u_eq_u b)
```

*Theorem 8* (lattices carry over). Let `l ⊣ u` be a Galois insertion
and `α` a complete lattice. Then every `S ⊆ β` has the supremum
`l (sSup (u '' S))`, so `β` is a complete lattice
(`GaloisInsertion.liftCompleteLattice`).

*Proof.* Upper bound: for `b ∈ S`, `b = l (u b) ≤ l (sSup (u '' S))`,
since `l` is monotone. Least: if `c` is an upper bound of `S`, then
`u c` is one of `u '' S` (`u` is monotone), so `sSup (u '' S) ≤ u c`,
and the connection gives `l (sSup (u '' S)) ≤ c`.

```lean
theorem isLUB_l_sSup {α β : Type*} [CompleteLattice α]
    [PartialOrder β] {l : α → β} {u : β → α}
    (gc : GaloisConnection l u) (h : ∀ b, l (u b) = b)
    (S : Set β) : IsLUB S (l (sSup (u '' S))) := by
  refine ⟨fun b hb => ?_, fun c hc => ?_⟩
  · rw [← h b]
    exact monotone_l' gc (le_sSup ⟨b, hb, rfl⟩)
  · refine (gc _ _).mpr (sSup_le ?_)
    rintro _ ⟨b, hb, rfl⟩
    exact gc.monotone_u (hc hb)
```

*Remark.* Mathlib builds the lattices of subalgebras (`Algebra.gi`) and of
intermediate fields (`IntermediateField.gi`) this way. In each, `l` takes the
generated substructure and `u` the underlying set; `⊓` is the
intersection and `⊔` the substructure generated by the union.
Subgroups and submodules have the same Galois insertion
(`Subgroup.gi`, `Submodule.gi`), but Mathlib builds their lattice
directly from intersections.

*Examples* (in Mathlib).

:::table +header
* + `l`
  + `u`
  + `l a ≤ b ↔ a ≤ u b`
  + Mathlib
* + `f '' ·`
  + `f ⁻¹' ·`
  + `f '' s ⊆ t ↔ s ⊆ f ⁻¹' t`
  + `Set.image_preimage`
* + `Subgroup.closure`
  + `(↑· : Subgroup G → Set G)`
  + `closure k ≤ K ↔ k ⊆ K`
  + `Subgroup.gi`
* + `Submodule.span R`
  + `(↑· : Submodule R M → Set M)`
  + `span R s ≤ p ↔ s ⊆ p`
  + `Submodule.gi`
* + `Int.cast`
  + `Int.floor`
  + `(n : ℝ) ≤ x ↔ n ≤ ⌊x⌋`
  + `Int.gc_coe_floor`
* + `Int.ceil`
  + `Int.cast`
  + `⌈x⌉ ≤ n ↔ x ≤ n`
  + `Int.gc_ceil_coe`
* + `(· - k)` on `ℕ`
  + `(· + k)`
  + `m - k ≤ n ↔ m ≤ n + k`
  + `tsub_le_iff_right`
* + `(p ∧ ·)` on `Prop`
  + `(p → ·)`
  + `(p ∧ q → r) ↔ (q → p → r)`
  + `gc_inf_himp`
* + `f ⁻¹' ·`
  + `Set.kernImage f`
  + `f ⁻¹' t ⊆ s ↔ t ⊆ {y | ∀ x, f x = y → x ∈ s}`
  + `Set.preimage_kernImage`
* + `(· * k)`
  + `(· / k)` on `ℕ`, `0 < k`
  + `n * k ≤ m ↔ n ≤ m / k`
  + `Nat.le_div_iff_mul_le`
:::

*Remarks.* Two rows explain things seen earlier. Truncated subtraction is the
lower adjoint of addition: `m - k` is the least `n` with `m ≤ n + k`,
so `3 - 5 = 0` ({ref "junk-values"}[chapter 2.1]). On `Prop` the
order is `→`, and the row for `∧` and `→` is currying. `Int.cast` and
`f ⁻¹'` have adjoints on both sides, so they preserve suprema and
infima; for `f ⁻¹'` these are unions and intersections.

*Definition* (antitone Galois connection). Let $`A` and $`B` be
preorders. Maps $`l : A \to B` and $`u : B \to A` form an _antitone
Galois connection_ if
$`\forall a \in A, \; b \in B:\; b \le l(a) \iff a \le u(b)`.

*Remark.* Mathlib has no separate notion for it: it is a Galois
connection from $`A` into the order dual of $`B` (in Lean `βᵒᵈ`). The fundamental theorem of Galois theory, which gave the notion
its name, is of this kind: a larger intermediate field has a smaller
fixing group.

*Remark.* In category theory a Galois connection is an adjunction between two
preorders, and Theorems 1 to 6 are special cases of facts about adjoint
functors. We do not use categories.

# Summary of key API
%%%
tag := "order-api-summary"
%%%

Here is a quick reference for the most important order-theoretic lemmas:

:::table +header
* + Lemma
  + Statement
* + `le_refl`
  + `a ≤ a`
* + `le_trans`
  + `a ≤ b → b ≤ c → a ≤ c`
* + `le_antisymm`
  + `a ≤ b → b ≤ a → a = b`
* + `le_total`
  + `a ≤ b ∨ b ≤ a`
* + `le_sup_left`
  + `a ≤ a ⊔ b`
* + `le_sup_right`
  + `b ≤ a ⊔ b`
* + `sup_le`
  + `a ≤ c → b ≤ c → a ⊔ b ≤ c`
* + `inf_le_left`
  + `a ⊓ b ≤ a`
* + `inf_le_right`
  + `a ⊓ b ≤ b`
* + `le_inf`
  + `a ≤ b → a ≤ c → a ≤ b ⊓ c`
* + `le_sSup`
  + `a ∈ s → a ≤ sSup s`
* + `sSup_le`
  + `(∀ b ∈ s, b ≤ a) → sSup s ≤ a`
* + `sInf_le`
  + `a ∈ s → sInf s ≤ a`
* + `le_sInf`
  + `(∀ b ∈ s, a ≤ b) → a ≤ sInf s`
* + `bot_le`, `le_top`
  + `⊥ ≤ a`, `a ≤ ⊤`
* + `OrderHom.lfp_le`
  + `f a ≤ a → lfp f ≤ a`
* + `GaloisConnection`
  + `l a ≤ b ↔ a ≤ u b`
:::

The `omega` tactic is very useful for goals involving natural number and integer
inequalities. For more general ordered structures, `gcongr` can help with
monotonicity goals.

# Exercises
%%%
tag := "orders-exercises"
%%%

Now try it yourself. The exercise sheet [2.4-a](https://github.com/pfaffelh/leancourse_exercises/blob/main/Exercises/2-Mathematics/4-a-Orders.lean) turns the material above into `sorry`-holes to fill in your editor — lattices, monotone and antitone functions, `sSup`, the Knaster-Tarski fixed points, and Galois connections. It also runs in the browser with no local install, in the [Lean 4 web editor](https://live.lean-lang.org/).
