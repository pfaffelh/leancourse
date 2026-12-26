import VersoSlides
import Slides.Live
import Verso.Doc.Concrete
import Mathlib

open VersoSlides
open VersoLive

set_option pp.rawOnError true

/-
Deck for the chapters "Sets and types" and "Orders, Lattices, and
Complete Lattices" of part 2 (Mathematics), read in one lecture. It
follows both chapters section by section: sets versus types, sets as
predicates and their operations, indexed unions, set equality, image and
preimage, injective and surjective maps, finite sets and sums, the
subtype of a set; then partial orders, the power set, lattices, complete
lattices, monotone maps, Knaster–Tarski, Galois connections.
-/

namespace SlidesSets

#doc (Slides) "Sets and orders" =>

```css
.reveal section p { font-size: 0.8em; line-height: 1.32; margin: 0.42em 0; }
.reveal section p.key, .reveal section .key p { color: #1b91ff; }
.reveal section table { font-size: 0.62em; margin: 0.2em auto 0.4em; }
.reveal section table th,
.reveal section table td { padding: 0.18em 0.9em; }
.reveal section li { font-size: 0.8em; }
.reveal section .small table, .reveal section table.small { font-size: 0.5em; }
.reveal section .small table code, .reveal section table.small code { font-size: 0.95em; }
.reveal section .small td, .reveal section table.small td { padding: 0.1em 0.6em; }
.reveal .r-hstack { align-items: flex-start; justify-content: center; gap: 0.6em; }
.reveal .r-hstack > .r-vstack:has(.hasse-arrow) { align-self: center; }
.reveal .r-hstack .r-vstack > * { margin: 0.1em 0; }
.reveal section img.hasse { height: 240px; max-width: none; margin: 0.1em 0; }
.reveal .r-hstack > .r-vstack { flex-shrink: 0; }
.reveal .r-hstack .r-vstack > p:first-child:not(.hasse-arrow) { font-size: 0.65em; margin: 0; white-space: nowrap; }
.reveal section p.hasse-cap, .reveal section .hasse-cap p { font-size: 0.55em; color: #52514e; text-align: center; white-space: nowrap; }
.reveal section p.hasse-arrow, .reveal section .hasse-arrow p { font-size: 0.6em; color: #2a78d6; margin: 0; }
.reveal section p.hasse-arrow.head, .reveal section .head p { font-size: 1.4em; line-height: 0.8; }
```

# Sets and orders

Mathematics — chapters 3 and 4

:::class "key"
A set is not a new type: it is a predicate on a type. The subsets of a type form a complete lattice, and Galois connections relate such lattices.
:::

# Sets versus types

In set theory `∈` is the primitive, and an object lies in many sets. In type theory every term `a : α` has exactly one type.

:::table +colHeaders +rowSeps
*
  * notion
  * written
  * its terms
*
  * type
  * `α`
  * `a : α`, with exactly one type
*
  * set
  * `s : Set α`
  * terms of `α` that satisfy a predicate
*
  * subtype
  * `{ x : α // p x }`
  * a new type: pairs of a value and a proof of `p`
:::

:::class "key"
A set is not a new type. `s : Set α` selects terms of `α`, and its elements keep their type `α`.
:::

# Sets are predicates

```live -panel -stretch
example : Set ℕ = (ℕ → Prop) := rfl

def Evens : Set ℕ := { n | n % 2 = 0 }

example : (4 ∈ Evens) ↔ (4 % 2 = 0) := Iff.rfl
example : 4 ∈ Evens := by
  show 4 % 2 = 0
  decide
example : 3 ∉ Evens := by
  show ¬ (3 % 2 = 0)
  decide
```

:::class "key"
`Set α` is `α → Prop`, and `a ∈ s` is `s a`.
:::

# Operations are connectives

:::table +colHeaders +rowSeps
*
  * statement
  * unfolds to
  * typed as
*
  * `s ⊆ t`
  * `∀ a, a ∈ s → a ∈ t`
  * `\subseteq`
*
  * `a ∈ s ∩ t`
  * `a ∈ s ∧ a ∈ t`
  * `\cap`
*
  * `a ∈ s ∪ t`
  * `a ∈ s ∨ a ∈ t`
  * `\cup`
*
  * `a ∈ sᶜ`
  * `¬ a ∈ s`
  * `\compl`
*
  * `a ∈ ∅`
  * `False`
  * `\empty`
*
  * `a ∈ Set.univ`
  * `True`
  * `Set.univ`
*
  * `a ∈ { x | p x }`
  * `p a`
  * literal braces
:::

:::class "key"
The operations are defined pointwise on the predicates. Each line is `Iff.rfl`.
:::

# Indexed unions and intersections

For a family `s : ι → Set α`:

```live -panel -stretch
example {ι α : Type*} (s : ι → Set α) (a : α) :
    (a ∈ ⋃ i, s i) ↔ ∃ i, a ∈ s i := Set.mem_iUnion
example {ι α : Type*} (s : ι → Set α) (a : α) :
    (a ∈ ⋂ i, s i) ↔ ∀ i, a ∈ s i := Set.mem_iInter
example {α : Type*} (S : Set (Set α)) (a : α) :
    (a ∈ ⋃₀ S) ↔ ∃ t ∈ S, a ∈ t := Set.mem_sUnion
```

`⋃ i ∈ a, s i` ranges over a set `a : Set ι`. `⋃` and `⋂` are supremum and infimum for the order `⊆` (chapter 2.4).

:::class "key"
Membership in an indexed union is an `∃`, in an indexed intersection a `∀`.
:::

# Set equality

```live -panel -stretch
example {α : Type*} (s t : Set α)
    (h : ∀ x, x ∈ s ↔ x ∈ t) : s = t :=
  funext fun x => propext (h x)

example : { n : ℕ | n % 2 = 0 } = { n | 2 ∣ n } := by
  ext n
  simp only [Set.mem_ofPred_eq]
  constructor <;> intro h <;> omega

example : (⋃ n : ℕ, {n}) = Set.univ := by
  ext a; simp
```

Proof of {name}`Set.ext`: {name}`funext` gives `s x = t x`, {name}`propext` turns `↔` into `=`.

:::class "key"
Two sets are equal when they have the same members. `ext` turns `s = t` into `a ∈ s ↔ a ∈ t`.
:::

# Image and preimage

```live -panel -stretch
example (f : ℕ → ℕ) (s : Set ℕ) (y : ℕ) :
    y ∈ f '' s ↔ ∃ x, x ∈ s ∧ f x = y := Iff.rfl
example (f : ℕ → ℕ) (t : Set ℕ) (x : ℕ) :
    x ∈ f ⁻¹' t ↔ f x ∈ t := Iff.rfl
```

A hypothesis `h : y ∈ f '' s` is a triple: `obtain ⟨x, hx, rfl⟩ := h` gives `x`, a proof of `x ∈ s`, and replaces `y` by `f x`. To prove `y ∈ f '' s`, name the point: `⟨x, hx, rfl⟩` or `use x`.

A hypothesis `x ∈ f ⁻¹' t` needs no unpacking. The image of the whole type is `Set.range f`.

:::class "key"
Membership in the image is an `∃`; membership in the preimage is `f x ∈ t`.
:::

# Image, preimage, inclusion

```live -panel -stretch
example (f : ℕ → ℕ) (s t : Set ℕ) :
    f '' s ⊆ t ↔ s ⊆ f ⁻¹' t := by
  constructor
  · intro h x hx
    exact h ⟨x, hx, rfl⟩
  · rintro h y ⟨x, hx, rfl⟩
    exact h hx
example (f : ℕ → ℕ) (t₁ t₂ : Set ℕ) :
    f ⁻¹' (t₁ ∩ t₂) = f ⁻¹' t₁ ∩ f ⁻¹' t₂ := rfl
example (f : ℕ → ℕ) (s₁ s₂ : Set ℕ) :
    f '' (s₁ ∩ s₂) ⊆ f '' s₁ ∩ f '' s₂ :=
  Set.image_inter_subset f s₁ s₂
```

:::class "key"
The preimage commutes with all set operations, by `rfl`. The image commutes with `∪`, and with `∩` only up to `⊆`.
:::

# Injective and surjective

```live -panel -stretch
example (f : ℕ → ℕ) : Function.Injective f ↔
    ∀ a b, f a = f b → a = b := Iff.rfl
example (f : ℕ → ℕ) : Function.Surjective f ↔
    ∀ b, ∃ a, f a = b := Iff.rfl
example : Function.Injective (fun n : ℕ => n + 1) := by
  intro a b h
  simpa using h
example : ¬ Function.Surjective (fun n : ℕ => n + 1) := by
  intro h
  obtain ⟨a, ha⟩ := h 0
  simp at ha
```

The two points in `Injective` are implicit: `hf h : a = b` for `h : f a = f b`. So `g ∘ f` is injective by `fun _ _ h => hf (hg h)`.

:::class "key"
Both are definitions with quantifiers; `intro` unfolds them.
:::

# Bijections and equivalences

```live -panel -stretch
example (f : ℕ → ℕ) : Function.Bijective f ↔
    Function.Injective f ∧ Function.Surjective f := Iff.rfl
example (f : ℕ → ℕ) :
    Function.Surjective f ↔ Set.range f = Set.univ :=
  Set.range_eq_univ.symm
```

`α ≃ β`: a map, its inverse, and proofs that they are inverse. `Equiv.ofBijective` chooses the inverse with `Classical.choice`:

```live +error -panel -stretch
def idEquiv : ℕ ≃ ℕ :=
  Equiv.ofBijective id Function.bijective_id
```

```live -panel -stretch
noncomputable def idEquiv' : ℕ ≃ ℕ :=
  Equiv.ofBijective id Function.bijective_id
```

:::class "key"
Bijectivity is a property of `f`; the inverse is data.
:::

# Finite sets

A `Set α` may be infinite. `Finset α` is a finite set given as data:

```
structure Finset (α : Type*) where
  val : Multiset α        -- a list up to permutation
  nodup : val.Nodup
```

```live -panel -stretch
example : Finset.range 4 = {0, 1, 2, 3} := by decide
example : ({1, 2, 3} : Finset ℕ).card = 3 := by decide
example : ∑ i ∈ Finset.range 4, i = 6 := by decide
example : ∏ i ∈ Finset.Icc 1 4, i = 24 := by decide
```

`Finset.range n` = `{0, …, n - 1}`, `Finset.Icc a b` = `{a, …, b}`.

`s.image f` removes duplicates among the values, so it needs `DecidableEq β`.

:::class "key"
A `Finset` is data, so `decide` computes with it.
:::

# Sums by induction

`∑ i ∈ s, f i` is typed `\sum`, `∏` is `\prod`. The sum over `Finset.range n` runs over `0, …, n - 1`.

```live -panel -stretch
example (n : ℕ) :
    ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring
```

:::class "key"
Induction on `n`; `Finset.sum_range_succ` splits off the last term.
:::

# Counting

`Fintype α`: a class whose instance lists all elements of `α`, as the finset `Finset.univ`.

:::table +colHeaders +rowSeps
*
  * count
  * of
  * infinite case
*
  * `s.card`, also `#s` after `open Finset`
  * `s : Finset α`
  * does not occur
*
  * `Fintype.card α`
  * `α` with `[Fintype α]`
  * does not occur
*
  * `Nat.card α`
  * any type `α`
  * `0`
*
  * `s.ncard`
  * `s : Set α`
  * `0`
*
  * `s.encard`
  * `s : Set α`, value in `ℕ∞`
  * `⊤`
:::

:::class "key"
The `0` for an infinite set is a junk value; theorems about `ncard` assume `s.Finite`.
:::

# From a set back to a type

A function defined only on `s`, or a sum over its elements, needs a type. The coercion `↥s` is the subtype `{ x // x ∈ s }`.

```live -panel -stretch
example : ↥Evens = { x : ℕ // x ∈ Evens } := rfl
example : ↥Evens := ⟨4, by show 4 % 2 = 0; decide⟩
example (x : ↥Evens) : (x : ℕ) % 2 = 0 := x.2
```

:::class "key"
A term of `↥s` pairs a value in `α` with a proof that it lies in `s`.
:::

# Summary: sets

- `Set α` is `α → Prop`: the operations are connectives, membership is `Iff.rfl`, equality is `ext`.
- `y ∈ f '' s` is an `∃`, `x ∈ f ⁻¹' t` is `f x ∈ t`, and `f '' s ⊆ t ↔ s ⊆ f ⁻¹' t`.
- `Injective` and `Surjective` are formulas; the inverse `α ≃ β` is data, chosen noncomputably.
- `Finset α` is data: `decide`, sums, induction with `Finset.sum_range_succ`. `↥s` turns a set into a type.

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

Names read the conclusion left to right, hypotheses after `of`: `le_sup_left` (`a ≤ a ⊔ b`), `inv_inv` (`a⁻¹⁻¹ = a`), `le_of_lt` (`a < b → a ≤ b`).

# Partial orders

:::table +colHeaders +rowSeps
*
  * class
  * adds
  * lemma
*
  * `Preorder α`
  * reflexive, transitive
  * `le_refl`, `le_trans`
*
  * `PartialOrder α`
  * antisymmetric
  * `le_antisymm`
*
  * `LinearOrder α`
  * total: `a ≤ b ∨ b ≤ a`
  * `le_total`
:::

`ℕ`, `ℤ`, `ℚ`, `ℝ` carry linear orders. `<` is a separate field with `a < b ↔ a ≤ b ∧ ¬ b ≤ a`; in a partial order: `a ≤ b ∧ a ≠ b`.

:::class "key"
`PartialOrder` extends `Preorder` (chapter 1.7): every partial order is a preorder.
:::

# Drawing an order

*Hasse diagram*: an arrow `a → b` for each covering pair `a ⋖ b`.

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

# The power set as a partial order

`Set α` is partially ordered by `⊆`. In general the order is not linear: `{0}` and `{1}` are incomparable.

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

A *lattice* is a partial order in which any two elements have a least upper bound `a ⊔ b` (join) and a greatest lower bound `a ⊓ b` (meet). Class: `Lattice α`.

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
  * `le_inf : c ≤ a → c ≤ b → c ≤ a ⊓ b`
:::

:::class "key"
In `Set α`, the join is `∪` and the meet is `∩`.
:::

# Lattices in Lean

```live -panel -stretch
example (A B : Set ℕ) : A ⊆ A ∪ B :=
  Set.subset_union_left

example (A B C : Set ℕ) (hA : C ⊆ A) (hB : C ⊆ B) :
    C ⊆ A ∩ B :=
  Set.subset_inter hA hB

example {α : Type*} [Lattice α] (a b c : α)
    (ha : a ≤ c) (hb : b ≤ c) : a ⊔ b ≤ c :=
  sup_le ha hb

example {α : Type*} [Lattice α] (a b : α) :
    a ⊓ b ≤ a :=
  inf_le_left
```

# Complete lattices

A *complete lattice* is a partial order in which every subset has a supremum `sSup s` and an infimum `sInf s`. Class: `CompleteLattice α`. Then `⊤ = sSup Set.univ` and `⊥ = sInf Set.univ`.

```live -panel -stretch
#check (inferInstance : CompleteLattice (Set ℕ))

example (S : Set (Set ℕ)) : sSup S = ⋃₀ S := rfl

example {α : Type*} [CompleteLattice α] (s : Set α)
    (a : α) (ha : a ∈ s) : a ≤ sSup s :=
  le_sSup ha
```

`sSup_le : (∀ a ∈ s, a ≤ b) → sSup s ≤ b` is the other half.

# Monotone and antitone functions

For `f : α → β` between preorders:

- `Monotone f`: `a ≤ b → f a ≤ f b`
- `Antitone f`: `a ≤ b → f b ≤ f a`
- `StrictMono f`: `a < b → f a < f b`

```live -panel -stretch
example : Monotone (fun n : ℕ ↦ n + 1) :=
  fun _ _ h ↦ Nat.add_le_add_right h 1

example {α β : Type*} [Preorder α] [Preorder β]
    (c : β) : Monotone (fun _ : α ↦ c) :=
  fun _ _ _ ↦ le_refl c
```

# The Knaster–Tarski theorem

*Theorem (Knaster–Tarski).* Let `α` be a complete lattice and `f : α → α` monotone. Then

1. `f` has a least fixed point, `sInf {x | f x ≤ x}`;
2. `f` has a greatest fixed point, `sSup {x | x ≤ f x}`;
3. the fixed points of `f` form a complete lattice in the induced order.

:::class "key"
The theorem needs only completeness of `α` and monotonicity of `f`.
:::

# Proof of part 1

Let `S = {x | f x ≤ x}` (the _prefixed points_) and `a = sInf S`.

- Step 1: for `x ∈ S`, `a ≤ x`, so `f a ≤ f x ≤ x`. Hence `f a` is a lower bound of `S`, so `f a ≤ a`, and `a ∈ S`.
- Step 2: by monotonicity `f (f a) ≤ f a`, so `f a ∈ S`, hence `a ≤ f a`.
- Step 3: antisymmetry gives `f a = a`.
- Step 4: every fixed point `y = f y` lies in `S`, so `a ≤ y`.

Part 2 is the dual statement.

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
:::
::::

:::class "key"
`lfp_le` is the proof principle: to bound the least fixed point, find a prefixed point.
:::

# A least fixed point

```live -panel -stretch
example {X : Type*} :
    OrderHom.lfp
      ⟨(fun _ : Set X ↦ (∅ : Set X)),
        fun _ _ _ ↦ le_refl _⟩
      = ∅ := by
  apply le_antisymm
  · exact OrderHom.lfp_le _ (le_refl _)
  · exact bot_le
```

`⟨f, proof of monotonicity⟩` builds `α →o α`; `bot_le : ⊥ ≤ a`, and `∅ = ⊥` in `Set X`.

Uses: semantics of recursive definitions; Schröder–Bernstein (an operator on `Set α`); inductive types (1.3: strictly positive = monotone).

# Galois connections

Preorders `α`, `β`; maps `l : α → β`, `u : β → α` with `l a ≤ b ↔ a ≤ u b`:

```live -panel -stretch
example {α β : Type*} (f : α → β) :
    GaloisConnection (Set.image f) (Set.preimage f) :=
  fun _ _ => Set.image_subset_iff
```

::::class "small"
:::table +colHeaders +rowSeps
*
  * `l`
  * `u`
  * `l a ≤ b ↔ a ≤ u b`
*
  * `(· * k)` on `ℕ`
  * `(· / k)`, `0 < k`
  * `n * k ≤ m ↔ n ≤ m / k`
*
  * `Subgroup.closure`
  * underlying set
  * `closure k ≤ K ↔ k ⊆ K` (2.5)
*
  * `Int.cast`
  * `Int.floor`
  * `(n : ℝ) ≤ x ↔ n ≤ ⌊x⌋`
*
  * `MeasurableSpace.comap f`
  * `MeasurableSpace.map f`
  * both sides: `f` is measurable
:::
::::

# More Galois connections

```live -panel -stretch
example (k : ℕ) : GaloisConnection (· - k) (· + k) :=
  fun _ _ => tsub_le_iff_right
```

::::class "small"
:::table +colHeaders +rowSeps
*
  * `l`
  * `u`
  * `l a ≤ b ↔ a ≤ u b`
*
  * `(· - k)` on `ℕ`
  * `(· + k)`
  * `m - k ≤ n ↔ m ≤ n + k`
*
  * `Int.ceil`
  * `Int.cast`
  * `⌈x⌉ ≤ n ↔ x ≤ n`
*
  * `(p ∧ ·)` on `Prop`
  * `(p → ·)`
  * `(p ∧ q → r) ↔ (q → p → r)`
*
  * `f ⁻¹' ·`
  * `Set.kernImage f`
  * `f ⁻¹' t ⊆ s ↔ t ⊆ {y | ∀ x, f x = y → x ∈ s}`
:::
::::

`m - k` is the least `n` with `m ≤ n + k`, so `3 - 5 = 0`. `Int.cast` and `f ⁻¹'` have adjoints on both sides: they preserve `⊔` and `⊓`.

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

The following theorems assume only `l a ≤ b ↔ a ≤ u b` between preorders. We write `l ⊣ u` for `GaloisConnection l u`.

::::class "small"
:::table +colHeaders +rowSeps
*
  * theorem
  * statement
*
  * 1
  * `a ≤ u (l a)` and `l (u b) ≤ b`
*
  * 2
  * `l ⊣ u` iff `l`, `u` monotone and 1 holds
*
  * 3
  * `u b` is the greatest `a` with `l a ≤ b`
*
  * 4
  * `l ∘ u ∘ l = l`; `u ∘ l` is a closure operator
*
  * 5
  * `l` preserves suprema, `u` infima
*
  * 6
  * duality and composition
*
  * 7
  * `l ∘ u = id` iff `u` injective (Galois insertion)
*
  * 8
  * along a Galois insertion a complete lattice carries over
:::
::::

:::class "key"
Each theorem is proved once and holds for every row of the two tables.
:::

# Theorem 1: unit and counit

*Theorem 1.* `a ≤ u (l a)` and `l (u b) ≤ b`.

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

Proof: `b := l a`, resp. `a := u b`, in the definition, and {name}`le_rfl`.

Instances: `s ⊆ f ⁻¹' (f '' s)`, `f '' (f ⁻¹' t) ⊆ t`, `k ⊆ closure k`, `(⌊x⌋ : ℝ) ≤ x`.

# Theorem 2: monotone maps

*Theorem 2.* `l ⊣ u` iff `l`, `u` are monotone, `a ≤ u (l a)` and `l (u b) ≤ b`.

```live -panel -stretch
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

'⇒': `l` above, `u` dually, Theorem 1. '⇐': the example.

# Theorem 3: uniqueness

*Theorem 3.* `u b` is the greatest `a` with `l a ≤ b`; dually `l a` is the least `b` with `a ≤ u b`. So `l` determines `u` ({name}`GaloisConnection.u_unique`) and vice versa.

```live -panel -stretch
theorem isGreatest_u' {α β : Type*} [Preorder α]
    [Preorder β] {l : α → β} {u : β → α}
    (gc : GaloisConnection l u)
    (b : β) : IsGreatest {a | l a ≤ b} (u b) :=
  ⟨l_u_le' gc b, fun _ h => (gc _ _).mp h⟩
```

::::class "small"
:::table +colHeaders +rowSeps
*
  * adjoint
  * is the
*
  * `⌊x⌋`
  * greatest `n : ℤ` with `(n : ℝ) ≤ x`
*
  * `m / k`
  * greatest `n` with `n * k ≤ m`
*
  * `m - k`
  * least `n` with `m ≤ n + k`
*
  * `closure k`
  * least subgroup `K` with `k ⊆ K`
:::
::::

# Theorem 4: `l ∘ u ∘ l = l`

*Theorem 4.* `l (u (l a)) = l a`, dually `u (l (u b)) = u b`. Hence `u ∘ l` is a _closure operator_: monotone, `a ≤ u (l a)`, and idempotent.

```live -panel -stretch
theorem l_u_l' {α β : Type*} [Preorder α] [PartialOrder β]
    {l : α → β} {u : β → α} (gc : GaloisConnection l u)
    (a : α) : l (u (l a)) = l a :=
  le_antisymm (l_u_le' gc (l a))
    (monotone_l' gc (le_u_l' gc a))

example {α β : Type*} (f : α → β) (s : Set α) :
    f '' (f ⁻¹' (f '' s)) = f '' s :=
  l_u_l' Set.image_preimage s
```

Closure operators `u ∘ l`: `s ↦ f ⁻¹' (f '' s)`, `k ↦ closure k`, `x ↦ (⌈x⌉ : ℝ)`.

# Theorem 5: `l` preserves suprema

*Theorem 5.* In lattices `l (a ⊔ a') = l a ⊔ l a'`, dually `u (b ⊓ b') = u b ⊓ u b'`. In complete lattices `l (sSup s) = ⨆ a ∈ s, l a` ({name}`GaloisConnection.l_sSup`).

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

Dually: `f ⁻¹' (s ∩ t) = f ⁻¹' s ∩ f ⁻¹' t`, `⌊min x y⌋ = min ⌊x⌋ ⌊y⌋`, `(p → q ∧ r) ↔ (p → q) ∧ (p → r)`.

:::class "key"
Distributivity of `∧` over `∨` is Theorem 5 for `(p ∧ ·) ⊣ (p → ·)`.
:::

# Theorem 6: duality and composition

*Theorem 6.*

1. If `l ⊣ u`, then `u ⊣ l` between the reversed orders `βᵒᵈ` and `αᵒᵈ` ({name}`GaloisConnection.dual`). So every theorem about `l` has a dual one about `u`.
2. If `l₁ ⊣ u₁` and `l₂ ⊣ u₂`, then `l₂ ∘ l₁ ⊣ u₁ ∘ u₂` ({name}`GaloisConnection.compose`).

```live -panel -stretch
theorem compose' {α β γ : Type*} [Preorder α] [Preorder β]
    [Preorder γ] {l₁ : α → β} {u₁ : β → α} {l₂ : β → γ}
    {u₂ : γ → β} (gc₁ : GaloisConnection l₁ u₁)
    (gc₂ : GaloisConnection l₂ u₂) :
    GaloisConnection (l₂ ∘ l₁) (u₁ ∘ u₂) := fun a c =>
  (gc₂ (l₁ a) c).trans (gc₁ a (u₂ c))
```

Example of 2: `(g ∘ f) ''` and `(g ∘ f) ⁻¹'`.

# Galois insertions

*Definition.* `l ⊣ u` with `l (u b) = b` for all `b` is a _Galois insertion_ ({name}`GaloisInsertion`).

*Theorem 7.* For partial orders: `l (u b) = b` for all `b` iff `u` is injective.

```live -panel -stretch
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

`u` embeds `β` into `α` as the _closed_ elements, e.g. `closure ↑K = K`.

# Theorem 8: lattices carry over

*Theorem 8.* If `l ⊣ u` is a Galois insertion and `α` a complete lattice, each `S ⊆ β` has the supremum `l (sSup (u '' S))`. So `β` is a complete lattice ({name}`GaloisInsertion.liftCompleteLattice`).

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
    exact gc.monotone_u (hc hb)
```

# Generated substructures

Theorem 8 is how Mathlib makes many substructures a complete lattice:

::::class "small"
:::table +colHeaders +rowSeps
*
  * `β`
  * `l` (generated by)
  * `u`
  * Galois insertion
*
  * subalgebras of `A`
  * `Algebra.adjoin R`
  * carrier
  * `Algebra.gi`
*
  * σ-algebras on `X`
  * `MeasurableSpace.generateFrom`
  * measurable sets
  * `MeasurableSpace.giGenerateFrom`
*
  * intermediate fields
  * `IntermediateField.adjoin F`
  * carrier
  * `IntermediateField.gi`
:::
::::

Subgroups and submodules have the same Galois insertion ({name}`Subgroup.gi`, {name}`Submodule.gi`), but Mathlib builds their lattice directly from intersections.

:::class "key"
In each, `⊓` is the intersection and `⊔` is generated by the union: `H ⊔ K = closure (H ∪ K)`.
:::

# How general this is

::::class "small"
:::table +colHeaders +rowSeps
*
  * area
  * `l ⊣ u`
  * Theorem 5 gives
*
  * sets
  * `f ''` ⊣ `f ⁻¹'`
  * `f '' (s ∪ t) = f '' s ∪ f '' t`
*
  * numbers
  * `Int.ceil` ⊣ `Int.cast`
  * `⌈max x y⌉ = max ⌈x⌉ ⌈y⌉`
*
  * numbers
  * `Int.cast` ⊣ `Int.floor`
  * `⌊min x y⌋ = min ⌊x⌋ ⌊y⌋`
*
  * logic
  * `(p ∧ ·)` ⊣ `(p → ·)`
  * `p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r)`
*
  * algebra
  * `Subgroup.closure` ⊣ carrier
  * `closure (s ∪ t) = closure s ⊔ closure t`
*
  * measure theory
  * `generateFrom` ⊣ measurable sets
  * `generateFrom (s ∪ t) = generateFrom s ⊔ generateFrom t`
:::
::::

In category theory a Galois connection is an adjunction between two preorders, and Theorems 1 to 6 are special cases of facts about adjoint functors. We do not use categories.

:::class "key"
Find `l` and `u` with `l a ≤ b ↔ a ≤ u b`. Then Theorems 1 to 6 hold without further proof, and 7 and 8 if `l ∘ u = id`.
:::

# Summary: orders

- Orders form a chain of classes: `Preorder`, `PartialOrder`, `Lattice`, `CompleteLattice`; `Set α` is a complete lattice.
- Knaster–Tarski: a monotone map on a complete lattice has least and greatest fixed points, `OrderHom.lfp` and `OrderHom.gfp`.
- Galois connection: `l a ≤ b ↔ a ≤ u b`. From this alone: unit and counit, monotonicity, each map determines the other, `l ∘ u ∘ l = l`, `l` preserves suprema and `u` infima.
- Galois insertion (`l ∘ u = id`): a complete lattice carries over; this is how generated substructures form a lattice.
