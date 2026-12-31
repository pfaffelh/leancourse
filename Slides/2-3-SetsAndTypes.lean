import VersoSlides
import Slides.Live
import Verso.Doc.Concrete
import Mathlib

open VersoSlides
open VersoLive

set_option pp.rawOnError true

/-
Deck for the chapter "Sets and types" of part 2 (Mathematics). It
follows the chapter section by section: sets versus types, sets as
predicates and their operations, indexed unions, set equality, image and
preimage, injective and surjective maps, finite sets and sums, the
subtype of a set.
-/

namespace SlidesSets

#doc (Slides) "Sets and types" =>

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

# Sets and types

Mathematics — chapter 3

:::class "key"
A set is not a new type: it is a predicate on a type. Its operations are the logical connectives.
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

::::class "small"
:::table +colHeaders +rowSeps
*
  * statement
  * unfolds to
  * typed as
  * lemma
*
  * `s ⊆ t`
  * `∀ a, a ∈ s → a ∈ t`
  * `\subseteq`
  * {name}`Set.subset_def`
*
  * `a ∈ s ∩ t`
  * `a ∈ s ∧ a ∈ t`
  * `\cap`
  * {name}`Set.mem_inter_iff`
*
  * `a ∈ s ∪ t`
  * `a ∈ s ∨ a ∈ t`
  * `\cup`
  * {name}`Set.mem_union`
*
  * `a ∈ sᶜ`
  * `¬ a ∈ s`
  * `\compl`
  * {name}`Set.mem_compl_iff`
*
  * `a ∈ ∅`
  * `False`
  * `\empty`
  * {name}`Set.mem_empty_iff_false`
*
  * `a ∈ Set.univ`
  * `True`
  * `Set.univ`
  * {name}`Set.mem_univ`
*
  * `a ∈ { x | p x }`
  * `p a`
  * literal braces
  * {name}`Set.mem_ofPred_eq`
:::
::::

:::class "key"
The operations are defined pointwise on the predicates. Each line holds by `Iff.rfl`; in proofs, unfold with the lemma.
:::

```live -panel
example (s t : Set ℕ) (a : ℕ) :
    a ∈ s ∩ t ↔ a ∈ s ∧ a ∈ t := Set.mem_inter_iff a s t
```

# Three kinds of union

Mathlib has three unions. They differ in how the sets are given.

::::class "small"
:::table +colHeaders +rowSeps
* + union
  + of
  + `a ∈ …` means
  + lemma
* + `⋃ i, s i`
  + a family `s : ι → Set α`
  + `∃ i, a ∈ s i`
  + {name}`Set.mem_iUnion`
* + `⋃₀ S`
  + a set of sets `S : Set (Set α)`
  + `∃ t ∈ S, a ∈ t`
  + {name}`Set.mem_sUnion`
* + `⋃ i ∈ I, s i`
  + a family `s` and a set `I : Set ι`
  + `∃ i ∈ I, a ∈ s i`
  + {name}`Set.mem_iUnion₂`
:::
::::

The names are {name}`Set.iUnion` and {name}`Set.sUnion`. The third is no new definition: `⋃ i ∈ I, s i` is `⋃ i, ⋃ (h : i ∈ I), s i`, two `iUnion`s. Its lemmas carry `biUnion` or `iUnion₂` in the name.

Intersections come in the same three kinds, `⋂ i, s i`, `⋂₀ S`, `⋂ i ∈ I, s i`, with `∀` in place of `∃`.

:::class "key"
Membership in a union is an `∃`, in an intersection a `∀`.
:::

# Unions in Lean

```live -panel -stretch
example {ι α : Type*} (s : ι → Set α) (a : α) :
    a ∈ ⋃ i, s i ↔ ∃ i, a ∈ s i := Set.mem_iUnion
example {α : Type*} (S : Set (Set α)) (a : α) :
    a ∈ ⋃₀ S ↔ ∃ t ∈ S, a ∈ t := Set.mem_sUnion
example {ι α : Type*} (s : ι → Set α) (I : Set ι) (a : α) :
    a ∈ ⋃ i ∈ I, s i ↔ ∃ i ∈ I, a ∈ s i := by simp
example {α : Type*} (S : Set (Set α)) :
    ⋃₀ S = ⋃ t ∈ S, t := Set.sUnion_eq_biUnion
example {ι α : Type*} (s : ι → Set α) :
    ⋃₀ Set.range s = ⋃ i, s i := Set.sUnion_range s
```

`⋃` and `⋂` are supremum and infimum for the order `⊆` (chapter 2.4): `⋃₀ S = sSup S` and `⋃ i, s i = iSup s` hold by `rfl`.

# Set equality

```live -panel -stretch
example {α : Type*} (s t : Set α)
    (h : ∀ x, x ∈ s ↔ x ∈ t) : s = t := by
  ext x
  exact h x

example : { n : ℕ | n % 2 = 0 } = { n | 2 ∣ n } := by
  ext n
  simp only [Set.mem_ofPred_eq]
  omega

example : (⋃ n : ℕ, {n}) = Set.univ := by
  ext a; simp
```

:::class "key"
Same members, same set: `ext` turns `s = t` into `x ∈ s ↔ x ∈ t`.
:::

# Image and preimage

```live -panel -stretch
example (f : ℕ → ℕ) (s : Set ℕ) (y : ℕ) :
    y ∈ f '' s ↔ ∃ x, x ∈ s ∧ f x = y := Set.mem_image f s y

example (f : ℕ → ℕ) (t : Set ℕ) (x : ℕ) :
    x ∈ f ⁻¹' t ↔ f x ∈ t := Set.mem_preimage
```

`h : y ∈ f '' s` is a triple: `obtain ⟨x, hx, rfl⟩ := h`.

`h : x ∈ f ⁻¹' t` is the same as `h : f x ∈ t`.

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
    ∀ a b, f a = f b → a = b := by rw [Function.Injective]
example (f : ℕ → ℕ) : Function.Surjective f ↔
    ∀ b, ∃ a, f a = b := by rw [Function.Surjective]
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
Unfold with `rw [Function.Injective]`, or just `intro`.
:::

# Bijections

```live -panel -stretch
example (f : ℕ → ℕ) : Function.Bijective f ↔
    Function.Injective f ∧ Function.Surjective f := by
  rw [Function.Bijective]
example (f : ℕ → ℕ) :
    Function.Surjective f ↔ Set.range f = Set.univ :=
  Set.range_eq_univ.symm
```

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

`Fintype α`: an instance lists all elements of `α` as `Finset.univ`.

::::class "small"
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
::::

:::class "key"
The `0` for an infinite set is a junk value; theorems about `ncard` assume `s.Finite`.
:::

```live -panel
example : (Finset.range 5).card = 5 := by simp
example : Nat.card ℕ = 0 := by simp
```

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
