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

This chapter is read in one lecture with {ref "sets-and-types"}[chapter 2.3]; the second part of [their slides](slides/2-3-sets-orders/) follows it section by section.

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
- Names read the conclusion left to right, hypotheses after `of`: `le_sup_left` (`a ≤ a ⊔ b`), `inv_inv` (`a⁻¹⁻¹ = a`), `le_of_lt` (`a < b → a ≤ b`).

# Partial orders
%%%
tag := "partial-orders"
%%%

A *partial order* on a type `α` is a reflexive, transitive, and antisymmetric
relation `≤`. In Mathlib this is captured by the typeclass `PartialOrder α`,
which extends `Preorder α` (reflexive and transitive) with antisymmetry.

Key lemmas:
- `le_refl a : a ≤ a`
- `le_trans : a ≤ b → b ≤ c → a ≤ c`
- `le_antisymm : a ≤ b → b ≤ a → a = b`

A *linear order* (`LinearOrder α`) additionally satisfies totality: for every
`a b : α`, either `a ≤ b` or `b ≤ a`. The natural numbers, integers, and
reals all carry linear orders.

```lean
-- Lean already knows that ℕ is linearly ordered:
#check (inferInstance : LinearOrder ℕ)

-- Every linear order is a partial order:
#check (inferInstance : PartialOrder ℕ)

-- A simple proof using transitivity
example (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c :=
  le_trans hab hbc

-- Antisymmetry
example (a b : ℕ) (hab : a ≤ b) (hba : b ≤ a) : a = b :=
  le_antisymm hab hba
```

The strict order `<` is a separate field of `Preorder`, together with
the law `lt_iff_le_not_ge : a < b ↔ a ≤ b ∧ ¬ b ≤ a`. In a partial
order this is equivalent to `a ≤ b ∧ a ≠ b`.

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

For any type `α`, the type {ref "foundations-sets"}[`Set α`] carries a partial order given by set
inclusion `⊆`; `A ≤ B` and `A ⊆ B` are the same proposition. The order
is not linear in general: `{0}` and `{1}` are incomparable.

```lean
example (A B C : Set ℕ) (hAB : A ⊆ B) (hBC : B ⊆ C) : A ⊆ C :=
  Set.Subset.trans hAB hBC

example (A B : Set ℕ) (hAB : A ⊆ B) (hBA : B ⊆ A) : A = B :=
  Set.Subset.antisymm hAB hBA

example (A B : Set ℕ) : (A ≤ B) = (A ⊆ B) := rfl
```

# Lattices
%%%
tag := "lattices"
%%%

A *lattice* is a partial order in which every pair of elements has a least
upper bound (supremum, join) and a greatest lower bound (infimum, meet).

In Mathlib:
- `⊔` (typed `\sup`) denotes the join (supremum of two elements).
- `⊓` (typed `\inf`) denotes the meet (infimum of two elements).
- The typeclass is `Lattice α`.

Key API:
- `le_sup_left : a ≤ a ⊔ b`
- `le_sup_right : b ≤ a ⊔ b`
- `sup_le : a ≤ c → b ≤ c → a ⊔ b ≤ c`
- `inf_le_left : a ⊓ b ≤ a`
- `inf_le_right : a ⊓ b ≤ b`
- `le_inf : c ≤ a → c ≤ b → c ≤ a ⊓ b`

```lean
-- Sets form a lattice with ∪ as ⊔ and ∩ as ⊓
example (A B : Set ℕ) : A ⊆ A ∪ B :=
  Set.subset_union_left

example (A B C : Set ℕ) (hA : C ⊆ A) (hB : C ⊆ B) : C ⊆ A ∩ B :=
  Set.subset_inter hA hB

-- In a general lattice:
example {α : Type*} [Lattice α] (a b c : α) (ha : a ≤ c) (hb : b ≤ c) :
    a ⊔ b ≤ c :=
  sup_le ha hb

example {α : Type*} [Lattice α] (a b : α) : a ⊓ b ≤ a :=
  inf_le_left
```

# Complete lattices
%%%
tag := "complete-lattices"
%%%

A *complete lattice* is a partial order in which every subset has a supremum
and an infimum (not just pairs). In Mathlib the typeclass is
`CompleteLattice α`.

The operations are:
- `sSup S` : the supremum of a set `S : Set α`
- `sInf S` : the infimum of a set `S : Set α`
- `⊤` (`\top`) : the greatest element (= `sSup Set.univ`)
- `⊥` (`\bot`) : the least element (= `sInf Set.univ`)
- `iSup` and `iInf` for indexed suprema and infima.

```lean
-- Set α is a complete lattice
#check (inferInstance : CompleteLattice (Set ℕ))

-- sSup of a family of sets is their union
example (S : Set (Set ℕ)) : sSup S = ⋃₀ S :=
  rfl

-- Every element of the family is below the sSup
example {α : Type*} [CompleteLattice α] (s : Set α) (a : α) (ha : a ∈ s) :
    a ≤ sSup s :=
  le_sSup ha
```

# Monotone and antitone functions
%%%
tag := "monotone-antitone"
%%%

A function `f : α → β` between preorders is *monotone* if `a ≤ b → f a ≤ f b`,
and *antitone* if `a ≤ b → f b ≤ f a`. Mathlib provides `Monotone f` and
`Antitone f`.

```lean
example : Monotone (fun n : ℕ ↦ n + 1) :=
  fun _ _ h ↦ Nat.add_le_add_right h 1

-- A constant function is both monotone and antitone
example {α β : Type*} [Preorder α] [Preorder β] (c : β) :
    Monotone (fun _ : α ↦ c) :=
  fun _ _ _ ↦ le_refl c
```

There is also `StrictMono f` for strictly increasing functions.

# The Knaster-Tarski fixed point theorem
%%%
tag := "fixed-points"
%%%

Knaster and Tarski proved the following theorem in 1928 for the
lattice of subsets of a set; Tarski stated it for all complete lattices
in 1955. It is used in logic, denotational semantics and set theory
(e.g. for the Schröder-Bernstein theorem).

*Theorem* (Knaster-Tarski).  Let `α` be a complete lattice and let
`f : α → α` be a monotone function. Then:

1. `f` has a least fixed point, given by `sInf {x | f x ≤ x}`.
2. `f` has a greatest fixed point, given by `sSup {x | x ≤ f x}`.
3. Moreover, the set of fixed points of `f` is itself a complete
   lattice under the induced order.

The proof of the first part is short and instructive.  Let
`S = {x | f x ≤ x}` (the *prefixed points*) and set `a = sInf S`.
Since `f` is monotone and `a ≤ x` for every `x ∈ S`, we get
`f a ≤ f x ≤ x` for all `x ∈ S`, so `f a` is a lower bound of `S`,
hence `f a ≤ a`.  Thus `a ∈ S`.  Applying `f` monotonically gives
`f (f a) ≤ f a`, so `f a ∈ S`, hence `a ≤ f a`.  Antisymmetry yields
`f a = a`, and any other fixed point `y = f y` belongs to `S`, so
`a ≤ y`.

In Mathlib this theorem is available through the `OrderHom` API. The
least fixed point is `OrderHom.lfp` and the greatest is `OrderHom.gfp`:

The least fixed point and the key lemmas:

{docstring OrderHom.lfp}

{docstring OrderHom.map_lfp}

{docstring OrderHom.lfp_le}

Dually, the greatest fixed point:

{docstring OrderHom.gfp}

{docstring OrderHom.map_gfp}

{docstring OrderHom.le_gfp}

Note that `α →o α` is the type of monotone self-maps of `α` (the arrow
`→o` denotes an `OrderHom`).  The anonymous constructor
`⟨f, h⟩` builds an element of `α →o α` from a function `f` and a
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

*Applications.*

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

*Definition* (Galois connection). Let `α` and `β` be preorders. Maps
`l : α → β` and `u : β → α` form a *Galois connection* if
`l a ≤ b ↔ a ≤ u b` for all `a : α` and `b : β`. We call `l` the
*lower adjoint* and `u` the *upper adjoint*.

{docstring GaloisConnection}

The definition is a proposition, not a structure. For image and
preimage it is `Set.image_subset_iff` at every pair of sets:

```lean
example {α β : Type*} (f : α → β) :
    GaloisConnection (Set.image f) (Set.preimage f) :=
  fun _ _ => Set.image_subset_iff
```

In a proof, the connection moves `f ''` to the other side of `⊆`,
where it becomes `f ⁻¹'`. As an example we show `l (u (l a)) = l a`
for image and preimage. In both directions `Set.image_subset_iff`
leaves `x ⊆ x`, which `rw` closes.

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
the table at the end of this section. We write `l ⊣ u` for
`GaloisConnection l u`.

## The theorems
%%%
number := false
%%%

*Theorem 1* (unit and counit). If `l ⊣ u`, then `a ≤ u (l a)` and
`l (u b) ≤ b`.

Proof: put `b := l a`, resp. `a := u b`, in the definition.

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

Instances: `s ⊆ f ⁻¹' (f '' s)`, `f '' (f ⁻¹' t) ⊆ t`,
`k ⊆ closure k`, `(⌊x⌋ : ℝ) ≤ x`.

*Theorem 2* (monotone maps). `l ⊣ u` holds iff `l` and `u` are
monotone, `a ≤ u (l a)` and `l (u b) ≤ b` for all `a`, `b`.

Proof: '⇒': for `a ≤ a'` Theorem 1 gives `a ≤ u (l a')`, and the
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

```lean
theorem isGreatest_u' {α β : Type*} [Preorder α]
    [Preorder β] {l : α → β} {u : β → α}
    (gc : GaloisConnection l u)
    (b : β) : IsGreatest {a | l a ≤ b} (u b) :=
  ⟨l_u_le' gc b, fun _ h => (gc _ _).mp h⟩
```

This is how adjoints are specified in practice: `⌊x⌋` is the
greatest `n : ℤ` with `(n : ℝ) ≤ x`, `m / k` the greatest `n` with
`n * k ≤ m`, `m - k` on `ℕ` the least `n` with `m ≤ n + k`, and
`closure k` the least subgroup containing `k`.

*Theorem 4* (closure operator). If `β` is a partial order, then
`l (u (l a)) = l a`; dually `u (l (u b)) = u b` if `α` is one. Hence
`u ∘ l` is a *closure operator*: monotone, `a ≤ u (l a)`, and
idempotent (`GaloisConnection.closureOperator`).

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

Closure operators of this form: `s ↦ f ⁻¹' (f '' s)`,
`k ↦ closure k`, `x ↦ (⌈x⌉ : ℝ)`.

*Theorem 5* (suprema and infima). In lattices,
`l (a ⊔ a') = l a ⊔ l a'` and dually `u (b ⊓ b') = u b ⊓ u b'`. In
complete lattices, `l (sSup s) = ⨆ a ∈ s, l a`
(`GaloisConnection.l_sSup`) and dually for `u` and `sInf`.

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

Theorem 5 gives identities in very different areas without further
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

Dually, `f ⁻¹' (s ∩ t) = f ⁻¹' s ∩ f ⁻¹' t`,
`⌊min x y⌋ = min ⌊x⌋ ⌊y⌋` and
`(p → q ∧ r) ↔ (p → q) ∧ (p → r)`. The image does not preserve
intersections: `f ''` is a lower adjoint, so Theorem 5 gives suprema
only.

*Theorem 6* (duality and composition).

1. If `l ⊣ u`, then `u ⊣ l` between the order duals `βᵒᵈ` and `αᵒᵈ`
   (`GaloisConnection.dual`). So every theorem about `l` has a dual
   one about `u`.
2. If `l₁ ⊣ u₁` and `l₂ ⊣ u₂`, then `l₂ ∘ l₁ ⊣ u₁ ∘ u₂`
   (`GaloisConnection.compose`).

```lean
theorem compose' {α β γ : Type*} [Preorder α] [Preorder β]
    [Preorder γ] {l₁ : α → β} {u₁ : β → α} {l₂ : β → γ}
    {u₂ : γ → β} (gc₁ : GaloisConnection l₁ u₁)
    (gc₂ : GaloisConnection l₂ u₂) :
    GaloisConnection (l₂ ∘ l₁) (u₁ ∘ u₂) := fun a c =>
  (gc₂ (l₁ a) c).trans (gc₁ a (u₂ c))
```

Example of 2: `(g ∘ f) ''` and `(g ∘ f) ⁻¹'`.

## Galois insertions
%%%
number := false
%%%

*Definition* (Galois insertion). A Galois connection `l ⊣ u` with
`l (u b) = b` for all `b` is a *Galois insertion*
(`GaloisInsertion`). Then `u` embeds `β` into `α` as the *closed*
elements, those with `u (l a) = a`; for subgroups,
`closure ↑K = K`.

*Theorem 7* (insertions). Let `l ⊣ u` between partial orders. Then
`l (u b) = b` for all `b` iff `u` is injective.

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

Mathlib builds the lattices of subalgebras (`Algebra.gi`), of
σ-algebras (`MeasurableSpace.giGenerateFrom`) and of intermediate
fields (`IntermediateField.gi`) this way. In each, `l` takes the
generated substructure and `u` the underlying set; `⊓` is the
intersection and `⊔` the substructure generated by the union.
Subgroups and submodules have the same Galois insertion
(`Subgroup.gi`, `Submodule.gi`), but Mathlib builds their lattice
directly from intersections.

*Examples in Mathlib.*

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
* + `MeasurableSpace.comap f`
  + `MeasurableSpace.map f`
  + both sides say: `f` is measurable
  + `MeasurableSpace.gc_comap_map`
* + `MeasurableSpace.generateFrom`
  + measurable sets
  + `generateFrom s ≤ m ↔ s ⊆ {t | MeasurableSet t}`
  + `MeasurableSpace.giGenerateFrom`
:::

Two rows explain things seen earlier. Truncated subtraction is the
lower adjoint of addition: `m - k` is the least `n` with `m ≤ n + k`,
so `3 - 5 = 0` ({ref "junk-values"}[chapter 2.1]). On `Prop` the
order is `→`, and the row for `∧` and `→` is currying. `Int.cast` and
`f ⁻¹'` have adjoints on both sides, so they preserve suprema and
infima; for `f ⁻¹'` these are unions and intersections.

The fundamental theorem of Galois theory, which gave the notion its
name, reverses the order: a larger intermediate field has a smaller
fixing group. Such an *antitone* Galois connection is
`b ≤ l a ↔ a ≤ u b`. Mathlib has no separate notion for it; it is a
Galois connection into the order dual `βᵒᵈ`.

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
  + `c ≤ a → c ≤ b → c ≤ a ⊓ b`
* + `le_sSup`
  + `a ∈ s → a ≤ sSup s`
* + `sSup_le`
  + `(∀ a ∈ s, a ≤ b) → sSup s ≤ b`
:::

The `omega` tactic is very useful for goals involving natural number and integer
inequalities. For more general ordered structures, `gcongr` can help with
monotonicity goals.

# Exercises
%%%
tag := "orders-exercises"
%%%

Now try it yourself. The exercise sheet [2.4-a](https://github.com/pfaffelh/leancourse_exercises/blob/main/Exercises/2-Mathematics/4-a-Orders.lean) turns the material above into `sorry`-holes to fill in your editor — lattices, monotone and antitone functions, `sSup`, the Knaster-Tarski fixed points, and Galois connections. It also runs in the browser with no local install, in the [Lean 4 web editor](https://live.lean-lang.org/).
