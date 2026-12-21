import VersoSlides
import Verso.Doc.Concrete
import Mathlib

open VersoSlides

set_option pp.rawOnError true

/-
Deck for the chapter "Foundations: axioms, well-foundedness, ZFC"
of part 2 (Mathematics). It follows the chapter section by section:
Diaconescu, what a proof is trusted for, axiom K and univalence,
well-foundedness and paradoxes, ZFC. Material lectured in part 1
(chapters 1.3 to 1.5) is not repeated.
-/

-- no namespace: `#print` shows the full name of a declaration

#doc (Slides) "Foundations: axioms, well-foundedness, ZFC" =>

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
```

# Foundations: axioms, well-foundedness, ZFC

Mathematics — chapter 2

:::class "key"
Excluded middle from choice, what a proof is trusted for, well-founded relations, and ZFC.
:::

# Three axioms

Rules and axioms are in chapter 1.5: `propext`, `Quot.sound`, `Classical.choice`. The excluded middle is not among them.

```lean -panel -stretch
#print axioms Classical.em
-- [propext, Classical.choice, Quot.sound]
```

:::class "key"
`Classical.em` is a theorem. Its proof uses all three axioms.
:::

# Diaconescu's theorem

_Choice, `propext` and `funext` imply `p ∨ ¬p`._

Fix `p`. Let `U x := (x = True) ∨ p` and `V x := (x = False) ∨ p`. Choice gives `u`, `v` with `u = True ∨ p` and `v = False ∨ p`.

1. One of the two holds by its right side: then `p`.
2. Otherwise `u = True`, `v = False`, so `u ≠ v`. If `p` held, then `U = V` (`propext`, `funext`), and choice on equal predicates gives `u = v`. Hence `¬p`.

Step 2 derives `False` from `p`: that is the definition of `¬p`, not `by_contra`.

:::class "key"
The only non-constructive step is choice: it turns the proposition `p` into data, `u` and `v`, that can be compared.
:::

# What a proof is trusted for

`#print axioms` lists only declared axioms. The kernel also builds in:

- the rules of 1.5 (proof irrelevance, η, impredicative `Prop`, restricted elimination, universes), the computation rules (1.1, 1.4), strict positivity (1.3)
- arithmetic on `Nat` literals with GMP: `+`, `*`, `-`, `/`, `%`, `^`, `gcd`, `log2`, `beq`, `ble`, bit operations; `Int`, `Fin`, `Rat` reduce to these

```lean -panel -stretch
theorem pf_irrel (p : Prop) (h1 h2 : p) : h1 = h2 := rfl
#print axioms pf_irrel   -- does not depend on any axioms
```

:::class "key"
Believing a Lean theorem means believing the kernel, not only three axioms. `native_decide` adds the compiler, visible as an axiom.
:::

# Axiom K and univalence

- Proof irrelevance: any two proofs of `a = b` are equal (_axiom K_).
- Homotopy type theory (Voevodsky): _univalence_, equivalent types are equal, and different equivalences give different equalities.
- `Bool ≃ Bool` has two equivalences, `id` and `not`. Univalence makes them two different proofs of `Bool = Bool`.

:::class "key"
Lean is incompatible with univalence. Equivalent structures are related by `≃`, not by `=`.
:::

# Two mechanisms against vicious circles

:::table +colHeaders +rowSeps
*
  * ruled out
  * mechanism
*
  * infinite descent, non-terminating recursion
  * `Acc`, `WellFounded`: an inductive predicate within a type
*
  * `s ∈ s`, `{x | x ∉ x}`, `Type : Type`
  * typing and the universe hierarchy
:::

# Well-founded relations

`r : α → α → Prop` is _well-founded_ if one may induct along `r`: to prove `P x`, assume `P y` for all `y` with `r y x`. Classically equivalent: no infinite descending chain; every nonempty set has an `r`-minimal element (`WellFounded.has_min`).

:::table +colHeaders +rowSeps
*
  * relation
  * well-founded
  * reason
*
  * `<` on `ℕ`
  * yes
  * every chain stops at `0`
*
  * `>` on `ℕ`
  * no
  * `0 < 1 < 2 < …`
*
  * `<` on `ℤ`
  * no
  * `0 > -1 > -2 > …`
*
  * `<` on `ℚ`, `ℝ`
  * no
  * `1 > 1/2 > 1/4 > …`
:::

:::class "key"
Well-founded means: induction, recursion and minimal counterexamples along `r` are valid.
:::

# Accessibility

```
inductive Acc (r : α → α → Prop) : α → Prop where
  | intro (x : α) (h : ∀ y, r y x → Acc r y) : Acc r x
-- WellFounded r: every element is accessible
```

`x` is accessible once all its predecessors are. `Acc` is inductive: a proof of `Acc r x` is a finite tree, and an infinite descending chain would need an infinitely deep one.

:::class "key"
`termination_by` and `decreasing_by` work through `WellFounded.fix`.
:::

# Why `Nat` is well-founded

```lean -panel -stretch
#check (Nat.lt_wfRel.wf : WellFounded Nat.lt)
```

`Acc (· < ·) n`, by induction on `n`:

- `0`: vacuously, there is no `m < 0`.
- `n + 1`: a predecessor `m < n + 1` is `n` (induction hypothesis) or `m < n`, and then `Acc n` gives `Acc m` (`Acc.inv`).

Induction along `<` on `ℕ` is strong induction, `Nat.strong_induction_on`.

:::class "key"
A natural number is a finite tower of `succ`: nothing infinite to descend through.
:::

# Sets are predicates

```lean -panel -stretch
example : Set ℕ = (ℕ → Prop) := rfl
example (p : ℕ → Prop) (x : ℕ) :
    x ∈ {y | p y} ↔ p x := Iff.rfl
```

- `Set α` is `α → Prop`; `x ∈ s` means `s x`.
- Two sets with the same elements are equal: `Set.ext`, from `funext` and `propext`.
- Sets in detail: chapter 2.3.

# Why `s ∈ s` is impossible

```lean -panel -stretch
#check @Set.instMembership   -- Membership α (Set α)

def mySet : Set ℕ := {0}
-- #check_failure succeeds only if the term
-- fails to elaborate
#check_failure (mySet ∈ mySet)
```

`x ∈ s` needs `x : α` and `s : Set α`. For `s ∈ s`, the same `s` would need both types: `α = Set α = (α → Prop)`. No type satisfies this. In ZFC, `s ∈ s` is a formula, excluded by the axiom of foundation.

:::class "key"
In Lean, `s ∈ s` is not false but ill-formed. Russell's `{x | x ∉ x}` cannot be written.
:::

# Cantor and Russell

```lean -panel -stretch
#check @Function.cantor_surjective
-- (f : α → Set α) : ¬Function.Surjective f
```

- No type `α` equals `α → Prop`: there is no surjection `α → Set α`.
- Diagonal: `{x | x ∉ f x}` is no `f a`, else `a ∈ f a ↔ a ∉ f a`.
- This set is Russell's `{x | x ∉ x}`. Cantor concludes that no surjection exists where naive set theory finds a contradiction. The same diagonal makes a negative occurrence fatal (chapter 1.3).
- One level up, `Type : Type` gives Girard's paradox; the universe hierarchy rules it out (Project 4).

# Lean and ZFC

::::class "small"
:::table +colHeaders +rowSeps
*
  * feature
  * ZFC
  * Lean
*
  * basic notion
  * sets and membership `∈`
  * types and terms `:`
*
  * `3 ∈ 7`
  * well-formed; true for von Neumann numerals (`7 = {0,…,6}`)
  * type error
*
  * functions
  * sets of ordered pairs
  * primitive
*
  * equality
  * between any two sets
  * only within a type
*
  * proofs
  * not objects of the theory
  * terms
*
  * computation
  * not built in
  * terms reduce
*
  * type checking
  * does not apply
  * decidable in practice
:::
::::

Werner 1997: ZFC embeds into the CIC, and a dialect of the CIC embeds into ZFC with a hierarchy of inaccessible cardinals. This is not a statement about the type theory Lean implements.

# The ZFC axioms in Lean

::::class "small"
:::table +colHeaders +rowSeps
*
  * ZFC
  * in Lean
  * status
*
  * extensionality
  * `funext`, `propext`, `Set.ext`
  * theorem, axiom, theorem
*
  * empty set
  * `Empty`, `(∅ : Set α)`
  * inductive type, definition
*
  * pairing
  * `{a, b}`
  * definition
*
  * union
  * `⋃₀`, `α ⊕ β`, `Σ`
  * definition, inductive types
*
  * power set
  * `Set α := α → Prop`
  * function type
*
  * infinity
  * `ℕ`
  * inductive type
*
  * separation
  * `{x : α // p x}`, `{x | p x}`
  * definitions
*
  * replacement
  * the image `f '' s`
  * definition (the strength of replacement comes from the universes)
*
  * foundation
  * none: `x ∈ x` is not well-typed
  * not needed
*
  * choice
  * `Classical.choice`
  * axiom
:::
::::

:::class "key"
Of the ten ZFC axioms, two remain axioms. The rest become rules, inductive types or definitions.
:::

# Summary

- Diaconescu: choice gives excluded middle, so `Classical.em` is a theorem.
- The kernel builds in the rules of 1.5, computation and literal arithmetic; `#print axioms` does not show them.
- Proof irrelevance makes Lean incompatible with univalence.
- Well-founded: induction along `r`; classically, minimal elements exist. `Acc` rules out infinite descent; typing rules out `s ∈ s`.
- Of the ten ZFC axioms, two remain axioms; the rest become rules, types and definitions.
