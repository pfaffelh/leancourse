import VersoManual
import Manual.Meta
import Leancourse.Markup
import Leancourse.Coursenotes.References
import Mathlib

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open Leancourse.Refs
open MyDef

set_option pp.rawOnError true

#doc (Manual) "Foundations: axioms, well-foundedness, ZFC" =>
%%%
htmlSplit := .never
tag := "universes-axioms"
%%%

The rules of Lean's type theory, its three axioms and proof irrelevance are in chapter {ref "rules"}[1.5]; recursion, the recursor and strict positivity in chapter {ref "pattern-matching-and-recursion"}[1.3]; `Quot.sound` and the proof of `funext` in chapter {ref "quotient-types"}[1.4]. This chapter adds four things: how the excluded middle follows from the axioms, what a Lean proof has to be trusted for beyond the axioms, well-founded relations, and a comparison with ZFC.

This chapter is read in one lecture with {ref "numbers"}[chapter 2.1], the last before the break; the second part of [their slides](slides/2-1-numbers-foundations/) follows it section by section.

# The axioms of Lean
%%%
tag := "lean-axioms"
%%%

Lean has three axioms, `propext`, `Quot.sound` and `Classical.choice` ({ref "rules-axioms"}[Axioms] in chapter 1.5). The excluded middle is not among them.

## Excluded middle is a theorem (Diaconescu)
%%%
number := false
tag := "em-derived"
%%%

```lean
#check @Classical.em
-- Classical.em : ∀ (p : Prop), p ∨ ¬p

#print axioms Classical.em
-- 'Classical.em' depends on axioms:
--   [propext, Classical.choice, Quot.sound]
```

*Theorem (Diaconescu).* Choice, together with `propext` and `funext`, implies `p ∨ ¬p` for every proposition `p`.

*Proof.* Fix `p` and define two predicates on `Prop`:

- `U x := (x = True) ∨ p`,
- `V x := (x = False) ∨ p`.

`True` satisfies `U` and `False` satisfies `V`. Choice gives `u := Classical.choose` of `U` and `v := Classical.choose` of `V`, with `u = True ∨ p` and `v = False ∨ p`.

Step 1: if one of these two disjunctions holds by its right side, then `p`.

Step 2: otherwise `u = True` and `v = False`, so `u ≠ v`. Then `¬p`: if `p` held, both `U x` and `V x` would be equivalent to `True` for every `x`. By `propext` and `funext`, `U = V`. Choice applied to equal predicates gives equal results, so `u = v`, a contradiction. ∎

Choice is the one non-constructive step. It turns the proposition `p`, about which nothing is known, into data, the propositions `u` and `v`, which can be compared. Step 2 proves `¬p` by deriving `False` from `p`. That is the definition of `¬p` as `p → False`, so it is constructive. Excluded middle is not used along the way, so the proof is not circular.

In practice the excluded middle is used through `by_contra` and `by_cases`.

# What a proof is trusted for
%%%
tag := "baked-in"
%%%

`#print axioms` lists the declared axioms. The kernel builds in more, without a trace in that list:

- the rules of chapter {ref "type-rules"}[1.5]: proof irrelevance, η for functions and structures, impredicative `Prop`, restricted elimination, the universe hierarchy;
- the computation rules β, δ, ζ, ι ({ref "reduction-rules"}[1.1]) and the rule for `Quot.lift` ({ref "quotient-types"}[1.4]);
- strict positivity ({ref "positivity-rule"}[1.3]);
- arithmetic on literals. The kernel stores `Nat` literals in binary and computes `+`, `*`, `-`, `/`, `%`, `^`, `gcd`, `Nat.log2`, `Nat.beq`, `Nat.ble` and the bit operations `Nat.land`, `Nat.lor`, `Nat.xor`, `Nat.shiftLeft`, `Nat.shiftRight` with the bignum library GMP. This is why `decide` handles large numbers. `String` literals are kernel primitives as well. `Int`, `Fin` and `Rat` have no such support; their computations end in these `Nat` operations.

None of them shows up as an axiom:

```lean
theorem pf_irrel (p : Prop) (h1 h2 : p) : h1 = h2 := rfl

#print axioms pf_irrel
-- 'pf_irrel' does not depend on any axioms

theorem bigMul :
    (12345678901234567890 * 98765432109876543210 : ℕ)
      = 1219326311370217952237463801111263526900 := by
  decide

#print axioms bigMul
-- 'bigMul' does not depend on any axioms
```

The trusted base of a Lean proof is therefore the whole kernel, with all of the above, not three axioms. The tactic `native_decide` goes further: it runs compiled code and trusts the compiler, and `#print axioms` shows this as an extra axiom.

## Axiom K and univalence
%%%
number := false
tag := "other-type-theories"
%%%

Proof irrelevance makes any two proofs of `a = b` equal. This principle is called *uniqueness of identity proofs*, or axiom K. *Homotopy type theory* ({ref "voevodsky-episode"}[Voevodsky]) adds the opposite principle, *univalence*: equivalent types are equal, and different equivalences give different proofs of equality. `Bool ≃ Bool` has two equivalences, the identity and negation. Univalence turns them into two different proofs of `Bool = Bool`, which proof irrelevance forbids. So Lean is incompatible with univalence. In Lean, equivalent structures are related by `≃`, not by `=`.

# Well-foundedness and paradoxes
%%%
tag := "logic-wf"
%%%

Two mechanisms rule out vicious circles:

:::table +header
* + ruled out
  + mechanism
* + infinite descent, non-terminating recursion
  + `Acc` and `WellFounded`, a predicate *within* a type
* + `s ∈ s`, `{x | x ∉ x}`, `Type : Type`
  + typing and the universe hierarchy, the *grammar* of the system
:::

## Accessibility and well-founded relations
%%%
number := false
tag := "wf-acc"
%%%

A relation `r : α → α → Prop` is *well-founded* if one may do induction along it: to prove `P x` for all `x`, it suffices to prove `P x` assuming `P y` for all `y` with `r y x`. With classical logic and choice, this is equivalent to

1. there is no infinite descending chain `… r a₂ r a₁ r a₀`, and to
2. every nonempty set has an `r`-minimal element.

Property 2 is the argument by a minimal counterexample. In Lean:

```lean
#check @WellFounded.induction
#check @WellFounded.has_min
```

Lean defines well-foundedness through the inductive predicate `Acc` ("accessible"):

```
inductive Acc (r : α → α → Prop) : α → Prop where
  | intro (x : α) (h : ∀ y, r y x → Acc r y) : Acc r x
```

Read the constructor as: `x` is *accessible* once *all* of its
`r`-predecessors `y` (those with `r y x`) are themselves accessible.
A relation is well-founded when every element is accessible:

```lean
#check @Acc
-- Acc : {α : Sort u} → (α → α → Prop) → α → Prop
#check @WellFounded
-- WellFounded : {α : Sort u} → (α → α → Prop) → Prop
#check @WellFounded.fix
```

`x` is accessible once all of its `r`-predecessors are, and `r` is well-founded if every element is accessible. Since `Acc` is inductive, a proof of `Acc r x` is a finite tree, so every descent from `x` stops after finitely many steps.

```lean
#check @Acc
#check @WellFounded
```

Not well-founded:

- `<` on `ℤ`, `ℚ` and `ℝ`: `0 > -1 > -2 > …` and `1 > ½ > ¼ > …`;
- `>` on `ℕ`: `0 < 1 < 2 < …` is a descending chain for `>`.

Well-founded recursion with `termination_by` ({ref "wf-recursion"}[Termination by a measure] in chapter 1.3) rests on exactly this: Lean finds a well-founded relation for the type of the measure, and `decreasing_by` shows that each call goes down.

## Why `Nat` is well-founded
%%%
number := false
tag := "wf-nat"
%%%

```lean
#check (Nat.lt_wfRel.wf : WellFounded Nat.lt)
```

*Proof.* `Acc (· < ·) n` by induction on `n`. The number `0` is accessible, since there is no `m < 0`. For `n + 1`, a predecessor `m < n + 1` is `n`, accessible by the induction hypothesis, or satisfies `m < n` and is accessible by `Acc.inv`. ∎

Induction along `<` on `ℕ` is strong induction, `Nat.strong_induction_on`.

## Why `s ∈ s` is impossible
%%%
number := false
tag := "wf-membership"
%%%

A set of elements of `α` is a predicate on `α`: `Set α` is `α → Prop`, `x ∈ s` means `s x`, and `{x | p x}` is the set given by `p`. Two sets with the same elements are equal (`Set.ext`), by `funext` and `propext`. Sets are treated in detail in chapter {ref "sets-and-types"}[2.3].

```lean
example : Set ℕ = (ℕ → Prop) := rfl
example (p : ℕ → Prop) (x : ℕ) :
    x ∈ {y | p y} ↔ p x := Iff.rfl
```

Membership is therefore typed: `x ∈ s` needs `x : α` and `s : Set α`.

```lean
#check @Set.instMembership
-- Membership α (Set α)
```

For `s ∈ s` the same `s` would need both types, so `α = (α → Prop)`. There is no such `α`. `s ∈ s` is not false, it is not a term:

```lean
def mySet : Set ℕ := {0}

-- succeeds because the term does not elaborate
#check_failure (mySet ∈ mySet)
```

Russell's set `{x | x ∉ x}` cannot be written. In ZFC, `s ∈ s` is a formula, and the axiom of foundation makes it false ({ref "comparison-zfc"}[the comparison below]). What survives is *Cantor's theorem* `Function.cantor_surjective`: there is no surjection `α → Set α`. Its diagonal set `{x | x ∉ f x}` is Russell's set, relative to `f`.

# Comparison with ZFC set theory
%%%
tag := "comparison-zfc"
%%%

Most mathematicians are trained in ZFC. The differences:

:::table +header
* + Feature
  + ZFC
  + Lean
* + Foundation
  + Sets and membership `∈`
  + Types and terms `:`
* + Everything is a...
  + Set
  + Term of some type
* + `3 ∈ 7`
  + Well-formed; true for von Neumann numerals (`7 = {0,…,6}`)
  + Type error
* + Functions
  + Sets of ordered pairs
  + Primitive notion
* + Equality
  + Between any two sets
  + Only within a type
* + Proof objects
  + Not part of the theory
  + First-class citizens
* + Computation
  + Not built in
  + Built in (terms reduce)
* + Type checking
  + Not applicable
  + Decidable (in practice)
:::

In ZFC, "is 3 ∈ π?" is a well-formed question, and its answer depends on how `3` and `π` are encoded as sets. In Lean it is a type error.


The axioms of ZFC are listed in the box below. Lean's type theory has rules instead, given in {ref "type-rules"}[The rules of Lean's type theory], and three axioms: `propext`, `Quot.sound` and `Classical.choice`.

::::example "The axioms of ZFC"
ZFC is a theory in first-order logic with a single binary relation $`\in`. The logic brings its own rules (modus ponens, generalization, the rules for equality); the theory adds the axioms below. Symbols such as $`\emptyset`, $`\subseteq`, $`\cup` and $`\{x\}` are abbreviations defined from $`\in`. Separation and replacement are schemas, one axiom for each formula $`\varphi`.

:::table (align := left) +header
* + Axiom
  + Statement
* + Extensionality
  + $`\forall A\, \forall B\, \big(\forall x\, (x \in A \leftrightarrow x \in B) \to A = B\big)`
* + Empty set
  + $`\exists A\, \forall x\, \neg (x \in A)`
* + Pairing
  + $`\forall a\, \forall b\, \exists A\, \forall x\, (x \in A \leftrightarrow x = a \lor x = b)`
* + Union
  + $`\forall \mathcal F\, \exists A\, \forall x\, \big(x \in A \leftrightarrow \exists B\, (x \in B \land B \in \mathcal F)\big)`
* + Power set
  + $`\forall A\, \exists P\, \forall B\, (B \in P \leftrightarrow B \subseteq A)`
* + Infinity
  + $`\exists A\, \big(\emptyset \in A \land \forall x\, (x \in A \to x \cup \{x\} \in A)\big)`
* + Separation
  + $`\forall A\, \exists B\, \forall x\, \big(x \in B \leftrightarrow x \in A \land \varphi(x)\big)`
* + Replacement
  + $`\forall A\, \big(\forall x \in A\, \exists! y\, \varphi(x, y) \to \exists B\, \forall x \in A\, \exists y \in B\, \varphi(x, y)\big)`
* + Foundation
  + $`\forall A\, \big(A \neq \emptyset \to \exists x \in A\, (x \cap A = \emptyset)\big)`
* + Choice
  + $`\forall \mathcal F\, \big(\emptyset \notin \mathcal F \to \exists f \colon \mathcal F \to \textstyle\bigcup \mathcal F\ \forall A \in \mathcal F\, f(A) \in A\big)`
:::

Zermelo's list of 1908 contains all of these except replacement and foundation. Replacement was added by Abraham Fraenkel and Thoralf Skolem in 1922. Separation is the axiom that answers Russell.
::::

Each ZFC axiom has a counterpart in Lean:

:::table (align := left) +header
* + ZFC
  + in Lean
  + status
* + Extensionality
  + `funext`, `propext`, `Set.ext`
  + theorem, axiom, theorem
* + Empty set
  + `Empty`, `(∅ : Set α)`
  + inductive type, definition
* + Pairing
  + `{a, b}`
  + definition
* + Union
  + `⋃₀`, `α ⊕ β`, `Σ`
  + definition, inductive types
* + Power set
  + `Set α := α → Prop`
  + function type
* + Infinity
  + `ℕ`
  + inductive type
* + Separation
  + `{x : α // p x}`, `{x | p x}`
  + definitions
* + Replacement
  + the image `f '' s`
  + definition (the strength of replacement comes from the universes)
* + Foundation
  + no counterpart: `x ∈ x` is not well-typed
  + not needed
* + Choice
  + `Classical.choice`
  + axiom
:::

Of the ten ZFC axioms, two survive as axioms; the rest become rules, inductive types or definitions.

Nearly everything that can be formalized in ZFC can also be formalized in Lean's type theory, and the other way round. {citet werner1997}[] makes one half of this precise: ZFC embeds into the CIC, and a dialect of the CIC embeds back into ZFC with a hierarchy of inaccessible cardinals. It is not a statement about Lean. The type theory Lean actually implements has no complete public relative-consistency proof{citep hales2026}[]; see {ref "prop-special"}[the chapter on types].
