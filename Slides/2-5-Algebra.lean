import VersoSlides
import Slides.Live
import Verso.Doc.Concrete
import Mathlib

open VersoSlides
open VersoLive

set_option pp.rawOnError true

/-
Deck for the chapter "The Algebraic Hierarchy in Mathlib" of part 2
(Mathematics), the first part of a lecture that continues with the
filters (deck `2-6-Filters`). It follows the chapter section by
section: monoids, groups, rings and fields, morphisms, substructures,
quotients, `ext`, navigating the hierarchy.
-/

namespace SlidesAlgebra

#doc (Slides) "The algebraic hierarchy" =>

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

# The algebraic hierarchy

Mathematics — chapter 5

:::class "key"
Algebraic structures are a typeclass hierarchy. Each result is stated for the weakest class it needs.
:::

# Notation for algebra

::::class "small"
:::table +colHeaders +rowSeps
*
  * multiplicative
  * additive
  * reads as
*
  * `a * b`, `1`
  * `a + b`, `0`
  * operation, neutral element
*
  * `a⁻¹` (`\inv`)
  * `-a`
  * inverse
*
  * `Monoid`, `Group`
  * `AddMonoid`, `AddGroup`
  * classes
*
  * `mul_assoc`, `mul_one`
  * `add_assoc`, `add_zero`
  * lemmas
*
  * `→*` (`MonoidHom`)
  * `→+` (`AddMonoidHom`)
  * homomorphisms
:::
::::

Rings combine both: `→+*` (`RingHom`). `R ⧸ I` (`\quot`) is a quotient; `⊥`, `⊤` are the smallest and largest substructure.

:::class "key"
Every notion exists twice, multiplicative and additive; additive lemmas start with `add_`.
:::

# From operations to monoids

:::table +colHeaders +rowSeps
*
  * class
  * provides
*
  * `Mul α`, `Add α`
  * the operation `*`, `+`
*
  * `One α`, `Zero α`
  * the element `1`, `0`
*
  * `MulOneClass α`
  * `1 * a = a`, `a * 1 = a`
*
  * `Monoid α`
  * moreover `*` associative
*
  * `CommMonoid α`
  * moreover `*` commutative
:::

```live -panel -stretch
#check (inferInstance : AddCommMonoid ℕ)
example (a b c : ℕ) : a + b + c = a + (b + c) :=
  add_assoc a b c
```

# Groups

A *group* is a monoid in which every element has an inverse: `Group α` (`a⁻¹`), `AddGroup α` (`-a`), and `CommGroup α`, `AddCommGroup α`.

```live -panel -stretch
#check (inferInstance : AddCommGroup ℤ)

example {G : Type*} [Group G] (a : G) : a * a⁻¹ = 1 :=
  mul_inv_cancel a

example {G : Type*} [Group G] (a b : G) :
    (a * b)⁻¹ = b⁻¹ * a⁻¹ :=
  mul_inv_rev a b
```

:::class "key"
A lemma proved for `[Group G]` applies to every group in Mathlib.
:::

# Rings and fields

- `Ring α`: `+` an abelian group, `*` a monoid, distributive
- `CommRing α`: moreover `*` commutative
- `Field α`: commutative ring, `0 ≠ 1`, every `a ≠ 0` invertible; `0⁻¹ = 0` by convention (chapter 2.1)

```live -panel -stretch
example (a b c : ℝ) : a * (b + c) = a * b + a * c :=
  mul_add a b c

-- `₀`: lemma for structures with a zero
-- (`GroupWithZero`), needs `a ≠ 0`
example (a : ℝ) (ha : a ≠ 0) : a * a⁻¹ = 1 :=
  mul_inv_cancel₀ ha
```

# The integers mod n

`ZMod n` is a commutative ring for every `n`, a field only for prime `n`. Instance search cannot prove primality, so the field instance asks for `[Fact p.Prime]` (chapter 1.6).

```live -panel -stretch
example (n : ℕ) : CommRing (ZMod n) := inferInstance
example (p : ℕ) [Fact p.Prime] : Field (ZMod p) :=
  inferInstance

example : (3 : ZMod 7) * 5 = 1 := by decide
example : (2 : ZMod 4) * 2 = 0 := by decide
```

:::class "key"
The instance is a function of `n`: `CommRing (ZMod n)` is a type that depends on a number.
:::

# Ordered rings

The order is a separate class. `IsStrictOrderedRing ℝ`, a `Prop`-valued class: `a ≤ b → a + c ≤ b + c`, `0 ≤ 1`, `0 ≠ 1`, `0 < c → a < b → c * a < c * b`.

```live -panel -stretch
#check (inferInstance : LinearOrder ℝ)
#check (inferInstance : IsStrictOrderedRing ℝ)

example (a b c : ℝ) (h : a ≤ b) : a + c ≤ b + c := by
  linarith
```

:::class "key"
`ℝ` is a field, a linear order, and a strictly ordered ring: three instances, combined by instance search.
:::

# Morphisms

Morphisms are _bundled_: the function plus proofs that it preserves the operations, applied as a function through `DFunLike` (1.7). `M →* N` preserves `*`, `1`; `M →+ N` preserves `+`, `0`; `R →+* S` all four.

```live -panel -stretch
example (f : ℤ →+* ℚ) (a b : ℤ) :
    f (a * b) = f a * f b :=
  map_mul f a b

example (f : ℤ →+* ℚ) : f 0 = 0 := map_zero f
```

`map_mul`, `map_add`, `map_zero` hold for every bundled morphism type (classes `MulHomClass`, `AddMonoidHomClass`).

# Substructures

`Subgroup G`, `Subring R`, `Ideal R` are bundled too: a carrier set and the proofs that it is closed under the operations.

```live -panel -stretch
example {G : Type*} [Group G] (H : Subgroup G) (a b : G)
    (ha : a ∈ H) (hb : b ∈ H) : a * b ∈ H :=
  H.mul_mem ha hb

example {G : Type*} [Group G] (H : Subgroup G) :
    (1 : G) ∈ H :=
  H.one_mem
```

:::class "key"
`a ∈ H` means `a ∈ H.carrier`. Closure: fields `mul_mem'`, `one_mem'`, `inv_mem'`; use the lemmas `H.mul_mem`, `H.one_mem`, `H.inv_mem` (for an ideal: `I.add_mem`).
:::

# Subgroups form a complete lattice

```live -panel -stretch
#check (inferInstance : CompleteLattice (AddSubgroup ℤ))
```

- `⊥`: the trivial subgroup; `⊤`: the whole group
- `H ⊓ K`: the intersection
- `H ⊔ K`: the subgroup generated by `H ∪ K`, not the union
- `closure k ≤ K ↔ k ⊆ K`: a Galois connection (`Subgroup.gi`)

:::class "key"
The order API applies to subgroups, ideals and subrings.
:::

# Quotient structures

For a normal subgroup `N` of `G`, the quotient `G ⧸ N` is a group; for an ideal `I` of `R`, `R ⧸ I` is a ring. Normality is an instance `[N.Normal]`.

```live -panel -stretch
example {G : Type*} [Group G] (N : Subgroup G)
    [N.Normal] : Group (G ⧸ N) :=
  inferInstance
example (R : Type*) [CommRing R] (I : Ideal R) :
    CommRing (R ⧸ I) :=
  inferInstance
```

# The integers mod 6 as a quotient

```live -panel -stretch
example (I : Ideal ℤ) : ℤ →+* ℤ ⧸ I := Ideal.Quotient.mk I
#check (Int.quotientSpanNatEquivZMod 6 :
  ℤ ⧸ Ideal.span {(6 : ℤ)} ≃+* ZMod 6)
```

- `Ideal.span s`: the ideal generated by `s` (here `6ℤ`).
- `Ideal.Quotient.mk I`: the quotient map, a ring homomorphism.
- `ZMod n` is not defined as a quotient, but it is one up to a ring isomorphism `≃+*`.

# `ext` for structures

Two subgroups with the same elements are equal; two morphisms that agree everywhere are equal. `ext` reduces to these; it uses lemmas tagged `@[ext]`, e.g. `Subgroup.ext`, `RingHom.ext`.

```live -panel -stretch
example {G : Type*} [Group G] (H K : Subgroup G)
    (h : ∀ g, g ∈ H ↔ g ∈ K) : H = K := by
  ext g
  exact h g

example {R S : Type*} [Ring R] [Ring S] (f g : R →+* S)
    (h : ∀ r, f r = g r) : f = g := by
  ext r
  exact h r
```

# Navigating the hierarchy

- `#check (inferInstance : C α)` and `#synth C α`: does `α` carry `C`?
- `#print C`: the fields and parents of a class
- `exact?`, `apply?`, `#loogle`: lemma search
- Names read the conclusion left to right, hypotheses after `of`: `le_sup_left` (`a ≤ a ⊔ b`), `inv_inv` (`a⁻¹⁻¹ = a`), `le_of_lt` (`a < b → a ≤ b`).

```live -panel -stretch
example {R : Type*} [CommRing R] (a b : R) :
    (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
  ring
example {G : Type*} [Group G] (a b : G) :
    (a * b)⁻¹ * a = b⁻¹ := by
  group
```

`ring` decides identities in commutative (semi)rings, `group` in groups; `field_simp` clears denominators.

# Summary

- Algebra exists twice, multiplicative and additive: `Monoid`, `Group`, `Ring`, `Field` and their `Add` versions.
- Morphisms and substructures are bundled structures; `ext` proves them equal.
- Substructures form complete lattices, so the order API applies to them.
- Quotients `G ⧸ N` and `R ⧸ I` carry the structure by instance.
