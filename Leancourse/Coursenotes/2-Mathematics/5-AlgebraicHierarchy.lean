import VersoManual
import Manual.Meta
import Leancourse.Markup
import Mathlib

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open MyDef

set_option pp.rawOnError true
set_option verso.docstring.allowMissing true

#doc (Manual) "The Algebraic Hierarchy in Mathlib" =>
%%%
htmlSplit := .never
tag := "algebraic-hierarchy-mathlib"
%%%

Mathlib encodes the algebraic structures as a hierarchy of typeclasses,
built with the `extends` mechanism of
{ref "algebraic-hierarchy"}[the chapter on typeclasses]. We
go through it from the ground up: monoids, groups, rings and fields,
then homomorphisms, subgroups, ideals and quotients, and finally the
Chinese remainder theorem. Each section starts with the mathematical
definition and then shows how Mathlib states it.

This chapter opens the lecture that continues with
{ref "filters"}[chapter 2.6]. The lab works in the game
[Orders and Algebra](https://lean.mathematik.uni-freiburg.de/ag/),
worlds *Group Axioms* to *The Chinese Remainder Theorem*; the chapter
uses the game's names. The [slides](slides/2-5-algebra/) follow the
chapter section by section.

# Notation and naming conventions
%%%
tag := "algebra-notation"
%%%

:::table +header
* + Symbol
  + Lean name
  + Reads as
  + Typed as
* + `*`
  + `Mul.mul a b`
  + "a times b"
  + (ASCII)
* + `+`
  + `Add.add a b`
  + "a plus b"
  + (ASCII)
* + `0`
  + `Zero.zero`
  + "zero"
  + (ASCII)
* + `1`
  + `One.one`
  + "one"
  + (ASCII)
* + `a⁻¹`
  + `Inv.inv a`
  + "a inverse"
  + `\inv` or `\-1`
* + `-a`
  + `Neg.neg a`
  + "minus a"
  + (ASCII)
* + `a / b`
  + `HDiv.hDiv a b`
  + "a divided by b"
  + (ASCII)
* + `Rˣ`
  + `Units R`
  + "the units of R"
  + `\^x`
* + `→*`
  + `MonoidHom α β`
  + "monoid homomorphism"
  + `\to*`
* + `→+`
  + `AddMonoidHom α β`
  + "additive monoid homomorphism"
  + `\to+`
* + `→+*`
  + `RingHom α β`
  + "ring homomorphism"
  + `\to+*`
* + `R ⧸ I`
  + `HasQuotient.Quotient`
  + "R modulo I"
  + `\quot`
* + `⊥`
  + `Bot.bot`
  + "the trivial sub-object"
  + `\bot`
* + `⊤`
  + `Top.top`
  + "the whole object as a sub-object"
  + `\top`
* + `I ⊔ J`
  + `Max.max I J`
  + "the sum of the ideals"
  + `\sup`
* + `I ⊓ J`
  + `Min.min I J`
  + "the intersection of the ideals"
  + `\inf`
:::

Naming hints.

- *Additive versus multiplicative.*  Mathlib systematically duplicates
  algebraic notions into an additive (`Add`, `+`, `0`, `-a`) and a
  multiplicative (`Mul`, `*`, `1`, `a⁻¹`) version.  Lemmas for the
  additive side are prefixed with `add_`: `add_assoc`, `add_comm`,
  `add_zero`, `neg_add_cancel`, etc.
- *"Class" suffix.*  `MulOneClass`, `AddZeroClass` are the bare
  algebraic laws for unit elements; they are weaker than a full monoid.
- *Bundled morphisms.*  `→*`, `→+`, `→+*` are bundled: they package a
  function together with proofs that it preserves the relevant
  operations.  Lemmas are named `map_mul`, `map_add`, `map_one`,
  `map_zero`, `map_inv`, `map_pow`, `map_neg`.
- *Subgroups and ideals.*  `Subgroup G`, `Subring R`, `Ideal R` are
  bundled sub-objects.  `a ∈ H` means `a ∈ H.carrier`.  Closure is
  stored in the fields `mul_mem'`, `one_mem'`, `inv_mem'`; in proofs
  one uses the lemmas `mul_mem`, `one_mem`, `inv_mem`, which work for
  every kind of sub-object (for an ideal also `add_mem`).

# From operations to monoids
%%%
tag := "operations-to-monoids"
%%%

A *monoid* is a set $`M` with an operation $`\cdot` and an element
$`e \in M` such that for all $`a, b, c \in M`

$$`(a \cdot b) \cdot c = a \cdot (b \cdot c), \qquad e \cdot a = a = a \cdot e.`

It is *commutative* if $`a \cdot b = b \cdot a` for all $`a, b`.
Examples: $`(\mathbb N, +, 0)`, $`(\mathbb Z, \cdot, 1)`, and the maps
$`X \to X` under composition, with $`\mathrm{id}_X` as neutral
element. The last one is not commutative as soon as $`X` has two
elements.

At the bottom of Mathlib's hierarchy sit the basic operation typeclasses:
- `Mul α` provides a multiplication `*` on `α`.
- `Add α` provides an addition `+` on `α`.
- `One α` provides a distinguished element `1 : α`.
- `Zero α` provides a distinguished element `0 : α`.

These are combined step by step:
- `MulOneClass α` : a type with `*` and `1`, satisfying `1 * a = a` and `a * 1 = a`.
- `Monoid α` : a `MulOneClass` with associativity of `*`.
- `AddMonoid α` : the additive version (with `+` and `0`).
- `CommMonoid α` : a monoid where `*` is commutative.

```lean
-- ℕ is an additive commutative monoid
#check (inferInstance : AddCommMonoid ℕ)

-- Associativity is available as a lemma
example (a b c : ℕ) : a + b + c = a + (b + c) :=
  add_assoc a b c

-- The identity element
example (a : ℕ) : a + 0 = a :=
  add_zero a
```

# Groups
%%%
tag := "groups"
%%%

A *group* is a set $`G` with an operation $`\cdot`, an element $`e` and
a map $`a \mapsto a^{-1}` such that for all $`a, b, c \in G`

$$`(a b) c = a (b c), \qquad e a = a, \qquad a^{-1} a = e.`

Only the left-hand versions are required. The right-hand versions
$`a e = a` and $`a a^{-1} = e` follow from these three axioms; the
game's world *Group Axioms* proves them from exactly these three
rules. $`G` is *abelian* if $`ab = ba` for all $`a, b`.

Examples:
- $`(\mathbb Z, +, 0)`, abelian.
- The units $`R^\times` of a ring $`R`, that is, the elements with a
  multiplicative inverse. For a field, $`K^\times = K \setminus \{0\}`,
  e.g. $`\mathbb Q^\times = \mathbb Q \setminus \{0\}`.
- The permutations $`S_n` of $`\{1, \dots, n\}` under composition. For
  $`n \ge 3` it is not abelian.

In Mathlib:
- `Group α` : multiplicative group (inverse written `a⁻¹`, typed `\inv` or `\-1`).
- `AddGroup α` : additive group (inverse written `-a`).
- `CommGroup α`, `AddCommGroup α` : commutative (abelian) versions.

`Group G` extends `Monoid G`. Its fields are therefore `mul_assoc`,
`one_mul`, `mul_one` (from the monoid) and `inv_mul_cancel`
(`#print Group` lists them). Mathlib asks for `mul_one` although it
follows from the other three; `mul_inv_cancel` is a theorem. The game
works with a class `WeakGroup` that drops `mul_one` as well, so that
its fields are exactly the three axioms above.

The units of a monoid `M` form the type `Mˣ` (`Units M`). An element of
`Mˣ` is an element of `M` together with its inverse, and the coercion
`Mˣ → M` forgets the inverse. The permutations of a type `α` form the
group `Equiv.Perm α`, with composition as multiplication:

```lean
#check (inferInstance : CommGroup ℚˣ)
#check (inferInstance : Group (Equiv.Perm (Fin 3)))

-- A unit of ℚ is not zero
example (x : ℚˣ) : (x : ℚ) ≠ 0 := x.ne_zero

-- S₃ is not abelian
example : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2
    ≠ Equiv.swap 1 2 * Equiv.swap 0 1 := by
  decide
```

Computing in a general group uses the lemmas of the class, or the
tactic `group`, which proves every identity that holds in all groups:

```lean
-- ℤ is an additive commutative group
#check (inferInstance : AddCommGroup ℤ)

-- Cancellation
example (a b : ℤ) : a + b - b = a := by
  omega

-- In a general group
example {G : Type*} [Group G] (a : G) : a * a⁻¹ = 1 :=
  mul_inv_cancel a

example {G : Type*} [Group G] (a b : G) :
    (a * b)⁻¹ = b⁻¹ * a⁻¹ :=
  mul_inv_rev a b

example {G : Type*} [Group G] (a b : G) :
    (a * b)⁻¹ * a = b⁻¹ := by
  group
```

A lemma proved for `[Group G]` applies to every group in Mathlib:
to `ℚˣ`, to `Equiv.Perm (Fin 3)`, and to the additive groups through
the `add_` versions.

# Rings and fields
%%%
tag := "rings-and-fields"
%%%

A *ring* is a set $`R` with $`+`, $`\cdot`, $`0`, $`1` such that
$`(R, +, 0)` is an abelian group, $`(R, \cdot, 1)` is a monoid, and the
distributive laws hold:

$$`a (b + c) = ab + ac, \qquad (a + b) c = ac + bc.`

It is *commutative* if $`ab = ba` for all $`a, b`. Examples:
$`\mathbb Z`, $`\mathbb Z/n\mathbb Z`, the polynomials $`\mathbb R[x]`.
The $`2 \times 2` matrices over $`\mathbb Z` form a ring that is not
commutative. The rules $`0 \cdot a = 0` and $`(-a) b = -(ab)` are not
axioms; they follow from them.

In Mathlib:
- `Ring α` : a (unital) ring.
- `CommRing α` : a commutative ring.

The axioms of `Ring` are the lemmas `add_assoc`, `add_comm`,
`zero_add`, `neg_add_cancel`, `mul_assoc`, `one_mul`, `mul_one`,
`mul_add` and `add_mul`; these are also the rules of the game's world
*Rings*. Everything else, `mul_zero` or `neg_mul` for instance, is a
lemma. The tactic `ring` proves identities that hold in all commutative
(semi)rings.

```lean
#check (inferInstance : CommRing ℤ)
#check (inferInstance : Ring (Matrix (Fin 2) (Fin 2) ℤ))

-- Matrix multiplication is not commutative
example : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ)
    * !![0, 0; 1, 0] ≠ !![0, 0; 1, 0] * !![0, 1; 0, 0] := by
  decide

-- Distributivity
example (a b c : ℝ) : a * (b + c) = a * b + a * c :=
  mul_add a b c

example {R : Type*} [CommRing R] (a b : R) :
    (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
  ring
```

## Fields
%%%
tag := "fields-def"
number := false
%%%

A *field* is a commutative ring $`K` with $`0 \ne 1` in which every
nonzero element is invertible: for every $`a \ne 0` there is
$`a^{-1} \in K` with $`a a^{-1} = 1`. Examples: $`\mathbb Q`,
$`\mathbb R`, $`\mathbb C`, and $`\mathbb Z/p\mathbb Z` for a prime
$`p`. A field has no zero divisors: $`ab = 0` implies $`a = 0` or
$`b = 0`. So $`\mathbb Z/4\mathbb Z` is no field, since $`2 \cdot 2 = 0`
there.

In Mathlib, `Field α` is a field in this sense. Here `⁻¹` is a total
function, and by convention `0⁻¹ = 0`
({ref "junk-values"}[junk values] in chapter 2.1). Division is
multiplication by the inverse.

```lean
-- ℝ is a field, hence also a commutative ring
#check (inferInstance : Field ℝ)
#check (inferInstance : CommRing ℝ)

-- Division in a field
example (a : ℝ) (ha : a ≠ 0) : a * a⁻¹ = 1 :=
  mul_inv_cancel₀ ha

example : (0 : ℝ)⁻¹ = 0 := inv_zero

example (a b : ℝ) : a / b = a * b⁻¹ :=
  div_eq_mul_inv a b
```

The suffix `₀` marks a lemma for structures with a zero
(`GroupWithZero`); such lemmas need the hypothesis `a ≠ 0`.

## The integers mod n
%%%
tag := "zmod-ring"
number := false
%%%

`ZMod n`, the type ℤ/nℤ from {ref "pi-types"}[Dependent functions] in chapter 1.2, is a commutative ring for every `n`. So `CommRing (ZMod n)` is again a type that depends on `n`, and the instance is a function of `n`. A field it is only when `n` is prime. The field instance takes this fact as an instance argument `[Fact p.Prime]` ({ref "fact"}[Propositions as instances: `Fact`] in chapter 1.6), because instance search cannot prove primality on its own:

```lean
example (n : ℕ) : CommRing (ZMod n) := inferInstance
example (p : ℕ) [Fact p.Prime] : Field (ZMod p) :=
  inferInstance

-- 5 is the inverse of 3 in ℤ/7ℤ
example : (3 : ZMod 7) * 5 = 1 := by decide
-- ℤ/4ℤ has zero divisors, so it is no field
example : (2 : ZMod 4) * 2 = 0 := by decide
```

## Ordered rings
%%%
tag := "ordered-rings"
number := false
%%%

Ordered variants are mixins. A *mixin* is a `Prop`-valued class that
adds laws relating classes already present. The order comes from its
own class, and the mixin says that it is compatible with the ring
operations. `IsStrictOrderedRing α` contains `a ≤ b → a + c ≤ b + c`,
`0 ≤ 1`, `0 ≠ 1` and `0 < c → a < b → c * a < c * b`; *strict* refers
to the last law, with `<`.
- `[Ring α] [PartialOrder α] [IsOrderedRing α]` : an ordered ring.
- `[Field α] [LinearOrder α] [IsStrictOrderedRing α]` : a linearly
  ordered field (like `ℝ` or `ℚ`).

```lean
#check (inferInstance : LinearOrder ℝ)
#check (inferInstance : IsStrictOrderedRing ℝ)

example (a b c : ℝ) (h : a ≤ b) : a + c ≤ b + c := by
  linarith
```

So `ℝ` carries three instances, a field, a linear order and a strictly
ordered ring, and instance search combines them.

# Morphisms
%%%
tag := "morphisms"
%%%

A *group homomorphism* is a map $`f : G \to H` between groups with

$$`f(ab) = f(a) f(b) \qquad \text{for all } a, b \in G.`

Then $`f(e) = e` and $`f(a^{-1}) = f(a)^{-1}` follow: from
$`f(e) = f(e e) = f(e) f(e)` cancel $`f(e)`, and from
$`f(a^{-1}) f(a) = f(a^{-1} a) = f(e) = e` the inverse is unique. A
*monoid homomorphism* must preserve $`e` explicitly, since cancelling
is not available. A *ring homomorphism* preserves $`+`, $`\cdot` and
$`1`. The *kernel* of a group homomorphism $`f` is

$$`\ker f = \{a \in G : f(a) = e\},`

and for a ring homomorphism $`\ker f = \{a \in R : f(a) = 0\}`.

Examples:
- $`\exp : (\mathbb R, +) \to (\mathbb R_{>0}, \cdot)`, since
  $`e^{a+b} = e^a e^b`.
- The sign $`S_n \to \{\pm 1\}` of a permutation; its kernel is the
  group $`A_n` of even permutations.
- The reduction $`\mathbb Z \to \mathbb Z/n\mathbb Z`, a ring
  homomorphism with kernel $`n\mathbb Z`.

Mathlib uses bundled morphisms: structures carrying both the function
and the proofs of preservation, applied as functions through `DFunLike`
({ref "coercions-hierarchies"}[chapter 1.7]).

- `MonoidHom` (notation `→*`) : maps preserving `*` and `1`.
- `AddMonoidHom` (notation `→+`) : maps preserving `+` and `0`.
- `RingHom` (notation `→+*`) : maps preserving both `+`, `*`, `0`, `1`.

A group homomorphism in Mathlib is a `MonoidHom` between groups. The
lemmas `map_mul`, `map_one`, `map_inv`, `map_add`, `map_zero` hold for
every bundled morphism type (classes `MulHomClass`,
`MonoidHomClass`, `AddMonoidHomClass`), so the same name works for
`→*`, `→+` and `→+*`:

```lean
example {G H : Type*} [Group G] [Group H] (f : G →* H)
    (a b : G) : f (a * b) = f a * f b :=
  map_mul f a b

example {G H : Type*} [Group G] [Group H] (f : G →* H) :
    f 1 = 1 :=
  map_one f

example {G H : Type*} [Group G] [Group H] (f : G →* H)
    (a : G) : f a⁻¹ = (f a)⁻¹ :=
  map_inv f a

-- The inclusion ℤ → ℚ is a ring homomorphism
#check (Int.castRingHom ℚ : ℤ →+* ℚ)

-- A ring homomorphism preserves addition
example (f : ℤ →+* ℚ) (a b : ℤ) : f (a + b) = f a + f b :=
  map_add f a b

-- A ring homomorphism preserves multiplication
example (f : ℤ →+* ℚ) (a b : ℤ) : f (a * b) = f a * f b :=
  map_mul f a b

-- A ring homomorphism maps 0 to 0
example (f : ℤ →+* ℚ) : f 0 = 0 :=
  map_zero f

-- The sign, with values in the units of ℤ
#check (Equiv.Perm.sign : Equiv.Perm (Fin 3) →* ℤˣ)
example :
    Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 := by
  decide
```

The sign takes values in `ℤˣ`, the group of units of ℤ, which has the
two elements `1` and `-1`. The kernel of a monoid homomorphism is
`MonoidHom.ker`, that of a ring homomorphism `RingHom.ker`; both appear
in the next two sections.

# Substructures
%%%
tag := "substructures"
%%%

A *subgroup* of a group $`G` is a subset $`H \subseteq G` with

$$`e \in H, \qquad a, b \in H \Rightarrow ab \in H, \qquad a \in H \Rightarrow a^{-1} \in H.`

Examples: $`n\mathbb Z \subseteq \mathbb Z`; $`\{e\}` and $`G`; the
kernel of a homomorphism; the even permutations $`A_n \subseteq S_n`.

An intersection of subgroups is a subgroup. A union of two subgroups
in general is not: $`2 \in 2\mathbb Z` and $`3 \in 3\mathbb Z`, but
$`2 + 3 = 5 \notin 2\mathbb Z \cup 3\mathbb Z`. A subgroup $`N` is
*normal* if $`g N g^{-1} = N` for all $`g \in G`. In an abelian group
every subgroup is normal, and kernels are always normal: if
$`f(a) = e`, then $`f(g a g^{-1}) = f(g) e f(g)^{-1} = e`.

Mathlib provides types for substructures of algebraic objects:
- `Subgroup G` : a subgroup of `G`.
- `Subring R` : a subring of `R`.
- `Ideal R` : an ideal of a (commutative) ring `R`.

These are *bundled*: a `Subgroup G` is a structure consisting of a
carrier set together with three closure proofs (fields `one_mem'`,
`mul_mem'`, `inv_mem'`). In proofs one uses the lemmas `one_mem`,
`mul_mem`, `inv_mem`. They are stated for every type of sub-objects
(classes `OneMemClass`, `MulMemClass`, `InvMemClass`), so the same
names work for subgroups, submonoids and subrings. The dot notation
`H.mul_mem` works as well.

```lean
-- The trivial subgroup (just the identity)
example {G : Type*} [Group G] : Subgroup G :=
  ⊥

-- The whole group as a subgroup
example {G : Type*} [Group G] : Subgroup G :=
  ⊤

-- Membership
example {G : Type*} [Group G] (H : Subgroup G) (a b : G)
    (ha : a ∈ H) (hb : b ∈ H) : a * b ∈ H :=
  H.mul_mem ha hb

example {G : Type*} [Group G] (H : Subgroup G) {a b : G}
    (ha : a ∈ H) (hb : b ∈ H) : a⁻¹ * b ∈ H :=
  mul_mem (inv_mem ha) hb

example {G : Type*} [Group G] (H : Subgroup G) :
    (1 : G) ∈ H :=
  one_mem H
```

The kernel of `f : G →* H` is the subgroup `f.ker`, and it is normal:

```lean
example {G H : Type*} [Group G] [Group H] (f : G →* H)
    (a : G) : a ∈ f.ker ↔ f a = 1 :=
  MonoidHom.mem_ker

example {G H : Type*} [Group G] [Group H] (f : G →* H) :
    f.ker.Normal :=
  inferInstance
```

Subgroups with the same elements are equal (`Subgroup.ext`); see
{ref "ext-algebraic"}[the section on `ext`] below.

## Subgroups form a complete lattice
%%%
tag := "subgroup-lattice"
number := false
%%%

```lean
-- Subgroups form a complete lattice
#check (inferInstance : CompleteLattice (AddSubgroup ℤ))
```

In this lattice `⊥` is the trivial subgroup, `⊤` the whole group and
`H ⊓ K` the intersection. The join `H ⊔ K` is the subgroup generated by
`H ∪ K`, not the union (`Subgroup.closure_union`). Taking the generated
subgroup and taking the underlying set form a Galois connection,
`closure k ≤ K ↔ k ⊆ K` (`Subgroup.gi`, chapter
{ref "galois-connections"}[2.4]). So the order API of chapter 2.4
applies to subgroups, ideals and subrings.

# Quotient structures
%%%
tag := "quotients"
%%%

An *ideal* of a commutative ring $`R` is an additive subgroup
$`I \subseteq R` with $`r a \in I` for all $`r \in R` and $`a \in I`.
Examples: $`(n) = n\mathbb Z \subseteq \mathbb Z`; $`\{0\}` and $`R`;
the kernel of a ring homomorphism.

The *quotient ring* $`R/I` consists of the classes
$`a + I = \{a + x : x \in I\}`, with

$$`(a + I) + (b + I) = (a + b) + I, \qquad (a + I)(b + I) = ab + I.`

Two classes are equal, $`a + I = b + I`, if and only if
$`a - b \in I`; in particular $`a + I = 0 + I` if and only if
$`a \in I`. The map $`a \mapsto a + I` is a surjective ring
homomorphism $`R \to R/I` with kernel $`I`. Example:
$`\mathbb Z/(n) = \mathbb Z/n\mathbb Z`. In the same way, for a normal
subgroup $`N` of a group $`G`, the classes $`gN` form the quotient
group $`G/N`; normality is what makes $`(gN)(hN) = ghN` well defined.

In Mathlib, `Ideal R` is the type of ideals of `R`, and `Ideal.span s`
is the ideal generated by a set `s`. Given an ideal `I`, the
{ref "quotient-types"}[quotient] `R ⧸ I` is a ring; given a normal
subgroup `N` of a group `G`, `G ⧸ N` is a group. Normality is an
instance argument `[N.Normal]`.

```lean
-- The quotient of a group by a normal subgroup
example {G : Type*} [Group G] (N : Subgroup G)
    [N.Normal] : Group (G ⧸ N) :=
  inferInstance

-- The quotient of a commutative ring by an ideal
example (R : Type*) [CommRing R] (I : Ideal R) :
    CommRing (R ⧸ I) :=
  inferInstance

-- An ideal absorbs multiplication
example {R : Type*} [CommRing R] (I : Ideal R) (r : R)
    {a : R} (ha : a ∈ I) : r * a ∈ I :=
  I.mul_mem_left r ha
```

The quotient map is a ring homomorphism:

{docstring Ideal.Quotient.mk}

The two rules for equality of classes are `Ideal.Quotient.eq_zero_iff_mem`
and `Ideal.Quotient.eq`. In `ℤ ⧸ (6)`, the classes of `8` and `2` agree
because `6 ∣ 8 - 2`:

```lean
example {R : Type*} [CommRing R] (I : Ideal R) (a : R) :
    Ideal.Quotient.mk I a = 0 ↔ a ∈ I :=
  Ideal.Quotient.eq_zero_iff_mem

example {R : Type*} [CommRing R] (I : Ideal R) (x y : R) :
    Ideal.Quotient.mk I x = Ideal.Quotient.mk I y
      ↔ x - y ∈ I :=
  Ideal.Quotient.eq

example : Ideal.Quotient.mk (Ideal.span {(6 : ℤ)}) 8
    = Ideal.Quotient.mk _ 2 := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  norm_num
```

## The integers mod 6 as a quotient
%%%
tag := "zmod-six-quotient"
number := false
%%%

`ZMod n` is not defined as a quotient (see {ref "zmod-quotient"}[The integers mod 2] for the construction of `ZMod 2` by hand), but it is one up to isomorphism. `≃+*` denotes a ring isomorphism, a bijective ring homomorphism, and `Ideal.span {6}` is the ideal `6ℤ`. The kernel of the reduction `ℤ →+* ZMod 6` is this ideal:

```lean
#check (Int.quotientSpanNatEquivZMod 6 :
  ℤ ⧸ Ideal.span {(6 : ℤ)} ≃+* ZMod 6)

example : RingHom.ker (Int.castRingHom (ZMod 6))
    = Ideal.span {(6 : ℤ)} :=
  ZMod.ker_intCastRingHom 6
```

# The Chinese remainder theorem
%%%
tag := "chinese-remainder"
%%%

Ideals $`I, J` of a commutative ring $`R` are *coprime* if
$`I + J = R`, where $`I + J = \{a + b : a \in I, b \in J\}`. This
holds if and only if $`a + b = 1` for some $`a \in I`, $`b \in J`. In
$`\mathbb Z`, $`(m) + (n) = \mathbb Z` if and only if
$`\gcd(m, n) = 1`.

*Theorem* (Chinese remainder theorem). If $`I + J = R`, then

$$`R/(I \cap J) \cong R/I \times R/J, \qquad a + I \cap J \mapsto (a + I, a + J)`

is an isomorphism of rings.

Surjectivity says that the system $`z \equiv x \bmod I`,
$`z \equiv y \bmod J` has a solution; injectivity says that it is
unique modulo $`I \cap J`. Example:
$`\mathbb Z/15\mathbb Z \cong \mathbb Z/3\mathbb Z \times \mathbb Z/5\mathbb Z`,
and $`7 \mapsto (1, 2)`. The game's world *The Chinese Remainder
Theorem* proves existence and uniqueness of the solution.

## Sums and intersections of ideals in Lean
%%%
tag := "ideal-sums"
number := false
%%%

Ideals form a complete lattice, as subgroups do. In this lattice
$`I + J` is the supremum `I ⊔ J` and $`I \cap J` is the infimum
`I ⊓ J`; "coprime" reads `I ⊔ J = ⊤`. An ideal of `R` is a submodule
of `R` (`Ideal R` is defined as `Submodule R R`), so membership in
`I ⊔ J` and `I ⊓ J` is described by `Submodule.mem_sup` and
`Submodule.mem_inf`:

```lean
example {R : Type*} [CommRing R] (I J : Ideal R) (x : R) :
    x ∈ I ⊔ J ↔ ∃ y ∈ I, ∃ z ∈ J, y + z = x :=
  Submodule.mem_sup

example {R : Type*} [CommRing R] (I J : Ideal R) (x : R) :
    x ∈ I ⊓ J ↔ x ∈ I ∧ x ∈ J :=
  Submodule.mem_inf
```

## The Chinese remainder theorem in Lean
%%%
tag := "crt-lean"
number := false
%%%

Mathlib states the theorem for ideals and for `ZMod`:

```
Ideal.quotientInfEquivQuotientProd (I J : Ideal R)
    (coprime : IsCoprime I J) :
  R ⧸ I ⊓ J ≃+* (R ⧸ I) × R ⧸ J

ZMod.chineseRemainder (h : m.Coprime n) :
  ZMod (m * n) ≃+* ZMod m × ZMod n
```

The hypothesis `IsCoprime I J` says that `a + b = 1` for some
`a ∈ I` and `b ∈ J`; `Ideal.isCoprime_iff_sup_eq` turns it into
`I ⊔ J = ⊤`. The isomorphism for `ZMod` computes:

```lean
example {R : Type*} [CommRing R] (I J : Ideal R) :
    IsCoprime I J ↔ I ⊔ J = ⊤ :=
  Ideal.isCoprime_iff_sup_eq

example : ZMod.chineseRemainder
    (by norm_num : Nat.Coprime 3 5) 7 = (1, 2) := by
  decide
```

# The ext tactic for algebraic structures
%%%
tag := "ext-algebraic"
%%%

The `ext` tactic is very useful when proving equalities between algebraic
objects. For instance, two subgroups are equal if they have the same elements;
two morphisms are equal if they agree on all inputs. `ext` uses the
lemmas tagged `@[ext]`, e.g. `Subgroup.ext`, `MonoidHom.ext` and
`RingHom.ext`.

```lean
-- Two subgroups with the same carrier are equal
example {G : Type*} [Group G] (H K : Subgroup G)
    (h : ∀ g, g ∈ H ↔ g ∈ K) : H = K := by
  ext g
  exact h g

-- Two monoid homomorphisms agreeing everywhere are equal
example {G H : Type*} [Group G] [Group H] (f g : G →* H)
    (h : ∀ x, f x = g x) : f = g := by
  ext x
  exact h x

-- The same for ring homomorphisms
example {R S : Type*} [Ring R] [Ring S] (f g : R →+* S)
    (h : ∀ r, f r = g r) : f = g := by
  ext r
  exact h r
```

# Navigating the hierarchy
%%%
tag := "navigating-hierarchy"
%%%

When working with Mathlib's algebraic hierarchy, recall the
exploration commands introduced in the Lean chapter: `#check` for
types, `#print` for definitions and fields of typeclasses,
`inferInstance` and `#synth C α` for checking whether a given
instance exists, and `exact?` / `apply?` for lemma search.  In
addition:

- Look at `Mathlib.Algebra` and `Mathlib.GroupTheory` for the files
  relevant to the structure you are working with.
- Names read the conclusion left to right, hypotheses after `of`:
  `le_sup_left` (`a ≤ a ⊔ b`), `inv_inv` (`a⁻¹⁻¹ = a`), `le_of_lt`
  (`a < b → a ≤ b`).

```lean
-- Check what instances ℝ has
#check (inferInstance : Field ℝ)
#check (inferInstance : LinearOrder ℝ)
#check (inferInstance : AddCommGroup ℝ)
#synth Field ℝ
#synth CommRing (ZMod 6)

-- A general proof that works for any commutative ring
example {R : Type*} [CommRing R] (a b : R) :
    (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
  ring

-- Clearing denominators
example (x : ℝ) (hx : x ≠ 0) :
    1 / x + 1 = (1 + x) / x := by
  field_simp
```

The `ring` tactic is a decision procedure that closes goals that are
identities in commutative (semi)rings. Similarly, `group` works for group
identities, and `field_simp` helps simplify field expressions involving
division.
