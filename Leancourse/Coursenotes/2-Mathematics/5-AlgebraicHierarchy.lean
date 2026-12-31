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

This chapter is read in one lecture after the Galois connections of
{ref "orders-and-lattices"}[chapter 2.4]. The lab works in the game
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

*Definition* (monoid). A _monoid_ is a set $`M` with an operation
$`\cdot` and an element $`e \in M` such that

$$`\forall a, b, c \in M:\quad (a \cdot b) \cdot c = a \cdot (b \cdot c), \qquad e \cdot a = a = a \cdot e.`

*Definition* (commutative monoid). A monoid $`M` is _commutative_ if
$`\forall a, b \in M:\; a \cdot b = b \cdot a`.

*Examples.* $`(\mathbb N, +, 0)`, $`(\mathbb Z, \cdot, 1)`, and the
maps $`X \to X` under composition, with $`\mathrm{id}_X` as neutral
element. The last one is not commutative as soon as $`X` has two
elements.

*In Lean.* At the bottom of Mathlib's hierarchy sit the basic operation typeclasses:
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
#synth AddCommMonoid ℕ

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

*Definition* (group). A _group_ is a monoid $`G` with a map
$`a \mapsto a^{-1}` such that

$$`\forall a \in G:\quad a^{-1} \cdot a = e.`

*Lemma.* $`\forall a \in G:\; a \cdot a^{-1} = e`. Only the left inverse is
an axiom.

*Remark.* Written out, a group has four axioms: $`(a \cdot b) \cdot c = a \cdot (b \cdot c)`,
$`e \cdot a = a`, $`a \cdot e = a`, $`a^{-1} \cdot a = e`. The axiom $`a \cdot e = a` follows
from the other three. The game's world *Group Axioms* works with these
three only and proves $`a \cdot e = a` and $`a \cdot a^{-1} = e` from them.

*Definition* (commutative group). A group $`G` is _commutative_ if
$`\forall a, b \in G:\; a \cdot b = b \cdot a`.

*Definition* (unit). An element $`u` of a monoid $`M` is a _unit_ if
$`\exists\, v \in M:\; u \cdot v = e \wedge v \cdot u = e`. The units form the set
$`M^\times`.

*Lemma.* $`M^\times` is a group under the multiplication of $`M`.

*Examples.*
- $`(\mathbb Z, +, 0)`, commutative.
- The units $`R^\times` of a ring $`R` (units of the monoid
  $`(R, \cdot, 1)`). For a field, $`K^\times = K \setminus \{0\}`,
  e.g. $`\mathbb Q^\times = \mathbb Q \setminus \{0\}`.
- The permutations $`S_n` of $`\{1, \dots, n\}` under composition. For
  $`n \ge 3` it is not commutative.

*In Lean.*
- `Group α` : multiplicative group (inverse written `a⁻¹`, typed `\inv` or `\-1`).
- `AddGroup α` : additive group (inverse written `-a`).
- `CommGroup α`, `AddCommGroup α` : commutative versions.

`Group G` extends `Monoid G`. Its fields are therefore `mul_assoc`,
`one_mul`, `mul_one` (from the monoid) and `inv_mul_cancel`
(`#print Group` lists them). Mathlib asks for `mul_one` although it
follows from the other three; `mul_inv_cancel` is a theorem. The game
works with a class `WeakGroup` that drops `mul_one` as well, so that
its fields are exactly the three axioms above.

The units of a monoid `M` form the type `Mˣ` (`Units M`). An element of
`Mˣ` is a structure: an element `val` of `M`, an element `inv`, and the
proofs `val * inv = 1` and `inv * val = 1`. The coercion
`Mˣ → M` forgets the inverse. The permutations of a type `α` form the
group `Equiv.Perm α`, with composition as multiplication:

```lean
#synth CommGroup ℚˣ
#synth Group (Equiv.Perm (Fin 3))

-- A unit of ℚ is not zero
example (x : ℚˣ) : (x : ℚ) ≠ 0 := x.ne_zero

-- S₃ is not commutative
example : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2
    ≠ Equiv.swap 1 2 * Equiv.swap 0 1 := by
  decide
```

Computing in a general group uses the lemmas of the class, or the
tactic `group`, which proves every identity that holds in all groups:

```lean
-- ℤ is an additive commutative group
#synth AddCommGroup ℤ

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

*Definition* (ring). A _ring_ is a commutative group $`(R, +, 0)`, with
inverse $`a \mapsto -a`, together with an operation $`\cdot` and an
element $`1 \in R` such that $`(R, \cdot, 1)` is a monoid and

$$`\begin{gathered} \forall a, b, c \in R:\quad a \cdot (b + c) = a \cdot b + a \cdot c, \qquad (a + b) \cdot c = a \cdot c + b \cdot c, \\ 0 \cdot a = 0 = a \cdot 0. \end{gathered}`

*Definition* (commutative ring). A ring $`R` is _commutative_ if
$`\forall a, b \in R:\; a \cdot b = b \cdot a`.

*Examples.* $`\mathbb Z`, $`\mathbb Z/n\mathbb Z`, the polynomials
$`\mathbb R[x]`. The $`2 \times 2` matrices over $`\mathbb Z` form a
ring that is not commutative.

*Remark.* Textbooks omit $`0 \cdot a = 0 = a \cdot 0`: in a ring it
follows from the other axioms. Mathlib keeps it as an axiom
(`zero_mul`, `mul_zero`) because `Ring` extends `Semiring`, where there
is no $`-a` and it does not follow.

*Lemma.* $`\forall a, b \in R:\; (-a) \cdot b = -(a \cdot b) \;\wedge\; a \cdot (-b) = -(a \cdot b)`
(`neg_mul`, `mul_neg`).

*In Lean.*
- `Ring α` : a (unital) ring.
- `CommRing α` : a commutative ring.

The axioms of `Ring` are the lemmas `add_assoc`, `add_comm`,
`zero_add`, `neg_add_cancel`, `mul_assoc`, `one_mul`, `mul_one`,
`mul_add`, `add_mul`, `zero_mul` and `mul_zero` (among a few more
fields, such as `add_zero`). The game's world *Rings* takes the first
nine as rules and proves `zero_mul` and `mul_zero` from them.
`neg_mul`, for instance, is a lemma. The tactic `ring` proves
identities that hold in all commutative (semi)rings.

```lean
#synth CommRing ℤ
#synth Ring (Matrix (Fin 2) (Fin 2) ℤ)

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

*Definition* (field). A _field_ is a commutative ring $`K` with
$`\exists\, x, y \in K:\; x \ne y` and a map $`a \mapsto a^{-1}` such
that

$$`\forall a \in K:\quad a \ne 0 \;\Rightarrow\; a \cdot a^{-1} = 1, \qquad 0^{-1} = 0.`

*Remark.* Textbooks ask for $`0 \ne 1` (equivalent to
$`\exists\, x \ne y`) and an inverse for each $`a \ne 0`;
$`0^{-1} = 0` is a convention that makes $`a \mapsto a^{-1}` total
({ref "junk-values"}[junk values] in chapter 2.1).

*Lemma.* A field has no zero divisors:
$`\forall a, b \in K:\; a \cdot b = 0 \Rightarrow a = 0 \vee b = 0`.

*Examples.* $`\mathbb Q`, $`\mathbb R`, $`\mathbb C`, and
$`\mathbb Z/p\mathbb Z` for a prime $`p`.

*Non-example.* $`\mathbb Z/4\mathbb Z`, since $`2 \cdot 2 = 0` there.

*In Lean.* `Field α` is a field in this sense: its fields include
`mul_inv_cancel` (for `a ≠ 0`), `inv_zero` and `exists_pair_ne`
(from `Nontrivial`). Division is multiplication by the inverse.

```lean
-- ℝ is a field, hence also a commutative ring
#synth Field ℝ
#synth CommRing ℝ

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

*Proposition.* $`\mathbb Z/n\mathbb Z` is a field if and only if $`n`
is prime.

*In Lean.* `ZMod n`, the type ℤ/nℤ from {ref "pi-types"}[Dependent functions] in chapter 1.2, is a commutative ring for every `n`. So `CommRing (ZMod n)` is again a type that depends on `n`, and the instance is a function of `n`. The field instance takes this fact as an instance argument `[Fact p.Prime]` ({ref "fact"}[Propositions as instances: `Fact`] in chapter 1.6), because instance search cannot prove primality on its own:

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

*Definition* (ordered ring). A ring $`R` with a partial order $`\le`
is _ordered_ if $`0 \le 1` and

$$`\forall a, b, c \in R:\quad a \le b \Rightarrow a + c \le b + c, \qquad 0 \le c \wedge a \le b \;\Rightarrow\; c \cdot a \le c \cdot b \;\wedge\; a \cdot c \le b \cdot c.`

*Definition* (strictly ordered ring). A ring $`R` with a partial
order $`\le` is _strictly ordered_ if it satisfies the first two laws
of an ordered ring ($`0 \le 1` and $`a \le b \Rightarrow a + c \le b + c`)
and

$$`\begin{gathered} \exists\, x, y \in R:\; x \ne y, \qquad \forall a, b, c \in R:\quad a + b \le a + c \Rightarrow b \le c, \\ 0 < c \wedge a < b \;\Rightarrow\; c \cdot a < c \cdot b \;\wedge\; a \cdot c < b \cdot c. \end{gathered}`

*Remark.* _Strict_ refers to the last law, with $`<`. Every strictly
ordered ring is ordered (`IsStrictOrderedRing.toIsOrderedRing`).

*Example.* $`\mathbb C` with $`z \le w :\Leftrightarrow \operatorname{Re} z \le \operatorname{Re} w \wedge \operatorname{Im} z = \operatorname{Im} w` is a strictly ordered ring; $`i` and $`0` are incomparable. No _linear_ order makes $`\mathbb C` an ordered ring: there $`a \cdot a \ge 0` for all $`a`, so $`-1 = i \cdot i \ge 0` and $`1 = 1 \cdot 1 \ge 0`; adding $`1` to $`-1 \ge 0` gives $`0 \ge 1`, so $`0 = 1`.
In Mathlib this order is `Complex.partialOrder`, an instance only after
`open scoped ComplexOrder`:

```lean
open scoped ComplexOrder in
#synth IsStrictOrderedRing ℂ
```

*In Lean.* Ordered variants are mixins. A _mixin_ is a `Prop`-valued
class that adds laws relating classes already present. The order comes
from its own class, and the mixin says that it is compatible with the
ring operations. `IsStrictOrderedRing α` has the conditions above as
fields (`add_le_add_left`, `le_of_add_le_add_left`, `zero_le_one`,
`exists_pair_ne`, `mul_lt_mul_of_pos_left`, `mul_lt_mul_of_pos_right`).
- `[Ring α] [PartialOrder α] [IsOrderedRing α]` : an ordered ring.
- `[Field α] [LinearOrder α] [IsStrictOrderedRing α]` : a linearly
  ordered field (like `ℝ` or `ℚ`).

```lean
#synth LinearOrder ℝ
#synth IsStrictOrderedRing ℝ

example (a b c : ℝ) (h : a ≤ b) : a + c ≤ b + c := by
  linarith
```

So `ℝ` carries three instances, a field, a linear order and a strictly
ordered ring, and instance search combines them.

# Morphisms
%%%
tag := "morphisms"
%%%

*Definition* (monoid homomorphism). A map $`f : M \to N` between
monoids is a _monoid homomorphism_ if

$$`f(e) = e, \qquad \forall a, b \in M:\; f(a \cdot b) = f(a) \cdot f(b).`

*Definition* (group homomorphism). A _group homomorphism_ is a monoid
homomorphism between groups.

*Lemma.* Let $`f : G \to H` be a map between groups with
$`\forall a, b \in G:\; f(a \cdot b) = f(a) \cdot f(b)`. Then $`f(e) = e` and
$`\forall a \in G:\; f(a^{-1}) = f(a)^{-1}`.

*Proof.* From $`f(e) = f(e \cdot e) = f(e) \cdot f(e)` cancel $`f(e)`. From
$`f(a^{-1}) \cdot f(a) = f(a^{-1} \cdot a) = f(e) = e` and uniqueness of inverses,
$`f(a^{-1}) = f(a)^{-1}`.

*Remark.* So between groups $`f(e) = e` is redundant, and textbooks
define a group homomorphism by $`f(a \cdot b) = f(a) \cdot f(b)` alone. Between
monoids it is not redundant, since cancelling is not available.

*Definition* (ring homomorphism). A map $`f : R \to S` between rings
is a _ring homomorphism_ if it is a monoid homomorphism
$`(R, \cdot, 1) \to (S, \cdot, 1)` and a monoid homomorphism
$`(R, +, 0) \to (S, +, 0)`.

*Definition* (kernel). The _kernel_ of a group homomorphism
$`f : G \to H` is

$$`\ker f = \{a \in G : f(a) = e\},`

and for a ring homomorphism $`f : R \to S` it is
$`\ker f = \{a \in R : f(a) = 0\}`.

*Examples.*
- $`\exp : (\mathbb R, +) \to (\mathbb R_{>0}, \cdot)`, since
  $`e^{a+b} = e^a \cdot e^b`.
- The sign $`S_n \to \{\pm 1\}` of a permutation; its kernel is the
  group $`A_n` of even permutations.
- The reduction $`\mathbb Z \to \mathbb Z/n\mathbb Z`, a ring
  homomorphism with kernel $`n\mathbb Z`.

*In Lean.* Mathlib uses bundled morphisms: structures carrying both the function
and the proofs of preservation, applied as functions through `DFunLike`
({ref "coercions-hierarchies"}[chapter 1.7]).

- `MonoidHom` (notation `→*`) : maps preserving `*` and `1`.
- `AddMonoidHom` (notation `→+`) : maps preserving `+` and `0`.
- `RingHom` (notation `→+*`) : maps preserving `+`, `*`, `0`, `1`.

A `MonoidHom` has the fields `map_one'` and `map_mul'`, a `RingHom`
moreover `map_zero'` and `map_add'`. A group homomorphism in Mathlib is
a `MonoidHom` between groups, as in the definition above; `map_inv` is
a lemma. The lemmas `map_mul`, `map_one`, `map_inv`, `map_add`, `map_zero` hold for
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

*Definition* (submonoid). A subset $`H \subseteq M` of a monoid $`M`
is a _submonoid_ if

$$`e \in H, \qquad \forall a, b \in H:\; a \cdot b \in H.`

*Definition* (subgroup). A submonoid $`H` of a group $`G` is a
_subgroup_ if

$$`\forall a \in H:\; a^{-1} \in H.`

*Example.* $`\mathbb N` is a submonoid of $`(\mathbb Z, +, 0)`, but no
subgroup.

*Examples.* $`n\mathbb Z \subseteq \mathbb Z`; $`\{e\}` and $`G`; the
kernel of a homomorphism; the even permutations $`A_n \subseteq S_n`.

*Lemma.* An intersection of subgroups is a subgroup.

*Non-example.* A union of two subgroups in general is not a subgroup:
$`2 \in 2\mathbb Z` and $`3 \in 3\mathbb Z`, but
$`2 + 3 = 5 \notin 2\mathbb Z \cup 3\mathbb Z`.

*Definition* (normal subgroup). A subgroup $`N` of $`G` is _normal_ if

$$`\forall n \in N,\; g \in G:\quad g \cdot n \cdot g^{-1} \in N.`

*Remark.* Equivalently, $`\forall g \in G:\; g \cdot N \cdot g^{-1} = N`. In
Mathlib this is the class `Subgroup.Normal` with the single field
`conj_mem`.

*Lemma.* In a commutative group every subgroup is normal. The kernel of a
group homomorphism is a normal subgroup.

*Proof.* In a commutative group $`g \cdot n \cdot g^{-1} = n`. For the kernel: if
$`f(a) = e`, then $`f(g \cdot a \cdot g^{-1}) = f(g) \cdot e \cdot f(g)^{-1} = e`.

*In Lean.* Mathlib provides types for substructures of algebraic objects:
- `Subgroup G` : a subgroup of `G`.
- `Subring R` : a subring of `R`.
- `Ideal R` : an ideal of a (commutative) ring `R`.

These are *bundled*: a `Subgroup G` extends a `Submonoid G`, a carrier
set with the closure proofs `one_mem'` and `mul_mem'`, by the field
`inv_mem'`. In proofs one uses the lemmas `one_mem`,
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
#synth CompleteLattice (AddSubgroup ℤ)
```

*Definition* (generated subgroup). For a subset $`k \subseteq G`, the
_subgroup generated by_ $`k` is the intersection of all subgroups
containing $`k`:

$$`\langle k \rangle = \bigcap \{K : K \text{ subgroup of } G,\; k \subseteq K\}.`

By the lemma on intersections it is a subgroup, the smallest one
containing $`k`. In Mathlib it is `Subgroup.closure k`, defined as
`sInf {K | k ⊆ K}`.

*Proposition.* For a subset $`k` and a subgroup $`K` of $`G`:
$`\langle k \rangle \subseteq K \;\Leftrightarrow\; k \subseteq K`.
So taking the generated subgroup and taking the underlying set form a
Galois connection (`Subgroup.gi`, chapter
{ref "galois-connections"}[2.4]).

*In Lean.* In the lattice `Subgroup G`, `⊥` is the trivial subgroup,
`⊤` the whole group and `H ⊓ K` the intersection. The join `H ⊔ K` is
the subgroup generated by `H ∪ K`, not the union
(`Subgroup.closure_union`). So the order API of chapter 2.4 applies to
subgroups, ideals and subrings.

# Quotient structures
%%%
tag := "quotients"
%%%

*Definition* (ideal). A submonoid $`I` of $`(R, +, 0)`, for a
commutative ring $`R`, is an _ideal_ if

$$`\forall r \in R,\; a \in I:\quad r \cdot a \in I.`

*Remark.* Then $`-a = (-1) \cdot a \in I`, so $`I` is an additive
subgroup, as in the textbook definition. In Mathlib, `Ideal R` is
`Submodule R R`: a submodule extends an additive submonoid by exactly
this condition, with the ring multiplication $`r \cdot a` as scalar
multiplication `r • a`.

*Examples.* $`(n) = n\mathbb Z \subseteq \mathbb Z`; $`\{0\}` and
$`R`; the kernel of a ring homomorphism.

*Definition* (quotient ring). Let $`I` be an ideal of $`R`. The
relation $`a \sim b :\Leftrightarrow a - b \in I` is an equivalence
relation. The _quotient ring_ $`R/I` is the set of its classes
$`a + I = \{a + x : x \in I\}`, with

$$`(a + I) + (b + I) = (a + b) + I, \qquad (a + I) \cdot (b + I) = a \cdot b + I.`

*Lemma.* These operations are well defined, and $`R/I` is a
commutative ring. For $`a, b \in R`:

$$`\begin{gathered} a + I = b + I \;\Leftrightarrow\; a - b \in I, \\ \text{in particular} \quad a + I = 0 \;\Leftrightarrow\; a \in I. \end{gathered}`

The map $`a \mapsto a + I` is a surjective ring homomorphism
$`R \to R/I` with kernel $`I`.

*Example.* $`\mathbb Z/(n) = \mathbb Z/n\mathbb Z`.

*Definition* (quotient group). Let $`N` be a normal subgroup of $`G`.
The _quotient group_ $`G/N` is the set of classes $`g \cdot N` of the
equivalence relation $`a \sim b :\Leftrightarrow a^{-1} \cdot b \in N`, with
$`(g \cdot N) \cdot (h \cdot N) = (g \cdot h) \cdot N`.

*Lemma.* This multiplication is well defined, and $`G/N` is a group.
Normality is what makes it well defined.

*In Lean.* `Ideal R` is the type of ideals of `R`, and `Ideal.span s`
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

*Definition* (ring isomorphism). A bijection $`f : R \to S` between
rings is a _ring isomorphism_ if
$`\forall a, b \in R:\; f(a + b) = f(a) + f(b) \wedge f(a \cdot b) = f(a) \cdot f(b)`.

*Remark.* Then $`f(0) = 0` and $`f(1) = 1` follow, so a ring
isomorphism is the same as a bijective ring homomorphism. In Mathlib,
`R ≃+* S` (`RingEquiv`) is a bijection `R ≃ S` with the fields
`map_mul'` and `map_add'`.

*In Lean.* `ZMod n` is not defined as a quotient (see {ref "zmod-quotient"}[The integers mod 2] for the construction of `ZMod 2` by hand), but it is one up to a ring isomorphism. `Ideal.span {6}` is the ideal `6ℤ`. The kernel of the reduction `ℤ →+* ZMod 6` is this ideal:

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

*Definition* (sum of ideals). For ideals $`I, J` of a commutative
ring $`R`, $`I + J = \{a + b : a \in I,\; b \in J\}`.

*Lemma.* $`I + J` is an ideal, the smallest one containing
$`I \cup J`.

*Definition* (coprime ideals). Ideals $`I, J` of $`R` are _coprime_ if
$`I + J = R`, that is, $`\exists\, a \in I,\; b \in J:\; a + b = 1`.

*Example.* In $`\mathbb Z`:
$`(m) + (n) = \mathbb Z \;\Leftrightarrow\; \gcd(m, n) = 1`.

*Theorem* (Chinese remainder theorem). If $`I + J = R`, then the
following map is a ring isomorphism:

$$`R/(I \cap J) \;\cong\; R/I \times R/J, \qquad a + I \cap J \;\mapsto\; (a + I,\; a + J).`

*Remark.* Surjectivity says that for all $`x, y \in R` the system
$`z \equiv x \bmod I`, $`z \equiv y \bmod J` has a solution;
injectivity says that it is unique modulo $`I \cap J`.

*Example.*
$`\mathbb Z/15\mathbb Z \cong \mathbb Z/3\mathbb Z \times \mathbb Z/5\mathbb Z`,
and $`7 \mapsto (1, 2)`.

The game's world *The Chinese Remainder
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

The hypothesis `IsCoprime I J` is Mathlib's general notion for
elements `x, y` of a commutative semiring, `∃ a b, a * x + b * y = 1`,
applied to the semiring of ideals of `R`; `Ideal.isCoprime_iff_sup_eq`
turns it into `I ⊔ J = ⊤`. The isomorphism for `ZMod` computes:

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
`#synth C α` for checking whether a given instance exists and
which one Lean finds, and `exact?` / `apply?` for lemma search.  In
addition:

- Look at `Mathlib.Algebra` and `Mathlib.GroupTheory` for the files
  relevant to the structure you are working with.
- Names read the conclusion left to right, hypotheses after `of`:
  `le_sup_left` (`a ≤ a ⊔ b`), `inv_inv` (`a⁻¹⁻¹ = a`), `le_of_lt`
  (`a < b → a ≤ b`).

```lean
-- Check what instances ℝ has
#synth Field ℝ
#synth LinearOrder ℝ
#synth AddCommGroup ℝ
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
