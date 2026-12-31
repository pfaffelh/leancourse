import VersoSlides
import Slides.Live
import Verso.Doc.Concrete
import Mathlib

open VersoSlides
open VersoLive

set_option pp.rawOnError true

/-
Deck for the chapter "The Algebraic Hierarchy in Mathlib" of part 2
(Mathematics), read in one lecture after the Galois connections of
deck `2-4-OrdersLattices`. It follows the chapter section by
section: monoids, groups, rings and fields, morphisms, substructures,
quotients, ideals and the Chinese remainder theorem, `ext`, navigating
the hierarchy. Each notion has a slide with the mathematical
definition, then the Lean side. It matches the worlds Group Axioms to
The Chinese Remainder Theorem of the game "Orders and Algebra".
-/

namespace SlidesAlgebra

#doc (Slides) "The algebraic hierarchy" =>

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

# Monoids

:::::class "thm"
::::vstack
*Definition (monoid).* A _monoid_ is a set $`M` with an operation $`\cdot` and an element $`e \in M` such that

$$`\forall a, b, c \in M:\quad (a \cdot b) \cdot c = a \cdot (b \cdot c), \qquad e \cdot a = a = a \cdot e.`
::::
:::::

:::::class "thm"
::::vstack
*Definition (commutative monoid).* A monoid $`M` is _commutative_ if $`\forall a, b \in M:\; a \cdot b = b \cdot a`.
::::
:::::

*Examples.* $`(\mathbb N, +, 0)`, $`(\mathbb Z, \cdot, 1)`, the maps $`X \to X` under composition with $`\mathrm{id}_X`.

# Monoids in Lean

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
#synth AddCommMonoid ℕ
example (a b c : ℕ) : a + b + c = a + (b + c) :=
  add_assoc a b c
```

# Groups

:::::class "thm"
::::vstack
*Definition (group).* A _group_ is a monoid $`G` with a map $`a \mapsto a^{-1}` such that

$$`\forall a \in G:\quad a^{-1} \cdot a = e.`
::::
:::::

:::::class "thm"
::::vstack
*Lemma.* $`\forall a \in G:\; a \cdot a^{-1} = e`. Only the left inverse is an axiom.
::::
:::::

*Remark.* Written out: $`(a \cdot b) \cdot c = a \cdot (b \cdot c)`, $`e \cdot a = a`, $`a \cdot e = a`, $`a^{-1} \cdot a = e`. The game's own class `WeakGroup` (not Mathlib's `Group`) drops $`a \cdot e = a`; it follows from the other three axioms.

:::::class "thm"
::::vstack
*Definition (commutative group).* A group $`G` is _commutative_ if $`\forall a, b \in G:\; a \cdot b = b \cdot a`.
::::
:::::

*Examples.* $`(\mathbb Z, +, 0)`; the units $`R^\times` of a ring, e.g. $`\mathbb Q^\times = \mathbb Q \setminus \{0\}`; the permutations $`S_n` of $`\{1, \dots, n\}` under composition, not commutative for $`n \ge 3`.

:::notes
The definition is Mathlib's `Group`: `mul_assoc`, `one_mul`, `mul_one`, `inv_mul_cancel`. The game's world Group Axioms starts from three of them, without `mul_one` (class `WeakGroup`), and proves both right-hand versions.
:::

# Groups in Lean

`Group G` extends `Monoid G`, so its fields are {name}`mul_assoc`, {name}`one_mul`, {name}`mul_one` and {name}`inv_mul_cancel`. {name}`mul_inv_cancel` is a theorem. The game's `WeakGroup` drops `mul_one` as well. Commutative groups are `CommGroup G` and `AddCommGroup G`.

```live -panel -stretch
#synth CommGroup ℚˣ
#synth Group (Equiv.Perm (Fin 3))

example : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2
    ≠ Equiv.swap 1 2 * Equiv.swap 0 1 := by
  decide
```

# Computing in a group

```live -panel -stretch
example {G : Type*} [Group G] (a : G) : a * a⁻¹ = 1 :=
  mul_inv_cancel a

example {G : Type*} [Group G] (a b : G) :
    (a * b)⁻¹ = b⁻¹ * a⁻¹ :=
  mul_inv_rev a b

example {G : Type*} [Group G] (a b : G) :
    (a * b)⁻¹ * a = b⁻¹ := by
  group
```

The tactic `group` proves identities that hold in every group.

:::class "key"
A lemma proved for `[Group G]` applies to every group in Mathlib.
:::

# Rings

:::::class "thm"
::::vstack
*Definition (ring).* A _ring_ is a commutative group $`(R, +, 0)`, with inverse $`a \mapsto -a`, together with an operation $`\cdot` and an element $`1 \in R` such that $`(R, \cdot, 1)` is a monoid and

$$`\begin{gathered} \forall a, b, c \in R:\quad a \cdot (b + c) = a \cdot b + a \cdot c, \qquad (a + b) \cdot c = a \cdot c + b \cdot c, \\ 0 \cdot a = 0 = a \cdot 0. \end{gathered}`
::::
:::::

:::::class "thm"
::::vstack
*Definition (commutative ring).* A ring $`R` is _commutative_ if $`\forall a, b \in R:\; a \cdot b = b \cdot a`.
::::
:::::

*Examples.* $`\mathbb Z`, $`\mathbb Z/n\mathbb Z`, $`\mathbb R[x]`; the $`2 \times 2` matrices over $`\mathbb Z` form a ring that is not commutative.

# Zero and negation in a ring

*Remark.* Textbooks omit $`0 \cdot a = 0 = a \cdot 0`: in a ring it follows from the other axioms. Mathlib keeps it as an axiom ({name}`zero_mul`, {name}`mul_zero`) because `Ring` extends `Semiring`, where there is no $`-a` and it does not follow.

:::::class "thm"
::::vstack
*Lemma.* $`\forall a, b \in R:\; (-a) \cdot b = -(a \cdot b) \;\wedge\; a \cdot (-b) = -(a \cdot b)`. These are theorems ({name}`neg_mul`, {name}`mul_neg`).
::::
:::::

# Rings in Lean

`Ring R`, `CommRing R`. The axioms are the lemmas {name}`add_assoc`, {name}`add_comm`, {name}`zero_add`, {name}`neg_add_cancel`, {name}`mul_assoc`, {name}`one_mul`, {name}`mul_one`, {name}`mul_add`, {name}`add_mul`, {name}`zero_mul`, {name}`mul_zero`.

```live -panel -stretch
#synth CommRing ℤ
#synth Ring (Matrix (Fin 2) (Fin 2) ℤ)

example {R : Type*} [CommRing R] (a b : R) :
    (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
  ring
```

`ring` proves identities that hold in all commutative (semi)rings.

# Fields

:::::class "thm"
::::vstack
*Definition (field).* A _field_ is a commutative ring $`K` with $`\exists\, x, y \in K:\; x \ne y` and a map $`a \mapsto a^{-1}` such that

$$`\forall a \in K:\quad a \ne 0 \;\Rightarrow\; a \cdot a^{-1} = 1, \qquad 0^{-1} = 0.`
::::
:::::

*Remark.* Textbooks ask for $`0 \ne 1` (equivalent to $`\exists\, x \ne y`) and an inverse for each $`a \ne 0`; $`0^{-1} = 0` is a convention that makes $`a \mapsto a^{-1}` total.

:::::class "thm"
::::vstack
*Lemma.* A field has no zero divisors: $`\forall a, b \in K:\; a \cdot b = 0 \Rightarrow a = 0 \vee b = 0`.
::::
:::::

*Examples.* $`\mathbb Q`, $`\mathbb R`, $`\mathbb C`, and $`\mathbb Z/p\mathbb Z` for a prime $`p`. Not a field: $`\mathbb Z/4\mathbb Z`, since $`2 \cdot 2 = 0` there.

# Fields in Lean

`Field K`. Here `⁻¹` is a total function, with `0⁻¹ = 0` by convention (chapter 2.1). Lemmas about inverses need `a ≠ 0`; the suffix `₀` marks them (structures with a zero, `GroupWithZero`).

```live -panel -stretch
example (a : ℝ) (ha : a ≠ 0) : a * a⁻¹ = 1 :=
  mul_inv_cancel₀ ha

example : (0 : ℝ)⁻¹ = 0 := inv_zero

example (a b : ℝ) : a / b = a * b⁻¹ :=
  div_eq_mul_inv a b
```

# The integers mod n

*Proposition.* $`\mathbb Z/n\mathbb Z` is a field if and only if $`n` is prime.

In Lean, `ZMod n` is a commutative ring for every `n`. Instance search cannot prove primality, so the field instance asks for `[Fact p.Prime]` (chapter 1.6).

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

:::::class "thm"
::::vstack
*Definition (ordered ring).* A ring with a partial order $`\le` is _ordered_ if $`0 \le 1` and for all $`a, b, c`: $`a \le b \Rightarrow a + c \le b + c`; $`0 \le c \wedge a \le b \Rightarrow c \cdot a \le c \cdot b \wedge a \cdot c \le b \cdot c`.
::::
:::::

:::::class "thm"
::::vstack
*Definition (strictly ordered ring).* A ring with a partial order is _strictly ordered_ if it satisfies the first two laws of an ordered ring and $`\exists\, x \ne y`; $`a + b \le a + c \Rightarrow b \le c`; $`0 < c \wedge a < b \Rightarrow c \cdot a < c \cdot b \wedge a \cdot c < b \cdot c`.
::::
:::::

*Remark.* Every strictly ordered ring is ordered.

*Example.* $`\mathbb C` with $`z \le w :\Leftrightarrow \operatorname{Re} z \le \operatorname{Re} w \wedge \operatorname{Im} z = \operatorname{Im} w` is a strictly ordered ring; $`i` and $`0` are incomparable. No _linear_ order makes $`\mathbb C` an ordered ring: there $`a \cdot a \ge 0` for all $`a`, so $`-1 = i \cdot i \ge 0` and $`1 = 1 \cdot 1 \ge 0`; adding $`1` to $`-1 \ge 0` gives $`0 \ge 1`, so $`0 = 1`.

# Ordered rings in Lean

In Lean the order is a separate class. `IsStrictOrderedRing ℝ` is a `Prop`-valued class with these conditions as fields.

```live -panel -stretch
#synth LinearOrder ℝ
#synth IsStrictOrderedRing ℝ

example (a b c : ℝ) (h : a ≤ b) : a + c ≤ b + c := by
  linarith
```

:::class "key"
`ℝ` is a field, a linear order, and a strictly ordered ring: three instances, combined by instance search.
:::

# Homomorphisms

:::::class "thm"
::::vstack
*Definition (monoid homomorphism).* A map $`f : M \to N` between monoids is a _monoid homomorphism_ if

$$`f(e) = e, \qquad \forall a, b \in M:\; f(a \cdot b) = f(a) \cdot f(b).`
::::
:::::

:::::class "thm"
::::vstack
*Definition (group homomorphism).* A _group homomorphism_ is a monoid homomorphism between groups.
::::
:::::

:::::class "thm"
::::vstack
*Lemma.* For a group homomorphism, $`\forall a \in G:\; f(a^{-1}) = f(a)^{-1}`. Moreover $`f(e) = e` already follows from $`f(a \cdot b) = f(a) \cdot f(b)`, which is the textbook definition.
::::
:::::

:::::class "thm"
::::vstack
*Definition (ring homomorphism).* A map $`f : R \to S` between rings is a _ring homomorphism_ if it is a monoid homomorphism $`(R, \cdot, 1) \to (S, \cdot, 1)` and $`(R, +, 0) \to (S, +, 0)`.
::::
:::::

# Kernels

:::::class "thm"
::::vstack
*Definition (kernel).* The _kernel_ of a group homomorphism $`f : G \to H` is $`\ker f = \{a \in G : f(a) = e\}`; for a ring homomorphism it is $`\{a : f(a) = 0\}`.
::::
:::::

*Examples.* $`\exp : (\mathbb R, +) \to (\mathbb R_{>0}, \cdot)`; the sign $`S_n \to \{\pm 1\}`; the reduction $`\mathbb Z \to \mathbb Z/n\mathbb Z`, a ring homomorphism with kernel $`n\mathbb Z`.

# Homomorphisms in Lean

Morphisms are _bundled_: the function plus proofs that it preserves the operations, applied as a function through `DFunLike` (1.7). `G →* H` preserves `*`, `1`; `M →+ N` preserves `+`, `0`; `R →+* S` all four.

```live -panel -stretch
example {G H : Type*} [Group G] [Group H] (f : G →* H)
    (a b : G) : f (a * b) = f a * f b :=
  map_mul f a b

example (f : ℤ →+* ℚ) : f 0 = 0 := map_zero f

#check (Equiv.Perm.sign : Equiv.Perm (Fin 3) →* ℤˣ)
```

{name}`map_mul`, {name}`map_one`, {name}`map_inv`, {name}`map_add`, {name}`map_zero` hold for every bundled morphism.

# Subgroups

:::::class "thm"
::::vstack
*Definition (submonoid).* A subset $`H \subseteq M` of a monoid $`M` is a _submonoid_ if $`e \in H` and $`\forall a, b \in H:\; a \cdot b \in H`.
::::
:::::

:::::class "thm"
::::vstack
*Definition (subgroup).* A submonoid $`H` of a group $`G` is a _subgroup_ if $`\forall a \in H:\; a^{-1} \in H`.
::::
:::::

*Examples.* $`n\mathbb Z \subseteq \mathbb Z`; $`\{e\}` and $`G`; the kernel of a homomorphism; the even permutations $`A_n \subseteq S_n`. $`\mathbb N \subseteq (\mathbb Z, +, 0)` is a submonoid, but no subgroup.

:::::class "thm"
::::vstack
*Lemma.* An intersection of subgroups is a subgroup.
::::
:::::

*Non-example.* A union in general is not: $`2, 3 \in 2\mathbb Z \cup 3\mathbb Z`, but $`5 \notin 2\mathbb Z \cup 3\mathbb Z`.

# Normal subgroups

:::::class "thm"
::::vstack
*Definition (normal subgroup).* A subgroup $`N` of $`G` is _normal_ if

$$`\forall n \in N,\; g \in G:\quad g \cdot n \cdot g^{-1} \in N.`
::::
:::::

*Remark.* Equivalently, $`\forall g \in G:\; g \cdot N \cdot g^{-1} = N`.

:::::class "thm"
::::vstack
*Lemma.* The kernel of a group homomorphism is a normal subgroup.
::::
:::::

# Subgroups in Lean

`Subgroup G` extends `Submonoid G` (a carrier set with `one_mem'`, `mul_mem'`) by the field `inv_mem'`. In proofs use the lemmas {name}`one_mem`, {name}`mul_mem`, {name}`inv_mem`.

```live -panel -stretch
example {G : Type*} [Group G] (H : Subgroup G) {a b : G}
    (ha : a ∈ H) (hb : b ∈ H) : a⁻¹ * b ∈ H :=
  mul_mem (inv_mem ha) hb

example {G H : Type*} [Group G] [Group H] (f : G →* H)
    (a : G) : a ∈ f.ker ↔ f a = 1 :=
  MonoidHom.mem_ker
```

:::class "key"
`a ∈ H` means `a ∈ H.carrier`. Subgroups with the same elements are equal: {name}`Subgroup.ext`.
:::

# Subgroups form a complete lattice

```live -panel -stretch
#synth CompleteLattice (AddSubgroup ℤ)
```

- `⊥`: the trivial subgroup; `⊤`: the whole group
- `H ⊓ K`: the intersection
- `H ⊔ K`: the subgroup generated by `H ∪ K`, not the union
- `closure k ≤ K ↔ k ⊆ K`: a Galois connection (`Subgroup.gi`)

:::class "key"
The order API applies to subgroups, ideals and subrings.
:::

# Ideals and quotient rings

:::::class "thm"
::::vstack
*Definition (ideal).* A submonoid $`I` of $`(R, +, 0)`, for a commutative ring $`R`, is an _ideal_ if

$$`\forall r \in R,\; a \in I:\quad r \cdot a \in I.`
::::
:::::

*Remark.* Then $`-a = (-1) \cdot a \in I`, so $`I` is an additive subgroup, as in the textbook definition. In Mathlib, `Ideal R` is `Submodule R R`, an additive submonoid with this condition.

*Examples.* $`(n) = n\mathbb Z \subseteq \mathbb Z`; the kernel of a ring homomorphism.

:::::class "thm"
::::vstack
*Definition (quotient ring).* $`a \sim b :\Leftrightarrow a - b \in I` is an equivalence relation. The _quotient ring_ $`R/I` is the set of its classes $`a + I`, with

$$`(a + I) + (b + I) = (a + b) + I, \qquad (a + I) \cdot (b + I) = a \cdot b + I.`
::::
:::::

# Computing in a quotient

:::::class "thm"
::::vstack
*Lemma.* These operations are well defined, and $`R/I` is a commutative ring. For $`a, b \in R`:

$$`\begin{gathered} a + I = b + I \;\Leftrightarrow\; a - b \in I, \\ \text{in particular} \quad a + I = 0 \;\Leftrightarrow\; a \in I. \end{gathered}`
::::
:::::

*Example.* $`\mathbb Z/(n) = \mathbb Z/n\mathbb Z`.

:::::class "thm"
::::vstack
*Definition (quotient group).* For a normal subgroup $`N` of $`G`, the _quotient group_ $`G/N` is the set of classes $`g \cdot N` of $`a \sim b :\Leftrightarrow a^{-1} \cdot b \in N`, with $`(g \cdot N) \cdot (h \cdot N) = (g \cdot h) \cdot N`.
::::
:::::

# Quotient structures in Lean

`R ⧸ I` (`\quot`) is a ring by instance, `G ⧸ N` a group when `[N.Normal]`. The quotient map is {name}`Ideal.Quotient.mk`, a ring homomorphism `R →+* R ⧸ I`.

```live -panel -stretch
example {G : Type*} [Group G] (N : Subgroup G)
    [N.Normal] : Group (G ⧸ N) :=
  inferInstance

example {R : Type*} [CommRing R] (I : Ideal R) (a : R) :
    Ideal.Quotient.mk I a = 0 ↔ a ∈ I :=
  Ideal.Quotient.eq_zero_iff_mem
```

{name}`Ideal.Quotient.eq`: `mk I x = mk I y ↔ x - y ∈ I`.

# The integers mod 6 as a quotient

```live -panel -stretch
#check (Int.quotientSpanNatEquivZMod 6 :
  ℤ ⧸ Ideal.span {(6 : ℤ)} ≃+* ZMod 6)
```

- `Ideal.span s`: the ideal generated by `s` (here `6ℤ`).
- `ZMod n` is not defined as a quotient, but it is one up to a ring isomorphism `≃+*`.

# The Chinese remainder theorem

:::::class "thm"
::::vstack
*Definition (coprime ideals).* Ideals $`I, J` of $`R` are _coprime_ if $`I + J = R`, that is, $`\exists\, a \in I,\; b \in J:\; a + b = 1`.
::::
:::::

*Example.* In $`\mathbb Z`: $`(m) + (n) = \mathbb Z \;\Leftrightarrow\; \gcd(m, n) = 1`.

:::::class "thm"
::::vstack
*Theorem (Chinese remainder theorem).* If $`I + J = R`, then the following map is a ring isomorphism:

$$`R/(I \cap J) \;\cong\; R/I \times R/J, \qquad a + I \cap J \;\mapsto\; (a + I,\; a + J).`
::::
:::::

*Remark.* Surjective: for all $`x, y \in R` a solution of $`z \equiv x \bmod I`, $`z \equiv y \bmod J` exists. Injective: it is unique modulo $`I \cap J`.

*Example.* $`\mathbb Z/15\mathbb Z \cong \mathbb Z/3\mathbb Z \times \mathbb Z/5\mathbb Z`.

# Sums and intersections of ideals in Lean

In the lattice of ideals, $`I + J` is `I ⊔ J` and $`I \cap J` is `I ⊓ J`; "coprime" is `I ⊔ J = ⊤`. An ideal is a submodule of `R`, so membership is {name}`Submodule.mem_sup` and {name}`Submodule.mem_inf`.

```live -panel -stretch
example {R : Type*} [CommRing R] (I J : Ideal R) (x : R) :
    x ∈ I ⊔ J ↔ ∃ y ∈ I, ∃ z ∈ J, y + z = x :=
  Submodule.mem_sup

example {R : Type*} [CommRing R] (I J : Ideal R) (x : R) :
    x ∈ I ⊓ J ↔ x ∈ I ∧ x ∈ J :=
  Submodule.mem_inf
```

# The Chinese remainder theorem in Lean

```
Ideal.quotientInfEquivQuotientProd (I J : Ideal R)
    (coprime : IsCoprime I J) :
  R ⧸ I ⊓ J ≃+* (R ⧸ I) × R ⧸ J

ZMod.chineseRemainder (h : m.Coprime n) :
  ZMod (m * n) ≃+* ZMod m × ZMod n
```

`IsCoprime I J ↔ I ⊔ J = ⊤` is {name}`Ideal.isCoprime_iff_sup_eq`.

```live -panel -stretch
example : ZMod.chineseRemainder
    (by norm_num : Nat.Coprime 3 5) 7 = (1, 2) := by
  decide
```

# `ext` for structures

Two subgroups with the same elements are equal; two morphisms that agree everywhere are equal. `ext` reduces to these; it uses lemmas tagged `@[ext]`, e.g. {name}`Subgroup.ext`, {name}`MonoidHom.ext`.

```live -panel -stretch
example {G : Type*} [Group G] (H K : Subgroup G)
    (h : ∀ g, g ∈ H ↔ g ∈ K) : H = K := by
  ext g
  exact h g

example {G H : Type*} [Group G] [Group H] (f g : G →* H)
    (h : ∀ x, f x = g x) : f = g := by
  ext x
  exact h x
```

# Navigating the hierarchy

- `#synth C α`: does `α` carry `C`, and by which instance?
- `#print C`: the fields and parents of a class
- `exact?`, `apply?`, `#loogle`: lemma search
- Names read the conclusion left to right, hypotheses after `of`: `le_sup_left` (`a ≤ a ⊔ b`), `inv_inv` (`a⁻¹⁻¹ = a`), `le_of_lt` (`a < b → a ≤ b`).

```live -panel -stretch
#synth CommRing (ZMod 6)

example (x : ℝ) (hx : x ≠ 0) :
    1 / x + 1 = (1 + x) / x := by
  field_simp
```

`ring` decides identities in commutative (semi)rings, `group` in groups; `field_simp` clears denominators.

# Summary

- Monoids, groups, rings and fields are classes; each exists twice, multiplicative and additive.
- Mathlib's axioms are few; the rest are lemmas (`mul_inv_cancel`, `neg_mul`).
- Morphisms, subgroups and ideals are bundled structures; `ext` proves them equal.
- Substructures form complete lattices: for ideals, `I ⊔ J` is the sum and `I ⊓ J` the intersection.
- Quotients `G ⧸ N` and `R ⧸ I` carry the structure by instance; the Chinese remainder theorem is `Ideal.quotientInfEquivQuotientProd`.
