import VersoManual
import Manual.Meta
import Leancourse.Markup
import Mathlib

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open MyDef
open scoped Filter Topology

set_option pp.rawOnError true
set_option verso.docstring.allowMissing true

#doc (Manual) "Filters in Mathlib" =>
%%%
htmlSplit := .never
tag := "filters"
%%%

Filters give limits, neighbourhoods, convergence and "eventually" a
single framework, in place of the several epsilon-delta definitions of
classical analysis.

The exposition below follows the pedagogical approach of Kevin Buzzard and
Bhavik Mehta in their
[Formalising Mathematics notes](https://github.com/b-mehta/formalising-mathematics-notes):
a filter is a *generalized subset*.

This chapter is read in two lectures, the first after {ref "algebraic-hierarchy-mathlib"}[chapter 2.5]. The [slides](slides/2-6-filters/) follow it section by section.

# Notation and naming conventions
%%%
tag := "filters-notation"
%%%

:::table +header
* + Symbol
  + Lean name
  + Reads as
  + Typed as
* + `Filter α`
  + `Filter α`
  + "filter on α"
  + (ASCII)
* + `F.sets`
  + `Filter.sets F`
  + "the sets of the filter F"
  + (ASCII)
* + `s ∈ F`
  + `s ∈ F.sets`
  + "s is a member of F" (F-large)
  + `\in`
* + `F ≤ G`
  + `LE.le F G`
  + "F is finer than G"
  + `\le`
* + `𝓟 s`
  + `Filter.principal s`
  + "the principal filter of s"
  + `\McP`
* + `⊤`
  + `Top.top`
  + "the top filter" (only Set.univ)
  + `\top`
* + `⊥`
  + `Bot.bot`
  + "the bottom filter" (every set)
  + `\bot`
* + `atTop`
  + `Filter.atTop`
  + "at top" / "going to ∞"
  + (ASCII)
* + `atBot`
  + `Filter.atBot`
  + "at bottom" / "going to −∞"
  + (ASCII)
* + `cofinite`
  + `Filter.cofinite`
  + "the cofinite filter"
  + (ASCII)
* + `nhds x`
  + `nhds x`
  + "neighborhood filter at x"
  + `\nhds` for `𝓝`
* + `𝓝 x`
  + `nhds x`
  + same as above
  + `\nhds`
* + `f ⁻¹' s`
  + `Set.preimage f s`
  + "preimage of s under f"
  + `\inv'`
* + `Filter.map f F`
  + `Filter.map f F`
  + "pushforward of F along f"
  + (ASCII)
* + `Filter.comap f G`
  + `Filter.comap f G`
  + "pullback of G along f"
  + (ASCII)
* + `Tendsto f F G`
  + `Filter.Tendsto f F G`
  + "f tends from F to G"
  + (ASCII)
* + `∀ᶠ x in F, p x`
  + `Filter.Eventually p F`
  + "eventually p, along F"
  + `\all\^f`
* + `∃ᶠ x in F, p x`
  + `Filter.Frequently p F`
  + "frequently p, along F"
  + `\ex\^f`
:::

Naming hints.

- `F ≤ G` is pronounced "F is *finer* than G": smaller filters contain
  more sets. The slogan is: the smaller the filter, the bigger its
  collection of sets.
- The prefix `mem_` (as in `mem_principal`, `mem_atTop_sets`,
  `mem_nhds_iff`) names lemmas that *characterize membership* in a
  given filter.
- `𝓟` and `𝓝` are mathematical script letters, typed `\McP` and
  `\nhds`; they are *notation*, not definitions.
- `⁻¹'` is the preimage of a set under a function (not to be confused
  with the inverse `⁻¹` of a group element); it is typed `\inv'` (or
  `\i\n\v '` in sequence).


# Motivation: why filters?
%%%
tag := "filter-motivation"
%%%

In a traditional analysis course one meets many similar-looking
definitions:

- *Definition* (limit of a sequence). A sequence $`(a_n)` of reals
  _converges_ to $`l` if
  $`\forall \varepsilon > 0 \; \exists N \; \forall n \ge N:\; |a_n - l| < \varepsilon`.
- *Definition* (limit of a function). A function
  $`f : \mathbb R \to \mathbb R` has _limit_ $`l` at $`x_0` if
  $`\forall \varepsilon > 0 \; \exists \delta > 0 \; \forall x:\; 0 < |x - x_0| < \delta \Rightarrow |f(x) - l| < \varepsilon`.
- *Definition* (limit at infinity). A function
  $`f : \mathbb R \to \mathbb R` _tends to_ $`\infty` as
  $`x \to \infty` if $`\forall M \; \exists N \; \forall x \ge N:\; f(x) \ge M`.

All of these have the shape: "for sufficiently large/close inputs, the
output lies in a given set." Filters capture this pattern abstractly.

# Filters as generalized subsets
%%%
tag := "filter-generalized-subset"
%%%

*Remark* (heuristic). Morally, a filter on a type `α` is a _generalized
subset_ of `α`.  Every
ordinary subset gives rise to a filter, but there are other filters
representing "ideas" that cannot be described by a single subset, such as
an infinitesimal neighborhood of a point in a topological space, or a
neighborhood of `∞` in a totally ordered set.  Isaac Newton wanted `dx`
to be "a real number infinitesimally close to `0`"; filters are a modern
way to recover such thoughts.

We never say what a generalized subset `F` *is*. We only say which
*actual* subsets contain it, and require that `F` is determined by
them. The collection of actual subsets containing `F` should have three
properties:

1. If `S` contains `F` and `S ⊆ T`, then `T` contains `F`.
2. If `S` and `T` both contain `F`, then so does `S ∩ T`.
3. The whole type `Set.univ : Set α` contains `F`.

A filter is modelled as a collection of subsets of `α` with these three
properties.

# The formal definition
%%%
tag := "filter-definition"
%%%

*Definition* (filter). Let $`X` be a set. A _filter_ on $`X` is a
collection $`\mathcal F` of subsets of $`X` with

1. $`X \in \mathcal F`,
2. $`\forall A, B \subseteq X:\; A \in \mathcal F \wedge A \subseteq B \Rightarrow B \in \mathcal F`,
3. $`\forall A, B \subseteq X:\; A \in \mathcal F \wedge B \in \mathcal F \Rightarrow A \cap B \in \mathcal F`.

*Remark.* Read $`A \in \mathcal F` as "$`A` contains the generalized
subset $`\mathcal F`".

*Examples.* The sets containing a fixed point $`x_0`. The subsets of
$`\mathbb N` that contain a tail $`\{N, N+1, \dots\}`. The subsets of
$`\mathbb R` that contain an interval $`(x - \varepsilon, x + \varepsilon)`
around a fixed $`x`. These are the principal filter, the filter at
infinity and the neighbourhood filter of the sections below.

*Remark* (the empty set). Many books also require
$`\emptyset \notin \mathcal F`. We do not, and neither does Mathlib: the
collection of all subsets of $`X` is a filter too. This is analogous to
allowing a ring as an ideal of itself. This filter is called `⊥`
({ref "filter-order"}[the order on filters]). With `⊥` allowed, the meet
of two filters is always a filter
({ref "filter-infima"}[infima of filters]).

The Mathlib definition, rendered directly from the library:

{docstring Filter}

Its three fields `univ_sets`, `sets_of_superset` and `inter_sets` are
the three axioms. The [Filter Game](https://lean.mathematik.uni-freiburg.de/fg/),
played in the lab of the second lecture, uses the same structure.

*Notation.* If `F : Filter α` and `S : Set α`, the notation `S ∈ F` is
sugar for `S ∈ F.sets`.  Read it as `F ⊆ S`. That expression does not
type-check, because `F` is a filter and not a set.

The axioms are restated in the `Filter` namespace under the names the
Filter Game uses as its rules, rendered here directly from Mathlib:

{docstring Filter.univ_mem}

{docstring Filter.mem_of_superset}

{docstring Filter.inter_mem}

Most proofs about membership in a filter follow one pattern: intersect
what you have, then enlarge.

```lean
example {α : Type*} (F : Filter α) {S T U : Set α}
    (hS : S ∈ F) (hT : T ∈ F) (h : S ∩ T ⊆ U) :
    U ∈ F :=
  Filter.mem_of_superset (Filter.inter_mem hS hT) h
```

# The order on filters
%%%
tag := "filter-order"
%%%

*Definition* (order on filters). For filters $`\mathcal F, \mathcal G`
on $`X`,

$$`\mathcal F \le \mathcal G \;:\iff\; \forall A \subseteq X:\; A \in \mathcal G \Rightarrow A \in \mathcal F, \quad \text{that is,} \quad \mathcal G \subseteq \mathcal F.`

*Remark.* The inclusion is reversed. This matches the generalized-subset
picture: if $`\mathcal F` lies inside $`\mathcal G` as generalized
subsets, then every actual set that contains $`\mathcal G` also contains
$`\mathcal F`. Read $`\mathcal F \le \mathcal G` as "$`\mathcal F` is
finer than $`\mathcal G`". A useful slogan:

> The smaller the filter, the more sets it has.

*Lemma.* The smallest filter $`\bot` consists of all subsets of $`X`;
the largest filter is $`\top = \{X\}`. The supremum
$`\mathcal F \sqcup \mathcal G` is the intersection
$`\mathcal F \cap \mathcal G` of the two collections: the sets that lie
in both.

In Lean, this is Mathlib's definition of `≤` on filters:

```
instance : PartialOrder (Filter α) where
  le f g := ∀ ⦃U : Set α⦄, U ∈ g → U ∈ f
```

For `h : F ≤ G` and `hU : U ∈ G`, the term `h hU` is a proof of
`U ∈ F`. The API lemma, which turns `F ≤ G` into a statement about sets,
is:

{docstring Filter.le_def}

The bottom, the top and the supremum are characterized by membership:

```lean
example {α : Type*} (S : Set α) :
    S ∈ (⊥ : Filter α) := Filter.mem_bot

example {α : Type*} (S : Set α) :
    S ∈ (⊤ : Filter α) ↔ S = Set.univ :=
  Filter.mem_top

example {α : Type*} (F G : Filter α) (S : Set α) :
    S ∈ F ⊔ G ↔ S ∈ F ∧ S ∈ G := Filter.mem_sup
```

Proofs about `≤` start with `rw [Filter.le_def]` and `intro S hS`; after
that, one works with `∈`.

*Example* (transitivity). A set in `H` is in `G`, hence in `F`.

```lean
example {α : Type*} {F G H : Filter α}
    (h₁ : F ≤ G) (h₂ : G ≤ H) : F ≤ H := by
  rw [Filter.le_def] at *
  intro S hS
  exact h₁ S (h₂ S hS)
```

# The principal filter
%%%
tag := "principal-filter"
%%%

*Definition* (principal filter). For $`A \subseteq X`, the _principal
filter_ of $`A` is

$$`\mathcal P_A = \{ B \subseteq X : A \subseteq B \}.`

*Remark.* It is the generalized subset given by the ordinary subset
$`A`.

*Lemma.* For $`A, B \subseteq X` and a filter $`\mathcal F` on $`X`:

- $`\mathcal P_A \le \mathcal P_B \iff A \subseteq B`: on principal
  filters, $`\le` is $`\subseteq`.
- $`\mathcal F \le \mathcal P_A \iff A \in \mathcal F`.
- $`\mathcal P_X = \top` and $`\mathcal P_\emptyset = \bot`.

*Proof.* Each is a one-line check from the definitions.

Mathlib writes `𝓟 s` (`Filter.principal s`, typed `\McP`).

{docstring Filter.principal}

```lean
-- 𝓟 s contains exactly the supersets of s
example {α : Type*} (s t : Set α) :
    t ∈ Filter.principal s ↔ s ⊆ t :=
  Filter.mem_principal

-- Every s belongs to its own principal filter
example {α : Type*} (s : Set α) :
    s ∈ Filter.principal s :=
  Filter.mem_principal_self s

-- The principal filter on the whole space is ⊤
example {α : Type*} :
    Filter.principal (Set.univ : Set α) = ⊤ :=
  Filter.principal_univ

-- The order on principal filters matches subset inclusion
example {α : Type*} (s t : Set α) :
    Filter.principal s ≤ Filter.principal t ↔ s ⊆ t :=
  Filter.principal_mono

-- F ≤ 𝓟 s means s ∈ F
example {α : Type*} (F : Filter α) (s : Set α) :
    F ≤ 𝓟 s ↔ s ∈ F := Filter.le_principal_iff

-- The principal filter of ∅ is ⊥
example {α : Type*} : 𝓟 (∅ : Set α) = ⊥ :=
  Filter.principal_empty
```

## Infima of filters
%%%
tag := "filter-infima"
number := false
%%%

*Definition* (meet). For filters $`\mathcal F, \mathcal G` on $`X`, the
_meet_ is

$$`\mathcal F \sqcap \mathcal G = \{A \cap B : A \in \mathcal F,\; B \in \mathcal G\}.`

*Lemma.* With $`\le`, the filters on $`X` form a complete lattice.
$`\mathcal F \sqcap \mathcal G` is the infimum of $`\mathcal F` and
$`\mathcal G`. Every family $`(\mathcal F_i)_{i \in I}` has an infimum
$`\inf_i \mathcal F_i`, the largest filter below all $`\mathcal F_i`.

*Lemma* (directed infima). Let $`I \neq \emptyset` and
$`\forall i, j \;\exists k:\; \mathcal F_k \le \mathcal F_i \wedge \mathcal F_k \le \mathcal F_j`.
Then $`A \in \inf_i \mathcal F_i \iff \exists i:\; A \in \mathcal F_i`.

*Example.* $`\mathcal P_A \sqcap \mathcal P_B = \mathcal P_{A \cap B}`.
In particular $`\mathcal P_A \sqcap \mathcal P_{X \setminus A} = \mathcal P_\emptyset = \bot`.

*Remark.* Because $`\bot` is allowed as a filter, the meet of two
filters is always a filter. If filters had to be proper, every $`\sqcap`
would need a proof that the result is proper.

Mathlib defines the meet of two filters by the formula above
(`Filter.mem_inf_iff`); infima of families come from the complete
lattice. The filters `atTop` and `𝓝 x` below are defined in Mathlib as
such infima.

```lean
example {α : Type*} (F G : Filter α) (S : Set α) :
    S ∈ F ⊓ G ↔ ∃ A ∈ F, ∃ B ∈ G, S = A ∩ B :=
  Filter.mem_inf_iff

example {α : Type*} (S T : Set α) :
    𝓟 S ⊓ 𝓟 T = 𝓟 (S ∩ T) :=
  Filter.inf_principal
```

# The atTop filter
%%%
tag := "atTop-filter"
%%%

*Definition* (filter at infinity). Let $`X` be a preorder and
$`[a, \infty) = \{x \in X : a \le x\}`. The _filter at infinity_ is

$$`\mathcal F_\infty = \inf_{a \in X} \mathcal P_{[a, \infty)}.`

*Lemma.* Let $`X \neq \emptyset` be directed:
$`\forall a, b \;\exists c:\; a \le c \wedge b \le c`. Then
$`A \in \mathcal F_\infty \iff \exists N \;\forall n \ge N:\; n \in A`.

*Proof.* Directed infima ({ref "filter-infima"}[above]):
$`a, b \le c \Rightarrow [c, \infty) \subseteq [a, \infty) \cap [b, \infty)`,
so $`\mathcal P_{[c, \infty)} \le \mathcal P_{[a, \infty)}` and
$`\mathcal P_{[c, \infty)} \le \mathcal P_{[b, \infty)}`.

*Examples.* On $`\mathbb N`: the sets that contain a tail
$`\{N, N+1, \dots\}`. On $`\mathbb R`: the sets that contain some
interval $`[a, \infty)`.

*Lemma.* On $`\mathbb N`, $`\mathcal F_\infty` is not principal.

*Proof.* Every tail lies in $`\mathcal F_\infty`. If
$`\mathcal F_\infty = \mathcal P_A`, then $`A` lies in every tail; their
intersection is empty, so $`A = \emptyset`. But
$`\emptyset \notin \mathcal F_\infty`.

*Remark.* $`\mathcal F_\infty` is a neighbourhood of $`\infty`, although
$`\infty` is not a natural number.

Mathlib's `Filter.atTop` is defined on every preorder, as an infimum:

```
def atTop [Preorder α] : Filter α :=
  ⨅ a, 𝓟 (Ici a)
```

The body is not used in proofs. For `h : S ∈ atTop`, the lemma
`Filter.mem_atTop_sets` gives
`mem_atTop_sets.1 h : ∃ a, ∀ b, a ≤ b → b ∈ S`. The Filter Game calls
the collection of sets of `atTop` `atTopˢ`.

{docstring Filter.atTop}

```lean
-- Characterization of membership in atTop
example (s : Set ℕ) :
    s ∈ Filter.atTop ↔ ∃ a, ∀ b, a ≤ b → b ∈ s :=
  Filter.mem_atTop_sets

example :
    {n : ℕ | n ≥ 100} ∈ (Filter.atTop : Filter ℕ) := by
  rw [Filter.mem_atTop_sets]
  exact ⟨100, fun b hb ↦ hb⟩
```

# The cofinite filter
%%%
tag := "cofinite-filter"
%%%

*Definition* (cofinite filter). On a set $`X`, the _cofinite filter_
("all but finitely many points") is

$$`\mathcal C = \{ A \subseteq X : X \setminus A \text{ is finite} \}.`

*Lemma.* $`\mathcal C` is a filter.

*Proof.* $`X \setminus X = \emptyset` is finite, complements shrink when
sets grow, and
$`X \setminus (A \cap B) = (X \setminus A) \cup (X \setminus B)` is
finite when both complements are.

*Lemma.* On $`\mathbb N`, $`\mathcal C = \mathcal F_\infty`.

*Proof.* A set with finite complement contains a tail, and a tail has
finite complement.

*Examples.*

- On $`\mathbb Z`, a set in $`\mathcal C` contains both tails
  $`(-\infty, -a]` and $`[a, \infty)` for some $`a`.
- The even numbers lie neither in $`\mathcal C` nor in
  $`\mathcal F_\infty`.

{docstring Filter.cofinite}

```lean
-- holds by definition
example (α : Type*) (s : Set α) :
    s ∈ (Filter.cofinite : Filter α) ↔ sᶜ.Finite :=
  Iff.rfl

-- the API lemma
example (α : Type*) (s : Set α) :
    s ∈ (Filter.cofinite : Filter α) ↔ sᶜ.Finite :=
  Filter.mem_cofinite

example : (Filter.cofinite : Filter ℕ) = Filter.atTop :=
  Nat.cofinite_eq_atTop
```

*Definition.* Dually, `Filter.atBot` is `⨅ a, 𝓟 (Set.Iic a)`. By
`Filter.mem_atBot_sets`, its sets are those containing a tail
`(-∞, a]`. On `ℤ`, a cofinite set contains both tails:

```lean
example : (Filter.cofinite : Filter ℤ) =
    Filter.atBot ⊔ Filter.atTop :=
  Int.cofinite_eq
```

In the Filter Game you prove `cofinite ≤ atTop` on `ℕ` by hand, from
the definitions. Comparing filters like these is a good way to train
the generalized-subset intuition.

# The neighbourhood filter `𝓝 x`
%%%
tag := "filter-nhds"
%%%

*Definition* (neighbourhood filter). For $`x \in \mathbb R`, the
_neighbourhood filter_ of $`x` is

$$`\mathcal N(x) = \{ A \subseteq \mathbb R : \exists \varepsilon > 0:\; (x - \varepsilon, x + \varepsilon) \subseteq A \}.`

*Remark.* $`\mathcal N(x)` is the generalized subset "points
infinitesimally close to $`x`". In a metric space, take balls
$`B_\varepsilon(x)` instead of intervals. Mathlib defines
$`\mathcal N(x)` for every topological space, as the infimum of the
principal filters $`\mathcal P_U` over the open sets $`U \ni x`; on
$`\mathbb R` this is the definition above (see the Lean code below).

*Definition* (punctured neighbourhood filter). For $`x \in \mathbb R`,
the _punctured neighbourhood filter_ of $`x` is

$$`\dot{\mathcal N}(x) = \{ A \subseteq \mathbb R : \exists \varepsilon > 0:\; (x - \varepsilon, x + \varepsilon) \setminus \{x\} \subseteq A \}.`

*Remark.* $`\dot{\mathcal N}(x) = \mathcal N(x) \sqcap \mathcal P_{\mathbb R \setminus \{x\}}`;
this is how Mathlib defines it.

*Lemma.* $`\mathcal N(x)` is not principal.

*Proof.* Every $`A \in \mathcal N(x)` contains $`x`. If
$`\mathcal N(x) = \mathcal P_A`, then $`A` lies in every
$`(x - \varepsilon, x + \varepsilon)`, so $`A = \{x\}`. But
$`\{x\} \notin \mathcal N(x)`.

Mathlib writes `𝓝 x` (Lean name `nhds x`, typed `\nhds`) and `𝓝[≠] x`
for the punctured version (Lean name `nhdsWithin x {x}ᶜ`). Their
definitions:

```
irreducible_def nhds (x : X) : Filter X :=
  ⨅ s ∈ { s : Set X | x ∈ s ∧ IsOpen s }, 𝓟 s
def nhdsWithin (x : X) (s : Set X) : Filter X :=
  𝓝 x ⊓ 𝓟 s
```

`nhds` is irreducible: its body cannot be unfolded. For `h : S ∈ 𝓝 x`,
use the lemma `mem_nhds_iff`,
`mem_nhds_iff.1 h : ∃ t ⊆ S, IsOpen t ∧ x ∈ t`. On `ℝ`, a set `s`
belongs to `𝓝 x` if and only if `s` contains an interval
`(x - ε, x + ε)`, and `𝓝[≠] x` is `𝓝 x ⊓ 𝓟 {x}ᶜ` by definition:

```lean
example (x : ℝ) (s : Set ℝ) :
    s ∈ 𝓝 x ↔
      ∃ ε > 0, Set.Ioo (x - ε) (x + ε) ⊆ s := by
  simp [Metric.mem_nhds_iff, Real.ball_eq_Ioo]

example (x₀ : ℝ) : 𝓝[≠] x₀ = 𝓝 x₀ ⊓ 𝓟 {x₀}ᶜ := rfl
```

Here `⊓` is the meet of filters ({ref "filter-infima"}[above]):
`𝓝[≠] x₀` is near `x₀` and in the complement of `{x₀}`. Neighbourhood
filters in general topological spaces are not part of this course.

# Filter.map: the pushforward
%%%
tag := "filter-map"
%%%

*Definition* (image filter). For $`f : X \to Y` and a filter
$`\mathcal F` on $`X`, the _image filter_ is

$$`f_* \mathcal F = \{ B \subseteq Y : f^{-1}(B) \in \mathcal F \}.`

*Lemma.* $`f_* \mathcal F` is a filter.

*Proof.* $`f^{-1}(Y) = X`, and $`f^{-1}` preserves $`\subseteq` and
$`\cap`.

*Remark.* $`f_* \mathcal F` is the filter-theoretic counterpart of the
image of a subset.

*Examples.*

- $`f_* \mathcal P_A = \mathcal P_{f(A)}`: the set $`B` contains
  $`f(A)` if and only if $`f^{-1}(B)` contains $`A`.
- For a sequence $`a : \mathbb N \to \mathbb R`, a set $`B` lies in
  $`a_* \mathcal F_\infty` if and only if $`a_n \in B` for all large
  $`n`.

In Lean the image filter is `Filter.map f F`. The Filter Game (world
*Map and Limit*) builds it by hand.

{docstring Filter.map}

Mathlib's definition:

```
def map (m : α → β) (f : Filter α) : Filter β where
  sets := preimage m ⁻¹' f.sets
  univ_sets := univ_mem
  sets_of_superset hs st :=
    mem_of_superset hs fun _x hx ↦ st hx
  inter_sets hs ht := inter_mem hs ht
```

For `h : S ∈ map f F`, `h` is by definition a proof of `f ⁻¹' S ∈ F`.

```lean
example {α β : Type*} (m : α → β) (F : Filter α)
    (s : Set β) :
    s ∈ Filter.map m F ↔ m ⁻¹' s ∈ F := Iff.rfl

example {α β : Type*} (f : α → β) (S : Set α) :
    Filter.map f (𝓟 S) = 𝓟 (f '' S) :=
  Filter.map_principal
```

*Definition* (preimage filter). For $`m : X \to Y` and a filter
$`\mathcal G` on $`Y`, the _preimage filter_ is

$$`m^* \mathcal G = \{ A \subseteq X : \exists B \in \mathcal G:\; m^{-1}(B) \subseteq A \}.`

*Remark.* $`m^* \mathcal G` is the counterpart of the preimage of a set.
In Lean it is `Filter.comap m G`, with the same `sets`:

```
def comap (m : α → β) (f : Filter β) : Filter α where
  sets := { s | ∃ t ∈ f, m ⁻¹' t ⊆ s }
  -- the three axioms follow
```

{docstring Filter.comap}

```lean
example {α β : Type*} (m : α → β) (G : Filter β)
    (s : Set α) :
    s ∈ Filter.comap m G ↔ ∃ t ∈ G, m ⁻¹' t ⊆ s :=
  Filter.mem_comap
```

*Lemma.* `map m F ≤ G ↔ F ≤ comap m G`, as `m '' s ⊆ t ↔ s ⊆ m ⁻¹' t`
for sets (chapter {ref "image-preimage"}[2.3]). So `map m` and `comap m`
form a _Galois connection_ (`GaloisConnection`, lemma
`Filter.gc_map_comap`, chapter {ref "galois-connections"}[2.4]), and
`map m` preserves suprema and `comap m` infima.

{docstring Filter.map_le_iff_le_comap}

# Filter.Tendsto: the general notion of limit
%%%
tag := "filter-tendsto"
%%%

*Definition* (limit along a filter). Let $`f : X \to Y`, let
$`\mathcal F` be a filter on $`X` and $`\mathcal G` a filter on $`Y`.
Then $`f` _tends to_ $`\mathcal G` _along_ $`\mathcal F` if

$$`f_* \mathcal F \le \mathcal G.`

*Lemma.* $`f` tends to $`\mathcal G` along $`\mathcal F` if and only if
$`\forall B \in \mathcal G:\; f^{-1}(B) \in \mathcal F`.

*Proof.* Unfold $`\le` and $`f_* \mathcal F`.

*Examples.* The classical limits are the cases in the following table.

:::table +header
* + Statement
  + $`\mathcal F`
  + $`\mathcal G`
* + $`a_n \to l`
  + $`\mathcal F_\infty` on $`\mathbb N`
  + $`\mathcal N(l)`
* + $`\lim_{x \to x_0} f(x) = l`
  + $`\dot{\mathcal N}(x_0)`
  + $`\mathcal N(l)`
* + $`f` continuous at $`x_0`
  + $`\mathcal N(x_0)`
  + $`\mathcal N(f(x_0))`
* + $`f(x) \to \infty` as $`x \to \infty`
  + at $`\infty` on $`\mathbb R`
  + at $`\infty` on $`\mathbb R`
:::

*Remark.* For $`a_n \to l` take $`B = (l - \varepsilon, l + \varepsilon)`:
the condition says $`|a_n - l| < \varepsilon` for all large $`n`. Every
$`B \in \mathcal N(l)` contains such an interval, so the condition for
all $`B \in \mathcal N(l)` is the $`\varepsilon`-$`N` definition.

The Lean definition:

{docstring Filter.Tendsto}

Its body in Mathlib:

```
def Tendsto (f : α → β) (l₁ : Filter α) (l₂ : Filter β) :=
  l₁.map f ≤ l₂
```

For `h : Tendsto f F G` and `hS : S ∈ G`, the term `h hS` is a proof of
`f ⁻¹' S ∈ F`: by definition, `h` is `map f F ≤ G`, which unfolds to
`∀ ⦃U⦄, U ∈ G → U ∈ map f F`. The lemma `Filter.tendsto_def` states
this. In the generalized-subset picture, `Tendsto f l₁ l₂` says that
`f` sends the generalized subset `l₁` into the generalized subset `l₂`.

```lean
example {α β : Type*} (f : α → β) (F : Filter α)
    (G : Filter β) :
    Filter.Tendsto f F G ↔ Filter.map f F ≤ G :=
  Iff.rfl

example {α β : Type*} (f : α → β) (F : Filter α)
    (G : Filter β) :
    Filter.Tendsto f F G ↔ ∀ S ∈ G, f ⁻¹' S ∈ F :=
  Filter.tendsto_def
```

For a `Tendsto` statement between concrete filters, rewrite with the
characterization of both filters, then do the arithmetic.

*Lemma* (`Filter.tendsto_atTop_atTop`). It unfolds `atTop` on both
sides: `Tendsto f atTop atTop` holds if and only if for every bound `b`
there is an `i` with `b ≤ f n` for all `n ≥ i`.

*Example.* `n + k` tends to infinity.

```lean
example (k : ℕ) :
    Filter.Tendsto (fun n : ℕ => n + k)
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  exact ⟨b, fun n hn => by omega⟩
```

In Lean, the table above becomes:

:::table +header
* + Classical statement
  + Filter version
* + `aₙ → l` as `n → ∞`
  + `Tendsto a atTop (𝓝 l)`
* + `f(x) → l` as `x → x₀`
  + `Tendsto f (𝓝[≠] x₀) (𝓝 l)`
* + `f(x) → l` as `x → ∞`
  + `Tendsto f atTop (𝓝 l)`
* + `f(x) → ∞` as `x → ∞`
  + `Tendsto f atTop atTop`
* + `f` continuous at `x₀`
  + `Tendsto f (𝓝 x₀) (𝓝 (f x₀))`
:::

Change the two filters, keep the definition.

*Remark.* The classical limit of `f` at `x₀` ignores the value at `x₀`
itself. The filter for it is `𝓝[≠] x₀ = 𝓝 x₀ ⊓ 𝓟 {x₀}ᶜ`
({ref "filter-nhds"}[above]). With `𝓝 x₀` in place of `𝓝[≠] x₀`, the
statement would include `x = x₀` and force `l = f x₀`; that is
continuity at `x₀`.

On `ℝ`, the filter statements unfold to the ε-N and ε-δ definitions.

*Lemma* (`Metric.tendsto_atTop`).
`Tendsto u atTop (𝓝 a) ↔ ∀ ε > 0, ∃ N, ∀ n ≥ N, dist (u n) a < ε`.
On `ℝ`, `dist x y = |x - y|` (`Real.dist_eq`).

```lean
-- Tendsto for sequences is the ε-N definition
example (a : ℕ → ℝ) (l : ℝ) :
    Filter.Tendsto a Filter.atTop (𝓝 l) ↔
    ∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - l| < ε := by
  rw [Metric.tendsto_atTop]
  simp [Real.dist_eq]

-- Limits of functions: the ε-δ definition
example (f : ℝ → ℝ) (x₀ l : ℝ) :
    Filter.Tendsto f (𝓝[≠] x₀) (𝓝 l) ↔
    ∀ ε > 0, ∃ δ > 0, ∀ x, x ≠ x₀ →
      |x - x₀| < δ → |f x - l| < ε := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  simp [Real.dist_eq]
```

# Continuity
%%%
tag := "filter-continuity"
%%%

*Definition* (continuity at a point). A function
$`f : \mathbb R \to \mathbb R` is _continuous at_ $`x_0` if $`f` tends
to $`\mathcal N(f(x_0))` along $`\mathcal N(x_0)`: the last row of the
tables above.

In Lean, `ContinuousAt f x` is defined this way:

```
def ContinuousAt (f : X → Y) (x : X) :=
  Tendsto f (𝓝 x) (𝓝 (f x))
```

So the first statement below holds by `Iff.rfl`.

*Lemma* (`Metric.continuousAt_iff`). $`f` is continuous at $`x` if and
only if
$`\forall \varepsilon > 0 \;\exists \delta > 0 \;\forall y:\; |y - x| < \delta \Rightarrow |f(y) - f(x)| < \varepsilon`.

*Remark.* Mathlib defines `Continuous f` through open sets: preimages of
open sets are open. The lemma `continuous_iff_continuousAt` says that
this holds if and only if `f` is continuous at every point.

```lean
example (f : ℝ → ℝ) (x : ℝ) :
    ContinuousAt f x ↔ Filter.Tendsto f (𝓝 x) (𝓝 (f x)) :=
  Iff.rfl

example (f : ℝ → ℝ) (x : ℝ) :
    ContinuousAt f x ↔ ∀ ε > 0, ∃ δ > 0,
      ∀ y, dist y x < δ → dist (f y) (f x) < ε :=
  Metric.continuousAt_iff

example (f : ℝ → ℝ) :
    Continuous f ↔ ∀ x, ContinuousAt f x :=
  continuous_iff_continuousAt
```

The Filter Game (world *Continuity*) calls the second statement
`continuousAt_iff_eps_delta`.

*Lemma* (composition, `Filter.Tendsto.comp`). If `f` tends to `G`
along `F` and `g` tends to `H` along `G`, then `g ∘ f` tends to `H`
along `F`. In particular, if `a → l` and `f` is continuous at `l`, then
`f ∘ a → f l`.

*Proof.* $`(g \circ f)^{-1}(C) = f^{-1}(g^{-1}(C))`.

For a function continuous everywhere, the lemma `Continuous.tendsto`
gives `Tendsto f (𝓝 x) (𝓝 (f x))` at every point.

{docstring Filter.Tendsto.comp}

```lean
example {a : ℕ → ℝ} {l : ℝ}
    (h : Filter.Tendsto a Filter.atTop (𝓝 l)) :
    Filter.Tendsto (fun n => Real.exp (a n))
      Filter.atTop (𝓝 (Real.exp l)) :=
  (Real.continuous_exp.tendsto l).comp h
```

# Filter.Eventually and Filter.Frequently
%%%
tag := "eventually-frequently"
%%%

Let $`\mathcal F` be a filter on $`X` and $`P` a property of the points
of $`X`.

*Definition* (eventually). $`P` holds _eventually_ along $`\mathcal F`
if $`\{x : P(x)\} \in \mathcal F`.

*Definition* (frequently). $`P` holds _frequently_ along $`\mathcal F`
if $`\neg P` does not hold eventually, that is,
$`\{x : \neg P(x)\} \notin \mathcal F`.

*Examples.* "$`n` is even" holds frequently along $`\mathcal F_\infty`,
but not eventually. In general:

:::table +header
* + Filter
  + Eventually
  + Frequently
* + $`\mathcal F_\infty` on $`\mathbb N`
  + for all $`n \ge N`, for some $`N`
  + for infinitely many $`n`
* + $`\mathcal N(x)`
  + on some $`(x - \varepsilon, x + \varepsilon)`
  + somewhere in every $`(x - \varepsilon, x + \varepsilon)`
* + $`\mathcal C`
  + for all but finitely many $`x`
  + for infinitely many $`x`
:::

In Lean, `∀ᶠ x in F, p x` is notation for `Filter.Eventually p F`:

```
protected def Eventually (p : α → Prop)
    (f : Filter α) : Prop :=
  { x | p x } ∈ f
```

For `h : ∀ᶠ x in F, p x`, `h` is by definition a proof of
`{x | p x} ∈ F`, so the filter axioms apply to `h` (lemma
`Filter.eventually_iff`). Along `atTop`, `∀ᶠ` says "from some `N` on"
without writing the `N` (lemma `Filter.eventually_atTop`).

```lean
example {α : Type*} (p : α → Prop) (F : Filter α) :
    (∀ᶠ x in F, p x) ↔ {x | p x} ∈ F :=
  Filter.eventually_iff

-- Eventually for atTop unfolds to an existential
example {p : ℕ → Prop} :
    (∀ᶠ n in Filter.atTop, p n) ↔
      ∃ N, ∀ n ≥ N, p n :=
  Filter.eventually_atTop

-- Finite conjunctions of eventually hold eventually
example {α : Type*} {F : Filter α} {p q : α → Prop}
    (hp : ∀ᶠ x in F, p x) (hq : ∀ᶠ x in F, q x) :
    ∀ᶠ x in F, p x ∧ q x :=
  hp.and hq

-- Tendsto preserves Eventually
#check @Filter.Tendsto.eventually
```

The dual `∃ᶠ x in F, p x` is notation for `Filter.Frequently p F`:

```
protected def Frequently (p : α → Prop)
    (f : Filter α) : Prop :=
  ¬∀ᶠ x in f, ¬p x
```

For `h : ∃ᶠ x in F, p x` and `hn : ∀ᶠ x in F, ¬ p x`, the term `h hn`
is a proof of `False`. Along `atTop` on `ℕ`, `∃ᶠ` means "infinitely
often" (lemma `Filter.frequently_atTop`).

```lean
example {α : Type*} (p : α → Prop) (F : Filter α) :
    (¬ ∀ᶠ x in F, p x) ↔ ∃ᶠ x in F, ¬ p x :=
  Filter.not_eventually

example {p : ℕ → Prop} :
    (∃ᶠ n in Filter.atTop, p n) ↔ ∀ N, ∃ n ≥ N, p n :=
  Filter.frequently_atTop
```

The Filter Game (world *Eventually*) shows that the even numbers are not
in `atTop` and that "`n` is even" holds frequently along `atTop`.

When you have several `∀ᶠ`-hypotheses and want to conclude another
`∀ᶠ`-statement pointwise, the dedicated tactic
`filter_upwards [h₁, h₂, …] with x h₁ h₂ …` intersects them and
hands you the pointwise goal:

```lean
example {α : Type*} {F : Filter α} {p q : α → Prop}
    (hp : ∀ᶠ x in F, p x) (hq : ∀ᶠ x in F, q x) :
    ∀ᶠ x in F, p x ∧ q x := by
  filter_upwards [hp, hq] with x hp hq
  exact ⟨hp, hq⟩
```

*Remark* (on `≥`).  Lean generally prefers `≤` over `≥`, and most lemmas
are stated with `≤`.  The binder `∀ n ≥ N, ...` is a special exception
(because `∀ N ≤ n, ...` would bind `N` rather than `n`), but in bare
inequalities prefer to write `1 < n` over `n > 1`.

# Limits through the order
%%%
tag := "filter-tendsto-order"
%%%

*Lemma.* In $`\mathbb R`, $`a_n \to l` if and only if for all
$`l' < l < l''`, eventually $`l' < a_n < l''`.

*Proof.* Every $`B \in \mathcal N(l)` contains such an interval
$`(l', l'')`, and every such interval lies in $`\mathcal N(l)`.

*Lemma* (`tendsto_order`). The same holds for any filter on the domain:

```
tendsto_order : Tendsto f F (𝓝 a) ↔
  (∀ a' < a, ∀ᶠ x in F, a' < f x) ∧
  (∀ a' > a, ∀ᶠ x in F, f x < a')
```

```lean
example (u : ℕ → ℝ) (a b : ℝ)
    (hu : Filter.Tendsto u Filter.atTop (𝓝 a))
    (hab : a < b) :
    ∀ᶠ n in Filter.atTop, u n < b :=
  (tendsto_order.1 hu).2 b hab
```

With `tendsto_order`, limits become statements with `∀ᶠ`, without
$`\varepsilon` and $`N`, and they are combined with `filter_upwards`.
The Filter Game, worlds *Limits in ℝ* and *Limit Theorems*, proves the
standard limit theorems this way.

*Theorem* (limit theorems). The statements in the first column hold;
the second column gives their Mathlib names.

:::table +header
* + Statement
  + Mathlib
* + eventually equal sequences have the same limit
  + `Filter.Tendsto.congr'`
* + subsequences have the same limit
  + `StrictMono.tendsto_atTop` with `Filter.Tendsto.comp`
* + limit of a sum and of a product
  + `Filter.Tendsto.add`, `Filter.Tendsto.mul`
* + squeeze theorem
  + `tendsto_of_tendsto_of_tendsto_of_le_of_le'`
* + a limit is unique
  + `tendsto_nhds_unique`
* + bounded times null tends to zero
  + `bdd_le_mul_tendsto_zero`
:::

# A worked example: `1 / (n + 1) → 0`
%%%
tag := "filter-worked-example"
%%%

*Example.* `1 / (n + 1) → 0` as `n → ∞`, stated with `Tendsto`,
`atTop` and `𝓝 0` and proved in the metric setting.

*Lemma* (Archimedean property, `exists_nat_gt`). For every real `x`
there is a natural number `N > x`.

```lean
example : Filter.Tendsto
    (fun n : ℕ => 1 / ((n : ℝ) + 1))
    Filter.atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Archimedes: some N > 1/ε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn => ?_⟩
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_lt_iff₀ hε] at hN
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity),
    div_lt_iff₀ (by positivity)]
  calc (1 : ℝ) < N * ε := hN
    _ ≤ n * ε := mul_le_mul_of_nonneg_right hn' hε.le
    _ < ε * (n + 1) := by linarith
```

The structure of the proof mirrors the classical epsilon-N argument
exactly: pick `N`, then show `n ≥ N → |1 / (n+1) - 0| < ε`. The
filter language lets us *state* convergence in one line; the actual
work is still the inequality manipulation. The Filter Game (world
*Limit Theorems*) proves the same statement without ε, by composing
limits.

# Ultrafilters
%%%
tag := "ultrafilters"
%%%

*Definition* (proper filter). A filter $`\mathcal F` is _proper_ if
$`\mathcal F \neq \bot`.

*Lemma.* $`\mathcal F \neq \bot \iff \emptyset \notin \mathcal F`.

*Definition* (ultrafilter). An _ultrafilter_ is a proper filter
$`\mathcal F` with
$`\forall \mathcal G \text{ proper}:\; \mathcal G \le \mathcal F \Rightarrow \mathcal F \le \mathcal G`.

*Remark.* That is, $`\mathcal F` is a maximal proper filter: no other
proper filter contains all sets of $`\mathcal F`.

*Proposition.* A proper filter $`\mathcal F` is an ultrafilter if and
only if for every $`A \subseteq X`, exactly one of $`A` and
$`X \setminus A` lies in $`\mathcal F`.

*Example.* The _principal ultrafilter_ of $`x_0` is
$`\mathcal P_{\{x_0\}} = \{A \subseteq X : x_0 \in A\}`.

*Theorem* (ultrafilter lemma). Every proper filter $`\mathcal F` extends
to an ultrafilter $`\mathcal U \le \mathcal F`.

*Proof idea.* Zorn's lemma, applied to the proper filters containing all
sets of $`\mathcal F`.

*Example.* On $`\mathbb N`, an ultrafilter containing $`\mathcal C` is
not principal; such ultrafilters exist only by choice.

*Remark.* Ultrafilters are used in logic (they correspond to consistent
complete theories) and in topology (compactifications, nonstandard
analysis).

In Lean, properness is the class `Filter.NeBot`, with one field
`ne' : f ≠ ⊥`. `Ultrafilter α` is a structure: a filter with proofs that
it is proper and maximal.

```
structure Ultrafilter (α : Type*) extends Filter α where
  protected neBot' : NeBot toFilter
  protected le_of_le :
    ∀ g, Filter.NeBot g → g ≤ toFilter → toFilter ≤ g
```

For `U : Ultrafilter α`, `U.neBot'` is a proof of
`(U : Filter α).NeBot`, and for `hg : g.NeBot` and `hgU : g ≤ ↑U`, the
term `U.le_of_le g hg hgU` is a proof of `↑U ≤ g`.

```lean
example {α : Type*} (U : Ultrafilter α) (s : Set α) :
    s ∈ U ∨ sᶜ ∈ U :=
  Ultrafilter.mem_or_compl_mem U s

example (s : Set ℕ) :
    s ∈ (pure 3 : Ultrafilter ℕ) ↔ 3 ∈ s :=
  Ultrafilter.mem_pure
```

`pure 3` is the principal ultrafilter: the sets containing `3`.
`Ultrafilter.of` gives an ultrafilter below a proper filter; it rests on
Zorn's lemma.

# Why filters are better for formalization
%%%
tag := "filters-advantages"
%%%

Why filters suit formalization:

1. *Unification.*  One definition of `Tendsto` replaces dozens of
   epsilon-delta variants.
2. *Composability.*  Limits compose naturally via `Filter.Tendsto.comp`.
3. *Algebraic structure.*  Filters form a {ref "complete-lattices"}[complete lattice], so we can
   take meets and joins of families of filters and reason about them
   order-theoretically.
4. *Avoidance of partial functions.*  Instead of "the limit of `f` at
   `x`" (which may not exist), we use `Tendsto f (𝓝 x) (𝓝 l)` as
   a proposition.
5. *Smooth interaction with topology.*  The neighborhood filter
   `nhds x` is the bridge between filters and topological spaces.
