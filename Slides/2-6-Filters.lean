import VersoSlides
import Slides.Live
import Verso.Doc.Concrete
import Mathlib

open VersoSlides
open VersoLive

set_option pp.rawOnError true

/-
Deck for the chapter "Filters in Mathlib" of part 2 (Mathematics), two
lectures. It follows the chapter section by section: motivation,
filters as generalized subsets, the definition, the order, principal
filter, `atTop`, `cofinite`, the neighbourhood filter `𝓝 x`; then
`map` and `comap`, `Tendsto`, continuity, `Eventually` and
`Frequently`, limits through the order, the worked example
`1 / (n + 1) → 0`, ultrafilters, why filters suit formalization. Each
notion first gets a slide with the mathematical definition, then the
Lean side. Names and examples follow the Filter Game, which the
students play in the lab of the second lecture. The notation table,
which opens the chapter, comes here at the end as a reference.
-/

namespace SlidesFilters
open Filter Topology

#doc (Slides) "Filters in Mathlib" =>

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

# Filters

Mathematics — chapter 6

:::class "key"
A filter is a *generalized subset*. One definition of limit covers sequences, functions and limits at infinity.
:::

:::notes
The one idea of the lecture. Come back to it.
In the lab of the second lecture the students play the Filter Game;
the names on the Lean slides are the names of the game.
:::

# The problem

Three $`\varepsilon`-$`\delta` definitions from analysis:

:::::class "thm"
::::vstack
*Definition (limit of a sequence).* $`a_n \to l \;:\iff\; \forall \varepsilon > 0, \exists N, \forall n \ge N, |a_n - l| < \varepsilon`
::::
:::::

:::::class "thm"
::::vstack
*Definition (limit of a function).* $`f(x) \to l` as $`x \to x_0` $`:\iff\; \forall \varepsilon > 0, \exists \delta > 0, \forall x, 0 < |x - x_0| < \delta \Rightarrow |f(x) - l| < \varepsilon`
::::
:::::

:::::class "thm"
::::vstack
*Definition (limit at infinity).* $`f(x) \to \infty` as $`x \to \infty` $`:\iff\; \forall M, \exists N, \forall x \ge N, f(x) \ge M`
::::
:::::

:::class "key"
One shape: *for good enough inputs, the output lies in a given set.*
:::

:::notes
Do not read the quantifiers out loud — the students know them.
The point is only that the three look alike.
:::

# The idea

:::class "mslide"
*Remark* (heuristic). A filter on $`X` is a _generalized subset_ of $`X`. Every subset gives a filter. Other filters stand for ideas no single subset describes: an infinitesimal neighbourhood of a point, a neighbourhood of $`\infty`.
:::

Newton wanted $`dx` to be a number infinitesimally close to $`0`.
A filter is how we get that back.

:::class "key"
A generalized subset $`\mathcal F` of $`X` is pinned down by the *actual* sets that contain it.
:::

:::notes
Stress that we never say what F *is* — only which sets contain it.
That move is the whole trick.
:::

# Filters

:::::class "thm"
::::vstack
*Definition (filter).* Let $`X` be a set. A _filter_ on $`X` is a collection $`\mathcal F` of subsets of $`X` with

1. $`X \in \mathcal F`,
2. $`\forall A, B \subseteq X:\; A \in \mathcal F \wedge A \subseteq B \Rightarrow B \in \mathcal F`,
3. $`\forall A, B \subseteq X:\; A \in \mathcal F \wedge B \in \mathcal F \Rightarrow A \cap B \in \mathcal F`.
::::
:::::

*Examples.* The sets containing a point $`x_0`; the subsets of $`\mathbb N` containing a tail $`\{N, N+1, \dots\}`; the subsets of $`\mathbb R` containing an interval $`(x - \varepsilon, x + \varepsilon)`.

*Remark.* Many books also require $`\emptyset \notin \mathcal F`. Mathlib does not: the collection of _all_ subsets of $`X` is a filter too.

:::class "key"
Read $`A \in \mathcal F` as "$`A` contains the generalized subset $`\mathcal F`".
:::

:::notes
Read the three axioms in the picture: a set containing F stays so when
enlarged; two sets containing F meet in a set containing F; X contains
everything.
:::

# Filters in Lean

```live -panel -stretch
structure MyFilter (α : Type) where
  sets : Set (Set α)
  univ_sets : Set.univ ∈ sets
  sets_of_superset {S T} :
    S ∈ sets → S ⊆ T → T ∈ sets
  inter_sets {S T} :
    S ∈ sets → T ∈ sets → S ∩ T ∈ sets
```

Mathlib's {name}`Filter` has the same three fields, and so does the Filter Game. For `F : Filter α` and `S : Set α`, `S ∈ F` means `S ∈ F.sets`.

:::class "key"
`S ∈ F` morally means `F ⊆ S`. That expression does not type-check: `F` is not a set.
:::

# The axioms as rules

```
Filter.univ_mem        : univ ∈ F
Filter.mem_of_superset : S ∈ F → S ⊆ T → T ∈ F
Filter.inter_mem       : S ∈ F → T ∈ F → S ∩ T ∈ F
```

```live -panel -stretch
example {α : Type*} (F : Filter α) {S T U : Set α}
    (hS : S ∈ F) (hT : T ∈ F) (h : S ∩ T ⊆ U) :
    U ∈ F :=
  mem_of_superset (inter_mem hS hT) h
```

:::class "key"
The pattern of most filter proofs: intersect what you have, then enlarge.
:::

:::notes
Mathlib does not require the empty set to be outside a filter. The
filter of all sets, ⊥, is a filter, as a ring is an ideal of itself.
With ⊥ allowed, the meet F ⊓ G (sets a ∩ b, a ∈ F, b ∈ G) is always a
filter: 𝓟 s ⊓ 𝓟 sᶜ = ⊥. Game, world Filters: these three rules.
:::

# The order on filters

:::::class "thm"
::::vstack
*Definition (order on filters).* For filters $`\mathcal F, \mathcal G` on $`X`:

$$`\mathcal F \le \mathcal G \;:\iff\; \forall A \subseteq X:\; A \in \mathcal G \Rightarrow A \in \mathcal F, \quad \text{that is,} \quad \mathcal G \subseteq \mathcal F.`
::::
:::::

*Remark.* The inclusion is _reversed_. As generalized subsets, $`\mathcal F \le \mathcal G` says "$`\mathcal F` lies inside $`\mathcal G`": every set that contains $`\mathcal G` contains $`\mathcal F`.

:::::class "thm"
::::vstack
*Lemma.* The smallest filter $`\bot` contains all subsets of $`X`; the largest is $`\top = \{X\}`. The supremum $`\mathcal F \sqcup \mathcal G = \mathcal F \cap \mathcal G` consists of the sets in both.
::::
:::::

:::class "key"
The smaller the filter, the more sets it has. Read $`\mathcal F \le \mathcal G` as "$`\mathcal F` is finer than $`\mathcal G`".
:::

:::notes
Draw two blobs F inside G and a set S around G: S then also surrounds
F. That is why the collections go the other way.
:::

# The order in Lean

```live -panel -stretch
example {α : Type*} (F G : Filter α) :
    F ≤ G ↔ ∀ S ∈ G, S ∈ F := le_def
example {α : Type*} (S : Set α) :
    S ∈ (⊥ : Filter α) := mem_bot
example {α : Type*} (S : Set α) :
    S ∈ (⊤ : Filter α) ↔ S = Set.univ := mem_top
example {α : Type*} (F G : Filter α) (S : Set α) :
    S ∈ F ⊔ G ↔ S ∈ F ∧ S ∈ G := mem_sup
```

:::class "key"
{name Filter.le_def}`le_def` turns `F ≤ G` into a statement about sets. Then work with `∈`.
:::

# A proof with `le_def`

Mathlib's definition of `≤` on filters:

```
instance : PartialOrder (Filter α) where
  le f g := ∀ ⦃U : Set α⦄, U ∈ g → U ∈ f
```

For `h : F ≤ G` and `hU : U ∈ G`: `h hU : U ∈ F`.

```live -panel -stretch
example {α : Type*} {F G H : Filter α}
    (h₁ : F ≤ G) (h₂ : G ≤ H) : F ≤ H := by
  rw [le_def] at *
  intro S hS
  exact h₁ S (h₂ S hS)
```

A set in `H` is in `G`, hence in `F`.

:::class "key"
Every proof about `≤` on filters starts like this: `rw [le_def]`, `intro S hS`.
:::

# Principal filters

:::::class "thm"
::::vstack
*Definition (principal filter).* For $`A \subseteq X`, the _principal filter_ of $`A` is

$$`\mathcal P_A = \{ B \subseteq X : A \subseteq B \}.`
::::
:::::

*Remark.* It is the generalized subset given by the ordinary subset $`A`.

:::::class "thm"
::::vstack
*Lemma.* For $`A, B \subseteq X` and a filter $`\mathcal F` on $`X`:

- $`\mathcal P_A \le \mathcal P_B \iff A \subseteq B`: on principal filters, $`\le` is $`\subseteq`.
- $`\mathcal F \le \mathcal P_A \iff A \in \mathcal F`.
- $`\mathcal P_X = \top` and $`\mathcal P_\emptyset = \bot`.
::::
:::::

# Principal filters in Lean

Mathlib writes `𝓟 S` ({name}`Filter.principal`), typed `\McP`.

```live -panel -stretch
example {α : Type*} (S T : Set α) :
    T ∈ 𝓟 S ↔ S ⊆ T := mem_principal
example {α : Type*} (S : Set α) : S ∈ 𝓟 S :=
  mem_principal_self S
example {α : Type*} : 𝓟 (Set.univ : Set α) = ⊤ :=
  principal_univ
example {α : Type*} (S T : Set α) :
    𝓟 S ≤ 𝓟 T ↔ S ⊆ T := principal_mono
```

:::class "key"
On principal filters, `≤` is `⊆`.
:::

# Infima of filters

:::::class "thm"
::::vstack
*Definition (meet).* For filters $`\mathcal F, \mathcal G` on $`X`: $`\mathcal F \sqcap \mathcal G = \{A \cap B : A \in \mathcal F,\; B \in \mathcal G\}`.
::::
:::::

:::::class "thm"
::::vstack
*Lemma.* With $`\le`, the filters on $`X` form a complete lattice. $`\mathcal F \sqcap \mathcal G` is the infimum of $`\mathcal F` and $`\mathcal G`. Every family $`(\mathcal F_i)_{i \in I}` has an infimum $`\inf_i \mathcal F_i`, the largest filter below all $`\mathcal F_i`.
::::
:::::

:::::class "thm"
::::vstack
*Lemma (directed infima).* Let $`I \neq \emptyset` and $`\forall i, j \;\exists k:\; \mathcal F_k \le \mathcal F_i \wedge \mathcal F_k \le \mathcal F_j`. Then $`A \in \inf_i \mathcal F_i \iff \exists i:\; A \in \mathcal F_i`.
::::
:::::

*Example.* $`\mathcal P_A \sqcap \mathcal P_B = \mathcal P_{A \cap B}`.

:::notes
Mathlib defines the meet of two filters by this formula; infima of
families come from the complete lattice. The next two filters,
atTop and 𝓝 x, are defined in Mathlib as such infima.
:::

# The filter at infinity

:::::class "thm"
::::vstack
*Definition (filter at infinity).* Let $`X` be a preorder and $`[a, \infty) = \{x \in X : a \le x\}`. The _filter at infinity_ is

$$`\mathcal F_\infty = \inf_{a \in X} \mathcal P_{[a, \infty)}.`
::::
:::::

:::::class "thm"
::::vstack
*Lemma.* Let $`X \neq \emptyset` be directed: $`\forall a, b \;\exists c:\; a \le c \wedge b \le c`. Then $`A \in \mathcal F_\infty \iff \exists N \;\forall n \ge N:\; n \in A`.
::::
:::::

:::::class "proof"
::::vstack
*Proof.* Directed infima: $`a, b \le c \Rightarrow [c, \infty) \subseteq [a, \infty) \cap [b, \infty)`.
::::
:::::

*Examples.* On $`\mathbb N`: the sets that contain a tail $`\{N, N+1, \dots\}`. On $`\mathbb R`: the sets that contain some $`[a, \infty)`.

# The filter at infinity is not principal

:::::class "thm"
::::vstack
*Lemma.* On $`\mathbb N`, $`\mathcal F_\infty` is not principal.
::::
:::::

:::::class "proof"
::::vstack
*Proof.* Every tail lies in $`\mathcal F_\infty`. If $`\mathcal F_\infty = \mathcal P_A`, then $`A` lies in every tail; their intersection is empty, so $`A = \emptyset`. But $`\emptyset \notin \mathcal F_\infty`.
::::
:::::

:::class "key"
A neighbourhood of $`\infty`, although $`\infty` is not a natural number.
:::

# `atTop` in Lean

Mathlib's {name}`Filter.atTop` is defined on every preorder, as an infimum:

```
def atTop [Preorder α] : Filter α :=
  ⨅ a, 𝓟 (Ici a)
```

The body is not used in proofs. For `h : S ∈ atTop`, {name}`Filter.mem_atTop_sets` gives `mem_atTop_sets.1 h : ∃ a, ∀ b, a ≤ b → b ∈ S`. The game calls the collection of sets `atTopˢ`.

```live -panel -stretch
example (S : Set ℕ) :
    S ∈ (atTop : Filter ℕ) ↔ ∃ a, ∀ b, a ≤ b → b ∈ S :=
  mem_atTop_sets
```

# A set in `atTop`

```live -panel -stretch
example : {n : ℕ | n ≥ 100} ∈ (atTop : Filter ℕ) := by
  rw [mem_atTop_sets]
  exact ⟨100, fun b hb ↦ hb⟩
```

:::class "key"
A set is in `atTop` if it contains a tail `[a, ∞)`.
:::

# The cofinite filter

:::::class "thm"
::::vstack
*Definition (cofinite filter).* The _cofinite filter_ on $`X` ("all but finitely many points") is

$$`\mathcal C = \{ A \subseteq X : X \setminus A \text{ is finite} \}.`
::::
:::::

:::::class "thm"
::::vstack
*Lemma.* $`\mathcal C` is a filter.
::::
:::::

:::::class "proof"
::::vstack
*Proof.* $`X \setminus X = \emptyset` is finite, complements shrink when sets grow, and $`X \setminus (A \cap B) = (X \setminus A) \cup (X \setminus B)` is finite.
::::
:::::

# The cofinite filter on ℕ and ℤ

:::::class "thm"
::::vstack
*Lemma.* On $`\mathbb N`, $`\mathcal C = \mathcal F_\infty`.
::::
:::::

:::::class "proof"
::::vstack
*Proof.* A set with finite complement contains a tail, and a tail has finite complement.
::::
:::::

*Examples.*

- On $`\mathbb Z`: a set in $`\mathcal C` contains both tails $`(-\infty, -a]` and $`[a, \infty)`.
- The even numbers lie neither in $`\mathcal C` nor in $`\mathcal F_\infty`.

# `cofinite` in Lean

```live -panel -stretch
example (α : Type*) (S : Set α) :
    S ∈ (cofinite : Filter α) ↔ Sᶜ.Finite := mem_cofinite
example : (cofinite : Filter ℕ) = atTop :=
  Nat.cofinite_eq_atTop
example : (cofinite : Filter ℤ) = atBot ⊔ atTop :=
  Int.cofinite_eq
```

*Definition.* {name}`Filter.atBot` is `⨅ a, 𝓟 (Set.Iic a)`. By {name}`Filter.mem_atBot_sets`, its sets are those containing a tail `(-∞, a]`.

:::class "key"
In the game you prove `cofinite ≤ atTop` on `ℕ` by hand, from the definitions.
:::

# Neighbourhoods

:::::class "thm"
::::vstack
*Definition (neighbourhood filter).* For $`x \in \mathbb R`, the _neighbourhood filter_ of $`x` is

$$`\mathcal N(x) = \{ A \subseteq \mathbb R : \exists \varepsilon > 0:\; (x - \varepsilon, x + \varepsilon) \subseteq A \}.`
::::
:::::

*Remark.* In a metric space, take balls $`B_\varepsilon(x)` instead of intervals. Mathlib defines $`\mathcal N(x)` for every topological space, as the infimum of the principal filters $`\mathcal P_U` over the open sets $`U \ni x`; on $`\mathbb R` this is the definition above (next slides).

:::class "key"
$`\mathcal N(x)` is the generalized subset "points infinitesimally close to $`x`".
:::

# Punctured neighbourhoods

:::::class "thm"
::::vstack
*Definition (punctured neighbourhood filter).* For $`x \in \mathbb R`,

$$`\dot{\mathcal N}(x) = \{ A \subseteq \mathbb R : \exists \varepsilon > 0:\; (x - \varepsilon, x + \varepsilon) \setminus \{x\} \subseteq A \}.`
::::
:::::

*Remark.* $`\dot{\mathcal N}(x) = \mathcal N(x) \sqcap \mathcal P_{\mathbb R \setminus \{x\}}`; this is how Mathlib defines it.

:::::class "thm"
::::vstack
*Lemma.* $`\mathcal N(x)` is not principal.
::::
:::::

:::::class "proof"
::::vstack
*Proof.* Every $`A \in \mathcal N(x)` contains $`x`. If $`\mathcal N(x) = \mathcal P_A`, then $`A` lies in every $`(x - \varepsilon, x + \varepsilon)`, so $`A = \{x\}`. But $`\{x\} \notin \mathcal N(x)`.
::::
:::::

# `𝓝 x` in Lean

Mathlib writes `𝓝 x` ({name}`nhds`, typed `\nhds`) and `𝓝[≠] x` for the punctured version ({name}`nhdsWithin`):

```
irreducible_def nhds (x : X) : Filter X :=
  ⨅ s ∈ { s : Set X | x ∈ s ∧ IsOpen s }, 𝓟 s
def nhdsWithin (x : X) (s : Set X) : Filter X :=
  𝓝 x ⊓ 𝓟 s
```

`nhds` is irreducible: for `h : S ∈ 𝓝 x`, use {name}`mem_nhds_iff`, `mem_nhds_iff.1 h : ∃ t ⊆ S, IsOpen t ∧ x ∈ t`.

# `𝓝 x` on `ℝ`

```live -panel -stretch
example (x : ℝ) (S : Set ℝ) :
    S ∈ 𝓝 x ↔ ∃ ε > 0, Set.Ioo (x - ε) (x + ε) ⊆ S := by
  simp [Metric.mem_nhds_iff, Real.ball_eq_Ioo]
example (x : ℝ) : 𝓝[≠] x = 𝓝 x ⊓ 𝓟 {x}ᶜ := rfl
```

`⊓` is the infimum of filters: near `x`, and in the complement of `{x}`.

:::notes
End of the first lecture.
:::

# Image filters

:::::class "thm"
::::vstack
*Definition (image filter).* For $`f : X \to Y` and a filter $`\mathcal F` on $`X`, the _image filter_ is

$$`f_* \mathcal F = \{ B \subseteq Y : f^{-1}(B) \in \mathcal F \}.`
::::
:::::

:::::class "thm"
::::vstack
*Lemma.* $`f_* \mathcal F` is a filter.
::::
:::::

:::::class "proof"
::::vstack
*Proof.* $`f^{-1}(Y) = X`, and $`f^{-1}` preserves $`\subseteq` and $`\cap`.
::::
:::::

*Examples.* $`f_* \mathcal P_A = \mathcal P_{f(A)}`: the image of a set. For a sequence $`a : \mathbb N \to \mathbb R`: $`B \in a_* \mathcal F_\infty` iff $`a_n \in B` for all large $`n`.

:::notes
Start of the second lecture. The game, world Map and Limit, builds the
image filter by hand.
:::

# `Filter.map` in Lean

```
def map (m : α → β) (f : Filter α) : Filter β where
  sets := preimage m ⁻¹' f.sets
  univ_sets := univ_mem
  sets_of_superset hs st :=
    mem_of_superset hs fun _x hx ↦ st hx
  inter_sets hs ht := inter_mem hs ht
```

For `h : S ∈ map f F`: `h : f ⁻¹' S ∈ F`, by definition.

```live -panel -stretch
example {α β : Type*} (f : α → β) (F : Filter α)
    (S : Set β) : S ∈ map f F ↔ f ⁻¹' S ∈ F := mem_map
example {α β : Type*} (f : α → β) (S : Set α) :
    map f (𝓟 S) = 𝓟 (f '' S) := map_principal
```

:::class "key"
`map f (𝓟 S) = 𝓟 (f '' S)`: the image filter of a principal filter is the principal filter of the image.
:::

# `Filter.comap`: the pullback

*Definition.* `comap m G` consists of the sets `s` with `m ⁻¹' t ⊆ s` for some `t ∈ G`: the counterpart of the preimage.

```live -panel -stretch
example {α β : Type*} (m : α → β) (G : Filter β)
    (s : Set α) :
    s ∈ comap m G ↔ ∃ t ∈ G, m ⁻¹' t ⊆ s := mem_comap
example {α β : Type*} (m : α → β) (F : Filter α)
    (G : Filter β) :
    map m F ≤ G ↔ F ≤ comap m G := map_le_iff_le_comap
```

:::class "key"
*Lemma.* `map m F ≤ G ↔ F ≤ comap m G`, as `m '' s ⊆ t ↔ s ⊆ m ⁻¹' t` (chapter 2.3). So `map m` and `comap m` form a _Galois connection_ ({name}`GaloisConnection`, lemma {name}`Filter.gc_map_comap`).
:::

# Limits along filters

:::::class "thm"
::::vstack
*Definition (limit along a filter).* Let $`f : X \to Y`, $`\mathcal F` a filter on $`X` and $`\mathcal G` a filter on $`Y`. Then $`f` _tends to_ $`\mathcal G` _along_ $`\mathcal F` if

$$`f_* \mathcal F \le \mathcal G.`
::::
:::::

:::::class "thm"
::::vstack
*Lemma.* $`f` tends to $`\mathcal G` along $`\mathcal F` $`\iff \forall B \in \mathcal G:\; f^{-1}(B) \in \mathcal F`.
::::
:::::

# Limits along filters: examples

:::class "mslide"
*Examples.*
:::

:::table +colHeaders +rowSeps
*
  * statement
  * $`\mathcal F`
  * $`\mathcal G`
*
  * $`a_n \to l`
  * $`\mathcal F_\infty` on $`\mathbb N`
  * $`\mathcal N(l)`
*
  * $`\lim_{x \to x_0} f(x) = l`
  * $`\dot{\mathcal N}(x_0)`
  * $`\mathcal N(l)`
*
  * $`f` continuous at $`x_0`
  * $`\mathcal N(x_0)`
  * $`\mathcal N(f(x_0))`
*
  * $`f(x) \to \infty` as $`x \to \infty`
  * at $`\infty` on $`\mathbb R`
  * at $`\infty` on $`\mathbb R`
:::

*Remark.* For $`a_n \to l` and $`B = (l - \varepsilon, l + \varepsilon)`: $`|a_n - l| < \varepsilon` for all large $`n`.

# `Filter.Tendsto` in Lean

```live -panel -stretch
example {α β : Type*} (f : α → β) (F : Filter α)
    (G : Filter β) : Tendsto f F G ↔ map f F ≤ G :=
  Iff.rfl
example {α β : Type*} (f : α → β) (F : Filter α)
    (G : Filter β) :
    Tendsto f F G ↔ ∀ S ∈ G, f ⁻¹' S ∈ F := tendsto_def
```

Mathlib's definition:

```
def Tendsto (f : α → β) (l₁ : Filter α) (l₂ : Filter β) :=
  l₁.map f ≤ l₂
```

For `h : Tendsto f F G` and `hS : S ∈ G`: `h hS : f ⁻¹' S ∈ F`.

:::class "key"
`Tendsto f F G`: `f` maps the generalized subset `F` into the generalized subset `G`.
:::

# Example: `n + k` tends to infinity

```live -panel -stretch
example (k : ℕ) :
    Tendsto (fun n : ℕ => n + k) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  exact ⟨b, fun n hn => by omega⟩
```

{name}`Filter.tendsto_atTop_atTop` unfolds `atTop` on both sides: for every bound `b` there is an `i` with `b ≤ f n` for all `n ≥ i`.

:::class "key"
For a tendsto statement between concrete filters: rewrite with the characterization of both filters, then do the arithmetic.
:::

# One definition instead of three

:::table +colHeaders +rowSeps
*
  * classical statement
  * filter version
*
  * $`a_n \to l` as $`n \to \infty`
  * `Tendsto a atTop (𝓝 l)`
*
  * $`f(x) \to l` as $`x \to x_0`
  * `Tendsto f (𝓝[≠] x₀) (𝓝 l)`
*
  * $`f(x) \to l` as $`x \to \infty`
  * `Tendsto f atTop (𝓝 l)`
*
  * $`f(x) \to \infty` as $`x \to \infty`
  * `Tendsto f atTop atTop`
*
  * $`f` continuous at $`x_0`
  * `Tendsto f (𝓝 x₀) (𝓝 (f x₀))`
:::

:::class "key"
Change the two filters, keep the definition.
:::

:::notes
The same definition gives sequence limits, function limits, limits
at infinity and continuity.
:::

# Check: sequences

*Lemma* ({name}`Metric.tendsto_atTop`). `Tendsto u atTop (𝓝 a) ↔ ∀ ε > 0, ∃ N, ∀ n ≥ N, dist (u n) a < ε`. On `ℝ`, `dist x y = |x - y|` ({name}`Real.dist_eq`).

```live -panel -stretch
example (a : ℕ → ℝ) (l : ℝ) :
    Tendsto a atTop (𝓝 l) ↔
    ∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - l| < ε := by
  rw [Metric.tendsto_atTop]
  simp [Real.dist_eq]
```

:::class "key"
For sequences in `ℝ`, `Tendsto` is the $`\varepsilon`-$`N` definition.
:::

# Check: limits of functions

```live -panel -stretch
example (f : ℝ → ℝ) (x₀ l : ℝ) :
    Tendsto f (𝓝[≠] x₀) (𝓝 l) ↔ ∀ ε > 0, ∃ δ > 0,
      ∀ x, x ≠ x₀ → |x - x₀| < δ → |f x - l| < ε := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  simp [Real.dist_eq]
```

:::class "key"
With `𝓝 x₀` in place of `𝓝[≠] x₀`, the value at `x₀` would count and force `l = f x₀`: that is continuity at `x₀`.
:::

# Continuity in Lean

```live -panel -stretch
example (f : ℝ → ℝ) (x : ℝ) :
    ContinuousAt f x ↔ Tendsto f (𝓝 x) (𝓝 (f x)) :=
  Iff.rfl
example (f : ℝ → ℝ) (x : ℝ) :
    ContinuousAt f x ↔ ∀ ε > 0, ∃ δ > 0,
      ∀ y, dist y x < δ → dist (f y) (f x) < ε :=
  Metric.continuousAt_iff
example (f : ℝ → ℝ) :
    Continuous f ↔ ∀ x, ContinuousAt f x :=
  continuous_iff_continuousAt
```

:::class "key"
{name}`ContinuousAt` *is* a `Tendsto`; the $`\varepsilon`-$`\delta` form is a lemma.
:::

:::notes
In the game (world Continuity) the second statement is called
continuousAt_iff_eps_delta; in Mathlib it is Metric.continuousAt_iff.
:::

# Composition

```
Tendsto.comp :
  Tendsto g G H → Tendsto f F G → Tendsto (g ∘ f) F H
Continuous.tendsto :
  Continuous f → ∀ x, Tendsto f (𝓝 x) (𝓝 (f x))
```

```live -panel -stretch
example {a : ℕ → ℝ} {l : ℝ} (h : Tendsto a atTop (𝓝 l)) :
    Tendsto (fun n => Real.exp (a n)) atTop
      (𝓝 (Real.exp l)) :=
  (Real.continuous_exp.tendsto l).comp h
```

:::class "key"
If `a → l` and `f` is continuous at `l`, then `f ∘ a → f l`: one lemma, {name}`Filter.Tendsto.comp`.
:::

# Eventually and frequently

Let $`\mathcal F` be a filter on $`X` and $`P` a property of the points of $`X`.

:::::class "thm"
::::vstack
*Definition (eventually).* $`P` holds _eventually_ along $`\mathcal F` if $`\{x : P(x)\} \in \mathcal F`.
::::
:::::

:::::class "thm"
::::vstack
*Definition (frequently).* $`P` holds _frequently_ along $`\mathcal F` if $`\neg P` does not hold eventually, that is, $`\{x : \neg P(x)\} \notin \mathcal F`.
::::
:::::

*Examples.* "$`n` is even" holds frequently along $`\mathcal F_\infty`, but not eventually. In general:

:::table +colHeaders +rowSeps
*
  * filter
  * eventually
  * frequently
*
  * $`\mathcal F_\infty` on $`\mathbb N`
  * for all $`n \ge N`, some $`N`
  * for infinitely many $`n`
*
  * $`\mathcal N(x)`
  * on some $`(x - \varepsilon, x + \varepsilon)`
  * somewhere in every $`(x - \varepsilon, x + \varepsilon)`
*
  * $`\mathcal C`
  * for all but finitely many $`x`
  * for infinitely many $`x`
:::

# `Filter.Eventually` in Lean

*Definition.* `∀ᶠ x in F, P x` is notation for {name}`Filter.Eventually`:

```
protected def Eventually (p : α → Prop)
    (f : Filter α) : Prop :=
  { x | p x } ∈ f
```

For `h : ∀ᶠ x in F, P x`: `h : {x | P x} ∈ F`, so the filter axioms apply to `h`.

```live -panel -stretch
example {α : Type*} (P : α → Prop) (F : Filter α) :
    (∀ᶠ x in F, P x) ↔ {x | P x} ∈ F := eventually_iff
example {P : ℕ → Prop} :
    (∀ᶠ n in atTop, P n) ↔ ∃ N, ∀ n ≥ N, P n :=
  eventually_atTop
```

:::class "key"
Along `atTop`, `∀ᶠ` is "from some `N` on", without writing the `N`.
:::

# Combining `∀ᶠ`

```live -panel -stretch
example {α : Type*} {F : Filter α} {P Q : α → Prop}
    (hP : ∀ᶠ x in F, P x) (hQ : ∀ᶠ x in F, Q x) :
    ∀ᶠ x in F, P x ∧ Q x :=
  hP.and hQ
```

{name}`Filter.Eventually.and` intersects the two sets: the third filter axiom.

# `Filter.Frequently` in Lean

*Definition.* `∃ᶠ x in F, P x` is notation for {name}`Filter.Frequently`:

```
protected def Frequently (p : α → Prop)
    (f : Filter α) : Prop :=
  ¬∀ᶠ x in f, ¬p x
```

For `h : ∃ᶠ x in F, P x` and `hn : ∀ᶠ x in F, ¬ P x`: `h hn : False`.

```live -panel -stretch
example {α : Type*} (P : α → Prop) (F : Filter α) :
    (¬ ∀ᶠ x in F, P x) ↔ ∃ᶠ x in F, ¬ P x :=
  not_eventually
example {P : ℕ → Prop} :
    (∃ᶠ n in atTop, P n) ↔ ∀ N, ∃ n ≥ N, P n :=
  frequently_atTop
```

:::class "key"
Along `atTop` on `ℕ`: `∀ᶠ` is "from some point on", `∃ᶠ` is "infinitely often".
:::

:::notes
Game, world Eventually: the even numbers are not in atTop, and "n is
even" holds frequently. Leave the proofs to the game.
:::

# `filter_upwards`

```live -panel -stretch
example {α : Type*} {F : Filter α} {P Q R : α → Prop}
    (hP : ∀ᶠ x in F, P x) (hQ : ∀ᶠ x in F, Q x)
    (h : ∀ x, P x → Q x → R x) :
    ∀ᶠ x in F, R x := by
  filter_upwards [hP, hQ] with x hP hQ
  exact h x hP hQ
```

:::class "key"
`filter_upwards [h₁, h₂] with x h₁ h₂` intersects the hypotheses and leaves the pointwise goal.
:::

# Limits through the order

*Lemma.* In $`\mathbb R`: $`a_n \to l` iff for all $`l' < l < l''`, eventually $`l' < a_n < l''`. {name}`tendsto_order` says this for any filter:

```
tendsto_order : Tendsto f F (𝓝 a) ↔
  (∀ a' < a, ∀ᶠ x in F, a' < f x) ∧
  (∀ a' > a, ∀ᶠ x in F, f x < a')
```

```live -panel -stretch
example (u : ℕ → ℝ) (a b : ℝ)
    (hu : Tendsto u atTop (𝓝 a)) (hab : a < b) :
    ∀ᶠ n in atTop, u n < b :=
  (tendsto_order.1 hu).2 b hab
```

:::class "key"
No $`\varepsilon`, no $`N`: limits become statements with `∀ᶠ`, combined with `filter_upwards`.
:::

# A worked example: 1/(n+1) → 0

```live -panel -stretch
example : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1))
    atTop (𝓝 0) := by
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

:::class "key"
The statement takes one line. The work is the same inequality as in the $`\varepsilon`-$`N` proof.
:::

:::notes
The game proves the same statement without ε, by composing limits
(world Limit Theorems).
:::

# Ultrafilters

:::::class "thm"
::::vstack
*Definition (proper filter).* A filter $`\mathcal F` is _proper_ if $`\mathcal F \neq \bot`.
::::
:::::

:::::class "thm"
::::vstack
*Lemma.* $`\mathcal F \neq \bot \iff \emptyset \notin \mathcal F`.
::::
:::::

:::::class "thm"
::::vstack
*Definition (ultrafilter).* An _ultrafilter_ is a proper filter $`\mathcal F` with $`\forall \mathcal G \text{ proper}:\; \mathcal G \le \mathcal F \Rightarrow \mathcal F \le \mathcal G`.
::::
:::::

*Remark.* That is, $`\mathcal F` is a maximal proper filter: no other proper filter contains all sets of $`\mathcal F`.

:::::class "thm"
::::vstack
*Proposition.* A proper filter $`\mathcal F` is an ultrafilter $`\iff \forall A \subseteq X:` exactly one of $`A` and $`X \setminus A` lies in $`\mathcal F`.
::::
:::::

# Existence of ultrafilters

*Example.* The principal ultrafilter $`\mathcal P_{\{x_0\}} = \{A \subseteq X : x_0 \in A\}`.

:::::class "thm"
::::vstack
*Theorem (ultrafilter lemma).* Every proper filter $`\mathcal F` extends to an ultrafilter $`\mathcal U \le \mathcal F`.
::::
:::::

:::::class "proof"
::::vstack
*Proof idea.* Zorn's lemma, applied to the proper filters containing all sets of $`\mathcal F`.
::::
:::::

*Example.* On $`\mathbb N`, an ultrafilter containing $`\mathcal C` is not principal; it exists only by choice.

*Remark.* Ultrafilters are used in logic (complete consistent theories) and topology (compactifications, nonstandard analysis).

# Ultrafilters in Lean

{name}`Ultrafilter` is a structure: a filter with proofs that it is proper and maximal.

```
structure Ultrafilter (α : Type*) extends Filter α where
  protected neBot' : NeBot toFilter
  protected le_of_le :
    ∀ g, Filter.NeBot g → g ≤ toFilter → toFilter ≤ g
```

For `U : Ultrafilter α`: `U.neBot' : (U : Filter α).NeBot`, and `U.le_of_le g hg hgU : ↑U ≤ g` for `hg : g.NeBot`, `hgU : g ≤ ↑U`.

```live -panel -stretch
example {α : Type*} (U : Ultrafilter α) (S : Set α) :
    S ∈ U ∨ Sᶜ ∈ U := Ultrafilter.mem_or_compl_mem U S
```

# Principal ultrafilters in Lean

```live -panel -stretch
example (S : Set ℕ) :
    S ∈ (pure 3 : Ultrafilter ℕ) ↔ 3 ∈ S :=
  Ultrafilter.mem_pure
```

`pure 3`: the principal ultrafilter, the sets containing `3`. {name}`Ultrafilter.of` gives an ultrafilter below a proper filter (Zorn).

# Why filters suit formalization

- *One definition.* `Tendsto` replaces dozens of $`\varepsilon`-$`\delta` variants.

- *Composition.* Limits compose with `Tendsto.comp`.

- *Order.* Filters form a complete lattice: meets and joins of families exist.

- *No partial functions.* Instead of "the limit of `f` at `x`", which may not exist, the proposition `Tendsto f (𝓝 x) (𝓝 l)`.

- *Topology.* The neighbourhood filter `𝓝 x` connects filters with topological spaces.

# Notation

::::class "small"
:::table +colHeaders +rowSeps
*
  * symbol
  * Lean name
  * reads as
  * typed as
*
  * `S ∈ F`
  * `S ∈ F.sets`
  * S is F-large; morally `F ⊆ S`
  * `\in`
*
  * `F ≤ G`
  * `LE.le F G`
  * F is finer than G
  * `\le`
*
  * `𝓟 S`
  * `Filter.principal S`
  * the principal filter of S
  * `\McP`
*
  * `𝓝 x`
  * `nhds x`
  * the neighbourhood filter at x
  * `\nhds`
*
  * `f ⁻¹' S`
  * `Set.preimage f S`
  * the preimage of S under f
  * `\inv'`
*
  * `∀ᶠ x in F, P x`
  * `Filter.Eventually P F`
  * eventually P, along F
  * `\all\^f`
*
  * `∃ᶠ x in F, P x`
  * `Filter.Frequently P F`
  * frequently P, along F
  * `\ex\^f`
:::
::::

# Summary

- A filter is a generalized subset, given by the sets that contain it: upward closed, closed under `∩`, contains `univ`.

- `F ≤ G` means `G.sets ⊆ F.sets`: the smaller the filter, the more sets.

- Examples: `𝓟 S`, `atTop`, `cofinite`, `𝓝 x`.

- `Tendsto f F G` is `map f F ≤ G`; it covers every classical limit and continuity.

- `∀ᶠ x in F, P x` is `{x | P x} ∈ F`; combine such hypotheses with `filter_upwards`.
