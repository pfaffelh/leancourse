import VersoManual
import Manual.Meta
import Leancourse.Markup
import Leancourse.DoDraw
import Mathlib

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open MyDef
open scoped ENNReal Topology
open MeasureTheory
open MeasureTheory.Measure (dirac)

set_option pp.rawOnError true
set_option verso.docstring.allowMissing true

#doc (Manual) "Monads and discrete probability" =>
%%%
htmlSplit := .never
tag := "probability"
%%%

A probability distribution on a countable type `α` is a measure `P : Measure α` of total mass one. Distributions form a monad: `dirac a` is `pure a`, the image `P.map f` is `map`, and `P.bind κ`, the experiment in two steps, is `bind`. Bernoulli, binomial and hypergeometric distributions are built from these three operations. On a countable type every function is measurable, so the monad laws hold without hypotheses.

This is the setting of [The Probability Game](https://lean.mathematik.uni-freiburg.de/pg/), played in the lab of week 15. The chapter uses its names, including the notation `do_draw`. The [slides](slides/2-7-probability/) follow the chapter section by section.

The chapter first defines monads, as a mathematical notion and as the Lean class `Monad`, and then treats distributions as a monad.

# Monads
%%%
tag := "monad-definition"
%%%

A monad describes _generalized elements_ of a set: a set of possible values, a value that may be missing, a random value. It is given by three pieces of data.

*Definition* (monad). A _monad_ $`T` on sets consists of

1. for every set $`X` a set $`TX`,
2. for every set $`X` a map $`\eta_X : X \to TX`, the _unit_,
3. for every map $`f : X \to TY` a map $`f^* : TX \to TY`, the _extension_ (or _bind_),

with the _left unit_, _right unit_ and _associativity_ laws: for all $`f : X \to TY` and $`g : Y \to TZ`

$$`f^* \circ \eta_X = f, \qquad \eta_X^* = \mathrm{id}_{TX}, \qquad g^* \circ f^* = (g^* \circ f)^*.`

*Remark.* This form of the definition is also called a _Kleisli triple_. In Lean, the class `Monad` has `pure` for $`\eta` and `bind t f` for $`f^*(t)` ({ref "monads-in-lean"}[Monads in Lean] below). The laws are the class `LawfulMonad`. Its fields include the left unit `pure_bind`, the associativity law `bind_assoc`, and `bind_pure_comp` and `id_map`, which tie `map` to `bind`. The right unit `bind_pure` is not a field; it is a theorem, proved from `bind_pure_comp` and `id_map`.

## Reading a monad
%%%
number := false
tag := "reading-monad"
%%%

*Remark.* An element $`t \in TX` is read as a generalized element of $`X`. The unit $`\eta_X(x)` is the plain element $`x`, seen as a generalized one. For $`f : X \to TY`, the value $`f^*(t)` applies $`f` to each possible value of $`t` and collects the results. The left unit law says that applying $`f` to a plain element $`x` gives $`f(x)`. The right unit law says that replacing every value by itself changes nothing. Associativity says that two steps $`f` and then $`g` can be grouped either way.

Two more operations follow from $`\eta` and $`(\cdot)^*`.

*Definition* (map). For a map $`f : X \to Y` let $`Tf = (\eta_Y \circ f)^* : TX \to TY`.

*Remark.* This is the operation `map`. It is Lean's default `map f t = t >>= pure ∘ f`; the field `bind_pure_comp` of `LawfulMonad` requires it.

*Definition* (flattening). Let $`\mu_X = (\mathrm{id}_{TX})^* : TTX \to TX`.

*Remark.* $`\mu_X` flattens a generalized element of generalized elements; this is the operation `join`.

*Lemma.* For all $`f : X \to Y`, $`g : Y \to Z` and $`h : X \to TY`:

$$`T\mathrm{id}_X = \mathrm{id}_{TX}, \qquad T(g \circ f) = Tg \circ Tf, \qquad h^* = \mu_Y \circ Th.`

*Remark.* The first two equations are the _functor laws_. The third shows that a monad can equally be given by $`T` on maps, $`\eta` and $`\mu`.

*Definition* (Kleisli composition). For $`f : X \to TY` and $`g : Y \to TZ` let $`g \bullet f = g^* \circ f : X \to TZ`.

*Lemma.* For all $`f : X \to TY`, $`g : Y \to TZ` and $`h : Z \to TW`:

$$`(h \bullet g) \bullet f = h \bullet (g \bullet f), \qquad \eta_Y \bullet f = f, \qquad f \bullet \eta_X = f.`

*Proof.* Associativity, right unit and left unit law, in this order.

*Remark.* So maps $`X \to TY` compose like maps, with $`\eta` as identity; the three laws of a monad say exactly this.

## Examples
%%%
number := false
tag := "monad-examples"
%%%

*Examples.*

:::table (align := left) +header
* + $`TX`
  + $`\eta_X(x)`
  + $`f^*(t)`
  + $`t` is
  + maps $`X \to TY` are
* + subsets $`\mathcal P(X)`
  + $`\{x\}`
  + $`\bigcup_{x \in t} f(x)`
  + a set of possible values
  + relations
* + finite subsets of $`X`
  + $`\{x\}`
  + $`\bigcup_{x \in t} f(x)`
  + a finite set of possible values
  + finitely branching relations
* + $`X \sqcup \{\bot\}`
  + $`x`
  + $`f(t)`, and $`f^*(\bot) = \bot`
  + a value that may be missing
  + partial maps
* + filters on $`X`
  + $`\{A : x \in A\}`
  + $`\{B : \{x : B \in f(x)\} \in t\}`
  + a generalized subset
  + —
* + distributions on a countable $`X`
  + $`\delta_x`
  + $`b \mapsto \sum_x t(\{x\})\, f(x)(\{b\})`
  + a random value
  + Markov kernels
:::

*Remark.* For subsets, $`Tf(A) = \bigcup_{x \in A} \{f(x)\} = f(A)` is the image of $`A`, and $`\mu` is the union of a family of sets. For $`X \sqcup \{\bot\}`, a map $`X \to Y \sqcup \{\bot\}` is a partial map, and $`g \bullet f` is the composition of partial maps: undefined as soon as one step is undefined. The last row is the subject of this chapter, from {ref "discrete-measures"}[Distributions on a countable type] on.

# Monads in Lean
%%%
tag := "monads-in-lean"
%%%

In Lean a monad is a typeclass on a function `m : Type u → Type v`. In simplified form (the real class `Monad` extends `Applicative` and `Bind`, which supply further operations with default values):

```
class Monad (m : Type u → Type v) where
  pure : α → m α
  bind : m α → (α → m β) → m β
```

The dictionary to the definition above:

:::table (align := left) +header
* + mathematics
  + Lean
* + $`TX`
  + `m α`
* + $`\eta_X(x)`
  + `pure x`
* + $`f^*(t)`
  + `bind t f`, written `t >>= f`
* + $`Tf(t)`
  + `f <$> t`, that is `Functor.map f t`
* + the three laws
  + the class `LawfulMonad m`
:::

`Monad` only contains the operations. The laws are a separate class `LawfulMonad`, a `Prop`, so that an instance of `Monad` does not have to come with proofs. Its fields for the monad laws, in simplified form (the real class extends `LawfulApplicative`, which brings `id_map` and further laws):

```
class LawfulMonad (m : Type u → Type v) [Monad m] where
  bind_pure_comp (f : α → β) (x : m α) :
    x >>= (fun a => pure (f a)) = f <$> x
  pure_bind (x : α) (f : α → m β) : pure x >>= f = f x
  bind_assoc (x : m α) (f : α → m β) (g : β → m γ) :
    x >>= f >>= g = x >>= fun x => f x >>= g
```

A hypothesis `[LawfulMonad m]` gives the left unit law and associativity as rewriting rules for `>>=`. The right unit law `bind_pure : x >>= pure = x` is a theorem, proved from `bind_pure_comp` and `id_map : id <$> x = x`.

The type `Option α` is $`\alpha \sqcup \{\bot\}`: its elements are `some a` and `none`, and `none` plays the role of $`\bot`. `Option` is a `Monad` instance. A partial map is a function to `Option`, and `>>=` chains partial maps:

```lean
def half (n : ℕ) : Option ℕ :=
  if n % 2 = 0 then some (n / 2) else none

example : (pure 12 >>= half >>= half) = some 3 := rfl
example : (pure 6 >>= half >>= half) = none := rfl
```

Halving `6` once gives `3`, and halving `3` fails; from then on the result stays `none`.

## `do`-notation
%%%
number := false
tag := "do-notation"
%%%

A chain of `>>=` with nested `fun` is hard to read. Lean has `do`-notation for every monad:

- `let x ← t` followed by the rest `k x` is `t >>= fun x => k x`;
- `return e` is `pure e`.

```lean
example : (do
    let x ← half 12
    let y ← half x
    return x + y) = some 9 := rfl

example : (do
    let x ← half 12
    let y ← half x
    return x + y) = (half 12 >>= fun x =>
      half x >>= fun y => pure (x + y)) := rfl
```

A `do`-block reads like a program. For a random value it reads like the description of an experiment, as in {ref "do-draw"}[`do_draw`] below. The laws hold for `Option` and are available as general lemmas for every `LawfulMonad`:

```lean
example (a : ℕ) (f : ℕ → Option ℕ) :
    (pure a >>= f) = f a := pure_bind a f

example (t : Option ℕ) : t >>= pure = t :=
  bind_pure t
```

# Monads in mathematics
%%%
tag := "monads"
%%%

The examples of the {ref "monad-examples"}[table above] exist in Mathlib. Their operations `pure`, `map` and `bind` have appeared under other names:

:::table (align := left) +header
* + type
  + `pure a`
  + `map f`
  + `bind s f`
* + `Option α`
  + `some a`
  + `Option.map f`
  + `Option.bind s f`
* + `Set α`
  + `{a}`
  + the image `f '' s`
  + the union `⋃ a ∈ s, f a`
* + `Finset α`
  + `{a}`
  + `s.image f`
  + `s.biUnion f`
* + `Filter α`
  + `𝓟 {a}`
  + `Filter.map f F`
  + `Filter.bind F f`
* + `Measure α`
  + `dirac a`, the sure outcome `a`
  + `P.map f`, the image distribution
  + `P.bind κ`: draw `a` from `P`, then draw from `κ a`
:::

`Option` is a `Monad` instance; the other four are not. `Set` and `Filter` have monad structures that are not instances, `Finset` is a monad only when every proposition is decidable, and `Measure` cannot be an instance at all: `Measure α` needs a σ-algebra `[MeasurableSpace α]`, while `Monad m` asks for a function `m : Type → Type`. The sections below say why for `Set`, `Finset` and `Filter`.

## Sets
%%%
number := false
tag := "set-monad"
%%%

`Set` has a global `map` (an instance of `Functor`), and `f <$> s` is the image $`Tf(s) = f(s)`:

```lean
example (f : ℕ → ℕ) (s : Set ℕ) : f <$> s = f '' s := rfl
```

The monad structure exists as `Set.monad`, but it is not an instance: sets have no computational content, and a global `Monad Set` would make `do`-notation look like a program. It can be switched on locally, and then {ref "do-notation"}[`do`-notation] works for sets:

```lean
section SetMonad
attribute [local instance] Set.monad

def setPairs : Set (ℕ × ℕ) := do
  let x ← ({1, 2, 3} : Set ℕ)
  let y ← ({10, 20} : Set ℕ)
  return (x, y)

example : (3, 10) ∈ setPairs := by
  simp [setPairs]

end SetMonad
```

`bind s f` is `⋃ a ∈ s, f a`, so `setPairs` is the set of pairs `(x, y)` with `x ∈ {1, 2, 3}` and `y ∈ {10, 20}` (the product set `{1, 2, 3} ×ˢ {10, 20}`, typed `\xs`).

## Finite sets
%%%
number := false
tag := "finset-monad"
%%%

`Finset.image f s` and `Finset.biUnion s f` are `map` and `bind`, but both need `DecidableEq β`: a finite set has no duplicates, so the elements `f a` must be compared. For that reason the instance `Finset.instMonad` assumes `[(P : Prop) → Decidable P]`: `Finset` is a monad only when every proposition is decidable, that is, with the {ref "classical-tactic"}[`classical` tactic] (in a proof) or `open Classical in` (in a definition). In practice one writes `Finset.image` and `Finset.biUnion` directly:

```lean
example : ({1, 2} : Finset ℕ).biUnion (fun n => {n, 10 * n})
    = {1, 2, 10, 20} := by
  decide
```

## Filters
%%%
number := false
tag := "filter-monad"
%%%

For a {ref "filters"}[filter] `F : Filter α`, `Filter.map f F` is the pushforward: `t ∈ Filter.map f F ↔ f ⁻¹' t ∈ F`. This is the `map` of a global `Functor` instance, so `f <$> F` is `Filter.map f F`. `pure a` is the principal filter `𝓟 {a}`, which contains exactly the sets containing `a`:

```lean
example (f : ℕ → ℕ) (F : Filter ℕ) :
    f <$> F = Filter.map f F := rfl
```

The definition of a limit, `Tendsto f F G ↔ Filter.map f F ≤ G`, is a statement about this `map`:

```lean
example (f : ℕ → ℕ) (F G : Filter ℕ) :
    Filter.Tendsto f F G ↔ Filter.map f F ≤ G :=
  Iff.rfl
```

`Filter.bind F f` is the extension of the {ref "monad-examples"}[table]: `s ∈ Filter.bind F f ↔ {a | s ∈ f a} ∈ F` (`Filter.mem_bind'`).

`Filter.monad` is a `Monad`, but it is not an instance. `Filter` has a global `<*>`, given by `Filter.seq`. A global `Monad Filter` would bring a second `<*>`, derived from `bind`, and the two differ: a diamond.

The rest of the chapter is about the fourth row of the table.

# Distributions on a countable type
%%%
tag := "discrete-measures"
%%%

*Definition* (probability mass function). A _probability mass function_ on a set $`\Omega` is a map $`p : \Omega \to [0, \infty]` with $`\sum_{\omega \in \Omega} p(\omega) = 1`.

*Remark.* It follows that $`p(\omega) \le 1` for all $`\omega`, and that $`\{\omega : p(\omega) > 0\}` is countable. The textbook form takes $`\Omega` countable and $`p : \Omega \to \mathbb R` with $`0 \le p(\omega) \le 1` for all $`\omega \in \Omega` and $`\sum_{\omega \in \Omega} p(\omega) = 1`.

*Examples.*

- A fair die: $`\Omega = \{1, \dots, 6\}` and $`p(\omega) = 1/6`.
- The geometric distribution: $`\Omega = \mathbb N` and $`p(n) = 2^{-(n+1)}`, the number of tails before the first head when tossing a fair coin.

*Proposition.* A probability mass function $`p` on $`\Omega` defines a probability measure on the σ-algebra of all subsets of $`\Omega` by

$$`P(A) = \sum_{\omega \in A} p(\omega), \qquad A \subseteq \Omega.`

If $`\Omega` is countable, every probability measure $`P` on the power set arises in this way, from $`p(\omega) = P(\{\omega\})`.

*Proof idea.* σ-additivity of $`P` is the rearrangement of a series with nonnegative terms.

*Remark.* $`P` is the _discrete measure_ $`\sum_{\omega} p(\omega)\, \delta_\omega` (Dirac measures below). In Lean it is `Measure.sum (fun ω => p ω • dirac ω)`, the Probability Game calls it `Discrete p`, and for countable $`\Omega` every measure is of this form (`Measure.sum_smul_dirac`). So on a countable set a distribution and its mass function determine each other.

*In Lean.* In this chapter, as in the Probability Game, the distribution is the primary object, a `Measure`, and the masses are its values at singletons.

## Notation and naming conventions
%%%
number := false
tag := "probability-notation"
%%%

:::table +header
* + Symbol
  + Lean name
  + Reads as
* + `Measure α`
  + `MeasureTheory.Measure α`
  + "measure on α"
* + `P {a}`
  + `DFunLike.coe P {a}`
  + "the mass of P at a"
* + `dirac a`
  + `Measure.dirac a`
  + "the sure outcome a"
* + `P.map f`
  + `Measure.map f P`
  + "P moved along f"
* + `P.bind κ`
  + `Measure.bind P κ`
  + "draw from P, then from κ"
* + `κ ∘ₘ P`
  + `Measure.bind P κ`
  + how Mathlib prints `P.bind κ`
* + `do_draw`
  + `Measure.bind`, `Measure.dirac`
  + `do`-notation for measures
* + `ℝ≥0∞`
  + `ENNReal`
  + the masses, `[0, ∞]`
:::

## The discrete σ-algebra
%%%
number := false
tag := "discrete-sigma-algebra"
%%%

A measure needs a σ-algebra. On `Bool`, `ℕ`, `ℤ` and `Fin n` it is the σ-algebra of all subsets, which Mathlib records as `DiscreteMeasurableSpace α`. Every function out of such a type is measurable (`Measurable.of_discrete`):

```lean
example : DiscreteMeasurableSpace ℕ := inferInstance

example (f : ℕ → ℝ) : Measurable f := .of_discrete
```

This is why measurability plays no role in this chapter: every hypothesis `Measurable f` that a Mathlib lemma asks for is `.of_discrete`.

## Distributions
%%%
number := false
tag := "distributions"
%%%

A distribution is a measure `P : Measure α` with `[IsProbabilityMeasure P]`, that is `P Set.univ = 1`. There is no separate type of distributions: a distribution is a plain `Measure` with a property. Its masses are the values `P {a} : ℝ≥0∞` at the singletons. On `Bool` they add up to one:

```lean
example (P : Measure Bool) [IsProbabilityMeasure P] :
    P {true} + P {false} = 1 := by
  rw [← measure_union (by simp)
    (measurableSet_singleton false)]
  simpa using measure_univ (μ := P)
```

On a countable type the masses determine the measure (`Measure.ext_of_singleton`), and every measure is the sum of its point masses (`Measure.sum_smul_dirac`). An integral is a sum (`lintegral_countable'`):

```lean
example (P Q : Measure ℕ) (h : ∀ n, P {n} = Q {n}) :
    P = Q :=
  Measure.ext_of_singleton h

example (P : Measure ℕ) :
    Measure.sum (fun n => P {n} • dirac n) = P :=
  Measure.sum_smul_dirac P

example (P : Measure ℕ) (g : ℕ → ℝ≥0∞) :
    ∫⁻ n, g n ∂P = ∑' n, g n * P {n} :=
  lintegral_countable' g
```

The masses lie in `ℝ≥0∞`, as for every measure. Chapter {ref "numbers"}[2.1] describes how to compute there; `P.real s` is the value as a real number.

# `dirac`: a sure outcome
%%%
tag := "dirac"
%%%

*Definition* (Dirac measure). The _Dirac measure_ at $`a \in \Omega` is

$$`\delta_a(A) = 1 \text{ if } a \in A, \qquad \delta_a(A) = 0 \text{ if } a \notin A, \qquad A \subseteq \Omega.`

*Remark.* $`\delta_a` is the distribution of an experiment whose outcome is $`a` for sure. Its mass function is $`\omega \mapsto 1` if $`\omega = a` and $`0` otherwise.

In Lean, `dirac a` puts mass `1` on `a` and `0` elsewhere.

{docstring MeasureTheory.Measure.dirac}

```lean
example : dirac true {true} = 1 := by simp

example : dirac true {false} = 0 := by simp
```

`dirac` is `pure` of the monad.

# `map`: moving the mass
%%%
tag := "measure-map"
%%%

*Definition* (image measure). For a distribution $`P` on $`\Omega` and a map $`f : \Omega \to \Omega'` the _image measure_ is

$$`(P \circ f^{-1})(B) = P(f^{-1}(B)), \qquad B \subseteq \Omega'.`

*Remark.* If $`\omega` is drawn from $`P`, then $`f(\omega)` has distribution $`P \circ f^{-1}`.

*Lemma.* Let $`\Omega` be countable, $`P` a distribution on $`\Omega` and $`f : \Omega \to \Omega'`. Then for all $`b \in \Omega'`

$$`(P \circ f^{-1})(\{b\}) = \sum_{\omega \in \Omega : f(\omega) = b} P(\{\omega\}).`

*Proof.* $`f^{-1}(\{b\})` is the disjoint union of the $`\{\omega\}` with $`f(\omega) = b`, and $`P` is σ-additive.

*Example.* Two fair dice: $`\Omega = \{1, \dots, 6\}^2` with $`P(\{(i, j)\}) = 1/36` and $`f(i, j) = i + j`. Six pairs have sum $`7`, so the image measure gives $`7` the mass $`6/36`.

*Remark.* The image measure is $`Tf` of the distribution monad: by the formula for the extension in the {ref "monad-examples"}[table], $`(\eta \circ f)^*(P)(\{b\}) = \sum_\omega P(\{\omega\})\, \delta_{f(\omega)}(\{b\})`, the same sum.

In Lean, for `f : α → β`, the image `P.map f` gives `b` the mass that `P` gives to `f ⁻¹' {b}`. If `X : Ω → α` is a random variable on a space with distribution `P`, then `P.map X` is the distribution of `X`.

```lean
example (P : Measure Bool) (f : Bool → ℕ) (n : ℕ) :
    P.map f {n} = P (f ⁻¹' {n}) :=
  Measure.map_apply .of_discrete (measurableSet_singleton n)

example (P : Measure Bool) :
    P.map not {true} = P {false} := by
  rw [Measure.map_apply .of_discrete
    (measurableSet_singleton _)]
  congr 1
  ext b
  cases b <;> simp
```

`Measure.map_apply` asks that `f` and the set be measurable; here both hold by `.of_discrete` and `measurableSet_singleton`.

*Remark.* Mathlib's `Measure.map`, written `P.map f`, is defined for every `f`. For measurable `f` it agrees with $`P \circ f^{-1}` on measurable sets; otherwise it can be a junk value. On a countable type with all subsets measurable, every `f` is measurable.

The two functor laws:

```lean
example (P : Measure ℕ) : P.map id = P := Measure.map_id

example (P : Measure ℕ) (f g : ℕ → ℕ) :
    (P.map f).map g = P.map (g ∘ f) :=
  Measure.map_map .of_discrete .of_discrete
```

# `bind`: an experiment in two steps
%%%
tag := "measure-bind"
%%%

*Definition* (Markov kernel). A _Markov kernel_ $`\kappa` from $`\Omega` to $`\Omega'` is a measurable map that assigns to each $`a \in \Omega` a distribution $`\kappa(a)` on $`\Omega'`.

*Remark.* In Mathlib this is a `ProbabilityTheory.Kernel` (a measurable map `Ω → Measure Ω'`) with `ProbabilityTheory.IsMarkovKernel` (every `κ a` is a probability measure). On a countable $`\Omega` with all subsets measurable, every map is measurable; the Lean code below uses a plain `κ : α → Measure β`.

*Example.* Pick one of two coins with probability $`1/2` each; coin $`i` shows heads with probability $`p_i`. The kernel $`\kappa(i) = p_i\, \delta_{\mathrm{heads}} + (1 - p_i)\, \delta_{\mathrm{tails}}` gives the result of a throw with coin $`i`.

*Definition* (bind). Let $`\Omega` be countable, $`P` a distribution on $`\Omega` and $`\kappa` a Markov kernel from $`\Omega` to $`\Omega'`. The _bind_ $`\kappa^*(P)` is the distribution on $`\Omega'` with mass function

$$`\kappa^*(P)(\{b\}) = \sum_{a \in \Omega} P(\{a\})\, \kappa(a)(\{b\}), \qquad b \in \Omega'.`

*Remark.* The _two-stage experiment_ draws $`a` from $`P` and then $`b` from $`\kappa(a)`; $`\kappa^*(P)` is the distribution of $`b`, a mixture of the distributions $`\kappa(a)` with weights $`P(\{a\})`. Mathlib's `Measure.bind` is defined for all measures, as $`\kappa^*(P)(B) = \int \kappa(a)(B)\, P(da)`; on a countable set the integral is the sum above.

*Example.* For the two coins, heads has probability $`\tfrac12 p_1 + \tfrac12 p_2`.

*Proposition.* With $`\eta(a) = \delta_a` and the extension $`\kappa^*`, distributions on countable sets form a monad.

*Proof idea.* Each law is an identity between sums.

- Left unit, $`\kappa^*(\delta_a) = \kappa(a)`: the sum has one term.
- Right unit, $`\delta^*(P) = P`: $`\sum_a P(\{a\})\, \delta_a(\{b\}) = P(\{b\})`.
- Associativity: two nested sums with nonnegative terms may be interchanged.

*Remark.* In Mathlib: `Measure.dirac_bind`, `Measure.bind_dirac`, `Measure.bind_bind` (with measurability hypotheses, automatic on a countable type). The map is `P.bind (fun a => dirac (f a)) = P.map f` (`Measure.bind_dirac_eq_map`), that is $`Tf = (\eta \circ f)^*`.

*In Lean.* In this chapter the family `κ : α → Measure β` is the kernel, and the two-stage experiment is `P.bind κ`. Its mass at `b` sums over the first step:

```lean
theorem bind_singleton {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    [Countable α] [DiscreteMeasurableSpace α]
    [MeasurableSingletonClass α]
    [MeasurableSingletonClass β]
    (P : Measure α) (κ : α → Measure β) (b : β) :
    P.bind κ {b} = ∑' a, P {a} * κ a {b} := by
  rw [Measure.bind_apply (measurableSet_singleton b)
      Measurable.of_discrete.aemeasurable,
    lintegral_countable']
  exact tsum_congr fun a => mul_comm _ _
```

On `Bool` the sum has two terms, one for each way to reach `true`:

```lean
example (P : Measure Bool) (κ : Bool → Measure Bool) :
    P.bind κ {true}
      = P {true} * κ true {true}
        + P {false} * κ false {true} := by
  rw [bind_singleton, tsum_fintype, Fintype.sum_bool]
```

Mathlib defines `bind` through `join`. `P.map κ` is a distribution on `Measure β`, a random distribution, and `join` flattens it into a distribution on `β`. Mathlib prints `P.bind κ` as `κ ∘ₘ P`.

{docstring MeasureTheory.Measure.join}

```lean
example (P : Measure ℕ) (κ : ℕ → Measure ℕ) :
    P.bind κ = (P.map κ).join := rfl
```

# The monad laws
%%%
tag := "monad-laws"
%%%

Three laws make `dirac` and `bind` a monad. A fourth says that `map` is a `bind`. In Mathlib each law carries the measurability hypotheses in the last column; on a countable type they all hold.

:::table (align := left) +header
* + law
  + statement
  + Mathlib
  + hypothesis
* + left unit
  + `(dirac a).bind κ = κ a`
  + `Measure.dirac_bind`
  + `Measurable κ`
* + right unit
  + `P.bind dirac = P`
  + `Measure.bind_dirac`
  + —
* + associativity
  + `(P.bind κ).bind η = P.bind (fun a => (κ a).bind η)`
  + `Measure.bind_bind`
  + `κ`, `η` a.e. measurable
* + `map` from `bind`
  + `P.bind (fun a => dirac (f a)) = P.map f`
  + `Measure.bind_dirac_eq_map`
  + `Measurable f`
:::

```lean
section MonadLaws
variable {α β γ : Type*}
  [MeasurableSpace α] [DiscreteMeasurableSpace α]
  [MeasurableSpace β] [DiscreteMeasurableSpace β]
  [MeasurableSpace γ]

example (a : α) (κ : α → Measure β) :
    (dirac a).bind κ = κ a :=
  Measure.dirac_bind .of_discrete a

example (P : Measure α) : P.bind dirac = P :=
  Measure.bind_dirac

example (P : Measure α) (κ : α → Measure β)
    (η : β → Measure γ) :
    (P.bind κ).bind η = P.bind (fun a => (κ a).bind η) :=
  Measure.bind_bind Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable

example (P : Measure α) (f : α → β) :
    P.bind (fun a => dirac (f a)) = P.map f :=
  Measure.bind_dirac_eq_map P .of_discrete

end MonadLaws
```

*Remark.* Every law about `map` follows from these four, by writing `map` as `bind` with `dirac`. A map before a second step is absorbed into the kernel:

```lean
example {α β γ : Type*}
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] [DiscreteMeasurableSpace β]
    [MeasurableSpace γ]
    (P : Measure α) (f : α → β) (κ : β → Measure γ) :
    (P.map f).bind κ = P.bind (fun a => κ (f a)) := by
  rw [← Measure.bind_dirac_eq_map _ .of_discrete,
    Measure.bind_bind Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable]
  simp_rw [Measure.dirac_bind
    (Measurable.of_discrete (f := κ))]
```

# `do`-notation: `do_draw`
%%%
tag := "do-draw"
%%%

`Measure` is not a `Monad`, so the ordinary `do` is not available. Lean's `do` elaborator takes its operations as a parameter (`Lean.Elab.Do.elabDoWith`). The file `Leancourse/DoDraw.lean` passes `Measure.dirac` and `Measure.bind` and calls the result `do_draw`, as the Probability Game does:

- `let x ← P` followed by the rest `k x` is `P.bind (fun x => k x)`;
- `return e` is `dirac e`.

```lean
example (P : Measure Bool) (κ : Bool → Measure Bool) :
    (do_draw let x ← P; κ x) = P.bind κ := rfl
```

Two fair coins, and the number of heads:

```lean
noncomputable def coin : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • dirac true
    + (1 / 2 : ℝ≥0∞) • dirac false

noncomputable def heads : Measure ℕ := do_draw
  let x ← coin
  let y ← coin
  return x.toNat + y.toNat

example : heads = coin.bind (fun x =>
    coin.bind (fun y => dirac (x.toNat + y.toNat))) :=
  rfl

example : heads {1} = 1 / 2 := by
  simp [heads, bind_singleton, tsum_fintype, coin]
  rw [← two_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel two_ne_zero
      ENNReal.ofNat_ne_top, one_mul]
```

In `do_draw` form the monad laws say how blocks are rewritten:

:::table (align := left) +header
* + law
  + the block
  + equals
* + left unit
  + `do_draw let x ← dirac a; κ x`
  + `κ a`
* + right unit
  + `do_draw let x ← P; return x`
  + `P`
* + associativity
  + `do_draw let y ← (do_draw let x ← P; κ x); η y`
  + `do_draw let x ← P; let y ← κ x; η y`
* + `map`
  + `do_draw let x ← P; return f x`
  + `P.map f`
:::

# Bernoulli and binomial
%%%
tag := "bernoulli-binomial"
%%%

*Definition* (Bernoulli distribution). For points $`x, y` and $`p \in [0, 1]` the _Bernoulli distribution_ is $`\mathrm{Ber}(x, y, p) = p\, \delta_x + (1 - p)\, \delta_y`.

*Notation.* $`\mathrm{Ber}(p) = \mathrm{Ber}(1, 0, p)`, a distribution on $`\{0, 1\}`.

*Definition* (binomial distribution). For $`n \in \mathbb N` and $`p \in [0, 1]`, let $`U` be a random subset of $`\{0, \dots, n - 1\}` that contains each element independently with probability $`p`. The _binomial distribution_ $`\mathrm{Bin}(n, p)` is the distribution of $`|U|`.

*Remark.* So $`\mathrm{Bin}(n, p)` is the distribution of the number of successes in $`n` independent Bernoulli trials. In Mathlib: `ProbabilityTheory.bernoulliMeasure x y p` is $`\mathrm{Ber}(x, y, p)`, with `p` in the unit interval; `ProbabilityTheory.binomial n p` is the image of `ProbabilityTheory.setBernoulli` (the random subset $`U` of `Set.Iio n`) under the cardinality `Set.ncard`.

*Theorem* (binomial formula). For all $`n \in \mathbb N`, $`p \in [0, 1]` and $`k \in \{0, \dots, n\}`

$$`\mathrm{Bin}(n, p)(\{k\}) = \binom{n}{k} p^k (1 - p)^{n - k}.`

*Remark.* In Mathlib this is `ProbabilityTheory.binomial_singleton`. The textbook defines $`\mathrm{Bin}(n, p)` by this formula.

*Proposition.* For $`p \in [0, 1]`: $`\mathrm{Bin}(0, p) = \delta_0`, and for all $`n \in \mathbb N`, $`\mathrm{Bin}(n + 1, p)` is the distribution of $`X + Y` with $`X \sim \mathrm{Ber}(p)` and $`Y \sim \mathrm{Bin}(n, p)` independent:

$$`\mathrm{Bin}(n + 1, p) = \kappa^*(\mathrm{Ber}(p)), \qquad \kappa(x) = \mathrm{Bin}(n, p) \circ (y \mapsto x + y)^{-1}.`

*Proof idea.* Compare the masses at $`k`; this is Pascal's rule $`\binom{n+1}{k} = \binom{n}{k-1} + \binom{n}{k}`.

*Remark.* The Probability Game, and the Lean code below, define $`\mathrm{Bin}(n, p)` by this recursion. The binomial formula is then a theorem about the recursion.

*In Lean.* A Bernoulli trial with success probability `p` is the sum of two point masses. (The game takes `p : I`, a number of the unit interval, so that `1 - p` needs no hypothesis.)

```lean
noncomputable def Ber (p : ℝ≥0∞) : Measure Bool :=
  p • dirac true + (1 - p) • dirac false

example (p : ℝ≥0∞) : Ber p {true} = p := by
  simp [Ber]

example (p : ℝ≥0∞) (hp : p ≤ 1) :
    IsProbabilityMeasure (Ber p) := by
  constructor
  simp [Ber, add_tsub_cancel_of_le hp]
```

The program `binomial` follows the two-stage description: one trial, then the remaining `n` trials, and the sum.

```lean
noncomputable def binomial (p : ℝ≥0∞) : ℕ → Measure ℕ
  | 0 => dirac 0
  | n + 1 => do_draw
    let X ← Ber p
    let Y ← binomial p n
    return X.toNat + Y

example (p : ℝ≥0∞) : binomial p 0 = dirac 0 := rfl

example (p : ℝ≥0∞) :
    binomial p 1 = (Ber p).map Bool.toNat := by
  simp only [binomial]
  simp_rw [Measure.dirac_bind
    (Measurable.of_discrete (α := ℕ)), add_zero]
  exact Measure.bind_dirac_eq_map _ .of_discrete
```

The recursion is structural, so the defining equations hold by `rfl`.

*Theorem* (binomial formula, for the program `binomial`). For all `p`, `k` and `m`:

```
binomial p (k + m) {k}
  = p ^ k * (1 - p) ^ m * (k + m).choose k
```

*Proof idea.* Induction, with the monad laws.

*Remark.* This is the goal of the game's world *Binomial*. The game builds the hypergeometric distribution in the same way, as draws without replacement.

# Beyond countable types
%%%
tag := "beyond-discrete"
%%%

*Remark.* On `ℝ` the σ-algebra is the Borel σ-algebra, not every function is measurable, and the hypotheses in the table of {ref "monad-laws"}[the monad laws] stay. A measurable family `κ` is a `ProbabilityTheory.Kernel`, and Mathlib's probability theory, in the namespace `ProbabilityTheory` and the files under `Mathlib/Probability`, is written with measures and kernels. Continuous distributions are not part of this course.
