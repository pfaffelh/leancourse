import VersoSlides
import Slides.Live
import Verso.Doc.Concrete
import Mathlib
import Leancourse.DoDraw

open VersoSlides
open VersoLive

set_option pp.rawOnError true

/-
Deck for the chapter "Monads and discrete probability" of part 2
(Mathematics), the last lecture of the course. It follows the chapter
section by section, after an introduction to monads (Kleisli triples,
examples, `Monad`, `Option`, `do`): monads in mathematics (sets, finite
sets, filters, measures), distributions on a countable type, `dirac`, `map`, `bind`,
the monad laws, `do_draw`, Bernoulli and binomial, beyond countable
types. Names as in the Probability Game.
-/

namespace SlidesProbability
open scoped ENNReal Topology
open MeasureTheory
open MeasureTheory.Measure (dirac)

#doc (Slides) "Monads and discrete probability" =>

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

# Monads and discrete probability

Mathematics — chapter 7

A *monad* describes generalized elements: a set of possible values, a value that may be missing, a random value.

:::class "key"
Distributions on a countable set form a monad. Bernoulli and binomial distributions are short programs in it.
:::

# Monads

A *monad* $`T` on sets consists of

- for every set $`X` a set $`TX`,
- for every set $`X` a map $`\eta_X : X \to TX`, the *unit*,
- for every map $`f : X \to TY` a map $`f^* : TX \to TY`, the *extension* (or *bind*),

such that for all $`f : X \to TY` and $`g : Y \to TZ`

$$`f^* \circ \eta_X = f, \qquad \eta_X^* = \mathrm{id}_{TX}, \qquad g^* \circ f^* = (g^* \circ f)^*.`

The three laws are the *left unit*, *right unit* and *associativity* laws.

# Reading a monad

An element $`t \in TX` is a *generalized element* of $`X`. The unit $`\eta_X(x)` is the plain element $`x`. For $`f : X \to TY`, $`f^*(t)` applies $`f` to each possible value of $`t` and collects the results.

A map $`f : X \to Y` gives $`Tf = (\eta_Y \circ f)^* : TX \to TY`, and $`\mu_X = (\mathrm{id}_{TX})^* : TTX \to TX` flattens. From the laws:

$$`T\mathrm{id}_X = \mathrm{id}_{TX}, \qquad T(g \circ f) = Tg \circ Tf, \qquad f^* = \mu_Y \circ Tf.`

:::class "key"
Maps $`X \to TY` compose by $`g \bullet f = g^* \circ f`; the laws say this composition is associative with unit $`\eta`.
:::

# Examples of monads

::::class "small"
:::table +colHeaders +rowSeps
*
  * $`TX`
  * $`\eta_X(x)`
  * $`f^*(t)`
  * $`t` is
  * maps $`X \to TY` are
*
  * subsets $`\mathcal P(X)`
  * $`\{x\}`
  * $`\bigcup_{x \in t} f(x)`
  * a set of possible values
  * relations
*
  * finite subsets of $`X`
  * $`\{x\}`
  * $`\bigcup_{x \in t} f(x)`
  * a finite set of possible values
  * finitely branching relations
*
  * $`X \sqcup \{\bot\}`
  * $`x`
  * $`f(t)`, and $`f^*(\bot) = \bot`
  * a value that may be missing
  * partial maps
*
  * filters on $`X`
  * $`\{A : x \in A\}`
  * $`\{B : \{x : B \in f(x)\} \in t\}`
  * a generalized subset
  * —
*
  * distributions on a countable $`X`
  * $`\delta_x`
  * $`b \mapsto \sum_x t(\{x\})\, f(x)(\{b\})`
  * a random value
  * Markov kernels
:::
::::

For subsets, $`Tf(A) = \bigcup_{x \in A} \{f(x)\} = f(A)` is the image.

# Monads in Lean

In simplified form (the real class extends `Applicative` and `Bind`):

```
class Monad (m : Type u → Type v) where
  pure : α → m α
  bind : m α → (α → m β) → m β
```

`m` is $`T`, `pure` is $`\eta`, and `bind t f`, written `t >>= f`, is $`f^*(t)`. `f <$> t` is $`Tf(t)`. The laws are the class {name}`LawfulMonad`. `Option α` is $`\alpha \sqcup \{\bot\}`, with `none` for $`\bot`:

```live -panel -stretch
def half (n : ℕ) : Option ℕ :=
  if n % 2 = 0 then some (n / 2) else none

example : (pure 12 >>= half >>= half) = some 3 := rfl
example : (pure 6 >>= half >>= half) = none := rfl
```

# `do`-notation

In a `do`-block, `let x ← t` followed by `k x` is `t >>= fun x => k x`, and `return e` is `pure e`.

```live -panel -stretch
example : (do
    let x ← half 12
    let y ← half x
    return x + y) = some 9 := rfl

example (a : ℕ) (f : ℕ → Option ℕ) :
    (pure a >>= f) = f a := pure_bind a f
example (t : Option ℕ) : t >>= pure = t := bind_pure t
```

:::class "key"
A `do`-block reads like a program; for a random value it reads like the description of an experiment.
:::

# The examples in Mathlib

::::class "small"
:::table +colHeaders +rowSeps
*
  * type
  * `pure a`
  * `map f`
  * `bind s f`
*
  * `Option α`
  * `some a`
  * `Option.map f`
  * `Option.bind s f`
*
  * `Set α`
  * `{a}`
  * the image `f '' s`
  * the union `⋃ a ∈ s, f a`
*
  * `Finset α`
  * `{a}`
  * `s.image f`
  * `s.biUnion f`
*
  * `Filter α`
  * `𝓟 {a}`
  * `Filter.map f F`
  * `Filter.bind F f`
*
  * `Measure α`
  * `dirac a`, the sure outcome
  * `P.map f`, the image distribution
  * `P.bind κ`: draw `a` from `P`, then from `κ a`
:::
::::

`Option` is a `Monad` instance; the other four are not.

:::class "key"
`Measure` cannot be one: `Measure α` needs `[MeasurableSpace α]`, `Monad m` asks for `m : Type → Type`.
:::

# Sets

```live -panel -stretch
example (f : ℕ → ℕ) (s : Set ℕ) : f <$> s = f '' s := rfl

section
attribute [local instance] Set.monad

def setPairs : Set (ℕ × ℕ) := do
  let x ← ({1, 2, 3} : Set ℕ)
  let y ← ({10, 20} : Set ℕ)
  return (x, y)

example : (3, 10) ∈ setPairs := by simp [setPairs]
end
```

`Set.monad` is not an instance: sets have no computational content, and a global `Monad Set` would make `do` look like a program.

# Finite sets

```live -panel -stretch
example : ({1, 2} : Finset ℕ).biUnion (fun n => {n, 10 * n})
    = {1, 2, 10, 20} := by
  decide
```

A finite set has no duplicates, so the elements `f a` must be compared: `Finset.biUnion` needs `[DecidableEq β]`, and `Finset.instMonad` needs `[(P : Prop) → Decidable P]`.

:::class "key"
`Finset` is a monad only with `classical` (in a proof) or `open Classical in` (in a definition). In practice: `Finset.image` and `Finset.biUnion`.
:::

# Filters

`Filter.map f F` is the pushforward: `t ∈ Filter.map f F ↔ f ⁻¹' t ∈ F`.

```live -panel -stretch
example (f : ℕ → ℕ) (F : Filter ℕ) :
    f <$> F = Filter.map f F := rfl
example (f : ℕ → ℕ) (F G : Filter ℕ) :
    Filter.Tendsto f F G ↔ Filter.map f F ≤ G := Iff.rfl
```

`pure a` is the principal filter `𝓟 {a}`: it contains the sets that contain `a`.

`Filter.monad` is not an instance. `Filter` has a global `<*>`, given by `Filter.seq`; a global `Monad Filter` would bring a second `<*>`, derived from `bind`, and the two differ: a diamond.

# Distributions on a countable set

Let $`\Omega` be countable. A *probability mass function* is a map $`p : \Omega \to [0, 1]` with $`\sum_{\omega \in \Omega} p(\omega) = 1`. It gives a probability measure on all subsets of $`\Omega`:

$$`P(A) = \sum_{\omega \in A} p(\omega), \qquad A \subseteq \Omega.`

Conversely $`p(\omega) = P(\{\omega\})`. The σ-algebra is the power set, and σ-additivity is the rearrangement of a series with nonnegative terms.

Examples: a fair die, $`p(\omega) = 1/6` on $`\{1, \dots, 6\}`; the geometric distribution, $`p(n) = 2^{-(n+1)}` on $`\mathbb N`.

# The discrete σ-algebra

A measure needs a σ-algebra. On `Bool`, `ℕ`, `ℤ`, `Fin n` it is the σ-algebra of all subsets: `DiscreteMeasurableSpace α`.

```live -panel -stretch
example : DiscreteMeasurableSpace ℕ := inferInstance

example (f : ℕ → ℝ) : Measurable f := .of_discrete
```

:::class "key"
Every hypothesis `Measurable f` that a Mathlib lemma asks for is `.of_discrete`.
:::

# Distributions in Lean

A distribution is a plain `Measure` with `[IsProbabilityMeasure P]`, that is `P Set.univ = 1`. Its masses are `P {a} : ℝ≥0∞`.

```live -panel -stretch
example (P : Measure Bool) [IsProbabilityMeasure P] :
    P {true} + P {false} = 1 := by
  rw [← measure_union (by simp)
    (measurableSet_singleton false)]
  simpa using measure_univ (μ := P)
```

:::class "key"
There is no separate type of distributions.
:::

# The masses determine the measure

```live -panel -stretch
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

:::class "key"
Every measure is the sum of its point masses; an integral is a sum.
:::

# Point masses and image measures

The *Dirac measure* at $`a \in \Omega` is the sure outcome $`a`:

$$`\delta_a(A) = 1 \text{ if } a \in A, \qquad \delta_a(A) = 0 \text{ otherwise}.`

For $`f : \Omega \to \Omega'` the *image measure* of $`P` is

$$`(P \circ f^{-1})(B) = P(f^{-1}(B)), \qquad (P \circ f^{-1})(\{b\}) = \sum_{f(\omega) = b} P(\{\omega\}).`

If $`\omega` is drawn from $`P`, then $`f(\omega)` has distribution $`P \circ f^{-1}`. Example: two fair dice, $`f(i, j) = i + j`; the image measure gives $`7` the mass $`6/36`.

# `dirac`: a sure outcome

`dirac a` puts mass `1` on `a` and `0` elsewhere: an experiment whose outcome is `a`.

```live -panel -stretch
example : dirac true {true} = 1 := by simp

example : dirac true {false} = 0 := by simp
```

:::class "key"
`dirac` is `pure` of the monad.
:::

# `map`: moving the mass

`P.map f` gives `b` the mass that `P` gives to `f ⁻¹' {b}`. If `X` is a random variable with distribution `P`, then `P.map X` is the distribution of `X`.

```live -panel -stretch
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

# The functor laws

```live -panel -stretch
example (P : Measure ℕ) : P.map id = P := Measure.map_id

example (P : Measure ℕ) (f g : ℕ → ℕ) :
    (P.map f).map g = P.map (g ∘ f) :=
  Measure.map_map .of_discrete .of_discrete
```

`Measure.map_apply` and `Measure.map_map` ask for measurable functions and sets; on a countable type both hold by `.of_discrete` and `measurableSet_singleton`.

# Two-stage experiments

A *Markov kernel* $`\kappa` from $`\Omega` to $`\Omega'` gives a distribution $`\kappa(a)` on $`\Omega'` for each $`a \in \Omega`. Draw $`a` from $`P`, then $`b` from $`\kappa(a)`. The distribution of $`b` is

$$`\kappa^*(P)(\{b\}) = \sum_{a \in \Omega} P(\{a\})\, \kappa(a)(\{b\}),`

a mixture of the $`\kappa(a)` with weights $`P(\{a\})`. Example: pick one of two coins with probability $`1/2` each; coin $`i` shows heads with probability $`p_i`. Heads has probability $`(p_1 + p_2)/2`.

:::class "key"
With $`\eta = \delta` and this extension, distributions form a monad. The left unit law $`\kappa^*(\delta_a) = \kappa(a)`: the sum has one term.
:::

# `bind`: an experiment in two steps

Draw `a` from `P`, then from `κ a`; `κ : α → Measure β` is a *Markov kernel*. The mass at `b` sums over the first step:

```live -panel -stretch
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

# `bind` on `Bool`, and `join`

```live -panel -stretch
example (P : Measure Bool) (κ : Bool → Measure Bool) :
    P.bind κ {true}
      = P {true} * κ true {true}
        + P {false} * κ false {true} := by
  rw [bind_singleton, tsum_fintype, Fintype.sum_bool]

example (P : Measure ℕ) (κ : ℕ → Measure ℕ) :
    P.bind κ = (P.map κ).join := rfl
```

`P.map κ` is a distribution on `Measure β`, a random distribution; `join` flattens it into a distribution on `β`.

:::class "key"
Mathlib defines `bind` through `join` and prints `P.bind κ` as `κ ∘ₘ P`.
:::

# The monad laws

::::class "small"
:::table +colHeaders +rowSeps
*
  * law
  * statement
  * Mathlib
  * hypothesis
*
  * left unit
  * `(dirac a).bind κ = κ a`
  * `Measure.dirac_bind`
  * `Measurable κ`
*
  * right unit
  * `P.bind dirac = P`
  * `Measure.bind_dirac`
  * —
*
  * associativity
  * `(P.bind κ).bind η = P.bind (fun a => (κ a).bind η)`
  * `Measure.bind_bind`
  * `κ`, `η` a.e. measurable
*
  * `map` from `bind`
  * `P.bind (fun a => dirac (f a)) = P.map f`
  * `Measure.bind_dirac_eq_map`
  * `Measurable f`
:::
::::

:::class "key"
On a countable type every hypothesis holds: the laws hold without conditions.
:::

# The unit laws in Lean

```live -panel -stretch
section
variable {α β γ : Type*}
  [MeasurableSpace α] [DiscreteMeasurableSpace α]
  [MeasurableSpace β] [DiscreteMeasurableSpace β]
  [MeasurableSpace γ]

example (a : α) (κ : α → Measure β) :
    (dirac a).bind κ = κ a :=
  Measure.dirac_bind .of_discrete a
example (P : Measure α) : P.bind dirac = P :=
  Measure.bind_dirac
end
```

# Associativity, and `map`

```live -panel -stretch
section
variable {α β γ : Type*}
  [MeasurableSpace α] [DiscreteMeasurableSpace α]
  [MeasurableSpace β] [DiscreteMeasurableSpace β]
  [MeasurableSpace γ]

example (P : Measure α) (κ : α → Measure β)
    (η : β → Measure γ) :
    (P.bind κ).bind η = P.bind (fun a => (κ a).bind η) :=
  Measure.bind_bind Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable
example (P : Measure α) (f : α → β) :
    P.bind (fun a => dirac (f a)) = P.map f :=
  Measure.bind_dirac_eq_map P .of_discrete
end
```

# Laws for `map` follow

Write `map` as `bind` with `dirac`, then use the laws. A map before a second step is absorbed into the kernel:

```live -panel -stretch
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

`Measure` is not a `Monad`, so the ordinary `do` is not available. Lean's `do` elaborator takes its operations as a parameter; `do_draw` passes `dirac` and `bind`, as in the Probability Game.

- `let x ← P` followed by `k x` is `P.bind (fun x => k x)`;
- `return e` is `dirac e`.

```live -panel -stretch
example (P : Measure Bool) (κ : Bool → Measure Bool) :
    (do_draw let x ← P; κ x) = P.bind κ := rfl
```

# Two fair coins

```live -panel -stretch
noncomputable def coin : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • dirac true
    + (1 / 2 : ℝ≥0∞) • dirac false

noncomputable def heads : Measure ℕ := do_draw
  let x ← coin
  let y ← coin
  return x.toNat + y.toNat

example : heads {1} = 1 / 2 := by
  simp [heads, bind_singleton, tsum_fintype, coin]
  rw [← two_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel two_ne_zero
      ENNReal.ofNat_ne_top, one_mul]
```

:::class "key"
The `do_draw`-block reads as the description of the experiment.
:::

# The laws in `do_draw` form

::::class "small"
:::table +colHeaders +rowSeps
*
  * law
  * the block
  * equals
*
  * left unit
  * `do_draw let x ← dirac a; κ x`
  * `κ a`
*
  * right unit
  * `do_draw let x ← P; return x`
  * `P`
*
  * associativity
  * `do_draw let y ← (do_draw let x ← P; κ x); η y`
  * `do_draw let x ← P; let y ← κ x; η y`
*
  * `map`
  * `do_draw let x ← P; return f x`
  * `P.map f`
:::
::::

:::class "key"
The monad laws say how blocks are rewritten.
:::

# Bernoulli and binomial distributions

For $`p \in [0, 1]` the *Bernoulli distribution* on $`\{0, 1\}` is $`\mathrm{Ber}(p) = p\, \delta_1 + (1 - p)\, \delta_0`. The *binomial distribution* counts the successes in $`n` independent trials:

$$`\mathrm{Bin}(n, p)(\{k\}) = \binom{n}{k} p^k (1 - p)^{n - k}, \qquad k = 0, \dots, n.`

It is a two-stage experiment: $`\mathrm{Bin}(0, p) = \delta_0`, and $`\mathrm{Bin}(n + 1, p)` is the distribution of $`X + Y` with $`X \sim \mathrm{Ber}(p)` and $`Y \sim \mathrm{Bin}(n, p)` independent.

# Bernoulli

A Bernoulli trial with success probability `p`: two point masses. (The game takes `p : I`, so that `1 - p` needs no hypothesis.)

```live -panel -stretch
noncomputable def Ber (p : ℝ≥0∞) : Measure Bool :=
  p • dirac true + (1 - p) • dirac false

example (p : ℝ≥0∞) : Ber p {true} = p := by
  simp [Ber]

example (p : ℝ≥0∞) (hp : p ≤ 1) :
    IsProbabilityMeasure (Ber p) := by
  constructor
  simp [Ber, add_tsub_cancel_of_le hp]
```

# Binomial

Successes in `n + 1` trials: one trial, then `n` more, then the sum.

```live -panel -stretch
noncomputable def binomial (p : ℝ≥0∞) : ℕ → Measure ℕ
  | 0 => dirac 0
  | n + 1 => do_draw
    let X ← Ber p
    let Y ← binomial p n
    return X.toNat + Y

example (p : ℝ≥0∞) :
    binomial p 1 = (Ber p).map Bool.toNat := by
  simp only [binomial]
  simp_rw [Measure.dirac_bind
    (Measurable.of_discrete (α := ℕ)), add_zero]
  exact Measure.bind_dirac_eq_map _ .of_discrete
```

# The binomial formula

The recursion is structural, so the defining equations hold by `rfl`.

```
binomial p (k + m) {k}
  = p ^ k * (1 - p) ^ m * (k + m).choose k
```

This is a theorem about the program `binomial`, proved by induction with the monad laws.

:::class "key"
It is the goal of the world *Binomial* of the Probability Game. The game builds the hypergeometric distribution in the same way, as draws without replacement.
:::

# Beyond countable types

On `ℝ` the σ-algebra is the Borel σ-algebra, not every function is measurable, and the hypotheses of the monad laws stay.

A measurable family `κ` is a `ProbabilityTheory.Kernel`; Mathlib's probability theory (`Mathlib/Probability`) is written with measures and kernels.

:::class "key"
Continuous distributions are not part of this course.
:::

# What the semester covered

Part 1 described Lean's type theory: functions, inductive types, structures, recursion, quotients, the rules of the kernel, typeclasses.

Part 2 read Mathlib with it: numbers, foundations, sets, orders, algebra, filters and, today, probability.

The same few type formers carry all of part 2.

# Summary

- A monad has a unit and an extension (`pure` and `bind`) with three laws; `map` follows.
- `Set`, `Finset`, `Filter` and `Measure` have `pure`, `map`, `bind`; none is a `Monad` instance.
- A distribution on a countable type is a `Measure` with `IsProbabilityMeasure`; the masses `P {a}` determine it.
- `dirac`, `map`, `bind` satisfy the monad laws; on a countable type all measurability hypotheses are `.of_discrete`.
- `do_draw` is `do`-notation for `Measure`; Bernoulli and binomial are short programs in it.
