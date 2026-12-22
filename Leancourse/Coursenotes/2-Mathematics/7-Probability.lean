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

# Monads in mathematics
%%%
tag := "monads"
%%%

The three operations `pure`, `map` and `bind` occur in mathematics, and so far they have appeared under other names:

:::table (align := left) +header
* + type
  + `pure a`
  + `map f`
  + `bind s f`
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

None of the four is a `Monad` instance. `Set` and `Filter` have monad structures that are not instances, `Finset` is a monad only when every proposition is decidable, and `Measure` cannot be an instance at all: `Measure α` needs a σ-algebra `[MeasurableSpace α]`, while `Monad m` asks for a function `m : Type → Type`. The sections below say why for the first three.

## Sets
%%%
number := false
tag := "set-monad"
%%%

`Set` is a `Functor`, and `map` is the image:

```lean
example (f : ℕ → ℕ) (s : Set ℕ) : f <$> s = f '' s := rfl
```

The monad structure exists as `Set.monad`, but it is not an instance: sets have no computational content, and a global `Monad Set` would make `do`-notation look like a program. It can be switched on locally:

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

`Finset.image f s` and `Finset.biUnion s f` are `map` and `bind`, but both need `DecidableEq β`: a finite set has no duplicates, so the elements `f a` must be compared. For that reason `Finset` is a `Functor` and a `Monad` only when every proposition is decidable, that is, with the {ref "classical-tactic"}[`classical` tactic] (in a proof) or `open Classical in` (in a definition). In practice one writes `Finset.image` and `Finset.biUnion` directly:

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

For a {ref "filters"}[filter] `F : Filter α`, `Filter.map f F` is the pushforward: `t ∈ Filter.map f F ↔ f ⁻¹' t ∈ F`. `Filter` is a `Functor` with this `map`, and `pure a` is the principal filter `𝓟 {a}`, which contains exactly the sets containing `a`:

```lean
example (f : ℕ → ℕ) (F : Filter ℕ) :
    f <$> F = Filter.map f F := rfl
```

The definition of a limit, `Tendsto f F G ↔ Filter.map f F ≤ G`, is a statement about this `map`.

`Filter.bind` exists too, and `Filter.monad` is a `Monad`, but it is not an instance. `Filter` has a global `<*>`, given by `Filter.seq`. A global `Monad Filter` would bring a second `<*>`, derived from `bind`, and the two differ: a diamond.

The rest of the chapter is about the fourth row of the table.

# Distributions on a countable type
%%%
tag := "discrete-measures"
%%%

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

`dirac a` puts mass `1` on `a` and `0` elsewhere: an experiment whose outcome is `a`.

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

For `f : α → β`, the image `P.map f` gives `b` the mass that `P` gives to `f ⁻¹' {b}`. If `X : Ω → α` is a random variable on a space with distribution `P`, then `P.map X` is the distribution of `X`.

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

`Measure.map_apply` asks that `f` and the set be measurable; here both hold by `.of_discrete` and `measurableSet_singleton`. The two functor laws:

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

A two-step experiment draws `a` from `P` and then draws from a distribution `κ a` that depends on `a`. The family `κ : α → Measure β` is a *Markov kernel*. The result is `P.bind κ`, and its mass at `b` sums over the first step:

$$`(P.\mathrm{bind}\ \kappa)\{b\} = \sum_a P\{a\} \cdot \kappa\,a\,\{b\}.`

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

Every law about `map` follows from these four, by writing `map` as `bind` with `dirac`. A map before a second step is absorbed into the kernel:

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

A Bernoulli trial with success probability `p` is the sum of two point masses. (The game takes `p : I`, a number of the unit interval, so that `1 - p` needs no hypothesis.)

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

The binomial distribution counts the successes in `n` independent trials. As a program: one trial, then the remaining `n` trials, and the sum.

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

The recursion is structural, so the defining equations hold by `rfl`. The formula `binomial p (k + m) {k} = p ^ k * (1 - p) ^ m * (k + m).choose k` is a theorem about this program, proved by induction on `n` with the monad laws; it is the goal of the game's world *Binomial*. The game builds the hypergeometric distribution in the same way, as draws without replacement.

# Beyond countable types
%%%
tag := "beyond-discrete"
%%%

On `ℝ` the σ-algebra is the Borel σ-algebra, not every function is measurable, and the hypotheses in the table of {ref "monad-laws"}[the monad laws] stay. A measurable family `κ` is a `ProbabilityTheory.Kernel`, and Mathlib's probability theory, in the namespace `ProbabilityTheory` and the files under `Mathlib/Probability`, is written with measures and kernels. Continuous distributions are not part of this course.
