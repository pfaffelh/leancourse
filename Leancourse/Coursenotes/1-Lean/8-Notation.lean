import VersoManual
import Manual.Meta
import Leancourse.Markup
import Mathlib

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open MyDef

set_option pp.rawOnError true

#doc (Manual) "Notation and abbreviations" =>
%%%
htmlSplit := .never
tag := "notation"
%%%

The [slides](slides/1-8-notation/) for this chapter follow it section by section.

# Names and namespaces
%%%
tag := "names-namespaces"
%%%

Every declaration has a full name such as `Nat.add_comm`. The part before the last dot is its *namespace*. `namespace N … end N` puts declarations into `N`; `open N` makes them available under the short name. More on files and sections is in the appendix ({ref "namespaces"}[Namespaces]).

```lean
namespace Disc
def area (r : ℕ) : ℕ := 3 * r * r
end Disc

#check Disc.area
open Disc in
#check area
```

*Dot notation.* If `p : Pt` and `Pt.norm1` takes a `Pt`, then `p.norm1` means `Pt.norm1 p`. Lean looks up the function in the namespace named after the type of `p`. This is what `h.mp` for `h : P ↔ Q` and `h.1` for `h : P ∧ Q` have done since chapter 1.2.

```lean
structure Pt where
  x : ℤ
  y : ℤ

def Pt.norm1 (p : Pt) : ℤ := |p.x| + |p.y|

example (p : Pt) : p.norm1 = Pt.norm1 p := rfl
example (P Q : Prop) (h : P ↔ Q) : h.mp = Iff.mp h :=
  rfl
```

*`protected`.* A protected name is not shortened by `open`. Mathlib has the general `add_comm` for every commutative addition, and `Nat.add_comm` for `ℕ`. `Nat.add_comm` is protected, so after `open Nat` the short name `add_comm` still means the general lemma:

```lean
open Nat in
#check add_comm      -- the general lemma
#check Nat.add_comm  -- the one for ℕ
```

Many lemmas in `Nat`, `Int` and `Real` are protected for this reason; you reach them by their full name.

*`private`.* A private declaration is visible only in its own file. Mathlib uses it for auxiliary lemmas.

# Defining new notation
%%%
tag := "notation-defining"
%%%

The command `notation` declares new syntax together with the term it stands for. Its general form is

```
local notation:p "tok₁" x:q "tok₂" y:r ... => expression
```

- Left of `=>` stand tokens in quotes and named arguments, any number of them, in any order.
- `:p` is the precedence of the whole notation, `x:q` that of the argument `x`: in place of `x` only an expression of precedence at least `q` may stand. A higher number binds tighter.
- Without `:q`, the argument takes the longest term it can, everything to its right, even `= 4`.
- Right of `=>` stands the expression, written in the named arguments.

`local` makes the notation valid until the end of the current section or file, as a `local instance` ({ref "managing-instances"}[chapter 1.7]); without it, the notation is global.

```lean
section NotationDemo
local notation "δ" => (2 : ℕ)
#check (δ : ℕ)
end NotationDemo
```

## Notation is syntax
%%%
number := false
%%%

Lean replaces a notation by its right-hand side _before_ type checking. There is nothing to unfold. A definition, in contrast, is a constant that `rw` has to unfold first:

```lean
namespace DoubleDemo
def double (x : ℕ) : ℕ := x + x
local notation "double'" x:max => x + x

example (n : ℕ) (h : n + n = 4) : double' n = 4 := by
  rw [h]          -- the goal is `n + n = 4`
example (n : ℕ) (h : n + n = 4) : double n = 4 := by
  rw [double, h]  -- `rw [h]` alone: n + n not found
end DoubleDemo
```

`x:max` allows only a name, a numeral or a bracketed term as the argument. Without it, `double' n = 4` would be read as `double' (n = 4)`.

## Infix operators
%%%
number := false
%%%

`infixl` declares an infix operator with a precedence:

```lean
section InfixDemo

infixl:65 " ⊕⊕ " => fun (a b : ℕ) => a + b + 1
#eval 3 ⊕⊕ 4       -- 8
#eval 3 ⊕⊕ 4 * 2   -- 12
#eval 1 ⊕⊕ 2 ⊕⊕ 3  -- 8

end InfixDemo
```

Here, `65` is the precedence, the same as that of `+`. A higher number binds tighter: `*` has precedence 70, so `3 ⊕⊕ 4 * 2` is `3 ⊕⊕ 8 = 12`. `infixl` means left-associative: `a ⊕⊕ b ⊕⊕ c` is `(a ⊕⊕ b) ⊕⊕ c`, so `1 ⊕⊕ 2 ⊕⊕ 3` is `4 ⊕⊕ 3 = 8`. The spaces around `⊕⊕` are part of the syntax. Similarly, `infixr` gives right-associative infix, and `prefix` / `postfix` are available for unary operators.

## Prefix and postfix operators
%%%
number := false
%%%

`prefix` and `postfix` define unary notation on a single argument:

```lean
section UnaryDemo

-- A prefix "bang" operator, 80 precedence (higher than `+`)
prefix:80 "¡" => fun n : ℕ => n * n
#eval ¡5    -- 25

-- A postfix operator: the n-th odd number
postfix:90 "°" => fun n : ℕ => 2 * n + 1
#eval 4°   -- 9

end UnaryDemo
```

## All of these are `notation`
%%%
number := false
%%%

`infixl` and the others are abbreviations. Each stands for a `notation` with fixed precedences of the arguments (`Lean/Elab/Mixfix.lean`):

:::table (align := left) +header
* + command
  + stands for
* + `infixl:p op => f`
  + `notation:p a:p op b:(p+1) => f a b`
* + `infixr:p op => f`
  + `notation:p a:(p+1) op b:p => f a b`
* + `infix:p op => f`
  + `notation:p a:(p+1) op b:(p+1) => f a b`
* + `prefix:p op => f`
  + `notation:p op a:p => f a`
* + `postfix:p op => f`
  + `notation:p a:p op => f a`
:::

- `b:(p+1)` makes `infixl` group to the left: `b ⊕⊕ c` has precedence `p` and cannot stand in place of `b`, so `a ⊕⊕ b ⊕⊕ c` is `(a ⊕⊕ b) ⊕⊕ c`.
- `=` is declared with `infix:50`. Neither side may be another equation, so `a = b = c` does not parse.
- `infixl` and the others take a function `f`; `notation` takes an expression in the named arguments.

## Multi-argument `notation`
%%%
number := false
%%%

`notation` can take more than one argument and mix custom tokens with them:

```lean
section TernaryDemo

-- "avg a and b" is the mean of a and b
notation "avg " a " and " b => (a + b) / 2
#eval avg 4 and 10    -- 7

end TernaryDemo
```

## Scoped notation
%%%
number := false
%%%

If a notation should only be active inside a namespace (so it does
not pollute the global symbol space), mark it `scoped`:

```lean
namespace MyDemo
scoped notation "✦" => (42 : ℕ)
end MyDemo

-- Outside the namespace, `✦` is not in scope by default;
-- enable it with `open MyDemo` or `open scoped MyDemo`.
open scoped MyDemo
#eval ✦    -- 42
```

Mathlib does this for `𝓝` (`open Topology`), `𝓟` (`open Filter`)
and the factorial `n !` (`open Nat`). Other notation, such as `∑`,
`∫` and `∀ᶠ`, is always available.

## `syntax`, `macro_rules` and `notation3`
%%%
number := false
tag := "syntax-macro-rules"
%%%

`notation` does two things at once, and Lean has a command for each.
`syntax` declares what may be written: a new rule for the parser.
`macro_rules` says what it is replaced by. The general form is

```
local syntax:p "tok₁" cat₁:q "tok₂" cat₂:r ... : cat
local macro_rules
  | `(pattern₁) => `(expression₁)
  | `(pattern₂) => `(expression₂)
```

- Tokens and arguments are as in `notation`, but each argument names a
  *syntax category*: `term`, `tactic`, `command`, …
- The final `: cat` is the category of the new syntax.
- The pieces in `` `(…) `` are quotations, pieces of Lean syntax with
  holes `$x`. Each rule replaces a pattern by an expression.

For example:

```lean
section MacroDemo
local syntax "twice " term:max : term
local macro_rules
  | `(twice $x) => `($x + $x)
#eval twice 5   -- 10
end MacroDemo
```

`term:max` says that the argument is a term of maximal precedence:
a name, a numeral, or something in brackets. The final `: term` makes
the whole expression a term again. The `local` in front works as for
`notation`.

This is the same as `notation "twice " x:max => x + x`. `notation`
describes one fixed shape with one replacement. The two separate
commands solve three problems that `notation` cannot:

1. *Any number of arguments.* `term,*` in a `syntax` line accepts a
   comma-separated list of terms of any length, including none.
2. *Cases on the input.* `macro_rules` may have several rules, like a
   `match` on syntax; the first that fits is used. A rule may use the
   new syntax again, so the replacement can be recursive.
3. *Extension later.* Another `macro_rules` for the same syntax may
   follow, also in another file. For a tactic, Lean tries all rules,
   the most recent first, until one succeeds.

An example for 1 and 2, a sum of any length:

```lean
section SumDemo
local syntax "sum⟪" term,* "⟫" : term
local macro_rules
  | `(sum⟪⟫) => `(0)
  | `(sum⟪$x⟫) => `($x)
  | `(sum⟪$x, $xs,*⟫) => `($x + sum⟪$xs,*⟫)
#eval sum⟪1, 2, 3⟫   -- 6
end SumDemo
```

`$xs,*` is the rest of the list. The list literal `[1, 2, 3]` in
{ref "pattern-matching"}[Pattern matching] is built the same way:
one `syntax` line, one rule for `[]`, one for a single element, and
one that peels off the first element.

An example for 3: the tactic `trivial` is declared in Lean's core
(`Init/Tactics.lean`) as `syntax "trivial" : tactic`, followed by one
`macro_rules` each for `rfl`, `assumption`, `contradiction`, `decide`,
`True.intro` and `And.intro`. Its documentation invites you to add
more. The same in small:

```lean
section TacticDemo
local syntax "my_trivial" : tactic
local macro_rules
  | `(tactic| my_trivial) => `(tactic| assumption)
local macro_rules
  | `(tactic| my_trivial) => `(tactic| decide)
local macro_rules
  | `(tactic| my_trivial) =>
    `(tactic| constructor <;> my_trivial)

example (P : Prop) (h : P) :
    P ∧ 2 + 2 = 4 ∧ 3 < 5 := by
  my_trivial
end TacticDemo
```

Lean tries the rules newest first until one closes the goal. Here the
last rule splits the conjunction and calls `my_trivial` on each part;
`P` is closed by `assumption`, the two arithmetic statements by
`decide`.

`notation3` is Mathlib's extension of `notation` for notation that
binds a variable. Mathlib declares `∀ᶠ` with it:

```
notation3 "∀ᶠ "(...)" in "f", "r:(scoped p => Filter.Eventually p f) => r
```

`(...)` stands for the bound variables, and `scoped p => …` turns
the body after the comma into a function `p`.
{ref "mathlib-notation"}[Notation in Mathlib] lists what such
declarations produce. Writing them is not part of this course.

## Metaprogramming
%%%
number := false
tag := "metaprogramming"
%%%

`my_trivial` is a small piece of *metaprogramming*: a program that
writes Lean code. There are three levels:

:::table (align := left) +header
* + tool
  + turns
  + sees the goal?
* + `notation`, `infixl`, …
  + one fixed pattern into a term
  + no
* + `syntax` + `macro_rules`
  + syntax into syntax, with cases and recursion
  + no
* + `elab`, programs in `TacticM`, `MetaM`
  + syntax into a term or a new proof state
  + yes
:::

- `my_trivial` rewrites itself into other tactics and never looks at
  the goal.
- `+` (through `binop%`), `simp`, `ring`, `omega`, `grind` read the
  types or the goal as an `Expr`.
- All of them run before the kernel, which checks only the finished
  term.

The next section shows one elaborator at work, and
{ref "abreviation"}[Two useful shorthands] one more of each kind.

# How `(n : ℤ)` calls the coercion
%%%
tag := "coercion-elaboration"
%%%

`(e : T)` is not a function but syntax, a *type ascription*. Its elaborator in Lean's source (`elabTypeAscription`) does three things, simplified:

```
let type ← elabType T       -- ℤ
let e ← elabTerm e type     -- n, with expected type ℤ
ensureHasType type e        -- ℕ is not ℤ: coercion
```

`ensureHasType` checks whether the type of `e` is `T`, up to definitional unfolding. If not, it searches an instance of `CoeT ℕ n ℤ` ({ref "coercion-chains"}[chapter 1.7]). Without one, the result is the error `Type mismatch`. For `(n : ℤ)` with `n : ℕ` the steps are:

1. Elaborate `n` against `ℤ`. Its type is `ℕ`, a mismatch.
2. Search `CoeT ℕ n ℤ`. It is found via `CoeTail ℕ ℤ`, which comes from `NatCast ℤ`. Lean inserts `CoeT.coe ℕ n ℤ inst`.
3. Unfold every coercion function in this term until `Nat.cast n` is left.
4. Display: `Nat.cast` has the attribute `@[coe]`, so Lean prints `↑n`.

```lean
def natToInt (n : ℕ) : ℤ := (n : ℤ)
example (n : ℕ) : (n : ℤ) = @CoeT.coe ℕ n ℤ _ := rfl
set_option pp.coercions false in
set_option pp.fieldNotation false in
#print natToInt
-- fun n => Nat.cast n
```

The arrows are notation too. `↑e` elaborates `e` and then calls `ensureHasType` with the expected type; if there is none, `↑` does nothing. `⇑f` searches a `CoeFun` instance, `↥s` a `CoeSort` instance. `set_option pp.coercions false` shows the functions behind the arrows:

```lean
example (n : ℕ) : ℤ := ↑n
example (f : ℕ →+ ℕ) : ℕ → ℕ := ⇑f
example (s : Set ℕ) : Type := ↥s
set_option pp.coercions false in
#check fun (f : ℕ →+ ℕ) (s : Set ℕ) (x : s) => (f x : ℤ)
-- fun f s x => (DFunLike.coe f x.val).cast
```

# Notation in Mathlib
%%%
tag := "mathlib-notation"
%%%

Almost every symbol in Mathlib is notation for a named constant, and `set_option pp.notation false` shows the name ({ref "looking-behind-notation"}[Looking behind notation]). The tables below list the common ones, with the key sequence for the editor. Notation that binds a variable, such as `∃ x, p x` or `∑ i ∈ s, f i`, turns the variable into a `fun` ({ref "syntax-macro-rules"}[`syntax`, `macro_rules` and `notation3`]).

Two symbols are not notation. `P → Q` and `∀ x, p x` are function types, `∀` the dependent one ({ref "pi-types"}[Dependent functions]); they belong to the language of the kernel, and `pp.notation false` leaves them as they are. `∃` is notation for the inductive type `Exists`:

```lean
set_option pp.notation false in
#check ∀ n : ℕ, n = n   -- ∀ (n : Nat), Eq n n
set_option pp.notation false in
#check ∃ n : ℕ, n = n   -- Exists fun n => Eq n n
```

*Logic.*

:::table (align := left) +header
* + You write
  + Lean reads
  + Input
* + `¬P`
  + `Not P`
  + `\not`
* + `P ∧ Q`, `P ∨ Q`
  + `And P Q`, `Or P Q`
  + `\and`, `\or`
* + `P ↔ Q`
  + `Iff P Q`
  + `\iff`
* + `∃ x, p x`
  + `Exists (fun x => p x)`
  + `\ex`
* + `a = b`, `a ≠ b`
  + `Eq a b`, `Ne a b`
  + `\ne`
* + `P → Q`, `∀ x, p x`
  + not notation: function types
  + `\to`, `\all`
:::

*Numbers and order.*

:::table (align := left) +header
* + You write
  + Lean reads
  + Input
* + `ℕ`, `ℤ`, `ℚ`, `ℝ`, `ℂ`
  + `Nat`, `Int`, `Rat`, `Real`, `Complex`
  + `\N`, `\Z`, `\Q`, `\R`, `\C`
* + `ℝ≥0`, `ℝ≥0∞`
  + `NNReal`, `ENNReal`
  + after `open NNReal`, `open ENNReal`
* + `a ≤ b`, `a < b`
  + `LE.le a b`, `LT.lt a b`
  + `\le`
* + `a ≥ b`
  + `GE.ge a b`, by definition `LE.le b a`
  + `\ge`
* + `a ∣ b`
  + `Dvd.dvd a b`
  + `\dvd`
* + `a / b`, `a % b`
  + `HDiv.hDiv a b`, `HMod.hMod a b`
  + —
* + `x⁻¹`, `x ^ n`
  + `Inv.inv x`, `HPow.hPow x n`
  + `\inv`
* + `|x|`, `‖x‖`
  + `abs x`, `norm x`
  + `\||` for `‖`
* + `⌊x⌋`, `⌈x⌉`
  + `Int.floor x`, `Int.ceil x`
  + `\lfloor`, `\lceil`
* + `n !`, `n‼`
  + `Nat.factorial n`, `Nat.doubleFactorial n`
  + `\!!`; after `open Nat`
* + `a ⊔ b`, `a ⊓ b`
  + `max a b`, `min a b`
  + `\sup`, `\inf`
:::

*Sets.*

:::table (align := left) +header
* + You write
  + Lean reads
  + Input
* + `a ∈ s`, `a ∉ s`
  + `Membership.mem s a`, `¬(a ∈ s)`
  + `\in`, `\notin`
* + `s ⊆ t`
  + `LE.le s t` (for `Set` and `Finset`)
  + `\sub`
* + `s ∩ t`, `s ∪ t`
  + `Inter.inter s t`, `Union.union s t`
  + `\cap`, `\cup`
* + `sᶜ`, `s \ t`
  + `compl s`, `sdiff s t`
  + `\^c`
* + `∅`
  + `EmptyCollection.emptyCollection`
  + `\empty`
* + `{x | p x}`
  + `Set.ofPred (fun x => p x)`
  + —
* + `{a, b}`
  + `insert a (singleton b)`
  + —
* + `f '' s`, `f ⁻¹' t`
  + `Set.image f s`, `Set.preimage f t`
  + `\inv` then `'`
* + `#s`
  + `Finset.card s`
  + after `open Finset`
:::

In `a ∈ s` the set comes first in `Membership.mem s a`. And `⊆` on `Set` and `Finset` is the order `≤`; the symbol is only printed differently.

*Functions and types.*

:::table (align := left) +header
* + You write
  + Lean reads
  + Input
* + `f ∘ g`
  + `Function.comp f g`
  + `\o`
* + `fun x ↦ e`
  + `fun x => e`
  + `\mapsto`
* + `α × β`, `α ⊕ β`
  + `Prod α β`, `Sum α β`
  + `\x`, `\oplus`
* + `{x // p x}`
  + `Subtype (fun x => p x)`
  + —
* + `Σ x, β x`, `(x : α) × β x`
  + `Sigma (fun x => β x)`
  + `\Sigma`
* + `α ≃ β`
  + `Equiv α β`
  + `\equiv`
:::

*Sums, integrals, limits.*

:::table (align := left) +header
* + You write
  + Lean reads
  + Input
* + `∑ i ∈ s, f i`, `∏ i ∈ s, f i`
  + `Finset.sum s (fun i => f i)`, `Finset.prod s (fun i => f i)`
  + `\sum`, `\prod`
* + `∑ i, f i`
  + `Finset.sum Finset.univ (fun i => f i)`
  + —
* + `∑' n, f n`
  + `tsum (fun n => f n)`
  + `\sum` then `'`
* + `∫ x in a..b, f x`
  + `intervalIntegral (fun x => f x) a b volume`
  + `\integral` (`\int` gives `ℤ`)
* + `∫ x, f x ∂μ`
  + `MeasureTheory.integral μ (fun x => f x)`
  + `\partial`
* + `∀ᶠ x in F, p x`
  + `Filter.Eventually (fun x => p x) F`
  + `\all\^f`
* + `𝓝 x`, `𝓟 s`
  + `nhds x`, `Filter.principal s`
  + `\nhds`, `\MCP`; after `open Topology`, `open Filter`
:::

Both sides are the same term, so `rfl` proves the equation:

```lean
example (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i
      = Finset.sum (Finset.range n) f := rfl

example (f : ℝ → ℝ) :
    ∫ x in (0 : ℝ)..1, f x
      = intervalIntegral f 0 1
          MeasureTheory.volume := rfl
```

The derivative has no notation. `deriv f x` is the derivative of `f` at `x`, and the function is passed as an argument, written with `fun`. `deriv f` is again a function `ℝ → ℝ`, so the second derivative is `deriv (deriv f)`. Mathlib defines `deriv` through the Fréchet derivative: `fderiv ℝ f x` is the derivative as a linear map `ℝ → ℝ`, and its value at `1` is the number `deriv f x`.

```lean
#check deriv (fun x : ℝ => x ^ 2)
example : deriv (fun x : ℝ => x ^ 2) 3 = 6 := by
  norm_num
example (f : ℝ → ℝ) :
    deriv f = fun x => fderiv ℝ f x 1 := rfl
```

## Looking behind notation
%%%
number := false
tag := "looking-behind-notation"
%%%

`set_option pp.notation false` prints a term without notation. This also answers questions of precedence. The body of `∑` is parsed with precedence 67, above that of `+` (65), so it stops before a `+`:

```lean
set_option pp.notation false in
#check ∑ i ∈ Finset.range 3, i + 1
#eval ∑ i ∈ Finset.range 3, i + 1     -- 4
#eval ∑ i ∈ Finset.range 3, (i + 1)   -- 6
```

The body of `∫` is parsed with precedence 60, so `∫ x in 0..1, x + 1` integrates `x + 1`. When in doubt, use brackets.

# Where numerals come from (`OfNat`)
%%%
tag := "ofnat"
%%%

A numeral is not notation, not even `0` for `Nat.zero`. The parser knows numeric literals, and the elaborator (`elabNumLit` in `Lean/Elab/BuiltinTerm.lean`) turns `6` into the term `OfNat.ofNat α (nat_lit 6) inst`. The type `α` comes from the expected type, the instance `inst` from instance search:

```lean
set_option pp.all true in
#check (6 : ℕ)
```

For `ℕ` the instance is in `Init/Prelude.lean`:

```
@[default_instance 100]
instance instOfNatNat (n : Nat) : OfNat Nat n where
  ofNat := n
```

`@[default_instance]` means that it is used when nothing else fixes the type. So a bare numeral is a natural number:

```lean
#check 2         -- 2 : ℕ
#check (2 : ℝ)   -- 2 : ℝ
```

## `nat_lit`
%%%
number := false
%%%

Lean's terms form an inductive type `Expr` (`Lean/Expr.lean`). One of its constructors holds a number:

```
inductive Literal where
  | natVal (val : Nat)
  | strVal (val : String)

inductive Expr where
  | lit : Literal → Expr
  ...
```

`nat_lit 6` is `Expr.lit (.natVal 6)`, a literal in the term language. Its type is always `Nat` (`Literal.type`), without any instance. A string `"abc"` is `Expr.lit (.strVal "abc")` in the same way.

## Two levels
%%%
number := false
%%%

The `Nat` inside `natVal (val : Nat)` is not the `Nat` of the term being checked. Lean is a program, and the number is data of that program:

:::table (align := left) +header
* + where
  + `6` is
* + in your file
  + the character `6`
* + in the program Lean (meta level)
  + a machine number, computed from the text by `10 * val + digit` (`decodeNatLitVal?`)
* + raw term (object level)
  + `nat_lit 6`, of type `Nat`
* + the term you get
  + `OfNat.ofNat α (nat_lit 6) inst`, of type `α`
:::

At the meta level a number is stored in binary, with GMP for large values; there is no `succ`. `Nat.zero` and `Nat.succ` exist only at the object level. There is no circle: the number in the term is data of the program that checks it.

## Literals and `Nat.succ`
%%%
number := false
%%%

The kernel treats a literal `n + 1` as `Nat.succ` applied to the literal `n`, and `0` as `Nat.zero`:

```lean
example : (6 : ℕ) = Nat.succ 5 := rfl
example : (0 : ℕ) = Nat.zero := rfl
example : nat_lit 6 = Nat.succ (nat_lit 5) := rfl
#check Nat.succ (Nat.succ Nat.zero)
```

It converts only when needed, for example when a recursor or a `match` wants a constructor. The other way is not printed: Lean shows `Nat.zero.succ.succ`, not `2`. As a chain of `succ`, `10 ^ 9` would be a billion nested terms; as a literal it is one binary number.

## Numerals in other types
%%%
number := false
%%%

In other types the instance decides what a numeral means:

:::table (align := left) +header
* + literal
  + instance
  + meaning
* + `(0 : ℝ)`
  + `Zero.toOfNat0`
  + the `0` of `Zero ℝ`
* + `(1 : ℝ)`
  + `One.toOfNat1`
  + the `1` of `One ℝ`
* + `(6 : ℝ)`
  + `instOfNatAtLeastTwo`, from `NatCast ℝ`
  + `Nat.cast 6`
:::

Mathlib separates `0`, `1` and the numerals from `2` on, because every ring has a `0` and a `1`, but not every type with a `0` has a cast from `ℕ`.

In {ref "pi-types"}[Dependent functions], `#eval` printed `2` for `(7 : ZMod 5)`. `#synth` names the instance Lean finds:

```lean
#synth OfNat (ZMod 5) 7   -- instOfNatAtLeastTwo
```

It turns the numeral `7` into `Nat.cast 7`. Mathlib defines the cast into `ZMod (n + 1)` as the cast into `Fin (n + 1)`, and that takes the remainder: `Fin.ofNat n i` is `⟨i % n, _⟩`. So `(7 : ZMod 5)` is `⟨7 % 5, _⟩`, and `rfl` sees it:

```lean
example : (7 : ZMod 5) = 2 := rfl
```

An own type gets numerals from an own instance:

```lean
structure Countdown where
  val : Nat

instance (n : Nat) : OfNat Countdown n where
  ofNat := ⟨n⟩

#eval (5 : Countdown).val    -- 5
```

## What one has to trust
%%%
number := false
%%%

A proof about the number `42` relies on three steps:

:::table (align := left) +header
* + step
  + done by
  + an error would
* + text `"42"` to the number 42
  + elaborator (`decodeNatLitVal?`)
  + change the statement; visible with `pp.all`
* + `+`, `*`, `-`, `/`, `%`, `^`, `gcd`, `log2`, `beq`, `ble` and the bit operations on literals
  + kernel, with GMP
  + make the kernel inconsistent; invisible
* + `native_decide`
  + compiled code
  + trust the compiler; visible as an axiom
:::

The second step is why `decide` proves statements about large numbers without any axiom:

```
theorem bigMul :
    (12345678901234567890 * 98765432109876543210 : ℕ)
      = 1219326311370217952237463801111263526900 := by
  decide
#print axioms bigMul   -- does not depend on any axioms
```

Computations in `ℤ`, `ℚ` and `ℝ` end in these `Nat` operations too ({ref "baked-in"}[chapter 2.3]).

# Two useful shorthands
%%%
tag := "abreviation"
%%%

There are at least two abbreviations used in `Mathlib` which you will encounter frequently.

If you have `h : x = y` and `hx : P x` (with `P x : Prop`), you can prove `P y` by rewriting `hx` with `h`. The shorthand notation for this is `h ▸ hx`. (Write `\t` for `▸`).

```lean
example (P : ℕ → Prop) (x y : ℕ) (h : x = y) (hx : P x) :
    P y := by
  exact h ▸ hx
```

`h ▸ hx` is similar to the tactic `subst h`. If `y` is a variable,
`subst h` replaces `y` by `x` everywhere, in the goal and in all
hypotheses, and removes `y` and `h`. Then `hx` proves the goal:

```lean
example (P : ℕ → Prop) (x y : ℕ) (h : x = y) (hx : P x) :
    P y := by
  subst h
  exact hx
```

There are two differences. `subst` needs one side of the equation to
be a variable; `▸` does not, it works for `h : f x = 3` as well. And
`▸` changes only the one term `hx` and the goal, `subst` the whole
context.

```lean
example (P : ℕ → Prop) (f : ℕ → ℕ) (x : ℕ)
    (h : f x = 3) (hx : P (f x)) : P 3 :=
  h ▸ hx
```

`▸` is declared in `Lean/Parser/Term.lean` as a parser with
precedence 75:

```
@[builtin_term_parser] def subst := trailing_parser:75
  " ▸ " >> sepBy1 (termParser 75) " ▸ "
```

Its meaning comes from an elaborator, `elabSubst`
(`Lean/Elab/BuiltinNotation.lean`), not from `macro_rules`. For
`h : a = b` and `e` it does three things:

1. It abstracts `b` in the expected type to a motive: `P b` becomes
   `fun z _ => P z`. If `b` does not occur, it uses `a` and `h.symm`.
2. It elaborates `e` against `P a`.
3. It returns `Eq.rec (motive := …) e h`. If the motive does not type
   check, it tries `by subst h; exact e` instead.

```lean
example (P : ℕ → Prop) (x y : ℕ) (h : x = y)
    (hx : P x) : P y :=
  Eq.rec (motive := fun z _ => P z) hx h
```

`#print` of a proof by `h ▸ hx` shows `h ▸ hx`; with
`set_option pp.notation false` it shows `Eq.rec hx h`. With
`h : y = x` instead, `#print` shows `Eq.symm h ▸ hx`. Since `▸` needs
the expected type to find the motive, it belongs to the third level
of the table in {ref "metaprogramming"}[Metaprogramming].

Long terms often have the form `f (g (h x))`, and the closing brackets end up far from their opening counterparts. `f <| g <| h x` means the same and needs no closing symbol: everything to the right of `<|` is the argument.

```lean
example (P Q : Prop) (hP : P) (hnP : ¬P) : Q := by
    apply False.elim <| hnP hP
```

`<|` is defined in `Init/Notation.lean` by `syntax` and `macro_rules`,
here simplified:

```
syntax:min term " <| " term:min : term
macro_rules
  | `($f $args* <| $a) => `($f $args* $a)
  | `($f <| $a)        => `($f $a)
```

The rules seem to do nothing but delete `<|`. The brackets come from
the parser, before any rule runs. `term:min` on the right lets the
argument reach to the end, so the parser reads `f <| g <| h x` as a
tree, and the rules work on that tree from the inside:

```
f <| g <| h x                -- parsed as  <|(f, <|(g, h x))
<|(g, h x)       ⟶  app(g, [h x])        -- g (h x)
<|(f, g (h x))   ⟶  app(f, [g (h x)])    -- f (g (h x))
```

`$a` is inserted as one subtree, which acts like brackets. Without
`<|`, `f g h x` is the single application `app(f, [g, h, x])`. The
first rule appends to an application that is already there:
`f x <| y` becomes `app(f, [x, y])`, the same as `f x y`.

# The `abbrev` command
%%%
tag := "abbrev"
%%%

`abbrev` makes a definition *reducible* (see the reducibility levels in {ref "reduction-rules"}[chapter 1.1]): instance search, unification and `simp` see through it, `rw` does not. A `def` is *semireducible*: `rfl` and `exact` unfold it, instance search and `simp` do not.

```lean
abbrev NatAlias := ℕ
```

After this, all type class instances that apply to `ℕ` are available for `NatAlias`. Compare this with

```lean
def NatAlias' := ℕ
example : NatAlias' := (2 : ℕ)
```

where `NatAlias'` is a new name that instance search does not see through: Lean does *not* apply `ℕ` instances to `NatAlias'`, and you would have to derive or register them yourself. Definitional unfolding still works, so the `example` is accepted.

Use `abbrev` when you want a short name for a type or expression but do not want to create a new abstraction barrier. Use `def` when the new name should be a concept of its own:

- *Other instances.* Mathlib defines `def Lex (α : Type*) := α`. Because `Lex` is a `def`, `Lex (ℕ × ℕ)` can carry the lexicographic order while `ℕ × ℕ` keeps the componentwise one ({ref "typeclasses"}[chapter 1.6]). With `abbrev`, instance search would see through the name and find the componentwise order again. `OrderDual` (the reversed order) and `Multiplicative` (an additive structure written multiplicatively) are built the same way.
- *Lemmas.* `simp` and instance search see through an `abbrev` when they match a lemma: for `abbrev F (n : ℕ) := n + 1` and `h : x + 1 = 5`, `simp [h]` proves `F x = 5`. For a `def` it does not, so a `def` needs lemmas of its own. In both cases the goal shows the name `F x`.
- *Speed.* Reducible definitions are unfolded again and again during unification, which costs time for large definitions.

```lean
example : ¬((1, 5) ≤ ((2, 0) : ℕ × ℕ)) := by decide
example : toLex (1, 5) ≤ toLex ((2, 0) : ℕ × ℕ) := by
  decide

abbrev LexA (α : Type) := α
-- with `abbrev`, the componentwise order comes back
example : ¬((1, 5) ≤ ((2, 0) : LexA (ℕ × ℕ))) := by
  decide
```

`toLex` sends a pair to the same pair, seen as an element of `Lex (ℕ × ℕ)`.

For the point on lemmas:

```lean
abbrev F (n : ℕ) := n + 1
example (x : ℕ) (h : x + 1 = 5) : F x = 5 := by
  simp [h]
```
