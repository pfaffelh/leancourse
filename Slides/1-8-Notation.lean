import VersoSlides
import Verso.Doc.Concrete
import Mathlib

open VersoSlides

set_option pp.rawOnError true

/-
Deck for the chapter "Notation and abbreviations" (part 1 of the
notes). It follows the chapter section by section: names and namespaces, `notation`, infix,
prefix and postfix operators, scoped notation, `syntax` and `macro_rules`,
the tables of common Mathlib notation, `deriv`,
numerals, `▸` and `<|`, `abbrev`.
New notation here is `local` or `scoped`, so it does not leak into the
other decks when all of them are compiled together.
-/

namespace SlidesNotation
#doc (Slides) "Notation and abbreviations" =>

```css
.reveal section p { font-size: 0.8em; line-height: 1.32; margin: 0.42em 0; }
.reveal section p.key, .reveal section .key p { color: #1b91ff; }
.reveal section table { font-size: 0.62em; margin: 0.2em auto 0.4em; }
.reveal section table th,
.reveal section table td { padding: 0.18em 0.9em; }
.reveal section li { font-size: 0.8em; }
```

# Notation and abbreviations

Lean and its type theory — notation, shorthands, `abbrev`.

# Names and namespaces

```
namespace Disc
def area (r : ℕ) : ℕ := 3 * r * r
end Disc
#check Disc.area   -- Disc.area (r : ℕ) : ℕ
open Disc in
#check area        -- Disc.area (r : ℕ) : ℕ
```

- full name `Disc.area`; `open Disc` allows `area`
- dot notation: `p.norm1` is `Pt.norm1 p`, looked up in the namespace of the type of `p`
- so `h.mp` is `Iff.mp h`, `h.1` is `And.left h` (since 1.2)

# `protected` and `private`

```
open Nat in
#check add_comm
-- add_comm [AddCommMagma G] (a b : G) : a + b = b + a
#check Nat.add_comm
-- Nat.add_comm (n m : ℕ) : n + m = m + n
```

- `protected`: `open` does not shorten the name; `Nat.add_comm` stays `Nat.add_comm`
- otherwise `add_comm` would be ambiguous after `open Nat`
- many lemmas in `Nat`, `Int`, `Real` are protected
- `private`: visible only in its own file

# Defining new notation

```
local notation:p "tok₁" x:q "tok₂" y:r ... => expression
```

- left of `=>`: tokens in quotes and named arguments, any number, in any order
- `:p`: precedence of the whole notation; `x:q`: precedence of the argument `x`
- without `:q`, `x` swallows everything to its right, even `= 4`
- right of `=>`: the expression it stands for, in the named arguments

```lean -panel -stretch
local notation "δ" => (2 : ℕ)
#check (δ : ℕ)
```

`local`: valid until the end of the section or file (as `local instance`, 1.7); without it, global.

# Notation is syntax

```lean -panel -stretch
def double (x : ℕ) : ℕ := x + x
local notation "double'" x:max => x + x
example (n : ℕ) (h : n + n = 4) : double' n = 4 := by
  rw [h]          -- the goal is `n + n = 4`
example (n : ℕ) (h : n + n = 4) : double n = 4 := by
  rw [double, h]  -- `rw [h]` alone: n + n not found
```

:::class "key"
Lean replaces the notation by the right-hand side _before_ type checking. There is nothing to unfold.
:::

# Infix operators

```lean -panel -stretch
local infixl:65 " ⊕⊕ " =>
  fun (a b : ℕ) => a + b + 1
#eval 3 ⊕⊕ 4 -- 8
#eval 3 ⊕⊕ 4 * 2 -- 12
```

- `65`: the precedence, the same as `+`
- higher number binds tighter: `*` is 70, `+` is 65, so `3 ⊕⊕ 4 * 2 = 3 ⊕⊕ 8 = 12`
- `infixl`: `a ⊕⊕ b ⊕⊕ c = (a ⊕⊕ b) ⊕⊕ c`; `infixr` groups to the right
- the spaces around `⊕⊕` are part of the syntax

# Prefix and postfix

Unary notation on a single argument:

```lean -panel -stretch
-- precedence 80, higher than `+`
local prefix:80 "¡" => fun n : ℕ => n * n
#eval ¡5    -- 25

local postfix:90 "°" => fun n : ℕ => 2 * n + 1
#eval 4°   -- 9
```

# All of these are `notation`

:::table +colHeaders
*
  * command
  * stands for
*
  * `infixl:p op => f`
  * `notation:p a:p op b:(p+1) => f a b`
*
  * `infixr:p op => f`
  * `notation:p a:(p+1) op b:p => f a b`
*
  * `infix:p op => f`
  * `notation:p a:(p+1) op b:(p+1) => f a b`
*
  * `prefix:p op => f`
  * `notation:p op a:p => f a`
*
  * `postfix:p op => f`
  * `notation:p a:p op => f a`
:::

- `a:q`: in place of `a`, only an expression of precedence at least `q`
- `b:(p+1)` makes `infixl` group to the left: `b ⊕⊕ c` cannot stand there
- `=` is `infix:50`, so `a = b = c` does not parse
- `infixl` etc. take a function `f`; `notation` takes an expression in named arguments

# Multi-argument notation

Custom tokens mixed with several arguments:

```lean -panel -stretch
local notation "avg " a " and " b => (a + b) / 2
#eval avg 4 and 10    -- 7
```

# Scoped notation

```lean -panel -stretch
namespace MyDemo
scoped notation "✦" => (42 : ℕ)
end MyDemo

open scoped MyDemo
#eval ✦    -- 42
```

Active only after `open MyDemo` or `open scoped MyDemo`. Mathlib does
this for `𝓝` (`open Topology`), `𝓟` (`open Filter`) and `n !` (`open Nat`);
`∑`, `∫` and `∀ᶠ` are always available.

# `syntax` and `macro_rules`

```
local syntax:p "tok₁" cat₁:q "tok₂" cat₂:r ... : cat
local macro_rules
  | `(pattern₁) => `(expression₁)
  | `(pattern₂) => `(expression₂)
```

- `syntax`: a new parser rule; tokens and arguments as in `notation`
- `cat` is a syntax category: `term`, `tactic`, `command`, …
- the final `: cat` is the category of the new syntax
- `macro_rules`: `` `(…) `` is syntax with holes `$x`; each rule replaces a pattern by an expression
- `notation` does both at once, for one fixed shape

# Example: `twice`

```lean -panel -stretch
local syntax "twice " term:max : term
local macro_rules
  | `(twice $x) => `($x + $x)
#eval twice 5
```

- `term:max`: a name, a numeral, or something in brackets
- the same as `notation "twice " x:max => x + x`
- `notation3`: Mathlib's `notation` for symbols that bind a variable

# What `notation` cannot do

```lean -panel -stretch
local syntax "sum⟪" term,* "⟫" : term
local macro_rules
  | `(sum⟪⟫) => `(0)
  | `(sum⟪$x⟫) => `($x)
  | `(sum⟪$x, $xs,*⟫) => `($x + sum⟪$xs,*⟫)
#eval sum⟪1, 2, 3⟫   -- 6
```

- *any number of arguments*: `term,*`; so is the list literal `[1, 2, 3]` (1.3)
- *cases on the input*: several rules, like a `match`; recursion allowed
- *extension later*: another `macro_rules` for the same syntax, also in another file. The tactic `trivial` is `syntax "trivial" : tactic` plus one rule each for `rfl`, `assumption`, `contradiction`, `decide`, …; Lean tries them, newest first, until one succeeds

# How `trivial` could be built

```lean -panel -stretch
local syntax "my_trivial" : tactic
local macro_rules
  | `(tactic| my_trivial) => `(tactic| assumption)
local macro_rules
  | `(tactic| my_trivial) => `(tactic| decide)
local macro_rules
  | `(tactic| my_trivial) =>
    `(tactic| constructor <;> my_trivial)
example (P : Prop) (h : P) : P ∧ 2 + 2 = 4 ∧ 3 < 5 := by
  my_trivial
```

- one `macro_rules` per case, tried newest first until one closes the goal; the last one recurses on `∧`
- Lean's `trivial` (`Init/Tactics.lean`) has also `rfl`, `contradiction`, `True.intro`

# Metaprogramming

:::table +colHeaders
*
  * tool
  * turns
  * sees the goal?
*
  * `notation`, `infixl`, …
  * one fixed pattern into a term
  * no
*
  * `syntax` + `macro_rules`
  * syntax into syntax, with cases and recursion
  * no
*
  * `elab`, programs in `TacticM`, `MetaM`
  * syntax into a term or a new proof state
  * yes
:::

- `my_trivial`: rewrites itself into other tactics, never looks at the goal
- `+` (through `binop%`), `simp`, `ring`, `omega`, `grind`: read the types or the goal as an `Expr`
- all of them run before the kernel, which checks only the finished term

# Elaborating `(n : ℤ)`

```
-- elaborator of the syntax (e : T), simplified
let type ← elabType T       -- ℤ
let e ← elabTerm e type     -- n, with expected type ℤ
ensureHasType type e        -- ℕ is not ℤ: coercion
```

```lean -panel -stretch
set_option pp.coercions false in
#check fun (n : ℕ) => (n : ℤ)
```

- `ensureHasType`: search `CoeT ℕ n ℤ` (1.7), insert `Nat.cast n`, printed `↑n` because of `@[coe]`
- `↑e`: the same against the expected type; without one, `↑` does nothing

# Are `∀` and `∃` notation?

```lean -panel -stretch
set_option pp.notation false in
#check ∀ n : ℕ, n = n
set_option pp.notation false in
#check ∃ n : ℕ, n = n
```

- `∃ x, p x` is notation for `Exists (fun x => p x)`
- `∀ x, p x` and `P → Q` are not: they are function types, part of the kernel's language

:::class "key"
A variable bound after the symbol becomes a `fun`.
:::

# Notation: logic

:::table +colHeaders
*
  * you write
  * Lean reads
  * input
*
  * `¬P`
  * `Not P`
  * `\not`
*
  * `P ∧ Q`, `P ∨ Q`
  * `And P Q`, `Or P Q`
  * `\and`, `\or`
*
  * `P ↔ Q`
  * `Iff P Q`
  * `\iff`
*
  * `∃ x, p x`
  * `Exists (fun x => p x)`
  * `\ex`
*
  * `a = b`, `a ≠ b`
  * `Eq a b`, `Ne a b`
  * `\ne`
*
  * `P → Q`, `∀ x, p x`
  * not notation
  * `\to`, `\all`
:::

# Notation: numbers

:::table +colHeaders
*
  * you write
  * Lean reads
  * input
*
  * `ℕ`, `ℤ`, `ℚ`, `ℝ`, `ℂ`
  * `Nat`, `Int`, `Rat`, `Real`, `Complex`
  * `\N`, `\Z`, `\Q`, `\R`, `\C`
*
  * `ℝ≥0`, `ℝ≥0∞`
  * `NNReal`, `ENNReal`
  * `open NNReal`, `open ENNReal`
*
  * `a ∣ b`
  * `Dvd.dvd a b`
  * `\dvd`
*
  * `a / b`, `a % b`
  * `HDiv.hDiv a b`, `HMod.hMod a b`
  * —
*
  * `x⁻¹`, `x ^ n`
  * `Inv.inv x`, `HPow.hPow x n`
  * `\inv`
*
  * `|x|`, `‖x‖`
  * `abs x`, `norm x`
  * `\||` for `‖`
*
  * `⌊x⌋`, `⌈x⌉`
  * `Int.floor x`, `Int.ceil x`
  * `\lfloor`, `\lceil`
*
  * `n !`, `n‼`
  * `Nat.factorial n`, `Nat.doubleFactorial n`
  * `\!!`, `open Nat`
:::

# Notation: order and sets

:::table +colHeaders
*
  * you write
  * Lean reads
  * input
*
  * `a ≤ b`, `a < b`
  * `LE.le a b`, `LT.lt a b`
  * `\le`
*
  * `a ≥ b`
  * `GE.ge a b`, that is `LE.le b a`
  * `\ge`
*
  * `a ⊔ b`, `a ⊓ b`
  * `max a b`, `min a b`
  * `\sup`, `\inf`
*
  * `a ∈ s`, `a ∉ s`
  * `Membership.mem s a`, `¬(a ∈ s)`
  * `\in`, `\notin`
*
  * `s ⊆ t`
  * `LE.le s t` (`Set`, `Finset`)
  * `\sub`
*
  * `s ∩ t`, `s ∪ t`
  * `Inter.inter s t`, `Union.union s t`
  * `\cap`, `\cup`
*
  * `sᶜ`, `s \ t`, `∅`
  * `compl s`, `sdiff s t`, `EmptyCollection.emptyCollection`
  * `\^c`, `\empty`
:::

# Notation: sets and types

:::table +colHeaders
*
  * you write
  * Lean reads
  * input
*
  * `{x | p x}`
  * `Set.ofPred (fun x => p x)`
  * —
*
  * `{a, b}`
  * `insert a (singleton b)`
  * —
*
  * `f '' s`, `f ⁻¹' t`
  * `Set.image f s`, `Set.preimage f t`
  * `\inv`, then `'`
*
  * `#s`
  * `Finset.card s`
  * `open Finset`
*
  * `f ∘ g`
  * `Function.comp f g`
  * `\o`
*
  * `α × β`, `α ⊕ β`
  * `Prod α β`, `Sum α β`
  * `\x`, `\oplus`
*
  * `{x // p x}`
  * `Subtype (fun x => p x)`
  * —
*
  * `Σ x, β x`
  * `Sigma (fun x => β x)`
  * `\Sigma`
*
  * `α ≃ β`
  * `Equiv α β`
  * `\equiv`
:::

# Notation: sums, integrals, limits

:::table +colHeaders
*
  * you write
  * Lean reads
  * input
*
  * `∑ i ∈ s, f i`, `∏ i ∈ s, f i`
  * `Finset.sum s (fun i => f i)`, `Finset.prod …`
  * `\sum`, `\prod`
*
  * `∑ i, f i`
  * `Finset.sum Finset.univ (fun i => f i)`
  * —
*
  * `∑' n, f n`
  * `tsum (fun n => f n)`
  * `\sum`, then `'`
*
  * `∫ x in a..b, f x`
  * `intervalIntegral (fun x => f x) a b volume`
  * `\integral`
*
  * `∫ x, f x ∂μ`
  * `MeasureTheory.integral μ (fun x => f x)`
  * `\partial`
*
  * `∀ᶠ x in F, p x`
  * `Filter.Eventually (fun x => p x) F`
  * `\all\^f`
*
  * `𝓝 x`, `𝓟 s`
  * `nhds x`, `Filter.principal s`
  * `\nhds`, `\MCP`
:::

`\int` gives `ℤ`, not `∫`. `𝓝` needs `open Topology`, `𝓟` needs `open Filter`.

# The derivative has no notation

```lean -panel -stretch
#check deriv (fun x : ℝ => x ^ 2)
example : deriv (fun x : ℝ => x ^ 2) 3 = 6 := by
  norm_num
```

- `deriv f x`: the function is an argument, written with `fun`
- `deriv f : ℝ → ℝ`, the second derivative is `deriv (deriv f)`
- `fderiv ℝ f x`: the derivative as a linear map `ℝ → ℝ`; its value at `1` is the number `deriv f x`

# Looking behind notation

```lean -panel -stretch
set_option pp.notation false in
#check ∑ i ∈ Finset.range 3, i + 1
#eval ∑ i ∈ Finset.range 3, i + 1    -- 4, not 6
```

- `pp.notation false` prints the term without notation
- `Finset.range 3` = `{0, 1, 2}` (chapter 2.2)
- the body of `∑` stops before `+`: this is `(∑ i ∈ range 3, i) + 1`
- the body of `∫` does not: `∫ x in 0..1, x + 1` integrates `x + 1`

:::class "key"
When in doubt, bracket: `∑ i ∈ s, (f i + 1)`.
:::

# Where numerals come from

Not notation, not even `0` for `Nat.zero`. The elaborator (`elabNumLit`) turns `6` into `OfNat.ofNat α (nat_lit 6) inst`.

```lean -panel -stretch
set_option pp.all true in
#check (6 : ℕ)
```

- `α` from the expected type, `inst` by instance search; for `ℕ` (`Init/Prelude.lean`):

```
@[default_instance 100]
instance instOfNatNat (n : Nat) : OfNat Nat n where
  ofNat := n
```

# `nat_lit`

Lean's terms form an inductive type `Expr`. One constructor holds a number (`Lean/Expr.lean`):

```
inductive Literal where
  | natVal (val : Nat)
  | strVal (val : String)

inductive Expr where
  | lit : Literal → Expr
  ...
```

- `nat_lit 6` is `Expr.lit (.natVal 6)`, a literal in the term language
- its type is always `Nat` (`Literal.type`), without any instance
- `"abc"` is `Expr.lit (.strVal "abc")` in the same way

# Two levels

:::table +colHeaders +rowSeps
*
  * where
  * `6` is
*
  * in your file
  * the character `6`
*
  * in the program Lean (meta level)
  * a machine number, computed from the text: `10 * val + digit` (`decodeNatLitVal?`)
*
  * raw term (object level)
  * `nat_lit 6`, of type `Nat`
*
  * the term you get
  * `OfNat.ofNat α (nat_lit 6) inst`, of type `α`
:::

- the `Nat` in `natVal (val : Nat)` is the `Nat` of the running program: stored in binary (GMP for large values), no `succ`
- `Nat.zero` and `Nat.succ` exist only at the object level

:::class "key"
No circle: the number in the term is data of the program that checks it.
:::

# Literals and `Nat.succ`

```lean -panel -stretch
example : (6 : ℕ) = Nat.succ 5 := rfl
example : (0 : ℕ) = Nat.zero := rfl
example : nat_lit 6 = Nat.succ (nat_lit 5) := rfl
#check Nat.succ (Nat.succ Nat.zero)
```

- the kernel treats a literal `n + 1` as `Nat.succ` of the literal `n`, and `0` as `Nat.zero`
- it converts only when needed, e.g. when a recursor or `match` wants a constructor
- the other way is not printed: `Nat.zero.succ.succ`, not `2`

:::class "key"
As a chain of `succ`, `10 ^ 9` would be a billion nested terms. As a literal it is one binary number.
:::

# Numerals in other types

:::table +colHeaders +rowSeps
*
  * literal
  * instance
  * meaning
*
  * `(0 : ℝ)`
  * `Zero.toOfNat0`
  * the `0` of `Zero ℝ`
*
  * `(1 : ℝ)`
  * `One.toOfNat1`
  * the `1` of `One ℝ`
*
  * `(6 : ℝ)`
  * `instOfNatAtLeastTwo`, from `NatCast ℝ`
  * `Nat.cast 6`
:::

- `0`, `1`, from `2` on: every ring has `0` and `1`, not every type with `0` has a cast from `ℕ`
- an own type gets numerals from an own instance:

```lean -panel -stretch
structure Countdown where
  val : Nat
instance (n : Nat) : OfNat Countdown n := ⟨⟨n⟩⟩
#eval (5 : Countdown).val
```

# What one has to trust

:::table +colHeaders +rowSeps
*
  * step
  * done by
  * an error would
*
  * text `"42"` → number 42
  * elaborator (`decodeNatLitVal?`)
  * change the statement; visible with `pp.all`
*
  * `+`, `*`, `-`, `/`, `%`, `^`, `gcd`, `log2`, `beq`, `ble`, bit operations on literals
  * kernel, with GMP
  * make the kernel inconsistent; invisible
*
  * `native_decide`
  * compiled code
  * trust the compiler; visible as an axiom
:::

```
theorem bigMul :
    (12345678901234567890 * 98765432109876543210 : ℕ)
      = 1219326311370217952237463801111263526900 := by
  decide
#print axioms bigMul   -- does not depend on any axioms
```

:::class "key"
Computations in `ℤ`, `ℚ`, `ℝ` end in these `Nat` operations too (2.3).
:::

# Rewriting with `▸`

From `h : x = y` and `hx : P x`, the term `h ▸ hx` proves `P y`. Type `▸` as `\t`.

```lean -panel -stretch
example (P : ℕ → Prop) (x y : ℕ) (h : x = y)
    (hx : P x) : P y := h ▸ hx
example (P : ℕ → Prop) (x y : ℕ) (h : x = y)
    (hx : P x) : P y := by subst h; exact hx
```

- similar to the tactic `subst h`: it replaces the variable `y` by `x` everywhere and removes `y` and `h`
- `subst` needs a variable on one side, `▸` does not (`h : f x = 3` works); `▸` changes one term and the goal, `subst` the whole context

# How `▸` is defined

```
-- Lean/Parser/Term.lean
@[builtin_term_parser] def subst := trailing_parser:75
  " ▸ " >> sepBy1 (termParser 75) " ▸ "
```

The meaning comes from an elaborator, `elabSubst` (`Lean/Elab/BuiltinNotation.lean`), not from `macro_rules`. For `h : a = b` and `e`:

1. abstract `b` in the expected type to a motive, `P b` to `fun z _ => P z`; if `b` does not occur, use `a` and `h.symm`
2. elaborate `e` against `P a`
3. return `Eq.rec (motive := …) e h`; if the motive does not type check, `by subst h; exact e`

# What `h ▸ hx` becomes

```lean -panel -stretch
example (P : ℕ → Prop) (x y : ℕ) (h : x = y)
    (hx : P x) : P y :=
  Eq.rec (motive := fun z _ => P z) hx h
```

- `#print` of a proof by `h ▸ hx` shows `h ▸ hx`; with `pp.notation false` it shows `Eq.rec hx h`
- with `h : y = x` instead, `#print` shows `Eq.symm h ▸ hx`

:::class "key"
`h ▸ e` needs the expected type to find the motive: level 3 of the metaprogramming table.
:::

# Brackets with `<|`

`f (g (h x))` becomes `f <| g <| h x` — no closing bracket.

```lean -panel -stretch
example (P Q : Prop) (hP : P) (hnP : ¬P) :
    Q := by
  apply False.elim <| hnP hP
```

# How `<|` is defined

```
-- Init/Notation.lean, simplified
syntax:min term " <| " term:min : term
macro_rules
  | `($f $args* <| $a) => `($f $args* $a)
  | `($f <| $a)        => `($f $a)
```

```
f <| g <| h x                -- parsed as  <|(f, <|(g, h x))
<|(g, h x)       ⟶  app(g, [h x])        -- g (h x)
<|(f, g (h x))   ⟶  app(f, [g (h x)])    -- f (g (h x))
```

- the parser sets the brackets (`term:min`); the rule only removes `<|`
- `$a` is one subtree; without `<|`, `f g h x` is `app(f, [g, h, x])`
- `f x <| y` becomes `app(f, [x, y])`, like `f x y`

# The `abbrev` command

```lean -panel -stretch
abbrev NatAlias := ℕ
def NatAlias' := ℕ
```

:::table +colHeaders +rowHeaders +rowSeps
*
  * property
  * `abbrev`
  * `def`
*
  * level
  * reducible
  * semireducible
*
  * seen through by
  * instance search, `simp`
  * only `rfl`, `exact`
*
  * instances of `ℕ`
  * available
  * must be derived or registered
:::

reducible / semireducible: the reducibility levels of chapter 1.1. `rw` sees through neither.

:::class "key"
`abbrev`: a short name, no new abstraction barrier. `def`: hide the definition.
:::

# Why `def`: other instances

```lean -panel -stretch
example : ¬((1, 5) ≤ ((2, 0) : ℕ × ℕ)) := by decide
example : toLex (1, 5) ≤ toLex ((2, 0) : ℕ × ℕ) := by
  decide
abbrev LexA (α : Type) := α
example : ¬((1, 5) ≤ ((2, 0) : LexA (ℕ × ℕ))) := by
  decide
```

- `toLex p`: the same pair, as an element of `Lex (ℕ × ℕ)` (1.6)
- Mathlib: `def Lex (α : Type*) := α`, with the lexicographic order
- with `abbrev`, instance search sees through `LexA` and finds the componentwise order
- with `def`, lemmas about the unfolded term do not apply: it needs its own lemmas

# Summary

- `namespace`, `open`, dot notation; `protected` names stay long after `open`
- `notation` is syntax, expanded before type checking
- `infixl`, `infixr`, `infix`, `prefix`, `postfix` are `notation` with fixed precedences
- `scoped` keeps notation inside a namespace
- `syntax` + `macro_rules`: syntax to syntax; `elab` also sees types
- `∀`, `→` are not notation; `∑`, `∫`, `∃` turn a bound variable into a `fun`
- `pp.notation false` shows what notation stands for
- numerals: `OfNat.ofNat α (nat_lit n) inst`; the kernel computes on literals (GMP)
- `h ▸ hx` rewrites (an elaborator), `f <| x` saves brackets (a macro)
- instance search and `simp` see through `abbrev`, not `def`; a `def` can carry its own instances
