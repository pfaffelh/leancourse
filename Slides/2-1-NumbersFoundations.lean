import VersoSlides
import Slides.Live
import Verso.Doc.Concrete
import Mathlib

open VersoSlides
open VersoLive

set_option pp.rawOnError true

/-
Deck for the chapters "Numbers" and "Foundations: axioms,
well-foundedness, ZFC" of part 2 (Mathematics), the lecture before the
break. It follows both chapters section by section: how the number
types are built, the real numbers as a quotient, arithmetic in ℕ and ℤ,
junk values, the three powers, nonnegative and extended reals, casts;
then Diaconescu, what a proof is trusted for, axiom K and univalence,
well-foundedness and paradoxes, ZFC. Material lectured in part 1
(chapters 1.3 to 1.5) is not repeated. The deck has no namespace, because
`#print axioms` shows the full name.
-/

-- no namespace: `#print` shows the full name of a declaration
open scoped NNReal ENNReal

#doc (Slides) "Numbers and foundations" =>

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

# Numbers and foundations

Mathematics — chapters 1 and 2

# How the number types are built

:::table +colHeaders +rowSeps
*
  * type
  * built as
  * chapter
*
  * `ℕ`
  * inductive: {name Nat.zero}`zero`, {name Nat.succ}`succ`
  * 1.1
*
  * `ℤ`
  * inductive: {name Int.ofNat}`ofNat`, {name Int.negSucc}`negSucc`
  * 1.2
*
  * `ℚ`
  * structure with proof fields
  * 1.2
*
  * `ℝ`
  * structure around a quotient
  * 1.4
*
  * `ℂ`
  * structure: {name Complex.re}`re`, {name Complex.im}`im`
  * 1.2
*
  * `ℝ≥0`
  * subtype of `ℝ`
  * 1.4
*
  * `ℝ≥0∞`
  * `Option ℝ≥0`
  * 1.2
:::

# ℤ and ℚ

```
inductive Int where
  | ofNat : ℕ → ℤ
  | negSucc : ℕ → ℤ          -- negSucc n = -(n + 1)

structure Rat where
  num : ℤ
  den : ℕ
  den_nz : den ≠ 0
  reduced : num.natAbs.Coprime den
```

```live -panel -stretch
example : Int.negSucc 2 = -3 := rfl
#eval (6 / 4 : ℚ)   -- 3 / 2
```

:::class "key"
One representation per number: {name Int.negSucc}`negSucc n` is `-(n + 1)`, and fractions are reduced.
:::

# The real numbers as a quotient

A real number: a Cauchy sequence of rationals; sequences whose difference tends to `0` give the same number.

::::class "small"
:::table +colHeaders +rowSeps
*
  * step
  * in Mathlib
  * type former
*
  * Cauchy sequences
  * {name CauSeq}`CauSeq ℚ abs` = `{f : ℕ → ℚ // IsCauSeq abs f}`
  * subtype
*
  * their classes
  * {name CauSeq.Completion.Cauchy}`CauSeq.Completion.Cauchy abs`, by `f ≈ g ↔ f - g → 0`
  * quotient
*
  * `ℝ`
  * `structure Real` with one field {name Real.cauchy}`cauchy`
  * structure
:::
::::

```live -panel -stretch
example (f g : CauSeq ℚ abs) :
    f ≈ g ↔ (f - g).LimZero := Iff.rfl
```

`f ≈ g`: the relation of the {name}`Setoid` (1.4), typed `\approx`; {name CauSeq.LimZero}`(f - g).LimZero`: `f - g` tends to `0`.

# Adding real numbers

```live -panel -stretch
example (f g : CauSeq ℚ abs) :
    CauSeq.Completion.mk f + CauSeq.Completion.mk g
      = CauSeq.Completion.mk (f + g) :=
  CauSeq.Completion.mk_add f g
```

Add representatives termwise. Well defined: `f ≈ f'` and `g ≈ g'` give `f + g ≈ f' + g'`; then {name}`Quot.lift` gives `+` on the classes.

:::class "key"
This equation is the computation rule {name Quot.lift}`Quot.lift φ h (Quot.mk r a) ⟶ φ a`.
:::

`+` on `ℝ` unwraps the structure and uses this.

# When two real numbers are equal

```live -panel -stretch
example (f g : CauSeq ℚ abs) :
    Real.mk f = Real.mk g ↔ f ≈ g := Real.mk_eq
```

- `←`: {name}`Quotient.sound`, the axiom {name}`Quot.sound`.
- `→`: {name}`Quotient.exact`, a theorem with {name}`propext`. It needs `≈` to be an equivalence relation; for {name Quot}`Quot r` one only gets {name Relation.EqvGen}`EqvGen r`.
- So `x ≠ y` means: `f - g` does not tend to `0`. Nothing else is identified.
- For Cauchy sequences this gives `x < y` or `y < x` ({name}`CauSeq.trichotomy`, with {name}`Classical.choice`).

:::class "key"
Constructively, `x ≠ y` is weaker than _apartness_: `|x - y| ≥ K` for some `K > 0`.
:::

# Equal classes

```live -panel -stretch
example {α : Type} {a b : α} (r : α → α → Prop)
    (hr : Equivalence r)
    (h : Quot.mk r a = Quot.mk r b) : r a b := by
  let P : Quot r → Prop := by
    apply Quot.lift (fun x => r a x)
    intro x y hxy
    apply propext
    exact ⟨fun hx => hr.trans hx hxy,
           fun hy => hr.trans hy (hr.symm hxy)⟩
  have : P (Quot.mk r a) := hr.refl a
  rw [h] at this
  exact this
```

`P x`: "`x` lies in the class of `a`". {name}`Quot.lift` asks for `r x y → r a x = r a y`; {name}`propext` turns `↔` into `=`. `rw [h]` turns `P (Quot.mk r a)` into `P (Quot.mk r b)`, that is `r a b`.

# Classes on paper and in Lean

```lean -show
variable {α : Type} (r : α → α → Prop) (a : α)
```

For an equivalence relation `r` on `α`, the class of `a` is `[a] = {x | r x a}`. In Lean it is {lean}`(Quot.mk r a : Quot r)`.

:::table +colHeaders +rowSeps
*
  * —
  * on paper (ZFC)
  * Lean
*
  * a class `[a]`
  * the set of its elements
  * a term of {name Quot}`Quot r`, not a type
*
  * `[a] = [b] → a ∼ b`
  * `b ∈ [b] = [a]`, no argument
  * a theorem, with {name}`propext`
*
  * information from `[a]`
  * look at its elements
  * only through {name}`Quot.lift`
:::

:::class "key"
In Lean `Quot.mk r a` has no elements: neither `y : Quot.mk r a` nor `x ∈ Quot.mk r a` makes sense.
:::

# Computing with real numbers

```live -panel -stretch
#eval (1 : ℝ) + 1   -- the first terms of a Cauchy sequence
example : (1 : ℝ) + 1 = 2 := by norm_num
```

`decide` fails: {name DecidableEq}`DecidableEq ℝ` comes from {name}`Classical.choice` and does not compute. {name}`rfl` fails: `+` on `ℝ` does not reduce. Division, inverse and square root use choice too:

```live +error -panel -stretch
def recip (x : ℝ) : ℝ := 1 / x
```

```live -panel -stretch
noncomputable def reciprocal (x : ℝ) : ℝ := 1 / x
```

# Complex, nonnegative, extended

```
structure Complex where
  re : ℝ
  im : ℝ

def NNReal := { r : ℝ // 0 ≤ r }      -- ℝ≥0
def ENNReal := WithTop ℝ≥0            -- ℝ≥0∞
```

```live -panel -stretch
example : Complex.I ^ 2 = -1 := Complex.I_sq
example (x : ℝ≥0) : 0 ≤ (x : ℝ) := x.2
```

`ℝ≥0∞` is `Option ℝ≥0`, with {name Option.none}`none` read as `∞`, as `ℕ∞` in 1.2.

# Arithmetic in ℕ and ℤ

```live -panel -stretch
example : (5 : ℕ) - 7 = 0 := rfl
example : (7 : ℕ) / 2 = 3 := rfl
example : (7 : ℕ) / 0 = 0 := rfl
example : (-7 : ℤ) / 2 = -4 := by decide
example : (-7 : ℤ) % 2 = 1 := by decide
```

```
Nat.sub_add_cancel : m ≤ n → n - m + m = n
```

:::class "key"
Subtraction on `ℕ` is truncated; in `ℤ` the remainder is never negative.
:::

# Junk values

```live -panel -stretch
example : (1 : ℝ) / 0 = 0 := div_zero 1
example : Real.sqrt (-1) = 0 :=
  Real.sqrt_eq_zero_of_nonpos (by norm_num)
example : Real.log 0 = 0 := Real.log_zero
```

```
div_mul_cancel₀ : b ≠ 0 → a / b * b = a
```

Every function is total. The condition sits in the theorems: a statement that is false for `b = 0` has the hypothesis `b ≠ 0`.

:::class "key"
No false statement follows from a junk value. If a theorem does not apply, look for the missing hypothesis.
:::

# Junk values in analysis

:::table +colHeaders +rowSeps
*
  * value
  * if undefined
  * predicate
*
  * {name deriv}`deriv f x`
  * `0`
  * {name DifferentiableAt}`DifferentiableAt ℝ f x`
*
  * `∑' n, f n`
  * `0`
  * {name Summable}`Summable f`
*
  * `∫ x, f x ∂μ`
  * `0`
  * {name MeasureTheory.Integrable}`Integrable f μ`
*
  * {name SupSet.sSup}`sSup s` in `ℝ`
  * `0`
  * {name Set.Nonempty}`s.Nonempty`, {name BddAbove}`BddAbove s`
:::

The theorems about the value assume the predicate. `∑' n, f n`: the sum of the series ({name}`tsum`). {name SupSet.sSup}`sSup s`: supremum of `s : Set ℝ`.

# Three kinds of power

:::table +colHeaders +rowSeps
*
  * exponent
  * function
  * defined for
*
  * `n : ℕ`
  * {name NPow.npow}`Monoid.npow`, repeated multiplication
  * every monoid
*
  * `n : ℤ`
  * {name ZPow.zpow}`zpow`, `x ^ (-n) = (x ^ n)⁻¹`
  * groups, fields
*
  * `y : ℝ`
  * {name}`Real.rpow` via {name Real.exp}`exp` and {name Real.log}`log` ({name}`NNReal.rpow`, {name}`ENNReal.rpow` likewise)
  * `ℝ`, `ℝ≥0`, `ℝ≥0∞`
:::

```live -panel -stretch
example (x : ℝ) : x ^ (1 / 2) = 1 := by norm_num
example (x : ℝ) : x ^ ((1 : ℝ) / 2) = Real.sqrt x := by
  rw [Real.sqrt_eq_rpow]
```

:::class "key"
A numeral in the exponent is a natural number: `1 / 2 = 0`.
:::

# The extended reals

```live -panel -stretch
example : (∞ : ℝ≥0∞) + 1 = ∞ := by simp
example : (0 : ℝ≥0∞) * ∞ = 0 := by simp
example : (∞ : ℝ≥0∞) - ∞ = 0 := by simp
example : (1 : ℝ≥0∞) / 0 = ∞ := by simp
example : (∞ : ℝ≥0∞).toReal = 0 := by simp
```

:::class "key"
`ℝ≥0∞`: every nonnegative series has a sum, possibly `∞`. Mathlib also uses it for measures.
:::

# Casts go up

:::table +colHeaders
*
  * from
  * to
  * function behind `↑`
*
  * `ℕ`
  * `ℤ`, `ℚ`, `ℝ`, `ℂ`, any semiring
  * {name}`Nat.cast`
*
  * `ℤ`
  * `ℚ`, `ℝ`, `ℂ`, any ring
  * {name}`Int.cast`
*
  * `ℚ`
  * `ℝ`, `ℂ`
  * {name}`Rat.cast`
*
  * `ℝ`
  * `ℂ`
  * {name}`Complex.ofReal`
*
  * `ℝ≥0`
  * `ℝ`
  * {name}`NNReal.toReal`
*
  * `ℝ≥0`
  * `ℝ≥0∞`
  * {name}`ENNReal.ofNNReal`
:::

`set_option pp.coercions false` prints these names instead of `↑`.

:::class "key"
`(3 : ℕ)` and `(3 : ℝ)` are different terms. The way down is a function with a junk value.
:::

# Where the arrow goes

```live -panel -stretch
variable (n : ℕ) in
#check (n + 1 : ℝ)
variable (n : ℕ) in
#check ((n + 1 : ℕ) : ℝ)
example : ((7 : ℕ) : ℝ) / 2 = 3.5 := by norm_num
example : (((7 : ℕ) / 2 : ℕ) : ℝ) = 3 := by norm_num
```

- for arithmetic, Lean finds the largest type among the operands and casts each operand into it: `(n + 1 : ℝ)` is `↑n + 1`
- a type ascription `(… : ℕ)` fixes where the cast sits
- for `+` both agree, for `-` and `/` not

# Casts and operations

:::table +colHeaders
*
  * operation
  * lemma
  * hypothesis
*
  * `+`, `*`, `^`
  * {name}`Nat.cast_add`, {name}`Nat.cast_mul`, {name}`Nat.cast_pow`
  * none
*
  * numerals
  * {name}`Nat.cast_zero`, {name}`Nat.cast_one`, {name}`Nat.cast_ofNat`
  * none
*
  * `=`
  * {name}`Nat.cast_inj`
  * characteristic zero
*
  * `≤`, `<`
  * {name}`Nat.cast_le`, {name}`Nat.cast_lt`
  * target ordered
*
  * `-`
  * {name}`Nat.cast_sub`
  * `m ≤ n`
*
  * `/`
  * {name}`Nat.cast_div`
  * `n ∣ m`, `(n : K) ≠ 0`
:::

Same names for `Int.cast_*`, `Rat.cast_*`, `NNReal.coe_*`, `ENNReal.coe_*`. {name}`Int.cast_sub` needs no hypothesis.

# Cast tactics, revisited

```live -panel -stretch
example (m n : ℕ) (h : m ≤ n) :
    ((n - m : ℕ) : ℝ) = n - m := by
  push_cast [h]
  ring
example (m n : ℕ) (h : (m : ℝ) < n) : m < n := by
  exact_mod_cast h
```

- known from `1.1-c` and `1.7-a`: `push_cast` (casts towards the leaves), `norm_cast` (towards the root, then removes them), `exact_mod_cast h` (`h` and goal differ only in casts)
- new: `push_cast [h]` also uses `h : m ≤ n`, which {name}`Nat.cast_sub` needs
- all three use the lemmas marked `@[norm_cast]`, those of the previous slide

# `zify`: from ℕ to ℤ

```live -panel -stretch
example (m n : ℕ) (h : m ≤ n) :
    (n - m) * (n + m) = n ^ 2 - m ^ 2 := by
  have h2 : m ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left h 2
  zify [h, h2]
  ring
```

- `omega` fails: not linear; `ring` fails in `ℕ`: `-` is truncated
- `zify [h]` moves the goal to `ℤ` and uses `h : m ≤ n` for `↑(n - m)`
- likewise `qify` (to `ℚ`) and `rify` (to `ℝ`)

# Between ℝ, ℝ≥0 and ℝ≥0∞

:::table +colHeaders
*
  * from
  * to
  * function
  * junk value
*
  * `ℝ≥0`
  * `ℝ`, `ℝ≥0∞`
  * coercion `↑`
  * none
*
  * `ℝ`
  * `ℝ≥0`
  * {name Real.toNNReal}`x.toNNReal`
  * `0` for `x < 0`
*
  * `ℝ`
  * `ℝ≥0∞`
  * {name ENNReal.ofReal}`ENNReal.ofReal x`
  * `0` for `x < 0`
*
  * `ℝ≥0∞`
  * `ℝ≥0`
  * {name ENNReal.toNNReal}`a.toNNReal`
  * `0` for `a = ∞`
*
  * `ℝ≥0∞`
  * `ℝ`
  * {name ENNReal.toReal}`a.toReal`
  * `0` for `a = ∞`
:::

```
ENNReal.toReal_ofReal : 0 ≤ x → (ofReal x).toReal = x
ENNReal.toReal_add : a ≠ ∞ → b ≠ ∞ →
  (a + b).toReal = a.toReal + b.toReal
```

:::class "key"
`norm_cast` knows the coercions, not the four functions: their lemmas need hypotheses.
:::

# `lift`: move to ℝ≥0 first

```live -panel -stretch
example (a b : ℝ≥0∞) (ha : a ≠ ∞) (hb : b ≠ ∞)
    (h : a ≤ b) : a.toReal ≤ b.toReal := by
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  norm_cast at h ⊢
example (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ENNReal.ofReal (x * y)
      = ENNReal.ofReal x * ENNReal.ofReal y := by
  lift x to ℝ≥0 using hx
  lift y to ℝ≥0 using hy
  simp
```

- `lift a to ℝ≥0 using ha` replaces `a : ℝ≥0∞` by `↑a` with `a : ℝ≥0`
- then only coercions are left, and `norm_cast` or `simp` works
- the same for `x : ℝ` with `hx : 0 ≤ x`; without the `lift`s, `simp` fails

# The way down

:::table +colHeaders
*
  * function
  * notation
  * at a negative argument
*
  * {name Int.toNat}`Int.toNat k`
  * —
  * `0`
*
  * {name Int.natAbs}`Int.natAbs k`
  * —
  * the absolute value
*
  * {name Int.floor}`Int.floor x`, {name Int.ceil}`Int.ceil x`
  * `⌊x⌋`, `⌈x⌉`
  * rounded down, up
*
  * {name Nat.floor}`Nat.floor x`, {name Nat.ceil}`Nat.ceil x`
  * `⌊x⌋₊`, `⌈x⌉₊`
  * `0`
:::

```live -panel -stretch
example : (-3 : ℤ).toNat = 0 := by decide
example : ⌊(-2.7 : ℝ)⌋₊ = 0 := by norm_num
```

# Summary: numbers

- `ℤ` and `ℚ` have one representation per number; `ℝ` is a structure around a quotient of Cauchy sequences and does not compute.
- Functions are total; theorems carry the hypotheses. `x ^ n` is three functions.
- Casts go up; the way down is a function with a junk value.
- `push_cast`, `norm_cast`, `exact_mod_cast`, `zify` and `lift` move casts.

# Three axioms

Rules and axioms are in chapter 1.5: {name}`propext`, {name}`Quot.sound`, {name}`Classical.choice`. The excluded middle is not among them.

```live -panel -stretch
#print axioms Classical.em
-- [propext, Classical.choice, Quot.sound]
```

:::class "key"
{name}`Classical.em` is a theorem. Its proof uses all three axioms.
:::

# Diaconescu's theorem

_Choice, {name}`propext` and {name}`funext` imply `p ∨ ¬p`._ The step that needs all three: if `p` holds, the predicates `x = True ∨ p` and `x = False ∨ p` are equal, so choice picks the same proposition from both.

```live -panel -stretch
theorem choose_eq {p : Prop} (hp : p)
    (hU : ∃ x : Prop, x = True ∨ p)
    (hV : ∃ x : Prop, x = False ∨ p) :
    Classical.choose hU = Classical.choose hV := by
  have : (fun x : Prop => x = True ∨ p)
      = (fun x => x = False ∨ p) := by
    ext x
    constructor <;> intro _ <;> exact Or.inr hp
  simp only [this]
```

# Diaconescu: the proof

Choice gives `u` with `u = True ∨ p` and `v` with `v = False ∨ p`. A right side gives `p`. Otherwise `u = True ≠ False = v`, and `p` would give `u = v`: so `¬p`.

```live -panel -stretch
theorem diaconescu (p : Prop) : p ∨ ¬p := by
  have hU : ∃ x : Prop, x = True ∨ p := ⟨True, .inl rfl⟩
  have hV : ∃ x : Prop, x = False ∨ p := ⟨False, .inl rfl⟩
  rcases Classical.choose_spec hU with hu | hp
  · rcases Classical.choose_spec hV with hv | hp
    · right
      intro hp
      have h := choose_eq hp hU hV
      rw [hu, hv, eq_iff_iff, iff_false,
        not_true_eq_false] at h
      exact h
    · exact .inl hp
  · exact .inl hp
```

:::class "key"
The only non-constructive step is choice: it turns the proposition `p` into data, `u` and `v`, that can be compared.
:::

# What a proof is trusted for

`#print axioms` lists only declared axioms. The kernel also builds in:

- the rules of 1.5 (proof irrelevance, η, impredicative `Prop`, restricted elimination, universes), the computation rules (1.1, 1.4), strict positivity (1.3)
- arithmetic on {name}`Nat` literals with GMP: `+`, `*`, `-`, `/`, `%`, `^`, {name Nat.gcd}`gcd`, {name Nat.log2}`log2`, {name Nat.beq}`beq`, {name Nat.ble}`ble`, bit operations; {name}`Int`, {name}`Fin`, {name}`Rat` reduce to these

```live -panel -stretch
theorem pf_irrel (p : Prop) (h1 h2 : p) : h1 = h2 := rfl
#print axioms pf_irrel   -- does not depend on any axioms
```

:::class "key"
Believing a Lean theorem means believing the kernel, not only three axioms. `native_decide` adds the compiler, visible as an axiom.
:::

# Axiom K and univalence

- Proof irrelevance: any two proofs of `a = b` are equal (_axiom K_).
- `A ≃ B` ({name}`Equiv`): a map with its inverse. Data: `Bool ≃ Bool` has two terms.

```
structure Equiv (α β : Sort*) where
  toFun     : α → β
  invFun    : β → α
  left_inv  : LeftInverse invFun toFun
  right_inv : RightInverse invFun toFun
```

- _Univalence_ (Voevodsky, HoTT): `Equiv.cast : {A B : Sort u} → A = B → A ≃ B`, `rfl ↦ id`, is a bijection. `A`, `B` are implicit; `@Equiv.cast A B` names them.

:::class "key"
More than `A ≃ B ↔ A = B`: as many proofs of `A = B` as equivalences.
:::

# Lean refutes univalence

```live -panel -stretch
def Univalence : Prop :=
  ∀ A B : Type, Function.Bijective (@Equiv.cast A B)

example : ¬ Univalence := by
  intro hu
  obtain ⟨h, hh⟩ := (hu Bool Bool).2 Equiv.boolNot
  have : Equiv.cast h true = true := rfl
  rw [hh] at this
  simp at this
```

`h` is `rfl` (proof irrelevance), so `Equiv.cast h` is the identity, not {name}`Equiv.boolNot`.

:::class "key"
In Lean equivalent structures are related by `≃`, not by `=`.
:::

# Lean and HoTT

:::table +colHeaders +rowSeps
*
  * —
  * Lean
  * HoTT
*
  * `a = b` lives in
  * `Prop`
  * `Type` (paths)
*
  * proof irrelevance holds for
  * every `Prop`, so for `a = b`
  * mere propositions only (at most one element)
*
  * proofs of `Bool = Bool`
  * one (axiom K)
  * two, one for `id`, one for `not`
*
  * univalence
  * false (previous slide)
  * an axiom
*
  * `A ≃ B` gives `A = B`
  * for propositions only: {name}`propext`
  * for all types
*
  * function extensionality
  * a theorem from {name}`Quot.sound`
  * follows from univalence
:::

:::class "key"
Univalence contradicts axiom K, not proof irrelevance.
:::

# Two mechanisms against vicious circles

:::table +colHeaders +rowSeps
*
  * ruled out
  * mechanism
*
  * infinite descent, non-terminating recursion
  * {name}`Acc`, {name}`WellFounded`: an inductive predicate within a type
*
  * `s ∈ s`, `{x | x ∉ x}`, `Type : Type`
  * typing and the universe hierarchy
:::

# Well-founded relations

`r : α → α → Prop` is _well-founded_ if one may induct along `r`: to prove `P x`, assume `P y` for all `y` with `r y x`. Classically equivalent: no infinite descending chain; every nonempty set has an `r`-minimal element ({name}`WellFounded.has_min`).

:::table +colHeaders +rowSeps
*
  * relation
  * well-founded
  * reason
*
  * `<` on `ℕ`
  * yes
  * every chain stops at `0`
*
  * `>` on `ℕ`
  * no
  * `0 < 1 < 2 < …`
*
  * `<` on `ℤ`
  * no
  * `0 > -1 > -2 > …`
*
  * `<` on `ℚ`, `ℝ`
  * no
  * `1 > 1/2 > 1/4 > …`
:::

:::class "key"
Well-founded means: induction, recursion and minimal counterexamples along `r` are valid.
:::

# Accessibility

```
inductive Acc (r : α → α → Prop) : α → Prop where
  | intro (x : α) (h : ∀ y, r y x → Acc r y) : Acc r x
-- WellFounded r: every element is accessible
```

`x` is accessible once all its predecessors are. {name}`Acc` is inductive: a proof of {name Acc}`Acc r x` is a finite tree, and an infinite descending chain would need an infinitely deep one.

:::class "key"
`termination_by` and `decreasing_by` work through {name}`WellFounded.fix`.
:::

# Why `Nat` is well-founded

```live -panel -stretch
theorem acc_lt (n : ℕ) : Acc (· < ·) n := by
  induction n with
  | zero =>
    constructor
    intro m hm
    omega
  | succ n ih =>
    constructor
    intro m hm
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h | rfl
    · exact Acc.inv ih h
    · exact ih
```

A predecessor of `n + 1` is `n` (`ih`) or below `n` ({name}`Acc.inv`). Hence `⟨acc_lt⟩ : WellFounded (· < ·)`.

# Sets are predicates

```live -panel -stretch
example : Set ℕ = (ℕ → Prop) := rfl
example (p : ℕ → Prop) (x : ℕ) :
    x ∈ {y | p y} ↔ p x := Iff.rfl
```

- {name Set}`Set α` is `α → Prop`; `x ∈ s` means `s x`.
- Two sets with the same elements are equal: {name}`Set.ext`, from {name}`funext` and {name}`propext`.
- Sets in detail: chapter 2.3.

# Why `s ∈ s` is impossible

```live -panel -stretch
#check @Set.instMembership   -- Membership α (Set α)

def mySet : Set ℕ := {0}
-- #check_failure succeeds only if the term
-- fails to elaborate
#check_failure (mySet ∈ mySet)
```

`x ∈ s` needs `x : α` and `s : Set α`. For `s ∈ s`, the same `s` would need both types: `α = Set α = (α → Prop)`. No type satisfies this. In ZFC, `s ∈ s` is a formula, excluded by the axiom of foundation.

:::class "key"
In Lean, `s ∈ s` is not false but ill-formed. Russell's `{x | x ∉ x}` cannot be written.
:::

# Cantor and Russell

```live -panel -stretch
theorem no_surj {α : Type} (f : α → Set α) :
    ¬ Function.Surjective f := by
  intro hf
  obtain ⟨a, ha⟩ := hf {x | x ∉ f x}
  have h : a ∈ f a ↔ a ∉ f a := by
    rw [Set.ext_iff] at ha
    exact ha a
  exact iff_not_self h
```

- `{x | x ∉ f x}` is Russell's `{x | x ∉ x}`. Where naive set theory finds a contradiction, Cantor concludes that no surjection exists. In Mathlib: {name}`Function.cantor_surjective`.
- The same diagonal makes a negative occurrence fatal (chapter 1.3). One level up, `Type : Type` gives Girard's paradox (Project 4).

# Lean and ZFC

::::class "small"
:::table +colHeaders +rowSeps
*
  * feature
  * ZFC
  * Lean
*
  * basic notion
  * sets and membership `∈`
  * types and terms `:`
*
  * `3 ∈ 7`
  * well-formed; true for von Neumann numerals (`7 = {0,…,6}`)
  * type error
*
  * functions
  * sets of ordered pairs
  * primitive
*
  * equality
  * between any two sets
  * only within a type
*
  * proofs
  * not objects of the theory
  * terms
*
  * computation
  * not built in
  * terms reduce
*
  * type checking
  * does not apply
  * decidable in practice
:::
::::

Werner 1997: ZFC + n inaccessibles and the CIC with n universes plus axioms like Lean's three are equiconsistent. The differences above are in the language, not in the strength. For Lean itself a complete proof is missing (chapter 1.5).

# The ZFC axioms in Lean

::::class "small"
:::table +colHeaders +rowSeps
*
  * ZFC
  * in Lean
  * status
*
  * extensionality: `∀ z, (z ∈ x ↔ z ∈ y) → x = y`
  * {name}`funext`, {name}`propext`, {name}`Set.ext`
  * theorem, axiom, theorem
*
  * empty set: `∃ x, ∀ z, z ∉ x`
  * {name}`Empty`, `(∅ : Set α)`
  * inductive type, definition
*
  * pairing: `∃ p, a ∈ p ∧ b ∈ p`
  * `{a, b}`
  * definition
*
  * union: `∃ u, ∀ z, z ∈ u ↔ ∃ y ∈ x, z ∈ y`
  * `⋃₀`, `α ⊕ β`, `Σ`
  * definition, inductive types
*
  * power set: `∃ P, ∀ z, z ∈ P ↔ z ⊆ x`
  * `Set α := α → Prop`
  * function type
*
  * infinity: `∃ I, ∅ ∈ I ∧ ∀ z ∈ I, z ∪ {z} ∈ I`
  * `ℕ`
  * inductive type
*
  * separation: `∃ s, ∀ z, z ∈ s ↔ z ∈ x ∧ φ z`
  * `{x : α // p x}`, `{x | p x}`
  * definitions
*
  * replacement: `F` definable, then `F '' x` is a set
  * the image `f '' s`
  * definition (strength: universes)
*
  * foundation: each `x ≠ ∅` has `y ∈ x` with `y ∩ x = ∅`
  * none: `x ∈ x` is not well-typed
  * not needed
*
  * choice: `∅ ∉ x`, then `x` has a choice function
  * {name}`Classical.choice`
  * axiom
:::
::::

:::class "key"
Two of the ten remain axioms, the rest are rules, types or definitions.
:::

# Summary: foundations

- Diaconescu: choice gives excluded middle, so {name}`Classical.em` is a theorem.
- The kernel builds in the rules of 1.5, computation and literal arithmetic; `#print axioms` does not show them.
- Proof irrelevance makes Lean incompatible with univalence.
- Well-founded: induction along `r`; classically, minimal elements exist. {name}`Acc` rules out infinite descent; typing rules out `s ∈ s`.
- Of the ten ZFC axioms, two remain axioms; the rest become rules, types and definitions.
