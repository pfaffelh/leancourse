import VersoManual
import Manual.Meta
import Leancourse.Markup
import Mathlib

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open MyDef

set_option pp.rawOnError true

#doc (Manual) "Small reference topics" =>
%%%
htmlSplit := .never
tag := "small-reference-topics"
%%%

A handful of short, self-contained reference topics — consult them as needed rather than reading straight through.

# Different parentheses in `Lean`
%%%
tag := "parenthesis"
%%%

`(...)` groups, as usual. What you have to learn is how `Lean` groups when no parentheses are given. Operators like `∧`, `∨` and `→` are right-associative, so `P ∧ Q ∧ R` means `P ∧ (Q ∧ R)` and `α → β → γ` means `α → (β → γ)`. Arithmetic is left-associative: `a + b + c` means `(a + b) + c`. Function application is left-associative too: `f a b` means `(f a) b`, which is exactly what `f : α → (β → γ)` needs. Brackets are therefore needed when an argument is itself an application: for `f : ℕ → ℝ` and `g : ℝ → ℝ` applied to `n : ℕ` you must write `g (f n)`, because `g` expects an `ℝ` and `f n` supplies it.

Beyond grouping, `Lean` uses four kinds of *binder* brackets in a declaration's signature; they differ in *who supplies the argument, and how*:

:::table (align := left) +header
* + Bracket
  + Kind
  + Who fills it in
* + `(x : α)`
  + explicit
  + you, at every call
* + `{x : α}`
  + implicit
  + Lean, by *unification* (from the other arguments), eagerly
* + `⦃x : α⦄` (or `{{x : α}}`)
  + strict implicit
  + Lean, by unification — but only once a following *explicit* argument is supplied
* + `[C α]`
  + instance-implicit
  + Lean, by *typeclass search* ({ref "typeclasses"}[the typeclass mechanism])
:::

Here is one definition using three of them; `#check @` makes every argument visible:

```lean
def foo {α : Type} [Add α] (x : α) : α := x + x

#check @foo
-- @foo : {α : Type} → [Add α] → α → α
```

`α` sits in `{}` because Lean infers it from the type of the explicit `x`; `Add α` sits in `[]` because it is found by instance search; only `x` must be given at the call. Real Mathlib lemmas read the same way:

```lean
#check @gt_iff_lt
-- @gt_iff_lt : ∀ {α : Type u_1} [inst : LT α] {x y : α}, x > y ↔ y < x
```

Here `{α}`, `[inst : LT α]` and `{x y}` are all supplied automatically, so you write just `gt_iff_lt` (or apply it to concrete `x`, `y`).

## `{}` versus `⦃⦄`: eager vs. strict implicit
%%%
number := false
tag := "strict-implicit"
%%%

Both `{}` and `⦃⦄` are *implicit* — Lean fills them in — but they differ in *when*. A regular implicit `{x}` is solved *eagerly*, the moment the function is mentioned. A strict implicit `⦃x⦄` (also written `{{x}}`) is solved *only when a following explicit argument is actually supplied*; until then the binder stays put.

```lean
def idImp    {α : Type} (x : α) : α := x
def idStrict {{α : Type}} (x : α) : α := x
```

In ordinary use the difference is invisible (`idImp 5` and `idStrict 5` both give `5`). It matters when a function is used *without* its explicit argument — exactly the situation for `⊆`. Mathlib defines `s ⊆ t` as `∀ ⦃a⦄, a ∈ s → a ∈ t` with a *strict* implicit `a`, so that from `h : s ⊆ t` you may apply `h` directly to a membership proof:

```lean
example (s t : Set ℕ) (h : s ⊆ t) (a : ℕ) (ha : a ∈ s) : a ∈ t := h ha
```

Had `a` been an ordinary implicit, mentioning `h` alone would have eagerly forced a metavariable for `a`, making `h ha` more awkward. Strict implicits keep such "apply me later" arguments out of the way until a real argument pins them down.


# Equality
%%%
tag := "equality"
%%%

Due to the multitude of types in Lean, we have to be careful about equality. In Lean, there are three types of equality:

* Syntactic equality: If two terms are letter-for-letter equal, then they are syntactically equal. However, there are a few more situations in which two terms are syntactically equal. Namely, if one term is just an abbreviation for the other (for example, `x = y` is an abbreviation for ` Eq x y`, where `Eq` is a function which takes two terms of the same type, and assigns `True` if they are the same and `False` otherwise), then these both terms are syntactically equal. Also equal are terms in which globally quantified variables have different letters. For example, `∀ x, ∃ y, f x y` and `∀ y, ∃ x, f y x` are syntactically equal.

* Definitional equality: Some terms are equal *by computation* — Lean reduces both to a common form. For example, for `x : ℕ`, `x + 0` reduces to `x`, whereas `0 + x` does not (an asymmetry that comes from how `Nat` addition is defined). This notion, the *reduction rules* that generate it, and the cases where `rfl` gets *stuck*, are developed in full in {ref "reduction-rules"}[the reduction-rules section] of the chapter on the natural numbers.

* Propositional equality: If there is a proof of `x = y`, then `x` and `y` are said to be *propositionally equal*; likewise `P` and `Q` are propositionally equal when you can prove `P ↔ Q`. This is the equality you state and rewrite with in everyday mathematics.

The distinction matters because *tactics differ in which equality they respect* — some see through it, some do not. `rfl`, `exact`, and `apply` accept a term whenever it is merely *definitionally* equal to what is expected (they run the reductions for you), whereas `rw` matches *syntactically* and will not fire unless the subterm literally appears. Many otherwise-puzzling tactic failures come down to exactly this.

Sets and functions carry their own notion of equality: two functions are the same when they return the same value on every argument. This is *extensionality*. (If extensionality applies, then, for example, two sorting algorithms are the same if they always produce the same result).


# Exploring definitions with `#check`, `#print` and `inferInstance`
%%%
tag := "checkprint"
%%%

Lean provides a handful of *commands* that are invaluable for exploring
a library like Mathlib.  They all start with `#` and only print
information — they do not contribute to a proof.

- `#check e` prints the type of the term or expression `e`.  This is
  the fastest way to learn what a lemma says, or what type a definition
  has.
- `#check @lemma` (with a leading `@`) prints the type of the lemma
  *without* hiding implicit and instance arguments.  Use `@` when you
  want to see every argument.
- `#print name` prints the *definition* of the constant `name`.  For a
  typeclass, this shows you the list of fields; for a `def`, the body;
  for a `structure`, the constructor and fields.
- `#eval e` evaluates the term `e` (when it is computable) and prints
  the result.  It works on concrete `ℕ`, `List`, etc., but not on
  abstract propositions.
- `#synth C` runs instance search for the class `C` and prints the
  instance it finds, or `failed to synthesize`
  ({ref "instance-resolution"}[How instance resolution works]).

```lean
#check Nat.add          -- ℕ → ℕ → ℕ
#check @List.map        -- shows all implicit arguments
#eval [1, 2, 3].sum     -- 6
```

The term `inferInstance` asks Lean to *synthesize* an instance of a
stated type — a quick way to ask "does this type have that
structure?".  If no such instance exists the command fails with a
readable error.  See {ref "instance-resolution"}[the Typeclass chapter]
for the details and an example.

Two tactics complement these commands during an interactive proof:

- `exact?` searches Mathlib for a single lemma that closes the current
  goal and prints a `exact <lemma>` line you can copy.
- `apply?` is the same, but it suggests lemmas whose *conclusion*
  matches the goal, leaving side conditions as new subgoals.

Together, `#check`, `#print`, `inferInstance`, `exact?` and `apply?`
are the main tools for navigating an unfamiliar part of Mathlib; for
searching the library by content or name, see
{ref "navigating-mathlib"}[Navigating Mathlib].


# The kernel and the elaborator
%%%
tag := "elaborator"
%%%

The *kernel* checks every term against a small, fixed set of rules; the *elaborator* turns what you write (notation, implicit arguments, instances, coercions, `match`, tactics) into such a term. Only the kernel has to be trusted. Both are described in {ref "kernel-elaborator"}[The kernel and the elaborator] in chapter 1.5, together with the size of the kernel and its reimplementations. The logic the kernel implements, the *Calculus of Inductive Constructions*, is described in {ref "type-rules"}[The rules of Lean's type theory] in chapter 1.5.

# Computable and noncomputable definitions
%%%
tag := "noncomputable"
%%%

Lean evaluates a definition in two ways. The *compiler* translates it into code, and `#eval` runs that code. The *kernel* reduces terms by the rules of {ref "kernel-elaborator"}[chapter 1.5] when it checks `rfl` or `decide`. A definition is `noncomputable` when the compiler produces no code for it. This concerns the compiler only: the kernel checks a `noncomputable` definition like any other, and theorems about it are proved as usual. Lean asks for the keyword when compilation fails, with the error `failed to compile definition, consider marking it as 'noncomputable'`.

```lean
namespace NoncompEx
```

## Choice in the data

`Classical.choose h` returns an element from a proof `h : ∃ x, p x`. It is defined from the axiom `Classical.choice`, which has no code.

```lean +error
def pick₀ (h : ∃ n : ℕ, 5 < n) : ℕ :=
  Classical.choose h
```

With the keyword, the definition is accepted. Lean knows that the result is larger than 5, but not which number it is:

```lean
noncomputable def pick (h : ∃ n : ℕ, 5 < n) : ℕ :=
  Classical.choose h

example : 5 < pick ⟨6, by decide⟩ :=
  Classical.choose_spec _
```

```lean +error
#eval pick ⟨6, by decide⟩
```

`pick ⟨6, by decide⟩ = 6` can be neither proved nor refuted.

## Definitions that use noncomputable ones

A definition that uses a `noncomputable` one in its data is `noncomputable` itself. On `ℝ`, the inverse and the decision whether `x = 0` are of this kind. Both have to decide whether a Cauchy sequence tends to `0`, which no algorithm can do, and Mathlib decides it with `Classical.choice`. Addition is computable.

```lean
def addOne (x : ℝ) : ℝ := x + 1
```

```lean +error
def recip (x : ℝ) : ℝ := x⁻¹
```

```lean
noncomputable def isZero (x : ℝ) : Bool := decide (x = 0)

example : isZero 0 = true := by simp [isZero]
```

`rfl` and `decide` fail: the kernel cannot reduce `Classical.choice` either.

## Choice only in proofs

The compiler erases proofs. A definition whose data are computable stays computable, even if a proof inside it uses `Classical.choice`:

```lean
def two : {n : ℕ // n = 2 ∨ n ≠ 2} := ⟨2, Classical.em _⟩

#eval two.val
#print axioms two
```

`#print axioms` lists `Classical.choice` for `two`, and for `addOne` too. `noncomputable` and "uses choice" are therefore not the same.

## Recursors of your own types

The compiler does not translate the recursor `T.rec` of an inductive type declared in your file ({ref "recursor"}[chapter 1.3]). `Nat.rec` has special support.

```lean
inductive BT where
  | leaf
  | node (l r : BT)
```

```lean +error
def size₀ (t : BT) : ℕ :=
  BT.rec 1 (fun _ _ a b => a + b) t
```

Here no axiom is involved: `#print axioms size₀` reports none. The kernel can reduce `BT.rec`, so `rfl` and `decide` work:

```lean
noncomputable def size (t : BT) : ℕ :=
  BT.rec 1 (fun _ _ a b => a + b) t

example : size (.node .leaf .leaf) = 2 := rfl
```

Two ways out. Pattern matching is compiled directly:

```lean
def sizeM : BT → ℕ
  | .leaf => 1
  | .node l r => sizeM l + sizeM r

#eval sizeM (.node .leaf .leaf)
```

Or Mathlib's command `compile_inductive%` generates code for the recursor:

```lean
inductive BT' where
  | leaf
  | node (l r : BT')

compile_inductive% BT'

def size' (t : BT') : ℕ :=
  BT'.rec 1 (fun _ _ a b => a + b) t

#eval size' (.node .leaf .leaf)
```

## Compiler and kernel are independent

`#eval` needs code from the compiler; `rfl` and `decide` need reduction in the kernel. Each can fail without the other:

```lean
def search (h : ∃ n : ℕ, 5 < n) : ℕ := Nat.find h

#eval search ⟨6, by decide⟩
```

```lean +error
example : search ⟨6, by decide⟩ = 6 := by decide
```

`Nat.find` uses well-founded recursion, which the kernel does not unfold ({ref "wf-recursion"}[chapter 1.3]). A proof works with lemmas:

```lean
example : search ⟨6, by decide⟩ = 6 := by
  rw [search, Nat.find_eq_iff]
  exact ⟨by decide, fun n hn => by omega⟩
```

:::table +header
* + definition
  + `#eval` (compiler)
  + `rfl`, `decide` (kernel)
* + `sizeM`, pattern matching
  + yes
  + yes
* + `size`, `BT.rec`
  + no
  + yes
* + `search`, `Nat.find`
  + yes
  + no
* + `pick`, `Classical.choose`
  + no
  + no
:::

## When the compiler enters proofs: `native_decide`

`decide` proves a proposition `p` with a `Decidable p` instance: the kernel reduces the instance to `isTrue _`. For large computations this is slow or runs out of recursion depth. `native_decide` runs the same decision procedure as compiled code instead. If the result is `true`, it adds an axiom saying so and derives `p` from it.

```lean +error
example : (List.range 10000).sum = 49995000 := by
  decide
```

```lean
theorem bigSum : (List.range 10000).sum = 49995000 := by
  native_decide

#print axioms bigSum
```

The axiom `bigSum._native.native_decide.ax_1_1` states the result of the computation. With it, the proof depends on the compiler, the runtime, and every piece of code attached to a definition by `@[implemented_by]` or `@[extern]`. The kernel never sees the computation.

That code can disagree with the definition the kernel sees. In the following file, tested with Lean v4.34, `implemented_by` gives `g` compiled code that returns `false`, while its definition returns `true`. Lean accepts the file without an error:

```
def fImpl (_ : Nat) : Bool := false
@[implemented_by fImpl] def g (_ : Nat) : Bool := true

theorem g_true  : g 0 = true  := rfl              -- kernel
theorem g_false : g 0 = false := by native_decide -- compiled code
theorem oops : False := by
  have h1 := g_true
  rw [g_false] at h1
  exact Bool.false_ne_true h1

#print axioms oops
-- 'oops' depends on axioms: [g_false._native.native_decide.ax_1_1]
```

`#print axioms` shows where the trust went. A theorem whose axioms are only `propext`, `Quot.sound` and `Classical.choice` has been checked by the kernel; `noncomputable`, `#eval` and the compiler play no role in that check. Mathlib does not allow `native_decide`. Where `decide` is too slow, a tactic that builds a kernel-checked proof is the alternative, for primality `norm_num`:

```lean
example : Nat.Prime 1000003 := by norm_num
```

## What to do

* Choose with an algorithm where there is one: `Nat.find` instead of `Classical.choose` on `ℕ`.
* Use classical reasoning in proofs only: the tactic {ref "classical"}[`classical`] inside `by` does not make a definition noncomputable.
* Write recursive functions with `match`, not with `T.rec`.
* Avoid `native_decide` in proofs.
* Otherwise mark the definition `noncomputable`. For a file with many such definitions, write `noncomputable section` at the top and `end` at the bottom.

```lean
end NoncompEx
```

# Diagnostic Commands
%%%
tag := "diagnostics"
%%%

These commands inspect your work without changing it: they report a
theorem's logical dependencies, suggest where a definition should live,
and run the library's quality checks. The `#`-commands of the Lean
basics chapter (`#check`, `#eval`, `#print`) ask what something *is*;
these are about *engineering* a clean, well-placed, axiom-honest
development.

## `#print axioms` — the axiom footprint
%%%
number := false
tag := "diag-print-axioms"
%%%

`#print axioms name` traces a declaration back to the axioms it
ultimately depends on.  Recall (see {ref "lean-axioms"}[Lean's three
axioms]) that Lean has exactly three: `propext`, `Quot.sound`, and
`Classical.choice`.

```lean
theorem my_classical (p : Prop) : ¬¬p → p :=
  fun h => Classical.byContradiction (fun hn => h hn)

theorem my_constructive (n : ℕ) : n + 0 = n := rfl

#print axioms my_classical
-- 'my_classical' depends on axioms:
--   [propext, Classical.choice, Quot.sound]

#print axioms my_constructive
-- 'my_constructive' does not depend on any axioms
```

The main use is a *constructivity check*: if `Classical.choice` does
not appear, the proof is constructive.  Two caveats are worth
stating:

- It is a *constructivity* detector, not an *excluded-middle*
  detector.  Because the law of excluded middle is a
  {ref "em-derived"}[theorem] derived from `Classical.choice` (and not
  an axiom in its own right), using it leaves no separate token: a
  proof
  that uses `Classical.em` and one that uses `Classical.choice`
  directly are indistinguishable — both simply show
  `Classical.choice`.
- If a proof contains a `sorry` (even indirectly, through a lemma it
  calls), the marker `sorryAx` appears.  This makes `#print axioms` a
  reliable way to detect unfinished proofs hiding in a development.

There is no `#used_axioms` command; `#print axioms` is the tool.

## `#find_home` — where should this live?
%%%
number := false
tag := "diag-find-home"
%%%

`#find_home name` (from the `ImportGraph` library) suggests the files
*highest* in the import hierarchy where a declaration could live,
based on which files its own dependencies come from.  It is the tool
for *upstreaming* a lemma to the right place — e.g. when contributing
to Mathlib.  `#find_home!` additionally refuses to suggest the
current file.

```
-- best used in a file with `import Mathlib`
#find_home my_lemma
-- ⇒ a list of candidate modules where `my_lemma` could go, e.g.
--   [Mathlib.Order.Basic, Mathlib.Data.Nat.Defs]

#find_home! my_lemma   -- same, but never suggests THIS file
```

Two points to keep in mind: it works best with `import Mathlib`, and
it may legitimately return only the current file (if the lemma's
dependencies are spread across incomparable files).  A related
command, `#min_imports`, computes the minimal set of imports a
declaration needs and additionally accounts for notation and tactics.

## `#lint` — the environment linters
%%%
number := false
tag := "diag-lint"
%%%

`#lint` runs Mathlib's *environment linters* over declarations,
flagging quality problems such as undocumented definitions
(`docBlame`), unused arguments (`unusedArguments`), non-confluent simp
lemmas (`simpNF`), and uses of deprecated names.

```
#lint                 -- lint the current file's declarations
#lint in all          -- the whole environment (slow)
#lint only docBlame   -- run a single named linter
#lint+ in Batteries   -- verbose: report each linter's result
#list_linters         -- print every available linter
```

You can also append `*` to skip slow tests (`#lint*`), `-` for a
silent run that fails on any problem (handy in CI), or extra linter
names to add to the default set.

These are *not* the same as the build-time linters that produce the
warnings you see when this manual compiles (the `*`-emphasis and
60-column warnings): those check the Verso *markup source*, whereas
`#lint` checks the *Lean environment*.


# Keyword Reference
%%%
tag := "keyword-reference"
%%%

This appendix collects Lean's keywords in one place, grouped by role,
with a one-line meaning and a minimal example for each.  It is meant
as a lookup table, not a tutorial — the relevant chapters explain the
constructs in context.

Two things are *not* keywords and are listed elsewhere:

- Commands beginning with `#` (`#check`, `#eval`, `#print`, ...) are
  *commands*, covered in the Lean basics chapter and the "Getting
  help" section.
- Symbols such as `∀`, `∃`, `λ`, `→`, `↔`, `∧`, `∨` are *notation*,
  not keywords.

## Declarations
%%%
number := false
tag := "kw-declarations"
%%%

:::table +header
* + Keyword
  + Meaning
  + Example
* + `def`
  + Define a function or value.
  + `def double (n : ℕ) := 2 * n`
* + `theorem`
  + Declare a proof of a proposition.
  + `theorem t : 1 + 1 = 2 := rfl`
* + `lemma`
  + Synonym for `theorem` (added by Mathlib).
  + `lemma l : True := trivial`
* + `example`
  + Anonymous declaration; checked but not named.
  + `example : 2 = 2 := rfl`
* + `abbrev`
  + Reducible abbreviation (unfolds eagerly).
  + `abbrev NatAlias := ℕ`
* + `instance`
  + Register a typeclass instance.
  + `instance : Inhabited ℕ := ⟨0⟩`
* + `class`
  + Declare a typeclass.
  + `class Foo (α : Type) where x : α`
* + `structure`
  + Declare a record type with named fields.
  + `structure Pt where x : ℕ; y : ℕ`
* + `inductive`
  + Declare an inductive type by its constructors.
  + `inductive Dir | up | down`
* + `axiom`
  + Postulate a constant without proof.
  + `axiom myAx : ∃ n : ℕ, n > 0`
* + `opaque`
  + Declare an irreducible constant.
  + `opaque secret : ℕ`
:::

## Modifiers
%%%
number := false
tag := "kw-modifiers"
%%%

These precede or annotate a declaration.

:::table +header
* + Keyword
  + Meaning
  + Example
* + `noncomputable`
  + Declaration has no executable code.
  + `noncomputable def r := Real.pi`
* + `partial`
  + Allow non-terminating recursion.
  + `partial def loop (n : ℕ) := loop (n+1)`
* + `unsafe`
  + Bypass termination and typing checks.
  + `unsafe def f := f`
* + `private`
  + Restrict visibility to the current file.
  + `private def helper := 0`
* + `protected`
  + Require the full name even after `open`.
  + `protected def Foo.bar := 0`
* + `mutual`
  + Block of mutually recursive declarations.
  + `mutual def a := b; def b := a end`
* + `deriving`
  + Auto-derive instances for a type.
  + `inductive C | x deriving Repr`
* + `extends`
  + Build a structure on top of others.
  + `structure G extends Mul, One`
:::

## Terms and expressions
%%%
number := false
tag := "kw-terms"
%%%

:::table +header
* + Keyword
  + Meaning
  + Example
* + `fun`
  + Anonymous function (lambda).
  + `fun x => x + 1`
* + `let`
  + Local definition inside a term.
  + `let y := 2; y + y`
* + `have`
  + Introduce an intermediate fact or value.
  + `have h : 0 ≤ 1 := by norm_num`
* + `show`
  + Restate the expected type / current goal.
  + `show 2 = 2; rfl`
* + `from`
  + Supply a term for a stated goal.
  + `show True from trivial`
* + `match` / `with`
  + Pattern matching on a value.
  + `match n with | 0 => 1 | _ => 0`
* + `if` / `then` / `else`
  + Conditional expression.
  + `if n = 0 then 1 else n`
* + `by`
  + Enter tactic mode to build a proof.
  + `by simp`
* + `do`
  + Sequence actions in a monad.
  + `do let x ← act; pure x`
* + `return`
  + Yield a value inside a `do` block.
  + `do return 0`
* + `calc`
  + Calculational (chained) proof.
  + `calc a = b := h1 _ = c := h2`
:::

## Organizing code
%%%
number := false
tag := "kw-organizing"
%%%

:::table +header
* + Keyword
  + Meaning
  + Example
* + `variable`
  + Declare reusable binders for later decls.
  + `variable (n : ℕ)`
* + `universe`
  + Declare universe variables.
  + `universe u`
* + `namespace` / `end`
  + Scope names under a common prefix.
  + `namespace Foo ... end Foo`
* + `section` / `end`
  + Group declarations, variables, and options.
  + `section ... end`
* + `open`
  + Bring names from a namespace into scope.
  + `open Nat`
* + `import`
  + Load another module (top of file only).
  + `import Mathlib`
* + `in`
  + Limit `open`/`variable`/`set_option` to one decl.
  + `open Nat in #check succ`
* + `where`
  + Auxiliary definitions or fields after a decl.
  + `def f := g where g := 0`
* + `set_option`
  + Set an elaborator or pretty-printer option.
  + `set_option pp.all true`
* + `attribute`
  + Add or remove attributes after the fact.
  + `attribute [simp] myLemma`
:::

Most of these appear throughout the notes; see the Lean basics and
type-theory chapters for the constructs in their natural setting.

