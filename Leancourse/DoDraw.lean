import Mathlib

/-!
# `do_draw`: `do`-notation for `Measure`

`Measure α` needs a σ-algebra `[MeasurableSpace α]`, so `Measure` is not
a function `Type → Type` and cannot be a `Monad`; the ordinary `do` is not
available. Lean's `do` elaborator takes its operations as a parameter
(`Lean.Elab.Do.elabDoWith` with `DoOps`), and `do_draw` uses it with

* `let x ← P; k x` elaborated to `P.bind (fun x => k x)`,
* `return e` elaborated to `dirac e`.

A last line `let y ← Q; dirac y`, which the elaborator adds when the
block ends in a measure, is read as `Q`. This is the notation of the
Probability Game (`do_draw`) and of the journal (`do_rand`,
`Journal/Notes/RandDoUnbundled.lean`), used in chapter 2.8.
-/

section DoDrawNotation

open Lean Lean.Parser Lean.Meta Lean.Elab Lean.Elab.Do Lean.Elab.Term

/-- The operations of `do_draw`: `pure := Measure.dirac`,
`bind := Measure.bind`. -/
def MeasureTheory.Measure.drawOps : DoOps := { DoOps.default with
  mkPureApp _ e := do
    let eStx ← Term.exprToSyntax e
    Term.elabTermEnsuringType (← `(MeasureTheory.Measure.dirac $eStx)) none
  mkBindApp _ _ e k := do
    let eStx ← Term.exprToSyntax e
    let kStx ← Term.exprToSyntax k
    Term.elabTermEnsuringType (← `(MeasureTheory.Measure.bind $eStx $kStx)) none
  isPureApp? e :=
    if e.isAppOfArity ``MeasureTheory.Measure.dirac 3 then some e.appArg! else none
  splitMonadApp? type := do
    let type ← whnfR type.consumeMData
    unless type.isAppOfArity ``MeasureTheory.Measure 2 do return none
    let resultType := type.getAppArgs[0]!
    let u ← getDecLevel resultType
    return some ({ m := type.getAppFn, u := u.normalize, v := u.normalize }, resultType)
  mkMonadApp α := do
    let m ← Term.exprToSyntax (← read).monadInfo.m
    Term.elabTermEnsuringType (← `($m $(← Term.exprToSyntax α))) none }

/-- `do_draw` is `do`-notation for `Measure`: `let x ← P` is
`P.bind`, `return e` is `dirac e`. -/
syntax (name := doDraw) "do_draw " doSeq : term

@[term_elab doDraw] def elabDoDraw : Term.TermElab := fun stx et? => do
  let `(do_draw $doSeq) := stx | throwUnsupportedSyntax
  let e ← instantiateMVars (← elabDoWith MeasureTheory.Measure.drawOps doSeq et?)
  -- `let y ← Q; dirac y` at the end is `Q`
  return e.replace fun t =>
    if t.isAppOfArity ``MeasureTheory.Measure.bind 6 then
      match t.appArg! with
      | .lam _ _ b _ =>
        if b.isAppOfArity ``MeasureTheory.Measure.dirac 3 && b.appArg! == .bvar 0 then
          some t.appFn!.appArg!
        else none
      | _ => none
    else none

end DoDrawNotation
