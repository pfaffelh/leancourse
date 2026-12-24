import VersoSlides

/-!
# Live code on the slides

A block ```` ```live ```` is a block ```` ```lean ```` (same options: `-show`, `-panel`, `-stretch`,
`-keep`, …): Verso elaborates and highlights it when the deck is built, and a build error stays a
build error. In addition the rendered code carries its source (`data-src`) and the `open`,
`namespace` and `set_option` lines of the deck's header (`data-pre`), as attributes. A hidden block
(`live -show`) becomes an empty `<div class="live live-hidden">` with the same attributes.

`static/live.js` (with `static/live.css`, linked from every deck by `SlidesMain.lean`) puts the
blocks of a deck together into one file, `import Mathlib` + header + blocks, sends it to the Lean server of the course (the bridge
on lean.mathematik.uni-freiburg.de) and shows Lean's answer in a panel on the right: the goals at the
cursor and the messages of the block. A click into a block makes it an editor. Without the server the
deck is what it was, a deck with code that Verso checked.
-/

open Lean Elab
open Verso Doc Elab
open Verso.Genre.Manual.InlineLean (LeanBlockConfig)
open SubVerso.Highlighting (Highlighted)

namespace VersoLive

/-- The options of ```` ```lean ```` on slides (`VersoSlides`' own structure is private). -/
structure LiveConfig extends LeanBlockConfig where
  panel : Bool
  stretch : Bool

open Verso ArgParse in
instance : FromArgs LiveConfig DocElabM where
  fromArgs := LiveConfig.mk <$> fromArgs <*> VersoSlides.panelFlag <*> .flag `stretch true

/-- The lines of the deck's header (before `#doc`) that a block's code depends on: `open`,
`namespace`, `section`, `variable`, `universe`, `set_option`; not the imports and not what concerns
Verso itself. -/
def deckHeader : DocElabM String := do
  let lines := ((← getFileMap).source.splitOn "\n").takeWhile (fun l => !l.startsWith "#doc")
  let keep (l : String) : Bool :=
    ["open ", "namespace ", "section", "noncomputable section", "variable ", "universe ", "set_option "].any
      (l.startsWith ·) && (l.splitOn "Verso").length == 1
  -- (not the lines inside a comment `/- … -/`: "section by section" in a deck's description)
  let (out, _) := lines.foldl (init := (#[], false)) fun (out, inComment) l =>
    let opens := l.startsWith "/-"
    let closes := (l.splitOn "-/").length > 1
    if inComment || opens then (out, !closes)
    else (if keep l then out.push l else out, false)
  return "\n".intercalate out.toList

/-- The block as `VersoSlides` renders it, with the source as attributes (see the module doc). -/
def liveBlock (src pre : String) (panel stretch shouldShow : Bool) (hls : Highlighted)
    (str : StrLit) : DocElabM Term := do
  let attrs : Array (String × String) :=
    #[("class", if shouldShow then "live" else "live live-hidden"), ("data-src", src), ("data-pre", pre)]
  if !shouldShow then
    return ← ``(Verso.Doc.Block.other (VersoSlides.BlockExt.wrap $(quote attrs)) #[])
  -- (as in `VersoSlides`: de-indented by the column of the fence)
  let col? := (← getRef).getPos? |>.map (← getFileMap).utf8PosToLspPos |>.map (·.character)
  let hls := match col? with
    | .none => hls
    | .some col => hls.deIndent col
  match VersoSlides.fragmentize hls.trim with
  | .ok sc =>
    let exported := VersoSlides.scToExport sc
    -- (`attr` puts the attributes on the code box itself: a `<div>` around it would end
    -- reveal.js's `r-stretch`, which works only for a direct child of the slide)
    ``(Verso.Doc.Block.other (VersoSlides.BlockExt.attr $(quote attrs))
        #[Verso.Doc.Block.other (VersoSlides.BlockExt.slideCode $(quote exported) $(quote panel) $(quote stretch))
            #[Verso.Doc.Block.code $(quote str.getString)]])
  | .error msg =>
    throwErrorAt str.raw msg

/-- Lean code that the audience can change during the lecture: see the module doc. -/
@[code_block]
def live : CodeBlockExpanderOf LiveConfig
  | config, str => do
    let pre ← deckHeader
    VersoSlides.elabCommandsWithFormat config.toLeanBlockConfig str
      (liveBlock str.getString pre config.panel config.stretch)

end VersoLive
