import VersoSlides
import Slides.«0-Introduction»
import Slides.«1-1-Nat»
import Slides.«1-2-FunctionsInductiveStructures»
import Slides.«1-3-PatternMatchingRecursion»
import Slides.«1-4-PairsSubtypesQuotients»
import Slides.«1-5-Rules»
import Slides.«1-6-Typeclasses»
import Slides.«1-7-CoercionsHierarchies»
import Slides.«1-8-Notation»
import Slides.«2-1-NumbersFoundations»
import Slides.«2-3-SetsAndTypes»
import Slides.«2-4-OrdersLattices»
import Slides.«2-5-Algebra»
import Slides.«2-6-Filters»
import Slides.«2-7-Probability»

open VersoSlides

/--
Styling for the back-link that every deck carries in its upper right
corner.  The link sits on `body`, outside `.reveal`, so `reveal.js`
neither scales it with the slide nor moves it between slides; it is
faint until hovered and is dropped from the PDF export.  Inline code
in running text gets a smaller size and narrower spaces: at the size
of the text a monospace font looks larger than the text, and its
spaces leave wide gaps around `:`.
-/
def backLinkCss : String := "
.course-back {
  position: fixed;
  top: 0.8rem;
  right: 1.1rem;
  z-index: 40;
  display: inline-flex;
  align-items: center;
  gap: 0.35em;
  padding: 0.25em 0.7em;
  border: 1px solid #34499a;
  border-radius: 999px;
  background: rgba(255, 255, 255, 0.9);
  color: #34499a;
  font-family: inherit;
  font-size: 0.75rem;
  line-height: 1.5;
  text-decoration: none;
  opacity: 0.45;
  transition: opacity 0.15s ease;
}
.course-back:hover, .course-back:focus {
  opacity: 1;
}
@media print {
  .course-back { display: none; }
}
.reveal section p code:not(.block),
.reveal section td code:not(.block) {
  font-size: 0.85em;
  word-spacing: -0.25em;
}
.reveal code.math {
  word-spacing: normal !important;
}
"

/--
Adds the back-link to the page.  The target is relative: a deck is
written to `<site>/slides/<deck>/`, so two levels up is the site root
and `Organization` is the chapter listing the decks.  Building the
decks on their own (`lake exe slides`) puts them outside the manual,
and the link then has nothing to point at.
-/
def backLinkJs : String := "
document.addEventListener('DOMContentLoaded', function () {
  var a = document.createElement('a');
  a.className = 'course-back';
  a.href = '../../Organization/';
  a.title = 'Back to the course notes';
  a.textContent = '\\u2190 Course notes';
  document.body.appendChild(a);
});
"

/--
Diagnosis for browsers we cannot test (iOS): with `?debug=1` in the address, a box at the top
lists the browser, whether KaTeX and Reveal loaded, how many formulas are rendered, and every
script error and failed download. ES5 only, and first in the `head`, so that it sees the errors
of all later scripts. Without `?debug=1` it does nothing.
-/
def debugJs : String := "
(function () {
  if (!/[?&]debug=1/.test(location.search)) return;
  var log = [];
  window.addEventListener('error', function (e) {
    var t = e.target;
    if (t && t !== window && (t.src || t.href)) log.push('load failed: ' + (t.src || t.href));
    else log.push('error: ' + e.message + ' @ ' + (e.filename || '') + ':' + e.lineno + ':' + e.colno);
  }, true);
  window.addEventListener('unhandledrejection', function (e) {
    log.push('rejection: ' + ((e.reason && e.reason.message) || e.reason));
  });
  window.addEventListener('load', function () {
    setTimeout(function () {
      var d = document.createElement('pre');
      d.style.cssText = 'position:fixed;left:0;top:0;right:0;z-index:99999;background:#fff;color:#000;' +
        'font:12px monospace;white-space:pre-wrap;max-height:60vh;overflow:auto;' +
        'border-bottom:2px solid red;padding:6px;margin:0';
      var all = document.querySelectorAll('code.math').length;
      var done = document.querySelectorAll('code.math .katex').length;
      d.textContent = ['UA: ' + navigator.userAgent, 'katex: ' + typeof window.katex,
        'Reveal: ' + typeof window.Reveal, 'math rendered: ' + done + ' / ' + all,
        'live panel: ' + !!document.querySelector('.live-panel')]
        .concat(log.length ? log : ['no errors']).join('\\n');
      document.body.appendChild(d);
    }, 1500);
  });
})();
"

open Verso.Output.Html in
/-- Tab icon, back-link and live Lean, added to the `head` of every deck. -/
def deckHead : Array Verso.Output.Html := #[
  {{ <script>{{Verso.Output.Html.text false debugJs}}</script> }},
  {{ <link rel="icon" type="image/svg+xml" href="../../static/favicon.svg" /> }},
  {{ <link rel="icon" type="image/png" sizes="32x32" href="../../static/favicon-32.png" /> }},
  {{ <style>{{Verso.Output.Html.text false backLinkCss}}</style> }},
  {{ <script>{{Verso.Output.Html.text false backLinkJs}}</script> }},
  -- (live Lean for the blocks ```` ```live ```` of `Slides/Live.lean`: the panel on the right and the
  -- editors; files of the site, so that a change needs no build; nothing happens in a deck without them)
  {{ <link rel="stylesheet" href="../../static/live.css" /> }},
  {{ <script src="../../static/live.js"></script> }}
]

def deckConfig (dir : String) : Config := {
  outputDir := dir
  theme := "white"
  slideNumber := true
  transition := "slide"
  extraHead := deckHead }

/--
Generates the slide decks.  The argument is the *base* directory; each
deck is written to a subdirectory of it named after the deck, so that
adding a deck needs no change to the deploy workflow.  The base
defaults to `_slides`; the workflow passes `_out/html-multi/slides`
so the decks end up next to the rendered manual.
-/
def main (args : List String) : IO UInt32 := do
  let base := args.head?.getD "_slides"
  let decks : List (String × (String → IO UInt32)) :=
    [ ("0-introduction",      fun d => slidesMain (config := deckConfig d) (doc := %doc Slides.«0-Introduction»)),
      ("1-1-nat",             fun d => slidesMain (config := deckConfig d) (doc := %doc Slides.«1-1-Nat»)),
      ("1-2-functions-inductive-structures", fun d => slidesMain (config := deckConfig d) (doc := %doc Slides.«1-2-FunctionsInductiveStructures»)),
      ("1-3-pattern-matching-recursion", fun d => slidesMain (config := deckConfig d) (doc := %doc Slides.«1-3-PatternMatchingRecursion»)),
      ("1-4-pairs-subtypes-quotients", fun d => slidesMain (config := deckConfig d) (doc := %doc Slides.«1-4-PairsSubtypesQuotients»)),
      ("1-5-rules",           fun d => slidesMain (config := deckConfig d) (doc := %doc Slides.«1-5-Rules»)),
      ("1-6-typeclasses",     fun d => slidesMain (config := deckConfig d) (doc := %doc Slides.«1-6-Typeclasses»)),
      ("1-7-coercions-hierarchies", fun d => slidesMain (config := deckConfig d) (doc := %doc Slides.«1-7-CoercionsHierarchies»)),
      ("1-8-notation",        fun d => slidesMain (config := deckConfig d) (doc := %doc Slides.«1-8-Notation»)),
      ("2-1-numbers-foundations", fun d => slidesMain (config := deckConfig d) (doc := %doc Slides.«2-1-NumbersFoundations»)),
      ("2-3-sets-and-types",  fun d => slidesMain (config := deckConfig d) (doc := %doc Slides.«2-3-SetsAndTypes»)),
      ("2-4-orders-lattices", fun d => slidesMain (config := deckConfig d) (doc := %doc Slides.«2-4-OrdersLattices»)),
      ("2-5-algebra",         fun d => slidesMain (config := deckConfig d) (doc := %doc Slides.«2-5-Algebra»)),
      ("2-6-filters",         fun d => slidesMain (config := deckConfig d) (doc := %doc Slides.«2-6-Filters»)),
      ("2-7-probability",     fun d => slidesMain (config := deckConfig d) (doc := %doc Slides.«2-7-Probability»)) ]
  let mut code : UInt32 := 0
  for (name, run) in decks do
    IO.println s!"slides: {name}"
    let c ← run s!"{base}/{name}"
    if c != 0 then code := c
  return code
