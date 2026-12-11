# Lean-Seminar, Sommersemester 2027

Im Anschluss an die Vorlesung *Interactive Theorem Proving using Lean*
(WS 2026/27). Hier werden Themen gesammelt.

Pro Thema: worum es geht, was man aus der Vorlesung voraussetzt,
Quellen. Die Stichworte sind Anhaltspunkte und vor dem Vortrag zu
prüfen.

## Themen

### `grind` und wie es funktioniert

- *Worum es geht:* `grind` ist Leans allgemeine Automatisierung. Wie
  arbeitet die Taktik intern, wofür ist sie gut, und wo scheitert
  sie?
- *Stichworte:*
  - Beweis durch Widerspruch: die Negation des Ziels wird angenommen;
  - Kongruenzabschluss auf einem E-Graphen;
  - E-Matching: Instanziieren von Lemmas mit `@[grind]`-Attribut;
  - Fallunterscheidungen;
  - Hilfslöser, etwa für lineare Arithmetik und kommutative Ringe;
  - am Ende ein Beweisterm, den der Kern prüft.
- *Bezug zur Vorlesung:* `grind` löst alle beweisbaren Aussagen von
  Blatt 01 (gemessen, siehe `CLAUDE.md`, Eintrag 2026-10-10). Auf
  `L-g` wird es als *finishing tactic* eingeführt. `grind` benutzt
  `Classical.choice` auch dort, wo die Aussage konstruktiv ist, etwa
  bei `P → ¬¬P`.
- *Voraussetzungen:* Kapitel 1 der Vorlesung und die Blätter `L-a`
  bis `L-g`.
- *Quellen:*
  - das Kapitel zu `grind` im Lean Reference Manual;
  - Anhang des Skripts, Seite `grind`
    (`Leancourse/Coursenotes/4-Appendix/Tactics/Grind.lean`).

### Funktoren und Monaden

- *Worum es geht:* Klassen über Typkonstruktoren statt über Typen.
  `Functor` und `Monad` in Lean, ihre Gesetze, und wo dieselbe
  Struktur in der Mathematik auftritt.
- *Stichworte:*
  - `class Functor` mit `map` und der Voreinstellung
    `mapConst := map ∘ Function.const β` (überschrieben z.B. in
    `ReaderT` und `WittVector`); `<$>`; eine Instanz von Hand;
  - `LawfulFunctor` (`map_const`, `id_map`, `comp_map`); eine gültige
    Instanz, die `id_map` verletzt (`List` mit `reverse`);
  - `Bind`, `Applicative`, `Monad`: welche Felder Voreinstellungen
    haben (nur `pure` und `bind` nicht), `map` aus `bind`;
  - `Option` für Rechnungen, die scheitern können, `List` für mehrere
    Ergebnisse; die `do`-Notation als Kette von `>>=`;
  - die Monadengesetze und `LawfulMonad`; Monaden in der
    Kategorientheorie (`η = pure`, `μ = join`);
  - in der Mathematik: `Set` (Bild, Vereinigung; `Functor Set` global,
    `Set.monad` nur lokal), `Finset` (braucht `DecidableEq`), `Filter`
    (`Filter.monad` ist keine Instanz), `PMF` (globale Monade).
- *Bezug zur Vorlesung:* stand bis November 2026 in Kapitel 1.7 und
  auf Blatt `1.7-a`; gestrichen, weil die Mathematik nur `map` und
  `bind` auf konkreten Typen braucht. Der alte Text liegt in der
  Git-Historie (`Leancourse/Coursenotes/1-Lean/7-FunctorsMonads.lean`,
  `Slides/1-7-FunctorsMonads.lean`,
  `Leancourse/Exercises/1-Lean/7-a-Monads.lean`, Stand vor dem
  27.11.2026).
- *Voraussetzungen:* Typklassen (Kapitel 1.6), Mengen und Filter
  (2.2, 2.6).
- *Quellen:*
  - *Functional Programming in Lean*, Kapitel zu Funktoren,
    Applicatives und Monaden;
  - Lean-Quelltext `Init/Prelude.lean` und `Init/Control/Lawful`;
  - Mathlib: `Mathlib/Data/Set/Functor.lean`,
    `Mathlib/Order/Filter/Map.lean`,
    `Mathlib/Probability/ProbabilityMassFunction/Monad.lean`.

### Metaprogrammierung: eigene Taktiken

- *Worum es geht:* Taktiken sind Lean-Programme. Wie schreibt man
  eigene, von der Makro-Ebene bis zu Programmen, die das Ziel lesen?
- *Stichworte:*
  - drei Ebenen: `notation` (ein Muster → Term), `syntax` +
    `macro_rules` (Syntax → Syntax, mit Fällen und Rekursion), `elab`
    mit Programmen in `TacticM`/`TermElabM`/`MetaM` (sehen Typen,
    Ziel, lokalen Kontext);
  - Makro-Taktiken: `trivial` in `Init/Tactics.lean` ist `syntax
    "trivial" : tactic` plus je eine `macro_rules` pro Fall; Lean
    probiert sie, neueste zuerst; eine `macro_rules` mit zwei gleichen
    Mustern ergibt "redundant alternative";
  - `Expr`, `MVarId` (das Ziel ist eine Metavariable), `isDefEq`,
    `LocalContext`, `withMainContext`, `getMainGoal`,
    `replaceMainGoal`;
  - eine einfache Taktik von Hand (geprüft, v4.34):

    ```lean
    import Lean
    open Lean Elab Tactic Meta

    elab "my_assumption" : tactic => withMainContext do
      let goal ← getMainGoal
      let target ← goal.getType
      for decl in ← getLCtx do
        if decl.isImplementationDetail then continue
        if ← isDefEq decl.type target then
          goal.assign decl.toExpr
          replaceMainGoal []
          return
      throwError "my_assumption: no hypothesis has type {target}"

    example (P Q : Prop) (hp : P) (hq : Q) : Q := by my_assumption
    -- bis auf Definitionsgleichheit: `n + 0 = 3` passt zu `n = 3`
    example (n : Nat) (h : n + 0 = 3) : n = 3 := by my_assumption
    ```

    Ausbaustufen: auch `h : ¬P` und `P` im Kontext erkennen
    (`contradiction`), Konjunktionen im Kontext zerlegen, eine
    Taktik, die Hypothesen `a = b` von selbst zum Umschreiben benutzt;
  - `binop%` hinter `+` als Beispiel eines Elaborators (Casts nach
    Typen einsetzen);
  - warum das sicher ist: Taktiken laufen vor dem Kern, der nur den
    fertigen Term prüft. Eine fehlerhafte Taktik kann scheitern, aber
    nichts Falsches beweisen.
- *Bezug zur Vorlesung:* Kapitel 1.8 (Deck: Folien *How `trivial`
  could be built* und *Metaprogramming*), Kapitel 1.5 (*The kernel and
  the elaborator*).
- *Voraussetzungen:* Kapitel 1 der Vorlesung, `do`-Notation (wird im
  Vortrag kurz erklärt).
- *Quellen:*
  - *Metaprogramming in Lean 4*,
    <https://leanprover-community.github.io/lean4-metaprogramming-book/>;
  - Lean-Quelltext `Init/Tactics.lean` (`trivial`),
    `Lean/Elab/Tactic/` (eingebaute Taktiken);
  - Mathlib: `Mathlib/Tactic/` für mittelgroße Beispiele.
