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
  (2.3, 2.6).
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

## Themen aus der Wahrscheinlichkeitstheorie

Gewonnen aus zwei Abgleichen mit Mathlib (v4.34, Stand 13.12.2026):

- [seminar/kallenberg-mathlib.md](seminar/kallenberg-mathlib.md):
  Kallenberg, *Foundations of Modern Probability*, 3. Aufl. 2021,
  alle 35 Kapitel, 338 Resultate (145 ✓, 33 ◐, 160 ✗);
- [seminar/verteilungen-mathlib.md](seminar/verteilungen-mathlib.md):
  Forbes, Evans, Hastings, Peacock, *Statistical Distributions*,
  4. Aufl. 2011, 38 Verteilungen (12 definiert, 2 indirekt, 24 fehlen).

Dazu [Statlib](https://github.com/stat-lib/statlib), die Lean-Bibliothek für
mathematische Statistik (CMU/ICARM, kein `sorry`): Divergenzen, Testtheorie,
Bayes-Risiko, e-Werte. Was dort schon steht, ist unten als (b) geführt.

Dort stehen zu jedem Thema die Mathlib-Grundlagen mit Namen und Dateien.
Art (a): eine Lücke in Mathlib füllen; (b): einen vorhandenen
Mathlib-Beweis durcharbeiten und vorstellen. Schwierigkeit geschätzt für
rund 40 Stunden Vorbereitung. K = Kapitel bei Kallenberg, F = Forbes.

### Verteilungen

| Thema | Art | Schwierigkeit | Quelle |
|---|---|---|---|
| Momente der Standardverteilungen (die Binomial-Varianz fehlt, obwohl der Docstring von `Binomial.lean` sie verspricht) | a | leicht | F |
| Gedächtnislosigkeit von Exponential- und geometrischer Verteilung, und dass sie sie charakterisiert | a | leicht bis mittel | F |
| Fehlende diskrete Verteilungen: negativ binomial, hypergeometrisch, Multinomial; `Bin(n₁,p) ∗ Bin(n₂,p)` | a | leicht bis mittel | F |
| Gamma-Familie: `Γ(a,r) ∗ Γ(b,r) = Γ(a+b,r)`, Erlang, χ² | a | mittel | F |
| Cauchy, Rayleigh und Box–Muller über Polarkoordinaten | a | mittel | F |
| Exponentialfamilien als gekippte Maße; Erwartung und Varianz aus der `cgf` | a | mittel | F |
| Multivariate Normalverteilung: lineare Bilder, Dichte, Cochran | a | mittel bis schwer | F, K6 |
| χ², t und F: Dichten von Bildern und Quotienten | a | schwer | F |
| Ordnungsstatistiken und Beta (Minimum und Maximum allein: leicht) | a | schwer | F |
| Quantilfunktion und stochastische Ordnung `≤st` über Galois-Verbindungen (siehe unten) | a | leicht bis mittel | Shaked–Shanthikumar 1.A |

*Quantile und `≤st`* (notiert 25.12.2026). In Mathlib gibt es weder
Quantilfunktionen noch die stochastische Ordnung; gesucht in allen
lokalen Mathlib-Ständen bis 16.11.2026. Plan:

1. Quantilfunktion `q u = sInf {t | u ≤ F t}` zu einer `StieltjesFunction`
   bzw. zu `ProbabilityTheory.cdf μ`; Galois-Verbindung
   `q u ≤ t ↔ u ≤ F t` für `u ∈ (0,1)` (braucht Rechtsstetigkeit).
2. Allgemeines Lemma: für Galois-Verbindungen `(l₁, u₁)`, `(l₂, u₂)` gilt
   `l₁ ≤ l₂ ↔ u₂ ≤ u₁`. Fehlt in Mathlib, Beweis zwei Zeilen je
   Richtung über `le_u_l`/`l_u_le` (in Lean geprüft); Kandidat für einen
   kleinen Mathlib-PR nach `Order/GaloisConnection`.

   ```lean
   example {α β : Type*} [Preorder α] [Preorder β]
       {l₁ l₂ : α → β} {u₁ u₂ : β → α}
       (g₁ : GaloisConnection l₁ u₁) (g₂ : GaloisConnection l₂ u₂) :
       l₁ ≤ l₂ ↔ u₂ ≤ u₁ := by
     constructor
     · intro h b
       rw [← g₁]
       exact le_trans (h _) (g₂.l_u_le b)
     · intro h a
       rw [g₁]
       exact le_trans (g₂.le_u_l a) (h _)
   ```
3. Definition `μ ≤st ν :↔ ∀ t, cdf ν t ≤ cdf μ t`; mit 1 und 2 äquivalent
   zu `q_μ ≤ q_ν`. Partielle Ordnung auf Wahrscheinlichkeitsmaßen auf ℝ.
4. Kopplung: `q_μ(U) ≤ q_ν(U)` punktweise für `U` gleichverteilt auf
   `(0,1)`, und `q_μ(U)` hat Verteilung `μ`. Daraus
   `∫ φ dμ ≤ ∫ φ dν` für monotones, integrierbares `φ` (und umgekehrt).

Anschluss an den Kurs: Kapitel 2.4, *Galois connections*.

### Grenzwertsätze

| Thema | Art | Schwierigkeit | Quelle |
|---|---|---|---|
| Mehrdimensionaler ZGS aus dem eindimensionalen und Cramér–Wold | a | leicht bis mittel | K6 |
| Poisson-Konvergenz für Dreiecksschemata als Verteilungskonvergenz; de Moivre–Laplace | a | mittel | K6, F |
| Verteilungskonvergenz auf ℝ ⇔ Konvergenz der Verteilungsfunktionen an Stetigkeitsstellen | a | mittel | K5 |
| Skorohod-Darstellung auf ℝ über die Quantiltransformation (die Quantilfunktion fehlt in Mathlib) | a | mittel | K23 |
| Glivenko–Cantelli | a | mittel | K5 |
| Kolmogorovs Konvergenzkriterium und der Drei-Reihen-Satz (hinreichende Richtung) | a | mittel | K5 |
| Unbegrenzt teilbare Verteilungen, zusammengesetzte Poisson-Verteilung | a | leicht bis mittel | K7, K16 |
| Lindeberg–Feller (realistisch: Lyapunov) | a | schwer | K6 |
| Etemadis Beweis des starken Gesetzes in `StrongLaw.lean` | b | mittel | K5 |
| Der Beweis des ZGS: Taylor-Entwicklung, Straffheit, Prokhorov | b | mittel | K6, K23 |

### Martingale, Markov-Ketten, Prozesse

| Thema | Art | Schwierigkeit | Quelle |
|---|---|---|---|
| Ruin des Spielers per Optional Stopping | a | leicht bis mittel | K9, K12 |
| Wald-Identität: der Beweis in Statlib (`Testing/Sequential/Wald.lean`) | b | leicht bis mittel | K12 |
| Doobs Lᵖ-Ungleichung aus `maximal_ineq` (im BM-Projekt noch mit `sorry`) | a | mittel | K9 |
| Rückwärtsmartingale: Konvergenz f.s. und in L¹ | a | mittel | K9 |
| Markov-Ketten aus Ionescu-Tulcea; Ehrenfest-Kette | a | mittel | K11 |
| Konvergenz endlicher Ketten gegen die stationäre Verteilung (Doeblin oder Kopplung) | a | mittel | K11, K26 |
| Markov-Halbgruppen in stetiger Zeit als Monoidhomomorphismus `Multiplicative ℝ≥0 →* Kernel α α` (das Monoid `Kernel α α` mit `∘ₖ` und `Kernel.id` und Chapman–Kolmogorov für `κ ^ n` sind da); Beispiele: endlicher Zustandsraum mit `exp (t • Q)`, Poisson-Prozess; Vorbild `Real.expMonoidHom` | a | mittel | K13, K17 |
| C₀-Halbgruppen und Generator (Definitionen; uniform stetig = `exp (t • A)` mit beschränktem `A`) | a | mittel bis schwer | K17 |
| Galton–Watson: Aussterbewahrscheinlichkeit als kleinster Fixpunkt; Martingal `Zₙ/mⁿ` | a | mittel | K13 |
| Poisson-Prozess aus Exponentialzeiten; Ausdünnung; Poissonsches Zufallsmaß mit endlicher Intensität | a | mittel | K15, K30 |
| Hewitt–Savage-0-1-Gesetz | a | mittel | K4, K27 |
| de Finetti für {0,1}-Folgen; Vergleich mit dem Exchangeability-Projekt | a, b | mittel | K27 |
| Martingalkonvergenz über Upcrossings in Mathlib | b | mittel | K9 |
| Desintegration auf Standard-Borel-Räumen; Ionescu-Tulcea (`Kernel.traj`) | b | mittel bis schwer | K3, K8 |

### Brownsche Bewegung und stochastische Analysis

| Thema | Art | Schwierigkeit | Quelle |
|---|---|---|---|
| Diskretes stochastisches Integral, diskrete Itô-Isometrie | a | leicht bis mittel | K18 |
| Gaußsche Schwanzasymptotik `P(Z > x) ~ φ(x)/x` (offenes `sorry` im BM-Projekt) | a | leicht bis mittel | K14 |
| Quadratische Variation der Brownschen Bewegung in L² | a | mittel | K14, K18 |
| Zeitinversion der Brownschen Bewegung | a | mittel | K14 |
| Kolmogorov–Chentsov oder Doob–Meyer für Klasse D im BM-Projekt | b | schwer | K4, K10 |

### Ergodentheorie und große Abweichungen

| Thema | Art | Schwierigkeit | Quelle |
|---|---|---|---|
| Cramér, obere Schranke (Chernoff und Legendre-Transformation) | a | leicht bis mittel | K24 |
| Mittelergodensatz für maßerhaltende Abbildungen über den Koopman-Operator | a | leicht bis mittel | K25 |
| Mischen ⇒ ergodisch | a | leicht | K25 |
| Cramér, untere Schranke (Kippen) | a | schwer | K24 |
| Kingmans subadditiver Ergodensatz (Fekete ist in Mathlib) | a | mittel bis schwer | K25 |

### Statistik

Weder in Mathlib noch in Statlib: Neyman–Pearson, Suffizienz,
Rao–Blackwell, Fisher-Information, Cramér–Rao, Pinsker. Statlib plant
das meiste davon ([Roadmap](https://stat-lib.github.io/roadmap.html)),
ein Seminarbeitrag kann also dorthin gehen; Statlib verlangt vor
größeren Beiträgen ein Design-Issue.

| Thema | Art | Schwierigkeit | Quelle |
|---|---|---|---|
| Neyman–Pearson-Lemma für zwei Maße (Statlib hat die Bayes-Version: `binaryArgminEstimator` ist optimal) | a | leicht bis mittel | Statlib-Roadmap 1.1 |
| Pinsker-Ungleichung `TV ≤ √(KL/2)` | a | mittel | K24 |
| Suffizienz, Faktorisierungssatz für dominierte Familien, Rao–Blackwell | a | mittel bis schwer | Statlib-Roadmap 1.1 |
| Fisher-Information und Cramér–Rao (eindimensional, reguläres Modell) | a | mittel | Statlib-Roadmap 1.3 |
| f-Divergenzen und die Datenverarbeitungsungleichung in Statlib | b | mittel | K24 |
| Bayes-Risiko beim binären Testen und Bretagnolle–Huber (Grundlage von Le Cams Zwei-Punkte-Methode, die selbst fehlt) | b | mittel | Statlib |
| e-Werte: e-Variablen, Numeraire nach Larsson–Ramdas–Ruf | b | mittel bis schwer | Statlib |
