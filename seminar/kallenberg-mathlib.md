# Kallenberg, *Foundations of Modern Probability*, gegen Mathlib

O. Kallenberg, *Foundations of Modern Probability*, 3. Aufl., Springer 2021
(Probability Theory and Stochastic Modelling 99). Kapitelliste nach dem
Inhaltsverzeichnis der 3. Auflage
(<https://www.prospero.hu/en/konyv_seo/foundations-of-modern-probability-isbn-9783030618704>).

**Stand:** 13.12.2026. Mathlib ist der Checkout dieses Repos
(`.lake/packages/mathlib`, Lean/Mathlib v4.34). Pfade sind relativ zu
`Mathlib/`. Jeder genannte Lean-Name steht so im Quelltext
(`theorem`/`lemma`/`def`-Zeile); Namespace-Präfixe sind teils weggelassen.

**Vorbehalte:**
- Die Resultate je Kapitel sind aus der Kenntnis des Buchs zusammengestellt,
  nicht Seite für Seite aus dem Buch. Ein Satz kann um ein Kapitel verrutscht
  sein (etwa Kolmogorov-Fortsetzung in 4 oder 8), vor allem in 3, 7, 10, 13,
  15–17, 21 und 27–31.
- „✗“ beruht auf `grep` nach den naheliegenden Namen. Ein Satz unter einem
  unerwarteten Namen kann durchgerutscht sein.
- Mathlib-master ist weiter als v4.34: der Kolmogorovsche Erweiterungssatz
  (`MeasureTheory/Constructions/KolmogorovExtension.lean`, `projectiveLimit`)
  steht dort schon, hier noch nicht.

Legende: ✓ in Mathlib, in der Allgemeinheit des Buchs · ◐ teilweise (was
fehlt, steht in der Bemerkung) · ✗ fehlt. Der Status bezieht sich nur auf
Mathlib; externe Projekte stehen in der Bemerkung.

Seminarthemen sind von zwei Arten: (a) eine Lücke füllen, (b) einen
vorhandenen Mathlib-Beweis durcharbeiten und vorstellen. Schwierigkeit
geschätzt für einen Vortrag mit rund 40 Stunden Vorbereitung.

## Übersicht

| Teil | Kap. | Titel | ✓ | ◐ | ✗ |
|---|---|---|---|---|---|
| I | 1 | Sets and functions, measures and integration | 13 | 0 | 0 |
|  | 2 | Measure extension and decomposition | 12 | 1 | 0 |
|  | 3 | Kernels, disintegration, and invariance | 9 | 1 | 1 |
| II | 4 | Processes, distributions, and independence | 15 | 0 | 3 |
|  | 5 | Random sequences, series, and averages | 5 | 3 | 7 |
|  | 6 | Gaussian and Poisson convergence | 9 | 3 | 5 |
|  | 7 | Infinite divisibility and general null-arrays | 0 | 1 | 9 |
| III | 8 | Conditioning and disintegration | 12 | 1 | 1 |
|  | 9 | Optional times and martingales | 7 | 6 | 4 |
|  | 10 | Predictability and compensation | 3 | 0 | 8 |
| IV | 11 | Markov properties and discrete-time chains | 3 | 3 | 6 |
|  | 12 | Random walks and renewal processes | 2 | 1 | 6 |
|  | 13 | Jump-type chains and branching processes | 1 | 0 | 7 |
| V | 14 | Gaussian processes and Brownian motion | 7 | 1 | 8 |
|  | 15 | Poisson and related processes | 2 | 0 | 7 |
|  | 16 | Independent-increment and Lévy processes | 2 | 2 | 5 |
|  | 17 | Feller processes and semi-groups | 1 | 0 | 7 |
| VI | 18 | Itô integration and quadratic variation | 3 | 2 | 5 |
|  | 19 | Continuous martingales and Brownian motion | 5 | 1 | 7 |
|  | 20 | Semi-martingales and stochastic integration | 1 | 1 | 5 |
|  | 21 | Malliavin calculus | 2 | 0 | 3 |
| VII | 22 | Skorohod embedding and functional convergence | 1 | 0 | 4 |
|  | 23 | Convergence in distribution | 10 | 1 | 3 |
|  | 24 | Large deviations | 6 | 0 | 6 |
| VIII | 25 | Stationary processes and ergodic theorems | 7 | 1 | 7 |
|  | 26 | Ergodic properties of Markov processes | 2 | 2 | 4 |
|  | 27 | Symmetric distributions and predictable maps | 1 | 0 | 6 |
|  | 28 | Multi-variate arrays and symmetries | 0 | 0 | 3 |
| IX | 29 | Local time, excursions, and additive functionals | 0 | 0 | 5 |
|  | 30 | Random measures, smoothing and scattering | 1 | 0 | 4 |
|  | 31 | Palm and Gibbs kernels, local approximation | 2 | 0 | 3 |
| X | 32 | Stochastic equations and martingale problems | 1 | 0 | 3 |
|  | 33 | One-dimensional SDEs and diffusions | 0 | 0 | 3 |
|  | 34 | PDE connections and potential theory | 0 | 1 | 3 |
|  | 35 | Stochastic differential geometry | 0 | 1 | 2 |
| | | *Summe* | 145 | 33 | 160 |

Kurz: Maß- und Integrationstheorie (1–3), Unabhängigkeit (4), bedingte
Erwartung und Desintegration (8), Martingale in diskreter Zeit (9) und
Konvergenz in Verteilung (23) sind weitgehend da. Es fehlen die klassische
Reihentheorie (5), Lindeberg–Feller (6), unbegrenzte Teilbarkeit (7),
Markov-Ketten, Irrfahrten, Verzweigungs-, Poisson- und Lévy-Prozesse
(11–16), Halbgruppen (17), stochastische Analysis (18–21, nur extern), große
Abweichungen (24), punktweise Ergodensätze (25) und alles ab Kapitel 28.

## Externe Projekte

Im Text abgekürzt als *extern (BM)*, *MathFin*, *Exch*, *Birkhoff*, *Statlib*.

- **BM** = [RemyDegenne/brownian-motion](https://github.com/RemyDegenne/brownian-motion)
  (Degenne, Ledvinka, Marion, Pfaffelhuber u.a.;
  [Blueprint](https://remydegenne.github.io/brownian-motion/blueprint/),
  [arXiv:2511.20118](https://arxiv.org/abs/2511.20118)). Stand Commit `8fd8dc5`
  (05.11.2026), `sorry` textbasiert gezählt, nicht gebaut.
  - Ohne `sorry`: Kolmogorov-Erweiterung, Kolmogorov–Chentsov mit
    Hölder-Modifikation (`exists_modification_holder`), Existenz der Brownschen
    Bewegung (`isBrownianReal_brownian`), Blumenthals 0-1-Gesetz,
    Doob–Meyer für Klasse D und DL (`ClassD.doob_meyer`, `ClassDL.doob_meyer`),
    Début-Satz.
  - Mit `sorry`: Doob–Meyer für lokale Submartingale (`DoobMeyer.lean`, 1),
    quadratische Variation (1), Doobs Lᵖ-Ungleichung (`DoobLp.lean`, 2),
    `LocalMartingale.lean` (1), Gesetz vom iterierten Logarithmus
    (`Gaussian/IteratedLogarithm.lean`, 2: Spiegelungsprinzip und Gauß-Tail).
  - `StochasticIntegral.lean` enthält nur eine axiomatische Charakterisierung,
    keine Konstruktion.
- **MathFin** = [raphaelrrcoelho/formal-mathfin](https://github.com/raphaelrrcoelho/formal-mathfin),
  [arXiv:2606.15089](https://arxiv.org/abs/2606.15089): L²-Itô-Integral für die
  Brownsche Bewegung auf `[0,T]`, Itô-Formel für C³-Funktionen mit beschränkten
  Ableitungen, Dateien zu quadratischer Variation und Girsanov. Laut Autor
  `sorry`-frei, stark KI-gestützt; Inhalt nicht im Detail geprüft.
- **Exch** = [cameronfreer/exchangeability](https://github.com/cameronfreer/exchangeability),
  ITP 2026 ([LIPIcs](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITP.2026.34)):
  de Finetti–Ryll-Nardzewski (kontrahierbar ⇔ austauschbar ⇔ bedingt iid) auf
  Standard-Borel-Räumen, alle drei Beweise aus Kallenberg 2005. Hewitt–Savage
  dort nicht gefunden.
- **Birkhoff** = [lucasvreis/BirkhoffErgodicThm](https://github.com/lucasvreis/BirkhoffErgodicThm):
  punktweiser Ergodensatz `birkhoffErgodicTheorem`, letzter Push 06/2025 (älteres
  Mathlib); älter [mseri/BET](https://github.com/mseri/BET).
- [RemyDegenne/kolmogorov_extension4](https://github.com/RemyDegenne/kolmogorov_extension4):
  laut README nach Mathlib übertragen; in v4.34 steht der Existenzsatz noch nicht.
- [Polarnova/ProbabilityApproximation](https://github.com/Polarnova/ProbabilityApproximation):
  nicht-uniformes Berry–Esseen, Bentkus' mehrdimensionale Schranke; ob `sorry`-frei,
  nicht geprüft.
- [RemyDegenne/CLT](https://remydegenne.github.io/CLT): Blueprint des
  eindimensionalen ZGS, inzwischen in Mathlib.
- **Statlib** = [stat-lib/statlib](https://github.com/stat-lib/statlib)
  (Community-Bibliothek für mathematische Statistik, mit ICARM an der CMU;
  [Website](https://stat-lib.github.io/), [Roadmap](https://stat-lib.github.io/roadmap.html)).
  Stand Commit `8c95743` (22.11.2026), Lean v4.37.0-rc1, 161 Dateien, rund
  34 000 Zeilen, kein `sorry`. Inhalt: f-, KL-, Rényi-, Hellinger-, Jensen–Shannon-,
  Chernoff-Divergenzen, Totalvariation, Bretagnolle–Huber, Mutual Information;
  Bayes-Risiko und binäres Testen, Fano, Testschranken über Divergenzen,
  Stichprobenkomplexität; sequentielles Testen mit Wald-Identität; e-Variablen und
  Numeraire; Kontiguität (nur Definitionen), QMD mit Score-Identität, potential
  outcomes. Teilweise aus Degennes und Luccolis
  [testing-lower-bounds](https://github.com/RemyDegenne/testing-lower-bounds).
  Keine neuen Verteilungen (nur Ergänzungen zu Bernoulli). Nicht vorhanden, weder in
  Statlib noch in Mathlib: Neyman–Pearson, Suffizienz, Rao–Blackwell, Fisher-Information,
  Cramér–Rao, Pinsker, de Finetti, Le Cam, Assouad.
- Weitere Statistik-Projekte, nicht geprüft:
  [Lean-MoDS/StatsMLlib](https://github.com/Lean-MoDS/StatsMLlib) (hochdimensionale
  Statistik, empirische Prozesse, Lerntheorie),
  [StatLean/Stat-Lean](https://github.com/StatLean/Stat-Lean) (asymptotische Statistik),
  [statopia/statlean4](https://github.com/statopia/statlean4).
- HNBM ([arXiv:2512.07766](https://arxiv.org/abs/2512.07766)): Perron–Frobenius und
  Ergodizität endlicher Ketten, nur aus dem Abstract.

Nicht gefunden (Websuche und GitHub): Markov-Ketten auf abzählbarem Raum,
Galton–Watson, Poisson- und Lévy-Prozesse, Donsker und Skorohod-Raum,
Cramér/Sanov und große Abweichungen allgemein, Kingmans subadditiver
Ergodensatz, Glivenko–Cantelli, Lévy–Khintchine.

---

## Kap. 1: Sets and functions, measures and integration

| Resultat | Status | Mathlib | Bemerkung |
|---|---|---|---|
| π-Systeme, Dynkin-Systeme, π-λ-Satz | ✓ | `IsPiSystem`, `DynkinSystem`, `induction_on_inter` (`MeasureTheory/PiSystem.lean`) | |
| Monotone-Klassen-Argument für Funktionen | ✓ | `Measurable.ennreal_induction` (`MeasureTheory/Function/SimpleFunc.lean`), `Integrable.induction` (`MeasureTheory/Function/SimpleFuncDenseLp.lean`) | |
| Faktorisierungslemma (Doob–Dynkin) | ✓ | `StronglyMeasurable.exists_eq_measurable_comp`, `Measurable.factorsThrough` (`MeasureTheory/Function/FactorsThrough.lean`) | Zielraum vollständig metrisierbar; Kallenberg: Borel-Raum. Für die Anwendungen gleichwertig. |
| Borel-Räume: Borel-isomorph zu Borel-Teilmenge von ℝ | ✓ | `StandardBorelSpace` (`MeasureTheory/Constructions/Polish/Basic.lean`), `embeddingReal`, `measurableEmbedding_embeddingReal` (`…/Polish/EmbeddingReal.lean`), `PolishSpace.measurableEquivOfNotCountable` (`…/Polish/Basic.lean`) | Dort auch Lusin–Souslin. |
| Eindeutigkeit von Maßen über ein erzeugendes π-System | ✓ | `ext_of_generate_finite` (`MeasureTheory/Measure/Typeclasses/Finite.lean`) | |
| Monotone Konvergenz | ✓ | `lintegral_iSup` (`MeasureTheory/Integral/Lebesgue/Add.lean`) | |
| Lemma von Fatou | ✓ | `lintegral_liminf_le` (`MeasureTheory/Integral/Lebesgue/Add.lean`) | |
| Dominierte Konvergenz | ✓ | `tendsto_integral_of_dominated_convergence` (`MeasureTheory/Integral/DominatedConvergence.lean`) | Bochner-Integral, Banach-wertig. |
| Substitution / Integral bzgl. Bildmaß | ✓ | `integral_map` (`MeasureTheory/Integral/Bochner/Basic.lean`) | |
| Hölder- und Minkowski-Ungleichung | ✓ | `ENNReal.lintegral_mul_le_Lp_mul_Lq` (`MeasureTheory/Integral/MeanInequalities.lean`), `integral_mul_le_Lp_mul_Lq_of_nonneg` (`…/Bochner/Basic.lean`), `eLpNorm_add_le` (`MeasureTheory/Function/LpSeminorm/TriangleInequality.lean`) | |
| Vollständigkeit von Lᵖ | ✓ | Instanz `instCompleteSpace` für `Lp E p μ` (`MeasureTheory/Function/LpSpace/Complete.lean`) | |
| Produktmaß, Fubini–Tonelli | ✓ | `lintegral_prod` (`MeasureTheory/Measure/Prod.lean`), `integral_prod` (`MeasureTheory/Integral/Prod.lean`) | Für s-endliche Maße, also allgemeiner als σ-endlich. |
| Dichtheit stetiger Funktionen in Lᵖ | ✓ | `MemLp.exists_hasCompactSupport_eLpNorm_sub_le`, `MemLp.exists_boundedContinuous_eLpNorm_sub_le` (`MeasureTheory/Function/ContinuousMapDense.lean`) | |

**Seminarthemen aus diesem Kapitel:**
- *Der π-λ-Satz und die Eindeutigkeit von Maßen* — (b) `PiSystem.lean` durchgehen: `DynkinSystem`, `induction_on_inter`, dann `ext_of_generate_finite`. Leicht. Gut als erster Vortrag; braucht nur `MeasurableSpace` und `Measure`.
- *Fubini–Tonelli in Mathlib* — (b) wie `Measure.prod` gebaut wird, warum Mathlib s-endliche Maße zulässt, Beweis von `lintegral_prod`. Mittel. Braucht `lintegral`, Messbarkeit von Schnitten, Monotone-Klassen-Argument.
- *Borel-Räume und das Faktorisierungslemma* — (b) `StandardBorelSpace`, `embeddingReal`, `exists_eq_measurable_comp`; was Kallenberg „Borel-Raum“ nennt und wie es in Mathlib heißt. Mittel bis schwer (Polnische Räume, deskriptive Mengenlehre im Hintergrund).

## Kap. 2: Measure extension and decomposition

| Resultat | Status | Mathlib | Bemerkung |
|---|---|---|---|
| Äußere Maße, Satz von Carathéodory | ✓ | `OuterMeasure.toMeasure` (`MeasureTheory/Measure/OuterMeasure.lean`) | |
| Fortsetzung eines σ-additiven Inhalts von einem Halbring | ✓ | `AddContent.measure` (`MeasureTheory/OuterMeasure/OfAddContent.lean`) | |
| Existenz des Lebesgue-Maßes | ✓ | `Real.volume_Icc` (`MeasureTheory/Measure/Lebesgue/Basic.lean`) | In ℝⁿ über Produkt- bzw. Haar-Maß. |
| Lebesgue–Stieltjes-Maße, Verteilungsfunktionen | ◐ | `StieltjesFunction.measure` (`MeasureTheory/Measure/Stieltjes.lean`), `cdf`, `Measure.eq_of_cdf` (`Probability/CDF.lean`) | Nur auf ℝ. Mehrdimensionale Verteilungsfunktionen fehlen. |
| Regularität endlicher Borel-Maße | ✓ | Klassen `Regular`, `WeaklyRegular`, `InnerRegular` (`MeasureTheory/Measure/Regular.lean`), `innerRegularWRT_isCompact_closure` (`MeasureTheory/Measure/RegularityCompacts.lean`) | |
| Hahn-Zerlegung | ✓ | `SignedMeasure.exists_isCompl_positive_negative` (`MeasureTheory/VectorMeasure/Decomposition/Hahn.lean`) | |
| Jordan-Zerlegung | ✓ | `SignedMeasure.toJordanDecomposition` (`MeasureTheory/VectorMeasure/Decomposition/Jordan.lean`) | |
| Lebesgue-Zerlegung | ✓ | `HaveLebesgueDecomposition`, Instanz `haveLebesgueDecomposition_of_sigmaFinite` (`MeasureTheory/Measure/Decomposition/Lebesgue.lean`) | |
| Radon–Nikodym | ✓ | `rnDeriv`, `withDensity_rnDeriv_eq` (`MeasureTheory/Measure/Decomposition/RadonNikodym.lean`) | Auch für signierte und komplexe Maße. |
| Lebesguescher Differentiationssatz | ✓ | `VitaliFamily.ae_tendsto_rnDeriv` (`MeasureTheory/Covering/Differentiation.lean`), `ae_tendsto_average` (`MeasureTheory/Covering/DensityTheorem.lean`) | Über Vitali-Familien; Besicovitch für ℝⁿ in `Covering/Besicovitch.lean`. |
| Funktionen beschränkter Variation sind f.ü. differenzierbar | ✓ | `LocallyBoundedVariationOn.ae_differentiableAt` (`Analysis/BoundedVariation.lean`) | |
| Absolut stetige Funktionen, Hauptsatz | ✓ | `AbsolutelyContinuousOnInterval` (`MeasureTheory/Function/AbsolutelyContinuous.lean`), `AbsolutelyContinuousOnInterval.integral_deriv_eq_sub` (`MeasureTheory/Integral/IntervalIntegral/AbsolutelyContinuousFun.lean`) | Neu (2025/26). |
| Riesz-Darstellungssatz | ✓ | `rieszMeasure`, `integral_rieszMeasure` (`MeasureTheory/Integral/RieszMarkovKakutani/Real.lean`) | Positive Funktionale auf `C_c(X, ℝ)`, X lokalkompakt, T2. |

**Seminarthemen aus diesem Kapitel:**
- *Hahn- und Jordan-Zerlegung* — (b) Beweis in `Hahn.lean` und `Jordan.lean` durchgehen; Vergleich mit dem Beweis im Buch. Mittel. Braucht `SignedMeasure` (`VectorMeasure`).
- *Radon–Nikodym über die Lebesgue-Zerlegung* — (b) wie Mathlib Radon–Nikodym aus der Lebesgue-Zerlegung gewinnt (Supremumsargument über `withDensity`). Mittel. Braucht `withDensity`, `MutuallySingular`, monotone Konvergenz.
- *Riesz–Markov–Kakutani* — (b) Konstruktion von `rieszMeasure` über `Content`. Schwer (lange Beweiskette), aber gut abgegrenzt.

## Kap. 3: Kernels, disintegration, and invariance

| Resultat | Status | Mathlib | Bemerkung |
|---|---|---|---|
| Kerne und Messbarkeitskriterium | ✓ | `Kernel` (`Probability/Kernel/Defs.lean`) | Als gebündelte Struktur mit Messbarkeit `α → Measure β`. |
| Komposition und Kernprodukt | ✓ | `Kernel.comp` (`Probability/Kernel/Composition/Comp.lean`), `Kernel.compProd` (`…/CompProd.lean`), `Measure.compProd` (`…/MeasureCompProd.lean`) | Mathlib-Name `compProd` ist Kallenbergs „composition“ (Kommentar in `CompProd.lean`). |
| Fubini für Kerne | ✓ | `Kernel.lintegral_compProd`, `Kernel.lintegral_comp` | |
| Desintegration von Maßen auf Produkten | ✓ | `Measure.condKernel`, Instanz `IsCondKernel` mit Feld `disintegrate` (`ρ.fst ⊗ₘ ρ.condKernel = ρ`) (`Probability/Kernel/Disintegration/StandardBorel.lean`, `…/Basic.lean`); `Kernel.condKernel` für Kerne | Zweiter Faktor standard-Borel; für Kerne erster Faktor abzählbar erzeugt. |
| Eindeutigkeit der Desintegration | ✓ | `eq_condKernel_of_measure_eq_compProd` (`Probability/Kernel/Disintegration/Unique.lean`) | |
| Bedingte Verteilungen | ✓ | `condDistrib` (`Probability/Kernel/CondDistrib.lean`) | Bei Kallenberg eher Kap. 8. |
| Messbare Abhängigkeit von Dichten (Radon–Nikodym für Kerne) | ✓ | `Kernel.rnDeriv` (`Probability/Kernel/RadonNikodym.lean`) | Zitiert Kallenberg, *Random Measures* (2017), Thm. 1.28. |
| Haar-Maß: Existenz | ✓ | `haarMeasure` (`MeasureTheory/Measure/Haar/Basic.lean`) | Lokalkompakte Gruppen. |
| Haar-Maß: Eindeutigkeit bis auf Faktor | ✓ | `isMulLeftInvariant_eq_smul` (`MeasureTheory/Measure/Haar/Unique.lean`) | Mit zweitabzählbarer Topologie. |
| Invariante Maße auf homogenen Räumen G/H | ◐ | `Haar/Quotient.lean` (`QuotientMeasureEqMeasurePreimage…`) | Nur Quotient nach Untergruppe Γ mit Fundamentalbereich; der allgemeine Fall (H abgeschlossen, Modularfunktionsbedingung) fehlt. |
| Invariante Desintegration / Faktorisierung invarianter Maße | ✗ | — | `Haar/Disintegration.lean` behandelt nur lineare Abbildungen zwischen Vektorräumen; der Datei-Kommentar nennt den Gruppenfall als TODO. |

**Seminarthemen aus diesem Kapitel:**
- *Desintegration auf standard-Borel-Räumen* — (b) Weg in Mathlib: bedingte Verteilungsfunktion auf ℝ (`CondCDF.lean`), messbare Stieltjes-Funktionen, dann Übertragung mit `embeddingReal`. Mittel bis schwer. Braucht Kerne, `StieltjesFunction`, Borel-Einbettung.
- *Existenz und Eindeutigkeit des Haar-Maßes* — (b) Haars Konstruktion über Überdeckungszahlen in `Haar/Basic.lean`, Eindeutigkeit in `Haar/Unique.lean`. Schwer. Braucht Inhalte (`Content`), Regularität.
- *Kerne als Kategorie* — (b) `Kernel.comp`, `compProd`, Assoziativität, `Probability/Kernel/Category/Stoch.lean`. Leicht bis mittel; gut für Studierende mit Interesse an Struktur.

## Kap. 4: Processes, distributions, and independence

| Resultat | Status | Mathlib | Bemerkung |
|---|---|---|---|
| Zufallselemente und Verteilungen | ✓ | `HasLaw` (`Probability/HasLaw.lean`), `IdentDistrib` (`Probability/IdentDistrib.lean`) | |
| Momente, Varianz | ✓ | `moment` (`Probability/Moments/Basic.lean`), `variance`, `evariance` (`Probability/Moments/Variance.lean`) | |
| Jensen-Ungleichung | ✓ | `ConvexOn.map_integral_le` (`Analysis/Convex/Integral.lean`) | |
| Markov- und Tschebyschow-Ungleichung | ✓ | `mul_meas_ge_le_lintegral` (`MeasureTheory/Integral/Lebesgue/Markov.lean`), `meas_ge_le_variance_div_sq` (`Probability/Moments/Variance.lean`) | |
| Unabhängigkeit; Kriterium über π-Systeme | ✓ | `iIndep`, `IndepSets.indep`, `iIndepFun_iff_measure_inter_preimage_eq_mul` (`Probability/Independence/Basic.lean`) | Auch bedingt und für Kerne. |
| Gruppierungslemma | ✓ | `iIndepFun.indepFun_finset`, `indep_iSup_of_disjoint` (`Probability/Independence/Basic.lean`) | |
| Unabhängigkeit ⇔ Produktmaß | ✓ | `indepFun_iff_map_prod_eq_prod_map_map` (`Probability/Independence/Basic.lean`) | |
| E[XY] = E[X]E[Y], Varianz von Summen | ✓ | `IndepFun.integral_mul_eq_mul_integral` (`Probability/Independence/Integration.lean`), `IndepFun.variance_sum` (`Probability/Moments/Variance.lean`) | |
| Verteilung der Summe = Faltung | ✓ | `IndepFun.map_mul_eq_map_mconv_map` mit `@[to_additive]` (`Probability/Independence/Basic.lean`), `mconv` (`MeasureTheory/Group/Convolution.lean`) | Additive Version über `to_additive` erzeugt. |
| Kolmogorovs 0-1-Gesetz | ✓ | `measure_zero_or_one_of_measurableSet_limsup_atTop` (`Probability/Independence/ZeroOne.lean`) | Terminale σ-Algebra als `limsup s atTop`; auch bedingte und Kern-Versionen. |
| Hewitt–Savage-0-1-Gesetz | ✗ | — | Kein Treffer für „Hewitt“, „Savage“, „exchangeable“. |
| Borel–Cantelli I | ✓ | `measure_limsup_atTop_eq_zero` (`MeasureTheory/OuterMeasure/BorelCantelli.lean`) | |
| Borel–Cantelli II | ✓ | `measure_limsup_eq_one` (`Probability/BorelCantelli.lean`) | Für (gemeinsam) unabhängige Ereignisse; Beweis über Lévys martingalbasiertes Borel–Cantelli (`Probability/Martingale/BorelCantelli.lean`). Paarweise Version fehlt. |
| Existenz unabhängiger Folgen mit gegebenen Verteilungen | ✓ | `infinitePi` (`Probability/ProductMeasure.lean`), `exists_hasLaw_indepFun`, `exists_iid` (`Probability/HasLawExists.lean`) | Beliebige Indexmenge, beliebige Räume. |
| Randomisierung: Kern als Bild der Gleichverteilung (Lemma 4.22) | ✓ | `Kernel.exists_measurable_map_eq_unitInterval` (`Probability/Kernel/Representation.lean`) | Zielraum standard-Borel. |
| Endlichdimensionale Verteilungen bestimmen das Prozessgesetz | ✓ | `map_eq_iff_forall_finset_map_restrict_eq`, `IsProjectiveLimit.unique` (`Probability/Process/FiniteDimensionalLaws.lean`, `MeasureTheory/Constructions/Projective.lean`) | |
| Kolmogorovs Fortsetzungssatz (Existenz) | ✗ | nur Vorstufen: `IsProjectiveMeasureFamily`, `projectiveFamilyContent` (`MeasureTheory/Constructions/ProjectiveFamilyContent.lean`) | Bei Kallenberg wohl Kap. 8. `Probability/BrownianMotion/GaussianProjectiveFamily.lean` sagt wörtlich „not in Mathlib yet“. Extern: [brownian-motion](https://github.com/RemyDegenne/brownian-motion). Ionescu-Tulcea ist in Mathlib: `Kernel.traj` (`Probability/Kernel/IonescuTulcea/Traj.lean`). |
| Kolmogorov–Chentsov (stetige Modifikation) | ✗ | nur die Bedingung: `IsKolmogorovProcess`, `IsAEKolmogorovProcess` (`Probability/Process/Kolmogorov.lean`) | Satz selbst extern in [brownian-motion](https://github.com/RemyDegenne/brownian-motion) (Upstreaming läuft laut README). |

**Seminarthemen aus diesem Kapitel:**
- *Das Hewitt–Savage-0-1-Gesetz* — (a) formulieren (Ereignisse invariant unter endlichen Permutationen der Koordinaten von `infinitePi μ`) und beweisen. Mittel. Braucht `infinitePi`, Approximation messbarer Mengen durch Zylindermengen, Kolmogorovs 0-1-Gesetz als Vorbild. Realistisch in 40 h, wenn die Approximation schon in Mathlib steht (vorab prüfen).
- *Kolmogorov 0-1 und Borel–Cantelli II* — (b) beide Beweise in Mathlib lesen; Borel–Cantelli II läuft dort über Martingale, nicht über die Elementarabschätzung des Buchs. Leicht bis mittel.
- *Randomisierungslemma* — (b) `Representation.lean` (Kallenberg Lemma 4.22): verallgemeinerte Inverse der Verteilungsfunktion, Übertragung per `embeddingReal`. Mittel.
- *Kolmogorov–Chentsov* — (b) den externen Beweis aus [brownian-motion](https://github.com/RemyDegenne/brownian-motion) vorstellen (Paper: arXiv 2511.20118). Schwer; nur für starke Studierende.

## Kap. 5: Random sequences, series, and averages

| Resultat | Status | Mathlib | Bemerkung |
|---|---|---|---|
| Konvergenz in Wahrscheinlichkeit; f.s. ⇒ i.W.; Teilfolgenkriterium | ✓ | `TendstoInMeasure`, `tendstoInMeasure_of_tendsto_ae`, `TendstoInMeasure.exists_seq_tendsto_ae` (`MeasureTheory/Function/ConvergenceInMeasure.lean`) | |
| Gleichgradige Integrierbarkeit | ✓ | `UniformIntegrable` (`MeasureTheory/Function/UniformIntegrable.lean`) | |
| Lᵖ-Konvergenz ⇔ i.W. + gleichgradig integrierbar (Vitali) | ✓ | `tendstoInMeasure_iff_tendsto_Lp_finite` (`MeasureTheory/Function/UniformIntegrable.lean`), `tendstoInMeasure_iff_tendsto_Lp` (`MeasureTheory/Function/UnifTight.lean`) | |
| Kolmogorovs Maximalungleichung | ◐ | nur Doob: `maximal_ineq` (`Probability/Martingale/OptionalStopping.lean`) | Folgt durch Anwenden auf das Submartingal Sₙ², ist aber nicht formuliert. Ottaviani fehlt. |
| ∑ Var Xₙ < ∞ ⇒ ∑ (Xₙ − EXₙ) konvergiert f.s. | ✗ | — | Mit Martingalkonvergenz (`Submartingale.ae_tendsto_limitProcess`, `Probability/Martingale/Convergence.lean`) kurz herleitbar. |
| Zwei- und Drei-Reihen-Satz | ✗ | — | |
| Lévys Äquivalenz (Reihen unabhängiger ZV: i.W. ⇔ f.s.) | ✗ | — | |
| Starkes Gesetz der großen Zahlen | ◐ | `strong_law_ae`, `strong_law_ae_real`, `strong_law_Lp` (`Probability/StrongLaw.lean`) | Etemadi: nur paarweise unabhängig, identisch verteilt, integrierbar, Banach-wertig; dazu Lᵖ-Version. Es fehlt die Umkehrung (f.s. Konvergenz ⇒ integrierbar) und die Marcinkiewicz–Zygmund-Form. |
| Marcinkiewicz–Zygmund (Rate n^{1/p}, 0 < p < 2) | ✗ | — | |
| Schwaches Gesetz | ◐ | — | Folgt in einer Zeile aus `strong_law_ae` und `tendstoInMeasure_of_tendsto_ae`; als eigener Satz nicht vorhanden. Notwendige und hinreichende Bedingungen (Feller) fehlen. |
| Glivenko–Cantelli | ✗ | — | Auch extern nichts gefunden. |
| Konvergenz in Verteilung, Portmanteau | ✓ | `TendstoInDistribution` (`MeasureTheory/Function/ConvergenceInDistribution.lean`); `tendsto_of_forall_isOpen_le_liminf`, `ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto` (`MeasureTheory/Measure/Portmanteau.lean`) | |
| Continuous Mapping, i.W. ⇒ i.V., Slutsky | ✓ | `TendstoInDistribution.continuous_comp`, `TendstoInMeasure.tendstoInDistribution`, `TendstoInDistribution.prodMk_of_tendstoInMeasure_const` (`MeasureTheory/Function/ConvergenceInDistribution.lean`) | |
| Konvergenz der Verteilungsfunktionen an Stetigkeitsstellen | ✗ | — | Keine Verbindung zwischen `cdf` und schwacher Konvergenz gefunden. |
| Skorokhod-Kopplung | ✗ | — | |

**Seminarthemen aus diesem Kapitel:**
- *Kolmogorovs Konvergenzkriterium und der Drei-Reihen-Satz* — (a) zuerst ∑ Var < ∞ ⇒ f.s. Konvergenz (über Doob `maximal_ineq` oder Martingalkonvergenz), dann der Drei-Reihen-Satz (hinreichende Richtung; die notwendige braucht mehr). Mittel. Braucht `iIndepFun`, `variance`, Martingale, Trunkierung (`truncation` aus `StrongLaw.lean`).
- *Etemadis Beweis des starken Gesetzes* — (b) `StrongLaw.lean`: Trunkierung, geometrische Teilfolge, Borel–Cantelli, Übergang zu Banach-Räumen über einfache Funktionen. Mittel. Sehr gut lesbare Datei.
- *Schwache Konvergenz und Verteilungsfunktionen* — (a) Xₙ → X in Verteilung auf ℝ ⇔ Fₙ(x) → F(x) an allen Stetigkeitsstellen von F. Mittel. Braucht `cdf`, Portmanteau (`tendsto_measure_of_null_frontier`), Stetigkeitsstellen monotoner Funktionen.
- *Glivenko–Cantelli* — (a) gleichmäßige Konvergenz der empirischen Verteilungsfunktion, mit `strong_law_ae` für jedes feste x und Monotonie. Mittel. Braucht SLLN, `cdf`, endliche Gitter.

## Kap. 6: Gaussian and Poisson convergence

| Resultat | Status | Mathlib | Bemerkung |
|---|---|---|---|
| Charakteristische Funktion | ✓ | `charFun` (`MeasureTheory/Measure/CharacteristicFunction/Basic.lean`) | In Innenprodukträumen; `charFunDual` für Banach-Räume. |
| Eindeutigkeitssatz | ✓ | `Measure.ext_of_charFun` (`…/CharacteristicFunction/Basic.lean`) | Endliche Maße, vollständiger separabler Innenproduktraum. |
| Momente und Taylor-Entwicklung der ch.F. | ✓ | `taylorWithinEval_charFun_zero` (`…/CharacteristicFunction/TaylorExpansion.lean`) | Nur auf ℝ. |
| Inversionsformel | ✗ | — | Fourier-Inversion gibt es nur für Funktionen (`Analysis/Fourier/Inversion.lean`). |
| ch.F. von Summen unabhängiger ZV | ✓ | `IndepFun.charFun_map_add_eq_mul`, `indepFun_iff_charFun_prod` (`Probability/Independence/CharacteristicFunction.lean`) | |
| Laplace-Transformation / mgf bestimmt die Verteilung | ✓ | `Measure.ext_of_complexMGF_eq` (`Probability/Moments/ComplexMGF.lean`) | |
| Lévys Stetigkeitssatz | ◐ | `ProbabilityMeasure.tendsto_iff_tendsto_charFun`, `tendstoInDistribution_iff_tendsto_charFun`, `isTightMeasureSet_of_tendsto_charFun` (`MeasureTheory/Measure/LevyConvergence.lean`) | Endlichdimensional. Die starke Form (Grenzfunktion stetig in 0 ⇒ sie ist ch.F. eines W-Maßes) ist nur bis zur Straffheit da; der Schluss über Prokhorov fehlt als Satz. |
| Cramér–Wold | ✓ | `tendstoInDistribution_iff_tendstoInDistribution_inner` (`Probability/CramerWold.lean`) | Endlichdimensionaler reeller Innenproduktraum. |
| Straffheit, Satz von Prokhorov | ✓ | `IsTightMeasureSet` (`MeasureTheory/Measure/Tight.lean`), `isCompact_closure_of_isTightMeasureSet`, `isTightMeasureSet_of_isCompact_closure` (`MeasureTheory/Measure/Prokhorov.lean`) | Ohne Metrisierbarkeit; die Umkehrung in vollständigen separablen metrischen Räumen. |
| Helly-Auswahlsatz | ◐ | — | Als Satz über Verteilungsfunktionen fehlt er; für W-Maße auf ℝ ersetzt ihn Prokhorov. |
| Gauß-Verteilungen, ein- und mehrdimensional | ✓ | `gaussianReal`, `charFun_gaussianReal`, `gaussianReal_conv_gaussianReal` (`Probability/Distributions/Gaussian/Real.lean`), `multivariateGaussian` (`…/Gaussian/Multivariate.lean`), `IsGaussian` (`…/Gaussian/Basic.lean`) | Gauß-Maße auf Banach-Räumen, Charakterisierung über ch.F. (`…/Gaussian/CharFun.lean`), Fernique. |
| Zentraler Grenzwertsatz, i.i.d., endliche Varianz | ✓ | `tendstoInDistribution_inv_sqrt_mul_sum_sub` (`Probability/CentralLimitTheorem.lean`) | Nur Dimension 1, nur i.i.d. |
| Mehrdimensionaler ZGS | ✗ | — | Extern: [Polarnova/ProbabilityApproximation](https://github.com/Polarnova/ProbabilityApproximation) (Berry–Esseen, Bentkus); ob ein mehrdimensionaler ZGS dort als Satz steht, nicht geprüft. |
| Lindeberg–Feller, Lyapunov | ✗ | — | Keine Treffer. |
| Gauß-Konvergenz allgemeiner Nullfelder | ✗ | — | |
| Poisson-Grenzwertsatz | ◐ | `tendsto_choose_mul_pow_of_tendsto_mul_atTop` (`Probability/Distributions/Poisson/PoissonLimitThm.lean`); `charFun_map_cast_poissonMeasure`, `poissonMeasure_conv_poissonMeasure` (`…/Poisson/Basic.lean`) | Nur Binomial(n, pₙ) → Poisson(r) punktweise in den Gewichten, nicht als Verteilungskonvergenz und nicht für Dreiecksschemata mit verschiedenen pₙₖ. |
| Anziehungsbereich der Normalverteilung | ✗ | — | |

**Seminarthemen aus diesem Kapitel:**
- *Mehrdimensionaler ZGS* — (a) aus dem eindimensionalen ZGS und `tendstoInDistribution_iff_tendstoInDistribution_inner` (Cramér–Wold); Grenzverteilung `multivariateGaussian` bzw. ein `IsGaussian`-Maß mit Kovarianz. Leicht bis mittel; die Hauptarbeit ist das Zusammenstecken vorhandener API. Sehr gut geeignet.
- *Lindeberg–Feller* — (a) für Dreiecksschemata über ch.F. und `taylorWithinEval_charFun_zero`, Vorbild ist `CentralLimitTheorem.lean`. Schwer für 40 h; realistisch die Lyapunov-Version oder nur die hinreichende Richtung.
- *Poisson-Konvergenz als Verteilungskonvergenz* — (a) ∑ₖ Bernoulli(pₙₖ) mit maxₖ pₙₖ → 0, ∑ₖ pₙₖ → r konvergiert in Verteilung gegen Poisson(r), über `tendstoInDistribution_iff_tendsto_charFun` und `charFun_map_cast_poissonMeasure`. Mittel.
- *Der Beweis des ZGS in Mathlib* — (b) `CentralLimitTheorem.lean` zusammen mit `LevyConvergence.lean`: Taylor-Entwicklung, Straffheit aus ch.F., Prokhorov. Mittel.

## Kap. 7: Infinite divisibility and general null-arrays

| Resultat | Status | Mathlib | Bemerkung |
|---|---|---|---|
| Unbegrenzt teilbare Verteilungen (Definition, Grundeigenschaften) | ✗ | — | Keine Treffer für „infinitely divisible“. |
| Beispiele: Gauß, Poisson, Gamma, Cauchy | ◐ | `gaussianReal`, `poissonMeasure`, `gammaMeasure` (`Probability/Distributions/Gamma.lean`), `cauchyMeasure` (`Probability/Distributions/Cauchy.lean`) | Verteilungen definiert; Faltungsabgeschlossenheit für Gauß und Poisson bewiesen. Unbegrenzte Teilbarkeit nicht formuliert; ch.F. von Cauchy und Gamma fehlt. |
| Zusammengesetzte Poisson-Verteilungen | ✗ | — | |
| Lévy–Khintchine-Darstellung | ✗ | — | Auch extern nichts gefunden. |
| Eindeutigkeit der Charakteristik (b, a, ν) | ✗ | — | |
| Konvergenz unbegrenzt teilbarer Verteilungen über ihre Charakteristiken | ✗ | — | |
| Allgemeiner Grenzwertsatz für Zeilensummen von Nullfeldern | ✗ | — | |
| Approximation durch zusammengesetzte Poisson-Verteilungen | ✗ | — | |
| Unbegrenzt teilbare Verteilungen auf ℝ₊ (Laplace-Transformation) | ✗ | — | `complexMGF` wäre das Werkzeug. |
| Stabile Verteilungen | ✗ | — | |

**Seminarthemen aus diesem Kapitel:**
- *Unbegrenzt teilbare Verteilungen: Definition und Beispiele* — (a) Definition über `mconv`-Potenzen bzw. ch.F.; Gauß und Poisson als Beispiele (aus `gaussianReal_conv_gaussianReal`, `poissonMeasure_conv_poissonMeasure`); ch.F. ohne Nullstellen. Leicht bis mittel. Braucht `charFun`, `mconv`.
- *Zusammengesetzte Poisson-Verteilung und ihre ch.F.* — (a) Definition als Verteilung von ∑_{k ≤ N} Yₖ mit N ~ Poisson, ch.F. exp(λ(φ_Y − 1)), unbegrenzte Teilbarkeit. Mittel. Braucht `infinitePi`/`exists_iid`, `charFun`, Poisson.
- *Lévy–Khintchine* — vollständig zu schwer für ein Seminar. Realistisch: nur die leichte Richtung (jede Lévy–Khintchine-Formel ist ch.F. einer unbegrenzt teilbaren Verteilung, als Grenzwert zusammengesetzter Poisson-Verteilungen) mit Lévys Stetigkeitssatz. Schwer.

## Kap. 8: Conditioning and disintegration

| Resultat | Status | Mathlib | Bemerkung |
|---|---|---|---|
| Bedingter Erwartungswert (Existenz, Eindeutigkeit, Linearität, Turmeigenschaft) | ✓ | `MeasureTheory.condExp` (`MeasureTheory/Function/ConditionalExpectation/Basic.lean`), `condExp_condExp_of_le` (ebd.) | Banachraum-wertig, σ-endliches Maß auf der Unter-σ-Algebra |
| Herausziehen messbarer Faktoren | ✓ | `condExp_mul_of_stronglyMeasurable_left` (`MeasureTheory/Function/ConditionalExpectation/PullOut.lean`) | reellwertig |
| Bedingte Jensen-Ungleichung, L^p-Kontraktion | ✓ | `ConvexOn.map_condExp_le` (`MeasureTheory/Function/ConditionalExpectation/CondJensen.lean`), `eLpNorm_condExp_le_eLpNorm` (`…/ConditionalExpectation/Real.lean`) | Jensen sogar im Banachraum |
| E[f ∣ G] = E f bei Unabhängigkeit | ✓ | `condExp_indep_eq` (`Probability/ConditionalExpectation.lean`) | |
| Faktorisierungslemma (Doob–Dynkin) | ✓ | `Measurable.exists_eq_measurable_comp` (`MeasureTheory/Function/FactorsThrough.lean`) | |
| Reguläre bedingte Verteilung | ✓ | `condDistrib`, `condDistrib_ae_eq_condExp`, `condExp_prod_ae_eq_integral_condDistrib` (`Probability/Kernel/CondDistrib.lean`) | Zielraum standard-Borel |
| Disintegration von Maßen und Kernen | ✓ | `MeasureTheory.Measure.condKernel`, `Kernel.condKernel` (`Probability/Kernel/Disintegration/StandardBorel.lean`), Eigenschaft `MeasureTheory.Measure.disintegrate` (`…/Disintegration/Basic.lean`); Eindeutigkeit `eq_condKernel_of_measure_eq_compProd` (`…/Disintegration/Unique.lean`) | standard-Borel; für Kerne: Startraum abzählbar oder abzählbar erzeugt |
| Bedingte Unabhängigkeit, Charakterisierung über bedingte Verteilungen | ✓ | `CondIndep`, `CondIndepFun`, `iCondIndep` (`Probability/Independence/Conditional.lean`), `condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight` (ebd.) | über `condExpKernel`, daher standard-Borel |
| Darstellung eines Kerns als Bild der Gleichverteilung (Lemma 4.22 im Buch) | ✓ | `Kernel.exists_measurable_map_eq_unitInterval` (`Probability/Kernel/Representation.lean`) | Datei zitiert Kallenberg 2021 |
| Transfer-/Kopplungssatz | ✗ | — | Bausteine (Darstellungslemma, `condDistrib`) sind da, der Satz selbst nicht |
| Existenz unabhängiger Folgen und Familien | ✓ | `Measure.infinitePi` (`Probability/ProductMeasure.lean`), `exists_iid`, `exists_hasLaw_indepFun` (`Probability/HasLawExists.lean`) | beliebige Indexmenge |
| Satz von Ionescu-Tulcea | ✓ | `Kernel.traj`, `Kernel.trajMeasure`, `Kernel.condExp_traj` (`Probability/Kernel/IonescuTulcea/Traj.lean`) | Kerne `Π i ≤ n, X i → X (n+1)`, Zeit ℕ |
| Kolmogorovscher Erweiterungssatz (Daniell–Kolmogorov) | ◐ | v4.34: nur projektive Familien und Inhalt (`MeasureTheory/Constructions/Projective.lean`, `…/ProjectiveFamilyContent.lean`); master: `projectiveLimit` (`MeasureTheory/Constructions/KolmogorovExtension.lean`) | in v4.34 fehlt der Satz; `Probability/BrownianMotion/GaussianProjectiveFamily.lean` sagt selbst „not in Mathlib yet“ |
| Bedingte Varianz | ✓ | `condVar` (`Probability/CondVar.lean`) | |

**Seminarthemen aus diesem Kapitel:**
- *Disintegration in Mathlib* — (b) den Weg Maß auf α × ℝ → messbare Stieltjes-Funktion →
  Kern (`Kernel/Disintegration/CondCDF.lean`, `MeasurableStieltjes.lean`, `CDFToKernel.lean`)
  durcharbeiten und die Reduktion standard-Borel → ℝ vorstellen. Mittel. Braucht Kerne,
  `compProd`, Stieltjes-Funktionen.
- *Transfersatz* — (a) Kallenbergs Transfersatz (zu ξ =ᵈ ξ̃ und η gibt es η̃ mit
  (ξ̃, η̃) =ᵈ (ξ, η)) aus `condDistrib` und `Kernel.exists_measurable_map_eq_unitInterval`
  beweisen. Mittel. Braucht `condDistrib`, `HasLaw`, Produkt mit Gleichverteilung auf [0,1].
- *Ionescu-Tulcea* — (b) die Mathlib-Konstruktion `traj` vorstellen
  (`trajContent`, σ-Additivität über `trajContent_tendsto_zero`). Schwer, aber gut
  dokumentiert (arXiv:2506.18616, E. Marion).

---

## Kap. 9: Optional times and martingales

| Resultat | Status | Mathlib | Bemerkung |
|---|---|---|---|
| Filtrationen, natürliche und rechtsstetige Filtration | ✓ | `MeasureTheory.Filtration`, `Filtration.natural`, `Filtration.rightCont`, `Filtration.IsRightContinuous` (`Probability/Process/Filtration.lean`) | beliebige geordnete Indexmenge |
| Stoppzeiten, σ-Algebra 𝓕_τ, gestoppter Prozess | ✓ | `IsStoppingTime`, `IsStoppingTime.measurableSpace`, `stoppedProcess`, `stoppedValue` (`Probability/Process/Stopping.lean`) | Werte in `WithTop ι` |
| Ersteintrittszeiten sind Stoppzeiten | ◐ | `Adapted.isStoppingTime_hittingBtwn`, `Adapted.isStoppingTime_hittingAfter` (`Probability/Process/HittingTime.lean`) | nur diskrete Zeit (`WellFoundedLT ι`); Début-Satz in stetiger Zeit extern (BM): `isStoppingTime_debut` (`BrownianMotion/Choquet/Debut.lean`) |
| (Sub-/Super-)Martingale, Grundeigenschaften | ✓ | `Martingale`, `Submartingale`, `Supermartingale` (`Probability/Martingale/Basic.lean`) | Banachraum-wertig, beliebige Indexmenge |
| Optional Sampling für Martingale | ◐ | `Martingale.stoppedValue_ae_eq_condExp_of_le` (`Probability/Martingale/OptionalSampling.lean`), `Martingale.stoppedValue_min_ae_eq_condExp` (ebd.) | beschränkte Stoppzeiten; `[Countable ι]` bzw. diskrete Indexmengen. Stetige Zeit über Approximation extern (BM, `StochasticIntegral/OptionalSampling.lean`, Submartingal-Version dort mit `sorry`) |
| Optional Stopping für Submartingale, gestoppte Submartingale | ◐ | `submartingale_iff_expected_stoppedValue_mono`, `Submartingale.stoppedProcess` (`Probability/Martingale/OptionalStopping.lean`) | nur Zeit ℕ, beschränkte Stoppzeiten; keine Version für unbeschränkte τ mit gleichgradiger Integrierbarkeit |
| Doobs Maximalungleichung | ◐ | `maximal_ineq` (`Probability/Martingale/OptionalStopping.lean`) | nur ℕ, nichtnegative Submartingale |
| Doobs L^p-Ungleichung | ✗ | — | Docstring von `maximal_ineq`: „will be proved in an upcoming PR“. Extern (BM, `StochasticIntegral/DoobLp.lean`): `integral_iSup_norm_rpow_le` mit `sorry` |
| Upcrossing-Ungleichung | ◐ | `Submartingale.mul_integral_upcrossingsBefore_le_integral_pos_part`, `Submartingale.mul_lintegral_upcrossings_le_lintegral_pos_part` (`Probability/Martingale/Upcrossing.lean`) | nur ℕ, reellwertig |
| Martingalkonvergenz f.s. (L¹-beschränkt) | ◐ | `Submartingale.ae_tendsto_limitProcess` (`Probability/Martingale/Convergence.lean`) | nur ℕ, reellwertig |
| Konvergenz in L¹ bei gleichgradiger Integrierbarkeit, Abschluss durch Limes | ✓ | `Submartingale.tendsto_eLpNorm_one_limitProcess`, `Submartingale.ae_tendsto_limitProcess_of_uniformIntegrable`, `Martingale.ae_eq_condExp_limitProcess` (ebd.); `UniformIntegrable` (`MeasureTheory/Function/UniformIntegrable.lean`) | Zeit ℕ |
| Lévys Aufwärtssatz E[g ∣ 𝓕ₙ] → E[g ∣ 𝓕_∞] | ✓ | `Integrable.tendsto_ae_condExp`, `Integrable.tendsto_eLpNorm_condExp` (ebd.) | Zeit ℕ |
| Konvergenz in L^p, p > 1 | ✗ | — | nur `Submartingale.memLp_limitProcess` (Limes liegt in L^p) |
| Rückwärtsmartingale, Lévys Abwärtssatz | ✗ | — | |
| Doob-Zerlegung (diskret) | ✓ | `martingalePart`, `predictablePart`, `martingale_martingalePart`, `martingalePart_add_ae_eq` (`Probability/Martingale/Centering.lean`) | Banachraum-wertig, mit Eindeutigkeit |
| Martingale mit beschränkten Zuwächsen, Lévys Borel–Cantelli | ✓ | `Martingale.bddAbove_range_iff_bddBelow_range`, `ae_mem_limsup_atTop_iff` (`Probability/Martingale/BorelCantelli.lean`) | |
| Càdlàg-Versionen von Martingalen (Regularisierung) | ✗ | — | extern (BM): `StochasticIntegral/Quasimartingale/CadlagModification.lean` |

**Seminarthemen aus diesem Kapitel:**
- *Gambler's ruin per Optional Stopping* — (a) für die einfache symmetrische Irrfahrt auf
  {0, …, N} die Ruinwahrscheinlichkeit und E τ = k(N − k) ausrechnen. τ ist nicht beschränkt,
  also über `min τ n` mit `Submartingale.stoppedProcess` und Grenzübergang. Leicht bis mittel.
  Braucht `exists_iid`, `Martingale`, `hittingAfter`, dominierte Konvergenz.
- *Doobs L^p-Ungleichung* — (a) aus `maximal_ineq` und der Schichtformel ableiten
  (‖max_{k≤n} Xₖ‖_p ≤ p/(p−1) ‖Xₙ‖_p). Eine echte, angekündigte Mathlib-Lücke. Mittel.
  Braucht `lintegral`-Schichtformel, Hölder.
- *Rückwärtsmartingale* — (a) Konvergenz f.s. und in L¹ für Martingale mit Zeit −ℕ, über
  Upcrossings. Mittel bis schwer. Voraussetzung für Hewitt–Savage und de Finetti.
- *Der Mathlib-Beweis des Martingalkonvergenzsatzes* — (b) `Upcrossing.lean` und
  `Convergence.lean` durcharbeiten (Ying/Degenne, arXiv:2212.05578). Mittel.

---

## Kap. 10: Predictability and compensation

| Resultat | Status | Mathlib | Bemerkung |
|---|---|---|---|
| Vorhersagbare σ-Algebra, vorhersagbare Prozesse | ✓ | `Filtration.predictable`, `IsStronglyPredictable`, `IsStronglyPredictable.isStronglyProgressive` (`Probability/Process/Predictable.lean`) | allgemeine Indexmenge mit `OrderBot` |
| Diskreter Kompensator | ✓ | `predictablePart` (`Probability/Martingale/Centering.lean`), `IsStronglyPredictable.iff_measurable_add_one` (`Probability/Process/Predictable.lean`) | Zeit ℕ |
| Lokalisierende Folgen, lokale Eigenschaften | ✓ | `IsLocalizingSequence`, `Locally`, `IsStable.locally_locally_iff` (`Probability/Process/LocalProperty.lean`) | |
| Lokale Martingale | ✗ | — | extern (BM): `IsLocalMartingale` (`StochasticIntegral/LocalMartingale.lean`) |
| Vorhersagbare und zugängliche Stoppzeiten | ✗ | — | extern (BM): `StochasticIntegral/PredictableTime.lean` (Anfänge) |
| Doob–Meyer-Zerlegung | ✗ | — | extern (BM): `ClassD.doob_meyer`, `ClassDL.doob_meyer` ohne `sorry` in den Dateien; allgemeine Fassung `IsLocalSubmartingale.doob_meyer` (`StochasticIntegral/DoobMeyer.lean`) mit `sorry` |
| Natürliche wachsende Prozesse, Klasse D | ✗ | — | extern (BM): `StochasticIntegral/ClassD.lean` |
| Kompensator von Punktprozessen und Zufallsmaßen | ✗ | — | |
| Quasi-Linksstetigkeit, totale Unzugänglichkeit | ✗ | — | |
| Zeitwechsel auf Poisson (Watanabe, Papangelou) | ✗ | — | |
| Vorhersagbare quadratische Variation ⟨M⟩ | ✗ | — | extern (BM): `predQuadVariation` (`StochasticIntegral/QuadraticVariation.lean`), definiert über Doob–Meyer |

**Seminarthemen aus diesem Kapitel:**
- *Diskreter Kompensator eines Zählprozesses* — (a) für Nₙ = Σ_{k≤n} 1_{Aₖ} den Kompensator
  Σ P(Aₖ ∣ 𝓕_{k−1}) über `predictablePart` angeben und Lévys Borel–Cantelli
  (`ae_mem_limsup_atTop_iff`) daraus nachvollziehen. Leicht. Braucht `Centering.lean`.
- *Doob–Meyer für Klasse D (extern)* — (b) den Beweis in `DoobMeyer.lean` des BM-Projekts
  (Komlós-Lemma, Approximation auf dyadischen Gittern) vorstellen. Schwer; ~3000 Zeilen,
  eher als Überblick.

---

## Kap. 11: Markov properties and discrete-time chains

| Resultat | Status | Mathlib | Bemerkung |
|---|---|---|---|
| Übergangskerne, Komposition, Potenzen | ✓ | `ProbabilityTheory.Kernel`, `Kernel.comp`, Monoid-Struktur (`Probability/Kernel/Composition/Comp.lean`) | |
| Chapman–Kolmogorov | ✓ | `Kernel.pow_add`, `Kernel.pow_add_apply_eq_lintegral` (`Probability/Kernel/Composition/Comp.lean`) | homogen, diskrete Zeit |
| Existenz der Kette zu Startverteilung und Kern | ◐ | `Kernel.trajMeasure` (`Probability/Kernel/IonescuTulcea/Traj.lean`) | Konstruktion vorhanden; ein homogener Kern muss erst als Kern auf der Vergangenheit verpackt werden |
| Definition „Markov-Kette“/Markov-Eigenschaft eines Prozesses | ✗ | — | kein `IsMarkovChain`; nur `condDistrib_trajMeasure` (ebd.) als Rechenhilfe |
| Starke Markov-Eigenschaft | ✗ | — | |
| Invariante Maße, Reversibilität | ◐ | `Kernel.Invariant`, `Kernel.IsReversible`, `Kernel.IsReversible.invariant` (`Probability/Kernel/Invariance.lean`) | nur Definitionen und „reversibel ⇒ invariant“ |
| Irreduzibilität | ◐ | `Kernel.IsIrreducible` (`Probability/Kernel/Irreducible.lean`); `Matrix.IsIrreducible`, `Matrix.isIrreducible_iff_exists_pow_pos` (`LinearAlgebra/Matrix/Irreducible/Defs.lean`) | φ-Irreduzibilität nach Meyn–Tweedie, nur Definition |
| Stochastische Matrizen | ✓ | `Matrix.rowStochastic` (`LinearAlgebra/Matrix/Stochastic.lean`) | endlicher Zustandsraum, nur Grundlagen |
| Rekurrenz/Transienz von Zuständen, Green-Funktion | ✗ | — | |
| Existenz/Eindeutigkeit invarianter Verteilungen | ✗ | — | Perron–Frobenius fehlt in Mathlib; extern: Cipollina/Karatarakis/Wiedijk, *Formalized Hopfield Networks and Boltzmann Machines* (arXiv:2512.07766, <https://github.com/mkaratarakis/HNBM>) mit Perron–Frobenius und Ergodizität endlicher Ketten (nur Abstract gelesen) |
| Periodizität, Konvergenz ins Gleichgewicht (Kopplung) | ✗ | — | `Matrix.IsPrimitive` existiert als Begriff |
| Ergodensatz für Ketten | ✗ | — | |

**Seminarthemen aus diesem Kapitel:**
- *Ehrenfest-Kette* — (a) Kern auf `Fin (N+1)` definieren, zeigen, dass die Binomialverteilung
  reversibel (`Kernel.IsReversible`) und damit invariant ist; Periodizität 2 festhalten.
  Leicht. Braucht Kerne auf endlichen Räumen, `PMF.binomial`.
- *Markov-Ketten aus Ionescu-Tulcea* — (a) zu Startverteilung μ₀ und homogenem Kern κ die
  Kette über `trajMeasure` bauen und die einfache Markov-Eigenschaft (Verschiebung) beweisen.
  Mittel. Braucht `Traj.lean`, `condDistrib`.
- *Konvergenzsatz für endliche Ketten* — (a) für eine primitive stochastische Matrix
  Pⁿ → 1πᵀ über Doeblin-Kontraktion in Totalvariation (ohne Perron–Frobenius). Mittel bis
  schwer. Braucht `rowStochastic`, `Matrix.IsPrimitive`, Banachscher Fixpunktsatz.

---

## Kap. 12: Random walks and renewal processes

| Resultat | Status | Mathlib | Bemerkung |
|---|---|---|---|
| Irrfahrt als Partialsummen iid Zuwächse | ◐ | Bausteine `exists_iid` (`Probability/HasLawExists.lean`), `Measure.infinitePi` (`Probability/ProductMeasure.lean`) | kein eigener Begriff „random walk“ |
| Starkes Gesetz der großen Zahlen | ✓ | `strong_law_ae` (`Probability/StrongLaw.lean`) | Kap. 5 im Buch, hier Grundlage |
| Kolmogorovs 0-1-Gesetz | ✓ | `measure_zero_or_one_of_measurableSet_limsup_atTop` (`Probability/Independence/ZeroOne.lean`) | |
| Hewitt–Savage-0-1-Gesetz | ✗ | — | |
| Rekurrenz/Transienz, Chung–Fuchs, Pólya | ✗ | — | |
| Wald-Identität | ✗ | — | extern (Statlib): `integral_sum_Iic_eq_integral_sum_Iic_integral`, für iid `integral_sum_comp_stoppingTime` (`Statlib/Testing/Sequential/Wald.lean`) |
| Leiterzeiten, Wiener–Hopf-Faktorisierung | ✗ | — | |
| Erneuerungsprozesse, Erneuerungssatz (Blackwell), Erneuerungsgleichung | ✗ | — | |
| Stationäre Erneuerungsprozesse | ✗ | — | |

**Seminarthemen aus diesem Kapitel:**
- *Wald-Identität* — (b) der Beweis in Statlib (`Statlib/Testing/Sequential/Wald.lean`):
  S_τ = Σₖ 1_{τ ≥ k} Xₖ, Unabhängigkeit von {τ ≥ k} und Xₖ, Vertauschung von Summe und
  Integral. Leicht bis mittel. (Bisher als Lücke geführt; Statlib hat sie schon.)
- *Pólya in Dimension 1* — (a) Rekurrenz der einfachen Irrfahrt auf ℤ über
  Σ P(S₂ₙ = 0) = ∞ und die Zerlegung nach dem ersten Rückkehrzeitpunkt. Mittel. Braucht
  Binomialkoeffizienten-Asymptotik (Stirling ist in Mathlib), starke Markov-Eigenschaft für
  Irrfahrten (selbst zu beweisen, über Unabhängigkeit der Zuwächse nach τ).
- *Hewitt–Savage* — (a) austauschbare Ereignisse einer iid-Folge haben Wahrscheinlichkeit 0
  oder 1; Beweis über Approximation durch Zylindermengen. Mittel. Braucht `infinitePi`,
  Approximation messbarer Mengen.

---

## Kap. 13: Jump-type chains and branching processes

| Resultat | Status | Mathlib | Bemerkung |
|---|---|---|---|
| Exponential-, Gamma-, geometrische Verteilung | ✓ | `expMeasure`, `cdf_expMeasure_eq` (`Probability/Distributions/Exponential.lean`), `gammaMeasure` (`…/Gamma.lean`), `geometricMeasure` (`…/Geometric.lean`) | Gedächtnislosigkeit nicht als Satz gefunden |
| Reine Sprungprozesse, eingebettete Kette, Haltezeiten | ✗ | — | |
| Q-Matrix/Ratenkern, Explosion | ✗ | — | |
| Kolmogorovs Rückwärts-/Vorwärtsgleichung | ✗ | — | für endliche Zustandsräume liefert `NormedSpace.exp` mit `hasDerivAt_exp_smul_const` (`Analysis/SpecialFunctions/Exponential.lean`) die Analysis |
| Invariante Verteilungen, Konvergenz in stetiger Zeit | ✗ | — | |
| Galton–Watson-Prozess, Aussterbewahrscheinlichkeit | ✗ | — | keine erzeugenden Funktionen für Maße auf ℕ |
| Zn/mⁿ als Martingal | ✗ | — | Martingal-Theorie dafür vorhanden |
| Verzweigungsprozesse in stetiger Zeit (Yule, Geburts-Todes-Prozesse) | ✗ | — | |

**Seminarthemen aus diesem Kapitel:**
- *Galton–Watson: Aussterben* — (a) Prozess aus einem iid-Feld ξ_{n,i} bauen
  (Z_{n+1} = Σ_{i<Zₙ} ξ_{n,i}), P(Zₙ = 0) = fⁿ(0) zeigen und daraus: die
  Aussterbewahrscheinlichkeit ist der kleinste Fixpunkt von f in [0,1]; q < 1 ⇔ m > 1
  (außer im trivialen Fall). Mittel. Braucht `exists_iid`, Potenzreihen als `tsum`,
  monotone Iteration (Ordnungstheorie aus 2.4).
- *Galton–Watson-Martingal* — (a) Zₙ/mⁿ ist ein Martingal und konvergiert f.s.
  (`Submartingale.ae_tendsto_limitProcess`). Leicht, gut als Anschluss an das vorige Thema.
- *Endliche Q-Matrizen* — (a) für Q mit Zeilensumme 0 und nichtnegativen
  Nebendiagonalelementen ist P_t = exp(tQ) stochastisch, P_{s+t} = P_s P_t, und
  P_t' = Q P_t = P_t Q. Leicht bis mittel. Braucht Matrixexponential, `Matrix.rowStochastic`.

---

## Kap. 14: Gaussian processes and Brownian motion

| Resultat | Status | Mathlib | Bemerkung |
|---|---|---|---|
| Gaußmaße (auch im Banachraum), Fernique | ✓ | `IsGaussian.exists_integrable_exp_sq` (`Probability/Distributions/Gaussian/Fernique.lean`), `gaussianReal` (`…/Gaussian/Real.lean`), `…/Gaussian/Multivariate.lean` | |
| Gaußprozesse, Unabhängigkeit ⇔ Unkorreliertheit | ✓ | `IsGaussianProcess` (`Probability/Distributions/Gaussian/IsGaussianProcess/Def.lean`), `indepFun_of_covariance_eq_zero` (`…/IsGaussianProcess/Independence.lean`) | |
| Unabhängige Zuwächse + Gaußsche Randverteilungen ⇒ Gaußprozess | ✓ | `HasIndepIncrements.isGaussianProcess` (`Probability/Independence/Process/HasIndepIncrements/IsGaussianProcess.lean`) | |
| Endlich-dimensionale Verteilungen bestimmen das Gesetz | ✓ | `map_eq_iff_forall_finset_map_restrict_eq` (`Probability/Process/FiniteDimensionalLaws.lean`) | |
| Definition (Prä-)Brownsche Bewegung, Charakterisierungen | ✓ | `IsPreBrownianReal`, `IsBrownianReal`, `IsGaussianProcess.isPreBrownianReal_of_covariance`, `HasIndepIncrements.isPreBrownianReal_of_hasLaw` (`Probability/BrownianMotion/Basic.lean`) | nur reellwertig, Zeit ℝ≥0 |
| Projektive Familie der BB | ✓ | `BrownianReal.projectiveFamily`, `BrownianReal.isProjectiveMeasureFamily_projectiveFamily` (`Probability/BrownianMotion/GaussianProjectiveFamily.lean`) | |
| Existenz der BB | ✗ | — | extern (BM): `isBrownianReal_brownian` (`BrownianMotion/Gaussian/BrownianMotion.lean`), ohne `sorry` |
| Kolmogorov–Chentsov, Hölder-Modifikation | ◐ | nur Bedingung: `IsKolmogorovProcess` (`Probability/Process/Kolmogorov.lean`) | Satz extern (BM): `exists_modification_holder` (`BrownianMotion/Continuity/KolmogorovChentsov.lean`), allgemein für Räume mit Überdeckungsexponent |
| Hölder-Stetigkeit der Pfade für β < 1/2 | ✗ | — | extern (BM): `memHolder_brownian` |
| Skalierung, Symmetrie, Zeitinversion, einfache Markov-Eigenschaft | ✓ | `IsPreBrownianReal.smul`, `.neg`, `.inv`, `.shift`, `IsPreBrownianReal.indepFun_shift` (`Probability/BrownianMotion/Basic.lean`) | `IsBrownianReal.inv` (stetige Fassung) nur extern |
| Blumenthals 0-1-Gesetz | ✗ | — | extern (BM): `IsBrownianReal.indep_zero` |
| Starke Markov-Eigenschaft, Spiegelungsprinzip | ✗ | — | extern (BM): `IsBrownianReal.reflection` mit `sorry` („needs strong Markov property“) |
| Gesetz vom iterierten Logarithmus | ✗ | — | extern (BM): `IsBrownianReal.ae_limsup_div_sqrt_log_log_eq_one` (`BrownianMotion/Gaussian/IteratedLogarithm.lean`), hängt an zwei `sorry`-Lemmata (Spiegelungsprinzip, Gaußsche Schwanzasymptotik) |
| Quadratische Variation der BB, nirgends differenzierbar | ✗ | — | |
| Brownsche Brücke, Arkussinusgesetze | ✗ | — | |
| Isonormale Prozesse, Wiener-Chaos/multiple Wiener–Itô-Integrale | ✗ | — | |

**Seminarthemen aus diesem Kapitel:**
- *Gaußsche Schwanzasymptotik* — (a) P(X ≥ x) ~ φ(x)/x für X ~ N(0,1) (Mills-Quotient).
  Schließt ein offenes `sorry` im BM-Projekt (`IsStandardGaussian.tail`). Leicht bis mittel.
  Braucht `gaussianReal`, partielle Integration, `Asymptotics.IsEquivalent`.
- *Quadratische Variation der BB* — (a) Σ (B_{t_{k+1}} − B_{t_k})² → t in L² entlang
  Zerlegungen mit Feinheit → 0. Leicht bis mittel. Braucht nur `IsPreBrownianReal`,
  unabhängige Zuwächse, Varianzrechnung.
- *Kolmogorov–Chentsov* — (b) den Beweis im BM-Projekt (Chaining über Überdeckungszahlen)
  vorstellen. Schwer.
- *Zeitinversion und LLN für BB* — (b/a) `IsPreBrownianReal.inv` in Mathlib lesen und
  B_t/t → 0 f.s. daraus folgern (extern als `IsBrownianReal.tendsto_div_id_atTop` vorhanden,
  also gut zum Vergleich). Mittel.

---

## Kap. 15: Poisson and related processes

| Resultat | Status | Mathlib | Bemerkung |
|---|---|---|---|
| Poisson-Verteilung, Faltung, Summe unabhängiger Poisson | ✓ | `poissonMeasure`, `poissonMeasure_conv_poissonMeasure`, `IndepFun.hasLaw_add_poissonMeasure` (`Probability/Distributions/Poisson/Basic.lean`) | |
| Poisson-Grenzwertsatz (Binomial → Poisson) | ✓ | `binomial_tendsto_poissonPMFReal_atTop` (`Probability/Distributions/Poisson/PoissonLimitThm.lean`) | Konvergenz der Einzelwahrscheinlichkeiten |
| Zufallsmaße, Punktprozesse, Laplace-Funktional | ✗ | — | |
| Poisson-Prozess auf ℝ₊ (Konstruktion aus Exponentialzeiten) | ✗ | — | |
| Poisson-Punktprozess mit Intensitätsmaß, Existenz | ✗ | — | |
| Abbildungs-, Markierungs-, Ausdünnungssatz | ✗ | — | |
| Cox-Prozesse, gemischte Poisson-Prozesse | ✗ | — | |
| Rényis Satz (einfache Punktprozesse durch Leerwahrscheinlichkeiten bestimmt) | ✗ | — | |
| Poisson-Integrale, Campbell-Formel | ✗ | — | |

**Seminarthemen aus diesem Kapitel:**
- *Poisson-Prozess aus Exponentialzeiten* — (a) mit iid `expMeasure`-Wartezeiten
  N_t = #{n : T₁ + … + Tₙ ≤ t} definieren und N_t ~ Poisson(λt) zeigen (über
  `gammaMeasure` für die Summen). Mittel. Braucht `exists_iid`, Faltung von Dichten.
- *Ausdünnung* — (a) für N ~ Poisson(λ) und unabhängige Bernoulli(p)-Marken sind die
  Anzahlen markierter und unmarkierter Punkte unabhängig Poisson(λp) und Poisson(λ(1−p)).
  Leicht. Braucht `poissonMeasure`, endliche Summen, `IndepFun`.
- *Poisson-Punktprozess als Zufallsmaß* — (a) Definition über endlich viele disjunkte
  Mengen, Existenz für endliches Intensitätsmaß (Poisson-Anzahl, dann iid Punkte). Mittel
  bis schwer, eher Definitionsarbeit.

---

## Kap. 16: Independent-increment and Lévy processes

| Resultat | Status | Mathlib | Bemerkung |
|---|---|---|---|
| Prozesse mit unabhängigen Zuwächsen | ✓ | `HasIndepIncrements`, `hasIndepIncrements_iff_nat` (`Probability/Independence/Process/HasIndepIncrements/Basic.lean`) | nur Definition und Grundlagen |
| Charakteristische Funktionen, Lévys Stetigkeitssatz | ✓ | `charFun` (`MeasureTheory/Measure/CharacteristicFunction/Basic.lean`), `ProbabilityMeasure.tendsto_iff_tendsto_charFun` (`MeasureTheory/Measure/LevyConvergence.lean`) | Grundlage, Kap. 6 im Buch |
| Cauchy-Verteilung (stabil) | ◐ | `cauchyMeasure` (`Probability/Distributions/Cauchy.lean`) | Stabilität nicht geprüft |
| Unbegrenzt teilbare Verteilungen | ✗ | — | |
| Lévy–Khintchine-Formel | ✗ | — | |
| Lévy-Prozesse (Definition, càdlàg-Version) | ✗ | — | |
| Lévy–Itô-Zerlegung | ✗ | — | |
| Subordinatoren, stabile Prozesse | ✗ | — | |
| Approximation durch Dreiecksschemata | ◐ | `tendstoInDistribution_inv_sqrt_mul_sum` (`Probability/CentralLimitTheorem.lean`) | nur der iid-ZGS, keine Dreiecksschemata |

**Seminarthemen aus diesem Kapitel:**
- *Unbegrenzt teilbare Verteilungen: Beispiele* — (a) Begriff definieren, Gauß-, Poisson- und
  Cauchy-Verteilung als unbegrenzt teilbar nachweisen (über `charFun`), zusammengesetzte
  Poissonverteilung definieren. Leicht bis mittel. Braucht `charFun`, Faltung.
- *Lévy–Khintchine für zusammengesetzte Poisson* — (a) die charakteristische Funktion
  exp(∫(e^{itx} − 1) ν(dx)) für endliches ν herleiten. Mittel.

---

## Kap. 17: Feller processes and semi-groups

| Resultat | Status | Mathlib | Bemerkung |
|---|---|---|---|
| Kernhalbgruppen (diskret) | ✓ | Monoid der Kerne, `Kernel.pow_add` (`Probability/Kernel/Composition/Comp.lean`) | stetige Zeit fehlt |
| Stark stetige (C₀-)Halbgruppen, Generator | ✗ | — | kein Treffer für „strongly continuous semigroup“ |
| Hille–Yosida | ✗ | — | |
| Resolventen unbeschränkter Operatoren | ✗ | — | Mathlib hat `spectrum`/`resolvent` nur in Banachalgebren |
| Feller-Halbgruppen, positives Maximumprinzip | ✗ | — | |
| Existenz von Feller-Prozessen mit càdlàg-Pfaden | ✗ | — | |
| Starke Markov-Eigenschaft für Feller-Prozesse, Dynkin-Formel | ✗ | — | |
| Trotter–Kato-Approximation | ✗ | — | |

**Seminarthemen aus diesem Kapitel:**
- *Uniform stetige Halbgruppen* — (a) für beschränktes A auf einem Banachraum ist
  T_t = exp(tA) eine Halbgruppe mit Generator A; umgekehrt hat jede normstetige Halbgruppe
  einen beschränkten Generator. Mittel. Braucht `NormedSpace.exp`, `hasDerivAt_exp_smul_const`.
  Der Fall endlicher Q-Matrizen aus Kap. 13 ist ein Spezialfall.
- *Definition C₀-Halbgruppe und Generator* — (a) Definitionen in Mathlib-Stil, Generator ist
  abgeschlossen und dicht definiert. Mittel bis schwer, ohne Hille–Yosida.

---

## Kap. 18: Itô integration and quadratic variation

| Resultat | Status | Mathlib | Bemerkung |
|---|---|---|---|
| Martingale in stetiger Zeit (Definition) | ✓ | `MeasureTheory.Martingale`, `Submartingale` (`Probability/Martingale/Basic.lean`) | für beliebige geordnete Indexmenge `ι` |
| Lokalisierung, lokale Eigenschaften | ◐ | `ProbabilityTheory.IsLocalizingSequence`, `ProbabilityTheory.Locally`, `IsStable.locally_locally_iff` (`Probability/Process/LocalProperty.lean`) | Rahmen da; `IsLocalMartingale` nur extern (BM, `LocalMartingale.lean`, 1 `sorry`) |
| Càdlàg-Pfade | ◐ | `IsCadlag`, `IsCaglad` (`Topology/Order/Cadlag.lean`) | nur Funktionen; keine càdlàg-Modifikation in Mathlib (extern BM, `Quasimartingale/CadlagModification.lean`) |
| Vorhersehbare σ-Algebra | ✓ | `MeasureTheory.Filtration.predictable`, `IsStronglyPredictable` (`Probability/Process/Predictable.lean`) | |
| Quadratische Variation stetiger Martingale | ✗ | — | extern BM: `predQuadVariation` über Doob–Meyer (`QuadraticVariation.lean`, 1 `sorry`); extern MathFin: QV der BM |
| Itô-Integral (L²-Isometrie, Fortsetzung) | ✗ | — | extern MathFin (nur BM als Integrator); extern BM: nur axiomatische Charakterisierung |
| Burkholder–Davis–Gundy | ✗ | — | Doobs Lᵖ-Ungleichung fehlt in Mathlib; Doobs Maximalungleichung nur diskret: `MeasureTheory.maximal_ineq` (`Probability/Martingale/OptionalStopping.lean`) |
| Itô-Formel | ✗ | — | extern MathFin: C³ mit beschränkten Ableitungen, BM |
| Fisk–Stratonovich-Integral | ✗ | — | |
| Diskrete Martingaltransformation (Vorstufe) | ✓ | `MeasureTheory.Submartingale.sum_mul_sub` (`Probability/Martingale/Basic.lean`) | nur für beschränkte, nichtnegative vorhersehbare Integranden |

**Seminarthemen aus diesem Kapitel:**
- *Quadratische Variation der Brownschen Bewegung in L²* — `∑ (B_{t_{k+1}} − B_{t_k})² → t` in L² entlang Zerlegungen mit Feinheit → 0 beweisen, mit Mathlibs `IsPreBrownianReal` (nur Gesetze nötig, keine Pfadstetigkeit). Mittel. Braucht: Varianz/Kovarianz, Gaußmomente (`Probability/Distributions/Gaussian`), `IsPreBrownianReal.hasIndepIncrements`.
- *Diskretes stochastisches Integral* — Martingaltransformation `(H·M)_n = ∑ H_k (M_{k+1}−M_k)` für allgemeine beschränkte vorhersehbare `H` (beliebiges Vorzeichen, Martingal statt Submartingal) und die diskrete Itô-Isometrie `E[(H·M)_n²] = E[∑ H_k² (ΔM_k)²]`. Leicht bis mittel. Braucht: `Martingale`, `condExp`, `IsStronglyPredictable.iff_measurable_add_one`.
- *Vorstellung: wie das BM-Projekt Doob–Meyer formalisiert* (Klasse D, Komlós-Lemma) — reine Lese-/Vortragsaufgabe. Schwer (3000 Zeilen).

## Kap. 19: Continuous martingales and Brownian motion

| Resultat | Status | Mathlib | Bemerkung |
|---|---|---|---|
| Brownsche Bewegung (Definition) | ✓ | `ProbabilityTheory.IsPreBrownianReal`, `IsBrownianReal` (`Probability/BrownianMotion/Basic.lean`) | nur reellwertig, Index `ℝ≥0` |
| Existenz der BM | ✗ | — | Mathlib hat nur die Gaußsche projektive Familie (`Probability/BrownianMotion/GaussianProjectiveFamily.lean`) und `IsKolmogorovProcess` (`Probability/Process/Kolmogorov.lean`); Existenz + Kolmogorov–Chentsov extern BM (0 `sorry`, Migration nach Mathlib läuft) |
| Gaußprozess mit Kovarianz `min s t` ⇒ Prä-BM | ✓ | `IsGaussianProcess.isPreBrownianReal_of_covariance` | |
| Unabhängige Zuwächse | ✓ | `IsPreBrownianReal.hasIndepIncrements`, `HasIndepIncrements.isPreBrownianReal_of_hasLaw` | |
| Skalierung, Spiegelung, Verschiebung | ✓ | `IsBrownianReal.smul`, `IsBrownianReal.neg`, `IsBrownianReal.shift` | |
| Zeitinversion | ◐ | `IsPreBrownianReal.inv` | nur Prä-BM; Stetigkeit in 0 fehlt |
| Schwache Markov-Eigenschaft | ✓ | `IsPreBrownianReal.indepFun_shift` | |
| Starke Markov-Eigenschaft, Reflexionsprinzip | ✗ | — | extern BM: Reflexion als `sorry` |
| Gesetz vom iterierten Logarithmus | ✗ | — | extern BM: `IsBrownianReal.ae_limsup_div_sqrt_log_log_eq_one`, hängt an 2 `sorry` |
| Lévy-Charakterisierung | ✗ | — | |
| Dambis–Dubins–Schwarz | ✗ | — | |
| Girsanov, Novikov, Cameron–Martin | ✗ | — | extern MathFin: Girsanov-Dateien (nicht geprüft) |
| Martingaldarstellungssatz | ✗ | — | |

**Seminarthemen aus diesem Kapitel:**
- *Zeitinversion vollständig* — aus `IsPreBrownianReal.inv` und dem starken Gesetz der großen Zahlen für BM (`B_n/n → 0`) plus Stetigkeit zeigen, dass `t B(1/t)` eine BM ist (mit Wert 0 in 0). Mittel. Braucht: `strong_law_ae` (`Probability/StrongLaw.lean`), Pfadstetigkeit; die Oszillation zwischen ganzen Zahlen braucht eine Maximalungleichung — Aufwand realistisch prüfen.
- *Gaußsche Tail-Abschätzung* `P(Z > x) ~ φ(x)/x` — genau eines der beiden `sorry` im LIL des BM-Projekts (`IsStandardGaussian.tail`). Leicht bis mittel, reine Analysis mit `gaussianReal`. Gut als Beitrag zu einem laufenden Projekt.
- *Reflexionsprinzip für die einfache Irrfahrt* (diskretes Analogon, kombinatorisch) — leicht bis mittel; das stetige Reflexionsprinzip braucht die starke Markov-Eigenschaft und ist zu groß.

## Kap. 20: Semi-martingales and stochastic integration

| Resultat | Status | Mathlib | Bemerkung |
|---|---|---|---|
| Doob-Zerlegung (diskret) | ✓ | `MeasureTheory.martingalePart`, `predictablePart`, `martingalePart_add_predictablePart` (`Probability/Martingale/Centering.lean`) | nur `ℕ` |
| Doob–Meyer (stetige Zeit) | ✗ | — | extern BM: Klasse D/DL ohne `sorry`, lokale Version 1 `sorry` |
| Optionales Sampling (stetige Zeit) | ◐ | `MeasureTheory.Martingale.stoppedValue_min_ae_eq_condExp` (`Probability/Martingale/OptionalSampling.lean`) | Teilergebnisse für erstabzählbares `ι` mit abzählbarem Bild der Stoppzeit; allgemeine Fassung für càdlàg-Martingale extern BM (`StochasticIntegral/OptionalSampling.lean`) |
| Vorhersehbare Zeiten, Kompensator | ✗ | — | extern BM (`PredictableTime.lean`) |
| Semimartingale, allgemeines stoch. Integral | ✗ | — | extern BM in Arbeit |
| Doléans-Exponential, allg. Itô-Formel | ✗ | — | |
| Bichteler–Dellacherie | ✗ | — | |

**Seminarthemen aus diesem Kapitel:** kein eigenes Thema. Wer mag, stellt einen Teil des BM-Projekts vor (Lokalisierung in Mathlib, `IsStable.locally_induction`) — Vortrag, keine Formalisierung.

## Kap. 21: Malliavin calculus

| Resultat | Status | Mathlib | Bemerkung |
|---|---|---|---|
| Hermite-Polynome | ✓ | `RingTheory/Polynomial/Hermite/Basic.lean`, `.../Gaussian.lean` | Bezug zur Gaußdichte vorhanden |
| Gaußmaße auf Banachräumen, Fernique | ✓ | `Probability/Distributions/Gaussian/Fernique.lean` | |
| Wiener-Chaos, multiple Wiener–Itô-Integrale | ✗ | — | |
| Malliavin-Ableitung, Divergenz/Skorohod-Integral | ✗ | — | |
| Clark–Ocone | ✗ | — | |

**Seminarthemen:** kein Seminarthema (setzt das Itô-Integral voraus). Allenfalls: Orthogonalität der Hermite-Polynome bezüglich `gaussianReal 0 1` und Gaußsche Integration durch Teile (Stein-Identität `E[Z f(Z)] = E[f'(Z)]`) — leicht, nur eindimensional.

## Kap. 22: Skorohod embedding and functional convergence

| Resultat | Status | Mathlib | Bemerkung |
|---|---|---|---|
| Zentraler Grenzwertsatz (iid, reell) | ✓ | `ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum` (`Probability/CentralLimitTheorem.lean`) | iid, zentriert, Varianz 1; kein Lindeberg–Feller |
| Skorohod-Einbettung | ✗ | — | braucht starke Markov-Eigenschaft der BM |
| Donsker (funktionaler ZGWS) | ✗ | — | keine Lean-Formalisierung gefunden |
| Strassens funktionales LIL | ✗ | — | |
| Approximation von Irrfahrten durch BM | ✗ | — | |

**Seminarthemen aus diesem Kapitel:**
- *Lindeberg–Feller* (Dreiecksschema) aus Mathlibs Lévy-Stetigkeitssatz `ProbabilityMeasure.tendsto_iff_tendsto_charFun` — mittel bis schwer. Braucht: charakteristische Funktionen, Taylor-Abschätzung `|e^{ix} − 1 − ix + x²/2| ≤ min(|x|³/6, x²)`. Das ist Kapitel 6 bei Kallenberg, passt aber hierher als Vorstufe zu Donsker.
- *Endlichdimensionale Konvergenz für Donsker* — die interpolierte Irrfahrt konvergiert in den endlichdimensionalen Verteilungen gegen BM (aus ZGWS + Cramér–Wold, beides in Mathlib). Mittel. Die Straffheit in `C[0,1]` ist der eigentlich schwere Teil und gehört nicht in ein Seminar.

## Kap. 23: Convergence in distribution

| Resultat | Status | Mathlib | Bemerkung |
|---|---|---|---|
| Schwache Konvergenz, Charakterisierung über Integrale | ✓ | `MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto` (`MeasureTheory/Measure/ProbabilityMeasure.lean`) | |
| Portmanteau | ✓ | (T)⇒(C) `ProbabilityMeasure.limsup_measure_closed_le_of_tendsto`; (C)⇔(O) `limsup_measure_closed_le_iff_liminf_measure_open_ge`; (O)⇒(B) `tendsto_measure_of_null_frontier`; (B)⇒(C) `limsup_measure_closed_le_of_forall_tendsto_measure`; (O)⇒(T) `tendsto_of_forall_isOpen_le_liminf`; (C)⇒(T) `tendsto_of_forall_isClosed_limsup_le`; Lipschitz-Testfunktionen `tendsto_iff_forall_lipschitz_integral_tendsto` (alle `MeasureTheory/Measure/Portmanteau.lean`) | alle Implikationen vorhanden; die Docstring nennt für (C)⇒(T) einen veralteten Namen. Bedingungen an den Raum je Lemma prüfen (pseudo-metrisch bzw. `HasOuterApproxClosed`) |
| Straffheit | ✓ | `MeasureTheory.IsTightMeasureSet`, `isTightMeasureSet_iff_exists_isCompact_measure_compl_le` (`MeasureTheory/Measure/Tight.lean`); Kriterien in normierten Räumen `isTightMeasureSet_iff_tendsto_measure_norm_gt` (`MeasureTheory/Measure/TightNormed.lean`) | |
| Prokhorov | ✓ | `isCompact_closure_of_isTightMeasureSet` (T2-Raum), Umkehrung `isTightMeasureSet_of_isCompact_closure` (zweitabzählbar, vollständig metrisch) (`MeasureTheory/Measure/Prokhorov.lean`); `CompactSpace (ProbabilityMeasure E)` für kompaktes `E` | |
| Lévy–Prokhorov-Metrik | ✓ | `MeasureTheory.levyProkhorovEDist`, `levyProkhorovDist`, `LevyProkhorov.eq_convergenceInDistribution` (`MeasureTheory/Measure/LevyProkhorovMetric.lean`) | metrisiert schwache Konvergenz auf separablen Räumen; Vollständigkeit/Polnischsein von `ProbabilityMeasure Ω` nicht gefunden |
| Konvergenz in Verteilung (Zufallsvariablen) | ✓ | `MeasureTheory.TendstoInDistribution` (`MeasureTheory/Function/ConvergenceInDistribution.lean`) | |
| Continuous mapping | ✓ | `TendstoInDistribution.continuous_comp` | nur stetiges `g`, nicht „stetig fast überall bzgl. Grenzgesetz“ |
| in Wahrscheinlichkeit ⇒ in Verteilung, Slutsky | ✓ | `TendstoInMeasure.tendstoInDistribution`, `TendstoInDistribution.prodMk_of_tendstoInMeasure_const` | |
| Lévy-Stetigkeitssatz | ✓ | `ProbabilityMeasure.tendsto_iff_tendsto_charFun`, `tendstoInDistribution_iff_tendsto_charFun` (`MeasureTheory/Measure/LevyConvergence.lean`) | endlichdimensional |
| Cramér–Wold | ✓ | `ProbabilityTheory.tendstoInDistribution_iff_tendstoInDistribution_inner` (`Probability/CramerWold.lean`) | |
| Skorohod-Darstellung | ✗ | — | |
| Raum `D`, Skorohod-J1-Topologie, Aldous-Kriterium | ✗ | — | nur `IsCadlag` als Prädikat |
| Straffheit in `C` (Arzelà–Ascoli-Kriterium) | ◐ | `ArzelaAscoli.isCompact_closure_of_isClosedEmbedding` (`Topology/UniformSpace/Ascoli.lean`) | Arzelà–Ascoli vorhanden, probabilistisches Straffheitskriterium nicht |
| Vage Konvergenz, Helly | ✗ | — | |

**Seminarthemen aus diesem Kapitel:**
- *Skorohod-Darstellung auf ℝ* — Quantiltransformation: aus `μ_n ⇒ μ` folgt `F_n⁻¹(U) → F⁻¹(U)` f.s. für `U` gleichverteilt auf `(0,1)`. Mittel. Braucht: `ProbabilityTheory.cdf` (`Probability/CDF.lean`), Portmanteau, verallgemeinerte Inverse. Kein Gegenstück in Mathlib.
- *Continuous mapping für fast überall stetige Abbildungen* — `g` messbar, Unstetigkeitsmenge `μ`-Nullmenge. Mittel. Aufbauend auf Portmanteau (B)/(C), Abschluss-/Unstetigkeitsmengen.
- *Helly-Auswahlsatz für Verteilungsfunktionen* bzw. Herleitung aus Prokhorov — leicht bis mittel als Vortrag über den Mathlib-Beweis (Riesz–Markov–Kakutani in `Prokhorov.lean`), als Formalisierung mittel.
- *Vorstellung: der Portmanteau-Satz in Mathlib* — Vortrag mit Quelltextlesen, leicht.

## Kap. 24: Large deviations

| Resultat | Status | Mathlib | Bemerkung |
|---|---|---|---|
| Chernoff-Schranke | ✓ | `ProbabilityTheory.measure_ge_le_exp_mul_mgf`, `measure_ge_le_exp_cgf`, `measure_le_le_exp_cgf` (`Probability/Moments/Basic.lean`) | |
| mgf von Summen unabhängiger ZV | ✓ | `ProbabilityTheory.iIndepFun.mgf_sum` (`Probability/Moments/Basic.lean`) | |
| Exponentielles Kippen | ✓ | `MeasureTheory.Measure.tilted` (`MeasureTheory/Measure/Tilted.lean`); `integral_tilted_mul_self`, `variance_tilted_mul` (`Probability/Moments/Tilted.lean`) | genau das Werkzeug für die untere Schranke bei Cramér |
| Analytizität der mgf | ✓ | `Probability/Moments/MGFAnalytic.lean` | |
| Hoeffding, Azuma | ✓ | `ProbabilityTheory.measure_sum_ge_le_of_iIndepFun`, `measure_sum_ge_le_of_hasCondSubgaussianMGF` (`Probability/Moments/SubGaussian.lean`) | Konzentration, keine LDP |
| Legendre–Fenchel-Transformation | ✗ | — | kein `convexConjugate` gefunden |
| LDP (Definition), Ratenfunktion, Kontraktionsprinzip | ✗ | — | |
| Cramér | ✗ | — | obere Schranke ist mit Chernoff + iid fast fertig |
| Relative Entropie | ✓ | `InformationTheory.klDiv`, Gibbs-Ungleichung, Kettenregel `klDiv_compProd_eq_add` (`InformationTheory/KullbackLeibler/`) | extern (Statlib): f-, Rényi-, Hellinger-, Chernoff-Divergenzen, Bretagnolle–Huber; Pinsker fehlt in beiden |
| Sanov | ✗ | — | verwandt, extern (Statlib): asymptotische Testfehler über die Chernoff-Divergenz (`Statlib/Testing/Chernoff.lean`) |
| Gärtner–Ellis, Varadhan, Bryc | ✗ | — | |
| Schilder, Freidlin–Wentzell | ✗ | — | |

**Seminarthemen aus diesem Kapitel:**
- *Cramér, obere Schranke* — `limsup (1/n) log P(S_n ≥ n a) ≤ −I(a)` mit `I(a) = sup_t (t a − Λ(t))`. Leicht bis mittel. Braucht: `measure_ge_le_exp_cgf`, `iIndepFun.mgf_sum`; die Legendre-Transformation definiert man selbst (für dieses Ergebnis genügt das Supremum über `t ≥ 0`).
- *Cramér, untere Schranke* — per Kippen und schwachem Gesetz unter dem gekippten Maß. Schwer, aber realistisch für eine sehr gute Gruppe: alle Bausteine (`Measure.tilted`, `integral_tilted_mul_self`, Tschebyschow) sind da.
- *Definition des LDP und Kontraktionsprinzip* — LDP für Folgen von Wahrscheinlichkeitsmaßen auf topologischen Räumen definieren, gute Ratenfunktion (unterhalbstetig, kompakte Niveaumengen), Kontraktionsprinzip unter stetigen Abbildungen beweisen. Mittel; reine Topologie + Maßtheorie.
- *Sanov für endliche Alphabete* via Methode der Typen — mittel bis schwer; kombinatorisch (Multinomialkoeffizienten, Stirling ist in Mathlib), mit `klDiv`.

## Kap. 25: Stationary processes and ergodic theorems

| Resultat | Status | Mathlib | Bemerkung |
|---|---|---|---|
| Maßerhaltende Abbildungen | ✓ | `MeasureTheory.MeasurePreserving` (`Dynamics/Ergodic/MeasurePreserving.lean`) | |
| Stationäre Prozesse (Definition) | ✗ | — | nur indirekt über Shift + `MeasurePreserving` |
| Ergodizität, invariante Mengen | ✓ | `PreErgodic`, `Ergodic`, `QuasiErgodic`, `Ergodic.ae_eq_const_of_ae_eq_comp_ae` (`Dynamics/Ergodic/Ergodic.lean`, `Function.lean`) | |
| Ergodische Maße = Extrempunkte | ✓ | `Ergodic.iff_mem_extremePoints` (`Dynamics/Ergodic/Extreme.lean`) | |
| Ergodische Zerlegung | ✗ | — | nur Literaturhinweis in `Probability/Kernel/Deterministic.lean` |
| Poincaré-Wiederkehr | ✓ | `MeasurePreserving.conservative`, `Conservative.ae_mem_imp_frequently_image_mem` (`Dynamics/Ergodic/Conservative.lean`) | |
| Birkhoff-Summen | ✓ | `birkhoffSum`, `birkhoffAverage` (`Dynamics/BirkhoffSum/`) | |
| Mittelergodensatz (von Neumann) | ◐ | `ContinuousLinearMap.tendsto_birkhoffAverage_orthogonalProjection` (`Analysis/InnerProductSpace/MeanErgodic.lean`) | für Kontraktionen im Hilbertraum; Spezialisierung auf den Koopman-Operator in L² fehlt (`Lp.compMeasurePreserving` existiert als Baustein) |
| Maximaler Ergodensatz | ✗ | — | extern Birkhoff |
| Birkhoff (punktweise) | ✗ | — | extern: `birkhoffErgodicTheorem` in [lucasvreis/BirkhoffErgodicThm](https://github.com/lucasvreis/BirkhoffErgodicThm) |
| Fekete-Lemma | ✓ | `Subadditive.tendsto_lim` (`Analysis/Subadditive.lean`) | reelle Folgen, nach unten beschränkt |
| Kingman (subadditiv) | ✗ | — | |
| Ergodische Beispiele | ✓ | `ergodic_add_left` (`Dynamics/Ergodic/AddCircleAdd.lean`), `ergodic_nsmul` (`Dynamics/Ergodic/AddCircle.lean`) | Rotationen, Verdopplung auf dem Kreis |
| Mischungseigenschaften | ✗ | — | |
| Shannon–McMillan–Breiman | ✗ | — | |

**Seminarthemen aus diesem Kapitel:**
- *Mittelergodensatz für maßerhaltende Abbildungen* — Koopman-Operator `f ↦ f ∘ T` auf `L²(μ)` als Isometrie, dann `tendsto_birkhoffAverage_orthogonalProjection` anwenden; Projektion = bedingter Erwartungswert bzgl. der invarianten σ-Algebra. Leicht bis mittel; sehr gut abgegrenzt.
- *Kingmans subadditiver Ergodensatz* — mittel bis schwer. Voraussetzung: punktweiser Birkhoff (extern) oder ein direkter Beweis (Steele 1989). Als Einstieg: Fekete ist in Mathlib, der „deterministische Teil“ also vorhanden.
- *Punktweiser Ergodensatz: Vorstellung und Portierung* — das externe Projekt auf aktuelles Mathlib heben und vorstellen. Mittel; Lerneffekt eher Engineering.
- *Mischen ⇒ ergodisch* — Definition starkes/schwaches Mischen und die Implikationen. Leicht.

## Kap. 26: Ergodic properties of Markov processes

| Resultat | Status | Mathlib | Bemerkung |
|---|---|---|---|
| Markov-Kerne, Komposition | ✓ | `ProbabilityTheory.Kernel`, `IsMarkovKernel` (`Probability/Kernel/`) | |
| Markov-Kette als Prozess (Ionescu-Tulcea) | ✓ | `ProbabilityTheory.Kernel.traj` (`Probability/Kernel/IonescuTulcea/Traj.lean`) | |
| Invariante Maße | ◐ | `ProbabilityTheory.Kernel.Invariant` (`Probability/Kernel/Invariance.lean`) | nur Definition und Grundlemmata |
| φ-Irreduzibilität | ◐ | `ProbabilityTheory.Kernel.IsIrreducible` (`Probability/Kernel/Irreducible.lean`) | nur Definition + Monotonie |
| Rekurrenz/Transienz, Harris-Rekurrenz | ✗ | — | |
| Konvergenz in Totalvariation, Kopplung | ✗ | — | |
| Ergodensatz für Markov-Ketten | ✗ | — | |
| Feller-Prozesse, Halbgruppen | ✗ | — | |

**Seminarthemen aus diesem Kapitel:**
- *Endliche Markov-Ketten: Konvergenz gegen die stationäre Verteilung* — für irreduzible aperiodische Übergangsmatrizen auf endlichem Raum, per Kopplung oder Doeblin-Bedingung (Kontraktion in Totalvariation). Mittel. Braucht: Matrizen bzw. `Kernel` auf `Fin n`, Banachscher Fixpunktsatz (in Mathlib).
- *Existenz invarianter Maße für Feller-Kerne auf kompakten Räumen* (Krylov–Bogolyubov) — mittel; aufbauend auf `CompactSpace (ProbabilityMeasure E)` aus `Prokhorov.lean` und Cesàro-Mitteln.

## Kap. 27: Symmetric distributions and predictable maps

| Resultat | Status | Mathlib | Bemerkung |
|---|---|---|---|
| Austauschbare / kontrahierbare Folgen (Definition) | ✗ | — | extern Exch |
| de Finetti (–Ryll-Nardzewski) | ✗ | — | extern Exch, alle drei Beweise |
| Kolmogorovs 0-1-Gesetz | ✓ | `ProbabilityTheory.measure_zero_or_one_of_measurableSet_limsup_atTop` (`Probability/Independence/ZeroOne.lean`) | |
| Hewitt–Savage 0-1-Gesetz | ✗ | — | ob Exch es enthält, nicht geprüft |
| Bühlmann (stetige Zeit), austauschbare Zuwächse | ✗ | — | |
| Predictable sampling / predictable mapping | ✗ | — | |
| Ballot-Satz, Sparre-Andersen | ✗ | — | (Ballot-Problem nur im Mathlib-*Archive*, nicht in Mathlib) |

**Seminarthemen aus diesem Kapitel:**
- *de Finetti für {0,1}-Folgen* über das Hausdorffsche Momentenproblem bzw. den elementaren Beweis mit Urnenziehen — mittel. Lohnend auch als Vergleich mit Exch (dort die allgemeine Fassung).
- *Hewitt–Savage 0-1-Gesetz* — mittel. Braucht: Produktmaße `Measure.infinitePi` (`Probability/ProductMeasure.lean`), Approximation messbarer Mengen durch Zylindermengen, endliche Permutationen.
- *Vorstellung: Exch* — drei Beweise eines Satzes in Lean, ein guter Vortrag über Beweisarchitektur. Leicht bis mittel.

## Kap. 28: Multi-variate arrays and symmetries

| Resultat | Status | Mathlib | Bemerkung |
|---|---|---|---|
| Gemeinsam/getrennt austauschbare Arrays | ✗ | — | |
| Aldous–Hoover-Darstellung | ✗ | — | |
| Rotierbare Arrays | ✗ | — | |

Kein Seminarthema.

## Kap. 29: Local time, excursions, and additive functionals

| Resultat | Status | Mathlib | Bemerkung |
|---|---|---|---|
| Lokalzeit, Tanaka-Formel | ✗ | — | |
| Okkupationsdichte | ✗ | — | |
| Exkursionstheorie (Itô) | ✗ | — | |
| Ray–Knight | ✗ | — | |
| Additive Funktionale, Revuz-Maß | ✗ | — | |

Kein Seminarthema. (Diskretes Analogon denkbar: Lokalzeit der einfachen Irrfahrt, aber ohne Bezug zum Kapitelinhalt.)

## Kap. 30: Random measures, smoothing and scattering

| Resultat | Status | Mathlib | Bemerkung |
|---|---|---|---|
| Poisson-Verteilung | ✓ | `Probability/Distributions/Poisson/` | |
| Zufallsmaße, Punktprozesse | ✗ | — | Kernel als messbare Abbildung in Maße vorhanden (`Probability/Kernel/Basic.lean`), Giry-Monade (`MeasureTheory/Measure/GiryMonad.lean`) |
| Poisson-Prozess / Poisson-Zufallsmaß | ✗ | — | |
| Laplace-Funktional, Cox-Prozesse, Ausdünnung | ✗ | — | |
| Konvergenz von Zufallsmaßen | ✗ | — | |

**Seminarthema:**
- *Poissonsches Zufallsmaß mit endlichem Intensitätsmaß* — Konstruktion `N = ∑_{i ≤ K} δ_{X_i}` mit `K ~ Poisson(μ(S))`, `X_i` iid `μ/μ(S)`; zeigen, dass `N(A)` Poisson-verteilt ist und `N(A), N(B)` für disjunkte `A, B` unabhängig sind. Mittel. Braucht: Poissonverteilung, Unabhängigkeit, erzeugende Funktionen.

## Kap. 31: Palm and Gibbs kernels, local approximation

| Resultat | Status | Mathlib | Bemerkung |
|---|---|---|---|
| Disintegration, bedingte Kerne | ✓ | `ProbabilityTheory.Kernel.condKernel` (`irreducible_def`), `Kernel.disintegrate` (`Probability/Kernel/Disintegration/`) | Baustein für Palm-Kerne |
| Kern-Radon-Nikodym | ✓ | `Probability/Kernel/RadonNikodym.lean` | zitiert Kallenberg, *Random Measures*, Thm. 1.28 |
| Campbell-Maß, Palm-Verteilung | ✗ | — | |
| Gibbs-Kerne, DLR-Gleichungen | ✗ | — | |
| Mecke-Formel | ✗ | — | |

Kein Seminarthema (setzt Kap. 30 voraus).

## Kap. 32: Stochastic equations and martingale problems

| Resultat | Status | Mathlib | Bemerkung |
|---|---|---|---|
| Grönwall, Picard–Lindelöf (deterministisch) | ✓ | `Analysis/ODE/Gronwall.lean`, `Analysis/ODE/PicardLindelof.lean` | |
| Starke Lösungen (Lipschitz) | ✗ | — | braucht Itô-Integral |
| Schwache Lösungen, Yamada–Watanabe | ✗ | — | |
| Martingalproblem, Stroock–Varadhan | ✗ | — | |

Kein Seminarthema.

## Kap. 33: One-dimensional SDEs and diffusions

| Resultat | Status | Mathlib | Bemerkung |
|---|---|---|---|
| Engelbert–Schmidt | ✗ | — | |
| Skalenfunktion, Speed-Maß | ✗ | — | |
| Feller-Randklassifikation | ✗ | — | |

Kein Seminarthema. Am nächsten dran: Ruinwahrscheinlichkeiten der Irrfahrt über die diskrete Skalenfunktion (harmonische Funktion der Kette), elementar.

## Kap. 34: PDE connections and potential theory

| Resultat | Status | Mathlib | Bemerkung |
|---|---|---|---|
| Harmonische Funktionen | ◐ | `Analysis/InnerProductSpace/Harmonic/Basic.lean` | analytische Seite, ohne Wahrscheinlichkeitstheorie |
| Feynman–Kac | ✗ | — | |
| Dirichlet-Problem via BM, harmonisches Maß | ✗ | — | |
| Green-Funktion, Kapazitäten | ✗ | — | extern BM: Choquet-Kapazitäten (`Choquet/Capacity.lean`), nur als Werkzeug für den Début-Satz |

Kein Seminarthema. Diskretes Analogon (Dirichlet-Problem auf endlichen Graphen per Irrfahrt) wäre leicht, hat aber mit dem Kapitel wenig zu tun.

## Kap. 35: Stochastic differential geometry

| Resultat | Status | Mathlib | Bemerkung |
|---|---|---|---|
| Riemannsche Mannigfaltigkeiten | ◐ | `IsRiemannianManifold` (Typklasse, `Geometry/Manifold/Riemannian/Basic.lean`) | Grundstruktur |
| Stratonovich-SDEs auf Mannigfaltigkeiten | ✗ | — | |
| Martingale auf Mannigfaltigkeiten, BM auf Riemannschen Mannigfaltigkeiten | ✗ | — | |

Kein Seminarthema.

## Zusammenfassung

### Kap. 1–7

- Kap. 1–2 (Maß- und Integrationstheorie) sind praktisch vollständig in Mathlib, oft allgemeiner als im Buch (s-endliche Maße, Banach-wertige Integrale, signierte Maße). Seminarthemen dort sind nur vom Typ (b).
- Kap. 3: Kerne, Kernprodukt, Desintegration und Haar-Maß sind gut abgedeckt; invariante Maße auf homogenen Räumen und invariante Desintegration fehlen.
- Kap. 4: Unabhängigkeit, 0-1-Gesetz von Kolmogorov, Borel–Cantelli, unendliche Produkte und das Randomisierungslemma sind da; Hewitt–Savage fehlt, Kolmogorov-Fortsetzung und Kolmogorov–Chentsov liegen nur extern (brownian-motion) vor.
- Kap. 5: SLLN (Etemadi, Banach-wertig), Konvergenzbegriffe, Portmanteau und Slutsky sind da. Die klassische Reihentheorie (Kolmogorov-Kriterium, Drei-Reihen-Satz, Lévys Äquivalenz), Marcinkiewicz–Zygmund, Glivenko–Cantelli und Skorokhod fehlen ganz. Hier liegen die besten (a)-Themen.
- Kap. 6: ch.F., Eindeutigkeit, Lévy-Konvergenz, Cramér–Wold, Prokhorov und der ZGS (eindimensional, i.i.d.) sind da. Es fehlen Lindeberg–Feller, der mehrdimensionale ZGS (mit Cramér–Wold fast geschenkt) und ein echter Poisson-Grenzwertsatz für Nullfelder.
- Kap. 7 fehlt vollständig: keine unbegrenzte Teilbarkeit, keine Lévy–Khintchine-Formel, keine stabilen Gesetze. Kleine Einstiegsthemen (Definition, zusammengesetzte Poisson-Verteilung) sind machbar, der Hauptsatz nicht.

### Kap. 8–17

- **Gut abgedeckt** ist Kap. 8: bedingter Erwartungswert, bedingte Verteilung,
  Disintegration, bedingte Unabhängigkeit und Ionescu-Tulcea, meist in voller Allgemeinheit
  (standard-Borel). Nur der Transfersatz fehlt, und der Kolmogorovsche Erweiterungssatz
  steht erst in Mathlib-master, nicht in v4.34.
- **Martingale in diskreter Zeit** (Kap. 9) sind solide: Optional Sampling für beschränkte
  Stoppzeiten, Maximalungleichung, Upcrossings, Konvergenz f.s. und in L¹, Lévys Aufwärtssatz,
  Doob-Zerlegung. Es fehlen Doobs L^p-Ungleichung, L^p-Konvergenz, Rückwärtsmartingale und
  alles in stetiger Zeit.
- **Gaußprozesse und Prä-Brownsche Bewegung** (Kap. 14) sind in Mathlib definiert und gut
  ausgebaut; Existenz, Kolmogorov–Chentsov, Hölder-Stetigkeit und Blumenthal liegen
  sorry-frei im externen BM-Projekt und werden nach Mathlib migriert.
- **Große Lücken**: Markov-Ketten jenseits von Kernen, Chapman–Kolmogorov und Definitionen
  (Kap. 11), Irrfahrten und Erneuerungstheorie (Kap. 12), Sprungprozesse und
  Verzweigungsprozesse (Kap. 13), Poisson-Prozesse und Zufallsmaße (Kap. 15), Lévy-Prozesse
  (Kap. 16), Feller-Halbgruppen (Kap. 17). Kap. 10 (Doob–Meyer, vorhersagbare Zeiten) gibt es
  nur extern.
- **Für das Seminar** sind die Kapitel 11–13 und 15 am ergiebigsten: wenig Mathlib-Bestand,
  aber kleine, klar abgegrenzte Sätze (Ehrenfest, Gambler's ruin, Galton–Watson,
  Ausdünnung), die auf vorhandener Infrastruktur (`exists_iid`, Kerne, Martingale,
  `poissonMeasure`, `expMeasure`) aufbauen.
- **Externe Suche**: Für Markov-Ketten (abzählbar), Galton–Watson, Poisson- und
  Lévy-Prozesse habe ich kein fertiges Lean-Projekt gefunden. StochBench (arXiv:2609.09264)
  ist eine Sammlung von Aussagen, keine Bibliothek.

### Kap. 18–35

- Mathlib deckt **Kap. 23 (Konvergenz in Verteilung)** nahezu vollständig ab: Portmanteau, Prokhorov, Lévy–Prokhorov, Slutsky, Lévy-Stetigkeit, Cramér–Wold. Es fehlen Skorohod-Darstellung, der Raum `D` und Straffheitskriterien in Funktionenräumen.
- **Kap. 25** hat das Gerüst (Ergodizität, Poincaré, Fekete, von Neumann im Hilbertraum), aber keinen punktweisen Birkhoff und keinen Kingman — die ergiebigste Quelle für mittelschwere Seminarthemen.
- **Kap. 24**: Chernoff, Kippen und KL-Divergenz sind da, keine LDP-Theorie. Cramér (obere, dann untere Schranke) ist das naheliegendste Thema.
- **Kap. 18–20**: Mathlib hat Definition und Grundeigenschaften der BM, Lokalisierung, vorhersehbare σ-Algebra; Existenz, Doob–Meyer, QV und Itô liegen extern (BM-Projekt, MathFin). Für Studierende eignen sich nur elementare Teilstücke (QV in L², diskretes Integral, Gauß-Tail für das LIL).
- **Kap. 27**: de Finetti ist extern vollständig (Exch); Hewitt–Savage und de Finetti für {0,1} sind gute Seminarthemen.
- **Kap. 21, 28–35** fehlen praktisch ganz und sind für ein Seminar nach einer einsemestrigen Lean-Vorlesung zu weit weg; Ausnahme ist das Poissonsche Zufallsmaß mit endlicher Intensität (Kap. 30).
- Top-Empfehlungen (machbar, klar abgegrenzt): Cramér obere Schranke; Mittelergodensatz für maßerhaltende Abbildungen; Skorohod-Darstellung auf ℝ; QV der BM in L²; Hewitt–Savage; Poissonsches Zufallsmaß; endliche Markov-Ketten (Doeblin).
