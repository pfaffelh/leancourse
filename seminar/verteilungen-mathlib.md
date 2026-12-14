# Forbes et al., *Statistical Distributions*, gegen Mathlib

**Buch:** C. Forbes, M. Evans, N. Hastings, B. Peacock, *Statistical Distributions*, 4. Aufl., Wiley 2011 (ISBN 978-0-470-39063-4).
**Verteilungsliste:** aus dem Inhaltsverzeichnis des Buchs selbst (Leseprobe mit Titelei und Inhaltsverzeichnis S. vii–xv): <https://content.e-bookshelf.de/media/reading/L-576514-e4fc645f7e.pdf>. Die Wiley-Seite antwortet automatisierten Abrufen mit 403. Johnson/Kotz/Balakrishnan wurde **nicht** gebraucht.
**Mathlib:** lokaler Checkout `.lake/packages/mathlib/Mathlib` (Lean v4.34, Stand Herbst 2026). Alle Pfade unten sind relativ zu `Mathlib/`. Jeder genannte Name steht so im Quelltext.

Die Kapitel 7–47 enthalten 38 Verteilungen. Kapitel 14 (empirische Verteilungsfunktion), 18 (Exponentialfamilie) und 38 (Warteschlangenformeln) sind keine einzelnen Verteilungen; sie stehen am Ende der Tabelle.

Legende: ✓ vorhanden, ◐ teilweise bzw. nur indirekt, ✗ fehlt. Abkürzungen für Pfade: `PD/` = `Probability/Distributions/`, `PMF/` = `Probability/ProbabilityMassFunction/`.

## 1. Verteilungen

### Diskret (9)

| Verteilung (Kap.) | Definition (Lean-Name, Datei) | W-Maß | Momente | char. Fkt./MGF | Bemerkung |
|---|---|---|---|---|---|
| Bernoulli (7) | ✓ `bernoulliMeasure` (Notation `Ber(x, y, p)`, allgemeine Zweipunktverteilung), `PD/Bernoulli.lean`; `PMF.bernoulli` in `PMF/Constructions.lean` ist **deprecated** (seit 2026-04-07) | ✓ Instanz in `PD/Bernoulli.lean:144` | ✓ `integral_bernoulliMeasure` (beliebiges `f`); Varianz ✓ `variance_of_ae_eq_zero_or_one`, `PD/TwoValued.lean` (für 0/1-wertige Zufallsvariablen) | ✗ | `hasLaw_indicator_bernoulliMeasure`: Indikator ist Bernoulli. Mengenwertige Variante `setBernoulli`, `PD/SetBernoulli.lean`. |
| Binomial (9) | ✓ `binomial` (Notation `Bin(n, p)`, definiert als `setBer(Iio n, p).map ncard`), `PD/Binomial.lean`; `PMF.binomial` in `PMF/Binomial.lean` deprecated | ✓ `isProbabilityMeasure_binomial` | Erwartung ✓ `integral_of_hasLaw_binomial` (`= p * n`); **Varianz ✗**, obwohl der Datei-Docstring "expectation and variance" verspricht | ✗ | `binomial_one_eq_bernoulliMeasure`, `binomial_eq_sum_dirac`. Summe unabhängiger Bernoulli steckt nur in der Definition (über `setBernoulli`), nicht als Satz über `X₁ + … + Xₙ`. |
| Geometrisch (23) | ✓ `geometricMeasure` (auf ℕ, Anzahl Misserfolge), `geometricPMF`, `geometricPMFReal`, `PD/Geometric.lean` | ✓ `isProbabilityMeasure_geometricMeasure` | ◐ nur `integral_geometricMeasure` (Integral als Reihe); keine geschlossene Form `(1-p)/p`; Varianz ✗ | ✗ | Gedächtnislosigkeit ✗. |
| Hypergeometrisch (24) | ✗ | – | – | – | Nur die Kombinatorik: Vandermonde `Nat.add_choose_eq`, `Data/Nat/Choose/Vandermonde.lean`. Auch negative und verallgemeinerte hypergeometrische Verteilung ✗ (`Analysis/SpecialFunctions/OrdinaryHypergeometric.lean` ist die Reihe ₂F₁, keine Verteilung). |
| Logarithmische Reihe (27) | ✗ | – | – | – | |
| Negativ binomial (32) | ✗ | – | – | – | |
| Poisson (35) | ✓ `poissonMeasure` (Notation `Po(r)`), `poissonPMF`, `poissonPMFReal`, `PD/Poisson/Basic.lean` | ✓ Instanz `PD/Poisson/Basic.lean:68`, `hasSum_one_poissonMeasure` | ◐ `integral_poissonMeasure` (Integral als Reihe); `E = r` und `Var = r` nicht als Satz | ✓ `charFun_map_cast_poissonMeasure`; MGF ✗ | Faltung ✓ (siehe Abschnitt 2). |
| Potenzreihenverteilung (37) | ✗ | – | – | – | |
| Diskret gleichverteilt (41) | ✓ `PMF.uniformOfFinset`, `PMF.uniformOfFintype`, `PMF.ofMultiset` (`PD/Uniform.lean`); `uniformOn` = `Measure.count[|s]` (`Probability/UniformOn.lean`) | ✓ `isProbabilityMeasure_uniformOn`; PMF per Konstruktion | ✗ | ✗ | Docstring von `PD/Uniform.lean`: die beiden Begriffe sollen "in the future" vereinheitlicht werden. |

### Stetig, univariat (25)

| Verteilung (Kap.) | Definition (Lean-Name, Datei) | W-Maß | Momente | char. Fkt./MGF | Bemerkung |
|---|---|---|---|---|---|
| Beta (8) | ✓ `betaPDFReal`, `betaPDF`, `betaMeasure`, Normierung `beta` (über `Real.Gamma`), `PD/Beta.lean` | ✓ `isProbabilityMeasureBeta`, `lintegral_betaPDF_eq_one` | ✗ | ✗ | `beta_eq_betaIntegralReal` verbindet mit `Complex.betaIntegral`. Invertierte, nichtzentrale Beta, Beta-Binomial (8.5–8.7) ✗. |
| Cauchy (10) | ✓ `cauchyPDFReal`, `cauchyPDF`, `cauchyMeasure`, `PD/Cauchy.lean` | ✓ `instIsProbabilityMeasure_cauchyMeasure`, `integral_cauchyPDFReal_eq_one` | ✗ (auch die Nicht-Integrierbarkeit von `id` ist nicht bewiesen) | ✗ | |
| Chi-Quadrat (11) | ✗ | – | – | – | Ließe sich als `gammaMeasure (k/2) (1/2)` schreiben; kein Name, kein Satz. Chi-Verteilung (11.3) ✗. |
| Chi-Quadrat nichtzentral (12) | ✗ | – | – | – | |
| Erlang (15) | ◐ nur als `gammaMeasure n r` mit natürlichem `n` | ◐ (über Gamma) | ✗ | ✗ | Kein eigener Name. |
| Error / verallg. Normal (16) | ✗ | – | – | – | Normierung über `integral_rpow_mul_exp_neg_rpow` (`MeasureTheory/Integral/Gamma.lean`) wäre vorhanden. |
| Exponential (17) | ✓ `exponentialPDFReal` (definiert als `gammaPDFReal 1 r`), `exponentialPDF`, `expMeasure`, `PD/Exponential.lean` | ✓ `isProbabilityMeasure_expMeasure` | ✗ | ✗ | CDF ✓ `cdf_expMeasure_eq` (`1 - exp (-(r * x))`). Gedächtnislosigkeit ✗. |
| Gumbel / Extremwert (19) | ✗ | – | – | – | |
| F (20) | ✗ | – | – | – | |
| F nichtzentral (21) | ✗ | – | – | – | |
| Gamma (22) | ✓ `gammaPDFReal`, `gammaPDF`, `gammaMeasure` (Form `a`, Rate `r`), `PD/Gamma.lean` | ✓ `isProbabilityMeasure_gammaMeasure`, `lintegral_gammaPDF_eq_one` | ✗ (aber `Real.integral_rpow_mul_exp_neg_mul_Ioi` in `Analysis/SpecialFunctions/Gamma/Basic.lean` liefert sie fast direkt) | ✗ | CDF nur als Integral: `cdf_gammaMeasure_eq_integral`. Invertierte, Normal-Gamma, verallgemeinerte Gamma ✗. |
| Inverse Gauß / Wald (25) | ✗ | – | – | – | |
| Laplace (26) | ✗ | – | – | – | |
| Logistisch (28) | ✗ | – | – | – | |
| Lognormal (29) | ✗ | – | – | – | Natürlich wäre `(gaussianReal μ v).map Real.exp`; kein Name. |
| Normal (33) | ✓ `gaussianPDFReal`, `gaussianPDF`, `gaussianReal`, `PD/Gaussian/Real.lean`; allgemein `IsGaussian` (Banachraum), `PD/Gaussian/Basic.lean` | ✓ `instIsProbabilityMeasureGaussianReal`, `integral_gaussianPDFReal_eq_one` | ✓ `integral_id_gaussianReal`, `variance_id_gaussianReal`, alle Momente endlich `memLp_id_gaussianReal` | ✓ `charFun_gaussianReal`, `mgf_gaussianReal`, `complexMGF_gaussianReal`, `cgf_gaussianReal` | Affine Bilder ✓ (`gaussianReal_map_const_mul`, `gaussianReal_map_add_const`, `gaussianReal_map_linearMap`, …). Fernique-Satz `PD/Fernique.lean`, `PD/Gaussian/Fernique.lean`. Gestutzte Normalverteilung (33.4) ✗. |
| Pareto (34) | ✓ `paretoPDFReal`, `paretoPDF`, `paretoMeasure`, `PD/Pareto.lean` | ✓ `isProbabilityMeasure_paretoMeasure` | ✗ | ✗ | CDF als Integral `cdf_paretoMeasure_eq_integral`. |
| Potenzfunktion (36) | ✗ | – | – | – | |
| Rayleigh (39) | ✗ | – | – | – | Polarkoordinaten vorhanden: `integral_comp_polarCoord_symm`, `Analysis/SpecialFunctions/PolarCoord.lean`. |
| Stetig gleichverteilt (40) | ◐ nur das Prädikat `IsUniform X s P μ` (Bildmaß = `μ[|s]`), `PD/Uniform.lean`; kein Maß "U(a, b)" mit Namen | ✓ `IsUniform.isProbabilityMeasure` | ◐ `IsUniform.integral_eq` (allgemeine Formel `(volume s)⁻¹ * ∫ x in s, x`), nicht `(a+b)/2`; Varianz ✗ | ✗ | `IsUniform.hasPDF`, `IsUniform.pdf_eq`, `uniformPDF`. |
| Student t (42) | ✗ | – | – | – | |
| Student t nichtzentral (43) | ✗ | – | – | – | |
| Dreieck (44) | ✗ | – | – | – | |
| von Mises (45) | ✗ | – | – | – | |
| Weibull (46) | ✗ | – | – | – | Normierung = `integral_rpow_mul_exp_neg_rpow` (`MeasureTheory/Integral/Gamma.lean`). |

### Multivariat (4)

| Verteilung (Kap.) | Definition (Lean-Name, Datei) | W-Maß | Momente | char. Fkt./MGF | Bemerkung |
|---|---|---|---|---|---|
| Dirichlet (13) | ✗ | – | – | – | Kein Lebesgue-Maß auf dem Simplex mit Namen. Dirichlet-Multinomial ✗. |
| Multinomial (30) | ✗ | – | – | – | Kombinatorik vorhanden: `Nat.multinomial`, Multinomialsatz `Finset.sum_pow`, `Data/Nat/Choose/Multinomial.lean`. |
| Multivariat normal (31) | ✓ `multivariateGaussian μ S` (auf `EuclideanSpace ℝ ι`, als Bild von `stdGaussian` unter `x ↦ μ + √S x`), `PD/Gaussian/Multivariate.lean` | ✓ `isProbabilityMeasure_stdGaussian`; `isGaussian_multivariateGaussian` + `IsGaussian.toIsProbabilityMeasure` | ✓ `integral_id_multivariateGaussian`, `covarianceBilin_multivariateGaussian` (`x ⬝ᵥ S *ᵥ y`), `variance_eval_multivariateGaussian` | ✓ `charFun_multivariateGaussian`, `charFun_stdGaussian` | Dichte bei positiv definitem `S` ✗. Marginalen ✓ `measurePreserving_eval_multivariateGaussian`, `measurePreserving_restrict₂_multivariateGaussian`. |
| Wishart (47) | ✗ | – | – | – | |

### Kapitel ohne einzelne Verteilung

| Kapitel | Status | Bemerkung |
|---|---|---|
| Empirische Verteilungsfunktion (14) | ✗ | Kein empirisches Maß, kein Glivenko–Cantelli. `cdf` und `Measure.eq_of_cdf` gibt es (`Probability/CDF.lean`). |
| Exponentialfamilie (18) | ◐ | `Measure.tilted` (`MeasureTheory/Measure/Tilted.lean`, Docstring: "natural exponential family"), `integral_tilted_mul_self` (`= deriv (cgf X μ) t`) und `variance_tilted_mul` in `Probability/Moments/Tilted.lean`. Kein Begriff "Exponentialfamilie". |
| Warteschlangen (38) | ✗ | |

## 2. Beziehungen zwischen Verteilungen

| Aussage | Status | Lean-Name (Datei) | Bemerkung |
|---|---|---|---|
| Po(r₁) ∗ Po(r₂) = Po(r₁ + r₂) | ✓ | `poissonMeasure_conv_poissonMeasure`, `IndepFun.hasLaw_add_poissonMeasure` (`PD/Poisson/Basic.lean`) | Beweis über `Measure.ext_of_charFun`. |
| N(m₁,v₁) ∗ N(m₂,v₂) = N(m₁+m₂, v₁+v₂) | ✓ | `gaussianReal_conv_gaussianReal`, `gaussianReal_add_gaussianReal_of_indepFun` (`PD/Gaussian/Real.lean`); allgemein `isGaussian_conv` (`PD/Gaussian/Basic.lean`) | |
| Binomial → Poisson | ◐ | `binomial_tendsto_poissonPMFReal_atTop` (`PD/Poisson/PoissonLimitThm.lean`) | Punktweise Konvergenz der Gewichte, nicht als `TendstoInDistribution`. Benutzt das deprecated `PMF.binomial`. |
| Bin(1, p) = Bernoulli | ✓ | `binomial_one_eq_bernoulliMeasure` (`PD/Binomial.lean`) | |
| Summe von n unabh. Bernoulli ist Bin(n, p) | ◐ | Definition von `binomial` über `setBernoulli` | Als Satz über `∑ Xᵢ` mit `iIndepFun` ✗. |
| Bin(n₁, p) ∗ Bin(n₂, p) = Bin(n₁+n₂, p) | ✗ | – | |
| Exponential = Gamma(1, r) | ✓ (per Definition) | `exponentialPDFReal r x := gammaPDFReal 1 r x` (`PD/Exponential.lean`) | Auf Maßebene kein eigener Satz `expMeasure r = gammaMeasure 1 r`. |
| Γ(a, r) ∗ Γ(b, r) = Γ(a+b, r); Summe von Exponentialen ist Erlang | ✗ | – | |
| χ²ₖ = Γ(k/2, 1/2); Z² ~ χ²₁ | ✗ | – | `Real.Gamma_one_half_eq` (√π) vorhanden. |
| Gedächtnislosigkeit Exponential | ✗ | – | Aus `cdf_expMeasure_eq` in wenigen Zeilen. |
| Gedächtnislosigkeit geometrisch | ✗ | – | Aus `geometricMeasure_real_singleton`. |
| Charakterisierung durch Gedächtnislosigkeit | ✗ | – | |
| Beta–Gamma: X/(X+Y) ~ Beta für unabh. Gamma | ✗ | – | Nur Funktionsebene: `Complex.Gamma_mul_Gamma_eq_betaIntegral` (`Analysis/SpecialFunctions/Gamma/Beta.lean`), `beta_eq_betaIntegralReal`. |
| Ordnungsstatistiken von U(0,1) sind Beta | ✗ | – | Ordnungsstatistiken gibt es nicht. |
| t = Z / √(χ²/k), F = (χ²₁/k₁)/(χ²₂/k₂) | ✗ | – | |
| Cauchy = Quotient zweier unabh. N(0,1) | ✗ | – | |
| Mittel unabh. Cauchy ist Cauchy | ✗ | – | Char. Funktion von Cauchy fehlt. |
| Lognormal = exp(Normal) | ✗ | – | |
| Lineare Bilder Gaußscher Maße sind Gaußsch | ✓ | Instanzen `isGaussian_map`, `isGaussian_map_equiv` (`PD/Gaussian/Basic.lean`); `gaussianReal_map_linearMap` (`PD/Gaussian/Real.lean`) | |
| A·N(μ, S) = N(Aμ, A S Aᵀ) explizit | ◐ | `covarianceBilin_map` (`Probability/Moments/CovarianceBilin.lean`), `stdGaussian_map` (nur Isometrien) | Keine Gleichung mit `multivariateGaussian` auf beiden Seiten. |
| Gaußsch + unkorreliert ⇒ unabhängig | ✓ | `HasGaussianLaw.indepFun_of_covariance_eq_zero`, `HasGaussianLaw.iIndepFun_of_covariance_eq_zero` (`PD/Gaussian/HasGaussianLaw/Independence.lean`) | |
| Standardisierte Summen → N(0,1) (ZGWS) | ✓ | `tendstoInDistribution_inv_sqrt_mul_sum_sub` (`Probability/CentralLimitTheorem.lean`) | de Moivre–Laplace als Korollar ✗. |
| Dichte einer Summe unabh. Zufallsvariablen = Faltung der Dichten | ✓ | `IndepFun.pdf_mul_eq_mlconvolution_pdf` mit `@[to_additive]` (`Probability/Density.lean`) | Der additive Name wird von `to_additive` erzeugt und steht nicht ausgeschrieben im Quelltext. |

## Seminarthemen

Grundlagen, die vorhanden sind (alle geprüft): Faltung von Maßen `Measure.conv` (Notation `∗`, `MeasureTheory/Group/Convolution.lean`); `charFun_conv` und `Measure.ext_of_charFun` (`MeasureTheory/Measure/CharacteristicFunction/Basic.lean`); `IndepFun.mgf_add` (`Probability/Moments/Basic.lean`); `Measure.ext_of_complexMGF_eq` (`Probability/Moments/ComplexMGF.lean`); `IndepFun.variance_add` (`Probability/Moments/Variance.lean`); Dichtetransformation `integral_image_eq_integral_abs_deriv_smul` (`MeasureTheory/Function/JacobianOneDim.lean`) und `lintegral_image_eq_lintegral_abs_det_fderiv_mul` (`MeasureTheory/Function/Jacobian.lean`); `HasPDF`, `pdf`, `map_eq_withDensity_pdf` (`Probability/Density.lean`); `Real.Gamma`, `Real.Gamma_add_one`, `Real.Gamma_nat_eq_factorial`, `Real.Gamma_one_half_eq`; `Complex.betaIntegral`; `integral_rpow_mul_exp_neg_rpow`; Lévy-Stetigkeitssatz `tendstoInDistribution_iff_tendsto_charFun` (`MeasureTheory/Measure/LevyConvergence.lean`); Posterior-Kern `posterior` (`Probability/Kernel/Posterior.lean`).

Es fehlt: Quantilfunktion / verallgemeinerte Inverse der CDF (kein Treffer für "quantile"), Ordnungsstatistiken, empirisches Maß.

1. **Momente der Standardverteilungen.** Erwartung und Varianz als geschlossene Formeln für Binomial (Varianz fehlt trotz Docstring), Poisson, geometrisch, exponential, Gamma, Beta, Pareto (Existenzbedingung `r > 2`), stetig gleichverteilt. Dazu MGF von Exponential/Gamma. Gut auf zwei Personen teilbar (diskret / stetig). *Leicht.* Grundlagen: `integral_poissonMeasure`, `integral_geometricMeasure`, `integral_binomial`, `Real.integral_rpow_mul_exp_neg_mul_Ioi`, `beta`, `IndepFun.variance_add`.

2. **Gedächtnislosigkeit charakterisiert Exponential- und geometrische Verteilung.** Richtung 1: `P(X > s + t | X > s) = P(X > t)` aus `cdf_expMeasure_eq` bzw. `geometricMeasure_real_singleton`. Richtung 2: monotone Lösung von `G(s+t) = G(s) G(t)` ist `exp(-λ s)`; daraus Gleichheit der Maße über `Measure.eq_of_cdf`. *Leicht (Richtung 1) bis mittel (Charakterisierung).* Grundlagen: `cdf`, `Measure.eq_of_cdf`, `cond` (`Probability/ConditionalProbability.lean`).

3. **Gamma-Familie: Faltung, Erlang, χ².** `gammaMeasure a r ∗ gammaMeasure b r = gammaMeasure (a+b) r`, daraus Erlang als Summe unabhängiger Exponentialverteilungen, `expMeasure r = gammaMeasure 1 r` auf Maßebene, χ²ₖ als `gammaMeasure (k/2) (1/2)` definieren. Zwei Wege: Faltung der Dichten (Beta-Integral) oder MGF/charakteristische Funktion. *Mittel.* Grundlagen: `Measure.conv`, `IndepFun.pdf_mul_eq_mlconvolution_pdf` (additiv), `Complex.Gamma_mul_Gamma_eq_betaIntegral`, `charFun_conv` + `Measure.ext_of_charFun` (dann zuerst die char. Funktion der Gamma beweisen, braucht komplexes Gamma-Integral).

4. **Normal, χ², t, F: Dichten von Bildern und Quotienten.** Dichte von `Z²` (nicht-injektive Transformation), Summe von Quadraten ist χ², dann t und F als Quotienten unabhängiger Größen mit Dichteformel. *Schwer* (zwei Personen: χ² / t und F). Grundlagen: `integral_image_eq_integral_abs_deriv_smul`, `lintegral_image_eq_lintegral_abs_det_fderiv_mul`, `Real.Gamma_one_half_eq`, `beta`; Produktmaß und `indepFun_iff_pdf_prod_eq_pdf_mul_pdf` (`Probability/Density.lean`).

5. **Cauchy, Rayleigh und Box–Muller.** Für unabhängige N(0,1) X, Y: `X/Y` ist Cauchy, `√(X²+Y²)` ist Rayleigh, und Box–Muller erzeugt aus zwei U(0,1) zwei N(0,1). Alles über Polarkoordinaten. Optional: char. Funktion der Cauchy `exp(-|t|)` und Stabilität des Mittels. *Mittel* (ohne char. Funktion) bis *schwer* (mit). Grundlagen: `integral_comp_polarCoord_symm`, `lintegral_comp_polarCoord_symm`, `cauchyMeasure`, `gaussianReal`, `IsUniform`.

6. **Ordnungsstatistiken und Beta.** Ordnungsstatistik definieren (z. B. über `Finset.sort` oder Zählfunktion), Verteilung des Minimums/Maximums von n unabhängigen U(0,1), dann allgemein `U₍ₖ₎ ~ Beta(k, n-k+1)`; Beta-Momente nebenbei. *Schwer* (Minimum/Maximum allein: leicht). Grundlagen: `betaMeasure`, `IsUniform`, `Measure.pi`, `iIndepFun`, `cdf`. Ordnungsstatistiken fehlen in Mathlib vollständig.

7. **Exponentialfamilien.** Definition als Familie getilteter Maße `μ.tilted (θ * T ·)`; zeigen, dass Bernoulli, Poisson, Normal (feste Varianz), Exponential/Gamma (feste Form) solche Familien sind; Erwartung = `cgf'`, Varianz = `cgf''` aus den vorhandenen Sätzen ablesen. *Mittel.* Grundlagen: `Measure.tilted`, `integral_tilted_mul_self`, `variance_tilted_mul`, `deriv_cgf`, `iteratedDeriv_two_cgf` (`Probability/Moments/MGFAnalytic.lean`).

8. **Multivariate Normalverteilung.** `(multivariateGaussian μ S).map A = multivariateGaussian (A μ) (A S Aᵀ)`, Dichte bei positiv definitem `S`, `‖X‖² ~ χ²ₙ` für `stdGaussian`, Satz von Cochran in der Form "X̄ und S² unabhängig". *Mittel* (lineare Bilder, Dichte) bis *schwer* (Cochran). Grundlagen: `multivariateGaussian`, `charFun_multivariateGaussian`, `Measure.ext_of_charFun`, `covarianceBilin_map`, `HasGaussianLaw.indepFun_of_covariance_eq_zero`, `map_linearMap_addHaar_eq_smul_addHaar` (`MeasureTheory/Measure/Lebesgue/EqHaar.lean`).

9. **Die fehlenden diskreten Verteilungen.** Negativ binomial (als Summe geometrischer, Faltung), hypergeometrisch (Ziehen ohne Zurücklegen über `uniformOn` auf `Finset.powersetCard`) mit Grenzübergang zur Binomialverteilung, Multinomial mit binomialen Marginalen, dazu `Bin(n₁,p) ∗ Bin(n₂,p) = Bin(n₁+n₂,p)`. *Leicht bis mittel.* Grundlagen: `Nat.add_choose_eq`, `Nat.multinomial`, `Finset.sum_pow`, `binomial`, `geometricMeasure`, `uniformOn`.

10. **Grenzwertsätze für Verteilungen.** Poisson-Grenzwert als `TendstoInDistribution` (aus dem vorhandenen punktweisen Satz oder über char. Funktionen), de Moivre–Laplace als Korollar des ZGWS (braucht "Binomial = Summe unabhängiger Bernoulli" als Satz), Normalapproximation von Poisson(n). *Mittel.* Grundlagen: `binomial_tendsto_poissonPMFReal_atTop`, `tendstoInDistribution_inv_sqrt_mul_sum_sub`, `tendstoInDistribution_iff_tendsto_charFun`, `charFun_map_cast_poissonMeasure`, `charFun_gaussianReal`.

## Zusammenfassung

- Von den 38 Verteilungen des Buchs sind in Mathlib 12 definiert (Bernoulli, Binomial, geometrisch, Poisson, diskret gleichverteilt, Beta, Cauchy, Exponential, Gamma, Normal, Pareto, multivariat normal), 2 nur indirekt (Erlang als Gamma, stetige Gleichverteilung als Prädikat `IsUniform`), 24 fehlen.
- Alle 12 sind als Wahrscheinlichkeitsmaße bewiesen; Momente und char. Funktion gibt es aber fast nur für die Normalverteilung (dort vollständig, auch multivariat) und für Poisson (char. Funktion).
- An Beziehungen sind nur Poisson- und Normal-Faltung, Bin(1,p) = Bernoulli, lineare Bilder Gaußscher Maße, Unabhängigkeit aus Unkorreliertheit und der ZGWS bewiesen; die gesamte Gamma/χ²/t/F/Beta-Familie ist unverbunden.
- Die Grundlagen für die Lücken sind da: Faltung von Maßen, Dichte einer Summe als Faltung, Transformationssatz, Gamma- und Beta-Funktion, Polarkoordinaten, getiltete Maße mit `cgf`-Ableitungen.
- Leichte Einstiegsthemen sind Momente und Gedächtnislosigkeit; anspruchsvoll sind χ²/t/F, Ordnungsstatistiken und Cochran.
