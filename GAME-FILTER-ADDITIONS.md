# Filterspiel: was ergänzt werden muss, damit es `2.6-a` und `2.6-b` ersetzt

Stand 20.12.2026. Das Spiel liegt in `~/Code/lean/filter-game` und läuft unter
`lean.mathematik.uni-freiburg.de/fg/`. Es hat 8 Welten und 63 Levels. Noch ist nichts davon gebaut.

## Zweck

In W14 soll das Filterspiel die Blätter `2.6-a` (Grenzwerte mit ε-N, 10 Aufgaben) und `2.6-b`
(Filter, 32 Aufgaben) ersetzen, so wie das Spiel *Ordnungen und Algebra* in W13 `2.4-a` und
`2.5-a` ersetzt.

Heute deckt das Spiel 17 Aufgaben von `2.6-b` ab, 5 weitere sinngemäß, und von `2.6-a` nur die
Summe (über Filter, nicht mit ε-N).

Der Plan ergänzt 24 Levels (63 → 87):

| Welt | heute | neu | danach |
|---|---|---|---|
| 3 Order | 8 | 1 | 9 |
| 4 Eventually | 9 | 3 | 12 |
| 5 Map and Limit | 7 | 6 | 13 |
| 7 Limits in ℝ | 7 | 3 | 10 |
| **8 Grenzwertsätze** (neue Welt) | — | 11 | 11 |

Die geplante Welt *Closure* (bisher 8, optional, nicht gebaut) wird Welt 9.

Jedes neue Level nennt im Text seine Quelle, wie im Spiel *Ordnungen und Algebra*: „Source: Lean
course, sheet 2.6-b, exercise 21.“

Alle Aussagen und Musterbeweise unten sind in Lean `v4.36.0` geprüft (Journal, mit dem Import des
Spiels plus `Mathlib.Order.Filter.AtTopBot.Archimedean`). Die Prüfdatei liegt im Scratchpad
(`fg/plan2.lean`).

## Was am Spiel selbst zu tun ist

- **`Lean/Rules.lean`**
  - Zusätzlicher Import `Mathlib.Order.Filter.AtTopBot.Archimedean`. Er wird für
    `tendsto_natCast_atTop_atTop` gebraucht; mit dem jetzigen Import allein ist der Name unbekannt.
  - Neu `mapSets F m := {s | m ⁻¹' s ∈ F}` mit `mem_mapSets` (per `Iff.rfl`) und der Notation
    `mapˢ F m`, genau wie `𝓟ˢ`, `cofiniteˢ`, `atTopˢ`. Die Notation kommt auch in
    `NOTATION_WORDS` in `game.js`.
- **Taktiken in `game.js`** (INVENTORY, mit `en`/`de`), beide aus dem Kurs bekannt (`1.1-c`):
  - `omega`, neu in 4.9;
  - `linarith`, neu in 7.8.

  `simp only` und `norm_num` bleiben gesperrt. Wo der Musterbeweis `simp` braucht, steht unten die
  Form `simp [...]`; das Spiel schickt sie als `simp only` mit seinen Regeln an Lean.
- **Punkt-Schreibweise.** Seit `652f19a` geht `h.foo` durch das Inventar. Die folgenden Namen müssen
  deshalb im Inventar stehen, bevor ein Level sie in dieser Form benutzt:
  - `Tendsto.comp`, `Tendsto.add` und `Tendsto.prodMk_nhds` (schon da);
  - neu `Tendsto.neg`, `Tendsto.sub`, `Tendsto.const_mul`, `Tendsto.abs`, `Eventually.exists`.
- **Zu prüfen:** ob `refuse()` Taktiken in eingebetteten `(by omega)` und `(by linarith)` erkennt.
  Sonst die Beweise mit `have h : … := by …` auf eine eigene Zeile schreiben.
- **Danach:**
  - `tests/uses.py` (Lexikon), `tests/sigs.py`, `KEEPGOING=1 ./check-proofs.sh`, Playthrough;
  - die Tabelle in `PLAN.md` nachziehen;
  - auf der Startseite die Quellen um die Blätter `2.6-a` und `2.6-b` ergänzen, wie in
    *Ordnungen und Algebra*.

## Die neuen Levels

Nummern: die Stelle *nach* dem Umbau. Alte Levels rücken entsprechend nach.

### Welt 3 *Order*: 1 Level

| Level | Aussage | Neu im Inventar | Blatt |
|---|---|---|---|
| 3.5 (neu) | `(cofinite : Filter ℕ) ≤ atTop` | `mem_cofinite`, `mem_atTop_sets`, `finite_Iio`, `mem_Iio`, `lt_of_not_ge`, `absurd` | 2.6-b, 30 |

Stelle: nach 3.4 `principal_mono`, vor `le_top`. Das Level vergleicht zwei Filter, die der Spieler in
Welt 2 selbst gebaut hat. `mem_cofinite` und `mem_atTop_sets` sind dabei Mathlibs Gegenstücke zu
`mem_cofiniteSets` und `mem_atTopSets`.

```
rw [le_def]; intro s hs; rw [mem_atTop_sets] at hs; obtain ⟨a, ha⟩ := hs
rw [mem_cofinite]; apply Finite.subset (finite_Iio a); intro n hn; rw [mem_Iio]
by_cases h : a ≤ n
exact absurd (ha n h) hn
exact lt_of_not_ge h
```

Wird später die Extra-Welt *Cofinite* gebaut (aus `PLAN.md`), wandert dieses Level dorthin als
erstes Level.

### Welt 4 *Eventually*: 3 Levels, vor dem Boss

| Level | Aussage | Neu | Blatt |
|---|---|---|---|
| 4.9 | `{n : ℕ \| n % 2 = 0} ∉ (atTop : Filter ℕ)` | `mem_atTop_sets`, Taktik `omega` | 2.6-b, 8 |
| 4.10 | `∃ᶠ n in (atTop : Filter ℕ), ¬ (n % 2 = 0)` | `∃ᶠ`, `not_eventually` | (Brücke 8 → 31) |
| 4.11 | `∃ᶠ n in (atTop : Filter ℕ), n % 2 = 0` | `frequently_atTop` | 2.6-b, 31 |

Stelle: nach 4.8 (`eventually_atTop`). Der bisherige Boss (4.9, dieselbe Aussage wie 4.1, jetzt
ohne `max`) wird 4.12 und bleibt der letzte Level der Welt.

4.10 macht aus 4.9 die Aussage „unendlich oft ungerade“: `rw [← not_eventually]` und dann
`exact` mit dem Beweis von 4.9. Damit steht `∃ᶠ` im Spiel; `PLAN.md` hatte es für diese Welt
vorgesehen, gebaut wurde es nie.

Musterbeweise:

```
-- 4.9
intro h; rw [mem_atTop_sets] at h; obtain ⟨N, hN⟩ := h
have h1 := hN (2 * N + 1) (by omega); rw [mem_ofPred_eq] at h1; omega
-- 4.11
rw [frequently_atTop]; intro N; use 2 * N; constructor; omega; omega
```

(`mem_setOf_eq` ist in diesem Mathlib veraltet; der Name ist `mem_ofPred_eq`, wie schon in Welt 0.)

### Welt 5 *Map and Limit*: 6 Levels

**`map` von Hand (5.1–5.4, vor dem bisherigen 5.1 `map_id`).** Der Bau folgt dem Muster von Welt 2:
drei Axiome, dann der Filter.

| Level | Aussage | Lemma | Neu |
|---|---|---|---|
| 5.1 | `univ ∈ mapˢ F m` | `univ_mem_mapSets` | `mapSets`, `mem_mapSets`, `preimage_univ` |
| 5.2 | `U ∈ mapˢ F m → U ⊆ V → V ∈ mapˢ F m` | `mapSets_of_superset` | |
| 5.3 | `U ∈ mapˢ F m → V ∈ mapˢ F m → U ∩ V ∈ mapˢ F m` | `inter_mem_mapSets` | |
| 5.4 | `Filter β` | | |

Quelle: 2.6-b, Aufgabe 25. Die Levels benutzen `preimage_mono` und `preimage_inter` aus Welt 0 und
`univ_mem`, `mem_of_superset`, `inter_mem` aus Welt 1. Der bisherige Level `map_id` bringt danach
`mem_map` als Mathlibs Gegenstück zu `mem_mapSets`.

**Folgen gegen ∞ (5.10–5.11, nach `tendsto_id`, jetzt 5.9).**

| Level | Aussage | Lemma | Neu | Blatt |
|---|---|---|---|---|
| 5.10 | `(k : ℕ) : Tendsto (fun n : ℕ => n + k) atTop atTop` | `tendsto_add_atTop_nat` | `tendsto_atTop_atTop` | 2.6-b, 15 (mit `k`) |
| 5.11 | `Tendsto (fun n : ℕ => 2 * n) atTop atTop` | | | 2.6-b, 16 |

Beide: `rw [tendsto_atTop_atTop]; intro b; use b; intro a ha; omega`. 5.10 liefert
`tendsto_add_atTop_nat`, das in 7.6 und 8.8 gebraucht wird. Die bisherigen Levels 5.6 und 5.7 werden
5.12 und 5.13; der Boss `Tendsto.comp` bleibt also am Ende.

### Welt 7 *Limits in ℝ*: 3 Levels

| Level | Aussage | Neu | Blatt |
|---|---|---|---|
| 7.2 | `(∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, \|x n - t\| < ε) ↔ Tendsto x atTop (𝓝 t)` | `Real.dist_eq` | 2.6-b, 32 |
| 7.6 | `Tendsto a atTop (𝓝 l) → Tendsto (fun n ↦ a (n + 1)) atTop (𝓝 l)` | | 2.6-b, 20 |
| 7.8 | die Summe mit ε-N, „wie üblich“ (Aussage unten) | `abs_lt`, `half_pos`, Taktik `linarith` | 2.6-a, 4 |

- **7.2** steht nach 7.1 (`tendsto_const_nhds`). Es ist die Brücke von der Definition aus 2.6-a
  (mit `|·|`) zu Mathlibs `Tendsto`. Beweis: `rw [Metric.tendsto_atTop]; rfl` (oder
  `simp [Real.dist_eq]`).
- **7.6** steht vor der Teilfolge (jetzt 7.7) als ihr einfachster Fall:
  `exact ha.comp (tendsto_add_atTop_nat 1)`.
- **7.8** steht direkt vor `Tendsto.add` (jetzt 7.9). Die beiden Levels bilden ein Paar nach dem
  Muster von Welt 4: dieselbe Aussage zuerst mit ε, `N` und `max`, dann mit Filtern in einer Zeile.
  - Aussage:

    ```
    (hx : ∀ ε > 0, ∃ N, ∀ n ≥ N, |x n - t| < ε)
    (hy : ∀ ε > 0, ∃ N, ∀ n ≥ N, |y n - u| < ε) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N, |x n + y n - (t + u)| < ε
    ```

  - Beweis: `ε / 2` mit `half_pos`, `use max N₁ N₂`, `rw [abs_lt] at a1 a2 ⊢`, auseinandernehmen,
    `constructor`, zweimal `linarith`.

Der bisherige Boss (7.7, Produkt mit Teilfolge) wird 7.10.

### Welt 8 *Grenzwertsätze* (neu, 11 Levels)

Die Welt bringt die Sätze aus 2.6-a mit Filtern. Neue Regel am Anfang ist `tendsto_order`:

```
tendsto_order : Tendsto f F (𝓝 a) ↔ (∀ a' < a, ∀ᶠ b in F, a' < f b) ∧ (∀ a' > a, ∀ᶠ b in F, f b < a')
```

Damit sind die Sätze über `≤` (Schranken, Einschließung, Eindeutigkeit) Fragen über `∀ᶠ`.
`filter_upwards` erledigt dort, was in ε-N-Beweisen `max` erledigt. Die Rechenregeln (`-`, `c *`) folgen
aus der Stetigkeit der Operation, wie `tendsto_add` in 7.9.

| Level | Aussage (kurz) | Lemma | Neu | Blatt |
|---|---|---|---|---|
| 8.1 | `Tendsto a atTop (𝓝 0) → ε > 0 → ∀ᶠ n in atTop, \|a n\| < ε` | | `tendsto_order`, `neg_lt_zero` | 2.6-b, 19 |
| 8.2 | `x → t` ⟹ `-x → -t` | `Tendsto.neg` | `tendsto_neg` | 2.6-a, 2 |
| 8.3 | `x → t` ⟹ `x + c → t + c` | `Tendsto.add_const` | | 2.6-a, 1 |
| 8.4 | `x → t`, `y → u` ⟹ `x - y → t - u` | `Tendsto.sub` | `sub_eq_add_neg` | 2.6-a, 6 |
| 8.5 | `x → t` ⟹ `x - c → t - c` | `Tendsto.sub_const` | | 2.6-a, 5 |
| 8.6 | `x → t` ⟹ `c * x → c * t` | `Tendsto.const_mul` | | 2.6-a, 8 |
| 8.7 | `Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0)` | `tendsto_one_div_atTop_nhds_zero_nat` | `tendsto_inv_atTop_zero`, `tendsto_natCast_atTop_atTop`, `one_div` | 2.6-a, 3 |
| 8.8 | `Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0)` | `tendsto_one_div_add_atTop_nhds_zero_nat` | `Nat.cast_add`, `Nat.cast_one`, `Function.comp_def` | 2.6-a, 9 |
| 8.9 | `x → t`, `x → u` ⟹ `t = u` | | `lt_trichotomy`, `Eventually.exists` | 2.6-a, 10 |
| 8.10 | Einschließung: `a ≤ b ≤ c` schließlich, `a, c → l` ⟹ `b → l` | `tendsto_of_tendsto_of_tendsto_of_le_of_le'` | | 2.6-b, 21 |
| 8.11 **Boss** | `\|a n\| ≤ M`, `b → 0` ⟹ `a * b → 0` | | `Tendsto.abs`, `abs_mul`, `abs_le`, `abs_nonneg`, `mul_le_mul_of_nonneg_right` | 2.6-a, 7 |

Hinweise zu den Musterbeweisen:

- **8.1:** `rw [tendsto_order] at ha`, dann
  `filter_upwards [h1 (-ε) (neg_lt_zero.mpr hε), h2 ε hε]` und `abs_lt`.
- **8.2–8.6** sind je eine oder zwei Zeilen:
  - 8.2: `(tendsto_neg t).comp hx`
  - 8.3: `hx.add tendsto_const_nhds`
  - 8.4: `simp [sub_eq_add_neg]`, dann `hx.add hy.neg`
  - 8.5: `hx.sub tendsto_const_nhds`
  - 8.6: `tendsto_mul.comp (tendsto_const_nhds.prodMk_nhds hx)`

  Sie stehen trotzdem als eigene Levels da: 2.6-a beweist jede dieser Aussagen mit ε, und der
  Unterschied ist der Punkt des Spiels.
- **8.7:** `1/n = n⁻¹` (`one_div`) ist die Verkettung von `n ↦ (n : ℝ)` (gegen ∞) mit
  `r ↦ r⁻¹` (gegen 0 bei ∞). Hier gibt das Spiel `tendsto_inv_atTop_zero` als Regel vor. Der
  ε-N-Beweis mit Archimedes, wie auf 2.6-a, kommt im Spiel nicht vor. Er bräuchte Ungleichungen mit
  Brüchen und Casts, für die das Spiel keine Taktiken hat.
  - Die Fassung des Blatts (`(ha : ∀ n, a n = 1 / n)`) ist eine Zeile länger: `funext ha` und `rw`.
    Sie wird ein zweiter Musterbeweis, kein eigenes Level.
- **8.8:** `have h := (8.7).comp (tendsto_add_atTop_nat 1)`, dann
  `simp [Function.comp_def, Nat.cast_add, Nat.cast_one] at h` und `exact h`.
  Ohne `Function.comp_def` macht `simp` keinen Fortschritt (geprüft).
- **8.9:** `rw [tendsto_order] at ht hu`, dann `obtain h | h | h := lt_trichotomy t u`.
  - In den Fällen `t < u` und `u < t`: mit `(t + u) / 2` ein `∀ᶠ n in atTop, False` per
    `filter_upwards` und `linarith`. `Eventually.exists` liefert dann ein `n` mit `False`, und
    `cases` schließt den Fall.
  - Die Aussage muss `(atTop : Filter ℕ)` hinschreiben, sonst bleibt die Instanzsuche hängen.
  - Mathlibs `tendsto_nhds_unique` ist allgemeiner (T2-Raum, `NeBot`), deshalb bekommt das Level
    keinen Lemma-Namen.
- **8.10:** `rw [tendsto_order] at ha hc ⊢`, `constructor`, je
  `filter_upwards [ha.1 a' h, hab]` mit `lt_of_lt_of_le` bzw. `lt_of_le_of_lt`.
- **8.11 (Boss):** Einschließung (8.10) zwischen `-(M * |b n|)` und `M * |b n|`.
  - Die beiden Grenzwerte kommen aus `hb.abs`, 8.6 und 8.2, mit `abs_zero`, `mul_zero`, `neg_zero`.
  - Die beiden Schranken zeigt `Eventually.of_forall` mit `|a n * b n| ≤ M * |b n|`
    (`mul_le_mul_of_nonneg_right`, `abs_mul`) und `abs_le`.
  - Das Level verbindet die Welt: Schranke, Einschließung, Rechenregeln.
  - Mathlibs `bdd_le_mul_tendsto_zero` hat andere Voraussetzungen (Schranken nur schließlich, unten
    und oben getrennt), deshalb auch hier kein Lemma-Name.

## Was nicht als eigenes Level kommt

| Blatt | Aufgabe | Grund |
|---|---|---|
| 2.6-b | 2 (`t ∈ 𝓟 s ↔ s ⊆ t`) | ist die Regel `mem_principal`, die das Spiel in 3.3 vorgibt |
| 2.6-b | 3 (`s ∈ 𝓟 s`) | ein `rw [mem_principal]` |
| 2.6-b | 6, 7, 9 (Endstücke in `atTop`) | Spezialfälle von 4.8 (`eventually_atTop`) |
| 2.6-b | 12 (schließlich `n + 1 > n`) | Spezialfall von 4.3 (`Eventually.of_forall`) |
| 2.6-b | 24 (`atTop` auf einer linearen Ordnung) | derselbe Beweis wie für ℕ in Welt 2 (2.8–2.10); als optionales Level 2.11 möglich |
| 2.6-a | 3 als ε-N-Beweis | siehe 8.7 |

## Abdeckung nach dem Umbau

| Blatt | Aufgabe → Level |
|---|---|
| 2.6-a | 1→8.3 · 2→8.2 · 3→8.7 · 4→7.8 (ε-N), 7.9 (Filter) · 5→8.5 · 6→8.4 · 7→8.11 · 8→8.6 · 9→8.8 · 10→8.9 |
| 2.6-b | 1→1.4 · 2→3.3 (Regel) · 3→(3.3) · 4→Welt 1 (Regel `mem_of_superset`) · 5→1.1 · 6, 7, 9→4.8 · 8→4.9 · 10→4.5 · 11→4.4 · 12→(4.3) · 13→4.6, 4.7 · 14→5.9 · 15→5.10 · 16→5.11 · 17→7.1 · 18→7.9 · 19→8.1 · 20→7.6 · 21→8.10 · 22→2.1–2.4 · 23→2.5–2.7 · 24→2.8–2.10 (nur ℕ) · 25→5.1–5.4 · 26→3.4 · 27→3.3 · 28→3.7 · 29→3.6 · 30→3.5 · 31→4.11 · 32→7.2 |

## Offene Fragen

- **Welt 8 im Spiel oder als Extra-Welt?** Für den Ersatz von 2.6-a muss sie Pflicht sein.
- **8.7 ohne ε-N:** reicht das, oder soll das Archimedes-Argument als Level kommen? Dafür bräuchte das
  Spiel `positivity` und Regeln für Brüche, etwa `one_div_lt_one_div`.
- **Umfang:** 87 Levels in W14. Zum Vergleich: die beiden Blätter haben zusammen 42 Aufgaben.
- **Sobald das Spiel 2.6-a/b ersetzt:**
  - die Blätter streichen oder archivieren;
  - `plan.md`, Organization und `Checks/README.md` nachziehen;
  - die Kopfzeile von `2.8-a` anpassen, die auf `2.6-b` verweist.
