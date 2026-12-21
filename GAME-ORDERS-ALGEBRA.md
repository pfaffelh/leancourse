# Spiel *Ordnungen und Algebra*: Plan

Stand 20.12.2026. Noch nicht angelegt; dieses Dokument legt fest, was das Spiel enthalten soll.

## Zweck

Das Spiel **ersetzt die Blätter `2.4-a` und `2.5-a`** (Woche 13, Vorlesung 2.4 + 2.5, Test 4).
Jede Aufgabe der beiden Blätter kommt als Level wieder (Tabelle am Ende). Danach folgt in W14 das
Filter-Spiel, dessen Welt *Order* (`≤`, `⊔`, `⊤`, `⊥` auf Filtern) dann Anwendung ist statt neuer Stoff.

Warum ein Spiel statt Blatt: beide Kapitel sind axiomatisch. Wenige Regeln sind gegeben, alles Weitere
wird hergeleitet und kommt ins Inventar. Die Blätter bestehen heute fast nur aus unverbundenen
Einzeilern; im Spiel baut jedes Level auf früheren auf.

**Nicht im Spiel** (bleibt im Kapitel 2.5, ggf. ein kurzes Restblatt):

- eigene Klassen schreiben (`class`, `extends`, Mixins wie `IsOrderedRing`), `DFunLike`;
- Quotientengruppen, Lagrange, Sylow, Gruppenwirkungen;
- der chinesische Restsatz allgemein, Gaußsche Zahlen.

Grund: die Beweise bestehen dort aus Mathlib-API, nicht aus kurzen Schritten.

## Technik

- **Maschinerie** wie im Filter-Spiel (`~/Code/lean/filter-game`), das sie vom
  Wahrscheinlichkeitsspiel hat: Verso-Seite, `game.js`, `server/bridge.py`, `Lean/Rules.lean`,
  `check-proofs.sh`, `tests/uses.py`, `tests/sigs.py`, Playthrough. Lean `v4.36.0`, Kontext über das
  Journal wie bei den anderen Spielen. Repo-Name und URL offen (Vorschlag `order-algebra-game`, `/oa/`).
- **Levels** als `::::leanonly (proof := …) (lemma := …) (new := …) (uses := …)` mit `:::en`/`:::de`
  und 2–4 `:::solution`. Bewiesene Lemmata tragen **Mathlibs Namen** (wie im Filter-Spiel) und sind
  danach im Inventar.
- **Inventar.** `game.js` (`refuse`) weist jede Zeile ab, deren Taktik oder Lemma nicht im Inventar
  ist. Mathlibs `mul_one` steht also nicht zur Verfügung, bevor das Level es bewiesen hat, auch wenn
  der Lean-Kontext es kennt. Deshalb können die Welten mit Mathlibs Klassen arbeiten (`PartialOrder`,
  `Lattice`, `CompleteLattice`, `Group`, `Ring`, `Field`, `Subgroup`, `Ideal`).
  **Ausnahme Welt 5:** dort geht es darum, *welche* Axiome genügen. Sie arbeitet in einer eigenen
  Klasse `WeakGroup` in `Lean/Rules.lean` (wie FM), deren Boss daraus eine Mathlib-`Group` baut.
- **Taktiken.** Aus dem Filter-Spiel: `intro`, `exact`, `apply`, `rw`, `constructor`, `obtain`, `use`,
  `ext`, `have`, `rfl`, `trivial`, `simp` (das des Spiels: nur Inventarregeln). Neu: `induction`
  (W3, W7), `by_cases`/`by_contra` (W8, W10), `decide` (W10). Gesperrt bis zur Belohnung: `group`
  (nach W6), `ring` (in W9); `abel`, `exact?`, Mathlibs `simp` bleiben gesperrt.
- **Strukturen bauen** wie in der Filter-Welt *Building*: erst jedes Feld als Lemma, dann ein Level
  mit Aussage vom Typ der Struktur (`: Group G`, `: Subgroup G`).
- **Boards** zunächst keine. Später denkbar: Hasse-Diagramme (W2: N₅, M₃, das Vier-Elemente-Beispiel
  aus FM 06 Sheet 2) und Cayley-Tafeln (W5/W6). Beides wäre ein neuer Board-Typ in `game.js`; der
  vorhandene `::::quiz` fragt nur, welche Aussagen eine Taktik beweist, und passt dafür nicht.

## Quellen

| Kürzel | Quelle | Stand |
|---|---|---|
| FM | Bhavik Mehta, Kevin Buzzard: *Formalising Mathematics 2025*, `github.com/b-mehta/formalising-mathematics-notes`, Ordner `FormalisingMathematics2025/`; lokal `~/Code/lean/courses/formalising-mathematics-notes` | `643fa2b`, 27.03.2025 |
| MIL | Jeremy Avigad, Patrick Massot: *Mathematics in Lean*, `github.com/leanprover-community/mathematics_in_lean`, Ordner `MIL/` | `cff0128`, 28.10.2026 |
| 2.4-a, 2.5-a | unsere Blätter `Leancourse/Exercises/2-Mathematics/4-a-Orders.lean`, `5-a-Algebra.lean` | 20.12.2026 |
| Kap. | Kapitel 2.4 `4-OrdersAndLattices.lean`, 2.5 `5-AlgebraicHierarchy.lean` (Tags in Klammern) | |

Lizenzen: MIL Apache 2.0, FM MIT. Übernommene Aufgaben bekommen einen Quellenvermerk im Leveltext
und im README des Spiels, wie beim Filter-Spiel. Zeilennummern unten beziehen sich auf die genannten
Stände.

Alle Mathlib-Namen unten sind gegen die Mathlib des Journals (v4.36) geprüft.

## Welten

Zehn Welten und eine Extra-Welt, rund 85 Levels; mit **(E)** markierte Levels sind optional. Jede
Welt endet mit einem Boss. Der Plan nennt pro Level die Aussage, das Lemma, das es freischaltet, und
die Quelle.

### Welt 1: Ordnungen

`[PartialOrder α]`. Kap. `partial-orders`, `monotone-antitone`.
Gegeben: `le_refl`, `le_trans`, `le_antisymm`.

| # | Aussage | Lemma | Quelle |
|---|---|---|---|
| 1 | `a ≤ b → b ≤ c → c ≤ d → a ≤ d` | | FM 06 Sheet1 l.68 |
| 2 | `a ≤ b → b ≤ c → c ≤ a → a = b` | | FM 06 Sheet1 l.71 |
| 3 | `(∀ c, a ≤ c ↔ b ≤ c) → a = b` | `eq_of_forall_ge_iff` | Mathlib; gebraucht im Boss von W4 |
| 4 | `Monotone (id : α → α)` | `monotone_id` | 2.4-a Ex 6 |
| 5 | `Monotone (fun _ : α ↦ c)` | `monotone_const` | 2.4-a Ex 9 |
| 6 | `Monotone g → Monotone f → Monotone (g ∘ f)` | `Monotone.comp` | 2.4-a Ex 8 |
| 7 (E) | `Monotone (fun n : ℕ ↦ 2 * n)`, mit `Nat.mul_le_mul_left` | | 2.4-a Ex 7 |
| Boss | `Antitone (fun s : Set α ↦ sᶜ)` (mit `Set.compl_subset_compl`), dann `Monotone (fun s : Set α ↦ sᶜᶜ)` über `Antitone.comp` | `Antitone.comp` | 2.4-a Ex 10 |

### Welt 2: Verbände

`[Lattice α]`. Kap. `lattices`.
Gegeben: `le_sup_left`, `le_sup_right`, `sup_le`, `inf_le_left`, `inf_le_right`, `le_inf`.

| # | Aussage | Lemma | Quelle |
|---|---|---|---|
| 1 | `a ≤ a ⊔ b` | | 2.4-a Ex 3 |
| 2 | `a ⊔ b = b ⊔ a` | `sup_comm` | 2.4-a Ex 1; MIL C02 S05 l.45; FM 06 Sheet2 l.84 |
| 3 | `a ⊓ b = b ⊓ a` | `inf_comm` | 2.4-a Ex 2; MIL C02 S05 l.39 |
| 4 | `a ⊔ a = a` | `sup_idem` | 2.4-a Ex 5 |
| 5 | `a ⊔ b ≤ c ↔ a ≤ c ∧ b ≤ c` | `sup_le_iff` | Mathlib; gebraucht im Boss von W4 |
| 6 | `a ⊔ b ⊔ c = a ⊔ (b ⊔ c)` | `sup_assoc` | MIL C02 S05 l.48; FM 06 Sheet2 l.90 |
| 7 | `a ⊓ (a ⊔ b) = a` | `inf_sup_self` | 2.4-a Ex 4; MIL C02 S05 l.51 (`absorb1`) |
| 8 (E) | `a ⊔ a ⊓ b = a` | `sup_inf_self` | MIL C02 S05 l.54 (`absorb2`) |
| 9 | `b ≤ c → a ⊓ b ≤ a ⊓ c` | `inf_le_inf_left` | FM 06 Sheet2 l.97 |
| 10 | `a ⊓ b ⊔ a ⊓ c ≤ a ⊓ (b ⊔ c)` (gilt in jedem Verband) | | FM 06 Sheet2 l.112 |
| Boss | `(∀ x y z, x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z) → a ⊔ b ⊓ c = (a ⊔ b) ⊓ (a ⊔ c)` | | MIL C02 S05 l.73; FM 06 Sheet3 |

Leveltext des Bosses: der Unterraumverband von `ℝ²` ist nicht distributiv (FM 06 Sheet2). Die
Umkehrung (MIL C02 S05 l.76) als (E)-Level nach dem Boss nur, wenn Zeit ist.

### Welt 3: Vollständige Verbände und Knaster–Tarski

`[CompleteLattice α]`, `f : α →o α`. Kap. `complete-lattices`, `fixed-points`.
Gegeben: `le_sSup`, `sSup_le`, `sInf_le`, `le_sInf`, `bot_le`, `le_top`, und
`lfp_def : OrderHom.lfp f = sInf {a | f a ≤ a}` (in `Rules.lean`, per `rfl`).

| # | Aussage | Lemma | Quelle |
|---|---|---|---|
| 1 | `⊥ ≤ a ∧ a ≤ ⊤` | | 2.4-a Ex 11, 12; FM 06 Sheet4 l.48 |
| 2 | `a ∈ s → a ≤ sSup s` | | 2.4-a Ex 13 |
| 3 | `a ≤ ⊥ ↔ a = ⊥` | `le_bot_iff` | FM 06 Sheet4 l.52 |
| 4 | `S ⊆ T → sSup S ≤ sSup T` | `sSup_le_sSup` | FM 06 Sheet4 l.57 |
| 5 | `sSup ∅ = ⊥` | `sSup_empty` | 2.4-a Ex 14 |
| 6 | `f a ≤ a → lfp f ≤ a` | `OrderHom.lfp_le` | 2.4-a Ex 16 |
| 7 | `(∀ b, f b ≤ b → a ≤ b) → a ≤ lfp f` | `OrderHom.le_lfp` | Kap. `fixed-points` |
| 8 | `f a = a → lfp f ≤ a` | `OrderHom.lfp_le_fixed` | 2.4-a Ex 17 |
| 9 | `lfp OrderHom.id = ⊥` | | 2.4-a Ex 21 |
| 10 (E) | `f a ≤ a → f^[n] a ≤ a`, per `induction` | | 2.4-a Ex 24 |
| Boss | `f (lfp f) = lfp f` (Knaster–Tarski; beide Ungleichungen mit 6, 7 und der Monotonie von `f`) | `OrderHom.map_lfp` | 2.4-a Ex 15; Kap. `fixed-points` |

### Welt 4: Galois-Verbindungen

`[Preorder α] [Preorder β]`, `l : α → β`, `u : β → α`. Kap. `galois-connections`.
Gegeben: `gc_def : GaloisConnection l u ↔ ∀ a b, l a ≤ b ↔ a ≤ u b` (in `Rules.lean`, `Iff.rfl`),
dazu `Set.mem_image`, `Set.mem_preimage`.

| # | Aussage | Lemma | Quelle |
|---|---|---|---|
| 1 | `GaloisConnection (Set.image f) (Set.preimage f)`, von Hand | `Set.image_preimage` | 2.4-a Ex 25 |
| 2 | `a ≤ u (l a)` | `GaloisConnection.le_u_l` | Kap. |
| 3 | `l (u b) ≤ b` | `GaloisConnection.l_u_le` | Kap. |
| 4 | `Monotone l` | `GaloisConnection.monotone_l` | Kap. |
| 5 | `GaloisConnection (· * k) (· / k)` auf `ℕ`, mit `Nat.le_div_iff_mul_le` | | 2.4-a Ex 27 |
| 6 | `u (l (u (l a))) = u (l a)` (`PartialOrder α`) | | 2.4-a Ex 28; Mathlib `GaloisConnection.u_l_u_eq_u` |
| Boss 1 | `l (a ⊔ b) = l a ⊔ l b` in Verbänden, über `eq_of_forall_ge_iff` (W1) und `sup_le_iff` (W2) | `GaloisConnection.l_sup` | Kap. |
| Boss 2 | `f '' (s ∪ t) = f '' s ∪ f '' t` ohne Elemente, aus Level 1 und Boss 1 | | 2.4-a Ex 26 |

### Welt 5: Gruppenaxiome

Eigene Klasse in `Rules.lean`, nach FM 05 Sheet2:
`class WeakGroup (G : Type) extends One G, Mul G, Inv G` mit `mul_assoc`, `one_mul`,
`inv_mul_cancel`. Kap. `groups`. Gegeben: diese drei.

| # | Aussage | Lemma | Quelle |
|---|---|---|---|
| 1 | `a⁻¹ * (a * b) = b` | `inv_mul_cancel_left` | FM 05 Sheet1 l.70 |
| 2 | `a * b = a * c → b = c` | `mul_left_cancel` | 2.5-a Ex 2; FM 05 Sheet2 l.56 |
| 3 | `b = a⁻¹ * c → a * b = c` | `mul_eq_of_eq_inv_mul` | FM 05 Sheet2 l.58 |
| 4 | `a * 1 = a` | `mul_one` | FM 05 Sheet2 l.60; MIL C02 S02 l.138 |
| 5 | `a * a⁻¹ = 1` | `mul_inv_cancel` | FM 05 Sheet2 l.62; MIL C02 S02 l.135 |
| 6 | Gegenbeispiel `BadGroup` (rechtsneutral, linksinvers) auf `Bool`, Instanz gegeben (`a * b := a`, `a⁻¹ := 1`): `¬ ∀ a : Bool, 1 * a = a` | | FM 05 Sheet2 l.87–112 |
| Boss | `Group G` aus `WeakGroup G`, Feld für Feld | | FM 05 Sheet2 l.67 |

Nach dem Boss: Ab Welt 6 sind es Mathlibs Lemmata mit denselben Namen.

### Welt 6: Rechnen in Gruppen

`[Group G]`. Inventar: alles aus W5.

| # | Aussage | Lemma | Quelle |
|---|---|---|---|
| 1 | `a * (a⁻¹ * b) = b` | `mul_inv_cancel_left` | FM 05 Sheet1 l.73 |
| 2 | `b * a = 1 → a * c = 1 → b = c` | | FM 05 Sheet1 l.76 |
| 3 | `a * b = 1 → a⁻¹ = b` | `inv_eq_of_mul_eq_one_right` | 2.5-a Ex 4; FM 05 Sheet1 l.80 |
| 4 | `(1 : G)⁻¹ = 1` | `inv_one` | FM 05 Sheet1 l.83 |
| 5 | `a⁻¹⁻¹ = a` | `inv_inv` | FM 05 Sheet1 l.86 |
| 6 | `(a * b)⁻¹ = b⁻¹ * a⁻¹` | `mul_inv_rev` | 2.5-a Ex 1; FM 05 Sheet1 l.89; MIL C02 S02 l.141 |
| 7 | additiv: `[AddCommGroup G]`, `(a + b) - a = b` mit `sub_eq_add_neg`, `add_comm`; Text: dieselben Sätze, additiv benannt | | 2.5-a Ex 3 |
| Boss | `(∀ g : G, g * g = 1) → ∀ g h : G, g * h = h * g` | | FM 05 Sheet1 l.109 |

Belohnung nach dem Boss: Taktik `group` (FM 05 Sheet1 l.106).

### Welt 7: Homomorphismen

`f : G →* H`, Gruppen. Kap. `morphisms`.
Gegeben: `map_mul`, `MonoidHom.ext`, `MonoidHom.comp_apply`, `MonoidHom.mem_ker`, `pow_zero`, `pow_succ`.

| # | Aussage | Lemma | Quelle |
|---|---|---|---|
| 1 | `f 1 = 1`, aus `map_mul` und W5/W6 | `map_one` | FM 07 Sheet2 l.41 (dort gegeben) |
| 2 | `f a⁻¹ = (f a)⁻¹` | `map_inv` | FM 07 Sheet2 l.44 |
| 3 | `f (a * b⁻¹ * 1) = f a * (f b)⁻¹ * 1` | | FM 05 Sheet3 l.96 |
| 4 | `f (a ^ n) = f a ^ n`, per `induction` | `map_pow` | 2.5-a Ex 12 |
| 5 | `(∀ g, φ g = ψ g) → φ = ψ` | | 2.5-a Ex 13; FM 05 Sheet3 l.105 |
| 6 | `φ.comp (MonoidHom.id G) = φ` | `MonoidHom.comp_id` | FM 07 Sheet2 l.68 |
| Boss | `Function.Injective f ↔ ∀ a, f a = 1 → a = 1` | `injective_iff_map_eq_one` | Mathlib; Kap. `morphisms` |

### Welt 8: Untergruppen

`H K : Subgroup G`. Kap. `substructures`; 2.4 (`galois-connections`, `Subgroup.gi`).
Gegeben: `one_mem`, `mul_mem`, `inv_mem`, `Subgroup.mem_inf`, `Subgroup.mem_bot`,
`Subgroup.mem_top`, `Subgroup.ext`, `SetLike.le_def`, `Subgroup.mem_comap`, `Subgroup.mem_map`.

| # | Aussage | Lemma | Quelle |
|---|---|---|---|
| 1 | `a ∈ (⊥ : Subgroup G) → a = 1` und `a ∈ (⊤ : Subgroup G)` | | 2.5-a Ex 14, 15 |
| 2 | `a ∈ H → b ∈ H → a * b⁻¹ ∈ H` | | 2.5-a Ex 16, 17; FM 07 Sheet1 l.46 |
| 3 | `a⁻¹ ∈ H ↔ a ∈ H` | `inv_mem_iff` | FM 07 Sheet1 l.52 |
| 4 | `a ∈ H → (a * b ∈ H ↔ b ∈ H)` | `Subgroup.mul_mem_cancel_left` | FM 07 Sheet1 l.57 |
| 5 | `(∀ a, a ∈ H ↔ a ∈ K) → H = K` | | 2.5-a Ex 18 |
| 6 | Der Kern als Untergruppe, Feld für Feld (`: Subgroup G`) | | FM 07 Sheet2 l.82 |
| 7 (E) | Die konjugierte Untergruppe `x H x⁻¹`, Feld für Feld | | FM 07 Sheet1 l.109–116; MIL C09 S01 l.88 |
| 8 | `S ≤ T → S.comap f ≤ T.comap f` | `Subgroup.comap_mono` | FM 07 Sheet2 l.118; MIL C09 S01 l.122 |
| 9 | `GaloisConnection (Subgroup.map f) (Subgroup.comap f)`, von Hand | `Subgroup.gc_map_comap` | Kap. 2.4 `galois-connections` |
| 10 | `(H ⊔ K).map f = H.map f ⊔ K.map f`, aus 9 und Boss 1 von W4 | | |
| Boss | `(∀ a b, (a ∈ H ∨ a ∈ K) → (b ∈ H ∨ b ∈ K) → (a * b ∈ H ∨ a * b ∈ K)) → H ≤ K ∨ K ≤ H`: die Vereinigung zweier Untergruppen ist nur dann eine, wenn eine die andere enthält | | klassisch |

### Welt 9: Ringe

`[Ring R]` bzw. `[CommRing R]`. Kap. `rings-and-fields`.
Gegeben: die Ringaxiome mit Mathlibs Namen: `add_assoc`, `add_comm`, `zero_add`, `neg_add_cancel`,
`mul_assoc`, `one_mul`, `mul_one`, `mul_add`, `add_mul`, `sub_eq_add_neg`.

| # | Aussage | Lemma | Quelle |
|---|---|---|---|
| 1 | `a + 0 = a` | `add_zero` | MIL C02 S02 l.40 |
| 2 | `a + b = a + c → b = c` | `add_left_cancel` | MIL C02 S02 l.59 |
| 3 | `a * 0 = 0` | `mul_zero` | MIL C02 S02 l.65 |
| 4 | `0 * a = 0` | `zero_mul` | MIL C02 S02 l.70 |
| 5 | `a + b = 0 → -a = b` | `neg_eq_of_add_eq_zero_right` | MIL C02 S02 l.73 (dort `neg_eq_of_add_eq_zero`) |
| 6 | `- -a = a` | `neg_neg` | MIL C02 S02 l.83 |
| 7 | `(-a) * b = -(a * b)` | `neg_mul` | 2.5-a Ex 5 |
| 8 | `(a + b) * (a - b) = a ^ 2 - b ^ 2` in `CommRing`: Belohnung `ring` | | 2.5-a Ex 6; MIL C02 S02 l.29 |
| 9 | `f : R →+* S`: `f (a + b) = f a + f b` und `f 0 = 0` | | 2.5-a Ex 10, 11 |
| 10 (E) | `f : ℤ →+* R`: `f n = n` | `eq_intCast` | 2.5-a Ex 22 |
| Boss | Boolescher Ring: `(∀ a : R, a * a = a) → (∀ a, a + a = 0) ∧ ∀ a b, a * b = b * a` | | klassisch; Mathlib `BooleanRing`; `Bool` mit `xor`/`&&` ist einer (vgl. CLAUDE.md, 24.11.) |

Der Boss läuft ohne `ring`: `ring` setzt Kommutativität voraus, die erst bewiesen wird.

### Welt 10: Körper und Ideale

`[Field K]`, `I : Ideal R`. Kap. `rings-and-fields`, `quotients`.
Gegeben: `mul_inv_cancel₀`, `Ideal.Quotient.eq_zero_iff_mem`, `Ideal.eq_top_iff_one`,
`Ideal.mul_mem_left`, `Submodule.mem_bot` (für `I = ⊥`).

| # | Aussage | Lemma | Quelle |
|---|---|---|---|
| 1 | `a ≠ 0 → a * a⁻¹ = 1` | | 2.5-a Ex 7 |
| 2 | `a ≠ 0 → a * b = 1 → b = a⁻¹` | | 2.5-a Ex 8 |
| 3 | `b ≠ 0 → (a / b) * b = a` | `div_mul_cancel₀` | 2.5-a Ex 9 |
| 4 | `a * b = 0 → a = 0 ∨ b = 0`, per `by_cases` | `mul_eq_zero` (eine Richtung) | Kap. |
| 5 | `r ∈ I → Ideal.Quotient.mk I r = 0` | | 2.5-a Ex 19 |
| 6 | `Ideal.Quotient.mk I (a * b) = Ideal.Quotient.mk I a * Ideal.Quotient.mk I b` | | 2.5-a Ex 20 |
| 7 | `(3 : ZMod 7) * 5 = 1`, per `decide` | | 2.5-a Ex 21 |
| Boss | Ein Körper hat nur triviale Ideale: `I = ⊥ ∨ I = ⊤` | `Ideal.eq_bot_or_top` | Mathlib |

### Extra-Welt: Der größte Fixpunkt

Dual zu W3, für wer mehr will. `OrderHom.gfp`, gegeben `gfp_def : gfp f = sSup {a | a ≤ f a}`.

| # | Aussage | Lemma | Quelle |
|---|---|---|---|
| 1 | `a ≤ f a → a ≤ gfp f` | `OrderHom.le_gfp` | 2.4-a Ex 19 |
| 2 | `f (gfp f) = gfp f` | `OrderHom.map_gfp` | 2.4-a Ex 18 |
| 3 | `gfp OrderHom.id = ⊤` | | 2.4-a Ex 22 |
| 4 | `lfp f ≤ gfp f` | `OrderHom.lfp_le_gfp` | 2.4-a Ex 20 |
| Boss | Jede monotone Abbildung `Set X →o Set X` hat einen Fixpunkt | | 2.4-a Ex 23 |

## Abdeckung der Blätter

Jede Aufgabe kommt wieder:

| Blatt | Aufgabe → Welt.Level |
|---|---|
| `2.4-a` | 1→2.2 · 2→2.3 · 3→2.1 · 4→2.7 · 5→2.4 · 6→1.4 · 7→1.7 · 8→1.6 · 9→1.5 · 10→1.Boss · 11, 12→3.1 · 13→3.2 · 14→3.5 · 15→3.Boss · 16→3.6 · 17→3.8 · 18→E.2 · 19→E.1 · 20→E.4 · 21→3.9 · 22→E.3 · 23→E.Boss · 24→3.10 · 25→4.1 · 26→4.Boss 2 · 27→4.5 · 28→4.6 |
| `2.5-a` | 1→6.6 · 2→5.2 · 3→6.7 · 4→6.3 · 5→9.7 · 6→9.8 · 7→10.1 · 8→10.2 · 9→10.3 · 10, 11→9.9 · 12→7.4 · 13→7.5 · 14, 15→8.1 · 16, 17→8.2 · 18→8.5 · 19→10.5 · 20→10.6 · 21→10.7 · 22→9.10 |

Neu gegenüber den Blättern: alle Bosse außer denen von W1, W3 und Boss 2 von W4 (die stehen schon auf
`2.4-a`), die Herleitungen aus Axiomen
(W5, W9 Level 1–6), `sup_le_iff`, `eq_of_forall_ge_iff`, die Galois-Verbindung `map`/`comap` für
Untergruppen.

## Offene Fragen

1. **Umfang.** Rund 85 Levels (ohne (E) etwa 75) gegen heute 50 Aufgaben, in der Woche von Test 4.
   Levels sind kürzer als Blattaufgaben; ob es passt, zeigt erst ein Durchspielen mit Zeitmessung.
   Falls zu lang: W10 und die Extra-Welt als freiwillig.
2. **Restblatt** für `class`/`extends` (Kapitel 2.5, *navigating-hierarchy*) oder nichts?
3. **Boards** (Hasse-Diagramme, Cayley-Tafeln): erste Fassung ohne; später?
4. **Repo, Name, URL.**
5. **Beim Einsatz** nachziehen: `plan.md` (W13), Organization, Kopf der Kapitel 2.4/2.5 (Link aufs
   Spiel), `Checks/README.md`; `2.4-a`/`2.5-a` samt Zeugen löschen oder als Archiv behalten.
