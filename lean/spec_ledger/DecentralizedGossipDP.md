# Kernel SpecAudit Ledger: `DecentralizedGossipDP.lean`

> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via `scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing. Section 1 includes full transitive local `def`/`structure`/`inductive`/`abbrev` closure for all headline theorems, witnesses, and negative controls (no definition cap).

## 0. Kernel Integrity & Axiom Metrics

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Papers/DecentralizedGossipDP.lean` |
| Module | `DPTheory.Papers.DecentralizedGossipDP` |
| SHA-256 | `f4eb32f5bae695d2ca162c4df7ca4c402df712732ba6c693ebf29286e170e080` |
| Line Count | 2,684 |
| Total Local Kernel Declarations | 411 |
| User-Visible Declarations | 195 (195 public, 0 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 0 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 2 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 0 |
| Headline Transitive Local Defs Included | 70 / 70 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 2 |
| Negative-Control / Anti-Gaming Theorems | 3 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (72)

### `DPTheory.DecentralizedGossip.replayMass` (`def`, L97)

```lean
def DPTheory.DecentralizedGossip.replayMass :
{I R X B : Type} →
  [Fintype I] →
    [DecidableEq I] → [Fintype R] → (I → R → ℝ) → (I → X → B → R → Bool) → (I → X) → (I → B) → ℝ
:=
fun {I R X B} [Fintype I] [DecidableEq I] [Fintype R] p accept x b =>
  ∑ r, if ∀ (i : I), accept i (x i) (b i) (r i) = true then ∏ i, p i (r i) else 0
```

### `DPTheory.DecentralizedGossip.kernel` (`def`, L103)

```lean
def DPTheory.DecentralizedGossip.kernel :
{R : Type} → [Fintype R] → (R → ℝ) → (R → Bool) → ℝ
:=
fun {R} [Fintype R] p ok => ∑ r, if ok r = true then p r else 0
```

### `DPTheory.DecentralizedGossip.slope` (`def`, L132)

```lean
def DPTheory.DecentralizedGossip.slope :
ℝ → ℝ
:=
fun E => (E - 1) / (E + 1)
```

### `DPTheory.DecentralizedGossip.lcTerm` (`def`, L134)

```lean
def DPTheory.DecentralizedGossip.lcTerm :
ℝ → ℝ → ℝ
:=
fun a b => (a - b) ^ 2 / (a + b)
```

### `DPTheory.DecentralizedGossip.leCam` (`def`, L177)

```lean
def DPTheory.DecentralizedGossip.leCam :
{Y : Type} → [Fintype Y] → (Y → ℝ) → (Y → ℝ) → ℝ
:=
fun {Y} [Fintype Y] p q => (∑ i, DPTheory.DecentralizedGossip.lcTerm (p i) (q i)) / 2
```

### `DPTheory.DecentralizedGossip.excess` (`def`, L179)

```lean
def DPTheory.DecentralizedGossip.excess :
{Y : Type} → [Fintype Y] → (Y → ℝ) → (Y → ℝ) → ℝ → ℝ
:=
fun {Y} [Fintype Y] p q E => ∑ i, max (p i - E * q i) 0
```

### `DPTheory.DecentralizedGossip.atoms` (`def`, L199)

```lean
def DPTheory.DecentralizedGossip.atoms :
{Y : Type} → [inst : MeasurableSpace Y] → MeasureTheory.Measure Y → Y → ℝ
:=
fun {Y} [MeasurableSpace Y] μ i => μ.real {i}
```

### `DPTheory.DecentralizedGossip.revealRR` (`def`, L238)

```lean
def DPTheory.DecentralizedGossip.revealRR :
ℝ → ℝ → Fin 4 → ℝ
:=
fun E δ => ![δ, 0, E * ((1 - δ) / (E + 1)), (1 - δ) / (E + 1)]
```

### `DPTheory.DecentralizedGossip.swapRR` (`def`, L241)

```lean
def DPTheory.DecentralizedGossip.swapRR :
ℝ → ℝ → Fin 4 → ℝ
:=
fun E δ => ![0, δ, (1 - δ) / (E + 1), E * ((1 - δ) / (E + 1))]
```

### `DPTheory.DecentralizedGossip.boundary` (`def`, L282)

```lean
def DPTheory.DecentralizedGossip.boundary :
{V : Type} → [Fintype V] → [DecidableEq V] → (V → V → Bool) → Finset V → Finset V
:=
fun {V} [Fintype V] [DecidableEq V] G C => {v ∈ Finset.univ \ C | ∃ u ∈ C, G u v = true}
```

### `DPTheory.DecentralizedGossip.joined` (`def`, L286)

```lean
def DPTheory.DecentralizedGossip.joined :
{V : Type} → [DecidableEq V] → (V → V → Bool) → Finset V → Prop
:=
fun {V} [DecidableEq V] G C =>
  ∀ A ⊆ C, A.Nonempty → (C \ A).Nonempty → ∃ a ∈ A, ∃ b ∈ C \ A, G a b = true
```

### `DPTheory.DecentralizedGossip.isolable` (`def`, L290)

```lean
def DPTheory.DecentralizedGossip.isolable :
{V : Type} → [Fintype V] → [DecidableEq V] → (V → V → Bool) → ℕ → Finset V → Prop
:=
fun {V} [Fintype V] [DecidableEq V] G k C =>
  C.Nonempty ∧
    DPTheory.DecentralizedGossip.joined G C ∧ (DPTheory.DecentralizedGossip.boundary G C).card ≤ k
```

### `DPTheory.DecentralizedGossip.cover` (`def`, L293)

```lean
def DPTheory.DecentralizedGossip.cover :
{V : Type} → [Fintype V] → [DecidableEq V] → (V → V → Bool) → ℕ → (V → ℝ) → Prop
:=
fun {V} [Fintype V] [DecidableEq V] G k w =>
  (∀ (i : V), 0 ≤ w i) ∧
    ∀ (C : Finset V), DPTheory.DecentralizedGossip.isolable G k C → 1 ≤ ∑ i ∈ C, w i
```

### `DPTheory.DecentralizedGossip.resilient` (`def`, L296)

```lean
def DPTheory.DecentralizedGossip.resilient :
{V : Type} → [Fintype V] → [DecidableEq V] → (V → V → Bool) → ℕ → Prop
:=
fun {V} [Fintype V] [DecidableEq V] G k =>
  ∀ (S : Finset V), S.card ≤ k → DPTheory.DecentralizedGossip.joined G (Finset.univ \ S)
```

### `DPTheory.DecentralizedGossip.clique` (`def`, L299)

```lean
def DPTheory.DecentralizedGossip.clique :
{V : Type} → [DecidableEq V] → V → V → Bool
:=
fun {V} [DecidableEq V] a b => decide (a ≠ b)
```

### `DPTheory.DecentralizedGossip.PairInput` (`abbrev`, L413)

```lean
abbrev DPTheory.DecentralizedGossip.PairInput :
Type
:=
ℤ × ℤ
```

### `DPTheory.DecentralizedGossip.oneChange` (`def`, L414)

```lean
def DPTheory.DecentralizedGossip.oneChange :
DPTheory.DecentralizedGossip.PairInput → DPTheory.DecentralizedGossip.PairInput → Prop
:=
fun x y => x.1 = y.1 ∧ |x.2 - y.2| ≤ 1 ∨ x.2 = y.2 ∧ |x.1 - y.1| ≤ 1
```

### `DPTheory.DecentralizedGossip.noisy` (`def`, L417)

```lean
def DPTheory.DecentralizedGossip.noisy :
{X : Type} → (X → ℤ) → (ε : ℝ) → 0 < ε → X → MeasureTheory.Measure ℤ
:=
fun {X} q ε h x =>
  (DPTheory.discLapMech q 1 DPTheory.DecentralizedGossip.noisy._proof_1 ε h x).toMeasure
```

### `DPTheory.DecentralizedGossip.independentView` (`def`, L433)

```lean
def DPTheory.DecentralizedGossip.independentView :
(ε : ℝ) → 0 < ε → DPTheory.DecentralizedGossip.PairInput → MeasureTheory.Measure (ℤ × ℤ)
:=
fun ε h x =>
  (DPTheory.DecentralizedGossip.noisy Prod.fst ε h x).prod
    (DPTheory.DecentralizedGossip.noisy Prod.snd ε h x)
```

### `DPTheory.DecentralizedGossip.maskedView` (`def`, L453)

```lean
def DPTheory.DecentralizedGossip.maskedView :
(a b : ℝ) → 0 < a → 0 < b → DPTheory.DecentralizedGossip.PairInput → MeasureTheory.Measure (ℤ × ℤ)
:=
fun a b ha hb x =>
  MeasureTheory.Measure.map (fun z => (x.1 + z.1 - z.2, x.2 + z.2))
    ((DPTheory.discLapPMF a ha).toMeasure.prod (DPTheory.discLapPMF b hb).toMeasure)
```

### `DPTheory.DecentralizedGossip.lapVar` (`def`, L498)

```lean
def DPTheory.DecentralizedGossip.lapVar :
ℝ → ℝ
:=
fun a => 2 * Real.exp (-a) / (1 - Real.exp (-a)) ^ 2
```

### `DPTheory.DecentralizedGossip.twoRisk` (`def`, L522)

```lean
def DPTheory.DecentralizedGossip.twoRisk :
(a : ℝ) → 0 < a → ℝ
:=
fun a ha =>
  ∫ (u : ℤ),
    ∫ (v : ℤ),
      (↑u + ↑v) ^ 2 ∂(DPTheory.discLapPMF a ha).toMeasure ∂(DPTheory.discLapPMF a ha).toMeasure
```

### `DPTheory.DecentralizedGossip.threeRisk` (`def`, L525)

```lean
def DPTheory.DecentralizedGossip.threeRisk :
(a : ℝ) → 0 < a → ℝ
:=
fun a ha =>
  ∫ (u : ℤ),
    ∫ (v : ℤ),
      ∫ (w : ℤ),
        (↑u + ↑v + ↑w) ^
          2 ∂(DPTheory.discLapPMF a
            ha).toMeasure ∂(DPTheory.discLapPMF a
          ha).toMeasure ∂(DPTheory.discLapPMF a ha).toMeasure
```

### `DPTheory.DecentralizedGossip.stretch` (`def`, L560)

```lean
def DPTheory.DecentralizedGossip.stretch :
ℝ → ℝ → ℝ
:=
fun γ x => 2 * x / (1 - γ) - 1
```

### `DPTheory.DecentralizedGossip.crossing` (`def`, L677)

```lean
def DPTheory.DecentralizedGossip.crossing :
{V : Type} → [Fintype V] → [DecidableEq V] → (V → V → Bool) → Finset V → ℝ
:=
fun {V} [Fintype V] [DecidableEq V] G S =>
  ∑ i ∈ S, ∑ j ∈ Finset.univ \ S, if G i j = true then 1 else 0
```

### `DPTheory.DecentralizedGossip.pendant` (`def`, L729)

```lean
def DPTheory.DecentralizedGossip.pendant :
{N L : ℕ} → (Fin L ↪ Fin N) → Fin N ⊕ Fin L → Fin N ⊕ Fin L → Bool
:=
fun {N L} f x x_1 =>
  match x, x_1 with
  | Sum.inl a, Sum.inl b => DPTheory.DecentralizedGossip.clique a b
  | Sum.inl a, Sum.inr j => decide (a = f j)
  | Sum.inr j, Sum.inl a => decide (a = f j)
  | Sum.inr val, Sum.inr val_1 => false
```

### `DPTheory.DecentralizedGossip.bit` (`def`, L794)

```lean
def DPTheory.DecentralizedGossip.bit :
Bool → ℤ
:=
fun a => if a = true then 1 else 0
```

### `DPTheory.DecentralizedGossip.weight` (`def`, L795)

```lean
def DPTheory.DecentralizedGossip.weight :
{n : ℕ} → (Fin n → Bool) → ℤ
:=
fun {n} a => ∑ j, DPTheory.DecentralizedGossip.bit (a j)
```

### `DPTheory.DecentralizedGossip.signedIP` (`def`, L796)

```lean
def DPTheory.DecentralizedGossip.signedIP :
{n : ℕ} → (Fin n → Bool) → (Fin n → Bool) → ℤ
:=
fun {n} a b =>
  ∑ j,
    (2 * DPTheory.DecentralizedGossip.bit (a j) - 1) *
      (2 * DPTheory.DecentralizedGossip.bit (b j) - 1)
```

### `DPTheory.DecentralizedGossip.execute` (`def`, L868)

```lean
def DPTheory.DecentralizedGossip.execute :
{I X R M B : Type} →
  (I → (I → M) → B) → (I → X → R → List B → M) → (I → X) → (I → R) → ℕ → List (I → M)
:=
fun {I X R M B} observe send x r x_1 =>
  Nat.brecOn x_1 (DPTheory.DecentralizedGossip.execute._f observe send x r)
```

### `DPTheory.DecentralizedGossip.matchesLocal` (`def`, L878)

```lean
def DPTheory.DecentralizedGossip.matchesLocal :
{M B : Type} → (List B → M) → List (M × B) → Prop
:=
fun {M B} emit x => List.brecOn x (DPTheory.DecentralizedGossip.matchesLocal._f emit)
```

### `DPTheory.DecentralizedGossip.incident` (`def`, L882)

```lean
def DPTheory.DecentralizedGossip.incident :
{I M B : Type} → (I → (I → M) → B) → List (I → M) → I → List (M × B)
:=
fun {I M B} observe h i => List.map (fun m => (m i, observe i m)) h
```

### `DPTheory.DecentralizedGossip.closedN` (`def`, L1033)

```lean
def DPTheory.DecentralizedGossip.closedN :
{V : Type} → [Fintype V] → [DecidableEq V] → (V → V → Bool) → Finset V → Finset V
:=
fun {V} [Fintype V] [DecidableEq V] G A => A ∪ DPTheory.DecentralizedGossip.boundary G A
```

### `DPTheory.DecentralizedGossip.smallCut` (`def`, L1062)

```lean
def DPTheory.DecentralizedGossip.smallCut :
{V : Type} → [Fintype V] → [DecidableEq V] → (V → V → Bool) → ℕ → Finset V → Prop
:=
fun {V} [Fintype V] [DecidableEq V] G k C =>
  C.Nonempty ∧ (DPTheory.DecentralizedGossip.boundary G C).card ≤ k
```

### `DPTheory.DecentralizedGossip.minimalCut` (`def`, L1064)

```lean
def DPTheory.DecentralizedGossip.minimalCut :
{V : Type} → [Fintype V] → [DecidableEq V] → (V → V → Bool) → ℕ → Finset V → Prop
:=
fun {V} [Fintype V] [DecidableEq V] G k C =>
  DPTheory.DecentralizedGossip.smallCut G k C ∧
    ∀ D ⊆ C, DPTheory.DecentralizedGossip.smallCut G k D → D = C
```

### `DPTheory.DecentralizedGossip.packing` (`def`, L1091)

```lean
def DPTheory.DecentralizedGossip.packing :
{V : Type} → [Fintype V] → [DecidableEq V] → (V → V → Bool) → ℕ → Finset (Finset V) → Prop
:=
fun {V} [Fintype V] [DecidableEq V] G k F =>
  (∀ A ∈ F, DPTheory.DecentralizedGossip.isolable G k A) ∧ (↑F).PairwiseDisjoint id
```

### `DPTheory.DecentralizedGossip.ν` (`def`, L1094)

```lean
def DPTheory.DecentralizedGossip.ν :
{V : Type} → [Fintype V] → [DecidableEq V] → (V → V → Bool) → ℕ → ℕ
:=
fun {V} [Fintype V] [DecidableEq V] G k =>
  (Finset.filter (DPTheory.DecentralizedGossip.packing G k) Finset.univ).sup Finset.card
```

### `DPTheory.DecentralizedGossip.collectorA` (`def`, L1315)

```lean
def DPTheory.DecentralizedGossip.collectorA :
(n : ℕ) → (a : ℝ) → 0 < a → (Fin n → Bool) → MeasureTheory.Measure ((Fin n → ℤ) × ℤ)
:=
fun n a ha x =>
  MeasureTheory.Measure.map (fun z => (z.1, z.2 - ∑ i, z.1 i))
    ((MeasureTheory.Measure.pi fun i =>
          DPTheory.DecentralizedGossip.noisy DPTheory.DecentralizedGossip.bit a ha (x i)).prod
      (DPTheory.DecentralizedGossip.noisy DPTheory.DecentralizedGossip.weight a ha x))
```

### `DPTheory.DecentralizedGossip.masks` (`def`, L1324)

```lean
def DPTheory.DecentralizedGossip.masks :
(n : ℕ) → (a : ℝ) → 0 < a → MeasureTheory.Measure (Fin n → ℤ)
:=
fun n a ha => MeasureTheory.Measure.pi fun x => (DPTheory.discLapPMF a ha).toMeasure
```

### `DPTheory.DecentralizedGossip.collectorB` (`def`, L1378)

```lean
def DPTheory.DecentralizedGossip.collectorB :
(n : ℕ) → (a : ℝ) → 0 < a → (Fin n → Bool) → MeasureTheory.Measure (((Fin n → ℤ) × ℤ) × ℤ)
:=
fun n a ha x =>
  MeasureTheory.Measure.map (fun z => (z.2, z.1 + z.2.2))
    ((DPTheory.DecentralizedGossip.noisy DPTheory.DecentralizedGossip.weight a ha x).prod
      ((DPTheory.DecentralizedGossip.masks n a ha).prod (DPTheory.discLapPMF a ha).toMeasure))
```

### `DPTheory.DecentralizedGossip.Channel` (`structure`, L1587)

```lean
structure DPTheory.DecentralizedGossip.Channel : {V : Type} → (V → V → Bool) → (R P : Type) → Type → [Fintype R] → [Fintype P] → Type where
  .root : {V : Type} →
  {G : V → V → Bool} →
    {R P M : Type} →
      [inst : Fintype R] → [inst_1 : Fintype P] → DPTheory.DecentralizedGossip.Channel G R P M → V
  .rounds : {V : Type} →
  {G : V → V → Bool} →
    {R P M : Type} →
      [inst : Fintype R] → [inst_1 : Fintype P] → DPTheory.DecentralizedGossip.Channel G R P M → ℕ
  .pub : {V : Type} →
  {G : V → V → Bool} →
    {R P M : Type} →
      [inst : Fintype R] →
        [inst_1 : Fintype P] → DPTheory.DecentralizedGossip.Channel G R P M → P → ℝ
  .tape : {V : Type} →
  {G : V → V → Bool} →
    {R P M : Type} →
      [inst : Fintype R] →
        [inst_1 : Fintype P] → DPTheory.DecentralizedGossip.Channel G R P M → V → R → ℝ
  .pub_nn : ∀ {V : Type} {G : V → V → Bool} {R P M : Type} [inst : Fintype R] [inst_1 : Fintype P]
  (self : DPTheory.DecentralizedGossip.Channel G R P M) (c : P), 0 ≤ self.pub c
  .tape_nn : ∀ {V : Type} {G : V → V → Bool} {R P M : Type} [inst : Fintype R] [inst_1 : Fintype P]
  (self : DPTheory.DecentralizedGossip.Channel G R P M) (v : V) (r : R), 0 ≤ self.tape v r
  .pub_one : ∀ {V : Type} {G : V → V → Bool} {R P M : Type} [inst : Fintype R] [inst_1 : Fintype P]
  (self : DPTheory.DecentralizedGossip.Channel G R P M), ∑ c, self.pub c = 1
  .tape_one : ∀ {V : Type} {G : V → V → Bool} {R P M : Type} [inst : Fintype R] [inst_1 : Fintype P]
  (self : DPTheory.DecentralizedGossip.Channel G R P M) (v : V), ∑ r, self.tape v r = 1
  .send : {V : Type} →
  {G : V → V → Bool} →
    {R P M : Type} →
      [inst : Fintype R] →
        [inst_1 : Fintype P] →
          DPTheory.DecentralizedGossip.Channel G R P M →
            P → V → Bool → R → List (V → Option M) → V → M
  .read : {V : Type} →
  {G : V → V → Bool} →
    {R P M : Type} →
      [inst : Fintype R] →
        [inst_1 : Fintype P] →
          DPTheory.DecentralizedGossip.Channel G R P M → P → Bool → R → List (V → Option M) → ℝ
```

### `DPTheory.DecentralizedGossip.Coins` (`abbrev`, L1601)

```lean
abbrev DPTheory.DecentralizedGossip.Coins :
Type → Type → Type → Type
:=
fun V R P => P × (V → R)
```

### `DPTheory.DecentralizedGossip.Channel.mass` (`def`, L1606)

```lean
def DPTheory.DecentralizedGossip.Channel.mass :
{V R P M : Type} →
  [Fintype V] →
    [inst : Fintype R] →
      [inst_1 : Fintype P] →
        {G : V → V → Bool} →
          DPTheory.DecentralizedGossip.Channel G R P M →
            DPTheory.DecentralizedGossip.Coins V R P → ℝ
:=
fun {V R P M} [Fintype V] [Fintype R] [Fintype P] {G} A r => A.pub r.1 * ∏ v, A.tape v (r.2 v)
```

### `DPTheory.DecentralizedGossip.Channel.inbox` (`def`, L1617)

```lean
def DPTheory.DecentralizedGossip.Channel.inbox :
{V M : Type} → (V → V → Bool) → V → (V → V → M) → V → Option M
:=
fun {V M} G v m u => if (G u v && G v u) = true then some (m u v) else none
```

### `DPTheory.DecentralizedGossip.Channel.hist` (`def`, L1620)

```lean
def DPTheory.DecentralizedGossip.Channel.hist :
{V R P M : Type} →
  [inst : Fintype R] →
    [inst_1 : Fintype P] →
      {G : V → V → Bool} →
        DPTheory.DecentralizedGossip.Channel G R P M →
          (V → Bool) → DPTheory.DecentralizedGossip.Coins V R P → List (V → V → M)
:=
fun {V R P M} [Fintype R] [Fintype P] {G} A x r =>
  DPTheory.DecentralizedGossip.execute (DPTheory.DecentralizedGossip.Channel.inbox G) (A.send r.1) x
    r.2 A.rounds
```

### `DPTheory.DecentralizedGossip.Channel.output` (`def`, L1623)

```lean
def DPTheory.DecentralizedGossip.Channel.output :
{V R P M : Type} →
  [inst : Fintype R] →
    [inst_1 : Fintype P] →
      {G : V → V → Bool} →
        DPTheory.DecentralizedGossip.Channel G R P M →
          (V → Bool) → DPTheory.DecentralizedGossip.Coins V R P → ℝ
:=
fun {V R P M} [Fintype R] [Fintype P] {G} A x r =>
  A.read r.1 (x A.root) (r.2 A.root)
    (List.map (DPTheory.DecentralizedGossip.Channel.inbox G A.root) (A.hist x r))
```

### `DPTheory.DecentralizedGossip.Channel.risk` (`def`, L1626)

```lean
def DPTheory.DecentralizedGossip.Channel.risk :
{V R P M : Type} →
  [Fintype V] →
    [DecidableEq V] →
      [inst : Fintype R] →
        [inst_1 : Fintype P] →
          {G : V → V → Bool} → DPTheory.DecentralizedGossip.Channel G R P M → (V → Bool) → ℝ
:=
fun {V R P M} [Fintype V] [DecidableEq V] [Fintype R] [Fintype P] {G} A x =>
  ∑ r, A.mass r * |A.output x r - ∑ v, ↑(DPTheory.DecentralizedGossip.bit (x v))|
```

### `DPTheory.DecentralizedGossip.Channel.same` (`def`, L1629)

```lean
def DPTheory.DecentralizedGossip.Channel.same :
{V R P M : Type} →
  [inst : Fintype R] →
    [inst_1 : Fintype P] →
      {G : V → V → Bool} →
        DPTheory.DecentralizedGossip.Channel G R P M →
          Finset V →
            (V → Bool) →
              DPTheory.DecentralizedGossip.Coins V R P →
                (V → Bool) → DPTheory.DecentralizedGossip.Coins V R P → Prop
:=
fun {V R P M} [Fintype R] [Fintype P] {G} A S x r y s =>
  r.1 = s.1 ∧
    ∀ v ∈ S,
      x v = y v ∧
        r.2 v = s.2 v ∧
          List.map (DPTheory.DecentralizedGossip.Channel.inbox G v) (A.hist x r) =
            List.map (DPTheory.DecentralizedGossip.Channel.inbox G v) (A.hist y s)
```

### `DPTheory.DecentralizedGossip.histogram` (`def`, L1639)

```lean
def DPTheory.DecentralizedGossip.histogram :
{Ω Y : Type} → [Fintype Ω] → (Ω → ℝ) → (Ω → Y) → Y → ℝ
:=
fun {Ω Y} [Fintype Ω] w f y => ∑ r with f r = y, w r
```

### `DPTheory.DecentralizedGossip.PairwiseChannelDP` (`def`, L1642)

```lean
def DPTheory.DecentralizedGossip.PairwiseChannelDP :
{V R P M : Type} →
  [Fintype V] →
    [DecidableEq V] →
      [inst : Fintype R] →
        [inst_1 : Fintype P] →
          {G : V → V → Bool} → DPTheory.DecentralizedGossip.Channel G R P M → ℕ → ℝ → ℝ → Prop
:=
fun {V R P M} [Fintype V] [DecidableEq V] [Fintype R] [Fintype P] {G} A k ε δ =>
  0 ≤ ε ∧
    0 ≤ δ ∧
      ∀ (S : Finset V),
        S.card ≤ k →
          ∀ (Y : Type) [inst_4 : Fintype Y]
            (f : (V → Bool) → DPTheory.DecentralizedGossip.Coins V R P → Y),
            (∀ (x : V → Bool) (r : DPTheory.DecentralizedGossip.Coins V R P) (y : V → Bool)
                (s : DPTheory.DecentralizedGossip.Coins V R P), A.same S x r y s → f x r = f y s) →
              ∀ u ∉ S,
                ∀ (x y : V → Bool),
                  (∀ (v : V), v ≠ u → x v = y v) →
                    DPTheory.DecentralizedGossip.excess
                        (DPTheory.DecentralizedGossip.histogram A.mass (f x))
                        (DPTheory.DecentralizedGossip.histogram A.mass (f y)) (Real.exp ε) ≤
                      δ
```

### `DPTheory.DecentralizedGossip.Channel.cut` (`def`, L1668)

```lean
def DPTheory.DecentralizedGossip.Channel.cut :
{V R P M : Type} →
  [DecidableEq V] →
    [inst : Fintype R] →
      [inst_1 : Fintype P] →
        {G : V → V → Bool} →
          DPTheory.DecentralizedGossip.Channel G R P M →
            Finset V →
              (V → Bool) → DPTheory.DecentralizedGossip.Coins V R P → P × (V → V → List (Option M))
:=
fun {V R P M} [DecidableEq V] [Fintype R] [Fintype P] {G} A C x r =>
  (r.1, fun u v =>
    if u ∈ C ↔ v ∈ C then []
    else List.map (fun m => DPTheory.DecentralizedGossip.Channel.inbox G v m u) (A.hist x r))
```

### `DPTheory.DecentralizedGossip.CutExperiment.avg` (`def`, L1734)

```lean
def DPTheory.DecentralizedGossip.CutExperiment.avg :
{Ω : Type} → [Fintype Ω] → (Ω → ℝ) → (Ω → ℝ) → ℝ
:=
fun {Ω} [Fintype Ω] w f => ∑ x, w x * f x
```

### `DPTheory.DecentralizedGossip.CutExperiment.coin` (`def`, L1804)

```lean
def DPTheory.DecentralizedGossip.CutExperiment.coin :
ℝ → Bool → ℝ
:=
fun p b => if b = true then p else 1 - p
```

### `DPTheory.DecentralizedGossip.CutExperiment.prior` (`def`, L1805)

```lean
def DPTheory.DecentralizedGossip.CutExperiment.prior :
{I : Type} → [Fintype I] → ℝ → (I → Bool) → ℝ
:=
fun {I} [Fintype I] p x => ∏ i, DPTheory.DecentralizedGossip.CutExperiment.coin p (x i)
```

### `DPTheory.DecentralizedGossip.CutExperiment.sc` (`def`, L1806)

```lean
def DPTheory.DecentralizedGossip.CutExperiment.sc :
ℝ → Bool → ℝ
:=
fun p b => (if b = true then 1 else -1) / DPTheory.DecentralizedGossip.CutExperiment.coin p b
```

### `DPTheory.DecentralizedGossip.CutExperiment.theta` (`def`, L1850)

```lean
def DPTheory.DecentralizedGossip.CutExperiment.theta :
ℝ → ℝ → ℝ
:=
fun ε δ =>
  DPTheory.DecentralizedGossip.slope (Real.exp ε) ^ 2 +
    (1 - DPTheory.DecentralizedGossip.slope (Real.exp ε) ^ 2) * δ
```

### `DPTheory.DecentralizedGossip.CutExperiment.Blocks` (`structure`, L1886)

```lean
structure DPTheory.DecentralizedGossip.CutExperiment.Blocks : {V : Type} → [Fintype V] → [DecidableEq V] → (V → V → Bool) → V → ℕ → Type → Type where
  .set : {V : Type} →
  [inst : Fintype V] →
    [inst_1 : DecidableEq V] →
      {G : V → V → Bool} →
        {root : V} →
          {k : ℕ} →
            {I : Type} → DPTheory.DecentralizedGossip.CutExperiment.Blocks G root k I → I → Finset V
  .rep : {V : Type} →
  [inst : Fintype V] →
    [inst_1 : DecidableEq V] →
      {G : V → V → Bool} →
        {root : V} →
          {k : ℕ} →
            {I : Type} → DPTheory.DecentralizedGossip.CutExperiment.Blocks G root k I → I → V
  .mem : ∀ {V : Type} [inst : Fintype V] [inst_1 : DecidableEq V] {G : V → V → Bool} {root : V} {k : ℕ}
  {I : Type} (self : DPTheory.DecentralizedGossip.CutExperiment.Blocks G root k I) (i : I),
  self.rep i ∈ self.set i
  .away : ∀ {V : Type} [inst : Fintype V] [inst_1 : DecidableEq V] {G : V → V → Bool} {root : V} {k : ℕ}
  {I : Type} (self : DPTheory.DecentralizedGossip.CutExperiment.Blocks G root k I) (i : I),
  root ∉ self.set i
  .sep : ∀ {V : Type} [inst : Fintype V] [inst_1 : DecidableEq V] {G : V → V → Bool} {root : V} {k : ℕ}
  {I : Type} (self : DPTheory.DecentralizedGossip.CutExperiment.Blocks G root k I) (i j : I),
  i ≠ j → Disjoint (self.set i) (self.set j)
  .small : ∀ {V : Type} [inst : Fintype V] [inst_1 : DecidableEq V] {G : V → V → Bool} {root : V} {k : ℕ}
  {I : Type} (self : DPTheory.DecentralizedGossip.CutExperiment.Blocks G root k I) (i : I),
  (DPTheory.DecentralizedGossip.boundary G (self.set i)).card ≤ k
```

### `DPTheory.DecentralizedGossip.CutExperiment.input` (`def`, L1896)

```lean
def DPTheory.DecentralizedGossip.CutExperiment.input :
{I : Type} →
  [Fintype I] →
    {V R P M : Type} →
      [inst : Fintype V] →
        [inst_1 : DecidableEq V] →
          [inst_2 : Fintype R] →
            [inst_3 : Fintype P] →
              {G : V → V → Bool} →
                (A : DPTheory.DecentralizedGossip.Channel G R P M) →
                  {k : ℕ} →
                    DPTheory.DecentralizedGossip.CutExperiment.Blocks G A.root k I →
                      (I → Bool) → V → Bool
:=
fun {I} [Fintype I] {V R P M} [Fintype V] [DecidableEq V] [Fintype R] [Fintype P] {G} A {k} D x v =>
  decide (∃ i, D.rep i = v ∧ x i = true)
```

### `DPTheory.DecentralizedGossip.CutExperiment.Run` (`abbrev`, L1916)

```lean
abbrev DPTheory.DecentralizedGossip.CutExperiment.Run :
Type → Type → Type → Type → Type
:=
fun I V R P => (I → Bool) × DPTheory.DecentralizedGossip.Coins V R P
```

### `DPTheory.DecentralizedGossip.CutExperiment.law` (`def`, L1918)

```lean
def DPTheory.DecentralizedGossip.CutExperiment.law :
{I : Type} →
  [Fintype I] →
    {V R P M : Type} →
      [Fintype V] →
        [inst : Fintype R] →
          [inst_1 : Fintype P] →
            {G : V → V → Bool} →
              DPTheory.DecentralizedGossip.Channel G R P M →
                ℝ → DPTheory.DecentralizedGossip.CutExperiment.Run I V R P → ℝ
:=
fun {I} [Fintype I] {V R P M} [Fintype V] [Fintype R] [Fintype P] {G} A p z =>
  DPTheory.DecentralizedGossip.CutExperiment.prior p z.1 * A.mass z.2
```

### `DPTheory.DecentralizedGossip.CutExperiment.answer` (`def`, L1919)

```lean
def DPTheory.DecentralizedGossip.CutExperiment.answer :
{I : Type} →
  [Fintype I] →
    {V R P M : Type} →
      [inst : Fintype V] →
        [inst_1 : DecidableEq V] →
          [inst_2 : Fintype R] →
            [inst_3 : Fintype P] →
              {G : V → V → Bool} →
                (A : DPTheory.DecentralizedGossip.Channel G R P M) →
                  {k : ℕ} →
                    DPTheory.DecentralizedGossip.CutExperiment.Blocks G A.root k I →
                      DPTheory.DecentralizedGossip.CutExperiment.Run I V R P → ℝ
:=
fun {I} [Fintype I] {V R P M} [Fintype V] [DecidableEq V] [Fintype R] [Fintype P] {G} A {k} D z =>
  A.output (DPTheory.DecentralizedGossip.CutExperiment.input A D z.1) z.2
```

### `DPTheory.DecentralizedGossip.CutExperiment.key` (`def`, L1920)

```lean
def DPTheory.DecentralizedGossip.CutExperiment.key :
{I : Type} →
  [Fintype I] →
    {V R P M : Type} →
      [inst : Fintype V] →
        [inst_1 : DecidableEq V] →
          [inst_2 : Fintype R] →
            [inst_3 : Fintype P] →
              {G : V → V → Bool} →
                (A : DPTheory.DecentralizedGossip.Channel G R P M) →
                  {k : ℕ} →
                    DPTheory.DecentralizedGossip.CutExperiment.Blocks G A.root k I →
                      I →
                        DPTheory.DecentralizedGossip.CutExperiment.Run I V R P →
                          P × (V → V → List (Option M))
:=
fun {I} [Fintype I] {V R P M} [Fintype V] [DecidableEq V] [Fintype R] [Fintype P] {G} A {k} D i z =>
  A.cut (D.set i) (DPTheory.DecentralizedGossip.CutExperiment.input A D z.1) z.2
```

### `DPTheory.DecentralizedGossip.CutExperiment.mix` (`def`, L1921)

```lean
def DPTheory.DecentralizedGossip.CutExperiment.mix :
{I : Type} →
  [DecidableEq I] →
    {V R P M : Type} →
      [inst : Fintype V] →
        [inst_1 : DecidableEq V] →
          [inst_2 : Fintype R] →
            [inst_3 : Fintype P] →
              {G : V → V → Bool} →
                (A : DPTheory.DecentralizedGossip.Channel G R P M) →
                  {k : ℕ} →
                    DPTheory.DecentralizedGossip.CutExperiment.Blocks G A.root k I →
                      I →
                        DPTheory.DecentralizedGossip.CutExperiment.Run I V R P →
                          DPTheory.DecentralizedGossip.CutExperiment.Run I V R P →
                            DPTheory.DecentralizedGossip.CutExperiment.Run I V R P
:=
fun {I} [DecidableEq I] {V R P M} [Fintype V] [DecidableEq V] [Fintype R] [Fintype P] {G} A {k} D i
    z t =>
  (Function.update t.1 i (z.1 i), z.2.1, (D.set i).piecewise z.2.2 t.2.2)
```

### `DPTheory.DecentralizedGossip.CutExperiment.score` (`def`, L1982)

```lean
def DPTheory.DecentralizedGossip.CutExperiment.score :
{I : Type} →
  [Fintype I] →
    [DecidableEq I] →
      {V R P M : Type} →
        [inst : Fintype V] →
          [inst_1 : DecidableEq V] →
            [inst_2 : Fintype R] →
              [inst_3 : Fintype P] →
                {G : V → V → Bool} →
                  (A : DPTheory.DecentralizedGossip.Channel G R P M) →
                    {k : ℕ} →
                      DPTheory.DecentralizedGossip.CutExperiment.Blocks G A.root k I →
                        ℝ → I → DPTheory.DecentralizedGossip.CutExperiment.Run I V R P → ℝ
:=
fun {I} [Fintype I] [DecidableEq I] {V R P M} [Fintype V] [DecidableEq V] [Fintype R] [Fintype P]
    {G} A {k} D p i z =>
  DPTheory.DecentralizedGossip.histogram
      (fun t =>
        DPTheory.DecentralizedGossip.CutExperiment.law A p t *
          DPTheory.DecentralizedGossip.CutExperiment.sc p (t.1 i))
      (DPTheory.DecentralizedGossip.CutExperiment.key A D i)
      (DPTheory.DecentralizedGossip.CutExperiment.key A D i z) /
    DPTheory.DecentralizedGossip.histogram (DPTheory.DecentralizedGossip.CutExperiment.law A p)
      (DPTheory.DecentralizedGossip.CutExperiment.key A D i)
      (DPTheory.DecentralizedGossip.CutExperiment.key A D i z)
```

### `DPTheory.DecentralizedGossip.CutExperiment.count` (`def`, L2126)

```lean
def DPTheory.DecentralizedGossip.CutExperiment.count :
{I : Type} → [Fintype I] → (I → Bool) → ℝ
:=
fun {I} [Fintype I] x => ∑ i, ↑(DPTheory.DecentralizedGossip.bit (x i))
```

### `DPTheory.DecentralizedGossip.CutExperiment.clip` (`def`, L2187)

```lean
def DPTheory.DecentralizedGossip.CutExperiment.clip :
ℝ → ℝ → ℝ
:=
fun L x => max (-L) (min L x)
```

### `DPTheory.DecentralizedGossip.CutExperiment.clipped` (`def`, L2229)

```lean
def DPTheory.DecentralizedGossip.CutExperiment.clipped :
{I : Type} →
  [Fintype I] →
    {V R P M : Type} →
      [inst : Fintype V] →
        [inst_1 : DecidableEq V] →
          [inst_2 : Fintype R] →
            [inst_3 : Fintype P] →
              {G : V → V → Bool} →
                (A : DPTheory.DecentralizedGossip.Channel G R P M) →
                  {k : ℕ} →
                    DPTheory.DecentralizedGossip.CutExperiment.Blocks G A.root k I →
                      ℝ → DPTheory.DecentralizedGossip.CutExperiment.Run I V R P → ℝ
:=
fun {I} [Fintype I] {V R P M} [Fintype V] [DecidableEq V] [Fintype R] [Fintype P] {G} A {k} D L z =>
  DPTheory.DecentralizedGossip.CutExperiment.clip L
    (DPTheory.DecentralizedGossip.CutExperiment.answer A D z - ↑(Fintype.card I) / 2)
```

### `DPTheory.DecentralizedGossip.silent` (`def`, L2452)

```lean
def DPTheory.DecentralizedGossip.silent :
{V : Type} → (G : V → V → Bool) → V → DPTheory.DecentralizedGossip.Channel G Unit Unit Unit
:=
fun {V} G v =>
  { root := v, rounds := 1, pub := fun x => 1, tape := fun x x_1 => 1,
    pub_nn := DPTheory.DecentralizedGossip.silent._proof_1, tape_nn := ⋯,
    pub_one := DPTheory.DecentralizedGossip.silent._proof_3, tape_one := ⋯,
    send := fun x x_1 x_2 x_3 x_4 x_5 => (), read := fun x x_1 x_2 x_3 => 0 }
```

### `DPTheory.DecentralizedGossip.centralSum` (`def`, L2478)

```lean
def DPTheory.DecentralizedGossip.centralSum :
{V : Type} → [Fintype V] → (V → Bool) → ℤ
:=
fun {V} [Fintype V] x => ∑ v, DPTheory.DecentralizedGossip.bit (x v)
```

### `DPTheory.DecentralizedGossip.adjacentBit` (`def`, L2479)

```lean
def DPTheory.DecentralizedGossip.adjacentBit :
{V : Type} → (V → Bool) → (V → Bool) → Prop
:=
fun {V} x y => ∃ i, ∀ (j : V), j ≠ i → x j = y j
```

### `DPTheory.DecentralizedGossip.SeparationVertex` (`abbrev`, L2515)

```lean
abbrev DPTheory.DecentralizedGossip.SeparationVertex :
Type
:=
Fin 40000000000 ⊕ Fin 40000000000
```

### `DPTheory.DecentralizedGossip.separationGraph` (`def`, L2519)

```lean
def DPTheory.DecentralizedGossip.separationGraph :
DPTheory.DecentralizedGossip.SeparationVertex → DPTheory.DecentralizedGossip.SeparationVertex → Bool
:=
DPTheory.DecentralizedGossip.pendant (Function.Embedding.refl (Fin 40000000000))
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (117)

### `DPTheory.DecentralizedGossip.transcriptFactorization` (`theorem`, L106)

```lean
theorem DPTheory.DecentralizedGossip.transcriptFactorization :
∀ {I R X B : Type} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : Fintype R] (p : I → R → ℝ)
  (accept : I → X → B → R → Bool) (x : I → X) (b : I → B),
  DPTheory.DecentralizedGossip.replayMass p accept x b =
    ∏ i, DPTheory.DecentralizedGossip.kernel (p i) (accept i (x i) (b i))
```

### `DPTheory.DecentralizedGossip.boundaryRatio` (`theorem`, L119)

```lean
theorem DPTheory.DecentralizedGossip.boundaryRatio :
∀ {T : Type} (fiber : Finset T) (outside : T → ℝ) (a b : ℝ),
  (∑ t ∈ fiber, a * outside t) / ∑ t ∈ fiber, b * outside t = a / b ∨ ∑ t ∈ fiber, b * outside t = 0
```

### `DPTheory.DecentralizedGossip.slope_bounds` (`theorem`, L136)

```lean
theorem DPTheory.DecentralizedGossip.slope_bounds :
∀ {E : ℝ},
  1 ≤ E →
    0 ≤ DPTheory.DecentralizedGossip.slope E ∧
      DPTheory.DecentralizedGossip.slope E ≤ 1 ∧
        DPTheory.DecentralizedGossip.slope E * (E + 1) = E - 1
```

### `DPTheory.DecentralizedGossip.lcOrdered` (`theorem`, L142)

```lean
theorem DPTheory.DecentralizedGossip.lcOrdered :
∀ {a b E : ℝ},
  0 ≤ b →
    b ≤ a →
      1 ≤ E →
        DPTheory.DecentralizedGossip.lcTerm a b ≤
          DPTheory.DecentralizedGossip.slope E ^ 2 * (a + b) +
            (1 - DPTheory.DecentralizedGossip.slope E ^ 2) * max (a - E * b) 0
```

### `DPTheory.DecentralizedGossip.lcPoint` (`theorem`, L164)

```lean
theorem DPTheory.DecentralizedGossip.lcPoint :
∀ {a b E : ℝ},
  0 ≤ a →
    0 ≤ b →
      1 ≤ E →
        DPTheory.DecentralizedGossip.lcTerm a b ≤
          DPTheory.DecentralizedGossip.slope E ^ 2 * (a + b) +
            (1 - DPTheory.DecentralizedGossip.slope E ^ 2) * (max (a - E * b) 0 + max (b - E * a) 0)
```

### `DPTheory.DecentralizedGossip.sharpLeCam` (`theorem`, L181)

```lean
theorem DPTheory.DecentralizedGossip.sharpLeCam :
∀ {Y : Type} [inst : Fintype Y] {p q : Y → ℝ} {E δ : ℝ},
  1 ≤ E →
    (∀ (i : Y), 0 ≤ p i) →
      (∀ (i : Y), 0 ≤ q i) →
        ∑ i, p i = 1 →
          ∑ i, q i = 1 →
            DPTheory.DecentralizedGossip.excess p q E ≤ δ →
              DPTheory.DecentralizedGossip.excess q p E ≤ δ →
                DPTheory.DecentralizedGossip.leCam p q ≤
                  DPTheory.DecentralizedGossip.slope E ^ 2 +
                    (1 - DPTheory.DecentralizedGossip.slope E ^ 2) * δ
```

### `DPTheory.DecentralizedGossip.excessBound` (`theorem`, L201)

```lean
theorem DPTheory.DecentralizedGossip.excessBound :
∀ {Y : Type} [inst : Fintype Y] [inst_1 : MeasurableSpace Y] [MeasurableSingletonClass Y]
  {μ ν : MeasureTheory.Measure Y} [MeasureTheory.IsProbabilityMeasure μ]
  [MeasureTheory.IsProbabilityMeasure ν] {ε δ : ℝ},
  0 ≤ δ →
    DPTheory.EpsDeltaClose μ ν ε δ →
      DPTheory.DecentralizedGossip.excess (DPTheory.DecentralizedGossip.atoms μ)
          (DPTheory.DecentralizedGossip.atoms ν) (Real.exp ε) ≤
        δ
```

### `DPTheory.DecentralizedGossip.leCamOfDP` (`theorem`, L224)

```lean
theorem DPTheory.DecentralizedGossip.leCamOfDP :
∀ {Y : Type} [inst : Fintype Y] [inst_1 : MeasurableSpace Y] [MeasurableSingletonClass Y] {X : Type}
  {M : X → MeasureTheory.Measure Y} {A : X → X → Prop} {ε δ : ℝ},
  DPTheory.ProbApproxDP M A ε δ →
    ∀ {x y : X},
      A x y →
        A y x →
          DPTheory.DecentralizedGossip.leCam (DPTheory.DecentralizedGossip.atoms (M x))
              (DPTheory.DecentralizedGossip.atoms (M y)) ≤
            DPTheory.DecentralizedGossip.slope (Real.exp ε) ^ 2 +
              (1 - DPTheory.DecentralizedGossip.slope (Real.exp ε) ^ 2) * δ
```

### `DPTheory.DecentralizedGossip.lcScale` (`theorem`, L244)

```lean
theorem DPTheory.DecentralizedGossip.lcScale :
∀ {E b : ℝ},
  1 ≤ E →
    DPTheory.DecentralizedGossip.lcTerm (E * b) b =
      DPTheory.DecentralizedGossip.slope E ^ 2 * ((E + 1) * b)
```

### `DPTheory.DecentralizedGossip.leCamAttained` (`theorem`, L253)

```lean
theorem DPTheory.DecentralizedGossip.leCamAttained :
∀ {E δ : ℝ},
  1 ≤ E →
    0 ≤ δ →
      δ ≤ 1 →
        (∀ (i : Fin 4),
            0 ≤ DPTheory.DecentralizedGossip.revealRR E δ i ∧
              0 ≤ DPTheory.DecentralizedGossip.swapRR E δ i) ∧
          ∑ i, DPTheory.DecentralizedGossip.revealRR E δ i = 1 ∧
            ∑ i, DPTheory.DecentralizedGossip.swapRR E δ i = 1 ∧
              DPTheory.DecentralizedGossip.excess (DPTheory.DecentralizedGossip.revealRR E δ)
                    (DPTheory.DecentralizedGossip.swapRR E δ) E =
                  δ ∧
                DPTheory.DecentralizedGossip.excess (DPTheory.DecentralizedGossip.swapRR E δ)
                      (DPTheory.DecentralizedGossip.revealRR E δ) E =
                    δ ∧
                  DPTheory.DecentralizedGossip.leCam (DPTheory.DecentralizedGossip.revealRR E δ)
                      (DPTheory.DecentralizedGossip.swapRR E δ) =
                    DPTheory.DecentralizedGossip.slope E ^ 2 +
                      (1 - DPTheory.DecentralizedGossip.slope E ^ 2) * δ
```

### `DPTheory.DecentralizedGossip.cliqueJoined` (`theorem`, L302)

```lean
theorem DPTheory.DecentralizedGossip.cliqueJoined :
∀ {V : Type} [inst : DecidableEq V] (C : Finset V),
  DPTheory.DecentralizedGossip.joined DPTheory.DecentralizedGossip.clique C
```

### `DPTheory.DecentralizedGossip.cliqueCut` (`theorem`, L306)

```lean
theorem DPTheory.DecentralizedGossip.cliqueCut :
∀ {V : Type} [inst : Fintype V] [inst_1 : DecidableEq V] {C : Finset V},
  C.Nonempty →
    ∀ (k : ℕ),
      DPTheory.DecentralizedGossip.isolable DPTheory.DecentralizedGossip.clique k C ↔
        Fintype.card V ≤ C.card + k
```

### `DPTheory.DecentralizedGossip.resilientSize` (`theorem`, L318)

```lean
theorem DPTheory.DecentralizedGossip.resilientSize :
∀ {V : Type} [inst : Fintype V] [inst_1 : DecidableEq V] {G : V → V → Bool} {k : ℕ},
  DPTheory.DecentralizedGossip.resilient G k →
    ∀ {C : Finset V}, DPTheory.DecentralizedGossip.isolable G k C → Fintype.card V ≤ C.card + k
```

### `DPTheory.DecentralizedGossip.centralThreshold` (`theorem`, L336)

```lean
theorem DPTheory.DecentralizedGossip.centralThreshold :
∀ {V : Type} [inst : Fintype V] [inst_1 : DecidableEq V] {G : V → V → Bool} {k : ℕ},
  DPTheory.DecentralizedGossip.resilient G k →
    2 * k < Fintype.card V →
      (∀ (A B : Finset V),
          DPTheory.DecentralizedGossip.isolable G k A →
            DPTheory.DecentralizedGossip.isolable G k B → ¬Disjoint A B) ∧
        (DPTheory.DecentralizedGossip.cover G k fun x => 1 / (↑(Fintype.card V) - ↑k)) ∧
          ↑(Fintype.card V) / (↑(Fintype.card V) - ↑k) < 2
```

### `DPTheory.DecentralizedGossip.localThreshold` (`theorem`, L355)

```lean
theorem DPTheory.DecentralizedGossip.localThreshold :
∀ {V : Type} [inst : Fintype V] [inst_1 : DecidableEq V] {G : V → V → Bool} {k : ℕ},
  (∀ (i : V), (DPTheory.DecentralizedGossip.boundary G {i}).card ≤ k) →
    (∀ (i : V), DPTheory.DecentralizedGossip.isolable G k {i}) ∧
      ∀ (w : V → ℝ), DPTheory.DecentralizedGossip.cover G k w → ↑(Fintype.card V) ≤ ∑ i, w i
```

### `DPTheory.DecentralizedGossip.oddClique` (`theorem`, L367)

```lean
theorem DPTheory.DecentralizedGossip.oddClique :
∀ {V : Type} [inst : Fintype V] [inst_1 : DecidableEq V] (r : ℕ),
  Fintype.card V = 2 * r + 1 →
    (∀ (A B : Finset V),
        DPTheory.DecentralizedGossip.isolable DPTheory.DecentralizedGossip.clique r A →
          DPTheory.DecentralizedGossip.isolable DPTheory.DecentralizedGossip.clique r B →
            ¬Disjoint A B) ∧
      (DPTheory.DecentralizedGossip.cover DPTheory.DecentralizedGossip.clique r fun x =>
          1 / (↑r + 1)) ∧
        ∀ (w : V → ℝ),
          DPTheory.DecentralizedGossip.cover DPTheory.DecentralizedGossip.clique r w →
            (2 * ↑r + 1) / (↑r + 1) ≤ ∑ i, w i
```

### `DPTheory.DecentralizedGossip.gapSupremum` (`theorem`, L400)

```lean
theorem DPTheory.DecentralizedGossip.gapSupremum :
∀ {c : ℝ}, c < 2 → ∃ r, 1 ≤ r ∧ c < (2 * ↑r + 1) / (↑r + 1) ∧ (2 * ↑r + 1) / (↑r + 1) < 2
```

### `DPTheory.DecentralizedGossip.noisyProb` (`theorem`, L420)

```lean
theorem DPTheory.DecentralizedGossip.noisyProb :
∀ {X : Type} (q : X → ℤ) (ε : ℝ) (h : 0 < ε) (x : X),
  MeasureTheory.IsProbabilityMeasure (DPTheory.DecentralizedGossip.noisy q ε h x)
```

### `DPTheory.DecentralizedGossip.privateQuery` (`theorem`, L423)

```lean
theorem DPTheory.DecentralizedGossip.privateQuery :
∀ {X : Type} {A : X → X → Prop} (q : X → ℤ) {ε : ℝ} (h : 0 < ε),
  (∀ (x y : X), A x y → |q x - q y| ≤ 1) →
    DPTheory.ProbPureDP (DPTheory.DecentralizedGossip.noisy q ε h) A ε
```

### `DPTheory.DecentralizedGossip.unchanged` (`theorem`, L428)

```lean
theorem DPTheory.DecentralizedGossip.unchanged :
∀ {X : Type} {A : X → X → Prop} (q : X → ℤ) {ε : ℝ} (h : 0 < ε),
  (∀ (x y : X), A x y → q x = q y) → DPTheory.PureDP (DPTheory.DecentralizedGossip.noisy q ε h) A 0
```

### `DPTheory.DecentralizedGossip.independentPrivacy` (`theorem`, L437)

```lean
theorem DPTheory.DecentralizedGossip.independentPrivacy :
∀ {ε : ℝ} (h : 0 < ε),
  DPTheory.ProbPureDP (DPTheory.DecentralizedGossip.independentView ε h)
    DPTheory.DecentralizedGossip.oneChange ε
```

### `DPTheory.DecentralizedGossip.maskedPrivacy` (`theorem`, L460)

```lean
theorem DPTheory.DecentralizedGossip.maskedPrivacy :
∀ {a b : ℝ} (ha : 0 < a) (hb : 0 < b),
  DPTheory.ProbPureDP (DPTheory.DecentralizedGossip.maskedView a b ha hb)
    DPTheory.DecentralizedGossip.oneChange (a + b)
```

### `DPTheory.DecentralizedGossip.receiverView` (`theorem`, L483)

```lean
theorem DPTheory.DecentralizedGossip.receiverView :
∀ {X Y Z : Type} [inst : MeasurableSpace Y] [inst_1 : MeasurableSpace Z]
  {M : X → MeasureTheory.Measure Y} {A : X → X → Prop} {ε : ℝ},
  DPTheory.ProbPureDP M A ε →
    ∀ (coins : MeasureTheory.Measure Z) [MeasureTheory.IsProbabilityMeasure coins] {T : Type}
      [inst_3 : MeasurableSpace T] {f : Y × Z → T},
      Measurable f →
        DPTheory.ProbPureDP (fun x => MeasureTheory.Measure.map f ((M x).prod coins)) A ε
```

### `DPTheory.DecentralizedGossip.cancelTriangle` (`theorem`, L495)

```lean
theorem DPTheory.DecentralizedGossip.cancelTriangle :
∀ (x y z u v s t : ℤ), x + u - s + (y + v - t) + (z + s + t) - (x + y + z) = u + v
```

### `DPTheory.DecentralizedGossip.shiftedSecond` (`theorem`, L500)

```lean
theorem DPTheory.DecentralizedGossip.shiftedSecond :
∀ {a : ℝ} (ha : 0 < a) (c : ℝ),
  ∫ (k : ℤ), (c + ↑k) ^ 2 ∂(DPTheory.discLapPMF a ha).toMeasure =
    c ^ 2 + DPTheory.DecentralizedGossip.lapVar a
```

### `DPTheory.DecentralizedGossip.shiftedPlus` (`theorem`, L529)

```lean
theorem DPTheory.DecentralizedGossip.shiftedPlus :
∀ {a : ℝ} (ha : 0 < a) (c d : ℝ),
  ∫ (k : ℤ), (c + ↑k) ^ 2 + d ∂(DPTheory.discLapPMF a ha).toMeasure =
    c ^ 2 + DPTheory.DecentralizedGossip.lapVar a + d
```

### `DPTheory.DecentralizedGossip.riskFormula` (`theorem`, L543)

```lean
theorem DPTheory.DecentralizedGossip.riskFormula :
∀ {a : ℝ} (ha : 0 < a),
  DPTheory.DecentralizedGossip.twoRisk a ha = 2 * DPTheory.DecentralizedGossip.lapVar a ∧
    DPTheory.DecentralizedGossip.threeRisk a ha = 3 * DPTheory.DecentralizedGossip.lapVar a
```

### `DPTheory.DecentralizedGossip.denominatorBounds` (`theorem`, L562)

```lean
theorem DPTheory.DecentralizedGossip.denominatorBounds :
∀ (r : ℕ) {s : ℝ},
  0 ≤ s →
    s < 1 →
      Real.exp (2 * ↑r * s) / 2 ≤
          Polynomial.eval (DPTheory.DecentralizedGossip.stretch (s ^ 2) 1)
            (Polynomial.Chebyshev.T ℝ ↑r) ∧
        Polynomial.eval (DPTheory.DecentralizedGossip.stretch (s ^ 2) 1)
            (Polynomial.Chebyshev.T ℝ ↑r) ≤
          Real.exp (2 * ↑r * s / (1 - s ^ 2))
```

### `DPTheory.DecentralizedGossip.chebyshevAcceleration` (`theorem`, L594)

```lean
theorem DPTheory.DecentralizedGossip.chebyshevAcceleration :
∀ (r : ℕ) {s x : ℝ},
  0 ≤ s →
    s < 1 →
      0 ≤ x →
        x ≤ 1 - s ^ 2 →
          |Polynomial.eval (DPTheory.DecentralizedGossip.stretch (s ^ 2) x)
                  (Polynomial.Chebyshev.T ℝ ↑r) /
                Polynomial.eval (DPTheory.DecentralizedGossip.stretch (s ^ 2) 1)
                  (Polynomial.Chebyshev.T ℝ ↑r)| ≤
            2 * Real.exp (-(2 * ↑r * s))
```

### `DPTheory.DecentralizedGossip.obliviousLower` (`theorem`, L615)

```lean
theorem DPTheory.DecentralizedGossip.obliviousLower :
∀ {r : ℕ} {s α : ℝ},
  0 ≤ s →
    s < 1 →
      0 < α →
        ∀ (p : Polynomial ℝ),
          p.degree ≤ ↑r →
            Polynomial.eval (DPTheory.DecentralizedGossip.stretch (s ^ 2) 1) p = 1 →
              (∀ y ∈ Set.Icc (-1) 1, |Polynomial.eval y p| ≤ α) →
                Real.exp (-(2 * ↑r * s / (1 - s ^ 2))) ≤ α
```

### `DPTheory.DecentralizedGossip.standardContraction` (`theorem`, L636)

```lean
theorem DPTheory.DecentralizedGossip.standardContraction :
∀ {γ x : ℝ}, 0 ≤ x → x ≤ 1 - γ → ∀ (r : ℕ), |x ^ r| ≤ Real.exp (↑r * -γ)
```

### `DPTheory.DecentralizedGossip.lightCone` (`theorem`, L646)

```lean
theorem DPTheory.DecentralizedGossip.lightCone :
∀ {V : Type} [inst : Fintype V] [inst_1 : DecidableEq V] {Ω : Type} [inst_2 : Fintype Ω]
  (p : Ω → ℝ),
  (∀ (i : Ω), 0 ≤ p i) →
    ∑ i, p i = 1 →
      ∀ (ball : V → Finset V) (out : V → Finset V → Ω → ℝ),
        (∀ (v : V) (x y : Finset V), x ∩ ball v = y ∩ ball v → out v x = out v y) →
          ∀ (a b : V),
            Disjoint (ball a) (ball b) →
              ∃ v x, ↑(Fintype.card V) / 4 ≤ ∑ i, p i * |out v x i - ↑x.card|
```

### `DPTheory.DecentralizedGossip.conductanceLower` (`theorem`, L680)

```lean
theorem DPTheory.DecentralizedGossip.conductanceLower :
∀ {V : Type} [inst : Fintype V] [inst_1 : DecidableEq V] (G : V → V → Bool) (S : Finset V)
  (W : ℕ → V → V → ℝ) (z : ℕ → V → ℝ) (c : ℝ),
  (∀ (t : ℕ) (i j : V), 0 ≤ W t i j) →
    (∀ (t : ℕ) (i : V), ∑ j, W t i j = 1) →
      (∀ (t : ℕ) (j : V), ∑ i, W t i j = 1) →
        (∀ (t : ℕ) (i j : V), i ≠ j → W t i j ≤ if G i j = true then c else 0) →
          (∀ i ∈ S, z 0 i = 1) →
            (∀ (t : ℕ) (i : V), 0 ≤ z t i ∧ z t i ≤ 1) →
              (∀ (t : ℕ) (i : V), z (t + 1) i = ∑ j, W t i j * z t j) →
                ∀ (r : ℕ),
                  (∀ i ∈ S, z r i ≤ 3 / 4) →
                    ↑S.card / 4 ≤ ↑r * (c * DPTheory.DecentralizedGossip.crossing G S)
```

### `DPTheory.DecentralizedGossip.pendantSingleton` (`theorem`, L736)

```lean
theorem DPTheory.DecentralizedGossip.pendantSingleton :
∀ {N L : ℕ} (f : Fin L ↪ Fin N) (j : Fin L),
  DPTheory.DecentralizedGossip.isolable (DPTheory.DecentralizedGossip.pendant f) 1 {Sum.inr j}
```

### `DPTheory.DecentralizedGossip.pendantHit` (`theorem`, L752)

```lean
theorem DPTheory.DecentralizedGossip.pendantHit :
∀ {N L : ℕ} (f : Fin L ↪ Fin N),
  2 ≤ L →
    ∀ {C : Finset (Fin N ⊕ Fin L)},
      DPTheory.DecentralizedGossip.isolable (DPTheory.DecentralizedGossip.pendant f) 1 C →
        ∃ j, Sum.inr j ∈ C
```

### `DPTheory.DecentralizedGossip.pendantOptimum` (`theorem`, L775)

```lean
theorem DPTheory.DecentralizedGossip.pendantOptimum :
∀ {N L : ℕ} (f : Fin L ↪ Fin N),
  2 ≤ L →
    (∀ (j : Fin L),
        DPTheory.DecentralizedGossip.isolable (DPTheory.DecentralizedGossip.pendant f) 1
          {Sum.inr j}) ∧
      DPTheory.DecentralizedGossip.cover (DPTheory.DecentralizedGossip.pendant f) 1
          (Sum.elim (fun x => 0) fun x => 1) ∧
        ∀ (w : Fin N ⊕ Fin L → ℝ),
          DPTheory.DecentralizedGossip.cover (DPTheory.DecentralizedGossip.pendant f) 1 w →
            ↑L ≤ ∑ v, w v
```

### `DPTheory.DecentralizedGossip.universalEmbedding` (`theorem`, L799)

```lean
theorem DPTheory.DecentralizedGossip.universalEmbedding :
∀ {n m : ℕ},
  3 ≤ m →
    ∀ (a b : Fin n → Bool),
      have ip :=
        ∑ j,
          DPTheory.DecentralizedGossip.bit (a j) * DPTheory.DecentralizedGossip.bit (b j) * ∏ x, 1;
      have maj :=
        ∑ j,
          if
              ↑((m + 1) / 2) ≤
                DPTheory.DecentralizedGossip.bit (a j) + DPTheory.DecentralizedGossip.bit (b j) +
                  ↑((m + 1) / 2 - 2) then
            1
          else 0;
      have q :=
        ∑ j,
          (DPTheory.DecentralizedGossip.bit (a j) + DPTheory.DecentralizedGossip.bit (b j) +
              ∑ x, 0) ^
            2;
      (m + 1) / 2 - 2 + m / 2 = m - 2 ∧
        maj = ip ∧
          DPTheory.DecentralizedGossip.signedIP a b =
              4 * ip - 2 * DPTheory.DecentralizedGossip.weight a -
                  2 * DPTheory.DecentralizedGossip.weight b +
                ↑n ∧
            DPTheory.DecentralizedGossip.signedIP a b =
                2 * q - 4 * DPTheory.DecentralizedGossip.weight a -
                    4 * DPTheory.DecentralizedGossip.weight b +
                  ↑n ∧
              DPTheory.DecentralizedGossip.signedIP a b =
                ∑ j,
                  (2 * DPTheory.DecentralizedGossip.bit (a j) - 1) *
                      (2 * DPTheory.DecentralizedGossip.bit (b j) - 1) *
                    ∏ x, 1
```

### `DPTheory.DecentralizedGossip.weightSensitivity` (`theorem`, L821)

```lean
theorem DPTheory.DecentralizedGossip.weightSensitivity :
∀ {n : ℕ} (x y : Fin n → Bool),
  DPTheory.HammingAdj x y →
    |DPTheory.DecentralizedGossip.weight x - DPTheory.DecentralizedGossip.weight y| ≤ 1
```

### `DPTheory.DecentralizedGossip.weightPrivate` (`theorem`, L833)

```lean
theorem DPTheory.DecentralizedGossip.weightPrivate :
∀ {n : ℕ} {a : ℝ} (ha : 0 < a),
  DPTheory.ProbPureDP (DPTheory.DecentralizedGossip.noisy DPTheory.DecentralizedGossip.weight a ha)
    DPTheory.HammingAdj a
```

### `DPTheory.DecentralizedGossip.fixedWeightPrivacy` (`theorem`, L837)

```lean
theorem DPTheory.DecentralizedGossip.fixedWeightPrivacy :
∀ (n : ℕ),
  DPTheory.ProbPureDP
    (DPTheory.DecentralizedGossip.noisy DPTheory.DecentralizedGossip.weight 10
      DPTheory.DecentralizedGossip.fixedWeightPrivacy._proof_1)
    DPTheory.HammingAdj 10
```

### `DPTheory.DecentralizedGossip.weightTail` (`theorem`, L841)

```lean
theorem DPTheory.DecentralizedGossip.weightTail :
(DPTheory.discLapPMF 10 DPTheory.DecentralizedGossip.fixedWeightPrivacy._proof_1).toMeasure
    {k | 0 < |k|} ≤
  ENNReal.ofReal (1 / 4000)
```

### `DPTheory.DecentralizedGossip.regimePartition` (`theorem`, L859)

```lean
theorem DPTheory.DecentralizedGossip.regimePartition :
∀ (m t κ : ℕ), κ ≥ t + 1 ∧ 2 * t < m ∨ κ ≤ t ∧ 2 * t < m ∨ (m + 1) / 2 ≤ t
```

### `DPTheory.DecentralizedGossip.replayIff` (`theorem`, L886)

```lean
theorem DPTheory.DecentralizedGossip.replayIff :
∀ {I X R M B : Type} (observe : I → (I → M) → B) (send : I → X → R → List B → M) (x : I → X)
  (r : I → R) (h : List (I → M)),
  DPTheory.DecentralizedGossip.execute observe send x r h.length = h ↔
    ∀ (i : I),
      DPTheory.DecentralizedGossip.matchesLocal (send i (x i) (r i))
        (DPTheory.DecentralizedGossip.incident observe h i)
```

### `DPTheory.DecentralizedGossip.interactiveFactorization` (`theorem`, L905)

```lean
theorem DPTheory.DecentralizedGossip.interactiveFactorization :
∀ {I X R M B : Type} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : Fintype R]
  (observe : I → (I → M) → B) (send : I → X → R → List B → M) (x : I → X) (p : I → R → ℝ)
  (h : List (I → M)) [inst_3 : DecidableEq M],
  (∑ r,
      if DPTheory.DecentralizedGossip.execute observe send x r h.length = h then ∏ i, p i (r i)
      else 0) =
    ∏ i,
      ∑ u,
        p i u *
          {s |
                DPTheory.DecentralizedGossip.matchesLocal (send i (x i) s)
                  (DPTheory.DecentralizedGossip.incident observe h i)}.indicator
            (fun x => 1) u
```

### `DPTheory.DecentralizedGossip.boundaryPrivacy` (`theorem`, L923)

```lean
theorem DPTheory.DecentralizedGossip.boundaryPrivacy :
∀ {A Y Z : Type} [inst : MeasurableSpace Y] [inst_1 : MeasurableSpace Z]
  {M : A → MeasureTheory.Measure Y} {rel : A → A → Prop} {ε δ : ℝ},
  DPTheory.ProbApproxDP M rel ε δ →
    ∀ {π : Y → Z},
      Measurable π → DPTheory.ProbApproxDP (fun x => MeasureTheory.Measure.map π (M x)) rel ε δ
```

### `DPTheory.DecentralizedGossip.testingLower` (`theorem`, L935)

```lean
theorem DPTheory.DecentralizedGossip.testingLower :
∀ {X Y : Type} [inst : MeasurableSpace Y] {M : X → MeasureTheory.Measure Y} {rel : X → X → Prop}
  {ε δ : ℝ},
  DPTheory.ProbApproxDP M rel ε δ →
    ∀ {x y : X},
      rel x y →
        ∀ (A : Set Y),
          MeasurableSet A → (1 - δ) / (1 + Real.exp ε) ≤ max ((M x).real Aᶜ) ((M y).real A)
```

### `DPTheory.DecentralizedGossip.triangleSeparation` (`theorem`, L959)

```lean
theorem DPTheory.DecentralizedGossip.triangleSeparation :
have a := Real.log (9 / 4);
have b := Real.log (10 / 9);
have ε := Real.log (5 / 2);
∃ (ha : 0 < a) (hb : 0 < b) (he : 0 < ε),
  ε ≤ 1 ∧
    DPTheory.ProbPureDP (DPTheory.DecentralizedGossip.maskedView a b ha hb)
        DPTheory.DecentralizedGossip.oneChange ε ∧
      DPTheory.ProbPureDP (DPTheory.DecentralizedGossip.independentView a ha)
          DPTheory.DecentralizedGossip.oneChange ε ∧
        DPTheory.ProbPureDP (DPTheory.DecentralizedGossip.independentView ε he)
            DPTheory.DecentralizedGossip.oneChange ε ∧
          DPTheory.DecentralizedGossip.twoRisk a ha < DPTheory.DecentralizedGossip.threeRisk ε he
```

### `DPTheory.DecentralizedGossip.triangleConsensus` (`theorem`, L982)

```lean
theorem DPTheory.DecentralizedGossip.triangleConsensus :
∀ (x y z : ℝ), (4 * ((2 * x + y + z) / 4) - x) / 3 = (x + y + z) / 3
```

### `DPTheory.DecentralizedGossip.twoVertexEndpoint` (`theorem`, L985)

```lean
theorem DPTheory.DecentralizedGossip.twoVertexEndpoint :
∀ (x y : ℝ),
  x - (x - y) / 2 = (x + y) / 2 ∧
    y - (y - x) / 2 = (x + y) / 2 ∧ 1 - (1 - 2 / 2) = 1 ∧ ¬∃ c, c * (1 - 1) = 2
```

### `DPTheory.DecentralizedGossip.oddFive` (`theorem`, L990)

```lean
theorem DPTheory.DecentralizedGossip.oddFive :
(∀ (A B : Finset (Fin 5)),
    DPTheory.DecentralizedGossip.isolable DPTheory.DecentralizedGossip.clique 2 A →
      DPTheory.DecentralizedGossip.isolable DPTheory.DecentralizedGossip.clique 2 B →
        ¬Disjoint A B) ∧
  ∀ (w : Fin 5 → ℝ),
    DPTheory.DecentralizedGossip.cover DPTheory.DecentralizedGossip.clique 2 w → 1 < ∑ i, w i
```

### `DPTheory.DecentralizedGossip.cliqueLeaves` (`theorem`, L996)

```lean
theorem DPTheory.DecentralizedGossip.cliqueLeaves :
have f := Fin.castLEEmb DPTheory.DecentralizedGossip.cliqueLeaves._proof_1;
(∀ (j : Fin 3),
    DPTheory.DecentralizedGossip.isolable (DPTheory.DecentralizedGossip.pendant f) 1 {Sum.inr j}) ∧
  DPTheory.DecentralizedGossip.cover (DPTheory.DecentralizedGossip.pendant f) 1
      (Sum.elim (fun x => 0) fun x => 1) ∧
    ∀ (w : Fin 4 ⊕ Fin 3 → ℝ),
      DPTheory.DecentralizedGossip.cover (DPTheory.DecentralizedGossip.pendant f) 1 w → 3 ≤ ∑ v, w v
```

### `DPTheory.DecentralizedGossip.closed_mem` (`theorem`, L1035)

```lean
theorem DPTheory.DecentralizedGossip.closed_mem :
∀ {V : Type} [inst : Fintype V] [inst_1 : DecidableEq V] (G : V → V → Bool) {v : V} {A : Finset V},
  v ∈ DPTheory.DecentralizedGossip.closedN G A ↔ v ∈ A ∨ ∃ u ∈ A, G u v = true
```

### `DPTheory.DecentralizedGossip.closed_card` (`theorem`, L1039)

```lean
theorem DPTheory.DecentralizedGossip.closed_card :
∀ {V : Type} [inst : Fintype V] [inst_1 : DecidableEq V] (G : V → V → Bool) (A : Finset V),
  (DPTheory.DecentralizedGossip.closedN G A).card =
    A.card + (DPTheory.DecentralizedGossip.boundary G A).card
```

### `DPTheory.DecentralizedGossip.boundarySubmodular` (`theorem`, L1044)

```lean
theorem DPTheory.DecentralizedGossip.boundarySubmodular :
∀ {V : Type} [inst : Fintype V] [inst_1 : DecidableEq V] (G : V → V → Bool) (A B : Finset V),
  (DPTheory.DecentralizedGossip.boundary G (A ∩ B)).card +
      (DPTheory.DecentralizedGossip.boundary G (A ∪ B)).card ≤
    (DPTheory.DecentralizedGossip.boundary G A).card +
      (DPTheory.DecentralizedGossip.boundary G B).card
```

### `DPTheory.DecentralizedGossip.containsMinimal` (`theorem`, L1067)

```lean
theorem DPTheory.DecentralizedGossip.containsMinimal :
∀ {V : Type} [inst : Fintype V] [inst_1 : DecidableEq V] (G : V → V → Bool) {k : ℕ} {C : Finset V},
  DPTheory.DecentralizedGossip.smallCut G k C →
    ∃ D ⊆ C, DPTheory.DecentralizedGossip.minimalCut G k D
```

### `DPTheory.DecentralizedGossip.minimalJoined` (`theorem`, L1077)

```lean
theorem DPTheory.DecentralizedGossip.minimalJoined :
∀ {V : Type} [inst : Fintype V] [inst_1 : DecidableEq V] (G : V → V → Bool) {k : ℕ} {C : Finset V},
  DPTheory.DecentralizedGossip.minimalCut G k C → DPTheory.DecentralizedGossip.isolable G k C
```

### `DPTheory.DecentralizedGossip.packing_le` (`theorem`, L1098)

```lean
theorem DPTheory.DecentralizedGossip.packing_le :
∀ {V : Type} [inst : Fintype V] [inst_1 : DecidableEq V] (G : V → V → Bool) {k : ℕ}
  {F : Finset (Finset V)},
  DPTheory.DecentralizedGossip.packing G k F → F.card ≤ DPTheory.DecentralizedGossip.ν G k
```

### `DPTheory.DecentralizedGossip.packingCover` (`theorem`, L1103)

```lean
theorem DPTheory.DecentralizedGossip.packingCover :
∀ {V : Type} [inst : Fintype V] [inst_1 : DecidableEq V] (G : V → V → Bool) {k : ℕ} {w : V → ℝ},
  DPTheory.DecentralizedGossip.cover G k w → ↑(DPTheory.DecentralizedGossip.ν G k) ≤ ∑ v, w v
```

### `DPTheory.DecentralizedGossip.uncrossStep` (`theorem`, L1119)

```lean
theorem DPTheory.DecentralizedGossip.uncrossStep :
∀ {V : Type} [inst : Fintype V] [inst_1 : DecidableEq V] (G : V → V → Bool) (k : ℕ) (H : Finset V),
  (∀ (A : Finset V),
      A.Nonempty → (DPTheory.DecentralizedGossip.boundary G A).card < k → ¬Disjoint A H) →
    ∃ K,
      K.card ≤ H.card + DPTheory.DecentralizedGossip.ν G k ∧
        ∀ (A : Finset V), DPTheory.DecentralizedGossip.smallCut G k A → ¬Disjoint A K
```

### `DPTheory.DecentralizedGossip.integralHitting` (`theorem`, L1153)

```lean
theorem DPTheory.DecentralizedGossip.integralHitting :
∀ {V : Type} [inst : Fintype V] [inst_1 : DecidableEq V] (G : V → V → Bool) (k : ℕ),
  ∃ H,
    H.card ≤ ∑ j ∈ Finset.range (k + 1), DPTheory.DecentralizedGossip.ν G j ∧
      ∀ (A : Finset V), DPTheory.DecentralizedGossip.smallCut G k A → ¬Disjoint A H
```

### `DPTheory.DecentralizedGossip.sandwich` (`theorem`, L1170)

```lean
theorem DPTheory.DecentralizedGossip.sandwich :
∀ {V : Type} [inst : Fintype V] [inst_1 : DecidableEq V] (G : V → V → Bool) (k : ℕ),
  ∃ H,
    (∀ (A : Finset V), DPTheory.DecentralizedGossip.isolable G k A → ¬Disjoint A H) ∧
      (DPTheory.DecentralizedGossip.cover G k fun v => if v ∈ H then 1 else 0) ∧
        H.card ≤ ∑ j ∈ Finset.range (k + 1), DPTheory.DecentralizedGossip.ν G j ∧
          ∑ j ∈ Finset.range (k + 1), DPTheory.DecentralizedGossip.ν G j ≤
            (k + 1) * DPTheory.DecentralizedGossip.ν G k
```

### `DPTheory.DecentralizedGossip.centralPacking` (`theorem`, L1193)

```lean
theorem DPTheory.DecentralizedGossip.centralPacking :
∀ {V : Type} [inst : Fintype V] [inst_1 : DecidableEq V] (G : V → V → Bool) [Nonempty V] {k : ℕ},
  DPTheory.DecentralizedGossip.resilient G k →
    2 * k < Fintype.card V → DPTheory.DecentralizedGossip.ν G k = 1
```

### `DPTheory.DecentralizedGossip.exactPendant` (`theorem`, L1211)

```lean
theorem DPTheory.DecentralizedGossip.exactPendant :
∀ {N L : ℕ} (f : Fin L ↪ Fin N),
  2 ≤ L → DPTheory.DecentralizedGossip.ν (DPTheory.DecentralizedGossip.pendant f) 1 = L
```

### `DPTheory.DecentralizedGossip.gaussianFloor` (`theorem`, L1235)

```lean
theorem DPTheory.DecentralizedGossip.gaussianFloor :
∀ {v : NNReal},
  v ≠ 0 →
    ∀ {ρ : ℝ},
      DPTheory.ProbZCDP (DPTheory.gaussianMech (fun x => x) v) (fun x y => |x - y| ≤ 1) ρ →
        1 / (2 * ↑v) ≤ ρ
```

### `DPTheory.DecentralizedGossip.largeGaussian` (`theorem`, L1240)

```lean
theorem DPTheory.DecentralizedGossip.largeGaussian :
∀ {v : NNReal},
  1 ≤ ↑v →
    DPTheory.ProbApproxDP (DPTheory.gaussianMech (fun x => x) v) (fun x y => |x - y| ≤ 1) 1 (4 / ↑v)
```

### `DPTheory.DecentralizedGossip.unboundedPrivateGossip` (`theorem`, L1288)

```lean
theorem DPTheory.DecentralizedGossip.unboundedPrivateGossip :
∀ {δ : ℝ},
  0 < δ →
    ∀ (L : ℝ),
      ∃ v,
        DPTheory.ProbApproxDP (DPTheory.gaussianMech (fun x => x) v) (fun x y => |x - y| ≤ 1) 1 δ ∧
          L <
            ∫ (z : ℝ),
              (z / 2) ^
                2 ∂(ProbabilityTheory.gaussianReal 0 v).conv (ProbabilityTheory.gaussianReal 0 v)
```

### `DPTheory.DecentralizedGossip.collectorLaw` (`theorem`, L1327)

```lean
theorem DPTheory.DecentralizedGossip.collectorLaw :
∀ {n : ℕ} {a : ℝ} (ha : 0 < a) (x : Fin n → Bool),
  DPTheory.DecentralizedGossip.collectorA n a ha x =
    MeasureTheory.Measure.map
      (fun z => (fun i => DPTheory.DecentralizedGossip.bit (x i) + z.1 i, z.2 - ∑ i, z.1 i))
      ((DPTheory.DecentralizedGossip.masks n a ha).prod (DPTheory.discLapPMF a ha).toMeasure)
```

### `DPTheory.DecentralizedGossip.collectorAPrivacy` (`theorem`, L1353)

```lean
theorem DPTheory.DecentralizedGossip.collectorAPrivacy :
∀ {a : ℝ} (n : ℕ) (ha : 0 < a),
  DPTheory.ProbPureDP (DPTheory.DecentralizedGossip.collectorA n a ha) DPTheory.HammingAdj (a + a)
```

### `DPTheory.DecentralizedGossip.collectorBPrivacy` (`theorem`, L1384)

```lean
theorem DPTheory.DecentralizedGossip.collectorBPrivacy :
∀ {a : ℝ} (n : ℕ) (ha : 0 < a),
  DPTheory.ProbPureDP (DPTheory.DecentralizedGossip.collectorB n a ha) DPTheory.HammingAdj (a + a)
```

### `DPTheory.DecentralizedGossip.collectorCorrect` (`theorem`, L1392)

```lean
theorem DPTheory.DecentralizedGossip.collectorCorrect :
∀ {n : ℕ} (x : Fin n → Bool) (r : Fin n → ℤ) (u v : ℤ),
  ∑ i, (DPTheory.DecentralizedGossip.bit (x i) + r i) + (v - ∑ i, r i) + u =
    DPTheory.DecentralizedGossip.weight x + u + v
```

### `DPTheory.DecentralizedGossip.varianceBound` (`theorem`, L1398)

```lean
theorem DPTheory.DecentralizedGossip.varianceBound :
∀ {a : ℝ}, 0 < a → DPTheory.DecentralizedGossip.lapVar a ≤ 2 / a ^ 2
```

### `DPTheory.DecentralizedGossip.cliqueCoreRisk` (`theorem`, L1412)

```lean
theorem DPTheory.DecentralizedGossip.cliqueCoreRisk :
∀ {a : ℝ} (ha : 0 < a), DPTheory.DecentralizedGossip.twoRisk a ha ≤ 16 / (a + a) ^ 2
```

### `DPTheory.DecentralizedGossip.groupSumLower` (`theorem`, L1423)

```lean
theorem DPTheory.DecentralizedGossip.groupSumLower :
∀ {n : ℕ} {ε δ : ℝ} {M : (Fin n → Bool) → MeasureTheory.Measure ℝ},
  DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
    ∀ (k : ℕ) (x y : Fin n → Bool),
      DPTheory.HammingDist x y ≤ k →
        have d :=
          |↑(DPTheory.DecentralizedGossip.weight x) - ↑(DPTheory.DecentralizedGossip.weight y)| / 2;
        (1 - (∑ j ∈ Finset.range k, Real.exp (↑j * ε)) * δ) / (1 + Real.exp (↑k * ε)) ≤
          max ((M x).real {z | d ≤ |z - ↑(DPTheory.DecentralizedGossip.weight x)|})
            ((M y).real {z | d ≤ |z - ↑(DPTheory.DecentralizedGossip.weight y)|})
```

### `DPTheory.DecentralizedGossip.shiftedCoreRisk` (`theorem`, L1450)

```lean
theorem DPTheory.DecentralizedGossip.shiftedCoreRisk :
∀ {a : ℝ} (ha : 0 < a) (L s : ℝ),
  0 ≤ s →
    s ≤ L →
      ∫ (u : ℤ),
          ∫ (v : ℤ),
            (L / 2 - s + ↑u + ↑v) ^
              2 ∂(DPTheory.discLapPMF a ha).toMeasure ∂(DPTheory.discLapPMF a ha).toMeasure ≤
        (L / 2) ^ 2 + 16 / (a + a) ^ 2
```

### `DPTheory.DecentralizedGossip.oddPacking` (`theorem`, L1458)

```lean
theorem DPTheory.DecentralizedGossip.oddPacking :
∀ (r : ℕ), DPTheory.DecentralizedGossip.ν DPTheory.DecentralizedGossip.clique r = 1
```

### `DPTheory.DecentralizedGossip.weightPairPrivate` (`theorem`, L1462)

```lean
theorem DPTheory.DecentralizedGossip.weightPairPrivate :
∀ (n : ℕ),
  DPTheory.ProbPureDP
    (fun x =>
      DPTheory.DecentralizedGossip.independentView 10
        DPTheory.DecentralizedGossip.fixedWeightPrivacy._proof_1
        (DPTheory.DecentralizedGossip.weight x.1, DPTheory.DecentralizedGossip.weight x.2))
    (fun x y => x.1 = y.1 ∧ DPTheory.HammingAdj x.2 y.2 ∨ x.2 = y.2 ∧ DPTheory.HammingAdj x.1 y.1)
    10
```

### `DPTheory.DecentralizedGossip.embeddingConfidence` (`theorem`, L1475)

```lean
theorem DPTheory.DecentralizedGossip.embeddingConfidence :
∀ {Ω : Type} [inst : MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure μ] (z : Ω → ℝ) (u v : Ω → ℤ),
  Measurable u →
    Measurable v →
      MeasureTheory.Measure.map u μ =
          (DPTheory.discLapPMF 10
              DPTheory.DecentralizedGossip.fixedWeightPrivacy._proof_1).toMeasure →
        MeasureTheory.Measure.map v μ =
            (DPTheory.discLapPMF 10
                DPTheory.DecentralizedGossip.fixedWeightPrivacy._proof_1).toMeasure →
          ∀ (c b F p q n α : ℝ),
            0 ≤ c →
              μ.real
                  {i |
                    c * α <
                      |c * z i - b * (p + ↑(u i)) - b * (q + ↑(v i)) + n -
                          (c * F - b * p - b * q + n)|} ≤
                μ.real {i | α < |z i - F|} + 1 / 2000
```

### `DPTheory.DecentralizedGossip.smallBudgetSeparation` (`theorem`, L1510)

```lean
theorem DPTheory.DecentralizedGossip.smallBudgetSeparation :
∀ {N L : ℕ} (f : Fin L ↪ Fin N),
  25 ≤ L →
    ∀ (s : ℝ),
      0 ≤ s →
        s ≤ ↑L →
          have ε := 1 / ↑L;
          ∃ (ha : 0 < ε / 2),
            DPTheory.ProbPureDP (DPTheory.DecentralizedGossip.collectorA N (ε / 2) ha)
                DPTheory.HammingAdj ε ∧
              DPTheory.ProbPureDP (DPTheory.DecentralizedGossip.collectorB N (ε / 2) ha)
                  DPTheory.HammingAdj ε ∧
                ∫ (u : ℤ),
                    ∫ (v : ℤ),
                      (↑L / 2 - s + ↑u + ↑v) ^
                        2 ∂(DPTheory.discLapPMF (ε / 2)
                          ha).toMeasure ∂(DPTheory.discLapPMF (ε / 2) ha).toMeasure <
                  ↑(DPTheory.DecentralizedGossip.ν (DPTheory.DecentralizedGossip.pendant f) 1) *
                    DPTheory.DecentralizedGossip.lapVar ε
```

### `DPTheory.DecentralizedGossip.Channel.mass_nn` (`theorem`, L1609)

```lean
theorem DPTheory.DecentralizedGossip.Channel.mass_nn :
∀ {V R P M : Type} [inst : Fintype V] [inst_1 : Fintype R] [inst_2 : Fintype P] {G : V → V → Bool}
  (A : DPTheory.DecentralizedGossip.Channel G R P M) (r : DPTheory.DecentralizedGossip.Coins V R P),
  0 ≤ A.mass r
```

### `DPTheory.DecentralizedGossip.Channel.mass_one` (`theorem`, L1612)

```lean
theorem DPTheory.DecentralizedGossip.Channel.mass_one :
∀ {V R P M : Type} [inst : Fintype V] [inst_1 : DecidableEq V] [inst_2 : Fintype R]
  [inst_3 : Fintype P] {G : V → V → Bool} (A : DPTheory.DecentralizedGossip.Channel G R P M),
  ∑ r, A.mass r = 1
```

### `DPTheory.DecentralizedGossip.Channel.inbox_eq` (`theorem`, L1655)

```lean
theorem DPTheory.DecentralizedGossip.Channel.inbox_eq :
∀ {V R P M : Type} [inst : Fintype R] [inst_1 : Fintype P] {G : V → V → Bool}
  (A : DPTheory.DecentralizedGossip.Channel G R P M) {v : V} {x y : V → Bool}
  {r s : DPTheory.DecentralizedGossip.Coins V R P},
  r.1 = s.1 →
    x v = y v →
      r.2 v = s.2 v →
        List.map (DPTheory.DecentralizedGossip.Channel.inbox G v) (A.hist x r) =
            List.map (DPTheory.DecentralizedGossip.Channel.inbox G v) (A.hist y s) →
          List.map (fun m => m v) (A.hist x r) = List.map (fun m => m v) (A.hist y s)
```

### `DPTheory.DecentralizedGossip.Channel.cut_same` (`theorem`, L1675)

```lean
theorem DPTheory.DecentralizedGossip.Channel.cut_same :
∀ {V R P M : Type} [inst : Fintype V] [inst_1 : DecidableEq V] [inst_2 : Fintype R]
  [inst_3 : Fintype P] {G : V → V → Bool} (A : DPTheory.DecentralizedGossip.Channel G R P M)
  {C : Finset V} {x y : V → Bool} {r s : DPTheory.DecentralizedGossip.Coins V R P},
  A.same (DPTheory.DecentralizedGossip.boundary G C) x r y s → A.cut C x r = A.cut C y s
```

### `DPTheory.DecentralizedGossip.Channel.splice` (`theorem`, L1698)

```lean
theorem DPTheory.DecentralizedGossip.Channel.splice :
∀ {V R P M : Type} [inst : DecidableEq V] [inst_1 : Fintype R] [inst_2 : Fintype P]
  {G : V → V → Bool} (A : DPTheory.DecentralizedGossip.Channel G R P M) {C : Finset V}
  {x y : V → Bool} {r s : DPTheory.DecentralizedGossip.Coins V R P},
  A.cut C x r = A.cut C y s →
    ∀ (v : V),
      List.map (DPTheory.DecentralizedGossip.Channel.inbox G v)
          (A.hist (C.piecewise x y) (r.1, C.piecewise r.2 s.2)) =
        if v ∈ C then List.map (DPTheory.DecentralizedGossip.Channel.inbox G v) (A.hist x r)
        else List.map (DPTheory.DecentralizedGossip.Channel.inbox G v) (A.hist y s)
```

### `DPTheory.DecentralizedGossip.CutExperiment.mono` (`theorem`, L1736)

```lean
theorem DPTheory.DecentralizedGossip.CutExperiment.mono :
∀ {Ω : Type} [inst : Fintype Ω] {w f g : Ω → ℝ},
  (∀ (x : Ω), 0 ≤ w x) →
    (∀ (x : Ω), f x ≤ g x) →
      DPTheory.DecentralizedGossip.CutExperiment.avg w f ≤
        DPTheory.DecentralizedGossip.CutExperiment.avg w g
```

### `DPTheory.DecentralizedGossip.CutExperiment.push` (`theorem`, L1739)

```lean
theorem DPTheory.DecentralizedGossip.CutExperiment.push :
∀ {Ω Y : Type} [inst : Fintype Ω] [inst_1 : Fintype Y] (w : Ω → ℝ) (f : Ω → Y) (g : Y → ℝ),
  (DPTheory.DecentralizedGossip.CutExperiment.avg w fun x => g (f x)) =
    DPTheory.DecentralizedGossip.CutExperiment.avg (DPTheory.DecentralizedGossip.histogram w f) g
```

### `DPTheory.DecentralizedGossip.CutExperiment.project` (`theorem`, L1747)

```lean
theorem DPTheory.DecentralizedGossip.CutExperiment.project :
∀ {Ω Y : Type} [inst : Fintype Ω] (w : Ω → ℝ),
  (∀ (x : Ω), 0 ≤ w x) →
    ∀ (f : Ω → Y) (swap : Ω → Ω → Ω),
      (∀ (x y : Ω), swap (swap x y) (swap y x) = x) →
        (∀ (x y : Ω), w (swap x y) * w (swap y x) = w x * w y) →
          (∀ (x y : Ω), f x = f y → f (swap x y) = f x) →
            ∀ (s g : Ω → ℝ),
              (∀ (x y : Ω), s (swap x y) = s x) →
                (∀ (x y : Ω), f x = f y → g (swap x y) = g y) →
                  (DPTheory.DecentralizedGossip.CutExperiment.avg w fun x => s x * g x) =
                    DPTheory.DecentralizedGossip.CutExperiment.avg w fun x =>
                      DPTheory.DecentralizedGossip.histogram (fun z => w z * s z) f (f x) /
                          DPTheory.DecentralizedGossip.histogram w f (f x) *
                        g x
```

### `DPTheory.DecentralizedGossip.CutExperiment.prior_one` (`theorem`, L1808)

```lean
theorem DPTheory.DecentralizedGossip.CutExperiment.prior_one :
∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] (p : ℝ),
  ∑ x, DPTheory.DecentralizedGossip.CutExperiment.prior p x = 1
```

### `DPTheory.DecentralizedGossip.CutExperiment.prior_nn` (`theorem`, L1814)

```lean
theorem DPTheory.DecentralizedGossip.CutExperiment.prior_nn :
∀ {I : Type} [inst : Fintype I] {p : ℝ},
  0 ≤ p → p ≤ 1 → ∀ (x : I → Bool), 0 ≤ DPTheory.DecentralizedGossip.CutExperiment.prior p x
```

### `DPTheory.DecentralizedGossip.CutExperiment.replaceBit` (`theorem`, L1817)

```lean
theorem DPTheory.DecentralizedGossip.CutExperiment.replaceBit :
∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] (p : ℝ) (i : I) (g : (I → Bool) → ℝ),
  DPTheory.DecentralizedGossip.CutExperiment.avg
      (DPTheory.DecentralizedGossip.CutExperiment.prior p) g =
    DPTheory.DecentralizedGossip.CutExperiment.avg
      (DPTheory.DecentralizedGossip.CutExperiment.prior p) fun x =>
      p * g (Function.update x i true) + (1 - p) * g (Function.update x i false)
```

### `DPTheory.DecentralizedGossip.CutExperiment.variational` (`theorem`, L1852)

```lean
theorem DPTheory.DecentralizedGossip.CutExperiment.variational :
∀ {Ω Y : Type} [inst : Fintype Ω] [inst_1 : Fintype Y] (w : Ω → ℝ),
  (∀ (x : Ω), 0 ≤ w x) →
    ∀ (a b : Ω → Y) (g : Y → ℝ) {p t : ℝ},
      1 / 2 ≤ p →
        p ≤ 11 / 20 →
          DPTheory.DecentralizedGossip.leCam (DPTheory.DecentralizedGossip.histogram w a)
                (DPTheory.DecentralizedGossip.histogram w b) ≤
              t →
            ((p *
                  DPTheory.DecentralizedGossip.CutExperiment.avg w fun x =>
                    2 * DPTheory.DecentralizedGossip.CutExperiment.sc p true * g (a x) -
                      g (a x) ^ 2) +
                (1 - p) *
                  DPTheory.DecentralizedGossip.CutExperiment.avg w fun x =>
                    2 * DPTheory.DecentralizedGossip.CutExperiment.sc p false * g (b x) -
                      g (b x) ^ 2) ≤
              5 * t
```

### `DPTheory.DecentralizedGossip.CutExperiment.inj` (`theorem`, L1899)

```lean
theorem DPTheory.DecentralizedGossip.CutExperiment.inj :
∀ {I : Type} [DecidableEq I] {V R P M : Type} [inst : Fintype V] [inst_1 : DecidableEq V]
  [inst_2 : Fintype R] [inst_3 : Fintype P] {G : V → V → Bool}
  (A : DPTheory.DecentralizedGossip.Channel G R P M) {k : ℕ}
  (D : DPTheory.DecentralizedGossip.CutExperiment.Blocks G A.root k I), Function.Injective D.rep
```

### `DPTheory.DecentralizedGossip.CutExperiment.total` (`theorem`, L1904)

```lean
theorem DPTheory.DecentralizedGossip.CutExperiment.total :
∀ {I : Type} [inst : Fintype I] [DecidableEq I] {V R P M : Type} [inst_2 : Fintype V]
  [inst_3 : DecidableEq V] [inst_4 : Fintype R] [inst_5 : Fintype P] {G : V → V → Bool}
  (A : DPTheory.DecentralizedGossip.Channel G R P M) {k : ℕ}
  (D : DPTheory.DecentralizedGossip.CutExperiment.Blocks G A.root k I) (x : I → Bool),
  ∑ v,
      ↑(DPTheory.DecentralizedGossip.bit
          (DPTheory.DecentralizedGossip.CutExperiment.input A D x v)) =
    ∑ i, ↑(DPTheory.DecentralizedGossip.bit (x i))
```

### `DPTheory.DecentralizedGossip.CutExperiment.spliceInput` (`theorem`, L1924)

```lean
theorem DPTheory.DecentralizedGossip.CutExperiment.spliceInput :
∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] {V R P M : Type} [inst_2 : Fintype V]
  [inst_3 : DecidableEq V] [inst_4 : Fintype R] [inst_5 : Fintype P] {G : V → V → Bool}
  (A : DPTheory.DecentralizedGossip.Channel G R P M) {k : ℕ}
  (D : DPTheory.DecentralizedGossip.CutExperiment.Blocks G A.root k I) (i : I) (x y : I → Bool),
  DPTheory.DecentralizedGossip.CutExperiment.input A D (Function.update y i (x i)) =
    (D.set i).piecewise (DPTheory.DecentralizedGossip.CutExperiment.input A D x)
      (DPTheory.DecentralizedGossip.CutExperiment.input A D y)
```

### `DPTheory.DecentralizedGossip.CutExperiment.stable` (`theorem`, L1944)

```lean
theorem DPTheory.DecentralizedGossip.CutExperiment.stable :
∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] {V R P M : Type} [inst_2 : Fintype V]
  [inst_3 : DecidableEq V] [inst_4 : Fintype R] [inst_5 : Fintype P] {G : V → V → Bool}
  (A : DPTheory.DecentralizedGossip.Channel G R P M) {k : ℕ}
  (D : DPTheory.DecentralizedGossip.CutExperiment.Blocks G A.root k I) (i : I)
  (z t : DPTheory.DecentralizedGossip.CutExperiment.Run I V R P),
  DPTheory.DecentralizedGossip.CutExperiment.key A D i z =
      DPTheory.DecentralizedGossip.CutExperiment.key A D i t →
    DPTheory.DecentralizedGossip.CutExperiment.answer A D
          (DPTheory.DecentralizedGossip.CutExperiment.mix A D i z t) =
        DPTheory.DecentralizedGossip.CutExperiment.answer A D t ∧
      ∀ (j : I),
        DPTheory.DecentralizedGossip.CutExperiment.key A D j
            (DPTheory.DecentralizedGossip.CutExperiment.mix A D i z t) =
          DPTheory.DecentralizedGossip.CutExperiment.key A D j t
```

### `DPTheory.DecentralizedGossip.CutExperiment.swapProd` (`theorem`, L1986)

```lean
theorem DPTheory.DecentralizedGossip.CutExperiment.swapProd :
∀ {J T : Type} [inst : Fintype J] (f : J → T → ℝ) (a b c d : J → T),
  (∀ (j : J), a j = c j ∧ b j = d j ∨ a j = d j ∧ b j = c j) →
    (∏ j, f j (a j)) * ∏ j, f j (b j) = (∏ j, f j (c j)) * ∏ j, f j (d j)
```

### `DPTheory.DecentralizedGossip.CutExperiment.projection` (`theorem`, L1994)

```lean
theorem DPTheory.DecentralizedGossip.CutExperiment.projection :
∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] {V R P M : Type} [inst_2 : Fintype V]
  [inst_3 : DecidableEq V] [inst_4 : Fintype R] [inst_5 : Fintype P] {G : V → V → Bool}
  (A : DPTheory.DecentralizedGossip.Channel G R P M) {k : ℕ}
  (D : DPTheory.DecentralizedGossip.CutExperiment.Blocks G A.root k I) {p : ℝ},
  0 ≤ p →
    p ≤ 1 →
      ∀ (i : I) (g : DPTheory.DecentralizedGossip.CutExperiment.Run I V R P → ℝ),
        (∀ (z t : DPTheory.DecentralizedGossip.CutExperiment.Run I V R P),
            DPTheory.DecentralizedGossip.CutExperiment.key A D i z =
                DPTheory.DecentralizedGossip.CutExperiment.key A D i t →
              g (DPTheory.DecentralizedGossip.CutExperiment.mix A D i z t) = g t) →
          (DPTheory.DecentralizedGossip.CutExperiment.avg
              (DPTheory.DecentralizedGossip.CutExperiment.law A p) fun z =>
              DPTheory.DecentralizedGossip.CutExperiment.sc p (z.1 i) * g z) =
            DPTheory.DecentralizedGossip.CutExperiment.avg
              (DPTheory.DecentralizedGossip.CutExperiment.law A p) fun z =>
              DPTheory.DecentralizedGossip.CutExperiment.score A D p i z * g z
```

### `DPTheory.DecentralizedGossip.CutExperiment.avg_sub` (`theorem`, L2016)

```lean
theorem DPTheory.DecentralizedGossip.CutExperiment.avg_sub :
∀ {Ω : Type} [inst : Fintype Ω] (w f g : Ω → ℝ),
  (DPTheory.DecentralizedGossip.CutExperiment.avg w fun z => f z - g z) =
    DPTheory.DecentralizedGossip.CutExperiment.avg w f -
      DPTheory.DecentralizedGossip.CutExperiment.avg w g
```

### `DPTheory.DecentralizedGossip.CutExperiment.avg_add` (`theorem`, L2019)

```lean
theorem DPTheory.DecentralizedGossip.CutExperiment.avg_add :
∀ {Ω : Type} [inst : Fintype Ω] (w f g : Ω → ℝ),
  (DPTheory.DecentralizedGossip.CutExperiment.avg w fun z => f z + g z) =
    DPTheory.DecentralizedGossip.CutExperiment.avg w f +
      DPTheory.DecentralizedGossip.CutExperiment.avg w g
```

### `DPTheory.DecentralizedGossip.CutExperiment.avg_mul` (`theorem`, L2022)

```lean
theorem DPTheory.DecentralizedGossip.CutExperiment.avg_mul :
∀ {Ω : Type} [inst : Fintype Ω] (w : Ω → ℝ) (c : ℝ) (f : Ω → ℝ),
  (DPTheory.DecentralizedGossip.CutExperiment.avg w fun z => c * f z) =
    c * DPTheory.DecentralizedGossip.CutExperiment.avg w f
```

### `DPTheory.DecentralizedGossip.CutExperiment.avg_sum` (`theorem`, L2026)

```lean
theorem DPTheory.DecentralizedGossip.CutExperiment.avg_sum :
∀ {Ω : Type} [inst : Fintype Ω] {I : Type} [inst_1 : Fintype I] (w : Ω → ℝ) (f : I → Ω → ℝ),
  (DPTheory.DecentralizedGossip.CutExperiment.avg w fun z => ∑ i, f i z) =
    ∑ i, DPTheory.DecentralizedGossip.CutExperiment.avg w (f i)
```

### `DPTheory.DecentralizedGossip.CutExperiment.avg_const` (`theorem`, L2030)

```lean
theorem DPTheory.DecentralizedGossip.CutExperiment.avg_const :
∀ {Ω : Type} [inst : Fintype Ω] {w : Ω → ℝ},
  ∑ x, w x = 1 → ∀ (c : ℝ), (DPTheory.DecentralizedGossip.CutExperiment.avg w fun x => c) = c
```

### `DPTheory.DecentralizedGossip.CutExperiment.splitLaw` (`theorem`, L2033)

```lean
theorem DPTheory.DecentralizedGossip.CutExperiment.splitLaw :
∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] {V R P M : Type} [inst_2 : Fintype V]
  [inst_3 : DecidableEq V] [inst_4 : Fintype R] [inst_5 : Fintype P] {G : V → V → Bool}
  (A : DPTheory.DecentralizedGossip.Channel G R P M) (p : ℝ)
  (g : DPTheory.DecentralizedGossip.CutExperiment.Run I V R P → ℝ),
  DPTheory.DecentralizedGossip.CutExperiment.avg
      (DPTheory.DecentralizedGossip.CutExperiment.law A p) g =
    DPTheory.DecentralizedGossip.CutExperiment.avg
      (DPTheory.DecentralizedGossip.CutExperiment.prior p) fun x =>
      DPTheory.DecentralizedGossip.CutExperiment.avg A.mass fun r => g (x, r)
```

### `DPTheory.DecentralizedGossip.CutExperiment.scoreBound` (`theorem`, L2042)

```lean
theorem DPTheory.DecentralizedGossip.CutExperiment.scoreBound :
∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] {V R P M : Type} [inst_2 : Fintype V]
  [inst_3 : DecidableEq V] [inst_4 : Fintype R] [inst_5 : Fintype P] {G : V → V → Bool}
  (A : DPTheory.DecentralizedGossip.Channel G R P M) {k : ℕ}
  (D : DPTheory.DecentralizedGossip.CutExperiment.Blocks G A.root k I) {ε δ p : ℝ},
  DPTheory.DecentralizedGossip.PairwiseChannelDP A k ε δ →
    1 / 2 ≤ p →
      p ≤ 11 / 20 →
        ∀ (i : I),
          (DPTheory.DecentralizedGossip.CutExperiment.avg
              (DPTheory.DecentralizedGossip.CutExperiment.law A p) fun z =>
              DPTheory.DecentralizedGossip.CutExperiment.score A D p i z ^ 2) ≤
            5 * DPTheory.DecentralizedGossip.CutExperiment.theta ε δ
```

### `DPTheory.DecentralizedGossip.CutExperiment.avg_sq` (`theorem`, L2089)

```lean
theorem DPTheory.DecentralizedGossip.CutExperiment.avg_sq :
∀ {Ω : Type} [inst : Fintype Ω] {I : Type} [inst_1 : Fintype I] (w : Ω → ℝ) (f : I → Ω → ℝ),
  (∀ (i j : I),
      i ≠ j → (DPTheory.DecentralizedGossip.CutExperiment.avg w fun z => f i z * f j z) = 0) →
    (DPTheory.DecentralizedGossip.CutExperiment.avg w fun z => (∑ i, f i z) ^ 2) =
      ∑ i, DPTheory.DecentralizedGossip.CutExperiment.avg w fun z => f i z ^ 2
```

### `DPTheory.DecentralizedGossip.CutExperiment.centered` (`theorem`, L2096)

```lean
theorem DPTheory.DecentralizedGossip.CutExperiment.centered :
∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] {V R P M : Type} [inst_2 : Fintype V]
  [inst_3 : DecidableEq V] [inst_4 : Fintype R] [inst_5 : Fintype P] {G : V → V → Bool}
  (A : DPTheory.DecentralizedGossip.Channel G R P M) {p : ℝ},
  0 < p →
    p < 1 →
      ∀ (i : I) (g : DPTheory.DecentralizedGossip.CutExperiment.Run I V R P → ℝ),
        (∀ (x : I → Bool) (r : DPTheory.DecentralizedGossip.Coins V R P) (b : Bool),
            g (Function.update x i b, r) = g (x, r)) →
          (DPTheory.DecentralizedGossip.CutExperiment.avg
              (DPTheory.DecentralizedGossip.CutExperiment.law A p) fun z =>
              DPTheory.DecentralizedGossip.CutExperiment.sc p (z.1 i) * g z) =
            0
```

### `DPTheory.DecentralizedGossip.CutExperiment.info` (`theorem`, L2109)

```lean
theorem DPTheory.DecentralizedGossip.CutExperiment.info :
∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] {V R P M : Type} [inst_2 : Fintype V]
  [inst_3 : DecidableEq V] [inst_4 : Fintype R] [inst_5 : Fintype P] {G : V → V → Bool}
  (A : DPTheory.DecentralizedGossip.Channel G R P M) {k : ℕ}
  (D : DPTheory.DecentralizedGossip.CutExperiment.Blocks G A.root k I) {ε δ p : ℝ},
  DPTheory.DecentralizedGossip.PairwiseChannelDP A k ε δ →
    1 / 2 ≤ p →
      p ≤ 11 / 20 →
        (DPTheory.DecentralizedGossip.CutExperiment.avg
            (DPTheory.DecentralizedGossip.CutExperiment.law A p) fun z =>
            (∑ i, DPTheory.DecentralizedGossip.CutExperiment.score A D p i z) ^ 2) ≤
          ↑(Fintype.card I) * (5 * DPTheory.DecentralizedGossip.CutExperiment.theta ε δ)
```

### `DPTheory.DecentralizedGossip.CutExperiment.variance` (`theorem`, L2128)

```lean
theorem DPTheory.DecentralizedGossip.CutExperiment.variance :
∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] (p c : ℝ),
  (DPTheory.DecentralizedGossip.CutExperiment.avg
      (DPTheory.DecentralizedGossip.CutExperiment.prior p) fun x =>
      (DPTheory.DecentralizedGossip.CutExperiment.count x - c) ^ 2) ≤
    ↑(Fintype.card I) / 4 + (p * ↑(Fintype.card I) - c) ^ 2
```

### `DPTheory.DecentralizedGossip.CutExperiment.diff` (`theorem`, L2157)

```lean
theorem DPTheory.DecentralizedGossip.CutExperiment.diff :
∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] {V R P M : Type} [inst_2 : Fintype V]
  [inst_3 : DecidableEq V] [inst_4 : Fintype R] [inst_5 : Fintype P] {G : V → V → Bool}
  (A : DPTheory.DecentralizedGossip.Channel G R P M) {k : ℕ}
  (D : DPTheory.DecentralizedGossip.CutExperiment.Blocks G A.root k I) {p : ℝ},
  0 < p →
    p < 1 →
      ∀ (g : ℝ → ℝ),
        HasDerivAt
          (fun q =>
            DPTheory.DecentralizedGossip.CutExperiment.avg
              (DPTheory.DecentralizedGossip.CutExperiment.law A q) fun z =>
              g (DPTheory.DecentralizedGossip.CutExperiment.answer A D z))
          (DPTheory.DecentralizedGossip.CutExperiment.avg
            (DPTheory.DecentralizedGossip.CutExperiment.law A p) fun z =>
            (∑ i, DPTheory.DecentralizedGossip.CutExperiment.score A D p i z) *
              g (DPTheory.DecentralizedGossip.CutExperiment.answer A D z))
          p
```

### `DPTheory.DecentralizedGossip.CutExperiment.clip_bounds` (`theorem`, L2189)

```lean
theorem DPTheory.DecentralizedGossip.CutExperiment.clip_bounds :
∀ {L a d : ℝ},
  0 < a →
    0 ≤ d →
      d + 16 / a ≤ L →
        ∀ (x y : ℝ),
          |DPTheory.DecentralizedGossip.CutExperiment.clip L x - y| ≤
              |x - y| + a / 16 * (y - d) ^ 2 ∧
            DPTheory.DecentralizedGossip.CutExperiment.clip L x ^ 2 ≤ y ^ 2 + 2 * L * |x - y|
```

### `DPTheory.DecentralizedGossip.CutExperiment.moments` (`theorem`, L2231)

```lean
theorem DPTheory.DecentralizedGossip.CutExperiment.moments :
∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] {V R P M : Type} [inst_2 : Fintype V]
  [inst_3 : DecidableEq V] [inst_4 : Fintype R] [inst_5 : Fintype P] {G : V → V → Bool}
  (A : DPTheory.DecentralizedGossip.Channel G R P M) {k : ℕ}
  (D : DPTheory.DecentralizedGossip.CutExperiment.Blocks G A.root k I) {p a L : ℝ},
  0 < a →
    1 / 2 ≤ p →
      p ≤ 1 / 2 + a →
        p ≤ 1 →
          L = ↑(Fintype.card I) * a + 16 / a →
            (∀ (x : V → Bool), A.risk x ≤ ↑(Fintype.card I) * a / 1000) →
              have m := ↑(Fintype.card I);
              |DPTheory.DecentralizedGossip.CutExperiment.avg
                        (DPTheory.DecentralizedGossip.CutExperiment.law A p)
                        (DPTheory.DecentralizedGossip.CutExperiment.clipped A D L) -
                      (p * m - m / 2)| ≤
                  m * a / 32 ∧
                (DPTheory.DecentralizedGossip.CutExperiment.avg
                    (DPTheory.DecentralizedGossip.CutExperiment.law A p) fun z =>
                    DPTheory.DecentralizedGossip.CutExperiment.clipped A D L z ^ 2) ≤
                  m / 4 + (m * a) ^ 2 + 2 * L * (m * a / 1000)
```

### `DPTheory.DecentralizedGossip.CutExperiment.young` (`theorem`, L2292)

```lean
theorem DPTheory.DecentralizedGossip.CutExperiment.young :
∀ {Ω : Type} [inst : Fintype Ω] {w : Ω → ℝ},
  (∀ (z : Ω), 0 ≤ w z) →
    ∀ (s f : Ω → ℝ) {t : ℝ},
      (12 * t * DPTheory.DecentralizedGossip.CutExperiment.avg w fun z => s z * f z) ≤
        (DPTheory.DecentralizedGossip.CutExperiment.avg w fun z => s z ^ 2) +
          36 * t ^ 2 * DPTheory.DecentralizedGossip.CutExperiment.avg w fun z => f z ^ 2
```

### `DPTheory.DecentralizedGossip.CutExperiment.lower` (`theorem`, L2299)

```lean
theorem DPTheory.DecentralizedGossip.CutExperiment.lower :
∀ {I : Type} [inst : Fintype I] [DecidableEq I] {V R P M : Type} [inst_2 : Fintype V]
  [inst_3 : DecidableEq V] [inst_4 : Fintype R] [inst_5 : Fintype P] {G : V → V → Bool}
  (A : DPTheory.DecentralizedGossip.Channel G R P M) {k : ℕ}
  (D : DPTheory.DecentralizedGossip.CutExperiment.Blocks G A.root k I) {ε δ a t : ℝ},
  DPTheory.DecentralizedGossip.PairwiseChannelDP A k ε δ →
    0 < t →
      t ≤ 7 / 16 →
        DPTheory.DecentralizedGossip.CutExperiment.theta ε δ ≤ t →
          0 < ↑(Fintype.card I) →
            0 < a →
              a ≤ 1 / 32 →
                ↑(Fintype.card I) * a ^ 2 * t ≤ 1 / 1024 →
                  ∃ x, ↑(Fintype.card I) * a / 1000 < A.risk x
```

### `DPTheory.DecentralizedGossip.CutExperiment.available` (`theorem`, L2345)

```lean
theorem DPTheory.DecentralizedGossip.CutExperiment.available :
∀ {V R P M : Type} [inst : Fintype V] [inst_1 : DecidableEq V] [inst_2 : Fintype R]
  [inst_3 : Fintype P] {G : V → V → Bool} (A : DPTheory.DecentralizedGossip.Channel G R P M) {k : ℕ}
  [Nontrivial V],
  1 ≤ k →
    ∃ F,
      Nonempty (DPTheory.DecentralizedGossip.CutExperiment.Blocks G A.root k ↥F) ∧
        0 < F.card ∧ DPTheory.DecentralizedGossip.ν G k ≤ 2 * F.card
```

### `DPTheory.DecentralizedGossip.CutExperiment.thetaBound` (`theorem`, L2384)

```lean
theorem DPTheory.DecentralizedGossip.CutExperiment.thetaBound :
∀ {ε δ : ℝ},
  0 < ε →
    ε ≤ 1 →
      0 ≤ δ →
        δ ≤ 1 / 4 →
          DPTheory.DecentralizedGossip.CutExperiment.theta ε δ ≤ min (7 / 16) ((ε + √δ) ^ 2)
```

### `DPTheory.DecentralizedGossip.pairwise_channel_sum_lower` (`theorem`, L2412)

```lean
theorem DPTheory.DecentralizedGossip.pairwise_channel_sum_lower :
∀ {V R P M : Type} [inst : Fintype V] [inst_1 : DecidableEq V] [inst_2 : Fintype R]
  [inst_3 : Fintype P] {G : V → V → Bool} [Nontrivial V] {k : ℕ} {ε δ : ℝ}
  (A : DPTheory.DecentralizedGossip.Channel G R P M),
  DPTheory.DecentralizedGossip.PairwiseChannelDP A k ε δ →
    1 ≤ k →
      0 < ε →
        ε ≤ 1 →
          δ ≤ 1 / 4 →
            ∃ x,
              min (↑(DPTheory.DecentralizedGossip.ν G k))
                    (√↑(DPTheory.DecentralizedGossip.ν G k) / (ε + √δ)) /
                  64000 <
                A.risk x
```

### `DPTheory.DecentralizedGossip.silent_private` (`theorem`, L2465)

```lean
theorem DPTheory.DecentralizedGossip.silent_private :
∀ {V : Type} [inst : Fintype V] [inst_1 : DecidableEq V] (G : V → V → Bool) (v : V),
  DPTheory.DecentralizedGossip.PairwiseChannelDP (DPTheory.DecentralizedGossip.silent G v) 1 1 0
```

### `DPTheory.DecentralizedGossip.central_sum_control` (`theorem`, L2482)

```lean
theorem DPTheory.DecentralizedGossip.central_sum_control :
∀ {V : Type} [inst : Fintype V],
  DPTheory.ProbPureDP
      (DPTheory.DecentralizedGossip.noisy DPTheory.DecentralizedGossip.centralSum 1
        DPTheory.DecentralizedGossip.central_sum_control._proof_1)
      DPTheory.DecentralizedGossip.adjacentBit 1 ∧
    ∀ (x : V → Bool),
      ∫ (z : ℤ),
          |↑z -
              ↑(DPTheory.DecentralizedGossip.centralSum
                  x)| ∂DPTheory.DecentralizedGossip.noisy DPTheory.DecentralizedGossip.centralSum 1
            DPTheory.DecentralizedGossip.central_sum_control._proof_1 x ≤
        2
```

## 3. Compiled Non-Vacuity Witnesses (2)

### `DPTheory.DecentralizedGossip.strictGraphWitness` (`theorem`, L1550)

```lean
theorem DPTheory.DecentralizedGossip.strictGraphWitness :
DPTheory.DecentralizedGossip.ν DPTheory.DecentralizedGossip.clique 1 = 1 ∧
  DPTheory.DecentralizedGossip.ν (DPTheory.DecentralizedGossip.pendant (Fin.castLEEmb ⋯)) 1 = 3 ∧
    DPTheory.DecentralizedGossip.ν DPTheory.DecentralizedGossip.clique 6 = 7
```

### `DPTheory.DecentralizedGossip.witness_pairwise_channel_lower` (`theorem`, L2522)

```lean
theorem DPTheory.DecentralizedGossip.witness_pairwise_channel_lower :
DPTheory.DecentralizedGossip.ν DPTheory.DecentralizedGossip.separationGraph 1 = 40000000000 ∧
  DPTheory.DecentralizedGossip.PairwiseChannelDP
      (DPTheory.DecentralizedGossip.silent DPTheory.DecentralizedGossip.separationGraph (Sum.inl 0))
      1 1 0 ∧
    (∀ {R P M : Type} [inst : Fintype R] [inst_1 : Fintype P]
        (A :
          DPTheory.DecentralizedGossip.Channel DPTheory.DecentralizedGossip.separationGraph R P M),
        DPTheory.DecentralizedGossip.PairwiseChannelDP A 1 1 0 → ∃ x, 3 < A.risk x) ∧
      DPTheory.ProbPureDP
          (DPTheory.DecentralizedGossip.noisy DPTheory.DecentralizedGossip.centralSum 1
            DPTheory.DecentralizedGossip.central_sum_control._proof_1)
          DPTheory.DecentralizedGossip.adjacentBit 1 ∧
        ∀ (x : DPTheory.DecentralizedGossip.SeparationVertex → Bool),
          ∫ (z : ℤ),
              |↑z -
                  ↑(DPTheory.DecentralizedGossip.centralSum
                      x)| ∂DPTheory.DecentralizedGossip.noisy
                DPTheory.DecentralizedGossip.centralSum 1
                DPTheory.DecentralizedGossip.central_sum_control._proof_1 x ≤
            2
```

## 4. Negative-Control / Anti-Gaming Theorems (3)

### `DPTheory.DecentralizedGossip.rejectZero` (`theorem`, L1003)

```lean
theorem DPTheory.DecentralizedGossip.rejectZero :
∀ (ε δ : ℝ), ¬DPTheory.ProbApproxDP (fun x => 0) (fun x x_1 => True) ε δ
```

### `DPTheory.DecentralizedGossip.rejectNoiseless` (`theorem`, L1009)

```lean
theorem DPTheory.DecentralizedGossip.rejectNoiseless :
∀ {ε δ : ℝ},
  δ < 1 →
    ¬DPTheory.ProbApproxDP (fun x => MeasureTheory.Measure.dirac (x.1 + x.2))
        DPTheory.DecentralizedGossip.oneChange ε δ
```

### `DPTheory.DecentralizedGossip.rejectIndependent` (`theorem`, L1016)

```lean
theorem DPTheory.DecentralizedGossip.rejectIndependent :
∀ {Ω : Type} [inst : Fintype Ω] (p z : Ω → ℝ),
  (∀ (i : Ω), 0 ≤ p i) →
    ∑ i, p i = 1 → ∀ (n : ℝ), n / 2 ≤ max (∑ i, p i * |z i|) (∑ i, p i * |z i - n|)
```

## 5. Index of Remaining Public Declarations (1)

| Line | Kind | Declaration |
|---:|---|---|
| L2038 | `def` | `DPTheory.DecentralizedGossip.CutExperiment.keyFn` |
