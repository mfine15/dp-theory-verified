# Kernel SpecAudit Ledger: `HeavyUserConsensus.lean`

> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via `scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing. Section 1 includes full transitive local `def`/`structure`/`inductive`/`abbrev` closure for all headline theorems, witnesses, and negative controls (no definition cap).

## 0. Kernel Integrity & Axiom Metrics

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Papers/HeavyUserConsensus.lean` |
| Module | `DPTheory.Papers.HeavyUserConsensus` |
| SHA-256 | `b1d7e92f92681c9405c3ad1ff9586201264ee060370fd0da6e17ca546e3da5a4` |
| Line Count | 3,011 |
| Total Local Kernel Declarations | 309 |
| User-Visible Declarations | 194 (194 public, 0 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 0 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 0 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 0 |
| Headline Transitive Local Defs Included | 37 / 37 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 6 |
| Negative-Control / Anti-Gaming Theorems | 3 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (48)

### `DPTheory.HeavyUserConsensus.Reports` (`abbrev`, L98)

```lean
abbrev DPTheory.HeavyUserConsensus.Reports :
{n : ℕ} → (Fin n → ℕ) → Type → Type
:=
fun {n} m α => (i : Fin n) → Fin (m i) → α
```

### `DPTheory.HeavyUserConsensus.Replace` (`def`, L100)

```lean
def DPTheory.HeavyUserConsensus.Replace :
{ι : Type} → {β : ι → Type} → ((i : ι) → β i) → ((i : ι) → β i) → Prop
:=
fun {ι} {β} D D' => ∃ i, ∀ (j : ι), j ≠ i → D j = D' j
```

### `DPTheory.HeavyUserConsensus.budget` (`def`, L108)

```lean
def DPTheory.HeavyUserConsensus.budget :
ℝ → ℝ → ℝ
:=
fun ε H => (Real.exp ε - 1) * Real.exp (-H)
```

### `DPTheory.HeavyUserConsensus.layer` (`def`, L110)

```lean
def DPTheory.HeavyUserConsensus.layer :
ℝ → ℝ → ℝ
:=
fun h s => (min 1 (Real.exp (s - h)) - Real.exp (-h)) / 256
```

### `DPTheory.HeavyUserConsensus.score` (`def`, L145)

```lean
def DPTheory.HeavyUserConsensus.score :
{α : Type} → {n : ℕ} → ℝ → (Fin n → α) → α → ℝ
:=
fun {α} {n} ε D v => ε * ↑{i | D i = v}.card
```

### `DPTheory.HeavyUserConsensus.support` (`def`, L149)

```lean
def DPTheory.HeavyUserConsensus.support :
{α : Type} → {n : ℕ} → (Fin n → α) → Finset α
:=
fun {α} {n} D => Finset.image D Finset.univ
```

### `DPTheory.HeavyUserConsensus.mass` (`def`, L194)

```lean
def DPTheory.HeavyUserConsensus.mass :
{α : Type} → {n : ℕ} → ℝ → ℝ → (Fin n → α) → ℝ
:=
fun {α} {n} ε h D =>
  ∑ v ∈ DPTheory.HeavyUserConsensus.support D,
    DPTheory.HeavyUserConsensus.layer h (DPTheory.HeavyUserConsensus.score ε D v)
```

### `DPTheory.HeavyUserConsensus.ramp` (`def`, L206)

```lean
def DPTheory.HeavyUserConsensus.ramp :
ℝ → ℝ
:=
fun x => max 0 ((Real.exp (x / 2) - 1) / 256)
```

### `DPTheory.HeavyUserConsensus.tail` (`def`, L207)

```lean
def DPTheory.HeavyUserConsensus.tail :
ℝ → ℝ → ℝ
:=
fun h x => min (2 / 5) (max 0 (Real.exp (12 - x) - Real.exp (-h) / 4))
```

### `DPTheory.HeavyUserConsensus.fine` (`def`, L208)

```lean
def DPTheory.HeavyUserConsensus.fine :
ℝ → ℝ → ℝ → ℝ
:=
fun h z x => min (DPTheory.HeavyUserConsensus.ramp x) (1 - z - DPTheory.HeavyUserConsensus.tail h x)
```

### `DPTheory.HeavyUserConsensus.threshold` (`def`, L342)

```lean
def DPTheory.HeavyUserConsensus.threshold :
ℝ → ℝ → ℕ → ℝ
:=
fun ε H n => max H (↑n * ε / 2 - 15)
```

### `DPTheory.HeavyUserConsensus.clock` (`def`, L343)

```lean
def DPTheory.HeavyUserConsensus.clock :
{α : Type} → {n : ℕ} → ℝ → ℝ → (Fin n → α) → α → ℝ
:=
fun {α} {n} ε H D v => DPTheory.HeavyUserConsensus.score ε D v - max H (↑n * ε / 2) - 1
```

### `DPTheory.HeavyUserConsensus.gain` (`def`, L345)

```lean
def DPTheory.HeavyUserConsensus.gain :
{α : Type} → {n : ℕ} → ℝ → ℝ → (Fin n → α) → α → ℝ
:=
fun {α} {n} ε H D v =>
  DPTheory.HeavyUserConsensus.fine (DPTheory.HeavyUserConsensus.threshold ε H n)
    (DPTheory.HeavyUserConsensus.mass ε (DPTheory.HeavyUserConsensus.threshold ε H n) D)
    (DPTheory.HeavyUserConsensus.clock ε H D v)
```

### `DPTheory.HeavyUserConsensus.weight` (`def`, L348)

```lean
def DPTheory.HeavyUserConsensus.weight :
{α : Type} → {n : ℕ} → ℝ → ℝ → (Fin n → α) → α → ℝ
:=
fun {α} {n} ε H D v =>
  DPTheory.HeavyUserConsensus.layer (DPTheory.HeavyUserConsensus.threshold ε H n)
      (DPTheory.HeavyUserConsensus.score ε D v) +
    DPTheory.HeavyUserConsensus.gain ε H D v
```

### `DPTheory.HeavyUserConsensus.rest` (`def`, L351)

```lean
def DPTheory.HeavyUserConsensus.rest :
{α : Type} → {n : ℕ} → ℝ → ℝ → (Fin n → α) → ℝ
:=
fun {α} {n} ε H D =>
  1 - DPTheory.HeavyUserConsensus.mass ε (DPTheory.HeavyUserConsensus.threshold ε H n) D -
    ∑ v ∈ DPTheory.HeavyUserConsensus.support D, DPTheory.HeavyUserConsensus.gain ε H D v
```

### `DPTheory.HeavyUserConsensus.point` (`def`, L509)

```lean
def DPTheory.HeavyUserConsensus.point :
{α : Type} → [inst : MeasurableSpace α] → ℝ → α → MeasureTheory.Measure α
:=
fun {α} [MeasurableSpace α] p v => ENNReal.ofReal p • MeasureTheory.Measure.dirac v
```

### `DPTheory.HeavyUserConsensus.activate` (`def`, L511)

```lean
def DPTheory.HeavyUserConsensus.activate :
{α : Type} →
  {n : ℕ} → [inst : MeasurableSpace α] → ℝ → ℝ → α → (Fin n → α) → MeasureTheory.Measure α
:=
fun {α} {n} [MeasurableSpace α] ε H o D =>
  DPTheory.HeavyUserConsensus.point (DPTheory.HeavyUserConsensus.rest ε H D) o +
    ∑ v ∈ DPTheory.HeavyUserConsensus.support D,
      DPTheory.HeavyUserConsensus.point (DPTheory.HeavyUserConsensus.weight ε H D v) v
```

### `DPTheory.HeavyUserConsensus.L` (`def`, L857)

```lean
def DPTheory.HeavyUserConsensus.L :
ℝ → ℝ → ℝ
:=
fun T H => min T H - T / 2
```

### `DPTheory.HeavyUserConsensus.F` (`def`, L858)

```lean
def DPTheory.HeavyUserConsensus.F :
ℝ → ℝ → ℝ
:=
fun T H => T - min T H
```

### `DPTheory.HeavyUserConsensus.scale` (`def`, L859)

```lean
def DPTheory.HeavyUserConsensus.scale :
ℕ → ℝ → ℝ → ℝ
:=
fun d T H => Real.exp (-2 * DPTheory.HeavyUserConsensus.L T H / (↑d + 1))
```

### `DPTheory.HeavyUserConsensus.rate` (`def`, L860)

```lean
def DPTheory.HeavyUserConsensus.rate :
ℕ → ℝ → ℝ → ℝ
:=
fun d T H =>
  if d = 1 then Real.exp (-T / 2) * √(1 + DPTheory.HeavyUserConsensus.L T H)
  else Real.exp (-DPTheory.HeavyUserConsensus.F T H) * DPTheory.HeavyUserConsensus.scale d T H
```

### `DPTheory.HeavyUserConsensus.UnitBall` (`abbrev`, L912)

```lean
abbrev DPTheory.HeavyUserConsensus.UnitBall :
(V : Type) → [NormedAddCommGroup V] → Type
:=
fun V [NormedAddCommGroup V] => { v // ‖v‖ ≤ 1 }
```

### `DPTheory.HeavyUserConsensus.constantData` (`def`, L914)

```lean
def DPTheory.HeavyUserConsensus.constantData :
{n : ℕ} →
  {V : Type} →
    [inst : NormedAddCommGroup V] →
      (m : Fin n → ℕ) →
        DPTheory.HeavyUserConsensus.UnitBall V →
          DPTheory.HeavyUserConsensus.Reports m (DPTheory.HeavyUserConsensus.UnitBall V)
:=
fun {n} {V} [NormedAddCommGroup V] m v x x_1 => v
```

### `DPTheory.HeavyUserConsensus.Accurate` (`def`, L917)

```lean
def DPTheory.HeavyUserConsensus.Accurate :
{n : ℕ} →
  {V : Type} →
    [inst : NormedAddCommGroup V] →
      [inst_1 : MeasurableSpace V] →
        {m : Fin n → ℕ} →
          (DPTheory.HeavyUserConsensus.Reports m (DPTheory.HeavyUserConsensus.UnitBall V) →
              MeasureTheory.Measure V) →
            ℝ → Prop
:=
fun {n} {V} [NormedAddCommGroup V] [MeasurableSpace V] {m} M a =>
  ∀ (v : DPTheory.HeavyUserConsensus.UnitBall V),
    MeasureTheory.Integrable (fun y => dist y ↑v)
        (M (DPTheory.HeavyUserConsensus.constantData m v)) ∧
      ∫ (y : V), dist y ↑v ∂M (DPTheory.HeavyUserConsensus.constantData m v) ≤ a
```

### `DPTheory.HeavyUserConsensus.firstReport` (`def`, L1175)

```lean
def DPTheory.HeavyUserConsensus.firstReport :
{n : ℕ} →
  {V : Type} →
    [inst : NormedAddCommGroup V] →
      {m : Fin n → ℕ} →
        (∀ (i : Fin n), 0 < m i) →
          DPTheory.HeavyUserConsensus.Reports m (DPTheory.HeavyUserConsensus.UnitBall V) → Fin n → V
:=
fun {n} {V} [NormedAddCommGroup V] {m} hm D i => ↑(D i ⟨0, ⋯⟩)
```

### `DPTheory.HeavyUserConsensus.profileLaw` (`def`, L1178)

```lean
def DPTheory.HeavyUserConsensus.profileLaw :
{n : ℕ} →
  {V : Type} →
    [inst : NormedAddCommGroup V] →
      [inst_1 : MeasurableSpace V] →
        {m : Fin n → ℕ} →
          ℝ →
            ℝ →
              (∀ (i : Fin n), 0 < m i) →
                DPTheory.HeavyUserConsensus.Reports m (DPTheory.HeavyUserConsensus.UnitBall V) →
                  MeasureTheory.Measure V
:=
fun {n} {V} [NormedAddCommGroup V] [MeasurableSpace V] {m} ε H hm D =>
  DPTheory.HeavyUserConsensus.activate ε H 0 (DPTheory.HeavyUserConsensus.firstReport hm D)
```

### `DPTheory.HeavyUserConsensus.Plane` (`abbrev`, L1277)

```lean
abbrev DPTheory.HeavyUserConsensus.Plane :
Type
:=
EuclideanSpace ℝ (Fin 2)
```

### `DPTheory.HeavyUserConsensus.exampleProfile` (`def`, L1278)

```lean
def DPTheory.HeavyUserConsensus.exampleProfile :
Fin 20 → ℕ
:=
fun i => ↑i + 1
```

### `DPTheory.HeavyUserConsensus.exampleProfile'` (`def`, L1279)

```lean
def DPTheory.HeavyUserConsensus.exampleProfile' :
Fin 60 → ℕ
:=
fun i => ↑i + 1
```

### `DPTheory.HeavyUserConsensus.signLaw` (`def`, L1358)

```lean
def DPTheory.HeavyUserConsensus.signLaw :
ℝ → MeasureTheory.Measure ℝ
:=
fun x =>
  if 0 ≤ x then
    DPTheory.HeavyUserConsensus.point (2 / 3) (1 / 2) +
      DPTheory.HeavyUserConsensus.point (1 / 3) (-1 / 2)
  else
    DPTheory.HeavyUserConsensus.point (1 / 3) (1 / 2) +
      DPTheory.HeavyUserConsensus.point (2 / 3) (-1 / 2)
```

### `DPTheory.HeavyUserConsensus.attainable` (`def`, L1479)

```lean
def DPTheory.HeavyUserConsensus.attainable :
{n : ℕ} → (V : Type) → [NormedAddCommGroup V] → [MeasurableSpace V] → (Fin n → ℕ) → ℝ → ℝ → Set ℝ
:=
fun {n} V [NormedAddCommGroup V] [MeasurableSpace V] m ε δ =>
  {a |
    ∃ M,
      Measurable M ∧
        DPTheory.ProbApproxDP M DPTheory.HeavyUserConsensus.Replace ε δ ∧
          DPTheory.HeavyUserConsensus.Accurate M a}
```

### `DPTheory.HeavyUserConsensus.minimax` (`def`, L1484)

```lean
def DPTheory.HeavyUserConsensus.minimax :
{n : ℕ} → (V : Type) → [NormedAddCommGroup V] → [MeasurableSpace V] → (Fin n → ℕ) → ℝ → ℝ → ℝ
:=
fun {n} V [NormedAddCommGroup V] [MeasurableSpace V] m ε δ =>
  sInf (DPTheory.HeavyUserConsensus.attainable V m ε δ)
```

### `DPTheory.HeavyUserConsensus.Robust` (`def`, L1668)

```lean
def DPTheory.HeavyUserConsensus.Robust :
{n : ℕ} →
  {V : Type} →
    [NormedAddCommGroup V] →
      [inst : MeasurableSpace V] → ((Fin n → V) → MeasureTheory.Measure V) → ℝ → ℝ → Prop
:=
fun {n} {V} [NormedAddCommGroup V] [MeasurableSpace V] M r a =>
  ∀ (D : Fin n → V) (v : DPTheory.HeavyUserConsensus.UnitBall V),
    (∀ (i : Fin n), dist (D i) ↑v ≤ r) →
      MeasureTheory.Integrable (fun y => dist y ↑v) (M D) ∧ ∫ (y : V), dist y ↑v ∂M D ≤ a
```

### `DPTheory.HeavyUserConsensus.votes` (`def`, L1672)

```lean
def DPTheory.HeavyUserConsensus.votes :
{n : ℕ} → {V : Type} → [NormedAddCommGroup V] → (U : Finset V) → ℝ → (Fin n → V) → ↥U → ℝ
:=
fun {n} {V} [NormedAddCommGroup V] U b D y => ∑ i, if dist (D i) ↑y ≤ b then 1 else 0
```

### `DPTheory.HeavyUserConsensus.netLaw` (`def`, L1675)

```lean
def DPTheory.HeavyUserConsensus.netLaw :
{n : ℕ} →
  {V : Type} →
    [NormedAddCommGroup V] →
      [inst : MeasurableSpace V] →
        (U : Finset V) → [Nonempty ↥U] → ℝ → ℝ → (Fin n → V) → MeasureTheory.Measure V
:=
fun {n} {V} [NormedAddCommGroup V] [MeasurableSpace V] U [Nonempty ↥U] b ε D =>
  MeasureTheory.Measure.map Subtype.val
    (DPTheory.expMechPMF (DPTheory.HeavyUserConsensus.votes U b) 1 ε D).toMeasure
```

### `DPTheory.HeavyUserConsensus.blanket` (`def`, L1836)

```lean
def DPTheory.HeavyUserConsensus.blanket :
{α : Type} →
  [inst : MeasurableSpace α] → [Fintype α] → ℝ → MeasureTheory.Measure α → MeasureTheory.Measure α
:=
fun {α} [MeasurableSpace α] [Fintype α] H μ =>
  ENNReal.ofReal (1 + Real.exp (-H) * ↑(Fintype.card α))⁻¹ •
    (μ + ENNReal.ofReal (Real.exp (-H)) • MeasureTheory.Measure.count)
```

### `DPTheory.HeavyUserConsensus.Euc` (`abbrev`, L2127)

```lean
abbrev DPTheory.HeavyUserConsensus.Euc :
ℕ → Type
:=
fun d => EuclideanSpace ℝ (Fin d)
```

### `DPTheory.HeavyUserConsensus.rowCoord` (`def`, L2129)

```lean
def DPTheory.HeavyUserConsensus.rowCoord :
{d k : ℕ} →
  (Fin k → DPTheory.HeavyUserConsensus.UnitBall (DPTheory.HeavyUserConsensus.Euc d)) → Fin d → ℝ
:=
fun {d k} X j => (∑ l, (↑(X l)).ofLp j) / ↑k
```

### `DPTheory.HeavyUserConsensus.weightedCoord` (`def`, L2132)

```lean
def DPTheory.HeavyUserConsensus.weightedCoord :
{n d : ℕ} →
  {m : Fin n → ℕ} →
    (Fin n → ℝ) →
      DPTheory.HeavyUserConsensus.Reports m
          (DPTheory.HeavyUserConsensus.UnitBall (DPTheory.HeavyUserConsensus.Euc d)) →
        Fin d → ℝ
:=
fun {n d} {m} w D j => ∑ i, w i * DPTheory.HeavyUserConsensus.rowCoord (D i) j
```

### `DPTheory.HeavyUserConsensus.anchorIndex` (`def`, L2158)

```lean
def DPTheory.HeavyUserConsensus.anchorIndex :
{n d : ℕ} →
  {m : Fin n → ℕ} →
    (Fin n → ℝ) →
      ℝ →
        Fin d →
          DPTheory.HeavyUserConsensus.Reports m
              (DPTheory.HeavyUserConsensus.UnitBall (DPTheory.HeavyUserConsensus.Euc d)) →
            ℤ
:=
fun {n d} {m} w a j D => ⌊DPTheory.HeavyUserConsensus.weightedCoord w D j / (2 * a)⌋
```

### `DPTheory.HeavyUserConsensus.weightedAnchor` (`def`, L2161)

```lean
def DPTheory.HeavyUserConsensus.weightedAnchor :
{n : ℕ} →
  {ε : ℝ} →
    {d : ℕ} →
      {m : Fin n → ℕ} →
        (Fin n → ℝ) →
          ℝ →
            0 < d →
              0 < ε →
                DPTheory.HeavyUserConsensus.Reports m
                    (DPTheory.HeavyUserConsensus.UnitBall (DPTheory.HeavyUserConsensus.Euc d)) →
                  MeasureTheory.Measure (Fin d → ℤ)
:=
fun {n} {ε} {d} {m} w a hd he D =>
  MeasureTheory.Measure.pi fun j =>
    (DPTheory.discLapMech (DPTheory.HeavyUserConsensus.anchorIndex w a j) 1 Nat.zero_lt_one (ε / ↑d)
        ⋯ D).toMeasure
```

### `DPTheory.HeavyUserConsensus.anchoredLaw` (`def`, L2237)

```lean
def DPTheory.HeavyUserConsensus.anchoredLaw :
{n : ℕ} →
  {ε : ℝ} →
    {d : ℕ} →
      {m : Fin n → ℕ} →
        {k : ℕ} →
          (Fin n → ℝ) →
            ℝ →
              0 < d →
                0 < ε →
                  ℝ →
                    DPTheory.HeavyUserConsensus.Reports m
                          (DPTheory.HeavyUserConsensus.UnitBall
                            (DPTheory.HeavyUserConsensus.Euc d)) ×
                        (Fin k → DPTheory.HeavyUserConsensus.Euc d) →
                      MeasureTheory.Measure (WithLp 2 ((i : Fin d) → (fun x => ℝ) i))
:=
fun {n} {ε} {d} {m} {k} w a hd he H D =>
  (DPTheory.HeavyUserConsensus.weightedAnchor w a hd he D.1).bind fun z =>
    DPTheory.HeavyUserConsensus.activate ε H (WithLp.toLp 2 fun j => 2 * a * ↑(z j)) D.2
```

### `DPTheory.HeavyUserConsensus.iidData` (`def`, L2262)

```lean
def DPTheory.HeavyUserConsensus.iidData :
{α : Type} →
  {n : ℕ} →
    [inst : MeasurableSpace α] →
      (m : Fin n → ℕ) →
        MeasureTheory.Measure α → MeasureTheory.Measure (DPTheory.HeavyUserConsensus.Reports m α)
:=
fun {α} {n} [MeasurableSpace α] m P =>
  MeasureTheory.Measure.pi fun i => MeasureTheory.Measure.pi fun x => P
```

### `DPTheory.HeavyUserConsensus.StatAccurate` (`def`, L2265)

```lean
def DPTheory.HeavyUserConsensus.StatAccurate :
{n : ℕ} →
  {V : Type} →
    [inst : NormedAddCommGroup V] →
      [inst_1 : MeasurableSpace V] →
        {m : Fin n → ℕ} →
          [NormedSpace ℝ V] →
            (DPTheory.HeavyUserConsensus.Reports m (DPTheory.HeavyUserConsensus.UnitBall V) →
                MeasureTheory.Measure V) →
              ℝ → Prop
:=
fun {n} {V} [NormedAddCommGroup V] [MeasurableSpace V] {m} [NormedSpace ℝ V] M a =>
  ∀ (P : MeasureTheory.Measure (DPTheory.HeavyUserConsensus.UnitBall V)),
    MeasureTheory.IsProbabilityMeasure P →
      have μ := ∫ (x : DPTheory.HeavyUserConsensus.UnitBall V), ↑x ∂P;
      have loss := fun D => ∫ (y : V), dist y μ ∂M D;
      (∀ᵐ (D :
          DPTheory.HeavyUserConsensus.Reports m
            (DPTheory.HeavyUserConsensus.UnitBall V)) ∂DPTheory.HeavyUserConsensus.iidData m P,
          MeasureTheory.Integrable (fun y => dist y μ) (M D)) ∧
        MeasureTheory.Integrable loss (DPTheory.HeavyUserConsensus.iidData m P) ∧
          ∫ (D : DPTheory.HeavyUserConsensus.Reports m (DPTheory.HeavyUserConsensus.UnitBall V)),
              loss D ∂DPTheory.HeavyUserConsensus.iidData m P ≤
            a
```

### `DPTheory.HeavyUserConsensus.signEstimate` (`def`, L2657)

```lean
def DPTheory.HeavyUserConsensus.signEstimate :
{n : ℕ} →
  {m : Fin n → ℕ} →
    (i : Fin n) →
      Fin (m i) →
        DPTheory.HeavyUserConsensus.Reports m (DPTheory.HeavyUserConsensus.UnitBall ℝ) →
          MeasureTheory.Measure ℝ
:=
fun {n} {m} i j D => DPTheory.HeavyUserConsensus.signLaw ↑(D i j)
```

### `DPTheory.HeavyUserConsensus.statisticalBounds` (`def`, L2738)

```lean
def DPTheory.HeavyUserConsensus.statisticalBounds :
{n : ℕ} →
  (V : Type) →
    [inst : NormedAddCommGroup V] →
      [MeasurableSpace V] → [NormedSpace ℝ V] → (Fin n → ℕ) → ℝ → ℝ → Set ℝ
:=
fun {n} V [NormedAddCommGroup V] [MeasurableSpace V] [NormedSpace ℝ V] m ε δ =>
  {a |
    ∃ M,
      Measurable M ∧
        DPTheory.ProbApproxDP M DPTheory.HeavyUserConsensus.Replace ε δ ∧
          DPTheory.HeavyUserConsensus.StatAccurate M a}
```

### `DPTheory.HeavyUserConsensus.statRisk` (`def`, L2743)

```lean
def DPTheory.HeavyUserConsensus.statRisk :
{n : ℕ} →
  (V : Type) →
    [inst : NormedAddCommGroup V] →
      [MeasurableSpace V] → [NormedSpace ℝ V] → (Fin n → ℕ) → ℝ → ℝ → ℝ
:=
fun {n} V [NormedAddCommGroup V] [MeasurableSpace V] [NormedSpace ℝ V] m ε δ =>
  sInf (DPTheory.HeavyUserConsensus.statisticalBounds V m ε δ)
```

### `DPTheory.HeavyUserConsensus.LargeBall` (`abbrev`, L2872)

```lean
abbrev DPTheory.HeavyUserConsensus.LargeBall :
Type
:=
EuclideanSpace ℝ (Fin 32)
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (20)

### `DPTheory.HeavyUserConsensus.exact_recovery` (`theorem`, L660)

```lean
theorem DPTheory.HeavyUserConsensus.exact_recovery :
∀ {α : Type} {n : ℕ} {ε H : ℝ} [inst : MeasurableSpace α],
  0 ≤ ε →
    ε ≤ 1 →
      10 ≤ H →
        2 * H + 31 ≤ ↑n * ε →
          ∀ (o : α),
            DPTheory.ProbApproxDP (DPTheory.HeavyUserConsensus.activate ε H o)
                DPTheory.HeavyUserConsensus.Replace ε (DPTheory.HeavyUserConsensus.budget ε H) ∧
              ∀ (v : α),
                (DPTheory.HeavyUserConsensus.activate ε H o fun x => v) =
                  MeasureTheory.Measure.dirac v
```

### `DPTheory.HeavyUserConsensus.replacement_path` (`theorem`, L731)

```lean
theorem DPTheory.HeavyUserConsensus.replacement_path :
∀ {α : Type} {n : ℕ} {ε : ℝ} [inst : MeasurableSpace α] {β : Type} {δ : ℝ} {m : Fin n → ℕ}
  {Q : DPTheory.HeavyUserConsensus.Reports m β → MeasureTheory.Measure α},
  DPTheory.ProbApproxDP Q DPTheory.HeavyUserConsensus.Replace ε δ →
    ε ≤ 1 →
      ∀ {Δ : ℝ},
        0 ≤ Δ →
          δ ≤ (Real.exp ε - 1) * Δ →
            ∀ (a b : DPTheory.HeavyUserConsensus.Reports m β) {A : Set α},
              MeasurableSet A →
                (Q a).real A ≤ 1 / 2 →
                  1 / 2 < (Q b).real A →
                    1 / 4 ≤ Real.exp (↑n * ε + 1) * ((Q a).real A + Δ) * (1 - (Q b).real A + Δ)
```

### `DPTheory.HeavyUserConsensus.consensus_lower` (`theorem`, L936)

```lean
theorem DPTheory.HeavyUserConsensus.consensus_lower :
∀ {n : ℕ} {ε H : ℝ} {V : Type} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  [inst_2 : MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [Nontrivial V] {m : Fin n → ℕ}
  {M :
    DPTheory.HeavyUserConsensus.Reports m (DPTheory.HeavyUserConsensus.UnitBall V) →
      MeasureTheory.Measure V}
  {a δ : ℝ},
  DPTheory.ProbApproxDP M DPTheory.HeavyUserConsensus.Replace ε δ →
    ε ≤ 1 →
      10 ≤ H →
        δ ≤ DPTheory.HeavyUserConsensus.budget ε H →
          ↑n * ε ≤ 2 * H - 10 →
            DPTheory.HeavyUserConsensus.Accurate M a →
              Real.exp (-DPTheory.HeavyUserConsensus.F (↑n * ε) H) *
                    DPTheory.HeavyUserConsensus.scale (Module.finrank ℝ V) (↑n * ε) H /
                  128 ≤
                a
```

### `DPTheory.HeavyUserConsensus.two_regime_lower` (`theorem`, L975)

```lean
theorem DPTheory.HeavyUserConsensus.two_regime_lower :
∀ {n : ℕ} {ε H : ℝ} {V : Type} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  [inst_2 : MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [Nontrivial V] {m : Fin n → ℕ}
  {M :
    DPTheory.HeavyUserConsensus.Reports m (DPTheory.HeavyUserConsensus.UnitBall V) →
      MeasureTheory.Measure V}
  {a δ : ℝ},
  2 ≤ Module.finrank ℝ V →
    DPTheory.ProbApproxDP M DPTheory.HeavyUserConsensus.Replace ε δ →
      ε ≤ 1 →
        10 ≤ H →
          δ ≤ DPTheory.HeavyUserConsensus.budget ε H →
            ↑n * ε ≤ 2 * H - 10 →
              DPTheory.HeavyUserConsensus.Accurate M a →
                DPTheory.HeavyUserConsensus.rate (Module.finrank ℝ V) (↑n * ε) H / 128 ≤ a
```

### `DPTheory.HeavyUserConsensus.multiradius_lower` (`theorem`, L1091)

```lean
theorem DPTheory.HeavyUserConsensus.multiradius_lower :
∀ {n : ℕ} {ε H : ℝ} {V : Type} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  [inst_2 : MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [Nontrivial V] {m : Fin n → ℕ}
  {M :
    DPTheory.HeavyUserConsensus.Reports m (DPTheory.HeavyUserConsensus.UnitBall V) →
      MeasureTheory.Measure V}
  {a δ : ℝ},
  Module.finrank ℝ V = 1 →
    DPTheory.ProbApproxDP M DPTheory.HeavyUserConsensus.Replace ε δ →
      ε ≤ 1 →
        δ ≤ DPTheory.HeavyUserConsensus.budget ε H →
          20 ≤ DPTheory.HeavyUserConsensus.L (↑n * ε) H →
            DPTheory.HeavyUserConsensus.Accurate M a →
              DPTheory.HeavyUserConsensus.rate 1 (↑n * ε) H / 4096 ≤ a
```

### `DPTheory.HeavyUserConsensus.one_dimensional_lower` (`theorem`, L1155)

```lean
theorem DPTheory.HeavyUserConsensus.one_dimensional_lower :
∀ {n : ℕ} {ε H : ℝ} {V : Type} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  [inst_2 : MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [Nontrivial V] {m : Fin n → ℕ}
  {M :
    DPTheory.HeavyUserConsensus.Reports m (DPTheory.HeavyUserConsensus.UnitBall V) →
      MeasureTheory.Measure V}
  {a δ : ℝ},
  Module.finrank ℝ V = 1 →
    DPTheory.ProbApproxDP M DPTheory.HeavyUserConsensus.Replace ε δ →
      ε ≤ 1 →
        10 ≤ H →
          δ ≤ DPTheory.HeavyUserConsensus.budget ε H →
            ↑n * ε ≤ 2 * H - 10 →
              DPTheory.HeavyUserConsensus.Accurate M a →
                DPTheory.HeavyUserConsensus.rate 1 (↑n * ε) H / 4096 ≤ a
```

### `DPTheory.HeavyUserConsensus.profile_private` (`theorem`, L1188)

```lean
theorem DPTheory.HeavyUserConsensus.profile_private :
∀ {n : ℕ} {ε H : ℝ} {V : Type} [inst : NormedAddCommGroup V] [inst_1 : MeasurableSpace V]
  {m : Fin n → ℕ},
  0 ≤ ε →
    ε ≤ 1 →
      10 ≤ H →
        ∀ (hm : ∀ (i : Fin n), 0 < m i),
          DPTheory.ProbApproxDP (DPTheory.HeavyUserConsensus.profileLaw ε H hm)
            DPTheory.HeavyUserConsensus.Replace ε (DPTheory.HeavyUserConsensus.budget ε H)
```

### `DPTheory.HeavyUserConsensus.profile_exact` (`theorem`, L1210)

```lean
theorem DPTheory.HeavyUserConsensus.profile_exact :
∀ {n : ℕ} {ε H : ℝ} {V : Type} [inst : NormedAddCommGroup V] [inst_1 : MeasurableSpace V]
  [BorelSpace V] {m : Fin n → ℕ},
  0 ≤ ε →
    ε ≤ 1 →
      10 ≤ H →
        2 * H + 31 ≤ ↑n * ε →
          ∀ (hm : ∀ (i : Fin n), 0 < m i),
            DPTheory.ProbApproxDP (DPTheory.HeavyUserConsensus.profileLaw ε H hm)
                DPTheory.HeavyUserConsensus.Replace ε (DPTheory.HeavyUserConsensus.budget ε H) ∧
              DPTheory.HeavyUserConsensus.Accurate (DPTheory.HeavyUserConsensus.profileLaw ε H hm) 0
```

### `DPTheory.HeavyUserConsensus.minimax_le` (`theorem`, L1503)

```lean
theorem DPTheory.HeavyUserConsensus.minimax_le :
∀ {n : ℕ} {ε : ℝ} {V : Type} [inst : NormedAddCommGroup V] [inst_1 : MeasurableSpace V]
  {m : Fin n → ℕ} {δ a : ℝ},
  a ∈ DPTheory.HeavyUserConsensus.attainable V m ε δ →
    DPTheory.HeavyUserConsensus.minimax V m ε δ ≤ a
```

### `DPTheory.HeavyUserConsensus.minimax_exact` (`theorem`, L1506)

```lean
theorem DPTheory.HeavyUserConsensus.minimax_exact :
∀ {n : ℕ} {ε H : ℝ} {V : Type} [inst : NormedAddCommGroup V] [inst_1 : MeasurableSpace V]
  [BorelSpace V] {m : Fin n → ℕ} [MeasurableEq V],
  0 ≤ ε →
    ε ≤ 1 →
      10 ≤ H →
        2 * H + 31 ≤ ↑n * ε →
          (∀ (i : Fin n), 0 < m i) →
            DPTheory.HeavyUserConsensus.minimax V m ε (DPTheory.HeavyUserConsensus.budget ε H) = 0
```

### `DPTheory.HeavyUserConsensus.minimax_lower` (`theorem`, L1515)

```lean
theorem DPTheory.HeavyUserConsensus.minimax_lower :
∀ {n : ℕ} {ε H : ℝ} {V : Type} [inst : NormedAddCommGroup V] [inst_1 : MeasurableSpace V]
  [BorelSpace V] {m : Fin n → ℕ} {δ : ℝ} [inst_3 : NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [Nontrivial V],
  0 ≤ ε →
    ε ≤ 1 →
      10 ≤ H →
        0 ≤ δ →
          δ ≤ DPTheory.HeavyUserConsensus.budget ε H →
            ↑n * ε ≤ 2 * H - 10 →
              DPTheory.HeavyUserConsensus.rate (Module.finrank ℝ V) (↑n * ε) H / 4096 ≤
                DPTheory.HeavyUserConsensus.minimax V m ε δ
```

### `DPTheory.HeavyUserConsensus.minimax_short_upper` (`theorem`, L1529)

```lean
theorem DPTheory.HeavyUserConsensus.minimax_short_upper :
∀ {n : ℕ} {ε H : ℝ} {V : Type} [inst : NormedAddCommGroup V] [inst_1 : MeasurableSpace V]
  [BorelSpace V] {m : Fin n → ℕ} [inst_3 : NormedSpace ℝ V] [FiniteDimensional ℝ V],
  0 ≤ ε →
    ε ≤ 1 →
      10 ≤ H →
        (∀ (i : Fin n), 0 < m i) →
          ↑n * ε ≤ 2 * H →
            DPTheory.HeavyUserConsensus.L (↑n * ε) H ≤ 10 * ↑(Module.finrank ℝ V) →
              DPTheory.HeavyUserConsensus.minimax V m ε (DPTheory.HeavyUserConsensus.budget ε H) ≤
                Real.exp 33 * DPTheory.HeavyUserConsensus.rate (Module.finrank ℝ V) (↑n * ε) H
```

### `DPTheory.HeavyUserConsensus.robust_pure_upper` (`theorem`, L1784)

```lean
theorem DPTheory.HeavyUserConsensus.robust_pure_upper :
∀ {n : ℕ} {ε : ℝ} {V : Type} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [inst_3 : MeasurableSpace V] [BorelSpace V] {r : ℝ} [Nontrivial V],
  0 ≤ ε →
    0 ≤ r →
      ∃ M,
        Measurable M ∧
          DPTheory.ProbPureDP M DPTheory.HeavyUserConsensus.Replace ε ∧
            DPTheory.HeavyUserConsensus.Robust M r
              (2 * r + 6 * Real.exp (-(↑n * ε) / (2 * (↑(Module.finrank ℝ V) + 1))))
```

### `DPTheory.HeavyUserConsensus.robust_radius_upper` (`theorem`, L1823)

```lean
theorem DPTheory.HeavyUserConsensus.robust_radius_upper :
∀ {n : ℕ} {ε : ℝ} {V : Type} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [inst_3 : MeasurableSpace V] [BorelSpace V] {r : ℝ} [Nontrivial V],
  0 ≤ ε →
    Real.exp (-(↑n * ε) / (2 * (↑(Module.finrank ℝ V) + 1))) ≤ r →
      ∃ M,
        Measurable M ∧
          DPTheory.ProbPureDP M DPTheory.HeavyUserConsensus.Replace ε ∧
            DPTheory.HeavyUserConsensus.Robust M r (8 * r)
```

### `DPTheory.HeavyUserConsensus.quantized_pure` (`theorem`, L1929)

```lean
theorem DPTheory.HeavyUserConsensus.quantized_pure :
∀ {n : ℕ} {ε H : ℝ} {V : Type} [inst : NormedAddCommGroup V] [inst_1 : MeasurableSpace V]
  [BorelSpace V] {U : Finset V} {γ : ℝ} {m : Fin n → ℕ},
  0 ≤ ε →
    ε ≤ 1 →
      10 ≤ H →
        ↑n * ε ≤ 2 * H →
          0 < n →
            (∀ (i : Fin n), 0 < m i) →
              (∀ c ∈ U, ‖c‖ ≤ 1) →
                (∀ (w : V), ‖w‖ ≤ 1 → ∃ c ∈ U, ‖w - c‖ ≤ γ) →
                  ∃ M,
                    Measurable M ∧
                      DPTheory.ProbPureDP M DPTheory.HeavyUserConsensus.Replace ε ∧
                        DPTheory.HeavyUserConsensus.Accurate M
                          (γ + 2 * Real.exp (13 + H - ↑n * ε) + Real.exp (-H) * (↑U.card * 2))
```

### `DPTheory.HeavyUserConsensus.pure_consensus_upper` (`theorem`, L1984)

```lean
theorem DPTheory.HeavyUserConsensus.pure_consensus_upper :
∀ {n : ℕ} {ε : ℝ} {V : Type} [inst : NormedAddCommGroup V] [inst_1 : MeasurableSpace V]
  [BorelSpace V] {m : Fin n → ℕ} [inst_3 : NormedSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V],
  0 ≤ ε →
    ε ≤ 1 →
      (∀ (i : Fin n), 0 < m i) →
        ∃ M,
          Measurable M ∧
            DPTheory.ProbPureDP M DPTheory.HeavyUserConsensus.Replace ε ∧
              DPTheory.HeavyUserConsensus.Accurate M
                (Real.exp (16 - ↑n * ε / (↑(Module.finrank ℝ V) + 2)))
```

### `DPTheory.HeavyUserConsensus.long_first_regime_upper` (`theorem`, L2028)

```lean
theorem DPTheory.HeavyUserConsensus.long_first_regime_upper :
∀ {n : ℕ} {ε H : ℝ} {V : Type} [inst : NormedAddCommGroup V] [inst_1 : MeasurableSpace V]
  [BorelSpace V] {m : Fin n → ℕ} [inst_3 : NormedSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V],
  0 ≤ ε →
    ε ≤ 1 →
      (∀ (i : Fin n), 0 < m i) →
        ↑n * ε ≤ H →
          2 ≤ Module.finrank ℝ V →
            ↑n * ε ≤ (↑(Module.finrank ℝ V) + 1) * (↑(Module.finrank ℝ V) + 2) →
              ∃ M,
                Measurable M ∧
                  DPTheory.ProbPureDP M DPTheory.HeavyUserConsensus.Replace ε ∧
                    DPTheory.HeavyUserConsensus.Accurate M
                      (Real.exp 17 *
                        DPTheory.HeavyUserConsensus.rate (Module.finrank ℝ V) (↑n * ε) H)
```

### `DPTheory.HeavyUserConsensus.anchor_parallel` (`theorem`, L2096)

```lean
theorem DPTheory.HeavyUserConsensus.anchor_parallel :
∀ {α : Type} {ε : ℝ} [inst : MeasurableSpace α] {X Y Z : Type} [inst_1 : MeasurableSpace Z] {δ : ℝ}
  {R : X → X → Prop} {S : Y → Y → Prop} {A : X → MeasureTheory.Measure α}
  {B : Y → α → MeasureTheory.Measure Z},
  0 ≤ δ →
    DPTheory.ProbPureDP A R ε →
      (∀ (y : Y), Measurable (B y)) →
        (∀ (a : α), DPTheory.ProbApproxDP (fun y => B y a) S ε δ) →
          DPTheory.ProbApproxDP (fun p => (A p.1).bind (B p.2))
            (fun p q => R p.1 q.1 ∧ p.2 = q.2 ∨ p.1 = q.1 ∧ S p.2 q.2) ε δ
```

### `DPTheory.HeavyUserConsensus.anchored_private` (`theorem`, L2244)

```lean
theorem DPTheory.HeavyUserConsensus.anchored_private :
∀ {n : ℕ} {ε H : ℝ} {d : ℕ} {m : Fin n → ℕ} {w : Fin n → ℝ} {a : ℝ} {k : ℕ},
  0 < a →
    (∀ (i : Fin n), |w i| ≤ a) →
      ∀ (hd : 0 < d) (he : 0 < ε),
        ε ≤ 1 →
          10 ≤ H →
            DPTheory.ProbApproxDP (DPTheory.HeavyUserConsensus.anchoredLaw w a hd he H)
              (fun p q =>
                DPTheory.HeavyUserConsensus.Replace p.1 q.1 ∧ p.2 = q.2 ∨
                  p.1 = q.1 ∧ DPTheory.HeavyUserConsensus.Replace p.2 q.2)
              ε (DPTheory.HeavyUserConsensus.budget ε H)
```

### `DPTheory.HeavyUserConsensus.full_prefix_lower` (`theorem`, L2297)

```lean
theorem DPTheory.HeavyUserConsensus.full_prefix_lower :
∀ {n : ℕ} {ε H : ℝ} {V : Type} [inst : NormedAddCommGroup V] [inst_1 : MeasurableSpace V]
  [BorelSpace V] {m : Fin n → ℕ} {a δ : ℝ} [inst_3 : NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [Nontrivial V]
  {M :
    DPTheory.HeavyUserConsensus.Reports m (DPTheory.HeavyUserConsensus.UnitBall V) →
      MeasureTheory.Measure V},
  Measurable M →
    DPTheory.ProbApproxDP M DPTheory.HeavyUserConsensus.Replace ε δ →
      ε ≤ 1 →
        10 ≤ H →
          δ ≤ DPTheory.HeavyUserConsensus.budget ε H →
            ↑n * ε ≤ 2 * H - 10 →
              DPTheory.HeavyUserConsensus.StatAccurate M a →
                DPTheory.HeavyUserConsensus.rate (Module.finrank ℝ V) (↑n * ε) H / 4096 ≤ a
```

## 3. Compiled Non-Vacuity Witnesses (6)

### `DPTheory.HeavyUserConsensus.first_witness` (`theorem`, L1281)

```lean
theorem DPTheory.HeavyUserConsensus.first_witness :
DPTheory.ProbApproxDP
    (DPTheory.HeavyUserConsensus.profileLaw 1 21 DPTheory.HeavyUserConsensus.first_witness._proof_2)
    DPTheory.HeavyUserConsensus.Replace 1 (DPTheory.HeavyUserConsensus.budget 1 21) ∧
  DPTheory.HeavyUserConsensus.Accurate
      (DPTheory.HeavyUserConsensus.profileLaw 1 21
        DPTheory.HeavyUserConsensus.first_witness._proof_2)
      (2047 / 2048) ∧
    DPTheory.HeavyUserConsensus.rate 2 20 21 = Real.exp (-20 / 3) ∧ 2047 / 2048 < 1
```

### `DPTheory.HeavyUserConsensus.second_witness` (`theorem`, L1305)

```lean
theorem DPTheory.HeavyUserConsensus.second_witness :
DPTheory.ProbApproxDP (DPTheory.HeavyUserConsensus.profileLaw 1 35 ⋯)
    DPTheory.HeavyUserConsensus.Replace 1 (DPTheory.HeavyUserConsensus.budget 1 35) ∧
  DPTheory.HeavyUserConsensus.Accurate (DPTheory.HeavyUserConsensus.profileLaw 1 35 ⋯)
      (Real.exp (-12)) ∧
    DPTheory.HeavyUserConsensus.rate 2 60 35 = Real.exp (-85 / 3) ∧ Real.exp (-12) < 1
```

### `DPTheory.HeavyUserConsensus.pure_witness` (`theorem`, L1381)

```lean
theorem DPTheory.HeavyUserConsensus.pure_witness :
∃ M,
  DPTheory.ProbPureDP M DPTheory.HeavyUserConsensus.Replace 1 ∧
    DPTheory.HeavyUserConsensus.Accurate M (5 / 6) ∧ 5 / 6 < 1
```

### `DPTheory.HeavyUserConsensus.long_pure_witness` (`theorem`, L2874)

```lean
theorem DPTheory.HeavyUserConsensus.long_pure_witness :
10 * 32 < DPTheory.HeavyUserConsensus.L 1024 1024 ∧
  Real.exp 17 * DPTheory.HeavyUserConsensus.rate 32 1024 1024 < 1 ∧
    ∃ M,
      Measurable M ∧
        DPTheory.ProbPureDP M DPTheory.HeavyUserConsensus.Replace 1 ∧
          DPTheory.HeavyUserConsensus.Accurate M
            (Real.exp 17 * DPTheory.HeavyUserConsensus.rate 32 1024 1024)
```

### `DPTheory.HeavyUserConsensus.positive_radius_witness` (`theorem`, L2886)

```lean
theorem DPTheory.HeavyUserConsensus.positive_radius_witness :
∃ M,
  Measurable M ∧
    DPTheory.ProbPureDP M DPTheory.HeavyUserConsensus.Replace 1 ∧
      DPTheory.ProbApproxDP M DPTheory.HeavyUserConsensus.Replace 1
          (DPTheory.HeavyUserConsensus.budget 1 10) ∧
        DPTheory.HeavyUserConsensus.Robust M (1 / 100) (8 / 100) ∧ 8 / 100 < 1
```

### `DPTheory.HeavyUserConsensus.two_tier_limit_witness` (`theorem`, L2897)

```lean
theorem DPTheory.HeavyUserConsensus.two_tier_limit_witness :
∃ c,
  Filter.Tendsto
      (fun k => DPTheory.HeavyUserConsensus.statRisk ℝ (fun i => if i = 0 then k + 1 else 1) 1 0)
      Filter.atTop (nhds c) ∧
    0 < c ∧ c ≤ 5 / 6 ∧ 5 / 6 < 1
```

## 4. Negative-Control / Anti-Gaming Theorems (3)

### `DPTheory.HeavyUserConsensus.zero_rejected` (`theorem`, L1319)

```lean
theorem DPTheory.HeavyUserConsensus.zero_rejected :
∀ {α : Type} {ε : ℝ} [inst : MeasurableSpace α] {β : Type} (x : β) (R : β → β → Prop) (δ : ℝ),
  ¬DPTheory.ProbApproxDP (fun x => 0) R ε δ
```

### `DPTheory.HeavyUserConsensus.deterministic_rejected` (`theorem`, L1325)

```lean
theorem DPTheory.HeavyUserConsensus.deterministic_rejected :
∀ {α : Type} {ε : ℝ} [inst : MeasurableSpace α] {β : Type} [MeasurableSingletonClass α]
  {R : β → β → Prop} {f : β → α} {x y : β},
  R x y →
    f x ≠ f y →
      ∀ {δ : ℝ}, δ < 1 → ¬DPTheory.ProbApproxDP (fun z => MeasureTheory.Measure.dirac (f z)) R ε δ
```

### `DPTheory.HeavyUserConsensus.independent_rejected` (`theorem`, L1333)

```lean
theorem DPTheory.HeavyUserConsensus.independent_rejected :
∀ {n : ℕ} {V : Type} [inst : NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V]
  [inst_3 : MeasurableSpace V] {m : Fin n → ℕ} (μ : MeasureTheory.Measure V)
  [MeasureTheory.IsProbabilityMeasure μ] {a : ℝ},
  a < 1 → ¬DPTheory.HeavyUserConsensus.Accurate (fun x => μ) a
```

## 5. Index of Remaining Public Declarations (117)

| Line | Kind | Declaration |
|---:|---|---|
| L103 | `theorem` | `DPTheory.HeavyUserConsensus.Replace.symm` |
| L112 | `theorem` | `DPTheory.HeavyUserConsensus.layer_nonneg` |
| L117 | `theorem` | `DPTheory.HeavyUserConsensus.layer_mass` |
| L130 | `theorem` | `DPTheory.HeavyUserConsensus.layer_step` |
| L153 | `theorem` | `DPTheory.HeavyUserConsensus.score_nonneg` |
| L158 | `theorem` | `DPTheory.HeavyUserConsensus.score_step` |
| L180 | `theorem` | `DPTheory.HeavyUserConsensus.score_close` |
| L186 | `theorem` | `DPTheory.HeavyUserConsensus.score_sum` |
| L196 | `theorem` | `DPTheory.HeavyUserConsensus.mass_bounds` |
| L209 | `def` | `DPTheory.HeavyUserConsensus.atom` |
| L211 | `theorem` | `DPTheory.HeavyUserConsensus.tail_bounds` |
| L214 | `theorem` | `DPTheory.HeavyUserConsensus.fine_bounds` |
| L220 | `theorem` | `DPTheory.HeavyUserConsensus.fine_off` |
| L225 | `theorem` | `DPTheory.HeavyUserConsensus.small_exp` |
| L234 | `theorem` | `DPTheory.HeavyUserConsensus.tail_step` |
| L249 | `theorem` | `DPTheory.HeavyUserConsensus.ramp_step` |
| L265 | `theorem` | `DPTheory.HeavyUserConsensus.fine_step` |
| L285 | `theorem` | `DPTheory.HeavyUserConsensus.ramp_large` |
| L295 | `theorem` | `DPTheory.HeavyUserConsensus.atom_step` |
| L354 | `theorem` | `DPTheory.HeavyUserConsensus.threshold_bounds` |
| L359 | `theorem` | `DPTheory.HeavyUserConsensus.total_bounds` |
| L363 | `theorem` | `DPTheory.HeavyUserConsensus.gain_nonneg` |
| L366 | `theorem` | `DPTheory.HeavyUserConsensus.gain_zero` |
| L369 | `theorem` | `DPTheory.HeavyUserConsensus.missing` |
| L373 | `theorem` | `DPTheory.HeavyUserConsensus.layer_missing` |
| L378 | `theorem` | `DPTheory.HeavyUserConsensus.weight_missing` |
| L387 | `theorem` | `DPTheory.HeavyUserConsensus.single_increment` |
| L394 | `theorem` | `DPTheory.HeavyUserConsensus.mass_step` |
| L411 | `theorem` | `DPTheory.HeavyUserConsensus.clock_close` |
| L416 | `theorem` | `DPTheory.HeavyUserConsensus.clock_unique` |
| L424 | `theorem` | `DPTheory.HeavyUserConsensus.rest_eq` |
| L440 | `theorem` | `DPTheory.HeavyUserConsensus.rest_nonneg` |
| L450 | `theorem` | `DPTheory.HeavyUserConsensus.rest_step` |
| L470 | `theorem` | `DPTheory.HeavyUserConsensus.weight_step` |
| L515 | `theorem` | `DPTheory.HeavyUserConsensus.weight_nonneg` |
| L520 | `theorem` | `DPTheory.HeavyUserConsensus.activate_apply` |
| L542 | `theorem` | `DPTheory.HeavyUserConsensus.activate_probability` |
| L550 | `theorem` | `DPTheory.HeavyUserConsensus.activate_private` |
| L582 | `theorem` | `DPTheory.HeavyUserConsensus.unanimous_law` |
| L590 | `theorem` | `DPTheory.HeavyUserConsensus.unanimous_rest` |
| L597 | `theorem` | `DPTheory.HeavyUserConsensus.unanimous_error` |
| L607 | `theorem` | `DPTheory.HeavyUserConsensus.ramp_full` |
| L614 | `theorem` | `DPTheory.HeavyUserConsensus.atom_tail` |
| L622 | `theorem` | `DPTheory.HeavyUserConsensus.fine_only_bound` |
| L643 | `theorem` | `DPTheory.HeavyUserConsensus.exact_rest` |
| L678 | `theorem` | `DPTheory.HeavyUserConsensus.event_step` |
| L687 | `theorem` | `DPTheory.HeavyUserConsensus.path_product` |
| L722 | `def` | `DPTheory.HeavyUserConsensus.splice` |
| L725 | `theorem` | `DPTheory.HeavyUserConsensus.splice_adj` |
| L759 | `theorem` | `DPTheory.HeavyUserConsensus.average_ball` |
| L812 | `theorem` | `DPTheory.HeavyUserConsensus.multi_ball` |
| L846 | `theorem` | `DPTheory.HeavyUserConsensus.small_ball` |
| L863 | `theorem` | `DPTheory.HeavyUserConsensus.regime_one` |
| L871 | `theorem` | `DPTheory.HeavyUserConsensus.regime_two` |
| L880 | `theorem` | `DPTheory.HeavyUserConsensus.scale_identity` |
| L888 | `theorem` | `DPTheory.HeavyUserConsensus.path_risk` |
| L922 | `theorem` | `DPTheory.HeavyUserConsensus.error_tail` |
| L985 | `def` | `DPTheory.HeavyUserConsensus.radius` |
| L987 | `theorem` | `DPTheory.HeavyUserConsensus.radius_pos` |
| L988 | `theorem` | `DPTheory.HeavyUserConsensus.radius_le` |
| L990 | `theorem` | `DPTheory.HeavyUserConsensus.geometric_tail` |
| L1012 | `theorem` | `DPTheory.HeavyUserConsensus.multi_tail` |
| L1032 | `theorem` | `DPTheory.HeavyUserConsensus.radius_cost` |
| L1057 | `theorem` | `DPTheory.HeavyUserConsensus.sqrt_scales` |
| L1077 | `theorem` | `DPTheory.HeavyUserConsensus.path_unscale` |
| L1182 | `theorem` | `DPTheory.HeavyUserConsensus.firstReport_adj` |
| L1195 | `theorem` | `DPTheory.HeavyUserConsensus.profile_utility` |
| L1219 | `theorem` | `DPTheory.HeavyUserConsensus.rest_le_one` |
| L1224 | `theorem` | `DPTheory.HeavyUserConsensus.short_upper` |
| L1256 | `theorem` | `DPTheory.HeavyUserConsensus.transition_window` |
| L1362 | `theorem` | `DPTheory.HeavyUserConsensus.signLaw_probability` |
| L1367 | `theorem` | `DPTheory.HeavyUserConsensus.signLaw_pure` |
| L1404 | `theorem` | `DPTheory.HeavyUserConsensus.support_measurable` |
| L1428 | `theorem` | `DPTheory.HeavyUserConsensus.score_measurable` |
| L1437 | `theorem` | `DPTheory.HeavyUserConsensus.activate_measurable` |
| L1473 | `theorem` | `DPTheory.HeavyUserConsensus.profile_measurable` |
| L1488 | `theorem` | `DPTheory.HeavyUserConsensus.attainable_nonneg` |
| L1492 | `theorem` | `DPTheory.HeavyUserConsensus.constant_upper` |
| L1550 | `theorem` | `DPTheory.HeavyUserConsensus.bounded_net` |
| L1679 | `theorem` | `DPTheory.HeavyUserConsensus.net_private` |
| L1694 | `theorem` | `DPTheory.HeavyUserConsensus.net_measurable` |
| L1716 | `theorem` | `DPTheory.HeavyUserConsensus.net_robust` |
| L1769 | `theorem` | `DPTheory.HeavyUserConsensus.exponential_cover` |
| L1841 | `theorem` | `DPTheory.HeavyUserConsensus.blanket_probability` |
| L1851 | `theorem` | `DPTheory.HeavyUserConsensus.blanket_pure` |
| L1879 | `theorem` | `DPTheory.HeavyUserConsensus.blanket_measurable` |
| L1885 | `theorem` | `DPTheory.HeavyUserConsensus.blanket_loss` |
| L1908 | `theorem` | `DPTheory.HeavyUserConsensus.measurable_rounding` |
| L2045 | `def` | `DPTheory.HeavyUserConsensus.seedWeight` |
| L2049 | `theorem` | `DPTheory.HeavyUserConsensus.seedWeight_bounds` |
| L2056 | `theorem` | `DPTheory.HeavyUserConsensus.affine_sampler` |
| L2135 | `theorem` | `DPTheory.HeavyUserConsensus.rowCoord_bound` |
| L2145 | `theorem` | `DPTheory.HeavyUserConsensus.weighted_sensitivity` |
| L2166 | `theorem` | `DPTheory.HeavyUserConsensus.weighted_anchor_private` |
| L2199 | `theorem` | `DPTheory.HeavyUserConsensus.ordinary_anchor_private` |
| L2204 | `theorem` | `DPTheory.HeavyUserConsensus.weighted_anchor_tail` |
| L2272 | `theorem` | `DPTheory.HeavyUserConsensus.pi_point` |
| L2289 | `theorem` | `DPTheory.HeavyUserConsensus.iid_point` |
| L2315 | `theorem` | `DPTheory.HeavyUserConsensus.independent_mgf` |
| L2332 | `theorem` | `DPTheory.HeavyUserConsensus.row_mgf` |
| L2358 | `theorem` | `DPTheory.HeavyUserConsensus.weighted_sample_mgf` |
| L2381 | `theorem` | `DPTheory.HeavyUserConsensus.anchor_measurable` |
| L2393 | `theorem` | `DPTheory.HeavyUserConsensus.weighted_population_tail` |
| L2458 | `def` | `DPTheory.HeavyUserConsensus.momentConstant` |
| L2460 | `theorem` | `DPTheory.HeavyUserConsensus.moments_of_tail` |
| L2507 | `theorem` | `DPTheory.HeavyUserConsensus.weighted_anchor_moments` |
| L2568 | `theorem` | `DPTheory.HeavyUserConsensus.weighted_norm_moments` |
| L2630 | `theorem` | `DPTheory.HeavyUserConsensus.ordinary_norm_moments` |
| L2660 | `theorem` | `DPTheory.HeavyUserConsensus.sign_expected` |
| L2673 | `theorem` | `DPTheory.HeavyUserConsensus.sign_statistical_upper` |
| L2746 | `theorem` | `DPTheory.HeavyUserConsensus.discard_row` |
| L2761 | `theorem` | `DPTheory.HeavyUserConsensus.statistical_discard` |
| L2780 | `theorem` | `DPTheory.HeavyUserConsensus.stat_constant` |
| L2794 | `theorem` | `DPTheory.HeavyUserConsensus.statistical_lower` |
| L2801 | `theorem` | `DPTheory.HeavyUserConsensus.multiplicity_limit` |
| L2819 | `theorem` | `DPTheory.HeavyUserConsensus.rate_prefix_comparison` |
| L2856 | `theorem` | `DPTheory.HeavyUserConsensus.small_tail_prefix_lower` |
