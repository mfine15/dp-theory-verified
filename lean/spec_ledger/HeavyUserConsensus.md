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
| Headline Transitive Local Defs Included | 49 / 49 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 6 |
| Negative-Control / Anti-Gaming Theorems | 3 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (53)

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

### `DPTheory.HeavyUserConsensus.atom` (`def`, L209)

```lean
def DPTheory.HeavyUserConsensus.atom :
ℝ → ℝ → ℝ → ℝ
:=
fun h z x => 1 - z - DPTheory.HeavyUserConsensus.fine h z x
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

### `DPTheory.HeavyUserConsensus.splice` (`def`, L722)

```lean
def DPTheory.HeavyUserConsensus.splice :
{n : ℕ} →
  {β : Type} →
    {m : Fin n → ℕ} →
      DPTheory.HeavyUserConsensus.Reports m β →
        DPTheory.HeavyUserConsensus.Reports m β → ℕ → DPTheory.HeavyUserConsensus.Reports m β
:=
fun {n} {β} {m} a b k i => if ↑i < k then b i else a i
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

### `DPTheory.HeavyUserConsensus.radius` (`def`, L985)

```lean
def DPTheory.HeavyUserConsensus.radius :
ℕ → ℝ
:=
fun i => Real.exp (-↑i)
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

### `DPTheory.HeavyUserConsensus.seedWeight` (`def`, L2045)

```lean
def DPTheory.HeavyUserConsensus.seedWeight :
ℝ → ℝ → ℝ → ℝ
:=
fun Q p q => Q * p / q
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

### `DPTheory.HeavyUserConsensus.momentConstant` (`def`, L2458)

```lean
def DPTheory.HeavyUserConsensus.momentConstant :
ℕ → ℝ
:=
fun p => ∑' (k : ℕ), 3 * Real.exp 3 * (↑k ^ p * Real.exp (-1 * ↑k))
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

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (132)

### `DPTheory.HeavyUserConsensus.Replace.symm` (`theorem`, L103)

```lean
theorem DPTheory.HeavyUserConsensus.Replace.symm :
∀ {ι : Type} {β : ι → Type} {D D' : (i : ι) → β i},
  DPTheory.HeavyUserConsensus.Replace D D' → DPTheory.HeavyUserConsensus.Replace D' D
```

### `DPTheory.HeavyUserConsensus.layer_nonneg` (`theorem`, L112)

```lean
theorem DPTheory.HeavyUserConsensus.layer_nonneg :
∀ {h s : ℝ}, 0 ≤ h → 0 ≤ s → 0 ≤ DPTheory.HeavyUserConsensus.layer h s
```

### `DPTheory.HeavyUserConsensus.layer_mass` (`theorem`, L117)

```lean
theorem DPTheory.HeavyUserConsensus.layer_mass :
∀ {h s : ℝ}, 0 < h → 0 ≤ s → DPTheory.HeavyUserConsensus.layer h s ≤ s / h / 256
```

### `DPTheory.HeavyUserConsensus.layer_step` (`theorem`, L130)

```lean
theorem DPTheory.HeavyUserConsensus.layer_step :
∀ {ε h s t : ℝ},
  0 ≤ ε →
    s ≤ t + ε →
      DPTheory.HeavyUserConsensus.layer h s ≤
          Real.exp ε * DPTheory.HeavyUserConsensus.layer h t +
            DPTheory.HeavyUserConsensus.budget ε h / 256 ∧
        DPTheory.HeavyUserConsensus.layer h s ≤
          DPTheory.HeavyUserConsensus.layer h t + (Real.exp ε - 1) / 256
```

### `DPTheory.HeavyUserConsensus.score_nonneg` (`theorem`, L153)

```lean
theorem DPTheory.HeavyUserConsensus.score_nonneg :
∀ {α : Type} {n : ℕ} {ε : ℝ},
  0 ≤ ε → ∀ (D : Fin n → α) (v : α), 0 ≤ DPTheory.HeavyUserConsensus.score ε D v
```

### `DPTheory.HeavyUserConsensus.score_step` (`theorem`, L158)

```lean
theorem DPTheory.HeavyUserConsensus.score_step :
∀ {α : Type} {n : ℕ} {ε : ℝ} {D D' : Fin n → α},
  0 ≤ ε →
    ∀ {i : Fin n},
      (∀ (j : Fin n), j ≠ i → D j = D' j) →
        ∀ (v : α),
          DPTheory.HeavyUserConsensus.score ε D v ≤
            DPTheory.HeavyUserConsensus.score ε D' v + if v = D i then ε else 0
```

### `DPTheory.HeavyUserConsensus.score_close` (`theorem`, L180)

```lean
theorem DPTheory.HeavyUserConsensus.score_close :
∀ {α : Type} {n : ℕ} {ε : ℝ} {D D' : Fin n → α},
  0 ≤ ε →
    DPTheory.HeavyUserConsensus.Replace D D' →
      ∀ (v : α),
        DPTheory.HeavyUserConsensus.score ε D v ≤ DPTheory.HeavyUserConsensus.score ε D' v + ε
```

### `DPTheory.HeavyUserConsensus.score_sum` (`theorem`, L186)

```lean
theorem DPTheory.HeavyUserConsensus.score_sum :
∀ {α : Type} {n : ℕ} {ε : ℝ},
  0 ≤ ε →
    ∀ (D : Fin n → α) (S : Finset α), ∑ v ∈ S, DPTheory.HeavyUserConsensus.score ε D v ≤ ↑n * ε
```

### `DPTheory.HeavyUserConsensus.mass_bounds` (`theorem`, L196)

```lean
theorem DPTheory.HeavyUserConsensus.mass_bounds :
∀ {α : Type} {n : ℕ} {ε h : ℝ},
  0 ≤ ε →
    0 < h →
      ↑n * ε ≤ 6 * h →
        ∀ (D : Fin n → α),
          0 ≤ DPTheory.HeavyUserConsensus.mass ε h D ∧
            DPTheory.HeavyUserConsensus.mass ε h D ≤ 1 / 32
```

### `DPTheory.HeavyUserConsensus.tail_bounds` (`theorem`, L211)

```lean
theorem DPTheory.HeavyUserConsensus.tail_bounds :
∀ (h x : ℝ), 0 ≤ DPTheory.HeavyUserConsensus.tail h x ∧ DPTheory.HeavyUserConsensus.tail h x ≤ 2 / 5
```

### `DPTheory.HeavyUserConsensus.fine_bounds` (`theorem`, L214)

```lean
theorem DPTheory.HeavyUserConsensus.fine_bounds :
∀ {z : ℝ},
  z ≤ 1 / 32 →
    ∀ (h x : ℝ),
      0 ≤ DPTheory.HeavyUserConsensus.fine h z x ∧ 0 ≤ DPTheory.HeavyUserConsensus.atom h z x
```

### `DPTheory.HeavyUserConsensus.fine_off` (`theorem`, L220)

```lean
theorem DPTheory.HeavyUserConsensus.fine_off :
∀ {z x : ℝ}, z ≤ 1 / 32 → x ≤ 0 → ∀ (h : ℝ), DPTheory.HeavyUserConsensus.fine h z x = 0
```

### `DPTheory.HeavyUserConsensus.small_exp` (`theorem`, L225)

```lean
theorem DPTheory.HeavyUserConsensus.small_exp :
∀ {h : ℝ}, 10 ≤ h → Real.exp (-h) ≤ 1 / 100
```

### `DPTheory.HeavyUserConsensus.tail_step` (`theorem`, L234)

```lean
theorem DPTheory.HeavyUserConsensus.tail_step :
∀ {ε h x y : ℝ},
  0 ≤ ε →
    y ≤ x + ε →
      DPTheory.HeavyUserConsensus.tail h x ≤
        Real.exp ε * DPTheory.HeavyUserConsensus.tail h y +
          DPTheory.HeavyUserConsensus.budget ε h / 4
```

### `DPTheory.HeavyUserConsensus.ramp_step` (`theorem`, L249)

```lean
theorem DPTheory.HeavyUserConsensus.ramp_step :
∀ {ε x y : ℝ},
  0 ≤ ε →
    x ≤ y + ε →
      DPTheory.HeavyUserConsensus.ramp x ≤
        DPTheory.HeavyUserConsensus.ramp y +
          (Real.exp ε - 1) * (DPTheory.HeavyUserConsensus.ramp y + 1 / 256) / 2
```

### `DPTheory.HeavyUserConsensus.fine_step` (`theorem`, L265)

```lean
theorem DPTheory.HeavyUserConsensus.fine_step :
∀ {ε h x y z w : ℝ},
  10 ≤ h →
    0 ≤ ε →
      x ≤ y + ε →
        w ≤ 1 / 32 →
          w ≤ z + (Real.exp ε - 1) / 256 →
            DPTheory.HeavyUserConsensus.fine h z x ≤
              Real.exp ε * DPTheory.HeavyUserConsensus.fine h w y + (Real.exp ε - 1) / 512
```

### `DPTheory.HeavyUserConsensus.ramp_large` (`theorem`, L285)

```lean
theorem DPTheory.HeavyUserConsensus.ramp_large :
∀ {x : ℝ}, 11 ≤ x → 3 / 5 ≤ DPTheory.HeavyUserConsensus.ramp x
```

### `DPTheory.HeavyUserConsensus.atom_step` (`theorem`, L295)

```lean
theorem DPTheory.HeavyUserConsensus.atom_step :
∀ {ε h x y z w : ℝ},
  10 ≤ h →
    0 ≤ ε →
      ε ≤ 1 →
        y ≤ x + ε →
          0 ≤ z →
            w ≤ z + (Real.exp ε - 1) / 256 →
              DPTheory.HeavyUserConsensus.atom h z x ≤
                Real.exp ε * DPTheory.HeavyUserConsensus.atom h w y +
                  DPTheory.HeavyUserConsensus.budget ε h / 4
```

### `DPTheory.HeavyUserConsensus.threshold_bounds` (`theorem`, L354)

```lean
theorem DPTheory.HeavyUserConsensus.threshold_bounds :
∀ {H : ℝ} (ε : ℝ),
  10 ≤ H →
    ∀ (n : ℕ),
      10 ≤ DPTheory.HeavyUserConsensus.threshold ε H n ∧
        ↑n * ε ≤ 6 * DPTheory.HeavyUserConsensus.threshold ε H n
```

### `DPTheory.HeavyUserConsensus.total_bounds` (`theorem`, L359)

```lean
theorem DPTheory.HeavyUserConsensus.total_bounds :
∀ {α : Type} {n : ℕ} {ε H : ℝ},
  0 ≤ ε →
    10 ≤ H →
      ∀ (D : Fin n → α),
        0 ≤ DPTheory.HeavyUserConsensus.mass ε (DPTheory.HeavyUserConsensus.threshold ε H n) D ∧
          DPTheory.HeavyUserConsensus.mass ε (DPTheory.HeavyUserConsensus.threshold ε H n) D ≤
            1 / 32
```

### `DPTheory.HeavyUserConsensus.gain_nonneg` (`theorem`, L363)

```lean
theorem DPTheory.HeavyUserConsensus.gain_nonneg :
∀ {α : Type} {n : ℕ} {ε H : ℝ},
  0 ≤ ε → 10 ≤ H → ∀ (D : Fin n → α) (v : α), 0 ≤ DPTheory.HeavyUserConsensus.gain ε H D v
```

### `DPTheory.HeavyUserConsensus.gain_zero` (`theorem`, L366)

```lean
theorem DPTheory.HeavyUserConsensus.gain_zero :
∀ {α : Type} {n : ℕ} {ε H : ℝ} {D : Fin n → α},
  0 ≤ ε →
    10 ≤ H →
      ∀ {v : α},
        DPTheory.HeavyUserConsensus.clock ε H D v ≤ 0 → DPTheory.HeavyUserConsensus.gain ε H D v = 0
```

### `DPTheory.HeavyUserConsensus.missing` (`theorem`, L369)

```lean
theorem DPTheory.HeavyUserConsensus.missing :
∀ {α : Type} {n : ℕ} {D : Fin n → α} {v : α},
  v ∉ DPTheory.HeavyUserConsensus.support D → ∀ (ε : ℝ), DPTheory.HeavyUserConsensus.score ε D v = 0
```

### `DPTheory.HeavyUserConsensus.layer_missing` (`theorem`, L373)

```lean
theorem DPTheory.HeavyUserConsensus.layer_missing :
∀ {α : Type} {n : ℕ} {ε : ℝ} {D : Fin n → α} {v : α},
  v ∉ DPTheory.HeavyUserConsensus.support D →
    ∀ {h : ℝ},
      0 ≤ h → DPTheory.HeavyUserConsensus.layer h (DPTheory.HeavyUserConsensus.score ε D v) = 0
```

### `DPTheory.HeavyUserConsensus.weight_missing` (`theorem`, L378)

```lean
theorem DPTheory.HeavyUserConsensus.weight_missing :
∀ {α : Type} {n : ℕ} {ε H : ℝ} {D : Fin n → α},
  0 ≤ ε →
    10 ≤ H →
      ∀ {v : α},
        v ∉ DPTheory.HeavyUserConsensus.support D → DPTheory.HeavyUserConsensus.weight ε H D v = 0
```

### `DPTheory.HeavyUserConsensus.single_increment` (`theorem`, L387)

```lean
theorem DPTheory.HeavyUserConsensus.single_increment :
∀ {α : Type} {f g : α → ℝ} {a b : ℝ} (S : Finset α) (u : α),
  0 ≤ b → (∀ (v : α), f v ≤ a * g v + if v = u then b else 0) → ∑ v ∈ S, f v ≤ a * ∑ v ∈ S, g v + b
```

### `DPTheory.HeavyUserConsensus.mass_step` (`theorem`, L394)

```lean
theorem DPTheory.HeavyUserConsensus.mass_step :
∀ {α : Type} {n : ℕ} {ε : ℝ} {D D' : Fin n → α} {h : ℝ},
  0 ≤ ε →
    0 ≤ h →
      DPTheory.HeavyUserConsensus.Replace D D' →
        DPTheory.HeavyUserConsensus.mass ε h D ≤
          DPTheory.HeavyUserConsensus.mass ε h D' + (Real.exp ε - 1) / 256
```

### `DPTheory.HeavyUserConsensus.clock_close` (`theorem`, L411)

```lean
theorem DPTheory.HeavyUserConsensus.clock_close :
∀ {α : Type} {n : ℕ} {ε H : ℝ} {D D' : Fin n → α},
  0 ≤ ε →
    DPTheory.HeavyUserConsensus.Replace D D' →
      ∀ (v : α),
        DPTheory.HeavyUserConsensus.clock ε H D v ≤ DPTheory.HeavyUserConsensus.clock ε H D' v + ε
```

### `DPTheory.HeavyUserConsensus.clock_unique` (`theorem`, L416)

```lean
theorem DPTheory.HeavyUserConsensus.clock_unique :
∀ {α : Type} {n : ℕ} {ε H : ℝ} {D : Fin n → α},
  0 ≤ ε →
    ∀ {u v : α},
      0 < DPTheory.HeavyUserConsensus.clock ε H D u →
        -1 < DPTheory.HeavyUserConsensus.clock ε H D v → u = v
```

### `DPTheory.HeavyUserConsensus.rest_eq` (`theorem`, L424)

```lean
theorem DPTheory.HeavyUserConsensus.rest_eq :
∀ {α : Type} {n : ℕ} {ε H : ℝ} {D : Fin n → α},
  0 ≤ ε →
    10 ≤ H →
      ∀ (v : α),
        (∀ (u : α), 0 < DPTheory.HeavyUserConsensus.clock ε H D u → u = v) →
          DPTheory.HeavyUserConsensus.rest ε H D =
            DPTheory.HeavyUserConsensus.atom (DPTheory.HeavyUserConsensus.threshold ε H n)
              (DPTheory.HeavyUserConsensus.mass ε (DPTheory.HeavyUserConsensus.threshold ε H n) D)
              (DPTheory.HeavyUserConsensus.clock ε H D v)
```

### `DPTheory.HeavyUserConsensus.rest_nonneg` (`theorem`, L440)

```lean
theorem DPTheory.HeavyUserConsensus.rest_nonneg :
∀ {α : Type} {n : ℕ} {ε H : ℝ},
  0 ≤ ε → 10 ≤ H → ∀ (D : Fin n → α) (v₀ : α), 0 ≤ DPTheory.HeavyUserConsensus.rest ε H D
```

### `DPTheory.HeavyUserConsensus.rest_step` (`theorem`, L450)

```lean
theorem DPTheory.HeavyUserConsensus.rest_step :
∀ {α : Type} {n : ℕ} {ε H : ℝ} {D D' : Fin n → α},
  0 ≤ ε →
    ε ≤ 1 →
      10 ≤ H →
        DPTheory.HeavyUserConsensus.Replace D D' →
          DPTheory.HeavyUserConsensus.rest ε H D ≤
            Real.exp ε * DPTheory.HeavyUserConsensus.rest ε H D' +
              DPTheory.HeavyUserConsensus.budget ε (DPTheory.HeavyUserConsensus.threshold ε H n) / 4
```

### `DPTheory.HeavyUserConsensus.weight_step` (`theorem`, L470)

```lean
theorem DPTheory.HeavyUserConsensus.weight_step :
∀ {α : Type} {n : ℕ} {ε H : ℝ} {D D' : Fin n → α},
  0 ≤ ε →
    ε ≤ 1 →
      10 ≤ H →
        ∀ {i : Fin n},
          (∀ (j : Fin n), j ≠ i → D j = D' j) →
            ∀ (v : α),
              DPTheory.HeavyUserConsensus.weight ε H D v ≤
                Real.exp ε * DPTheory.HeavyUserConsensus.weight ε H D' v +
                  if v = D i then
                    DPTheory.HeavyUserConsensus.budget ε
                        (DPTheory.HeavyUserConsensus.threshold ε H n) /
                      256
                  else 0
```

### `DPTheory.HeavyUserConsensus.weight_nonneg` (`theorem`, L515)

```lean
theorem DPTheory.HeavyUserConsensus.weight_nonneg :
∀ {α : Type} {n : ℕ} {ε H : ℝ},
  0 ≤ ε → 10 ≤ H → ∀ (D : Fin n → α) (v : α), 0 ≤ DPTheory.HeavyUserConsensus.weight ε H D v
```

### `DPTheory.HeavyUserConsensus.activate_apply` (`theorem`, L520)

```lean
theorem DPTheory.HeavyUserConsensus.activate_apply :
∀ {α : Type} {n : ℕ} {ε H : ℝ} {D : Fin n → α} [inst : MeasurableSpace α],
  0 ≤ ε →
    10 ≤ H →
      ∀ (o : α) {S : Finset α},
        DPTheory.HeavyUserConsensus.support D ⊆ S →
          ∀ {A : Set α},
            MeasurableSet A →
              (DPTheory.HeavyUserConsensus.activate ε H o D) A =
                ENNReal.ofReal
                  ((if o ∈ A then DPTheory.HeavyUserConsensus.rest ε H D else 0) +
                    ∑ v ∈ S, if v ∈ A then DPTheory.HeavyUserConsensus.weight ε H D v else 0)
```

### `DPTheory.HeavyUserConsensus.activate_probability` (`theorem`, L542)

```lean
theorem DPTheory.HeavyUserConsensus.activate_probability :
∀ {α : Type} {n : ℕ} {ε H : ℝ} [inst : MeasurableSpace α],
  0 ≤ ε →
    10 ≤ H →
      ∀ (o : α) (D : Fin n → α),
        MeasureTheory.IsProbabilityMeasure (DPTheory.HeavyUserConsensus.activate ε H o D)
```

### `DPTheory.HeavyUserConsensus.activate_private` (`theorem`, L550)

```lean
theorem DPTheory.HeavyUserConsensus.activate_private :
∀ {α : Type} {n : ℕ} {ε H : ℝ} [inst : MeasurableSpace α],
  0 ≤ ε →
    ε ≤ 1 →
      10 ≤ H →
        ∀ (o : α),
          DPTheory.ProbApproxDP (DPTheory.HeavyUserConsensus.activate ε H o)
            DPTheory.HeavyUserConsensus.Replace ε (DPTheory.HeavyUserConsensus.budget ε H)
```

### `DPTheory.HeavyUserConsensus.unanimous_law` (`theorem`, L582)

```lean
theorem DPTheory.HeavyUserConsensus.unanimous_law :
∀ {α : Type} {n : ℕ} [inst : MeasurableSpace α] (ε H : ℝ) (o v : α),
  0 < n →
    (DPTheory.HeavyUserConsensus.activate ε H o fun x => v) =
      DPTheory.HeavyUserConsensus.point (DPTheory.HeavyUserConsensus.rest ε H fun x => v) o +
        DPTheory.HeavyUserConsensus.point (DPTheory.HeavyUserConsensus.weight ε H (fun x => v) v) v
```

### `DPTheory.HeavyUserConsensus.unanimous_rest` (`theorem`, L590)

```lean
theorem DPTheory.HeavyUserConsensus.unanimous_rest :
∀ {α : Type} {n : ℕ} (ε H : ℝ) (v : α),
  0 < n →
    (DPTheory.HeavyUserConsensus.rest ε H fun x => v) =
      DPTheory.HeavyUserConsensus.atom (DPTheory.HeavyUserConsensus.threshold ε H n)
        (DPTheory.HeavyUserConsensus.layer (DPTheory.HeavyUserConsensus.threshold ε H n) (↑n * ε))
        (↑n * ε - max H (↑n * ε / 2) - 1)
```

### `DPTheory.HeavyUserConsensus.unanimous_error` (`theorem`, L597)

```lean
theorem DPTheory.HeavyUserConsensus.unanimous_error :
∀ {α : Type} {n : ℕ} {ε H : ℝ} [inst : MeasurableSpace α] [MeasurableSingletonClass α]
  [inst_2 : MetricSpace α],
  0 ≤ ε →
    10 ≤ H →
      ∀ (o v : α),
        0 < n →
          (∫ (y : α), dist y v ∂DPTheory.HeavyUserConsensus.activate ε H o fun x => v) =
            (DPTheory.HeavyUserConsensus.rest ε H fun x => v) * dist o v
```

### `DPTheory.HeavyUserConsensus.ramp_full` (`theorem`, L607)

```lean
theorem DPTheory.HeavyUserConsensus.ramp_full :
∀ {x : ℝ}, 12 ≤ x → 1 ≤ DPTheory.HeavyUserConsensus.ramp x
```

### `DPTheory.HeavyUserConsensus.atom_tail` (`theorem`, L614)

```lean
theorem DPTheory.HeavyUserConsensus.atom_tail :
∀ {x z : ℝ},
  0 ≤ z →
    12 ≤ x →
      ∀ (h : ℝ), DPTheory.HeavyUserConsensus.atom h z x = DPTheory.HeavyUserConsensus.tail h x
```

### `DPTheory.HeavyUserConsensus.fine_only_bound` (`theorem`, L622)

```lean
theorem DPTheory.HeavyUserConsensus.fine_only_bound :
∀ {α : Type} {n : ℕ} {ε H : ℝ},
  0 ≤ ε →
    10 ≤ H →
      0 < n →
        ↑n * ε ≤ 2 * H →
          ∀ (v : α), (DPTheory.HeavyUserConsensus.rest ε H fun x => v) ≤ Real.exp (13 + H - ↑n * ε)
```

### `DPTheory.HeavyUserConsensus.exact_rest` (`theorem`, L643)

```lean
theorem DPTheory.HeavyUserConsensus.exact_rest :
∀ {α : Type} {n : ℕ} {ε H : ℝ},
  0 ≤ ε →
    10 ≤ H → 2 * H + 31 ≤ ↑n * ε → ∀ (v : α), (DPTheory.HeavyUserConsensus.rest ε H fun x => v) = 0
```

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

### `DPTheory.HeavyUserConsensus.event_step` (`theorem`, L678)

```lean
theorem DPTheory.HeavyUserConsensus.event_step :
∀ {α : Type} {ε : ℝ} [inst : MeasurableSpace α] {β : Type} {R : β → β → Prop}
  {M : β → MeasureTheory.Measure α} {δ : ℝ},
  DPTheory.ProbApproxDP M R ε δ →
    ∀ {a b : β},
      R a b → ∀ {A : Set α}, MeasurableSet A → (M a).real A ≤ Real.exp ε * (M b).real A + δ
```

### `DPTheory.HeavyUserConsensus.path_product` (`theorem`, L687)

```lean
theorem DPTheory.HeavyUserConsensus.path_product :
∀ {n : ℕ} {ε : ℝ} {p : ℕ → ℝ} {Δ : ℝ},
  0 ≤ Δ →
    ε ≤ 1 →
      (∀ i < n,
          p (i + 1) + Δ ≤ Real.exp ε * (p i + Δ) ∧ 1 - p i + Δ ≤ Real.exp ε * (1 - p (i + 1) + Δ)) →
        p 0 ≤ 1 / 2 → 1 / 2 < p n → 1 / 4 ≤ Real.exp (↑n * ε + 1) * (p 0 + Δ) * (1 - p n + Δ)
```

### `DPTheory.HeavyUserConsensus.splice_adj` (`theorem`, L725)

```lean
theorem DPTheory.HeavyUserConsensus.splice_adj :
∀ {n : ℕ} {β : Type} {m : Fin n → ℕ} (a b : DPTheory.HeavyUserConsensus.Reports m β) {i : ℕ},
  i < n →
    DPTheory.HeavyUserConsensus.Replace (DPTheory.HeavyUserConsensus.splice a b i)
      (DPTheory.HeavyUserConsensus.splice a b (i + 1))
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

### `DPTheory.HeavyUserConsensus.average_ball` (`theorem`, L759)

```lean
theorem DPTheory.HeavyUserConsensus.average_ball :
∀ {V : Type} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [inst_3 : MeasurableSpace V] [BorelSpace V] (μ : MeasureTheory.Measure V)
  [MeasureTheory.IsProbabilityMeasure μ] {r : ℝ},
  0 < r →
    r ≤ 1 →
      MeasureTheory.Integrable (fun y => dist y 0) μ →
        ∀ (w : V),
          ‖w‖ = 3 / 4 →
            ∀ (ν : MeasureTheory.Measure V) [ν.IsAddHaarMeasure],
              MeasureTheory.IntegrableOn (fun v => μ.real (Metric.ball v (r / 4)))
                  (Metric.ball w (1 / 4)) ν ∧
                ∫ (v : V) in Metric.ball w (1 / 4), μ.real (Metric.ball v (r / 4)) ∂ν ≤
                  ν.real (Metric.ball w (1 / 4)) * r ^ Module.finrank ℝ V * 4 *
                    ∫ (y : V), dist y 0 ∂μ
```

### `DPTheory.HeavyUserConsensus.multi_ball` (`theorem`, L812)

```lean
theorem DPTheory.HeavyUserConsensus.multi_ball :
∀ {V : Type} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [inst_3 : MeasurableSpace V] [BorelSpace V] [Nontrivial V] (μ : MeasureTheory.Measure V)
  [MeasureTheory.IsProbabilityMeasure μ] {c : ℝ},
  MeasureTheory.Integrable (fun y => dist y 0) μ →
    ∀ (N : ℕ) (r : ℕ → ℝ),
      (∀ (i : ℕ), 0 < r i) →
        (∀ (i : ℕ), r i ≤ 1) →
          ↑N * 4 * ∫ (y : V), dist y 0 ∂μ < c →
            ∃ v,
              ‖v‖ ≤ 1 ∧
                ∑ i ∈ Finset.range N, μ.real (Metric.ball v (r i / 4)) / r i ^ Module.finrank ℝ V ≤
                  c
```

### `DPTheory.HeavyUserConsensus.small_ball` (`theorem`, L846)

```lean
theorem DPTheory.HeavyUserConsensus.small_ball :
∀ {V : Type} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [inst_3 : MeasurableSpace V] [BorelSpace V] [Nontrivial V] (μ : MeasureTheory.Measure V)
  [MeasureTheory.IsProbabilityMeasure μ] {r c : ℝ},
  0 < r →
    r ≤ 1 →
      MeasureTheory.Integrable (fun y => dist y 0) μ →
        (4 * ∫ (y : V), dist y 0 ∂μ) * r ^ Module.finrank ℝ V < c →
          ∃ v, ‖v‖ ≤ 1 ∧ μ.real (Metric.ball v (r / 4)) ≤ c
```

### `DPTheory.HeavyUserConsensus.regime_one` (`theorem`, L863)

```lean
theorem DPTheory.HeavyUserConsensus.regime_one :
∀ {H : ℝ} {d : ℕ},
  2 ≤ d → ∀ {T : ℝ}, T ≤ H → DPTheory.HeavyUserConsensus.rate d T H = Real.exp (-T / (↑d + 1))
```

### `DPTheory.HeavyUserConsensus.regime_two` (`theorem`, L871)

```lean
theorem DPTheory.HeavyUserConsensus.regime_two :
∀ {H : ℝ} {d : ℕ},
  2 ≤ d →
    ∀ {T : ℝ},
      H ≤ T →
        DPTheory.HeavyUserConsensus.rate d T H = Real.exp (-(↑d * T - (↑d - 1) * H) / (↑d + 1))
```

### `DPTheory.HeavyUserConsensus.scale_identity` (`theorem`, L880)

```lean
theorem DPTheory.HeavyUserConsensus.scale_identity :
∀ (d : ℕ) (T H : ℝ),
  Real.exp (-DPTheory.HeavyUserConsensus.F T H) * DPTheory.HeavyUserConsensus.scale d T H *
      DPTheory.HeavyUserConsensus.scale d T H ^ d =
    Real.exp (-min T H)
```

### `DPTheory.HeavyUserConsensus.path_risk` (`theorem`, L888)

```lean
theorem DPTheory.HeavyUserConsensus.path_risk :
∀ {H T p q : ℝ},
  10 ≤ H →
    T ≤ 2 * H - 10 →
      p ≤ Real.exp (-min T H) / 4 →
        q ≤ 1 →
          1 / 4 ≤ Real.exp (T + 1) * (p + Real.exp (-H)) * (1 - q + Real.exp (-H)) →
            Real.exp (-DPTheory.HeavyUserConsensus.F T H) / 32 ≤ 1 - q
```

### `DPTheory.HeavyUserConsensus.error_tail` (`theorem`, L922)

```lean
theorem DPTheory.HeavyUserConsensus.error_tail :
∀ {V : Type} [inst : NormedAddCommGroup V] [inst_1 : MeasurableSpace V] [BorelSpace V]
  (μ : MeasureTheory.Measure V) [MeasureTheory.IsProbabilityMeasure μ] {v : V},
  MeasureTheory.Integrable (fun y => dist y v) μ →
    ∀ (r : ℝ), (1 - μ.real (Metric.ball v r)) * r ≤ ∫ (y : V), dist y v ∂μ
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

### `DPTheory.HeavyUserConsensus.radius_pos` (`theorem`, L987)

```lean
theorem DPTheory.HeavyUserConsensus.radius_pos :
∀ (i : ℕ), 0 < DPTheory.HeavyUserConsensus.radius i
```

### `DPTheory.HeavyUserConsensus.radius_le` (`theorem`, L988)

```lean
theorem DPTheory.HeavyUserConsensus.radius_le :
∀ (i : ℕ), DPTheory.HeavyUserConsensus.radius i ≤ 1
```

### `DPTheory.HeavyUserConsensus.geometric_tail` (`theorem`, L990)

```lean
theorem DPTheory.HeavyUserConsensus.geometric_tail :
∀ (N : ℕ) {t : ℝ},
  0 ≤ t →
    (∑ i ∈ Finset.range N,
        if DPTheory.HeavyUserConsensus.radius i / 4 ≤ t then
          DPTheory.HeavyUserConsensus.radius i / 4
        else 0) ≤
      2 * t
```

### `DPTheory.HeavyUserConsensus.multi_tail` (`theorem`, L1012)

```lean
theorem DPTheory.HeavyUserConsensus.multi_tail :
∀ {V : Type} [inst : MetricSpace V] [inst_1 : MeasurableSpace V] [BorelSpace V]
  (μ : MeasureTheory.Measure V) [MeasureTheory.IsProbabilityMeasure μ] {v : V},
  MeasureTheory.Integrable (fun y => dist y v) μ →
    ∀ (N : ℕ),
      ∑ i ∈ Finset.range N,
          (1 - μ.real (Metric.ball v (DPTheory.HeavyUserConsensus.radius i / 4))) *
            (DPTheory.HeavyUserConsensus.radius i / 4) ≤
        2 * ∫ (y : V), dist y v ∂μ
```

### `DPTheory.HeavyUserConsensus.radius_cost` (`theorem`, L1032)

```lean
theorem DPTheory.HeavyUserConsensus.radius_cost :
∀ {p q r u b Δ : ℝ} (N : ℕ),
  0 < u →
    0 < r →
      r ≤ 1 →
        u ≤ r →
          u ≤ b →
            b ≤ 1 / 2 →
              b ^ 2 = ↑N * u ^ 2 →
                0 ≤ Δ →
                  Δ ≤ u * r →
                    b * Δ ≤ u ^ 2 / 100 →
                      0 ≤ p →
                        q ≤ 1 →
                          (p ≤ 1 / 2 → 1 / 2 < q → u ^ 2 / 12 ≤ (p + Δ) * (1 - q + Δ)) →
                            b / 128 ≤ p / r + ↑N * ((1 - q) * (r / 4))
```

### `DPTheory.HeavyUserConsensus.sqrt_scales` (`theorem`, L1057)

```lean
theorem DPTheory.HeavyUserConsensus.sqrt_scales :
∀ {n : ℕ} {H T : ℝ},
  20 ≤ DPTheory.HeavyUserConsensus.L T H →
    ↑n ≤ DPTheory.HeavyUserConsensus.L T H / 2 →
      Real.exp (-T / 2) * √↑n ≤ 1 / 2 ∧
        Real.exp (-T / 2) * √↑n * Real.exp (-H) ≤ Real.exp (-T / 2) ^ 2 / 100
```

### `DPTheory.HeavyUserConsensus.path_unscale` (`theorem`, L1077)

```lean
theorem DPTheory.HeavyUserConsensus.path_unscale :
∀ {T x : ℝ}, 1 / 4 ≤ Real.exp (T + 1) * x → Real.exp (-T / 2) ^ 2 / 12 ≤ x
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

### `DPTheory.HeavyUserConsensus.firstReport_adj` (`theorem`, L1182)

```lean
theorem DPTheory.HeavyUserConsensus.firstReport_adj :
∀ {n : ℕ} {V : Type} [inst : NormedAddCommGroup V] {m : Fin n → ℕ} (hm : ∀ (i : Fin n), 0 < m i)
  {D D' : DPTheory.HeavyUserConsensus.Reports m (DPTheory.HeavyUserConsensus.UnitBall V)},
  DPTheory.HeavyUserConsensus.Replace D D' →
    DPTheory.HeavyUserConsensus.Replace (DPTheory.HeavyUserConsensus.firstReport hm D)
      (DPTheory.HeavyUserConsensus.firstReport hm D')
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

### `DPTheory.HeavyUserConsensus.profile_utility` (`theorem`, L1195)

```lean
theorem DPTheory.HeavyUserConsensus.profile_utility :
∀ {n : ℕ} {ε H : ℝ} {V : Type} [inst : NormedAddCommGroup V] [inst_1 : MeasurableSpace V]
  [BorelSpace V] {m : Fin n → ℕ},
  0 ≤ ε →
    10 ≤ H →
      0 < n →
        ∀ (hm : ∀ (i : Fin n), 0 < m i) {a : ℝ},
          (∀ (v : DPTheory.HeavyUserConsensus.UnitBall V),
              (DPTheory.HeavyUserConsensus.rest ε H fun x => ↑v) ≤ a) →
            DPTheory.HeavyUserConsensus.Accurate (DPTheory.HeavyUserConsensus.profileLaw ε H hm) a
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

### `DPTheory.HeavyUserConsensus.rest_le_one` (`theorem`, L1219)

```lean
theorem DPTheory.HeavyUserConsensus.rest_le_one :
∀ {α : Type} {n : ℕ} {ε H : ℝ},
  0 ≤ ε → 10 ≤ H → ∀ (D : Fin n → α), DPTheory.HeavyUserConsensus.rest ε H D ≤ 1
```

### `DPTheory.HeavyUserConsensus.short_upper` (`theorem`, L1224)

```lean
theorem DPTheory.HeavyUserConsensus.short_upper :
∀ {n : ℕ} {ε H : ℝ} {V : Type} [inst : NormedAddCommGroup V] [inst_1 : MeasurableSpace V]
  [BorelSpace V] {m : Fin n → ℕ} {d : ℕ},
  0 ≤ ε →
    10 ≤ H →
      0 < n →
        ∀ (hm : ∀ (i : Fin n), 0 < m i),
          ↑n * ε ≤ 2 * H →
            DPTheory.HeavyUserConsensus.L (↑n * ε) H ≤ 10 * ↑d →
              DPTheory.HeavyUserConsensus.Accurate (DPTheory.HeavyUserConsensus.profileLaw ε H hm)
                (Real.exp 33 * DPTheory.HeavyUserConsensus.rate d (↑n * ε) H)
```

### `DPTheory.HeavyUserConsensus.transition_window` (`theorem`, L1256)

```lean
theorem DPTheory.HeavyUserConsensus.transition_window :
∀ {n : ℕ} {ε H : ℝ} {V : Type} [inst : NormedAddCommGroup V] [inst_1 : MeasurableSpace V]
  [BorelSpace V] {m : Fin n → ℕ},
  0 ≤ ε →
    10 ≤ H →
      ∀ (hm : ∀ (i : Fin n), 0 < m i),
        2 * H - 10 ≤ ↑n * ε →
          DPTheory.HeavyUserConsensus.Accurate (DPTheory.HeavyUserConsensus.profileLaw ε H hm)
            (Real.exp 23 * Real.exp (-H))
```

### `DPTheory.HeavyUserConsensus.signLaw_probability` (`theorem`, L1362)

```lean
theorem DPTheory.HeavyUserConsensus.signLaw_probability :
∀ (x : ℝ), MeasureTheory.IsProbabilityMeasure (DPTheory.HeavyUserConsensus.signLaw x)
```

### `DPTheory.HeavyUserConsensus.signLaw_pure` (`theorem`, L1367)

```lean
theorem DPTheory.HeavyUserConsensus.signLaw_pure :
∀ {β : Type} (f : β → ℝ) (R : β → β → Prop),
  DPTheory.ProbPureDP (fun x => DPTheory.HeavyUserConsensus.signLaw (f x)) R 1
```

### `DPTheory.HeavyUserConsensus.support_measurable` (`theorem`, L1404)

```lean
theorem DPTheory.HeavyUserConsensus.support_measurable :
∀ {α : Type} {n : ℕ} [inst : MeasurableSpace α] [MeasurableEq α] (g : (Fin n → α) → α → ℝ),
  (∀ (i : Fin n), Measurable fun D => g D (D i)) →
    Measurable fun D => ∑ v ∈ DPTheory.HeavyUserConsensus.support D, g D v
```

### `DPTheory.HeavyUserConsensus.score_measurable` (`theorem`, L1428)

```lean
theorem DPTheory.HeavyUserConsensus.score_measurable :
∀ {α : Type} {n : ℕ} [inst : MeasurableSpace α] [MeasurableEq α] (ε : ℝ) (i : Fin n),
  Measurable fun D => DPTheory.HeavyUserConsensus.score ε D (D i)
```

### `DPTheory.HeavyUserConsensus.activate_measurable` (`theorem`, L1437)

```lean
theorem DPTheory.HeavyUserConsensus.activate_measurable :
∀ {α : Type} {n : ℕ} {ε H : ℝ} [inst : MeasurableSpace α] [MeasurableEq α],
  0 ≤ ε → 10 ≤ H → ∀ (o : α), Measurable (DPTheory.HeavyUserConsensus.activate ε H o)
```

### `DPTheory.HeavyUserConsensus.profile_measurable` (`theorem`, L1473)

```lean
theorem DPTheory.HeavyUserConsensus.profile_measurable :
∀ {n : ℕ} {ε H : ℝ} {V : Type} [inst : NormedAddCommGroup V] [inst_1 : MeasurableSpace V]
  {m : Fin n → ℕ} [MeasurableEq V],
  0 ≤ ε →
    10 ≤ H →
      ∀ (hm : ∀ (i : Fin n), 0 < m i), Measurable (DPTheory.HeavyUserConsensus.profileLaw ε H hm)
```

### `DPTheory.HeavyUserConsensus.attainable_nonneg` (`theorem`, L1488)

```lean
theorem DPTheory.HeavyUserConsensus.attainable_nonneg :
∀ {n : ℕ} {ε : ℝ} {V : Type} [inst : NormedAddCommGroup V] [inst_1 : MeasurableSpace V]
  {m : Fin n → ℕ} {δ a : ℝ}, a ∈ DPTheory.HeavyUserConsensus.attainable V m ε δ → 0 ≤ a
```

### `DPTheory.HeavyUserConsensus.constant_upper` (`theorem`, L1492)

```lean
theorem DPTheory.HeavyUserConsensus.constant_upper :
∀ {n : ℕ} {ε : ℝ} {V : Type} [inst : NormedAddCommGroup V] [inst_1 : MeasurableSpace V]
  [BorelSpace V] {m : Fin n → ℕ} {δ : ℝ},
  0 ≤ ε → 0 ≤ δ → 1 ∈ DPTheory.HeavyUserConsensus.attainable V m ε δ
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

### `DPTheory.HeavyUserConsensus.bounded_net` (`theorem`, L1550)

```lean
theorem DPTheory.HeavyUserConsensus.bounded_net :
∀ (V : Type) [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [Nontrivial V] [inst_4 : MeasurableSpace V] [BorelSpace V] {R γ : ℝ},
  0 ≤ R →
    0 < γ →
      ∃ U,
        U.Nonempty ∧
          (∀ c ∈ U, ‖c‖ ≤ R) ∧
            (∀ (w : V), ‖w‖ ≤ R → ∃ c ∈ U, ‖w - c‖ ≤ γ) ∧
              ↑U.card ≤ (1 + 2 * R / γ) ^ Module.finrank ℝ V
```

### `DPTheory.HeavyUserConsensus.net_private` (`theorem`, L1679)

```lean
theorem DPTheory.HeavyUserConsensus.net_private :
∀ {n : ℕ} {ε : ℝ} {V : Type} [inst : NormedAddCommGroup V] [inst_1 : MeasurableSpace V]
  [BorelSpace V] {U : Finset V} [inst_3 : Nonempty ↥U],
  0 ≤ ε →
    ∀ (b : ℝ),
      DPTheory.ProbPureDP (DPTheory.HeavyUserConsensus.netLaw U b ε)
        DPTheory.HeavyUserConsensus.Replace ε
```

### `DPTheory.HeavyUserConsensus.net_measurable` (`theorem`, L1694)

```lean
theorem DPTheory.HeavyUserConsensus.net_measurable :
∀ {n : ℕ} {V : Type} [inst : NormedAddCommGroup V] [inst_1 : MeasurableSpace V] [BorelSpace V]
  {U : Finset V} [inst_3 : Nonempty ↥U] (b ε : ℝ),
  Measurable (DPTheory.HeavyUserConsensus.netLaw U b ε)
```

### `DPTheory.HeavyUserConsensus.net_robust` (`theorem`, L1716)

```lean
theorem DPTheory.HeavyUserConsensus.net_robust :
∀ {n : ℕ} {ε : ℝ} {V : Type} [inst : NormedAddCommGroup V] [inst_1 : MeasurableSpace V]
  [BorelSpace V] {r γ : ℝ} {U : Finset V} [inst_3 : Nonempty ↥U],
  0 ≤ r →
    0 ≤ γ →
      (∀ c ∈ U, ‖c‖ ≤ 1) →
        (∀ (w : V), ‖w‖ ≤ 1 → ∃ c ∈ U, ‖w - c‖ ≤ γ) →
          DPTheory.HeavyUserConsensus.Robust (DPTheory.HeavyUserConsensus.netLaw U (r + γ) ε) r
            (2 * r + γ + ↑U.card * (2 * Real.exp (-(↑n * ε) / 2)))
```

### `DPTheory.HeavyUserConsensus.exponential_cover` (`theorem`, L1769)

```lean
theorem DPTheory.HeavyUserConsensus.exponential_cover :
∀ (V : Type) [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [Nontrivial V] [inst_4 : MeasurableSpace V] [BorelSpace V] {x : ℝ},
  1 ≤ x →
    ∃ U,
      U.Nonempty ∧
        (∀ c ∈ U, ‖c‖ ≤ 1) ∧
          (∀ (w : V), ‖w‖ ≤ 1 → ∃ c ∈ U, ‖w - c‖ ≤ 4 * Real.exp (-x)) ∧
            ↑U.card ≤ Real.exp (↑(Module.finrank ℝ V) * x)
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

### `DPTheory.HeavyUserConsensus.blanket_probability` (`theorem`, L1841)

```lean
theorem DPTheory.HeavyUserConsensus.blanket_probability :
∀ {α : Type} [inst : MeasurableSpace α] [inst_1 : Fintype α] (H : ℝ) (μ : MeasureTheory.Measure α)
  [MeasureTheory.IsProbabilityMeasure μ],
  MeasureTheory.IsProbabilityMeasure (DPTheory.HeavyUserConsensus.blanket H μ)
```

### `DPTheory.HeavyUserConsensus.blanket_pure` (`theorem`, L1851)

```lean
theorem DPTheory.HeavyUserConsensus.blanket_pure :
∀ {α : Type} {ε H : ℝ} [inst : MeasurableSpace α] [inst_1 : Fintype α] [MeasurableSingletonClass α]
  {β : Type} {M : β → MeasureTheory.Measure α} {R : β → β → Prop},
  DPTheory.ProbApproxDP M R ε (DPTheory.HeavyUserConsensus.budget ε H) →
    DPTheory.ProbPureDP (fun D => DPTheory.HeavyUserConsensus.blanket H (M D)) R ε
```

### `DPTheory.HeavyUserConsensus.blanket_measurable` (`theorem`, L1879)

```lean
theorem DPTheory.HeavyUserConsensus.blanket_measurable :
∀ {α : Type} [inst : MeasurableSpace α] [inst_1 : Fintype α] (H : ℝ),
  Measurable (DPTheory.HeavyUserConsensus.blanket H)
```

### `DPTheory.HeavyUserConsensus.blanket_loss` (`theorem`, L1885)

```lean
theorem DPTheory.HeavyUserConsensus.blanket_loss :
∀ {α : Type} {H : ℝ} [inst : MeasurableSpace α] [inst_1 : Fintype α] [MeasurableSingletonClass α]
  (μ : MeasureTheory.Measure α) [MeasureTheory.IsProbabilityMeasure μ] (f : α → ℝ),
  (∀ (a : α), 0 ≤ f a) →
    (∀ (a : α), f a ≤ 2) →
      ∫ (a : α), f a ∂DPTheory.HeavyUserConsensus.blanket H μ ≤
        ∫ (a : α), f a ∂μ + Real.exp (-H) * (↑(Fintype.card α) * 2)
```

### `DPTheory.HeavyUserConsensus.measurable_rounding` (`theorem`, L1908)

```lean
theorem DPTheory.HeavyUserConsensus.measurable_rounding :
∀ {V : Type} [inst : NormedAddCommGroup V] [inst_1 : MeasurableSpace V] [BorelSpace V]
  {U : Finset V} {γ : ℝ},
  (∀ (w : V), ‖w‖ ≤ 1 → ∃ c ∈ U, ‖w - c‖ ≤ γ) →
    ∃ q, Measurable q ∧ ∀ (v : DPTheory.HeavyUserConsensus.UnitBall V), dist ↑v ↑(q v) ≤ γ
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

### `DPTheory.HeavyUserConsensus.seedWeight_bounds` (`theorem`, L2049)

```lean
theorem DPTheory.HeavyUserConsensus.seedWeight_bounds :
∀ {Q p q : ℝ},
  0 ≤ Q →
    0 ≤ p →
      p ≤ q →
        0 ≤ DPTheory.HeavyUserConsensus.seedWeight Q p q ∧
          DPTheory.HeavyUserConsensus.seedWeight Q p q ≤ Q
```

### `DPTheory.HeavyUserConsensus.affine_sampler` (`theorem`, L2056)

```lean
theorem DPTheory.HeavyUserConsensus.affine_sampler :
∀ {α : Type} [inst : MeasurableSpace α] (ν : MeasureTheory.Measure α) {p q : α → ℝ},
  MeasureTheory.Integrable q ν →
    Measurable p →
      (∀ (a : α), 0 ≤ p a) →
        (∀ (a : α), p a ≤ q a) →
          0 < ∫ (a : α), q a ∂ν →
            ∀ {A : Set α},
              MeasurableSet A →
                ∀ (b c : ℝ),
                  have Q := ∫ (a : α), q a ∂ν;
                  ∫ (a : α),
                      q a / Q *
                        (A.indicator (fun x => DPTheory.HeavyUserConsensus.seedWeight Q (p x) (q x))
                            a +
                          (b + c * DPTheory.HeavyUserConsensus.seedWeight Q (p a) (q a))) ∂ν =
                    ∫ (a : α) in A, p a ∂ν + (b + c * ∫ (a : α), p a ∂ν)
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

### `DPTheory.HeavyUserConsensus.rowCoord_bound` (`theorem`, L2135)

```lean
theorem DPTheory.HeavyUserConsensus.rowCoord_bound :
∀ {d k : ℕ} (X : Fin k → DPTheory.HeavyUserConsensus.UnitBall (DPTheory.HeavyUserConsensus.Euc d))
  (j : Fin d), |DPTheory.HeavyUserConsensus.rowCoord X j| ≤ 1
```

### `DPTheory.HeavyUserConsensus.weighted_sensitivity` (`theorem`, L2145)

```lean
theorem DPTheory.HeavyUserConsensus.weighted_sensitivity :
∀ {n d : ℕ} {m : Fin n → ℕ} {w : Fin n → ℝ} {a : ℝ},
  (∀ (i : Fin n), |w i| ≤ a) →
    ∀
      {D D' :
        DPTheory.HeavyUserConsensus.Reports m
          (DPTheory.HeavyUserConsensus.UnitBall (DPTheory.HeavyUserConsensus.Euc d))},
      DPTheory.HeavyUserConsensus.Replace D D' →
        ∀ (j : Fin d),
          |DPTheory.HeavyUserConsensus.weightedCoord w D j -
                DPTheory.HeavyUserConsensus.weightedCoord w D' j| ≤
            2 * a
```

### `DPTheory.HeavyUserConsensus.weighted_anchor_private` (`theorem`, L2166)

```lean
theorem DPTheory.HeavyUserConsensus.weighted_anchor_private :
∀ {n : ℕ} {ε : ℝ} {d : ℕ} {m : Fin n → ℕ} {w : Fin n → ℝ} {a : ℝ},
  0 < a →
    (∀ (i : Fin n), |w i| ≤ a) →
      ∀ (hd : 0 < d) (he : 0 < ε),
        DPTheory.ProbPureDP (DPTheory.HeavyUserConsensus.weightedAnchor w a hd he)
          DPTheory.HeavyUserConsensus.Replace ε
```

### `DPTheory.HeavyUserConsensus.ordinary_anchor_private` (`theorem`, L2199)

```lean
theorem DPTheory.HeavyUserConsensus.ordinary_anchor_private :
∀ {n : ℕ} {ε : ℝ} {d : ℕ},
  0 < n →
    ∀ (hd : 0 < d) (he : 0 < ε),
      DPTheory.ProbPureDP
        (DPTheory.HeavyUserConsensus.weightedAnchor (fun x => 1 / ↑n) (1 / ↑n) hd he)
        DPTheory.HeavyUserConsensus.Replace ε
```

### `DPTheory.HeavyUserConsensus.weighted_anchor_tail` (`theorem`, L2204)

```lean
theorem DPTheory.HeavyUserConsensus.weighted_anchor_tail :
∀ {n : ℕ} {ε : ℝ} {d : ℕ} {m : Fin n → ℕ} {w : Fin n → ℝ} {a : ℝ},
  0 < a →
    ∀ (hd : 0 < d) (he : 0 < ε)
      (D :
        DPTheory.HeavyUserConsensus.Reports m
          (DPTheory.HeavyUserConsensus.UnitBall (DPTheory.HeavyUserConsensus.Euc d)))
      (j : Fin d) (t : ℕ),
      (DPTheory.HeavyUserConsensus.weightedAnchor w a hd he D)
          {z |
            2 * a * (↑t + 1) < |2 * a * ↑(z j) - DPTheory.HeavyUserConsensus.weightedCoord w D j|} ≤
        ENNReal.ofReal (Real.exp (-(ε / ↑d) * ↑t))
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

### `DPTheory.HeavyUserConsensus.pi_point` (`theorem`, L2272)

```lean
theorem DPTheory.HeavyUserConsensus.pi_point :
∀ {ι : Type} [inst : Fintype ι] {β : ι → Type} [inst_1 : (i : ι) → MeasurableSpace (β i)]
  (x : (i : ι) → β i),
  (MeasureTheory.Measure.pi fun i => MeasureTheory.Measure.dirac (x i)) =
    MeasureTheory.Measure.dirac x
```

### `DPTheory.HeavyUserConsensus.iid_point` (`theorem`, L2289)

```lean
theorem DPTheory.HeavyUserConsensus.iid_point :
∀ {n : ℕ} {V : Type} [inst : NormedAddCommGroup V] [inst_1 : MeasurableSpace V] (m : Fin n → ℕ)
  (v : DPTheory.HeavyUserConsensus.UnitBall V),
  DPTheory.HeavyUserConsensus.iidData m (MeasureTheory.Measure.dirac v) =
    MeasureTheory.Measure.dirac (DPTheory.HeavyUserConsensus.constantData m v)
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

### `DPTheory.HeavyUserConsensus.independent_mgf` (`theorem`, L2315)

```lean
theorem DPTheory.HeavyUserConsensus.independent_mgf :
∀ {ι : Type} [inst : Fintype ι] {β : ι → Type} [inst_1 : (i : ι) → MeasurableSpace (β i)]
  (P : (i : ι) → MeasureTheory.Measure (β i)) [∀ (i : ι), MeasureTheory.IsProbabilityMeasure (P i)]
  (X : (i : ι) → β i → ℝ) (c : ι → NNReal),
  (∀ (i : ι), ProbabilityTheory.HasSubgaussianMGF (X i) (c i) (P i)) →
    ProbabilityTheory.HasSubgaussianMGF (fun D => ∑ i, X i (D i)) (∑ i, c i)
      (MeasureTheory.Measure.pi P)
```

### `DPTheory.HeavyUserConsensus.row_mgf` (`theorem`, L2332)

```lean
theorem DPTheory.HeavyUserConsensus.row_mgf :
∀ {α : Type} [inst : MeasurableSpace α] (P : MeasureTheory.Measure α)
  [MeasureTheory.IsProbabilityMeasure P] {k : ℕ},
  0 < k →
    ∀ (X : α → ℝ),
      Measurable X →
        (∀ (x : α), |X x| ≤ 1) →
          ProbabilityTheory.HasSubgaussianMGF (fun D => (∑ i, X (D i)) / ↑k - ∫ (x : α), X x ∂P)
            (1 / ↑k) (MeasureTheory.Measure.pi fun x => P)
```

### `DPTheory.HeavyUserConsensus.weighted_sample_mgf` (`theorem`, L2358)

```lean
theorem DPTheory.HeavyUserConsensus.weighted_sample_mgf :
∀ {n d : ℕ} {m : Fin n → ℕ}
  (P :
    MeasureTheory.Measure
      (DPTheory.HeavyUserConsensus.UnitBall (DPTheory.HeavyUserConsensus.Euc d)))
  [MeasureTheory.IsProbabilityMeasure P],
  (∀ (i : Fin n), 0 < m i) →
    ∀ (w : Fin n → ℝ),
      ∑ i, w i = 1 →
        ∀ (j : Fin d),
          ProbabilityTheory.HasSubgaussianMGF
            (fun D =>
              DPTheory.HeavyUserConsensus.weightedCoord w D j -
                ∫ (x : DPTheory.HeavyUserConsensus.UnitBall (DPTheory.HeavyUserConsensus.Euc d)),
                  (↑x).ofLp j ∂P)
            (∑ i, NNReal.mk (w i ^ 2) ⋯ / ↑(m i)) (DPTheory.HeavyUserConsensus.iidData m P)
```

### `DPTheory.HeavyUserConsensus.anchor_measurable` (`theorem`, L2381)

```lean
theorem DPTheory.HeavyUserConsensus.anchor_measurable :
∀ {n : ℕ} {ε : ℝ} {d : ℕ} {m : Fin n → ℕ} (w : Fin n → ℝ) (a : ℝ) (hd : 0 < d) (he : 0 < ε),
  Measurable (DPTheory.HeavyUserConsensus.weightedAnchor w a hd he)
```

### `DPTheory.HeavyUserConsensus.weighted_population_tail` (`theorem`, L2393)

```lean
theorem DPTheory.HeavyUserConsensus.weighted_population_tail :
∀ {n : ℕ} {ε : ℝ} {d : ℕ} {m : Fin n → ℕ}
  (P :
    MeasureTheory.Measure
      (DPTheory.HeavyUserConsensus.UnitBall (DPTheory.HeavyUserConsensus.Euc d)))
  [MeasureTheory.IsProbabilityMeasure P],
  (∀ (i : Fin n), 0 < m i) →
    ∀ (w : Fin n → ℝ),
      ∑ i, w i = 1 →
        ∀ (j : Fin d) {a s : ℝ},
          0 < a →
            0 ≤ s →
              ∀ (hd : 0 < d) (he : 0 < ε) (t : ℕ),
                ((DPTheory.HeavyUserConsensus.iidData m P).bind
                      (DPTheory.HeavyUserConsensus.weightedAnchor w a hd he))
                    {z |
                      s + 2 * a * (↑t + 1) <
                        |2 * a * ↑(z j) -
                            ∫ (x :
                              DPTheory.HeavyUserConsensus.UnitBall
                                (DPTheory.HeavyUserConsensus.Euc d)),
                              (↑x).ofLp j ∂P|} ≤
                  ENNReal.ofReal (2 * Real.exp (-s ^ 2 / (2 * ∑ i, w i ^ 2 / ↑(m i)))) +
                    ENNReal.ofReal (Real.exp (-(ε / ↑d) * ↑t))
```

### `DPTheory.HeavyUserConsensus.moments_of_tail` (`theorem`, L2460)

```lean
theorem DPTheory.HeavyUserConsensus.moments_of_tail :
∀ {α : Type} [inst : MeasurableSpace α] (ν : MeasureTheory.Measure α)
  [MeasureTheory.IsProbabilityMeasure ν] (X : α → ℝ),
  Measurable X →
    (∀ (x : α), 0 ≤ X x) →
      (∀ (k : ℕ), ν {x | ↑k + 1 < X x} ≤ ENNReal.ofReal (3 * Real.exp (-↑k))) →
        ∀ (p : ℕ),
          MeasureTheory.Integrable (fun x => X x ^ p) ν ∧
            ∫ (x : α), X x ^ p ∂ν ≤ DPTheory.HeavyUserConsensus.momentConstant p
```

### `DPTheory.HeavyUserConsensus.weighted_anchor_moments` (`theorem`, L2507)

```lean
theorem DPTheory.HeavyUserConsensus.weighted_anchor_moments :
∀ {n : ℕ} {ε : ℝ} {d : ℕ} {m : Fin n → ℕ}
  (P :
    MeasureTheory.Measure
      (DPTheory.HeavyUserConsensus.UnitBall (DPTheory.HeavyUserConsensus.Euc d)))
  [MeasureTheory.IsProbabilityMeasure P],
  (∀ (i : Fin n), 0 < m i) →
    ∀ (w : Fin n → ℝ),
      ∑ i, w i = 1 →
        ∀ (j : Fin d) {a : ℝ},
          0 < a →
            ∀ (hd : 0 < d) (he : 0 < ε),
              ε ≤ 1 →
                ∀ (p : ℕ),
                  have S := 2 * √(∑ i, w i ^ 2 / ↑(m i)) + 4 * a * (↑d / ε);
                  have X := fun z =>
                    |2 * a * ↑(z j) -
                          ∫ (x :
                            DPTheory.HeavyUserConsensus.UnitBall
                              (DPTheory.HeavyUserConsensus.Euc d)),
                            (↑x).ofLp j ∂P| /
                      S;
                  have ν :=
                    (DPTheory.HeavyUserConsensus.iidData m P).bind
                      (DPTheory.HeavyUserConsensus.weightedAnchor w a hd he);
                  MeasureTheory.Integrable (fun z => X z ^ p) ν ∧
                    ∫ (z : Fin d → ℤ), X z ^ p ∂ν ≤ DPTheory.HeavyUserConsensus.momentConstant p
```

### `DPTheory.HeavyUserConsensus.weighted_norm_moments` (`theorem`, L2568)

```lean
theorem DPTheory.HeavyUserConsensus.weighted_norm_moments :
∀ {n : ℕ} {ε : ℝ} {d : ℕ} {m : Fin n → ℕ}
  (P :
    MeasureTheory.Measure
      (DPTheory.HeavyUserConsensus.UnitBall (DPTheory.HeavyUserConsensus.Euc d)))
  [MeasureTheory.IsProbabilityMeasure P],
  (∀ (i : Fin n), 0 < m i) →
    ∀ (w : Fin n → ℝ),
      ∑ i, w i = 1 →
        ∀ {a p : ℝ},
          0 < a →
            ∀ (hd : 0 < d) (he : 0 < ε),
              ε ≤ 1 →
                1 ≤ p →
                  have S := 2 * √(∑ i, w i ^ 2 / ↑(m i)) + 4 * a * (↑d / ε);
                  have Y := fun z =>
                    WithLp.toLp 2 fun j =>
                      2 * a * ↑(z j) -
                        ∫ (x :
                          DPTheory.HeavyUserConsensus.UnitBall (DPTheory.HeavyUserConsensus.Euc d)),
                          (↑x).ofLp j ∂P;
                  have ν :=
                    (DPTheory.HeavyUserConsensus.iidData m P).bind
                      (DPTheory.HeavyUserConsensus.weightedAnchor w a hd he);
                  MeasureTheory.Integrable (fun z => (‖Y z‖ / (√↑d * S)) ^ p) ν ∧
                    ∫ (z : Fin d → ℤ), (‖Y z‖ / (√↑d * S)) ^ p ∂ν ≤
                      1 + ↑d * DPTheory.HeavyUserConsensus.momentConstant ⌈p⌉₊
```

### `DPTheory.HeavyUserConsensus.ordinary_norm_moments` (`theorem`, L2630)

```lean
theorem DPTheory.HeavyUserConsensus.ordinary_norm_moments :
∀ {n : ℕ} {ε : ℝ} {d : ℕ}
  (P :
    MeasureTheory.Measure
      (DPTheory.HeavyUserConsensus.UnitBall (DPTheory.HeavyUserConsensus.Euc d)))
  [MeasureTheory.IsProbabilityMeasure P],
  0 < n →
    ∀ (hd : 0 < d) (he : 0 < ε),
      ε ≤ 1 →
        ∀ {p : ℝ},
          1 ≤ p →
            have S := 2 * √(1 / ↑n) + 4 * ↑d / (ε * ↑n);
            have Y := fun z =>
              WithLp.toLp 2 fun j =>
                2 * (1 / ↑n) * ↑(z j) -
                  ∫ (x : DPTheory.HeavyUserConsensus.UnitBall (DPTheory.HeavyUserConsensus.Euc d)),
                    (↑x).ofLp j ∂P;
            have ν :=
              (DPTheory.HeavyUserConsensus.iidData (fun x => 1) P).bind
                (DPTheory.HeavyUserConsensus.weightedAnchor (fun x => 1 / ↑n) (1 / ↑n) hd he);
            MeasureTheory.Integrable (fun z => (‖Y z‖ / (√↑d * S)) ^ p) ν ∧
              ∫ (z : Fin d → ℤ), (‖Y z‖ / (√↑d * S)) ^ p ∂ν ≤
                1 + ↑d * DPTheory.HeavyUserConsensus.momentConstant ⌈p⌉₊
```

### `DPTheory.HeavyUserConsensus.sign_expected` (`theorem`, L2660)

```lean
theorem DPTheory.HeavyUserConsensus.sign_expected :
∀ (x μ : ℝ),
  MeasureTheory.Integrable (fun y => dist y μ) (DPTheory.HeavyUserConsensus.signLaw x) ∧
    ∫ (y : ℝ), dist y μ ∂DPTheory.HeavyUserConsensus.signLaw x =
      if 0 ≤ x then 2 / 3 * |1 / 2 - μ| + 1 / 3 * |-1 / 2 - μ|
      else 1 / 3 * |1 / 2 - μ| + 2 / 3 * |-1 / 2 - μ|
```

### `DPTheory.HeavyUserConsensus.sign_statistical_upper` (`theorem`, L2673)

```lean
theorem DPTheory.HeavyUserConsensus.sign_statistical_upper :
∀ {n : ℕ} {m : Fin n → ℕ} (i : Fin n) (j : Fin (m i)),
  Measurable (DPTheory.HeavyUserConsensus.signEstimate i j) ∧
    DPTheory.ProbPureDP (DPTheory.HeavyUserConsensus.signEstimate i j)
        DPTheory.HeavyUserConsensus.Replace 1 ∧
      DPTheory.HeavyUserConsensus.StatAccurate (DPTheory.HeavyUserConsensus.signEstimate i j)
        (5 / 6)
```

### `DPTheory.HeavyUserConsensus.discard_row` (`theorem`, L2746)

```lean
theorem DPTheory.HeavyUserConsensus.discard_row :
∀ {α : Type} [inst : MeasurableSpace α] {k l : ℕ},
  k ≤ l →
    ∃ f,
      Measurable f ∧
        ∀ (P : MeasureTheory.Measure α),
          MeasureTheory.IsProbabilityMeasure P →
            MeasureTheory.MeasurePreserving f (MeasureTheory.Measure.pi fun x => P)
              (MeasureTheory.Measure.pi fun x => P)
```

### `DPTheory.HeavyUserConsensus.statistical_discard` (`theorem`, L2761)

```lean
theorem DPTheory.HeavyUserConsensus.statistical_discard :
∀ {n : ℕ} {ε : ℝ} {V : Type} [inst : NormedAddCommGroup V] [inst_1 : MeasurableSpace V]
  [inst_2 : NormedSpace ℝ V] {m m' : Fin n → ℕ} {δ : ℝ},
  m ≤ m' →
    DPTheory.HeavyUserConsensus.statisticalBounds V m ε δ ⊆
      DPTheory.HeavyUserConsensus.statisticalBounds V m' ε δ
```

### `DPTheory.HeavyUserConsensus.stat_constant` (`theorem`, L2780)

```lean
theorem DPTheory.HeavyUserConsensus.stat_constant :
∀ {n : ℕ} {ε : ℝ} {V : Type} [inst : NormedAddCommGroup V] [inst_1 : MeasurableSpace V]
  [BorelSpace V] [inst_3 : NormedSpace ℝ V] [FiniteDimensional ℝ V] {m : Fin n → ℕ} {δ : ℝ},
  0 ≤ ε → 0 ≤ δ → 1 ∈ DPTheory.HeavyUserConsensus.statisticalBounds V m ε δ
```

### `DPTheory.HeavyUserConsensus.statistical_lower` (`theorem`, L2794)

```lean
theorem DPTheory.HeavyUserConsensus.statistical_lower :
∀ {n : ℕ} {ε H : ℝ} {V : Type} [inst : NormedAddCommGroup V] [inst_1 : MeasurableSpace V]
  [BorelSpace V] [inst_3 : NormedSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V] {m : Fin n → ℕ}
  {δ : ℝ},
  0 ≤ ε →
    ε ≤ 1 →
      10 ≤ H →
        0 ≤ δ →
          δ ≤ DPTheory.HeavyUserConsensus.budget ε H →
            ↑n * ε ≤ 2 * H - 10 →
              DPTheory.HeavyUserConsensus.rate (Module.finrank ℝ V) (↑n * ε) H / 4096 ≤
                DPTheory.HeavyUserConsensus.statRisk V m ε δ
```

### `DPTheory.HeavyUserConsensus.multiplicity_limit` (`theorem`, L2801)

```lean
theorem DPTheory.HeavyUserConsensus.multiplicity_limit :
∀ {n : ℕ} {ε H : ℝ} {V : Type} [inst : NormedAddCommGroup V] [inst_1 : MeasurableSpace V]
  [BorelSpace V] [inst_3 : NormedSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V] {δ : ℝ}
  (profiles : ℕ → Fin n → ℕ),
  Monotone profiles →
    0 ≤ ε →
      ε ≤ 1 →
        10 ≤ H →
          0 ≤ δ →
            δ ≤ DPTheory.HeavyUserConsensus.budget ε H →
              ↑n * ε ≤ 2 * H - 10 →
                Filter.Tendsto (fun k => DPTheory.HeavyUserConsensus.statRisk V (profiles k) ε δ)
                    Filter.atTop
                    (nhds (⨅ k, DPTheory.HeavyUserConsensus.statRisk V (profiles k) ε δ)) ∧
                  DPTheory.HeavyUserConsensus.rate (Module.finrank ℝ V) (↑n * ε) H / 4096 ≤
                    ⨅ k, DPTheory.HeavyUserConsensus.statRisk V (profiles k) ε δ
```

### `DPTheory.HeavyUserConsensus.rate_prefix_comparison` (`theorem`, L2819)

```lean
theorem DPTheory.HeavyUserConsensus.rate_prefix_comparison :
∀ {H : ℝ} {d : ℕ},
  0 < d →
    ∀ {t u : ℝ},
      0 ≤ t →
        t ≤ u →
          u ≤ t + 1 →
            u ≤ 2 * H →
              DPTheory.HeavyUserConsensus.rate d t H ≤ 6 * DPTheory.HeavyUserConsensus.rate d u H
```

### `DPTheory.HeavyUserConsensus.small_tail_prefix_lower` (`theorem`, L2856)

```lean
theorem DPTheory.HeavyUserConsensus.small_tail_prefix_lower :
∀ {n : ℕ} {ε H : ℝ} {V : Type} [inst : NormedAddCommGroup V] [inst_1 : MeasurableSpace V]
  [BorelSpace V] [inst_3 : NormedSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V] {m : Fin n → ℕ}
  {δ : ℝ} {k : ℕ},
  k ≤ n →
    0 ≤ ε →
      ε ≤ 1 →
        10 ≤ H →
          0 ≤ δ →
            δ ≤ DPTheory.HeavyUserConsensus.budget ε H →
              ↑n * ε ≤ 2 * H - 10 →
                ↑n * ε ≤ ↑k * ε + 1 →
                  DPTheory.HeavyUserConsensus.rate (Module.finrank ℝ V) (↑k * ε) H / 24576 ≤
                    DPTheory.HeavyUserConsensus.statRisk V m ε δ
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

## 5. Index of Remaining Public Declarations (0)

_None._
